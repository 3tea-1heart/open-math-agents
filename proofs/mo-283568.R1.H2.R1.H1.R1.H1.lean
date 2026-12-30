import OMAReductions.R_mo_283568_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
/-!
Sub-reduction of `mo-283568.R1.H2.R1.H1.R1.H1` (Single-chart Bonnet existence on stereographic
chart `(extChartAt (𝓡 2) p₀).source`).

We decompose single-chart Bonnet existence into three clean, independent modules:
- `H1`: Chart-level smoothness (`C²`), symmetry of the second fundamental form, and Gram-matrix
  compatibility `∂_j G = M_jᵀ G + G M_j` for the `3 × 3` Gauss-Weingarten matrices `gwMat B p₀ j`.
- `H2`: Chart-level Frobenius integrability `∂_1 M_0 - ∂_0 M_1 + M_1 M_0 - M_0 M_1 = 0` of
  `gwMat B p₀` (following from chart-invariance of the Gauss and Codazzi equations).
- `H3`: Global Linear Frobenius Theorem on `ℝ²` — any `C¹` integrable linear Pfaffian system
  `∂_0 E = E M_0`, `∂_1 E = E M_1` on `ℝ²` has a global `C²` solution matching any initial matrix `E₀`.

Inside this reduction file we prove unconditionally:
1. Gram-matrix conservation `(E y).adjoint * E y = G y` via a Sylvester-type linear ODE uniqueness
   argument along horizontal and vertical coordinate lines.
2. Curl-freeness `∂_1 e_0 = ∂_0 e_1` and global `C³` Poincaré integration of `(e_0, e_1)` into
   `F_E2 : E2 → E3` via an explicit L-shaped path integral.
3. Pullback of `(F_E2, N_E2)` along `extChartAt (𝓡 2) p₀` to obtain `(F_loc, N_loc)` on
   `(extChartAt (𝓡 2) p₀).source` satisfying all regularity, isometry, unit-normal, Weingarten,
   and initial-value conditions.
-/

namespace OMA.R_mo_283568_R1_H2_R1_H1_R1_H1_R1

open OMA.S_mo_283568 OMA.R_mo_283568_R1_H2_R1_H1_R1 Bundle MeasureTheory Filter Topology
open scoped Bundle ContDiff Manifold

/-- Pillar 1: Chart-level `C²` regularity, symmetry of `sff = g * B`, and Gram-matrix
compatibility `∂_j G = M_jᵀ G + G M_j` for the `3 × 3` Gauss-Weingarten matrices in chart `p₀`. -/
def H1 : Prop :=
  ∀ [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    [IsContMDiffRiemannianBundle (𝓡 2) ∞ E2 (fun x : S2 => TangentSpace (𝓡 2) x)]
    (B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p),
    IsIntrinsicShapeOperator B →
    ∀ (p₀ : S2),
      let sff : E2 → Matrix (Fin 2) (Fin 2) ℝ := fun y => metricInChart p₀ y * endomInChart B p₀ y
      let gw : Fin 2 → E2 → Matrix (Fin 3) (Fin 3) ℝ := fun j y =>
        Matrix.of fun r c =>
          match r, c with
          | ⟨0, _⟩, ⟨0, _⟩ => christoffelInChart p₀ 0 0 j y
          | ⟨0, _⟩, ⟨1, _⟩ => christoffelInChart p₀ 0 1 j y
          | ⟨0, _⟩, ⟨2, _⟩ => endomInChart B p₀ y 0 j
          | ⟨1, _⟩, ⟨0, _⟩ => christoffelInChart p₀ 1 0 j y
          | ⟨1, _⟩, ⟨1, _⟩ => christoffelInChart p₀ 1 1 j y
          | ⟨1, _⟩, ⟨2, _⟩ => endomInChart B p₀ y 1 j
          | ⟨2, _⟩, ⟨0, _⟩ => -sff y 0 j
          | ⟨2, _⟩, ⟨1, _⟩ => -sff y 1 j
          | ⟨2, _⟩, ⟨2, _⟩ => 0
      let gram : E2 → Matrix (Fin 3) (Fin 3) ℝ := fun y =>
        Matrix.of fun r c =>
          match r, c with
          | ⟨0, _⟩, ⟨0, _⟩ => metricInChart p₀ y 0 0
          | ⟨0, _⟩, ⟨1, _⟩ => metricInChart p₀ y 0 1
          | ⟨1, _⟩, ⟨0, _⟩ => metricInChart p₀ y 1 0
          | ⟨1, _⟩, ⟨1, _⟩ => metricInChart p₀ y 1 1
          | ⟨2, _⟩, ⟨2, _⟩ => 1
          | _, _ => 0
      (∀ (j : Fin 2) (r c : Fin 3), ContDiff ℝ 2 (fun y : E2 => gw j y r c)) ∧
      (∀ (r c : Fin 3), ContDiff ℝ 2 (fun y : E2 => gram y r c)) ∧
      (∀ y : E2, sff y 0 1 = sff y 1 0) ∧
      (∀ (j : Fin 2) (y : E2),
        Matrix.of (fun r c => partialDeriv2 (fun z => gram z r c) j y) =
          (gw j y).transpose * gram y + gram y * gw j y)

/-- Pillar 2: Chart-level Frobenius integrability `∂_1 M_0 - ∂_0 M_1 + M_1 M_0 - M_0 M_1 = 0`
of the Gauss-Weingarten matrices in chart `p₀` (from chart invariance of Gauss-Codazzi). -/
def H2 : Prop :=
  ∀ [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    [IsContMDiffRiemannianBundle (𝓡 2) ∞ E2 (fun x : S2 => TangentSpace (𝓡 2) x)]
    (B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p),
    IsIntrinsicShapeOperator B →
    ∀ (p₀ : S2) (y : E2),
      let sff : E2 → Matrix (Fin 2) (Fin 2) ℝ := fun z => metricInChart p₀ z * endomInChart B p₀ z
      let gw : Fin 2 → E2 → Matrix (Fin 3) (Fin 3) ℝ := fun j z =>
        Matrix.of fun r c =>
          match r, c with
          | ⟨0, _⟩, ⟨0, _⟩ => christoffelInChart p₀ 0 0 j z
          | ⟨0, _⟩, ⟨1, _⟩ => christoffelInChart p₀ 0 1 j z
          | ⟨0, _⟩, ⟨2, _⟩ => endomInChart B p₀ z 0 j
          | ⟨1, _⟩, ⟨0, _⟩ => christoffelInChart p₀ 1 0 j z
          | ⟨1, _⟩, ⟨1, _⟩ => christoffelInChart p₀ 1 1 j z
          | ⟨1, _⟩, ⟨2, _⟩ => endomInChart B p₀ z 1 j
          | ⟨2, _⟩, ⟨0, _⟩ => -sff z 0 j
          | ⟨2, _⟩, ⟨1, _⟩ => -sff z 1 j
          | ⟨2, _⟩, ⟨2, _⟩ => 0
      Matrix.of (fun r c => partialDeriv2 (fun z => gw 0 z r c) 1 y) -
      Matrix.of (fun r c => partialDeriv2 (fun z => gw 1 z r c) 0 y) +
      gw 1 y * gw 0 y -
      gw 0 y * gw 1 y = 0

/-- Pillar 3 (Global Linear Frobenius Theorem on `ℝ²`): any `C¹` integrable linear Pfaffian system
`∂_0 E = E M_0`, `∂_1 E = E M_1` on `ℝ²` has a global `C²` solution matching any initial data
`E y₀ = E₀`. -/
def H3 : Prop :=
  ∀ (M0 M1 : E2 → E3 →L[ℝ] E3),
    ContDiff ℝ 1 M0 → ContDiff ℝ 1 M1 →
    (∀ y : E2,
      fderiv ℝ M0 y (basisVec2 1) - fderiv ℝ M1 y (basisVec2 0) +
        M1 y * M0 y - M0 y * M1 y = 0) →
    ∀ (y₀ : E2) (E₀ : E3 →L[ℝ] E3),
      ∃ E : E2 → E3 →L[ℝ] E3,
        ContDiff ℝ 2 E ∧
        E y₀ = E₀ ∧
        (∀ y : E2, fderiv ℝ E y (basisVec2 0) = E y * M0 y) ∧
        (∀ y : E2, fderiv ℝ E y (basisVec2 1) = E y * M1 y)

section Helpers

private abbrev Mat3 := E3 →L[ℝ] E3

private noncomputable def sffInChart
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    (B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p)
    (p₀ : S2) (y : E2) : Matrix (Fin 2) (Fin 2) ℝ :=
  metricInChart p₀ y * endomInChart B p₀ y

private noncomputable def gwMat
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    (B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p)
    (p₀ : S2) (j : Fin 2) (y : E2) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun r c =>
    match r, c with
    | ⟨0, _⟩, ⟨0, _⟩ => christoffelInChart p₀ 0 0 j y
    | ⟨0, _⟩, ⟨1, _⟩ => christoffelInChart p₀ 0 1 j y
    | ⟨0, _⟩, ⟨2, _⟩ => endomInChart B p₀ y 0 j
    | ⟨1, _⟩, ⟨0, _⟩ => christoffelInChart p₀ 1 0 j y
    | ⟨1, _⟩, ⟨1, _⟩ => christoffelInChart p₀ 1 1 j y
    | ⟨1, _⟩, ⟨2, _⟩ => endomInChart B p₀ y 1 j
    | ⟨2, _⟩, ⟨0, _⟩ => -sffInChart B p₀ y 0 j
    | ⟨2, _⟩, ⟨1, _⟩ => -sffInChart B p₀ y 1 j
    | ⟨2, _⟩, ⟨2, _⟩ => 0

private noncomputable def gramMat
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    (p₀ : S2) (y : E2) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun r c =>
    match r, c with
    | ⟨0, _⟩, ⟨0, _⟩ => metricInChart p₀ y 0 0
    | ⟨0, _⟩, ⟨1, _⟩ => metricInChart p₀ y 0 1
    | ⟨1, _⟩, ⟨0, _⟩ => metricInChart p₀ y 1 0
    | ⟨1, _⟩, ⟨1, _⟩ => metricInChart p₀ y 1 1
    | ⟨2, _⟩, ⟨2, _⟩ => 1
    | _, _ => 0

private noncomputable def toE2 (u v : ℝ) : E2 :=
  u • basisVec2 0 + v • basisVec2 1

private lemma toE2_apply_zero (u v : ℝ) : toE2 u v 0 = u := by
  simp [toE2, basisVec2]

private lemma toE2_apply_one (u v : ℝ) : toE2 u v 1 = v := by
  simp [toE2, basisVec2]

private lemma toE2_eta (y : E2) : toE2 (y 0) (y 1) = y := by
  ext i
  fin_cases i
  · exact toE2_apply_zero (y 0) (y 1)
  · exact toE2_apply_one (y 0) (y 1)

private lemma continuous_toE2 : Continuous (fun p : ℝ × ℝ => toE2 p.1 p.2) := by
  unfold toE2
  fun_prop

private lemma hasDerivAt_toE2_fst (u v : ℝ) :
    HasDerivAt (fun s => toE2 s v) (basisVec2 0) u := by
  have h1 : HasDerivAt (fun s : ℝ => s • basisVec2 0) ((1 : ℝ) • basisVec2 0) u :=
    (hasDerivAt_id u).smul_const (basisVec2 0)
  simpa [toE2] using h1.add_const (v • basisVec2 1)

private lemma hasDerivAt_toE2_snd (u v : ℝ) :
    HasDerivAt (fun t => toE2 u t) (basisVec2 1) v := by
  have h1 : HasDerivAt (fun t : ℝ => t • basisVec2 1) ((1 : ℝ) • basisVec2 1) v :=
    (hasDerivAt_id v).smul_const (basisVec2 1)
  simpa [toE2] using h1.const_add (u • basisVec2 0)

private lemma abs_coord_le_norm_E2 (h : E2) (i : Fin 2) : |h i| ≤ ‖h‖ := by
  have h1 := PiLp.norm_apply_le h i
  simpa [Real.norm_eq_abs] using h1

private lemma norm_toE2_le (u v : ℝ) : ‖toE2 u v‖ ≤ |u| + |v| := by
  unfold toE2
  calc ‖u • basisVec2 0 + v • basisVec2 1‖
      ≤ ‖u • basisVec2 0‖ + ‖v • basisVec2 1‖ := norm_add_le _ _
    _ = |u| * ‖basisVec2 0‖ + |v| * ‖basisVec2 1‖ := by simp [norm_smul, Real.norm_eq_abs]
    _ = |u| + |v| := by simp [basisVec2]

private lemma hasFDerivAt_of_continuous_partials {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f D0 D1 : E2 → F} (y : E2)
    (hD0_cont : ContinuousAt D0 y)
    (h0 : ∀ u v : ℝ, HasDerivAt (fun s => f (toE2 s v)) (D0 (toE2 u v)) u)
    (h1 : HasDerivAt (fun t => f (toE2 (y 0) t)) (D1 y) (y 1)) :
    HasFDerivAt f
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight (D0 y)) +
       ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight (D1 y))) y := by
  let L : E2 →L[ℝ] F :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight (D0 y) +
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight (D1 y)
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hD0_ball : ∀ᶠ z in 𝓝 y, ‖D0 z - D0 y‖ ≤ c / 2 := by
    have hlt := Metric.tendsto_nhds.mp hD0_cont.tendsto (c / 2) (by linarith)
    filter_upwards [hlt] with z hz
    rw [dist_eq_norm] at hz
    exact hz.le
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.eventually_nhds_iff.mp hD0_ball
  have h1_o := (hasDerivAt_iff_isLittleO_nhds_zero.mp h1)
  rw [Asymptotics.isLittleO_iff] at h1_o
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.eventually_nhds_iff.mp (h1_o (by linarith : 0 < c / 2))
  refine Metric.eventually_nhds_iff.mpr ⟨min (δ₁ / 2) δ₂, lt_min (by linarith) hδ₂, ?_⟩
  intro h hh
  rw [dist_zero_right] at hh
  have hh1 : ‖h‖ < δ₁ / 2 := hh.trans_le (min_le_left _ _)
  have hh2 : ‖h‖ < δ₂ := hh.trans_le (min_le_right _ _)
  have hL : L h = h 0 • D0 y + h 1 • D1 y := rfl
  have hyh : y + h = toE2 (y 0 + h 0) (y 1 + h 1) := by
    ext i; fin_cases i
    · simp [toE2_apply_zero]
    · simp [toE2_apply_one]
  have hy_f : f y = f (toE2 (y 0) (y 1)) := by rw [toE2_eta]
  have hsplit : f (y + h) - f y - L h =
      ((f (toE2 (y 0 + h 0) (y 1 + h 1)) - (y 0 + h 0) • D0 y) -
       (f (toE2 (y 0) (y 1 + h 1)) - (y 0) • D0 y)) +
      (f (toE2 (y 0) (y 1 + h 1)) - f (toE2 (y 0) (y 1)) - h 1 • D1 y) := by
    rw [hyh, hy_f, hL, add_smul]; abel
  let g : ℝ → F := fun s => f (toE2 s (y 1 + h 1)) - s • D0 y
  have hg_diff : ∀ s ∈ Set.uIcc (y 0) (y 0 + h 0),
      HasDerivAt g (D0 (toE2 s (y 1 + h 1)) - D0 y) s := by
    intro s _
    have hs1 := h0 s (y 1 + h 1)
    have hs2 : HasDerivAt (fun r : ℝ => r • D0 y) (D0 y) s := by
      simpa using (hasDerivAt_id s).smul_const (D0 y)
    exact hs1.fun_sub hs2
  have hg_bound : ∀ s ∈ Set.uIcc (y 0) (y 0 + h 0),
      ‖D0 (toE2 s (y 1 + h 1)) - D0 y‖ ≤ c / 2 := by
    intro s hs
    apply hball₁
    rw [dist_eq_norm]
    have hdiff : toE2 s (y 1 + h 1) - y = toE2 (s - y 0) (h 1) := by
      ext i; fin_cases i
      · simp [toE2_apply_zero]
      · simp [toE2_apply_one]
    rw [hdiff]
    have hs_dist : |s - y 0| ≤ |h 0| := by
      rcases le_total (y 0) (y 0 + h 0) with hle | hle
      · rw [Set.uIcc_of_le hle] at hs
        rw [abs_of_nonneg (by linarith [hs.1]), abs_of_nonneg (by linarith)]
        linarith [hs.2]
      · rw [Set.uIcc_of_ge hle] at hs
        rw [abs_of_nonpos (by linarith [hs.2]), abs_of_nonpos (by linarith)]
        linarith [hs.1]
    calc ‖toE2 (s - y 0) (h 1)‖ ≤ |s - y 0| + |h 1| := norm_toE2_le _ _
      _ ≤ |h 0| + |h 1| := by linarith
      _ ≤ ‖h‖ + ‖h‖ := add_le_add (abs_coord_le_norm_E2 h 0) (abs_coord_le_norm_E2 h 1)
      _ < δ₁ := by linarith
  have hpart1 : ‖g (y 0 + h 0) - g (y 0)‖ ≤ (c / 2) * |h 0| := by
    have hconv : Convex ℝ (Set.uIcc (y 0) (y 0 + h 0)) := convex_uIcc _ _
    have h1' := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := g) (f' := fun s => D0 (toE2 s (y 1 + h 1)) - D0 y)
      (fun s hs => (hg_diff s hs).hasDerivWithinAt) hg_bound hconv
      Set.left_mem_uIcc Set.right_mem_uIcc
    simpa [Real.norm_eq_abs] using h1'
  have hpart2 : ‖f (toE2 (y 0) (y 1 + h 1)) - f (toE2 (y 0) (y 1)) - h 1 • D1 y‖ ≤
      (c / 2) * |h 1| := by
    have hdist : dist (h 1) 0 < δ₂ := by
      rw [dist_zero_right, Real.norm_eq_abs]
      exact (abs_coord_le_norm_E2 h 1).trans_lt hh2
    simpa [Real.norm_eq_abs] using hball₂ hdist
  rw [hsplit]
  calc ‖(g (y 0 + h 0) - g (y 0)) +
          (f (toE2 (y 0) (y 1 + h 1)) - f (toE2 (y 0) (y 1)) - h 1 • D1 y)‖
      ≤ ‖g (y 0 + h 0) - g (y 0)‖ +
          ‖f (toE2 (y 0) (y 1 + h 1)) - f (toE2 (y 0) (y 1)) - h 1 • D1 y‖ := norm_add_le _ _
    _ ≤ (c / 2) * |h 0| + (c / 2) * |h 1| := add_le_add hpart1 hpart2
    _ ≤ (c / 2) * ‖h‖ + (c / 2) * ‖h‖ := by
        gcongr
        · exact abs_coord_le_norm_E2 h 0
        · exact abs_coord_le_norm_E2 h 1
    _ = c * ‖h‖ := by ring

private noncomputable def mat3FrobSq (A : Mat3) : ℝ :=
  ∑ j : Fin 3, ‖A (basisVec3 j)‖ ^ 2

private lemma mat3FrobSq_nonneg (A : Mat3) : 0 ≤ mat3FrobSq A :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma mat3FrobSq_eq_zero_iff (A : Mat3) : mat3FrobSq A = 0 ↔ A = 0 := by
  constructor
  · intro h
    have hcol : ∀ j : Fin 3, A (basisVec3 j) = 0 := by
      intro j
      have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ =>
        sq_nonneg ‖A (basisVec3 k)‖)).mp h j (Finset.mem_univ j)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hj)
    refine ContinuousLinearMap.ext fun v => ?_
    have hv : v = v 0 • basisVec3 0 + v 1 • basisVec3 1 + v 2 • basisVec3 2 := by
      ext k; fin_cases k <;> simp [basisVec3]
    rw [hv]
    simp [map_add, map_smul, hcol]
  · rintro rfl
    simp [mat3FrobSq]

private lemma mat3_inner_mul_le (A M : Mat3) :
    ∑ j : Fin 3, inner ℝ (A (basisVec3 j)) ((A * M) (basisVec3 j)) ≤
      3 * ‖M‖ * mat3FrobSq A := by
  have h1 : ∀ j : Fin 3, (A * M) (basisVec3 j) =
      ∑ k : Fin 3, (M (basisVec3 j) k) • A (basisVec3 k) := by
    intro j
    have hMj : M (basisVec3 j) = ∑ k : Fin 3, (M (basisVec3 j) k) • basisVec3 k := by
      ext r; fin_cases r <;> simp [basisVec3, Fin.sum_univ_three]
    change A (M (basisVec3 j)) = _
    conv_lhs => rw [hMj]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => map_smul A _ _
  have hsum : ∑ j : Fin 3, inner ℝ (A (basisVec3 j)) ((A * M) (basisVec3 j)) =
      ∑ j : Fin 3, ∑ k : Fin 3,
        (M (basisVec3 j) k) * inner ℝ (A (basisVec3 j)) (A (basisVec3 k)) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [h1 j, inner_sum]
    refine Finset.sum_congr rfl fun k _ => by rw [real_inner_smul_right]
  rw [hsum]
  have hle : ∑ j : Fin 3, ∑ k : Fin 3,
      (M (basisVec3 j) k) * inner ℝ (A (basisVec3 j)) (A (basisVec3 k)) ≤
      ∑ j : Fin 3, ∑ k : Fin 3,
        ‖M‖ * (‖A (basisVec3 j)‖ ^ 2 + ‖A (basisVec3 k)‖ ^ 2) / 2 := by
    refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
    have hMkj : |M (basisVec3 j) k| ≤ ‖M‖ := by
      have h_a : |M (basisVec3 j) k| ≤ ‖M (basisVec3 j)‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (M (basisVec3 j)) k
      have h_b : ‖M (basisVec3 j)‖ ≤ ‖M‖ * ‖basisVec3 j‖ := M.le_opNorm _
      have h_c : ‖basisVec3 j‖ = 1 := by simp [basisVec3]
      rw [h_c, mul_one] at h_b
      linarith
    have hcs : |inner ℝ (A (basisVec3 j)) (A (basisVec3 k))| ≤
        ‖A (basisVec3 j)‖ * ‖A (basisVec3 k)‖ := abs_real_inner_le_norm _ _
    have hterm : M (basisVec3 j) k * inner ℝ (A (basisVec3 j)) (A (basisVec3 k)) ≤
        |M (basisVec3 j) k| * |inner ℝ (A (basisVec3 j)) (A (basisVec3 k))| := by
      calc _ ≤ |M (basisVec3 j) k * inner ℝ (A (basisVec3 j)) (A (basisVec3 k))| := le_abs_self _
        _ = _ := abs_mul _ _
    have hprod : |M (basisVec3 j) k| * |inner ℝ (A (basisVec3 j)) (A (basisVec3 k))| ≤
        ‖M‖ * (‖A (basisVec3 j)‖ * ‖A (basisVec3 k)‖) := by gcongr
    have ham : ‖A (basisVec3 j)‖ * ‖A (basisVec3 k)‖ ≤
        (‖A (basisVec3 j)‖ ^ 2 + ‖A (basisVec3 k)‖ ^ 2) / 2 := by
      nlinarith [sq_nonneg (‖A (basisVec3 j)‖ - ‖A (basisVec3 k)‖)]
    have hMnn : 0 ≤ ‖M‖ := norm_nonneg M
    nlinarith
  refine hle.trans (le_of_eq ?_)
  unfold mat3FrobSq
  simp [Fin.sum_univ_three]
  ring

private noncomputable def matToCLM (M : Matrix (Fin 3) (Fin 3) ℝ) : Mat3 :=
  ∑ i : Fin 3, ∑ j : Fin 3,
    M i j • (EuclideanSpace.proj (𝕜 := ℝ) j).smulRight (basisVec3 i)

private lemma matToCLM_basis (M : Matrix (Fin 3) (Fin 3) ℝ) (j : Fin 3) :
    matToCLM M (basisVec3 j) = ∑ i : Fin 3, M i j • basisVec3 i := by
  unfold matToCLM
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.smulRight_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single j]
  · simp [basisVec3]
  · intro k _ hkj
    simp [basisVec3, hkj.symm]
  · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma matToCLM_inner_basis (M : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    inner ℝ (basisVec3 i) (matToCLM M (basisVec3 j)) = M i j := by
  rw [matToCLM_basis, inner_sum]
  rw [Finset.sum_eq_single i]
  · rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    simp [basisVec3]
  · intro k _ hki
    rw [real_inner_smul_right]
    have h0 : inner ℝ (basisVec3 i) (basisVec3 k) = 0 := by
      simp [basisVec3, EuclideanSpace.inner_single_left, hki.symm]
    rw [h0, mul_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma matToCLM_add (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    matToCLM (A + B) = matToCLM A + matToCLM B := by
  refine ContinuousLinearMap.ext fun v => ?_
  have hv : v = ∑ j : Fin 3, v j • basisVec3 j := by
    ext r; fin_cases r <;> simp [basisVec3, Fin.sum_univ_three]
  rw [hv, map_sum, ContinuousLinearMap.add_apply, map_sum, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, map_smul, map_smul, ← smul_add]
  congr 1
  rw [matToCLM_basis, matToCLM_basis, matToCLM_basis, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.add_apply, add_smul]

private lemma matToCLM_sub (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    matToCLM (A - B) = matToCLM A - matToCLM B := by
  have h := matToCLM_add (A - B) B
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

private lemma matToCLM_zero : matToCLM (0 : Matrix (Fin 3) (Fin 3) ℝ) = 0 := by
  refine ContinuousLinearMap.ext fun v => ?_
  have hv : v = ∑ j : Fin 3, v j • basisVec3 j := by
    ext r; fin_cases r <;> simp [basisVec3, Fin.sum_univ_three]
  rw [hv, map_sum, ContinuousLinearMap.zero_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [map_smul, matToCLM_basis]
  simp

private lemma matToCLM_mul (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    matToCLM (A * B) = matToCLM A * matToCLM B := by
  refine ContinuousLinearMap.ext fun v => ?_
  have hv : v = ∑ j : Fin 3, v j • basisVec3 j := by
    ext r; fin_cases r <;> simp [basisVec3, Fin.sum_univ_three]
  conv_lhs => rw [hv]
  conv_rhs => rw [hv]
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun j _ => congr_arg (fun w : E3 => v j • w) ?_
  change matToCLM (A * B) (basisVec3 j) = matToCLM A (matToCLM B (basisVec3 j))
  rw [matToCLM_basis, matToCLM_basis, map_sum]
  simp_rw [map_smul, matToCLM_basis, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_apply, Finset.sum_smul]
  refine Finset.sum_congr rfl fun k _ => by rw [smul_smul, mul_comm]

private lemma matToCLM_transpose (A : Matrix (Fin 3) (Fin 3) ℝ) :
    matToCLM A.transpose = (matToCLM A).adjoint := by
  refine ContinuousLinearMap.ext fun v => ext_inner_left ℝ fun u => ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  have hu : u = ∑ i : Fin 3, u i • basisVec3 i := by
    ext r; fin_cases r <;> simp [basisVec3, Fin.sum_univ_three]
  have hv : v = ∑ j : Fin 3, v j • basisVec3 j := by
    ext r; fin_cases r <;> simp [basisVec3, Fin.sum_univ_three]
  rw [hu, hv]
  simp only [map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
    congr_arg (fun r : ℝ => v j * (u i * r)) ?_
  rw [matToCLM_inner_basis A.transpose i j, real_inner_comm, matToCLM_inner_basis A j i]
  rfl

private lemma matToCLM_contDiff {n : WithTop ℕ∞} {f : E2 → Matrix (Fin 3) (Fin 3) ℝ}
    (hf : ∀ i j : Fin 3, ContDiff ℝ n (fun y => f y i j)) :
    ContDiff ℝ n (fun y => matToCLM (f y)) := by
  unfold matToCLM
  exact ContDiff.sum fun i _ => ContDiff.sum fun j _ =>
    (hf i j).smul contDiff_const

private lemma matToCLM_fderiv {f : E2 → Matrix (Fin 3) (Fin 3) ℝ} (y : E2) (v : E2)
    (hf : ∀ i j : Fin 3, DifferentiableAt ℝ (fun z => f z i j) y) :
    fderiv ℝ (fun z => matToCLM (f z)) y v =
      matToCLM (Matrix.of fun i j => fderiv ℝ (fun z => f z i j) y v) := by
  have hhas : HasFDerivAt (fun z => matToCLM (f z))
      (∑ i : Fin 3, ∑ j : Fin 3,
        (fderiv ℝ (fun z => f z i j) y).smulRight
          ((EuclideanSpace.proj (𝕜 := ℝ) j).smulRight (basisVec3 i))) y := by
    unfold matToCLM
    refine HasFDerivAt.fun_sum fun i _ => HasFDerivAt.fun_sum fun j _ => ?_
    exact (hf i j).hasFDerivAt.smul_const ((EuclideanSpace.proj (𝕜 := ℝ) j).smulRight (basisVec3 i))
  rw [hhas.fderiv]
  simp [matToCLM]

private lemma clm_adjoint_mul (A B : Mat3) : (A * B).adjoint = B.adjoint * A.adjoint := by
  refine ContinuousLinearMap.ext fun w => ext_inner_left ℝ fun z => ?_
  change inner ℝ z ((A.comp B).adjoint w) = inner ℝ z (B.adjoint (A.adjoint w))
  rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.adjoint_inner_right]
  rfl

private lemma mat3_sylvester_ode_unique_right {H M : ℝ → Mat3} (hM : Continuous M)
    (hH : ∀ t : ℝ, HasDerivAt H ((M t).adjoint * H t + H t * M t) t)
    {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) (h0 : H t₀ = 0) : H t₁ = 0 := by
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := t₀) (b := t₁)).exists_bound_of_continuousOn hM.continuousOn
  let K' : ℝ := max K 0
  have hK' : ∀ t ∈ Set.Icc t₀ t₁, ‖M t‖ ≤ K' := fun t ht => (hK t ht).trans (le_max_left K 0)
  let φ : ℝ → ℝ := fun t => Real.exp (-12 * K' * t) * mat3FrobSq (H t)
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ
      (Real.exp (-12 * K' * t) *
        (-12 * K' * mat3FrobSq (H t) +
          2 * ∑ j : Fin 3,
            inner ℝ (H t (basisVec3 j)) (((M t).adjoint * H t + H t * M t) (basisVec3 j)))) t := by
    intro t
    have hexp : HasDerivAt (fun s => Real.exp (-12 * K' * s))
        (Real.exp (-12 * K' * t) * (-12 * K')) t := by
      have hlin : HasDerivAt (fun s : ℝ => -12 * K' * s) (-12 * K') t := by
        simpa using (hasDerivAt_id t).const_mul (-12 * K')
      exact hlin.exp
    have hfrob : HasDerivAt (fun s => mat3FrobSq (H s))
        (2 * ∑ j : Fin 3,
          inner ℝ (H t (basisVec3 j)) (((M t).adjoint * H t + H t * M t) (basisVec3 j))) t := by
      unfold mat3FrobSq
      have hterm : ∀ j : Fin 3, HasDerivAt (fun s => ‖H s (basisVec3 j)‖ ^ 2)
          (2 * inner ℝ (H t (basisVec3 j)) (((M t).adjoint * H t + H t * M t) (basisVec3 j))) t := by
        intro j
        have hj : HasDerivAt (fun s => H s (basisVec3 j))
            (((M t).adjoint * H t + H t * M t) (basisVec3 j)) t :=
          (ContinuousLinearMap.apply ℝ E3 (basisVec3 j)).hasFDerivAt.comp_hasDerivAt t (hH t)
        have hinner := hj.inner ℝ hj
        have hfun : (fun s => ‖H s (basisVec3 j)‖ ^ 2) =
            fun s => inner ℝ (H s (basisVec3 j)) (H s (basisVec3 j)) := by
          funext s; rw [real_inner_self_eq_norm_sq]
        rw [hfun]
        refine hinner.congr_deriv ?_
        rw [real_inner_comm (((M t).adjoint * H t + H t * M t) (basisVec3 j)) (H t (basisVec3 j))]
        ring
      have hsum : HasDerivAt (fun s => ∑ j : Fin 3, ‖H s (basisVec3 j)‖ ^ 2)
          (∑ j : Fin 3,
            2 * inner ℝ (H t (basisVec3 j)) (((M t).adjoint * H t + H t * M t) (basisVec3 j))) t :=
        HasDerivAt.fun_sum fun j _ => hterm j
      exact hsum.congr_deriv (Finset.mul_sum _ _ _).symm
    refine (hexp.fun_mul hfrob).congr_deriv ?_
    ring
  have hφ_anti : AntitoneOn φ (Set.Icc t₀ t₁) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc t₀ t₁)
      (fun t _ => (hφ_deriv t).continuousAt.continuousWithinAt)
      (fun t _ => (hφ_deriv t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [(hφ_deriv t).deriv]
    have htIcc : t ∈ Set.Icc t₀ t₁ := interior_subset ht
    have hMle : ‖M t‖ ≤ K' := hK' t htIcc
    have hin1 : ∑ j : Fin 3,
        inner ℝ (H t (basisVec3 j)) (((M t).adjoint * H t) (basisVec3 j)) ≤
        ‖M t‖ * mat3FrobSq (H t) := by
      unfold mat3FrobSq
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      change inner ℝ (H t (basisVec3 j)) ((M t).adjoint (H t (basisVec3 j))) ≤ _
      rw [ContinuousLinearMap.adjoint_inner_right]
      calc inner ℝ (M t (H t (basisVec3 j))) (H t (basisVec3 j))
          ≤ |inner ℝ (M t (H t (basisVec3 j))) (H t (basisVec3 j))| := le_abs_self _
        _ ≤ ‖M t (H t (basisVec3 j))‖ * ‖H t (basisVec3 j)‖ := abs_real_inner_le_norm _ _
        _ ≤ (‖M t‖ * ‖H t (basisVec3 j)‖) * ‖H t (basisVec3 j)‖ := by
            gcongr; exact (M t).le_opNorm _
        _ = ‖M t‖ * ‖H t (basisVec3 j)‖ ^ 2 := by ring
    have hin2 := mat3_inner_mul_le (H t) (M t)
    have hsplit : ∑ j : Fin 3,
        inner ℝ (H t (basisVec3 j)) (((M t).adjoint * H t + H t * M t) (basisVec3 j)) =
        (∑ j : Fin 3, inner ℝ (H t (basisVec3 j)) (((M t).adjoint * H t) (basisVec3 j))) +
        (∑ j : Fin 3, inner ℝ (H t (basisVec3 j)) ((H t * M t) (basisVec3 j))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by rw [add_apply, inner_add_right]
    rw [hsplit]
    have hnn := mat3FrobSq_nonneg (H t)
    have hexp_pos : 0 ≤ Real.exp (-12 * K' * t) := (Real.exp_pos _).le
    refine mul_nonpos_of_nonneg_of_nonpos hexp_pos ?_
    nlinarith [norm_nonneg (M t)]
  have hφ_le : φ t₁ ≤ φ t₀ := hφ_anti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  have hφ0 : φ t₀ = 0 := by simp [φ, h0, mat3FrobSq]
  have hφ1_nn : 0 ≤ φ t₁ := mul_nonneg (Real.exp_pos _).le (mat3FrobSq_nonneg (H t₁))
  have hφ1_eq : φ t₁ = 0 := le_antisymm (hφ_le.trans_eq hφ0) hφ1_nn
  have hfrob0 : mat3FrobSq (H t₁) = 0 := by
    rcases mul_eq_zero.mp hφ1_eq with hexp | h
    · exact absurd hexp (Real.exp_pos _).ne'
    · exact h
  exact (mat3FrobSq_eq_zero_iff (H t₁)).mp hfrob0

private lemma mat3_sylvester_ode_unique {H M : ℝ → Mat3} (hM : Continuous M)
    (hH : ∀ t : ℝ, HasDerivAt H ((M t).adjoint * H t + H t * M t) t)
    (t₀ : ℝ) (h0 : H t₀ = 0) : ∀ t : ℝ, H t = 0 := by
  intro t
  rcases le_total t₀ t with hle | hle
  · exact mat3_sylvester_ode_unique_right hM hH hle h0
  · let H' : ℝ → Mat3 := fun s => H (-s)
    let M' : ℝ → Mat3 := fun s => -(M (-s))
    have hM' : Continuous M' := (hM.comp continuous_neg).neg
    have hH' : ∀ s : ℝ, HasDerivAt H' ((M' s).adjoint * H' s + H' s * M' s) s := by
      intro s
      have hcomp : HasDerivAt H'
          ((-1 : ℝ) • ((M (-s)).adjoint * H (-s) + H (-s) * M (-s))) s :=
        (hH (-s)).scomp s (hasDerivAt_neg s)
      refine hcomp.congr_deriv ?_
      refine ContinuousLinearMap.ext fun v => ?_
      simp [H', M', map_neg]
    have h0' : H' (-t₀) = 0 := by simp [H', h0]
    have hres := mat3_sylvester_ode_unique_right hM' hH' (neg_le_neg hle) h0'
    simpa [H'] using hres

private lemma hasDerivAt_adjoint {f : ℝ → Mat3} {f' : Mat3} {t : ℝ}
    (hf : HasDerivAt f f' t) : HasDerivAt (fun s => (f s).adjoint) f'.adjoint t := by
  let adjL : Mat3 →L[ℝ] Mat3 :=
    LinearMap.toContinuousLinearMap
      { toFun := fun A => A.adjoint
        map_add' := fun A B => map_add ContinuousLinearMap.adjoint A B
        map_smul' := fun r A => by simp }
  exact adjL.hasFDerivAt.comp_hasDerivAt t hf

private lemma frame_gram_conserved
    (M0 M1 G E : E2 → Mat3)
    (hM0 : ContDiff ℝ 2 M0) (hM1 : ContDiff ℝ 2 M1)
    (hG : ContDiff ℝ 2 G) (hE : ContDiff ℝ 2 E)
    (hE_d0 : ∀ y : E2, fderiv ℝ E y (basisVec2 0) = E y * M0 y)
    (hE_d1 : ∀ y : E2, fderiv ℝ E y (basisVec2 1) = E y * M1 y)
    (hG_d0 : ∀ y : E2, fderiv ℝ G y (basisVec2 0) = (M0 y).adjoint * G y + G y * M0 y)
    (hG_d1 : ∀ y : E2, fderiv ℝ G y (basisVec2 1) = (M1 y).adjoint * G y + G y * M1 y)
    (y₀ : E2) (hinit : (E y₀).adjoint * E y₀ = G y₀) :
    ∀ y : E2, (E y).adjoint * E y = G y := by
  let H : E2 → Mat3 := fun y => (E y).adjoint * E y - G y
  have hH0 : H y₀ = 0 := sub_eq_zero.mpr hinit
  have hH_du : ∀ u v : ℝ,
      HasDerivAt (fun s => H (toE2 s v))
        ((M0 (toE2 u v)).adjoint * H (toE2 u v) + H (toE2 u v) * M0 (toE2 u v)) u := by
    intro u v
    have hEd : HasDerivAt (fun s => E (toE2 s v)) (E (toE2 u v) * M0 (toE2 u v)) u := by
      have h1 := ((hE.differentiable (by norm_num) (toE2 u v)).hasFDerivAt).comp_hasDerivAt u
        (hasDerivAt_toE2_fst u v)
      exact h1.congr_deriv (hE_d0 (toE2 u v))
    have hGd : HasDerivAt (fun s => G (toE2 s v))
        ((M0 (toE2 u v)).adjoint * G (toE2 u v) + G (toE2 u v) * M0 (toE2 u v)) u := by
      have h1 := ((hG.differentiable (by norm_num) (toE2 u v)).hasFDerivAt).comp_hasDerivAt u
        (hasDerivAt_toE2_fst u v)
      exact h1.congr_deriv (hG_d0 (toE2 u v))
    have hd := ((hasDerivAt_adjoint hEd).fun_mul hEd).fun_sub hGd
    refine hd.congr_deriv ?_
    rw [clm_adjoint_mul]
    dsimp only [H]
    rw [mul_sub, sub_mul, mul_assoc, mul_assoc]
    abel
  have hH_dv : ∀ u v : ℝ,
      HasDerivAt (fun t => H (toE2 u t))
        ((M1 (toE2 u v)).adjoint * H (toE2 u v) + H (toE2 u v) * M1 (toE2 u v)) v := by
    intro u v
    have hEd : HasDerivAt (fun t => E (toE2 u t)) (E (toE2 u v) * M1 (toE2 u v)) v := by
      have h1 := ((hE.differentiable (by norm_num) (toE2 u v)).hasFDerivAt).comp_hasDerivAt v
        (hasDerivAt_toE2_snd u v)
      exact h1.congr_deriv (hE_d1 (toE2 u v))
    have hGd : HasDerivAt (fun t => G (toE2 u t))
        ((M1 (toE2 u v)).adjoint * G (toE2 u v) + G (toE2 u v) * M1 (toE2 u v)) v := by
      have h1 := ((hG.differentiable (by norm_num) (toE2 u v)).hasFDerivAt).comp_hasDerivAt v
        (hasDerivAt_toE2_snd u v)
      exact h1.congr_deriv (hG_d1 (toE2 u v))
    have hd := ((hasDerivAt_adjoint hEd).fun_mul hEd).fun_sub hGd
    refine hd.congr_deriv ?_
    rw [clm_adjoint_mul]
    dsimp only [H]
    rw [mul_sub, sub_mul, mul_assoc, mul_assoc]
    abel
  have hH_line : ∀ u : ℝ, H (toE2 u (y₀ 1)) = 0 :=
    mat3_sylvester_ode_unique
      (hM0.continuous.comp (continuous_toE2.comp (continuous_id.prodMk continuous_const)))
      (fun s => hH_du s (y₀ 1)) (y₀ 0) (by simpa [toE2_eta] using hH0)
  intro y
  have hHy : H (toE2 (y 0) (y 1)) = 0 :=
    mat3_sylvester_ode_unique
      (hM1.continuous.comp (continuous_toE2.comp (continuous_const.prodMk continuous_id)))
      (fun t => hH_dv (y 0) t) (y₀ 1) (hH_line (y 0)) (y 1)
  rw [toE2_eta] at hHy
  exact sub_eq_zero.mp hHy

private lemma poincare_integrate_R2 (e0 e1 : E2 → E3)
    (he0 : ContDiff ℝ 2 e0) (he1 : ContDiff ℝ 2 e1)
    (hcurl : ∀ y : E2, fderiv ℝ e0 y (basisVec2 1) = fderiv ℝ e1 y (basisVec2 0))
    (y₀ : E2) (x₀ : E3) :
    ∃ F : E2 → E3,
      ContDiff ℝ 3 F ∧
      F y₀ = x₀ ∧
      (∀ y : E2, fderiv ℝ F y (basisVec2 0) = e0 y) ∧
      (∀ y : E2, fderiv ℝ F y (basisVec2 1) = e1 y) := by
  let u₀ := y₀ 0
  let v₀ := y₀ 1
  let F : E2 → E3 := fun y =>
    x₀ + (∫ s in u₀..(y 0), e0 (toE2 s v₀)) + (∫ t in v₀..(y 1), e1 (toE2 (y 0) t))
  have hF_init : F y₀ = x₀ := by simp [F, u₀, v₀]
  have hF_dv : ∀ u v : ℝ, HasDerivAt (fun t => F (toE2 u t)) (e1 (toE2 u v)) v := by
    intro u v
    have hfun : (fun t => F (toE2 u t)) =
        fun t => (x₀ + ∫ s in u₀..u, e0 (toE2 s v₀)) + ∫ r in v₀..t, e1 (toE2 u r) := by
      funext t; simp [F, toE2_apply_zero, toE2_apply_one]
    rw [hfun]
    have hcont : Continuous (fun r => e1 (toE2 u r)) :=
      he1.continuous.comp (continuous_toE2.comp (continuous_const.prodMk continuous_id))
    exact (intervalIntegral.integral_hasDerivAt_right
      (hcont.intervalIntegrable v₀ v)
      (hcont.stronglyMeasurableAtFilter volume (𝓝 v))
      hcont.continuousAt).const_add _
  have hF_du : ∀ u v : ℝ, HasDerivAt (fun s => F (toE2 s v)) (e0 (toE2 u v)) u := by
    intro u v
    have hfun : (fun s => F (toE2 s v)) =
        fun s => (x₀ + ∫ r in u₀..s, e0 (toE2 r v₀)) + ∫ t in v₀..v, e1 (toE2 s t) := by
      funext s; simp [F, toE2_apply_zero, toE2_apply_one]
    rw [hfun]
    have hcont0 : Continuous (fun r => e0 (toE2 r v₀)) :=
      he0.continuous.comp (continuous_toE2.comp (continuous_id.prodMk continuous_const))
    have hd1 : HasDerivAt (fun s => x₀ + ∫ r in u₀..s, e0 (toE2 r v₀)) (e0 (toE2 u v₀)) u :=
      (intervalIntegral.integral_hasDerivAt_right
        (hcont0.intervalIntegrable u₀ u)
        (hcont0.stronglyMeasurableAtFilter volume (𝓝 u))
        hcont0.continuousAt).const_add x₀
    let G : ℝ → ℝ → E3 := fun s t => e1 (toE2 s t)
    let G' : ℝ → ℝ → E3 := fun s t => fderiv ℝ e1 (toE2 s t) (basisVec2 0)
    have hG_cont : Continuous (fun p : ℝ × ℝ => G p.1 p.2) := he1.continuous.comp continuous_toE2
    have hG'_cont : Continuous (fun p : ℝ × ℝ => G' p.1 p.2) :=
      ((ContinuousLinearMap.apply ℝ E3 (basisVec2 0)).continuous.comp
        (he1.continuous_fderiv (by norm_num))).comp continuous_toE2
    obtain ⟨K, hK⟩ := ((isCompact_Icc (a := u - 1) (b := u + 1)).prod
      (isCompact_uIcc (a := v₀) (b := v))).exists_bound_of_continuousOn hG'_cont.continuousOn
    have hd2_int := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := G) (F' := G') (x₀ := u) (a := v₀) (b := v) (μ := volume)
      (s := Set.Ioo (u - 1) (u + 1)) (bound := fun _ => max K 0)
      (Ioo_mem_nhds (by linarith) (by linarith))
      (Filter.Eventually.of_forall fun x =>
        (hG_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      ((hG_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable v₀ v)
      ((hG'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun t ht x hx =>
        (hK (x, t) ⟨⟨hx.1.le, hx.2.le⟩, Set.uIoc_subset_uIcc ht⟩).trans (le_max_left K 0))
      intervalIntegrable_const
      (Filter.Eventually.of_forall fun t _ x _ =>
        ((he1.differentiable (by norm_num) (toE2 x t)).hasFDerivAt).comp_hasDerivAt x
          (hasDerivAt_toE2_fst x t))
    have hftc : ∫ t in v₀..v, G' u t = e0 (toE2 u v) - e0 (toE2 u v₀) := by
      have hderiv_e0 : ∀ t ∈ Set.uIcc v₀ v,
          HasDerivAt (fun r => e0 (toE2 u r)) (G' u t) t := by
        intro t _
        have h1 := ((he0.differentiable (by norm_num) (toE2 u t)).hasFDerivAt).comp_hasDerivAt t
          (hasDerivAt_toE2_snd u t)
        exact h1.congr_deriv (hcurl (toE2 u t))
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_e0
        ((hG'_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable v₀ v)
    have hsum := hd1.fun_add hd2_int.2
    refine hsum.congr_deriv ?_
    rw [hftc]
    abel
  have hF_fderiv : ∀ y : E2, HasFDerivAt F
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight (e0 y)) +
       ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight (e1 y))) y := by
    intro y
    refine hasFDerivAt_of_continuous_partials (D0 := e0) (D1 := e1) y
      he0.continuous.continuousAt hF_du ?_
    simpa [toE2_eta] using hF_dv (y 0) (y 1)
  have hF_d0 : ∀ y : E2, fderiv ℝ F y (basisVec2 0) = e0 y := by
    intro y; rw [(hF_fderiv y).fderiv]; simp [basisVec2]
  have hF_d1 : ∀ y : E2, fderiv ℝ F y (basisVec2 1) = e1 y := by
    intro y; rw [(hF_fderiv y).fderiv]; simp [basisVec2]
  have hF_c3 : ContDiff ℝ 3 F := by
    rw [show (3 : WithTop ℕ∞) = (2 : ℕ) + 1 by norm_num, contDiff_succ_iff_fderiv_apply]
    refine ⟨fun y => (hF_fderiv y).differentiableAt, by simp, fun v => ?_⟩
    have hfun : (fun x => fderiv ℝ F x v) = fun x => v 0 • e0 x + v 1 • e1 x := by
      funext x; rw [(hF_fderiv x).fderiv]; rfl
    rw [hfun]
    exact (he0.const_smul (v 0)).add (he1.const_smul (v 1))
  exact ⟨F, hF_c3, hF_init, hF_d0, hF_d1⟩

private lemma extChartAt_target_S2 (p : S2) :
    (extChartAt (𝓡 2) p).target = Set.univ := by
  have : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp [E3]⟩
  simp only [extChartAt, OpenPartialHomeomorph.extend_target, modelWithCornersSelf_coe,
    Set.inter_univ, Set.range_id]
  exact stereographic'_target (-p)

private lemma mfderiv_extChartAt_symm_comp (p : S2) (y : E2) :
    (mfderiv (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p).symm y).comp
      (mfderiv (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p) ((extChartAt (𝓡 2) p).symm y)) =
      ContinuousLinearMap.id ℝ (TangentSpace (𝓡 2) ((extChartAt (𝓡 2) p).symm y)) := by
  have hy : y ∈ (extChartAt (𝓡 2) p).target := by rw [extChartAt_target_S2]; trivial
  have h := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt (I := 𝓡 2) (x := p) hy
  simpa [modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ] using h

private lemma christoffelInChart_symm
    [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]
    (p : S2) (k i j : Fin 2) (y : E2) :
    christoffelInChart p k i j y = christoffelInChart p k j i y := by
  unfold christoffelInChart
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  have hsym : (fun z => metricInChart p z i j) = fun z => metricInChart p z j i := by
    funext z; simp only [metricInChart, Matrix.of_apply]; exact real_inner_comm _ _
  rw [hsym]
  ring

end Helpers

theorem main : H1 → H2 → H3 → OMA.R_mo_283568_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 h3 _ _ B hB p₀ q₀ hq₀ x₀ L₀ n₀ hL₀_iso hn₀_norm hn₀_orth
  obtain ⟨hgw_c2, hgram_c2, hsff_sym, hgram_compat⟩ := h1 B hB p₀
  change ∀ (j : Fin 2) (r c : Fin 3), ContDiff ℝ 2 (fun y : E2 => gwMat B p₀ j y r c) at hgw_c2
  change ∀ (r c : Fin 3), ContDiff ℝ 2 (fun y : E2 => gramMat p₀ y r c) at hgram_c2
  change ∀ y : E2, sffInChart B p₀ y 0 1 = sffInChart B p₀ y 1 0 at hsff_sym
  change ∀ (j : Fin 2) (y : E2),
    Matrix.of (fun r c => partialDeriv2 (fun z => gramMat p₀ z r c) j y) =
      (gwMat B p₀ j y).transpose * gramMat p₀ y + gramMat p₀ y * gwMat B p₀ j y at hgram_compat
  have h2_gw : ∀ y : E2,
      Matrix.of (fun r c => partialDeriv2 (fun z => gwMat B p₀ 0 z r c) 1 y) -
      Matrix.of (fun r c => partialDeriv2 (fun z => gwMat B p₀ 1 z r c) 0 y) +
      gwMat B p₀ 1 y * gwMat B p₀ 0 y -
      gwMat B p₀ 0 y * gwMat B p₀ 1 y = 0 := h2 B hB p₀
  let e := extChartAt (𝓡 2) p₀
  have he_open : IsOpen e.source := isOpen_extChartAt_source p₀
  have he_tgt : e.target = Set.univ := extChartAt_target_S2 p₀
  have he_right : ∀ y : E2, e (e.symm y) = y := fun y => e.right_inv (by rw [he_tgt]; trivial)
  obtain ⟨y₀, rfl⟩ : ∃ y : E2, q₀ = e.symm y := ⟨e q₀, (e.left_inv hq₀).symm⟩
  let M0 : E2 → Mat3 := fun y => matToCLM (gwMat B p₀ 0 y)
  let M1 : E2 → Mat3 := fun y => matToCLM (gwMat B p₀ 1 y)
  let G : E2 → Mat3 := fun y => matToCLM (gramMat p₀ y)
  have hM0_c2 : ContDiff ℝ 2 M0 := matToCLM_contDiff (hgw_c2 0)
  have hM1_c2 : ContDiff ℝ 2 M1 := matToCLM_contDiff (hgw_c2 1)
  have hG_c2 : ContDiff ℝ 2 G := matToCLM_contDiff hgram_c2
  have hfrob : ∀ y : E2,
      fderiv ℝ M0 y (basisVec2 1) - fderiv ℝ M1 y (basisVec2 0) +
        M1 y * M0 y - M0 y * M1 y = 0 := by
    intro y
    rw [matToCLM_fderiv y (basisVec2 1) (fun r c => (hgw_c2 0 r c).differentiable (by norm_num) y),
      matToCLM_fderiv y (basisVec2 0) (fun r c => (hgw_c2 1 r c).differentiable (by norm_num) y)]
    dsimp only [M0, M1]
    rw [← matToCLM_mul, ← matToCLM_mul, ← matToCLM_sub, ← matToCLM_add, ← matToCLM_sub]
    exact (congr_arg matToCLM (h2_gw y)).trans matToCLM_zero
  let v₀ : Fin 2 → E3 := fun i => L₀ (mfderiv (𝓡 2) (𝓡 2) e.symm y₀ (basisVec2 i))
  let E₀ : Mat3 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).smulRight (v₀ 0) +
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).smulRight (v₀ 1) +
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).smulRight n₀
  have hE₀_0 : E₀ (basisVec3 0) = v₀ 0 := by simp [E₀, basisVec3]
  have hE₀_1 : E₀ (basisVec3 1) = v₀ 1 := by simp [E₀, basisVec3]
  have hE₀_2 : E₀ (basisVec3 2) = n₀ := by simp [E₀, basisVec3]
  have hE₀_gram : E₀.adjoint * E₀ = G y₀ := by
    refine ContinuousLinearMap.ext fun w => ext_inner_left ℝ fun u => ?_
    have hu : u = ∑ i : Fin 3, u i • basisVec3 i := by
      ext r; fin_cases r <;> simp [basisVec3, Fin.sum_univ_three]
    have hw : w = ∑ j : Fin 3, w j • basisVec3 j := by
      ext r; fin_cases r <;> simp [basisVec3, Fin.sum_univ_three]
    rw [hu, hw]
    simp only [map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
      congr_arg (fun r : ℝ => w j * (u i * r)) ?_
    change inner ℝ (basisVec3 i) (E₀.adjoint (E₀ (basisVec3 j))) =
      inner ℝ (basisVec3 i) (matToCLM (gramMat p₀ y₀) (basisVec3 j))
    rw [ContinuousLinearMap.adjoint_inner_right, matToCLM_inner_basis]
    have hinner_v : ∀ a b : Fin 2, inner ℝ (v₀ a) (v₀ b) = metricInChart p₀ y₀ a b := by
      intro a b; dsimp only [v₀]; rw [hL₀_iso]; rfl
    have hinner_vn : ∀ a : Fin 2, inner ℝ (v₀ a) n₀ = 0 := fun a => by
      rw [real_inner_comm]; exact hn₀_orth _
    have hinner_nv : ∀ a : Fin 2, inner ℝ n₀ (v₀ a) = 0 := fun a => hn₀_orth _
    have hinner_nn : inner ℝ n₀ n₀ = 1 := by rw [real_inner_self_eq_norm_sq, hn₀_norm]; norm_num
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        hE₀_0, hE₀_1, hE₀_2, hinner_v, hinner_vn, hinner_nv, hinner_nn, gramMat, Matrix.of_apply] <;>
      rfl
  obtain ⟨E, hE_c2, hE_init, hE_d0, hE_d1⟩ :=
    h3 M0 M1 (hM0_c2.of_le (by norm_num)) (hM1_c2.of_le (by norm_num)) hfrob y₀ E₀
  have hG_d0 : ∀ y : E2, fderiv ℝ G y (basisVec2 0) = (M0 y).adjoint * G y + G y * M0 y := by
    intro y
    rw [matToCLM_fderiv y (basisVec2 0) (fun r c => (hgram_c2 r c).differentiable (by norm_num) y)]
    dsimp only [M0, G]
    rw [← matToCLM_transpose, ← matToCLM_mul, ← matToCLM_mul, ← matToCLM_add]
    exact congr_arg matToCLM (hgram_compat 0 y)
  have hG_d1 : ∀ y : E2, fderiv ℝ G y (basisVec2 1) = (M1 y).adjoint * G y + G y * M1 y := by
    intro y
    rw [matToCLM_fderiv y (basisVec2 1) (fun r c => (hgram_c2 r c).differentiable (by norm_num) y)]
    dsimp only [M1, G]
    rw [← matToCLM_transpose, ← matToCLM_mul, ← matToCLM_mul, ← matToCLM_add]
    exact congr_arg matToCLM (hgram_compat 1 y)
  have hE_gram : ∀ y : E2, (E y).adjoint * E y = G y :=
    frame_gram_conserved M0 M1 G E hM0_c2 hM1_c2 hG_c2 hE_c2 hE_d0 hE_d1 hG_d0 hG_d1 y₀
      (by rw [hE_init]; exact hE₀_gram)
  let e0 : E2 → E3 := fun y => E y (basisVec3 0)
  let e1 : E2 → E3 := fun y => E y (basisVec3 1)
  let N_E2 : E2 → E3 := fun y => E y (basisVec3 2)
  have he0_c2 : ContDiff ℝ 2 e0 :=
    (ContinuousLinearMap.apply ℝ E3 (basisVec3 0)).contDiff.comp hE_c2
  have he1_c2 : ContDiff ℝ 2 e1 :=
    (ContinuousLinearMap.apply ℝ E3 (basisVec3 1)).contDiff.comp hE_c2
  have hN_c2 : ContDiff ℝ 2 N_E2 :=
    (ContinuousLinearMap.apply ℝ E3 (basisVec3 2)).contDiff.comp hE_c2
  have hcol_deriv : ∀ (k : Fin 3) (j : Fin 2) (y : E2),
      fderiv ℝ (fun z => E z (basisVec3 k)) y (basisVec2 j) =
        (E y * (if j = 0 then M0 y else M1 y)) (basisVec3 k) := by
    intro k j y
    have hcomp := ((ContinuousLinearMap.apply ℝ E3 (basisVec3 k)).hasFDerivAt.comp y
      ((hE_c2.differentiable (by norm_num) y).hasFDerivAt)).fderiv
    change fderiv ℝ ((ContinuousLinearMap.apply ℝ E3 (basisVec3 k)) ∘ E) y (basisVec2 j) = _
    rw [hcomp]
    change fderiv ℝ E y (basisVec2 j) (basisVec3 k) = _
    fin_cases j
    · simp [hE_d0 y]
    · simp [hE_d1 y]
  have hcurl : ∀ y : E2, fderiv ℝ e0 y (basisVec2 1) = fderiv ℝ e1 y (basisVec2 0) := by
    intro y
    change fderiv ℝ (fun z => E z (basisVec3 0)) y (basisVec2 1) =
      fderiv ℝ (fun z => E z (basisVec3 1)) y (basisVec2 0)
    rw [hcol_deriv 0 1 y, hcol_deriv 1 0 y]
    simp only [Fin.isValue, one_ne_zero, ↓reduceIte]
    change E y (M1 y (basisVec3 0)) = E y (M0 y (basisVec3 1))
    congr 1
    dsimp only [M0, M1]
    rw [matToCLM_basis, matToCLM_basis]
    simp only [Fin.sum_univ_three, gwMat, Matrix.of_apply, Fin.isValue]
    rw [christoffelInChart_symm p₀ 0 0 1 y, christoffelInChart_symm p₀ 1 0 1 y, hsff_sym y]
  obtain ⟨F_E2, hF_c3, hF_init, hF_d0, hF_d1⟩ := poincare_integrate_R2 e0 e1 he0_c2 he1_c2 hcurl y₀ x₀
  let F_loc : S2 → E3 := fun p => F_E2 (e p)
  let N_loc : S2 → E3 := fun p => N_E2 (e p)
  have he_cinfty : ContMDiffOn (𝓡 2) (𝓡 2) ∞ e e.source := by
    simpa [e, extChartAt_source] using (contMDiffOn_extChartAt (I := 𝓡 2) (x := p₀))
  have he_c1 : ContMDiffOn (𝓡 2) (𝓡 2) 1 e e.source :=
    he_cinfty.of_le (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤))
  have hF_loc_c3 : ContMDiffOn (𝓡 2) 𝓘(ℝ, E3) 3 F_loc e.source :=
    (contMDiff_iff_contDiff.mpr hF_c3).comp_contMDiffOn
      (he_cinfty.of_le (WithTop.coe_le_coe.mpr (le_top : (3 : ℕ∞) ≤ ⊤)))
  have hN_loc_c2 : ContMDiffOn (𝓡 2) 𝓘(ℝ, E3) 2 N_loc e.source :=
    (contMDiff_iff_contDiff.mpr hN_c2).comp_contMDiffOn
      (he_cinfty.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)))
  have hdF_loc : ∀ p ∈ e.source, ∀ u : TangentSpace (𝓡 2) p,
      let w : E2 := mfderiv (𝓡 2) (𝓡 2) e p u
      mfderiv (𝓡 2) 𝓘(ℝ, E3) F_loc p u = w 0 • e0 (e p) + w 1 • e1 (e p) := by
    intro p hp u
    dsimp only
    have h1 : HasMFDerivAt (𝓡 2) 𝓘(ℝ, E3) F_E2 (e p) (fderiv ℝ F_E2 (e p)) :=
      (hF_c3.differentiable (by norm_num) (e p)).hasFDerivAt.hasMFDerivAt
    have h2 : HasMFDerivAt (𝓡 2) (𝓡 2) e p (mfderiv (𝓡 2) (𝓡 2) e p) :=
      ((he_c1.contMDiffAt (he_open.mem_nhds hp)).mdifferentiableAt (by simp)).hasMFDerivAt
    have hcomp := (h1.comp p h2).mfderiv
    change (mfderiv (𝓡 2) 𝓘(ℝ, E3) (F_E2 ∘ e) p) u = _
    rw [hcomp, ContinuousLinearMap.comp_apply]
    let w : E2 := mfderiv (𝓡 2) (𝓡 2) e p u
    have hw : w = w 0 • basisVec2 0 + w 1 • basisVec2 1 := (toE2_eta w).symm
    change fderiv ℝ F_E2 (e p) w = w 0 • e0 (e p) + w 1 • e1 (e p)
    conv_lhs => rw [hw]
    rw [map_add, map_smul, map_smul, hF_d0 (e p), hF_d1 (e p)]
  have hdN_loc : ∀ p ∈ e.source, ∀ u : TangentSpace (𝓡 2) p,
      let w : E2 := mfderiv (𝓡 2) (𝓡 2) e p u
      mfderiv (𝓡 2) 𝓘(ℝ, E3) N_loc p u =
        w 0 • (fderiv ℝ N_E2 (e p) (basisVec2 0)) +
        w 1 • (fderiv ℝ N_E2 (e p) (basisVec2 1)) := by
    intro p hp u
    dsimp only
    have h1 : HasMFDerivAt (𝓡 2) 𝓘(ℝ, E3) N_E2 (e p) (fderiv ℝ N_E2 (e p)) :=
      (hN_c2.differentiable (by norm_num) (e p)).hasFDerivAt.hasMFDerivAt
    have h2 : HasMFDerivAt (𝓡 2) (𝓡 2) e p (mfderiv (𝓡 2) (𝓡 2) e p) :=
      ((he_c1.contMDiffAt (he_open.mem_nhds hp)).mdifferentiableAt (by simp)).hasMFDerivAt
    have hcomp := (h1.comp p h2).mfderiv
    change (mfderiv (𝓡 2) 𝓘(ℝ, E3) (N_E2 ∘ e) p) u = _
    rw [hcomp, ContinuousLinearMap.comp_apply]
    let w : E2 := mfderiv (𝓡 2) (𝓡 2) e p u
    have hw : w = w 0 • basisVec2 0 + w 1 • basisVec2 1 := (toE2_eta w).symm
    change fderiv ℝ N_E2 (e p) w =
      w 0 • (fderiv ℝ N_E2 (e p) (basisVec2 0)) + w 1 • (fderiv ℝ N_E2 (e p) (basisVec2 1))
    conv_lhs => rw [hw]
    rw [map_add, map_smul, map_smul]
  have hinner_cols : ∀ (y : E2) (i j : Fin 3),
      inner ℝ (E y (basisVec3 i)) (E y (basisVec3 j)) = gramMat p₀ y i j := by
    intro y i j
    have hg := congr_arg (fun T : Mat3 => inner ℝ (basisVec3 i) (T (basisVec3 j))) (hE_gram y)
    change inner ℝ (basisVec3 i) ((E y).adjoint (E y (basisVec3 j))) =
      inner ℝ (basisVec3 i) (matToCLM (gramMat p₀ y) (basisVec3 j)) at hg
    rw [ContinuousLinearMap.adjoint_inner_right, matToCLM_inner_basis] at hg
    exact hg
  have htan_decomp : ∀ (y : E2) (v : TangentSpace (𝓡 2) (e.symm y)),
      let w : E2 := mfderiv (𝓡 2) (𝓡 2) e (e.symm y) v
      v = w 0 • mfderiv (𝓡 2) (𝓡 2) e.symm y (basisVec2 0) +
          w 1 • mfderiv (𝓡 2) (𝓡 2) e.symm y (basisVec2 1) := by
    intro y v
    dsimp only
    let w : E2 := mfderiv (𝓡 2) (𝓡 2) e (e.symm y) v
    have hrec : v = mfderiv (𝓡 2) (𝓡 2) e.symm y w :=
      (congr_arg (fun T => T v) (mfderiv_extChartAt_symm_comp p₀ y)).symm
    let T : TangentSpace (𝓡 2) y →L[ℝ] TangentSpace (𝓡 2) (e.symm y) :=
      mfderiv (𝓡 2) (𝓡 2) e.symm y
    let b0 : TangentSpace (𝓡 2) y := basisVec2 0
    let b1 : TangentSpace (𝓡 2) y := basisVec2 1
    let wt : TangentSpace (𝓡 2) y := w
    have hw : wt = w 0 • b0 + w 1 • b1 := (toE2_eta w).symm
    calc v = T wt := hrec
      _ = T (w 0 • b0 + w 1 • b1) := congr_arg T hw
      _ = T (w 0 • b0) + T (w 1 • b1) := T.map_add (w 0 • b0) (w 1 • b1)
      _ = w 0 • T b0 + w 1 • T b1 :=
        congr_arg₂ (· + ·) (T.map_smul (w 0) b0) (T.map_smul (w 1) b1)
  refine ⟨F_loc, N_loc, hF_loc_c3, hN_loc_c2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp u v
    obtain ⟨y, rfl⟩ : ∃ y : E2, p = e.symm y := ⟨e p, (e.left_inv hp).symm⟩
    let wu : E2 := mfderiv (𝓡 2) (𝓡 2) e (e.symm y) u
    let wv : E2 := mfderiv (𝓡 2) (𝓡 2) e (e.symm y) v
    have he0_eq : e0 (e (e.symm y)) = e0 y := congr_arg e0 (he_right y)
    have he1_eq : e1 (e (e.symm y)) = e1 y := congr_arg e1 (he_right y)
    have hdF_u : mfderiv (𝓡 2) 𝓘(ℝ, E3) F_loc (e.symm y) u = wu 0 • e0 y + wu 1 • e1 y := by
      rw [hdF_loc (e.symm y) hp u, he0_eq, he1_eq]
    have hdF_v : mfderiv (𝓡 2) 𝓘(ℝ, E3) F_loc (e.symm y) v = wv 0 • e0 y + wv 1 • e1 y := by
      rw [hdF_loc (e.symm y) hp v, he0_eq, he1_eq]
    rw [hdF_u, hdF_v]
    change inner ℝ (wu 0 • e0 y + wu 1 • e1 y) (wv 0 • e0 y + wv 1 • e1 y) = inner ℝ u v
    have h00 : inner ℝ (e0 y) (e0 y) = metricInChart p₀ y 0 0 := hinner_cols y 0 0
    have h01 : inner ℝ (e0 y) (e1 y) = metricInChart p₀ y 0 1 := hinner_cols y 0 1
    have h10 : inner ℝ (e1 y) (e0 y) = metricInChart p₀ y 1 0 := hinner_cols y 1 0
    have h11 : inner ℝ (e1 y) (e1 y) = metricInChart p₀ y 1 1 := hinner_cols y 1 1
    rw [inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      h00, h01, h10, h11]
    have hu_eq : u = wu 0 • mfderiv (𝓡 2) (𝓡 2) e.symm y (basisVec2 0) +
        wu 1 • mfderiv (𝓡 2) (𝓡 2) e.symm y (basisVec2 1) := htan_decomp y u
    have hv_eq : v = wv 0 • mfderiv (𝓡 2) (𝓡 2) e.symm y (basisVec2 0) +
        wv 1 • mfderiv (𝓡 2) (𝓡 2) e.symm y (basisVec2 1) := htan_decomp y v
    conv_rhs => rw [hu_eq, hv_eq]
    rw [inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right]
    rfl
  · intro p hp
    refine ⟨?_, ?_⟩
    · have hnn : inner ℝ (N_E2 (e p)) (N_E2 (e p)) = 1 := hinner_cols (e p) 2 2
      rw [real_inner_self_eq_norm_sq] at hnn
      have hpos : 0 ≤ ‖N_loc p‖ := norm_nonneg _
      nlinarith
    · intro v
      let w : E2 := mfderiv (𝓡 2) (𝓡 2) e p v
      have hdF_v : mfderiv (𝓡 2) 𝓘(ℝ, E3) F_loc p v = w 0 • e0 (e p) + w 1 • e1 (e p) :=
        hdF_loc p hp v
      rw [hdF_v]
      have h20 : inner ℝ (N_E2 (e p)) (e0 (e p)) = 0 := hinner_cols (e p) 2 0
      have h21 : inner ℝ (N_E2 (e p)) (e1 (e p)) = 0 := hinner_cols (e p) 2 1
      change inner ℝ (N_E2 (e p)) (w 0 • e0 (e p) + w 1 • e1 (e p)) = 0
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, h20, h21]
      ring
  · intro p hp v
    obtain ⟨y, rfl⟩ : ∃ y : E2, p = e.symm y := ⟨e p, (e.left_inv hp).symm⟩
    rw [hdN_loc (e.symm y) hp v, hdF_loc (e.symm y) hp (B (e.symm y) v)]
    have he0_eq : e0 (e (e.symm y)) = e0 y := congr_arg e0 (he_right y)
    have he1_eq : e1 (e (e.symm y)) = e1 y := congr_arg e1 (he_right y)
    have hdN_eq : fderiv ℝ N_E2 (e (e.symm y)) = fderiv ℝ N_E2 y :=
      congr_arg (fderiv ℝ N_E2) (he_right y)
    rw [he0_eq, he1_eq, hdN_eq]
    have hN0 : fderiv ℝ N_E2 y (basisVec2 0) =
        endomInChart B p₀ y 0 0 • e0 y + endomInChart B p₀ y 1 0 • e1 y := by
      have h := hcol_deriv 2 0 y
      simp only [↓reduceIte] at h
      change _ = E y (M0 y (basisVec3 2)) at h
      rw [h]; dsimp only [M0]; rw [matToCLM_basis, map_sum]
      simp [Fin.sum_univ_three, gwMat, map_smul, e0, e1]
    have hN1 : fderiv ℝ N_E2 y (basisVec2 1) =
        endomInChart B p₀ y 0 1 • e0 y + endomInChart B p₀ y 1 1 • e1 y := by
      have h := hcol_deriv 2 1 y
      simp only [Fin.isValue, one_ne_zero, ↓reduceIte] at h
      change _ = E y (M1 y (basisVec3 2)) at h
      rw [h]; dsimp only [M1]; rw [matToCLM_basis, map_sum]
      simp [Fin.sum_univ_three, gwMat, map_smul, e0, e1]
    rw [hN0, hN1]
    let w : E2 := mfderiv (𝓡 2) (𝓡 2) e (e.symm y) v
    let Bw : E2 := mfderiv (𝓡 2) (𝓡 2) e (e.symm y) (B (e.symm y) v)
    have hBw : ∀ k : Fin 2, Bw k =
        endomInChart B p₀ y k 0 * w 0 + endomInChart B p₀ y k 1 * w 1 := by
      intro k
      have hv_eq : v = w 0 • mfderiv (𝓡 2) (𝓡 2) e.symm y (basisVec2 0) +
          w 1 • mfderiv (𝓡 2) (𝓡 2) e.symm y (basisVec2 1) := htan_decomp y v
      dsimp only [Bw]
      rw [hv_eq, map_add (B (e.symm y)), map_smul (B (e.symm y)), map_smul (B (e.symm y)),
        map_add (mfderiv (𝓡 2) (𝓡 2) e (e.symm y)),
        map_smul (mfderiv (𝓡 2) (𝓡 2) e (e.symm y)),
        map_smul (mfderiv (𝓡 2) (𝓡 2) e (e.symm y))]
      change w 0 * endomInChart B p₀ y k 0 + w 1 * endomInChart B p₀ y k 1 =
        endomInChart B p₀ y k 0 * w 0 + endomInChart B p₀ y k 1 * w 1
      ring
    change w 0 • (endomInChart B p₀ y 0 0 • e0 y + endomInChart B p₀ y 1 0 • e1 y) +
        w 1 • (endomInChart B p₀ y 0 1 • e0 y + endomInChart B p₀ y 1 1 • e1 y) =
      Bw 0 • e0 y + Bw 1 • e1 y
    rw [hBw 0, hBw 1]
    simp only [smul_add, add_smul, smul_smul]
    have hc0 : w 0 * endomInChart B p₀ y 0 0 = endomInChart B p₀ y 0 0 * w 0 := mul_comm _ _
    have hc1 : w 0 * endomInChart B p₀ y 1 0 = endomInChart B p₀ y 1 0 * w 0 := mul_comm _ _
    have hc2 : w 1 * endomInChart B p₀ y 0 1 = endomInChart B p₀ y 0 1 * w 1 := mul_comm _ _
    have hc3 : w 1 * endomInChart B p₀ y 1 1 = endomInChart B p₀ y 1 1 * w 1 := mul_comm _ _
    rw [hc0, hc1, hc2, hc3]
    abel
  · change F_E2 (e (e.symm y₀)) = x₀
    rw [he_right y₀, hF_init]
  · intro v
    rw [hdF_loc (e.symm y₀) hq₀ v]
    have he0_y0 : e0 (e (e.symm y₀)) = v₀ 0 := by
      rw [he_right y₀]; change E y₀ (basisVec3 0) = v₀ 0; rw [hE_init, hE₀_0]
    have he1_y0 : e1 (e (e.symm y₀)) = v₀ 1 := by
      rw [he_right y₀]; change E y₀ (basisVec3 1) = v₀ 1; rw [hE_init, hE₀_1]
    rw [he0_y0, he1_y0]
    let w : E2 := mfderiv (𝓡 2) (𝓡 2) e (e.symm y₀) v
    have hv_eq : v = w 0 • mfderiv (𝓡 2) (𝓡 2) e.symm y₀ (basisVec2 0) +
        w 1 • mfderiv (𝓡 2) (𝓡 2) e.symm y₀ (basisVec2 1) := htan_decomp y₀ v
    change w 0 • L₀ (mfderiv (𝓡 2) (𝓡 2) e.symm y₀ (basisVec2 0)) +
      w 1 • L₀ (mfderiv (𝓡 2) (𝓡 2) e.symm y₀ (basisVec2 1)) = L₀ v
    rw [hv_eq, map_add L₀, map_smul L₀, map_smul L₀]
  · change E (e (e.symm y₀)) (basisVec3 2) = n₀
    rw [he_right y₀, hE_init, hE₀_2]

end OMA.R_mo_283568_R1_H2_R1_H1_R1_H1_R1

namespace Child0

-- Credit: @bigdegenenergy

namespace OMA.P_mo_283568_R1_H2_R1_H1_R1_H1_R1_H1

open OMA.S_mo_283568 Bundle
open scoped Bundle ContDiff Manifold Matrix

private lemma chart_target (p : S2) : (extChartAt (𝓡 2) p).target = Set.univ := by
  have : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp [E3]⟩
  simp only [extChartAt, OpenPartialHomeomorph.extend_target, modelWithCornersSelf_coe,
    Set.inter_univ, Set.range_id]
  exact stereographic'_target (-p)

private lemma chart_right_deriv (p : S2) (y : E2) :
    (mfderiv (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p) ((extChartAt (𝓡 2) p).symm y)).comp
      (mfderiv (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p).symm y) =
      ContinuousLinearMap.id ℝ (TangentSpace (𝓡 2) y) := by
  have hy : y ∈ (extChartAt (𝓡 2) p).target := by rw [chart_target]; trivial
  simpa [modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ] using
    mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm (I := 𝓡 2) (x := p) hy

private lemma chart_left_deriv (p : S2) (y : E2) :
    (mfderiv (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p).symm y).comp
      (mfderiv (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p) ((extChartAt (𝓡 2) p).symm y)) =
      ContinuousLinearMap.id ℝ (TangentSpace (𝓡 2) ((extChartAt (𝓡 2) p).symm y)) := by
  have hy : y ∈ (extChartAt (𝓡 2) p).target := by rw [chart_target]; trivial
  simpa [modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ] using
    mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt (I := 𝓡 2) (x := p) hy

private lemma basis_expansion (v : E2) : (∑ i : Fin 2, v i • basisVec2 i) = v := by
  simpa [basisVec2] using (EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr v

section Metric

variable [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]

private lemma metric_symm (p : S2) (i j : Fin 2) (y : E2) :
    metricInChart p y i j = metricInChart p y j i := by
  simp only [metricInChart, Matrix.of_apply]
  exact real_inner_comm _ _

private lemma metric_det_ne_zero (p : S2) (y : E2) : (metricInChart p y).det ≠ 0 := by
  let e := extChartAt (𝓡 2) p
  let d : E2 →L[ℝ] TangentSpace (𝓡 2) (e.symm y) := mfderiv (𝓡 2) (𝓡 2) e.symm y
  have hd : Function.Injective d := by
    apply Function.LeftInverse.injective (g := mfderiv (𝓡 2) (𝓡 2) e (e.symm y))
    intro v
    exact DFunLike.congr_fun (chart_right_deriv p y) v
  change (Matrix.gram ℝ (fun i => d (basisVec2 i))).det ≠ 0
  apply Matrix.det_gram_ne_zero_iff_linearIndependent.mpr
  have h : LinearIndependent ℝ basisVec2 := by
    have heq : (⇑(EuclideanSpace.basisFun (Fin 2) ℝ) : Fin 2 → E2) = basisVec2 :=
      funext (EuclideanSpace.basisFun_apply (Fin 2) ℝ)
    rw [← heq]
    exact (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.linearIndependent
  exact h.map' d.toLinearMap (LinearMap.ker_eq_bot.mpr hd)

set_option maxHeartbeats 1000000 in
private lemma metric_smooth
    [IsContMDiffRiemannianBundle (𝓡 2) ∞ E2 (fun x : S2 => TangentSpace (𝓡 2) x)]
    (p : S2) (i j : Fin 2) : ContDiff ℝ ∞ (fun y => metricInChart p y i j) := by
  let e := extChartAt (𝓡 2) p
  have he : ContMDiff (𝓡 2) (𝓡 2) ∞ e.symm := by
    rw [← contMDiffOn_univ, ← chart_target p]
    exact contMDiffOn_extChartAt_symm p
  have hd : ContMDiff (𝓡 2).tangent (𝓡 2).tangent ∞
      (tangentMap (𝓡 2) (𝓡 2) (e.symm : E2 → S2)) :=
    he.contMDiff_tangentMap (by simp)
  have hv (k : Fin 2) : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun y => (⟨e.symm y, mfderiv (𝓡 2) (𝓡 2) e.symm y (basisVec2 k)⟩ :
        TangentBundle (𝓡 2) S2)) := by
    have hsection : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
        (fun y : E2 => (⟨y, basisVec2 k⟩ : TangentBundle (𝓡 2) E2)) := by
      intro x
      apply (Bundle.contMDiffAt_section (IB := 𝓡 2) (F := E2)
        (E := TangentSpace (𝓡 2) (M := E2)) (n := ∞)
        (s := fun y : E2 => (basisVec2 k : TangentSpace (𝓡 2) y)) x).2
      simp only [trivializationAt_model_space_apply]
      exact contMDiffAt_const
    exact (hd.comp hsection).congr fun _ => rfl
  have hinner := ContMDiff.inner_bundle (IB := 𝓡 2) (F := E2)
    (E := TangentSpace (𝓡 2) (M := S2)) (hv i) (hv j)
  exact hinner.contDiff

private lemma christoffel_c2 (p : S2)
    (hg : ∀ i j : Fin 2, ContDiff ℝ ∞ (fun y => metricInChart p y i j))
    (k i j : Fin 2) : ContDiff ℝ 2 (christoffelInChart p k i j) := by
  have hdet : ContDiff ℝ ∞ (fun y => (metricInChart p y).det) := by
    simp only [Matrix.det_fin_two]
    exact ((hg 0 0).mul (hg 1 1)).sub ((hg 0 1).mul (hg 1 0))
  have hadj (r c : Fin 2) :
      ContDiff ℝ ∞ (fun y => (metricInChart p y).adjugate r c) := by
    fin_cases r <;> fin_cases c <;>
      simp [Matrix.adjugate_fin_two, hg, ContDiff.neg]
  have hinv (r c : Fin 2) : ContDiff ℝ 2 (fun y => invMetricInChart p y r c) := by
    simp only [invMetricInChart, Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply,
      smul_eq_mul]
    exact ((hdet.inv (metric_det_ne_zero p)).mul (hadj r c)).of_le (WithTop.coe_le_coe.mpr le_top)
  have hpartial (r c l : Fin 2) :
      ContDiff ℝ 2 (fun y => partialDeriv2 (fun z => metricInChart p z r c) l y) := by
    have h3 : ContDiff ℝ ((2 : WithTop ℕ∞) + 1) (fun z => metricInChart p z r c) :=
      (hg r c).of_le (by
        change (↑(2 : ℕ∞) : WithTop ℕ∞) + ↑(1 : ℕ∞) ≤ ↑(⊤ : ℕ∞)
        rw [← WithTop.coe_add]
        exact WithTop.coe_le_coe.mpr le_top)
    exact (contDiff_succ_iff_fderiv_apply.mp h3).2.2 (basisVec2 l)
  unfold christoffelInChart
  simp only [Fin.sum_univ_two]
  exact contDiff_const.mul
    (((hinv k 0).mul (((hpartial j 0 i).add (hpartial i 0 j)).sub (hpartial i j 0))).add
      ((hinv k 1).mul (((hpartial j 1 i).add (hpartial i 1 j)).sub (hpartial i j 1))))

private lemma sff_entry
    (B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p)
    (p : S2) (y : E2) (i j : Fin 2) :
    let e := extChartAt (𝓡 2) p
    let d := mfderiv (𝓡 2) (𝓡 2) e.symm y
    (metricInChart p y * endomInChart B p y) i j =
      inner ℝ (d (basisVec2 i)) (B (e.symm y) (d (basisVec2 j))) := by
  let e := extChartAt (𝓡 2) p
  let d : E2 →L[ℝ] TangentSpace (𝓡 2) (e.symm y) := mfderiv (𝓡 2) (𝓡 2) e.symm y
  let v := B (e.symm y) (d (basisVec2 j))
  let w : E2 := mfderiv (𝓡 2) (𝓡 2) e (e.symm y) v
  change (∑ l : Fin 2, inner ℝ (d (basisVec2 i)) (d (basisVec2 l)) * w l) =
    inner ℝ (d (basisVec2 i)) v
  calc
    _ = inner ℝ (d (basisVec2 i)) (d (∑ l : Fin 2, w l • basisVec2 l)) := by
      rw [map_sum, inner_sum]
      simp only [map_smul, real_inner_smul_right, mul_comm]
    _ = inner ℝ (d (basisVec2 i)) (d w) := by rw [basis_expansion]
    _ = _ := congrArg (inner ℝ (d (basisVec2 i)))
      (DFunLike.congr_fun (chart_left_deriv p y) v)

private lemma sff_symm
    (B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p)
    (hB : IsSelfAdjointEndom B) (p : S2) (y : E2) (i j : Fin 2) :
    (metricInChart p y * endomInChart B p y) i j =
      (metricInChart p y * endomInChart B p y) j i := by
  rw [sff_entry, sff_entry, ← hB, real_inner_comm]

private noncomputable def metricPartial (p : S2) (y : E2) (j i k : Fin 2) : ℝ :=
  partialDeriv2 (fun z => metricInChart p z i k) j y

private lemma metricPartial_symm (p : S2) (y : E2) (j i k : Fin 2) :
    metricPartial p y j i k = metricPartial p y j k i := by
  unfold metricPartial
  rw [show (fun z => metricInChart p z i k) = (fun z => metricInChart p z k i) from
    funext (metric_symm p i k)]

private noncomputable def loweredChristoffel (p : S2) (y : E2) (j : Fin 2) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i k => (1 / 2) *
    (metricPartial p y k j i + metricPartial p y j k i - metricPartial p y i k j)

private lemma christoffel_lower (p : S2) (y : E2) (j : Fin 2) :
    metricInChart p y * (Matrix.of fun i k => christoffelInChart p i k j y) =
      loweredChristoffel p y j := by
  have h : (Matrix.of fun i k => christoffelInChart p i k j y) =
      (metricInChart p y)⁻¹ * loweredChristoffel p y j := by
    ext i k
    simp only [Matrix.of_apply, Matrix.mul_apply, christoffelInChart, invMetricInChart,
      loweredChristoffel, metricPartial, Finset.mul_sum]
    congr 1
    ext l
    ring
  rw [h, Matrix.mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr (metric_det_ne_zero p y))]

private lemma gram_tangent_entry (p : S2) (y : E2) (j i k : Fin 2) :
    metricPartial p y j i k =
      (∑ l : Fin 2, christoffelInChart p l i j y * metricInChart p y l k) +
        (∑ l : Fin 2, metricInChart p y i l * christoffelInChart p l k j y) := by
  have h (r c : Fin 2) := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M r c)
    (christoffel_lower p y j)
  simp only [Matrix.mul_apply, Matrix.of_apply] at h
  have heq : (∑ l : Fin 2, christoffelInChart p l i j y * metricInChart p y l k) =
      ∑ l : Fin 2, metricInChart p y k l * christoffelInChart p l i j y := by
    apply Finset.sum_congr rfl
    intro l _
    rw [metric_symm p l k, mul_comm]
  rw [heq, h k i, h i k]
  simp only [loweredChristoffel, Matrix.of_apply]
  rw [metricPartial_symm p y j k i, metricPartial_symm p y i j k,
    metricPartial_symm p y k j i]
  ring

end Metric

private lemma sum_three (f : Fin 3 → ℝ) :
    ∑ k, f k = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ :=
  Fin.sum_univ_three f

end OMA.P_mo_283568_R1_H2_R1_H1_R1_H1_R1_H1

open OMA.S_mo_283568 OMA.P_mo_283568_R1_H2_R1_H1_R1_H1_R1_H1 in
theorem result : OMA.R_mo_283568_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro _ _ B hB p
  dsimp only
  have hg := metric_smooth p
  have hgc (i j : Fin 2) : ContDiff ℝ 2 (fun y => metricInChart p y i j) :=
    (hg i j).of_le (WithTop.coe_le_coe.mpr le_top)
  have hb (i j : Fin 2) : ContDiff ℝ 2 (fun y => endomInChart B p y i j) := by
    rw [← contDiffOn_univ, ← chart_target p]
    exact hB.1 p i j
  have hs (i j : Fin 2) : ContDiff ℝ 2
      (fun y => (metricInChart p y * endomInChart B p y) i j) := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    exact ((hgc i 0).mul (hb 0 j)).add ((hgc i 1).mul (hb 1 j))
  refine ⟨?_, ?_, fun y => sff_symm B hB.2.1 p y 0 1, ?_⟩
  · intro j r c
    fin_cases r <;> fin_cases c <;> first
      | exact christoffel_c2 p hg _ _ _
      | exact hb _ _
      | exact (hs _ _).neg
      | exact contDiff_const
  · intro r c
    fin_cases r <;> fin_cases c <;> first
      | exact hgc _ _
      | exact contDiff_const
  · intro j y
    have h (i k : Fin 2) := gram_tangent_entry p y j i k
    simp only [Fin.sum_univ_two] at h
    ext r c
    fin_cases r <;> fin_cases c <;>
      simp only [Matrix.of_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
        sum_three, mul_zero, zero_mul, one_mul, mul_one, zero_add, add_zero] <;>
      try exact h _ _
    all_goals
      simp only [partialDeriv2, fderiv_const_apply, zero_apply,
        Fin.sum_univ_two, metric_symm p 1 0 y] <;> ring

end Child0

namespace Child1

-- Credit: @bigdegenenergy

namespace OMA.P_mo_283568_R1_H2_R1_H1_R1_H1_R1_H2

open OMA.S_mo_283568 Bundle Filter Topology
open scoped Bundle ContDiff Manifold Matrix

/-! Section 1: Stereographic chart and basis helpers -/

private lemma chart_target (p : S2) : (extChartAt (𝓡 2) p).target = Set.univ := by
  have : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp [E3]⟩
  simp only [extChartAt, OpenPartialHomeomorph.extend_target, modelWithCornersSelf_coe,
    Set.inter_univ, Set.range_id]
  exact stereographic'_target (-p)

private lemma chart_right_inv (p : S2) (y : E2) :
    (extChartAt (𝓡 2) p) ((extChartAt (𝓡 2) p).symm y) = y :=
  (extChartAt (𝓡 2) p).right_inv (by rw [chart_target]; trivial)

private lemma chart_map_target (p : S2) (y : E2) :
    (extChartAt (𝓡 2) p).symm y ∈ (extChartAt (𝓡 2) p).source :=
  (extChartAt (𝓡 2) p).map_target (by rw [chart_target]; trivial)

private lemma chart_right_deriv (p : S2) (y : E2) :
    (mfderiv (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p) ((extChartAt (𝓡 2) p).symm y)).comp
      (mfderiv (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p).symm y) =
      ContinuousLinearMap.id ℝ (TangentSpace (𝓡 2) y) := by
  have hy : y ∈ (extChartAt (𝓡 2) p).target := by rw [chart_target]; trivial
  simpa [modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ] using
    mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm (I := 𝓡 2) (x := p) hy

private lemma chart_left_deriv (p : S2) (y : E2) :
    (mfderiv (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p).symm y).comp
      (mfderiv (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p) ((extChartAt (𝓡 2) p).symm y)) =
      ContinuousLinearMap.id ℝ (TangentSpace (𝓡 2) ((extChartAt (𝓡 2) p).symm y)) := by
  have hy : y ∈ (extChartAt (𝓡 2) p).target := by rw [chart_target]; trivial
  simpa [modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ] using
    mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt (I := 𝓡 2) (x := p) hy

private lemma basis_expansion (v : E2) : (∑ i : Fin 2, v i • basisVec2 i) = v := by
  simpa [basisVec2] using (EuclideanSpace.basisFun (Fin 2) ℝ).sum_repr v

/-! Section 2: Partial derivative and 2x2 matrix calculus helpers -/

private lemma partialDeriv2_const (c : ℝ) (i : Fin 2) (y : E2) :
    partialDeriv2 (fun _ => c) i y = 0 := by
  simp [partialDeriv2]

private lemma partialDeriv2_congr_on {U : Set E2} (hU : IsOpen U) {f g : E2 → ℝ}
    (hfg : Set.EqOn f g U) {y : E2} (hy : y ∈ U) (i : Fin 2) :
    partialDeriv2 f i y = partialDeriv2 g i y := by
  have hev : f =ᶠ[𝓝 y] g := Filter.eventuallyEq_of_mem (hU.mem_nhds hy) hfg
  simp [partialDeriv2, hev.fderiv_eq]

private lemma partialDeriv2_add {f g : E2 → ℝ} {y : E2}
    (hf : DifferentiableAt ℝ f y) (hg : DifferentiableAt ℝ g y) (i : Fin 2) :
    partialDeriv2 (fun z => f z + g z) i y = partialDeriv2 f i y + partialDeriv2 g i y := by
  have h := congr_arg (fun L => L (basisVec2 i)) (hf.hasFDerivAt.add hg.hasFDerivAt).fderiv
  change fderiv ℝ (f + g) y (basisVec2 i) = _
  simpa [partialDeriv2] using h

private lemma partialDeriv2_sub {f g : E2 → ℝ} {y : E2}
    (hf : DifferentiableAt ℝ f y) (hg : DifferentiableAt ℝ g y) (i : Fin 2) :
    partialDeriv2 (fun z => f z - g z) i y = partialDeriv2 f i y - partialDeriv2 g i y := by
  have h := congr_arg (fun L => L (basisVec2 i)) (hf.hasFDerivAt.sub hg.hasFDerivAt).fderiv
  change fderiv ℝ (f - g) y (basisVec2 i) = _
  simpa [partialDeriv2] using h

private lemma partialDeriv2_neg {f : E2 → ℝ} {y : E2}
    (_hf : DifferentiableAt ℝ f y) (i : Fin 2) :
    partialDeriv2 (fun z => -f z) i y = -partialDeriv2 f i y := by
  simp [partialDeriv2]

private lemma partialDeriv2_mul {f g : E2 → ℝ} {y : E2}
    (hf : DifferentiableAt ℝ f y) (hg : DifferentiableAt ℝ g y) (i : Fin 2) :
    partialDeriv2 (fun z => f z * g z) i y =
      partialDeriv2 f i y * g y + f y * partialDeriv2 g i y := by
  have h : fderiv ℝ (f * g) y (basisVec2 i) =
      f y * fderiv ℝ g y (basisVec2 i) + g y * fderiv ℝ f y (basisVec2 i) := by
    simpa [smul_eq_mul] using
      congr_arg (fun L => L (basisVec2 i)) (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv
  change fderiv ℝ (f * g) y (basisVec2 i) = _
  rw [h]
  unfold partialDeriv2
  ring

private lemma partialDeriv2_comp {f : E2 → ℝ} {φ : E2 → E2} {y : E2}
    (hf : DifferentiableAt ℝ f (φ y)) (hφ : DifferentiableAt ℝ φ y) (j : Fin 2) :
    partialDeriv2 (fun z => f (φ z)) j y =
      ∑ a : Fin 2, (fderiv ℝ φ y (basisVec2 j) a) * partialDeriv2 f a (φ y) := by
  have h := congr_arg (fun L => L (basisVec2 j)) (hf.hasFDerivAt.comp y hφ.hasFDerivAt).fderiv
  change fderiv ℝ (f ∘ φ) y (basisVec2 j) = _
  rw [h, ContinuousLinearMap.comp_apply]
  have hexp := (basis_expansion (fderiv ℝ φ y (basisVec2 j))).symm
  conv_lhs => rw [hexp]
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, smul_eq_mul]
  rfl

private lemma contDiffOn_partialDeriv2 {U : Set E2} (hU : IsOpen U) {f : E2 → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) (i : Fin 2) :
    ContDiffOn ℝ ∞ (partialDeriv2 f i) U :=
  (hf.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const

private lemma contDiff_partialDeriv2 {f : E2 → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 2) :
    ContDiff ℝ ∞ (partialDeriv2 f i) :=
  contDiffOn_univ.mp (contDiffOn_partialDeriv2 isOpen_univ hf.contDiffOn i)

private lemma partialDeriv2_comm {U : Set E2} (hU : IsOpen U) {f : E2 → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) {y : E2} (hy : y ∈ U) (i j : Fin 2) :
    partialDeriv2 (partialDeriv2 f j) i y = partialDeriv2 (partialDeriv2 f i) j y := by
  have happly : ∀ v w : E2,
      fderiv ℝ (fun z => fderiv ℝ f z v) y w = fderiv ℝ (fderiv ℝ f) y w v := by
    intro v w
    have hfd : ContDiffAt ℝ ∞ (fderiv ℝ f) y :=
      (hf.fderiv_of_isOpen hU (by simp)).contDiffAt (hU.mem_nhds hy)
    have hdiff : DifferentiableAt ℝ (fderiv ℝ f) y := hfd.differentiableAt (by simp)
    have h1 := hdiff.hasFDerivAt.clm_apply (hasFDerivAt_const v y)
    simpa using congr_arg (fun L => L w) h1.fderiv
  unfold partialDeriv2
  rw [happly (basisVec2 j) (basisVec2 i), happly (basisVec2 i) (basisVec2 j)]
  have hmin : minSmoothness ℝ 2 ≤ ∞ := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr le_top
  exact ((hf.contDiffAt (hU.mem_nhds hy)).isSymmSndFDerivAt hmin).eq (basisVec2 i) (basisVec2 j)

private noncomputable def matPartial (M : E2 → Matrix (Fin 2) (Fin 2) ℝ)
    (j : Fin 2) (y : E2) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun r c => partialDeriv2 (fun z => M z r c) j y

private lemma matPartial_congr_on {U : Set E2} (hU : IsOpen U)
    {M N : E2 → Matrix (Fin 2) (Fin 2) ℝ} (hMN : ∀ z ∈ U, M z = N z)
    {y : E2} (hy : y ∈ U) (j : Fin 2) :
    matPartial M j y = matPartial N j y := by
  ext r c
  exact partialDeriv2_congr_on hU (fun z hz => congr_fun (congr_fun (hMN z hz) r) c) hy j

private lemma matPartial_add {M N : E2 → Matrix (Fin 2) (Fin 2) ℝ} {y : E2}
    (hM : ∀ r c, DifferentiableAt ℝ (fun z => M z r c) y)
    (hN : ∀ r c, DifferentiableAt ℝ (fun z => N z r c) y) (j : Fin 2) :
    matPartial (fun z => M z + N z) j y = matPartial M j y + matPartial N j y := by
  ext r c
  exact partialDeriv2_add (hM r c) (hN r c) j

private lemma matPartial_sub {M N : E2 → Matrix (Fin 2) (Fin 2) ℝ} {y : E2}
    (hM : ∀ r c, DifferentiableAt ℝ (fun z => M z r c) y)
    (hN : ∀ r c, DifferentiableAt ℝ (fun z => N z r c) y) (j : Fin 2) :
    matPartial (fun z => M z - N z) j y = matPartial M j y - matPartial N j y := by
  ext r c
  exact partialDeriv2_sub (hM r c) (hN r c) j

private lemma matPartial_transpose (M : E2 → Matrix (Fin 2) (Fin 2) ℝ) (j : Fin 2) (y : E2) :
    matPartial (fun z => (M z)ᵀ) j y = (matPartial M j y)ᵀ := by
  ext r c
  rfl

private lemma matPartial_smul {f : E2 → ℝ} {M : E2 → Matrix (Fin 2) (Fin 2) ℝ} {y : E2}
    (hf : DifferentiableAt ℝ f y) (hM : ∀ r c, DifferentiableAt ℝ (fun z => M z r c) y)
    (j : Fin 2) :
    matPartial (fun z => f z • M z) j y =
      partialDeriv2 f j y • M y + f y • matPartial M j y := by
  ext r c
  exact partialDeriv2_mul hf (hM r c) j

private lemma matPartial_mul {M N : E2 → Matrix (Fin 2) (Fin 2) ℝ} {y : E2}
    (hM : ∀ r c, DifferentiableAt ℝ (fun z => M z r c) y)
    (hN : ∀ r c, DifferentiableAt ℝ (fun z => N z r c) y) (j : Fin 2) :
    matPartial (fun z => M z * N z) j y =
      matPartial M j y * N y + M y * matPartial N j y := by
  ext r c
  simp only [matPartial, Matrix.of_apply, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two]
  have h0 : DifferentiableAt ℝ (fun z => M z r 0 * N z 0 c) y := (hM r 0).mul (hN 0 c)
  have h1 : DifferentiableAt ℝ (fun z => M z r 1 * N z 1 c) y := (hM r 1).mul (hN 1 c)
  rw [partialDeriv2_add h0 h1,
    partialDeriv2_mul (hM r 0) (hN 0 c), partialDeriv2_mul (hM r 1) (hN 1 c)]
  ring

private lemma matPartial_comp {M : E2 → Matrix (Fin 2) (Fin 2) ℝ} {φ : E2 → E2} {y : E2}
    (hM : ∀ r c, DifferentiableAt ℝ (fun w => M w r c) (φ y))
    (hφ : DifferentiableAt ℝ φ y) (j : Fin 2) :
    matPartial (fun z => M (φ z)) j y =
      ∑ a : Fin 2, (fderiv ℝ φ y (basisVec2 j) a) • matPartial M a (φ y) := by
  ext r c
  simp only [matPartial, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact partialDeriv2_comp (hM r c) hφ j

private lemma matPartial_comm {U : Set E2} (hU : IsOpen U)
    {M : E2 → Matrix (Fin 2) (Fin 2) ℝ} (hM : ∀ r c, ContDiffOn ℝ ∞ (fun z => M z r c) U)
    {y : E2} (hy : y ∈ U) (i j : Fin 2) :
    matPartial (matPartial M j) i y = matPartial (matPartial M i) j y := by
  ext r c
  exact partialDeriv2_comm hU (hM r c) hy i j

private lemma diffAt_matMul {M N : E2 → Matrix (Fin 2) (Fin 2) ℝ} {y : E2}
    (hM : ∀ r c, DifferentiableAt ℝ (fun z => M z r c) y)
    (hN : ∀ r c, DifferentiableAt ℝ (fun z => N z r c) y) :
    ∀ r c, DifferentiableAt ℝ (fun z => (M z * N z) r c) y := by
  intro r c
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  exact ((hM r 0).mul (hN 0 c)).add ((hM r 1).mul (hN 1 c))

private def skew2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun r c =>
    match r, c with
    | ⟨0, _⟩, ⟨1, _⟩ => -1
    | ⟨1, _⟩, ⟨0, _⟩ => 1
    | _, _ => 0

private lemma skew2_00 : skew2 0 0 = 0 := rfl
private lemma skew2_01 : skew2 0 1 = -1 := rfl
private lemma skew2_10 : skew2 1 0 = 1 := rfl
private lemma skew2_11 : skew2 1 1 = 0 := rfl

private lemma transpose_mul_skew2_mul (J : Matrix (Fin 2) (Fin 2) ℝ) :
    Jᵀ * skew2 * J = J.det • skew2 := by
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [Matrix.mul_apply, Matrix.det_fin_two, Fin.sum_univ_two,
      skew2_00, skew2_01, skew2_10, skew2_11] <;> ring

private lemma sum_three (f : Fin 3 → ℝ) :
    ∑ k, f k = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ :=
  Fin.sum_univ_three f

/-! Section 3: Metric, Christoffel symbols, and 2D Riemann/Ricci identities -/

section Metric

variable [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]

private lemma metric_symm (p : S2) (i j : Fin 2) (y : E2) :
    metricInChart p y i j = metricInChart p y j i := by
  simp only [metricInChart, Matrix.of_apply]
  exact real_inner_comm _ _

private lemma metric_transpose (p : S2) (y : E2) :
    (metricInChart p y)ᵀ = metricInChart p y := by
  ext i j
  exact metric_symm p j i y

private lemma metric_det_ne_zero (p : S2) (y : E2) : (metricInChart p y).det ≠ 0 := by
  let e := extChartAt (𝓡 2) p
  let d : E2 →L[ℝ] TangentSpace (𝓡 2) (e.symm y) := mfderiv (𝓡 2) (𝓡 2) e.symm y
  have hd : Function.Injective d := by
    apply Function.LeftInverse.injective (g := mfderiv (𝓡 2) (𝓡 2) e (e.symm y))
    intro v
    exact DFunLike.congr_fun (chart_right_deriv p y) v
  change (Matrix.gram ℝ (fun i => d (basisVec2 i))).det ≠ 0
  apply Matrix.det_gram_ne_zero_iff_linearIndependent.mpr
  have h : LinearIndependent ℝ basisVec2 := by
    have heq : (⇑(EuclideanSpace.basisFun (Fin 2) ℝ) : Fin 2 → E2) = basisVec2 :=
      funext (EuclideanSpace.basisFun_apply (Fin 2) ℝ)
    rw [← heq]
    exact (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.linearIndependent
  exact h.map' d.toLinearMap (LinearMap.ker_eq_bot.mpr hd)

set_option maxHeartbeats 1000000 in
private lemma metric_smooth
    [IsContMDiffRiemannianBundle (𝓡 2) ∞ E2 (fun x : S2 => TangentSpace (𝓡 2) x)]
    (p : S2) (i j : Fin 2) : ContDiff ℝ ∞ (fun y => metricInChart p y i j) := by
  let e := extChartAt (𝓡 2) p
  have he : ContMDiff (𝓡 2) (𝓡 2) ∞ e.symm := by
    rw [← contMDiffOn_univ, ← chart_target p]
    exact contMDiffOn_extChartAt_symm p
  have hd : ContMDiff (𝓡 2).tangent (𝓡 2).tangent ∞
      (tangentMap (𝓡 2) (𝓡 2) (e.symm : E2 → S2)) :=
    he.contMDiff_tangentMap (by simp)
  have hv (k : Fin 2) : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
      (fun y => (⟨e.symm y, mfderiv (𝓡 2) (𝓡 2) e.symm y (basisVec2 k)⟩ :
        TangentBundle (𝓡 2) S2)) := by
    have hsection : ContMDiff (𝓡 2) (𝓡 2).tangent ∞
        (fun y : E2 => (⟨y, basisVec2 k⟩ : TangentBundle (𝓡 2) E2)) := by
      intro x
      apply (Bundle.contMDiffAt_section (IB := 𝓡 2) (F := E2)
        (E := TangentSpace (𝓡 2) (M := E2)) (n := ∞)
        (s := fun y : E2 => (basisVec2 k : TangentSpace (𝓡 2) y)) x).2
      simp only [trivializationAt_model_space_apply]
      exact contMDiffAt_const
    exact (hd.comp hsection).congr fun _ => rfl
  have hinner := ContMDiff.inner_bundle (IB := 𝓡 2) (F := E2)
    (E := TangentSpace (𝓡 2) (M := S2)) (hv i) (hv j)
  exact hinner.contDiff

private lemma christoffel_smooth
    [IsContMDiffRiemannianBundle (𝓡 2) ∞ E2 (fun x : S2 => TangentSpace (𝓡 2) x)]
    (p : S2) (k i j : Fin 2) : ContDiff ℝ ∞ (christoffelInChart p k i j) := by
  have hg := metric_smooth p
  have hdet : ContDiff ℝ ∞ (fun y => (metricInChart p y).det) := by
    simp only [Matrix.det_fin_two]
    exact ((hg 0 0).mul (hg 1 1)).sub ((hg 0 1).mul (hg 1 0))
  have hadj (r c : Fin 2) : ContDiff ℝ ∞ (fun y => (metricInChart p y).adjugate r c) := by
    fin_cases r <;> fin_cases c <;> simp [Matrix.adjugate_fin_two, hg, ContDiff.neg]
  have hinv (r c : Fin 2) : ContDiff ℝ ∞ (fun y => invMetricInChart p y r c) := by
    simp only [invMetricInChart, Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply,
      smul_eq_mul]
    exact (hdet.inv (metric_det_ne_zero p)).mul (hadj r c)
  have hpartial (r c l : Fin 2) :
      ContDiff ℝ ∞ (fun y => partialDeriv2 (fun z => metricInChart p z r c) l y) :=
    contDiff_partialDeriv2 (hg r c) l
  unfold christoffelInChart
  simp only [Fin.sum_univ_two]
  exact contDiff_const.mul
    (((hinv k 0).mul (((hpartial j 0 i).add (hpartial i 0 j)).sub (hpartial i j 0))).add
      ((hinv k 1).mul (((hpartial j 1 i).add (hpartial i 1 j)).sub (hpartial i j 1))))

private lemma christoffel_symm (p : S2) (k i j : Fin 2) (y : E2) :
    christoffelInChart p k i j y = christoffelInChart p k j i y := by
  unfold christoffelInChart
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  have hswap : (fun z => metricInChart p z i j) = (fun z => metricInChart p z j i) :=
    funext (metric_symm p i j)
  rw [hswap]
  ring

private noncomputable def gammaMat (p : S2) (j : Fin 2) (y : E2) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun a b => christoffelInChart p a b j y

private lemma gammaMat_compat (p : S2) (j : Fin 2) (y : E2) :
    matPartial (metricInChart p) j y =
      (gammaMat p j y)ᵀ * metricInChart p y + metricInChart p y * gammaMat p j y := by
  have hlower : metricInChart p y * gammaMat p j y =
      Matrix.of fun i k => (1 / 2 : ℝ) *
        (partialDeriv2 (fun z => metricInChart p z j i) k y +
         partialDeriv2 (fun z => metricInChart p z k i) j y -
         partialDeriv2 (fun z => metricInChart p z k j) i y) := by
    have h : gammaMat p j y = (metricInChart p y)⁻¹ *
        Matrix.of fun i k => (1 / 2 : ℝ) *
          (partialDeriv2 (fun z => metricInChart p z j i) k y +
           partialDeriv2 (fun z => metricInChart p z k i) j y -
           partialDeriv2 (fun z => metricInChart p z k j) i y) := by
      ext i k
      simp only [gammaMat, Matrix.of_apply, Matrix.mul_apply, christoffelInChart,
        invMetricInChart, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      ring
    rw [h, Matrix.mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr (metric_det_ne_zero p y))]
  ext i k
  have h1 := congr_fun (congr_fun hlower k) i
  have h2 := congr_fun (congr_fun hlower i) k
  simp only [matPartial, Matrix.of_apply, Matrix.add_apply, Matrix.mul_apply,
    Matrix.transpose_apply] at h1 h2 ⊢
  have hswap : (∑ l : Fin 2, gammaMat p j y l i * metricInChart p y l k) =
      ∑ l : Fin 2, metricInChart p y k l * gammaMat p j y l i := by
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [metric_symm p l k, mul_comm]
  rw [hswap, h1, h2]
  have hs1 : (fun z => metricInChart p z j k) = (fun z => metricInChart p z k j) :=
    funext (metric_symm p j k)
  have hs2 : (fun z => metricInChart p z i k) = (fun z => metricInChart p z k i) :=
    funext (metric_symm p i k)
  have hs3 : (fun z => metricInChart p z j i) = (fun z => metricInChart p z i j) :=
    funext (metric_symm p j i)
  rw [hs1, hs2, hs3]
  ring

private lemma gammaMat_unique (p : S2) (y : E2) (G : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
    (hG_symm : ∀ a i j : Fin 2, G j a i = G i a j)
    (hG_compat : ∀ j : Fin 2,
      matPartial (metricInChart p) j y =
        (G j)ᵀ * metricInChart p y + metricInChart p y * G j) :
    ∀ j : Fin 2, G j = gammaMat p j y := by
  have hdiff : ∀ j : Fin 2,
      (G j - gammaMat p j y)ᵀ * metricInChart p y +
        metricInChart p y * (G j - gammaMat p j y) = 0 := by
    intro j
    have h1 := hG_compat j
    have h2 := gammaMat_compat p j y
    rw [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub]
    have h3 : ((G j)ᵀ * metricInChart p y + metricInChart p y * G j) -
        ((gammaMat p j y)ᵀ * metricInChart p y + metricInChart p y * gammaMat p j y) = 0 := by
      rw [← h1, ← h2, sub_self]
    rw [← h3]
    abel
  let D : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun j => G j - gammaMat p j y
  have hD_symm : ∀ a i j : Fin 2, D j a i = D i a j := by
    intro a i j
    simp only [D, Matrix.sub_apply, gammaMat, Matrix.of_apply]
    rw [hG_symm a i j, christoffel_symm p a i j y]
  have hL : ∀ i j k : Fin 2,
      (metricInChart p y * D k) i j + (metricInChart p y * D k) j i = 0 := by
    intro i j k
    have h := congr_fun (congr_fun (hdiff k) i) j
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.zero_apply] at h ⊢
    have hsw : (∑ l : Fin 2, D k l i * metricInChart p y l j) =
        ∑ l : Fin 2, metricInChart p y j l * D k l i := by
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [metric_symm p l j, mul_comm]
    rw [← hsw]
    linarith
  have hR_symm : ∀ l i j : Fin 2, (metricInChart p y * D j) l i = (metricInChart p y * D i) l j := by
    intro l i j
    simp only [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hD_symm a i j]
  have hgD_zero : ∀ j : Fin 2, metricInChart p y * D j = 0 := by
    intro j
    ext l i
    have h1 := hL l i j
    have h2 := hL j l i
    have h3 := hL i j l
    rw [hR_symm l j i] at h2
    rw [hR_symm i j l, hR_symm j i l] at h3
    simp only [Matrix.zero_apply]
    linarith
  intro j
  have hDj : D j = 0 := by
    have h := congr_arg (fun M => (metricInChart p y)⁻¹ * M) (hgD_zero j)
    rw [← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (metric_det_ne_zero p y)),
      Matrix.one_mul, Matrix.mul_zero] at h
    exact h
  exact sub_eq_zero.mp hDj

private noncomputable def riemannBlock (p : S2) (y : E2) : Matrix (Fin 2) (Fin 2) ℝ :=
  matPartial (gammaMat p 0) 1 y - matPartial (gammaMat p 1) 0 y +
    gammaMat p 1 y * gammaMat p 0 y - gammaMat p 0 y * gammaMat p 1 y

private lemma metric_mul_riemannBlock_skew
    [IsContMDiffRiemannianBundle (𝓡 2) ∞ E2 (fun x : S2 => TangentSpace (𝓡 2) x)]
    (p : S2) (y : E2) :
    (metricInChart p y * riemannBlock p y)ᵀ + metricInChart p y * riemannBlock p y = 0 := by
  have hg_cd : ∀ r c, ContDiff ℝ ∞ (fun z => metricInChart p z r c) := metric_smooth p
  have hΓ_cd : ∀ j r c, ContDiff ℝ ∞ (fun z => gammaMat p j z r c) := fun j r c =>
    christoffel_smooth p r c j
  have hg_diff : ∀ r c, DifferentiableAt ℝ (fun z => metricInChart p z r c) y := fun r c =>
    (hg_cd r c).differentiable (by simp) y
  have hΓ_diff : ∀ j r c, DifferentiableAt ℝ (fun z => gammaMat p j z r c) y := fun j r c =>
    (hΓ_cd j r c).differentiable (by simp) y
  have hΓt_diff : ∀ j r c, DifferentiableAt ℝ (fun z => (gammaMat p j z)ᵀ r c) y := fun j r c =>
    hΓ_diff j c r
  have hstep : ∀ i j : Fin 2,
      matPartial (matPartial (metricInChart p) j) i y =
        (matPartial (gammaMat p j) i y + gammaMat p i y * gammaMat p j y)ᵀ * metricInChart p y +
        metricInChart p y * (matPartial (gammaMat p j) i y + gammaMat p i y * gammaMat p j y) +
        (gammaMat p j y)ᵀ * metricInChart p y * gammaMat p i y +
        (gammaMat p i y)ᵀ * metricInChart p y * gammaMat p j y := by
    intro i j
    have hfun : matPartial (metricInChart p) j = fun z =>
        (gammaMat p j z)ᵀ * metricInChart p z + metricInChart p z * gammaMat p j z :=
      funext (gammaMat_compat p j)
    rw [hfun]
    rw [matPartial_add (diffAt_matMul (hΓt_diff j) hg_diff) (diffAt_matMul hg_diff (hΓ_diff j)) i,
      matPartial_mul (hΓt_diff j) hg_diff i, matPartial_mul hg_diff (hΓ_diff j) i,
      matPartial_transpose, gammaMat_compat p i y]
    rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.add_mul, Matrix.mul_add,
      Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc,
      Matrix.mul_assoc]
    abel
  have hcomm : matPartial (matPartial (metricInChart p) 0) 1 y -
      matPartial (matPartial (metricInChart p) 1) 0 y = 0 := by
    rw [matPartial_comm isOpen_univ (fun r c => (hg_cd r c).contDiffOn) (Set.mem_univ y) 1 0,
      sub_self]
  rw [hstep 1 0, hstep 0 1] at hcomm
  have hR_eq : (metricInChart p y * riemannBlock p y)ᵀ + metricInChart p y * riemannBlock p y =
      ((matPartial (gammaMat p 0) 1 y + gammaMat p 1 y * gammaMat p 0 y)ᵀ * metricInChart p y +
        metricInChart p y * (matPartial (gammaMat p 0) 1 y + gammaMat p 1 y * gammaMat p 0 y) +
        (gammaMat p 0 y)ᵀ * metricInChart p y * gammaMat p 1 y +
        (gammaMat p 1 y)ᵀ * metricInChart p y * gammaMat p 0 y) -
      ((matPartial (gammaMat p 1) 0 y + gammaMat p 0 y * gammaMat p 1 y)ᵀ * metricInChart p y +
        metricInChart p y * (matPartial (gammaMat p 1) 0 y + gammaMat p 0 y * gammaMat p 1 y) +
        (gammaMat p 1 y)ᵀ * metricInChart p y * gammaMat p 0 y +
        (gammaMat p 0 y)ᵀ * metricInChart p y * gammaMat p 1 y) := by
    rw [Matrix.transpose_mul, metric_transpose p y]
    unfold riemannBlock
    simp only [Matrix.transpose_sub, Matrix.transpose_add, Matrix.sub_mul, Matrix.add_mul,
      Matrix.mul_sub, Matrix.mul_add]
    abel
  rw [hR_eq, hcomm]

private lemma ricci_eq_riemannBlock (p : S2) (y : E2) :
    ricciInChart p 0 0 y = riemannBlock p y 1 0 ∧
    ricciInChart p 0 1 y = riemannBlock p y 1 1 ∧
    ricciInChart p 1 0 y = -riemannBlock p y 0 0 ∧
    ricciInChart p 1 1 y = -riemannBlock p y 0 1 := by
  have hsymm_fun : ∀ a : Fin 2,
      christoffelInChart p a 1 0 = christoffelInChart p a 0 1 := fun a =>
    funext (christoffel_symm p a 1 0)
  have hsymm_pt : ∀ a : Fin 2,
      christoffelInChart p a 1 0 y = christoffelInChart p a 0 1 y := fun a =>
    christoffel_symm p a 1 0 y
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [ricciInChart, riemannBlock, matPartial, gammaMat, Matrix.of_apply,
      Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two,
      hsymm_fun, hsymm_pt] <;> ring

private lemma metric_mul_riemannBlock_eq_gauss
    [IsContMDiffRiemannianBundle (𝓡 2) ∞ E2 (fun x : S2 => TangentSpace (𝓡 2) x)]
    (p : S2) :
    let y₁ := extChartAt (𝓡 2) p p
    metricInChart p y₁ * riemannBlock p y₁ =
      ((metricInChart p y₁).det * gaussCurvature p) • skew2 := by
  intro y₁
  let g := metricInChart p y₁
  let R := riemannBlock p y₁
  let c : ℝ := (g * R) 1 0
  have hskew := metric_mul_riemannBlock_skew p y₁
  have h00 : (g * R) 0 0 = 0 := by
    have h := congr_fun (congr_fun hskew 0) 0
    simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.zero_apply] at h
    linarith
  have h11 : (g * R) 1 1 = 0 := by
    have h := congr_fun (congr_fun hskew 1) 1
    simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.zero_apply] at h
    linarith
  have h01 : (g * R) 0 1 = -c := by
    have h := congr_fun (congr_fun hskew 0) 1
    simp only [Matrix.add_apply, Matrix.transpose_apply, Matrix.zero_apply] at h
    linarith
  have hgR : g * R = c • skew2 := by
    ext r c'
    fin_cases r <;> fin_cases c' <;>
      simp [h00, h01, h11, c, skew2_00, skew2_01, skew2_10, skew2_11]
  have hdet : g.det ≠ 0 := metric_det_ne_zero p y₁
  have hR_eq : R = g⁻¹ * (c • skew2) := by
    rw [← hgR, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mul]
  have hgsym : g 1 0 = g 0 1 := metric_symm p 1 0 y₁
  have hinv_entry : ∀ r c' : Fin 2, g⁻¹ r c' = g.det⁻¹ * g.adjugate r c' := by
    intro r c'
    simp [Matrix.inv_def, Ring.inverse_eq_inv]
  have hR00 : R 0 0 = -(c / g.det) * g 0 1 := by
    rw [hR_eq]
    simp [Matrix.mul_apply, Fin.sum_univ_two, hinv_entry, Matrix.adjugate_fin_two,
      skew2_00, skew2_10]
    field_simp [hdet]
  have hR01 : R 0 1 = -(c / g.det) * g 1 1 := by
    rw [hR_eq]
    simp [Matrix.mul_apply, Fin.sum_univ_two, hinv_entry, Matrix.adjugate_fin_two,
      skew2_01, skew2_11]
    field_simp [hdet]
  have hR10 : R 1 0 = (c / g.det) * g 0 0 := by
    rw [hR_eq]
    simp [Matrix.mul_apply, Fin.sum_univ_two, hinv_entry, Matrix.adjugate_fin_two,
      skew2_00, skew2_10]
    field_simp [hdet]
  have hR11 : R 1 1 = (c / g.det) * g 0 1 := by
    rw [hR_eq]
    simp [Matrix.mul_apply, Fin.sum_univ_two, hinv_entry, Matrix.adjugate_fin_two,
      skew2_01, skew2_11, hgsym]
    field_simp [hdet]
  obtain ⟨hRic00, hRic01, hRic10, hRic11⟩ := ricci_eq_riemannBlock p y₁
  have hK : gaussCurvature p = c / g.det := by
    unfold gaussCurvature invMetricInChart
    simp only [Fin.sum_univ_two]
    change (1 / 2 : ℝ) *
      ((g⁻¹ 0 0 * ricciInChart p 0 0 y₁ + g⁻¹ 0 1 * ricciInChart p 0 1 y₁) +
       (g⁻¹ 1 0 * ricciInChart p 1 0 y₁ + g⁻¹ 1 1 * ricciInChart p 1 1 y₁)) = c / g.det
    rw [hRic00, hRic01, hRic10, hRic11]
    change (1 / 2 : ℝ) *
      ((g⁻¹ 0 0 * R 1 0 + g⁻¹ 0 1 * R 1 1) +
       (g⁻¹ 1 0 * -R 0 0 + g⁻¹ 1 1 * -R 0 1)) = c / g.det
    rw [hR00, hR01, hR10, hR11]
    have hg00 : g⁻¹ 0 0 = g.det⁻¹ * g 1 1 := by simp [hinv_entry, Matrix.adjugate_fin_two]
    have hg01 : g⁻¹ 0 1 = g.det⁻¹ * (-g 0 1) := by simp [hinv_entry, Matrix.adjugate_fin_two]
    have hg10 : g⁻¹ 1 0 = g.det⁻¹ * (-g 0 1) := by simp [hinv_entry, Matrix.adjugate_fin_two, hgsym]
    have hg11 : g⁻¹ 1 1 = g.det⁻¹ * g 0 0 := by simp [hinv_entry, Matrix.adjugate_fin_two]
    have hgdet : g.det = g 0 0 * g 1 1 - g 0 1 * g 0 1 := by simp [Matrix.det_fin_two, hgsym]
    rw [hg00, hg01, hg10, hg11]
    field_simp [hdet]
    rw [hgdet]
    ring
  rw [hgR, hK, mul_div_cancel₀ _ hdet]

/-! Section 4: Chart transition invariance of metric, B, Christoffel, Riemann, and Codazzi -/

private noncomputable def covBMat
    (B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p)
    (q : S2) (j : Fin 2) (z : E2) : Matrix (Fin 2) (Fin 2) ℝ :=
  matPartial (endomInChart B q) j z +
    gammaMat q j z * endomInChart B q z -
    endomInChart B q z * gammaMat q j z

private lemma codazzi_eq_covBMat
    (B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p)
    (q : S2) (k : Fin 2) (z : E2) :
    codazziInChart B q k 1 0 z = covBMat B q 1 z k 0 - covBMat B q 0 z k 1 := by
  simp only [codazziInChart, covDerivEndomInChart, covBMat, matPartial, gammaMat,
    Matrix.sub_apply, Matrix.add_apply, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_two]
  rw [christoffel_symm q k 1 0 z, christoffel_symm q k 0 1 z,
    christoffel_symm q 0 1 0 z, christoffel_symm q 1 1 0 z]
  ring

end Metric

private def toE2 {q : S2} (v : TangentSpace (𝓡 2) q) : E2 := v
private def fromE2 (q : S2) (v : E2) : TangentSpace (𝓡 2) q := v
private def fromT (y : E2) (v : E2) : TangentSpace (𝓡 2) y := v
private def toT {y : E2} (v : TangentSpace (𝓡 2) y) : E2 := v

private lemma endom_apply_congr
    (B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p)
    (p : S2) {q₁ q₂ : S2} (hq : q₁ = q₂) (u : E2) :
    toT (mfderiv (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p) q₁ (B q₁ (fromE2 q₁ u))) =
      toT (mfderiv (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p) q₂ (B q₂ (fromE2 q₂ u))) := by
  subst hq; rfl

private noncomputable def transMap (p₀ p : S2) : E2 → E2 :=
  (extChartAt (𝓡 2) p) ∘ (extChartAt (𝓡 2) p₀).symm

private def transDom (p₀ p : S2) : Set E2 :=
  (extChartAt (𝓡 2) p₀).symm ⁻¹' (extChartAt (𝓡 2) p).source

private noncomputable def transJac (p₀ p : S2) (z : E2) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun a b => (fderiv ℝ (transMap p₀ p) z (basisVec2 b)) a

private lemma extChartAt_symm_smooth (p : S2) :
    ContMDiff (𝓡 2) (𝓡 2) ∞ (extChartAt (𝓡 2) p).symm := by
  rw [← contMDiffOn_univ, ← chart_target p]
  exact contMDiffOn_extChartAt_symm p

private lemma transDom_open (p₀ p : S2) : IsOpen (transDom p₀ p) :=
  (isOpen_extChartAt_source p).preimage (extChartAt_symm_smooth p₀).continuous

private lemma transMap_contMDiffOn (p₀ p : S2) :
    ContMDiffOn (𝓡 2) (𝓡 2) ∞ (transMap p₀ p) (transDom p₀ p) :=
  (contMDiffOn_extChartAt (I := 𝓡 2) (x := p) (n := ∞)).comp
    (extChartAt_symm_smooth p₀).contMDiffOn (fun _ hz => by
      simpa [transDom, extChartAt_source] using hz)

private lemma transMap_contDiffOn (p₀ p : S2) :
    ContDiffOn ℝ ∞ (transMap p₀ p) (transDom p₀ p) :=
  contMDiffOn_iff_contDiffOn.mp (transMap_contMDiffOn p₀ p)

private lemma transMap_diffAt (p₀ p : S2) {z : E2} (hz : z ∈ transDom p₀ p) :
    DifferentiableAt ℝ (transMap p₀ p) z :=
  ((transMap_contDiffOn p₀ p).contDiffAt ((transDom_open p₀ p).mem_nhds hz)).differentiableAt
    (by simp)

private lemma transJac_contDiffOn (p₀ p : S2) (a b : Fin 2) :
    ContDiffOn ℝ ∞ (fun z => transJac p₀ p z a b) (transDom p₀ p) := by
  have hfd : ContDiffOn ℝ ∞ (fun z => fderiv ℝ (transMap p₀ p) z (basisVec2 b)) (transDom p₀ p) :=
    ((transMap_contDiffOn p₀ p).fderiv_of_isOpen (transDom_open p₀ p) (by simp)).clm_apply
      contDiffOn_const
  exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) a).contDiff.comp_contDiffOn hfd

private lemma transJac_diffAt (p₀ p : S2) {z : E2} (hz : z ∈ transDom p₀ p) (a b : Fin 2) :
    DifferentiableAt ℝ (fun u => transJac p₀ p u a b) z :=
  ((transJac_contDiffOn p₀ p a b).contDiffAt ((transDom_open p₀ p).mem_nhds hz)).differentiableAt
    (by simp)

private lemma transJac_deriv_symm (p₀ p : S2) {z : E2} (hz : z ∈ transDom p₀ p) (a : Fin 2) :
    matPartial (transJac p₀ p) 0 z a 1 = matPartial (transJac p₀ p) 1 z a 0 := by
  have hU := transDom_open p₀ p
  have hφa : ContDiffOn ℝ ∞ (fun u => transMap p₀ p u a) (transDom p₀ p) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) a).contDiff.comp_contDiffOn (transMap_contDiffOn p₀ p)
  have heq : ∀ u ∈ transDom p₀ p, ∀ b : Fin 2,
      transJac p₀ p u a b = partialDeriv2 (fun v => transMap p₀ p v a) b u := by
    intro u hu b
    have hproj := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) a).hasFDerivAt.comp u
      (transMap_diffAt p₀ p hu).hasFDerivAt
    have h1 := congr_arg (fun L => L (basisVec2 b)) hproj.fderiv
    change (fderiv ℝ (transMap p₀ p) u (basisVec2 b)) a =
      fderiv ℝ ((fun x : E2 => x a) ∘ transMap p₀ p) u (basisVec2 b)
    simpa [transJac] using h1.symm
  have h1 : partialDeriv2 (fun u => transJac p₀ p u a 1) 0 z =
      partialDeriv2 (partialDeriv2 (fun u => transMap p₀ p u a) 1) 0 z :=
    partialDeriv2_congr_on hU (fun u hu => heq u hu 1) hz 0
  have h2 : partialDeriv2 (fun u => transJac p₀ p u a 0) 1 z =
      partialDeriv2 (partialDeriv2 (fun u => transMap p₀ p u a) 0) 1 z :=
    partialDeriv2_congr_on hU (fun u hu => heq u hu 0) hz 1
  simp only [matPartial, Matrix.of_apply]
  rw [h1, h2]
  exact partialDeriv2_comm hU hφa hz 0 1

private lemma clm_basis_expansion {y : E2} {q : S2}
    (L : TangentSpace (𝓡 2) y →L[ℝ] TangentSpace (𝓡 2) q) (w : E2) :
    toE2 (L (fromT y w)) = ∑ i : Fin 2, w i • toE2 (L (fromT y (basisVec2 i))) := by
  have hw : fromT y w = ∑ i : Fin 2, w i • fromT y (basisVec2 i) := by
    change w = ∑ i : Fin 2, w i • basisVec2 i
    exact (basis_expansion w).symm
  have hL : L (fromT y w) = ∑ i : Fin 2, w i • L (fromT y (basisVec2 i)) := by
    rw [hw, map_sum]
    refine Finset.sum_congr rfl fun i _ => map_smul L (w i) (fromT y (basisVec2 i))
  exact hL

private lemma mfderiv_symm_eq_comp {f g : E2 → S2} {φ : E2 → E2} {z : E2}
    (heq : f =ᶠ[𝓝 z] g ∘ φ)
    (hg : MDifferentiableAt (𝓡 2) (𝓡 2) g (φ z))
    (hφ : MDifferentiableAt (𝓡 2) (𝓡 2) φ z)
    (v : E2) :
    toE2 (mfderiv (𝓡 2) (𝓡 2) f z (fromT z v)) =
      toE2 (mfderiv (𝓡 2) (𝓡 2) g (φ z) (fromT (φ z) (fderiv ℝ φ z v))) := by
  have h1 : mfderiv (𝓡 2) (𝓡 2) f z =
      (mfderiv (𝓡 2) (𝓡 2) g (φ z)).comp (mfderiv (𝓡 2) (𝓡 2) φ z) :=
    heq.mfderiv_eq.trans (mfderiv_comp z hg hφ)
  have h2 : toE2 (mfderiv (𝓡 2) (𝓡 2) f z (fromT z v)) =
      toE2 (mfderiv (𝓡 2) (𝓡 2) g (φ z) (mfderiv (𝓡 2) (𝓡 2) φ z (fromT z v))) :=
    DFunLike.congr_fun h1 (fromT z v)
  have hmf : mfderiv (𝓡 2) (𝓡 2) φ z = fderiv ℝ φ z := mfderiv_eq_fderiv
  have h3 : mfderiv (𝓡 2) (𝓡 2) φ z (fromT z v) = fromT (φ z) (fderiv ℝ φ z v) :=
    DFunLike.congr_fun hmf v
  exact h2.trans (congr_arg (fun w => toE2 (mfderiv (𝓡 2) (𝓡 2) g (φ z) w)) h3)

private lemma mfderiv_fwd_eq_comp {f g : S2 → E2} {φ : E2 → E2} {q : S2}
    (heq : f =ᶠ[𝓝 q] φ ∘ g)
    (hφ : MDifferentiableAt (𝓡 2) (𝓡 2) φ (g q))
    (hg : MDifferentiableAt (𝓡 2) (𝓡 2) g q)
    (u : TangentSpace (𝓡 2) q) :
    toT (mfderiv (𝓡 2) (𝓡 2) f q u) =
      fderiv ℝ φ (g q) (toT (mfderiv (𝓡 2) (𝓡 2) g q u)) := by
  have h1 : mfderiv (𝓡 2) (𝓡 2) f q =
      (mfderiv (𝓡 2) (𝓡 2) φ (g q)).comp (mfderiv (𝓡 2) (𝓡 2) g q) :=
    heq.mfderiv_eq.trans (mfderiv_comp q hφ hg)
  have h2 : toT (mfderiv (𝓡 2) (𝓡 2) f q u) =
      toT (mfderiv (𝓡 2) (𝓡 2) φ (g q) (mfderiv (𝓡 2) (𝓡 2) g q u)) :=
    DFunLike.congr_fun h1 u
  have h3 : mfderiv (𝓡 2) (𝓡 2) φ (g q) = fderiv ℝ φ (g q) := mfderiv_eq_fderiv
  exact h2.trans (DFunLike.congr_fun h3 _)

private lemma trans_mfderiv_symm_apply (p₀ p : S2) {z : E2} (hz : z ∈ transDom p₀ p) (v : E2) :
    toE2 (mfderiv (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p₀).symm z (fromT z v)) =
      toE2 (mfderiv (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p).symm (transMap p₀ p z)
        (fromT (transMap p₀ p z) (fderiv ℝ (transMap p₀ p) z v))) := by
  have heq : (extChartAt (𝓡 2) p₀).symm =ᶠ[𝓝 z] (extChartAt (𝓡 2) p).symm ∘ transMap p₀ p :=
    Filter.eventuallyEq_of_mem ((transDom_open p₀ p).mem_nhds hz) fun u hu =>
      ((extChartAt (𝓡 2) p).left_inv hu).symm
  have hmd1 : MDifferentiableAt (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p).symm (transMap p₀ p z) :=
    (extChartAt_symm_smooth p (transMap p₀ p z)).mdifferentiableAt (by simp)
  have hmd2 : MDifferentiableAt (𝓡 2) (𝓡 2) (transMap p₀ p) z :=
    ((transMap_contMDiffOn p₀ p).contMDiffAt
      ((transDom_open p₀ p).mem_nhds hz)).mdifferentiableAt (by simp)
  exact mfderiv_symm_eq_comp heq hmd1 hmd2 v

private lemma trans_mfderiv_fwd_apply (p₀ p : S2) {z : E2} (hz : z ∈ transDom p₀ p)
    (u : TangentSpace (𝓡 2) ((extChartAt (𝓡 2) p₀).symm z)) :
    toT (mfderiv (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p) ((extChartAt (𝓡 2) p₀).symm z) u) =
      fderiv ℝ (transMap p₀ p) z
        (toT (mfderiv (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) p₀) ((extChartAt (𝓡 2) p₀).symm z) u)) := by
  let e₀ := extChartAt (𝓡 2) p₀
  let e₁ := extChartAt (𝓡 2) p
  let q := e₀.symm z
  have hq_mem : q ∈ e₀.source ∩ e₁.source := ⟨chart_map_target p₀ z, hz⟩
  have hopen : IsOpen (e₀.source ∩ e₁.source) :=
    (isOpen_extChartAt_source p₀).inter (isOpen_extChartAt_source p)
  have heq : e₁ =ᶠ[𝓝 q] transMap p₀ p ∘ e₀ :=
    Filter.eventuallyEq_of_mem (hopen.mem_nhds hq_mem) fun r hr => by
      show e₁ r = e₁ (e₀.symm (e₀ r))
      rw [e₀.left_inv hr.1]
  have he₀q : e₀ q = z := chart_right_inv p₀ z
  have hmd1 : MDifferentiableAt (𝓡 2) (𝓡 2) (transMap p₀ p) (e₀ q) := by
    rw [he₀q]
    exact ((transMap_contMDiffOn p₀ p).contMDiffAt
      ((transDom_open p₀ p).mem_nhds hz)).mdifferentiableAt (by simp)
  have hmem_chart : (chartAt E2 p₀).source ∈ 𝓝 q := by
    have h := (isOpen_extChartAt_source p₀).mem_nhds hq_mem.1
    simpa [extChartAt_source] using h
  have hmd2 : MDifferentiableAt (𝓡 2) (𝓡 2) e₀ q :=
    ((contMDiffOn_extChartAt (I := 𝓡 2) (x := p₀) (n := ∞)).contMDiffAt
      hmem_chart).mdifferentiableAt (by simp)
  have h := mfderiv_fwd_eq_comp heq hmd1 hmd2 u
  rwa [he₀q] at h

private lemma trans_endom
    (B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p)
    (p₀ p : S2) {z : E2} (hz : z ∈ transDom p₀ p) :
    transJac p₀ p z * endomInChart B p₀ z =
      endomInChart B p (transMap p₀ p z) * transJac p₀ p z := by
  let e₀ := extChartAt (𝓡 2) p₀
  let e₁ := extChartAt (𝓡 2) p
  let y₁ := transMap p₀ p z
  let q₀ := e₀.symm z
  let q₁ := e₁.symm y₁
  have hpt : q₁ = q₀ := e₁.left_inv hz
  ext a j
  simp only [Matrix.mul_apply, endomInChart, Matrix.of_apply, transJac]
  have hlhs : (∑ k : Fin 2, (fderiv ℝ (transMap p₀ p) z (basisVec2 k) a) *
      (toT (mfderiv (𝓡 2) (𝓡 2) e₀ q₀
        (B q₀ (mfderiv (𝓡 2) (𝓡 2) e₀.symm z (fromT z (basisVec2 j))))) k)) =
      (toT (mfderiv (𝓡 2) (𝓡 2) e₁ q₀
        (B q₀ (mfderiv (𝓡 2) (𝓡 2) e₀.symm z (fromT z (basisVec2 j))))) a) := by
    let v : E2 := toT (mfderiv (𝓡 2) (𝓡 2) e₀ q₀
      (B q₀ (mfderiv (𝓡 2) (𝓡 2) e₀.symm z (fromT z (basisVec2 j)))))
    have hfwd := trans_mfderiv_fwd_apply p₀ p hz
      (B q₀ (mfderiv (𝓡 2) (𝓡 2) e₀.symm z (fromT z (basisVec2 j))))
    rw [hfwd]
    change (∑ k : Fin 2, fderiv ℝ (transMap p₀ p) z (basisVec2 k) a * v k) =
      (fderiv ℝ (transMap p₀ p) z v) a
    conv_rhs => rw [← basis_expansion v]
    rw [map_sum]
    simp only [Fin.sum_univ_two, PiLp.add_apply, map_smul, PiLp.smul_apply, smul_eq_mul]
    ring
  have hrhs : (∑ b : Fin 2,
      (toT (mfderiv (𝓡 2) (𝓡 2) e₁ q₁
        (B q₁ (mfderiv (𝓡 2) (𝓡 2) e₁.symm y₁ (fromT y₁ (basisVec2 b))))) a) *
      (fderiv ℝ (transMap p₀ p) z (basisVec2 j) b)) =
      (toT (mfderiv (𝓡 2) (𝓡 2) e₁ q₀
        (B q₀ (mfderiv (𝓡 2) (𝓡 2) e₀.symm z (fromT z (basisVec2 j))))) a) := by
    let w : E2 := fderiv ℝ (transMap p₀ p) z (basisVec2 j)
    let vb : Fin 2 → E2 := fun b => toE2 (mfderiv (𝓡 2) (𝓡 2) e₁.symm y₁ (fromT y₁ (basisVec2 b)))
    have harg : toE2 (mfderiv (𝓡 2) (𝓡 2) e₀.symm z (fromT z (basisVec2 j))) =
        ∑ b : Fin 2, w b • vb b := by
      rw [trans_mfderiv_symm_apply p₀ p hz (basisVec2 j)]
      exact clm_basis_expansion (mfderiv (𝓡 2) (𝓡 2) e₁.symm y₁) w
    have harg' : mfderiv (𝓡 2) (𝓡 2) e₀.symm z (fromT z (basisVec2 j)) =
        ∑ b : Fin 2, w b • fromE2 q₀ (vb b) := harg
    have hterm : ∀ b : Fin 2,
        toT (mfderiv (𝓡 2) (𝓡 2) e₁ q₁ (B q₁ (mfderiv (𝓡 2) (𝓡 2) e₁.symm y₁ (fromT y₁ (basisVec2 b))))) =
        toT (mfderiv (𝓡 2) (𝓡 2) e₁ q₀ (B q₀ (fromE2 q₀ (vb b)))) := fun b =>
      endom_apply_congr B p hpt (vb b)
    have hterm_a : ∀ b : Fin 2,
        toT (mfderiv (𝓡 2) (𝓡 2) e₁ q₁ (B q₁ (mfderiv (𝓡 2) (𝓡 2) e₁.symm y₁ (fromT y₁ (basisVec2 b))))) a =
        toT (mfderiv (𝓡 2) (𝓡 2) e₁ q₀ (B q₀ (fromE2 q₀ (vb b)))) a := fun b =>
      congr_arg (fun v : E2 => v a) (hterm b)
    simp_rw [hterm_a]
    rw [harg', map_sum, map_sum]
    have hsum_toT : ∀ (f : Fin 2 → TangentSpace (𝓡 2) (e₁ q₀)),
        toT (∑ b : Fin 2, f b) = ∑ b : Fin 2, toT (f b) := fun _ => rfl
    rw [hsum_toT]
    simp only [Fin.sum_univ_two, PiLp.add_apply, map_smul]
    change (toT (mfderiv (𝓡 2) (𝓡 2) e₁ q₀ (B q₀ (fromE2 q₀ (vb 0)))) a) * w 0 +
        (toT (mfderiv (𝓡 2) (𝓡 2) e₁ q₀ (B q₀ (fromE2 q₀ (vb 1)))) a) * w 1 =
      w 0 * (toT (mfderiv (𝓡 2) (𝓡 2) e₁ q₀ (B q₀ (fromE2 q₀ (vb 0)))) a) +
        w 1 * (toT (mfderiv (𝓡 2) (𝓡 2) e₁ q₀ (B q₀ (fromE2 q₀ (vb 1)))) a)
    ring
  exact hlhs.trans hrhs.symm

section Metric2

variable [RiemannianBundle (fun x : S2 => TangentSpace (𝓡 2) x)]

private lemma inner_tangent_congr {q₁ q₂ : S2} (hq : q₁ = q₂) (u v : E2) :
    @inner ℝ (TangentSpace (𝓡 2) q₁) _ (fromE2 q₁ u) (fromE2 q₁ v) =
      @inner ℝ (TangentSpace (𝓡 2) q₂) _ (fromE2 q₂ u) (fromE2 q₂ v) := by
  subst hq; rfl

private noncomputable def pullbackGamma (p₀ p : S2) (j : Fin 2) (z : E2) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  ∑ a : Fin 2, transJac p₀ p z a j • gammaMat p a (transMap p₀ p z)

private lemma trans_metric (p₀ p : S2) {z : E2} (hz : z ∈ transDom p₀ p) :
    metricInChart p₀ z =
      (transJac p₀ p z)ᵀ * metricInChart p (transMap p₀ p z) * transJac p₀ p z := by
  let e₀ := extChartAt (𝓡 2) p₀
  let e₁ := extChartAt (𝓡 2) p
  let y₁ := transMap p₀ p z
  let q₀ := e₀.symm z
  let q₁ := e₁.symm y₁
  have hpt : q₀ = q₁ := (e₁.left_inv hz).symm
  have hvec : ∀ k : Fin 2, toE2 (mfderiv (𝓡 2) (𝓡 2) e₀.symm z (fromT z (basisVec2 k))) =
      ∑ a : Fin 2, transJac p₀ p z a k •
        toE2 (mfderiv (𝓡 2) (𝓡 2) e₁.symm y₁ (fromT y₁ (basisVec2 a))) := by
    intro k
    rw [trans_mfderiv_symm_apply p₀ p hz (basisVec2 k)]
    exact clm_basis_expansion (mfderiv (𝓡 2) (𝓡 2) e₁.symm y₁)
      (fderiv ℝ (transMap p₀ p) z (basisVec2 k))
  ext i j
  simp only [metricInChart, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply]
  have hstep0 :
      @inner ℝ (TangentSpace (𝓡 2) q₀) _
        (mfderiv (𝓡 2) (𝓡 2) e₀.symm z (fromT z (basisVec2 i)))
        (mfderiv (𝓡 2) (𝓡 2) e₀.symm z (fromT z (basisVec2 j))) =
      @inner ℝ (TangentSpace (𝓡 2) q₁) _
        (fromE2 q₁ (toE2 (mfderiv (𝓡 2) (𝓡 2) e₀.symm z (fromT z (basisVec2 i)))))
        (fromE2 q₁ (toE2 (mfderiv (𝓡 2) (𝓡 2) e₀.symm z (fromT z (basisVec2 j))))) :=
    inner_tangent_congr hpt
      (toE2 (mfderiv (𝓡 2) (𝓡 2) e₀.symm z (fromT z (basisVec2 i))))
      (toE2 (mfderiv (𝓡 2) (𝓡 2) e₀.symm z (fromT z (basisVec2 j))))
  have hstep1 :
      @inner ℝ (TangentSpace (𝓡 2) q₁) _
        (fromE2 q₁ (toE2 (mfderiv (𝓡 2) (𝓡 2) e₀.symm z (fromT z (basisVec2 i)))))
        (fromE2 q₁ (toE2 (mfderiv (𝓡 2) (𝓡 2) e₀.symm z (fromT z (basisVec2 j))))) =
      @inner ℝ (TangentSpace (𝓡 2) q₁) _
        (∑ a : Fin 2, transJac p₀ p z a i •
          mfderiv (𝓡 2) (𝓡 2) e₁.symm y₁ (fromT y₁ (basisVec2 a)))
        (∑ b : Fin 2, transJac p₀ p z b j •
          mfderiv (𝓡 2) (𝓡 2) e₁.symm y₁ (fromT y₁ (basisVec2 b))) := by
    rw [hvec i, hvec j]
    rfl
  refine (hstep0.trans hstep1).trans ?_
  rw [sum_inner]
  have h1 : ∀ a : Fin 2,
      @inner ℝ (TangentSpace (𝓡 2) q₁) _
        (transJac p₀ p z a i • mfderiv (𝓡 2) (𝓡 2) e₁.symm y₁ (fromT y₁ (basisVec2 a)))
        (∑ b : Fin 2, transJac p₀ p z b j •
          mfderiv (𝓡 2) (𝓡 2) e₁.symm y₁ (fromT y₁ (basisVec2 b))) =
      ∑ b : Fin 2, transJac p₀ p z a i *
        @inner ℝ (TangentSpace (𝓡 2) q₁) _
          (mfderiv (𝓡 2) (𝓡 2) e₁.symm y₁ (fromT y₁ (basisVec2 a)))
          (mfderiv (𝓡 2) (𝓡 2) e₁.symm y₁ (fromT y₁ (basisVec2 b))) *
        transJac p₀ p z b j := by
    intro a
    rw [inner_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right]
    ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_mul]
  rfl

private lemma transJac_det_ne_zero (p₀ p : S2) {z : E2} (hz : z ∈ transDom p₀ p) :
    (transJac p₀ p z).det ≠ 0 := by
  intro h0
  have hdet := congr_arg Matrix.det (trans_metric p₀ p hz)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, h0] at hdet
  simp only [zero_mul, mul_zero] at hdet
  exact metric_det_ne_zero p₀ z hdet

private lemma trans_gauge
    [IsContMDiffRiemannianBundle (𝓡 2) ∞ E2 (fun x : S2 => TangentSpace (𝓡 2) x)]
    (p₀ p : S2) {z : E2} (hz : z ∈ transDom p₀ p) (j : Fin 2) :
    transJac p₀ p z * gammaMat p₀ j z =
      matPartial (transJac p₀ p) j z + pullbackGamma p₀ p j z * transJac p₀ p z := by
  let J := transJac p₀ p
  let A := pullbackGamma p₀ p
  let φ := transMap p₀ p
  let G : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun k =>
    (J z)⁻¹ * (matPartial J k z + A k z * J z)
  have hJG : ∀ k : Fin 2, J z * G k = matPartial J k z + A k z * J z := fun k => by
    dsimp only [G]
    rw [Matrix.mul_nonsing_inv_cancel_left _ _
      (isUnit_iff_ne_zero.mpr (transJac_det_ne_zero p₀ p hz))]
  have hG_symm : ∀ a i k : Fin 2, G k a i = G i a k := by
    have hnum : ∀ c i k : Fin 2,
        (matPartial J k z + A k z * J z) c i = (matPartial J i z + A i z * J z) c k := by
      intro c i k
      have hd : matPartial J k z c i = matPartial J i z c k := by
        fin_cases i <;> fin_cases k
        · rfl
        · exact (transJac_deriv_symm p₀ p hz c).symm
        · exact transJac_deriv_symm p₀ p hz c
        · rfl
      have hAJ : (A k z * J z) c i = (A i z * J z) c k := by
        simp only [A, J, pullbackGamma, Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply,
          Matrix.smul_apply, smul_eq_mul, gammaMat, Matrix.of_apply]
        rw [christoffel_symm p c 1 0 (transMap p₀ p z)]
        ring
      simp only [Matrix.add_apply]
      rw [hd, hAJ]
    intro a i k
    simp only [G, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hnum c i k]
  have hG_compat : ∀ k : Fin 2,
      matPartial (metricInChart p₀) k z =
        (G k)ᵀ * metricInChart p₀ z + metricInChart p₀ z * G k := by
    intro k
    have hJ_d : ∀ r c, DifferentiableAt ℝ (fun u => J u r c) z := transJac_diffAt p₀ p hz
    have hJt_d : ∀ r c, DifferentiableAt ℝ (fun u => (J u)ᵀ r c) z := fun r c => hJ_d c r
    have hg_p_d : ∀ r c, DifferentiableAt ℝ (fun w => metricInChart p w r c) (φ z) :=
      fun r c => (metric_smooth p r c).differentiable (by simp) (φ z)
    have hgφ_d : ∀ r c, DifferentiableAt ℝ (fun u => metricInChart p (φ u) r c) z :=
      fun r c => (hg_p_d r c).comp z (transMap_diffAt p₀ p hz)
    have hdg : matPartial (metricInChart p₀) k z =
        matPartial (fun u => (J u)ᵀ * metricInChart p (φ u) * J u) k z :=
      matPartial_congr_on (transDom_open p₀ p) (fun u hu => trans_metric p₀ p hu) hz k
    rw [hdg,
      matPartial_mul (diffAt_matMul hJt_d hgφ_d) hJ_d k,
      matPartial_mul hJt_d hgφ_d k,
      matPartial_transpose,
      matPartial_comp hg_p_d (transMap_diffAt p₀ p hz) k]
    have hsum_compat : (∑ a : Fin 2, (fderiv ℝ φ z (basisVec2 k) a) •
          matPartial (metricInChart p) a (φ z)) =
        (A k z)ᵀ * metricInChart p (φ z) + metricInChart p (φ z) * A k z := by
      simp only [A, pullbackGamma, gammaMat_compat p, Fin.sum_univ_two, Matrix.transpose_add,
        Matrix.transpose_smul, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
        Matrix.mul_smul, smul_add]
      have hJ0 : fderiv ℝ φ z (basisVec2 k) 0 = J z 0 k := rfl
      have hJ1 : fderiv ℝ φ z (basisVec2 k) 1 = J z 1 k := rfl
      rw [hJ0, hJ1]
      abel
    rw [hsum_compat, trans_metric p₀ p hz]
    have hmul_eq : (G k)ᵀ * ((J z)ᵀ * metricInChart p (φ z) * J z) +
        ((J z)ᵀ * metricInChart p (φ z) * J z) * G k =
        (J z * G k)ᵀ * metricInChart p (φ z) * J z +
        (J z)ᵀ * metricInChart p (φ z) * (J z * G k) := by
      rw [Matrix.transpose_mul (J z) (G k)]
      simp only [Matrix.mul_assoc]
    rw [hmul_eq, hJG k, Matrix.transpose_add, Matrix.transpose_mul]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
    abel
  have huniq := gammaMat_unique p₀ z G hG_symm hG_compat
  rw [← huniq j, hJG j]

private lemma trans_curv
    [IsContMDiffRiemannianBundle (𝓡 2) ∞ E2 (fun x : S2 => TangentSpace (𝓡 2) x)]
    (p₀ : S2) (y : E2) :
    let p := (extChartAt (𝓡 2) p₀).symm y
    metricInChart p₀ y * riemannBlock p₀ y =
      ((metricInChart p₀ y).det * gaussCurvature p) • skew2 := by
  let p : S2 := (extChartAt (𝓡 2) p₀).symm y
  let y₁ : E2 := extChartAt (𝓡 2) p p
  let J := transJac p₀ p
  let A := pullbackGamma p₀ p
  let φ := transMap p₀ p
  have hy_U : y ∈ transDom p₀ p := mem_extChartAt_source p
  have hU_open : IsOpen (transDom p₀ p) := transDom_open p₀ p
  have hφ_y : φ y = y₁ := rfl
  have hφ_d : DifferentiableAt ℝ φ y := transMap_diffAt p₀ p hy_U
  have hJ_d : ∀ r c, DifferentiableAt ℝ (fun u => J u r c) y := transJac_diffAt p₀ p hy_U
  have hΓ₀_d : ∀ j r c, DifferentiableAt ℝ (fun u => gammaMat p₀ j u r c) y :=
    fun j r c => (christoffel_smooth p₀ r c j).differentiable (by simp) y
  have hΓ₁_d : ∀ j r c, DifferentiableAt ℝ (fun w => gammaMat p j w r c) (φ y) :=
    fun j r c => (christoffel_smooth p r c j).differentiable (by simp) (φ y)
  have hA_d : ∀ j r c, DifferentiableAt ℝ (fun u => A j u r c) y := by
    intro j r c
    simp only [A, pullbackGamma, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two]
    exact ((hJ_d 0 j).mul ((hΓ₁_d 0 r c).comp y hφ_d)).add
      ((hJ_d 1 j).mul ((hΓ₁_d 1 r c).comp y hφ_d))
  have hd_gauge : ∀ i j : Fin 2,
      matPartial J i y * gammaMat p₀ j y + J y * matPartial (gammaMat p₀ j) i y =
        matPartial (matPartial J j) i y +
        matPartial (A j) i y * J y + A j y * matPartial J i y := by
    intro i j
    have h1 : matPartial (fun z => J z * gammaMat p₀ j z) i y =
        matPartial (fun z => matPartial J j z + A j z * J z) i y :=
      matPartial_congr_on hU_open (fun z hz => trans_gauge p₀ p hz j) hy_U i
    have hmatJ_d : ∀ r c, DifferentiableAt ℝ (fun z => matPartial J j z r c) y := fun r c =>
      ((contDiffOn_partialDeriv2 hU_open (transJac_contDiffOn p₀ p r c) j).contDiffAt
        (hU_open.mem_nhds hy_U)).differentiableAt (by simp)
    rw [matPartial_mul hJ_d (hΓ₀_d j) i,
      matPartial_add hmatJ_d (diffAt_matMul (hA_d j) hJ_d) i,
      matPartial_mul (hA_d j) hJ_d i] at h1
    rw [← add_assoc] at h1
    exact h1
  have hJ0 : matPartial J 0 y = J y * gammaMat p₀ 0 y - A 0 y * J y :=
    eq_sub_of_add_eq (trans_gauge p₀ p hy_U 0).symm
  have hJ1 : matPartial J 1 y = J y * gammaMat p₀ 1 y - A 1 y * J y :=
    eq_sub_of_add_eq (trans_gauge p₀ p hy_U 1).symm
  have hcommJ : matPartial (matPartial J 0) 1 y = matPartial (matPartial J 1) 0 y :=
    matPartial_comm hU_open (transJac_contDiffOn p₀ p) hy_U 1 0
  have hJR_A : J y * riemannBlock p₀ y =
      (matPartial (A 0) 1 y - matPartial (A 1) 0 y + A 1 y * A 0 y - A 0 y * A 1 y) * J y := by
    have hsub : (matPartial J 1 y * gammaMat p₀ 0 y + J y * matPartial (gammaMat p₀ 0) 1 y) -
        (matPartial J 0 y * gammaMat p₀ 1 y + J y * matPartial (gammaMat p₀ 1) 0 y) =
        (matPartial (matPartial J 0) 1 y + matPartial (A 0) 1 y * J y + A 0 y * matPartial J 1 y) -
        (matPartial (matPartial J 1) 0 y + matPartial (A 1) 0 y * J y + A 1 y * matPartial J 0 y) := by
      rw [hd_gauge 1 0, hd_gauge 0 1]
    rw [hcommJ] at hsub
    have hlhs_simp : (matPartial J 1 y * gammaMat p₀ 0 y + J y * matPartial (gammaMat p₀ 0) 1 y) -
        (matPartial J 0 y * gammaMat p₀ 1 y + J y * matPartial (gammaMat p₀ 1) 0 y) =
        J y * riemannBlock p₀ y - A 1 y * (J y * gammaMat p₀ 0 y) +
          A 0 y * (J y * gammaMat p₀ 1 y) := by
      rw [hJ1, hJ0]
      unfold riemannBlock
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_assoc]
      abel
    rw [hlhs_simp, trans_gauge p₀ p hy_U 0, trans_gauge p₀ p hy_U 1] at hsub
    have h2 : (J y * riemannBlock p₀ y - A 1 y * (matPartial J 0 y + A 0 y * J y) +
        A 0 y * (matPartial J 1 y + A 1 y * J y)) -
        ((matPartial (matPartial J 1) 0 y + matPartial (A 0) 1 y * J y + A 0 y * matPartial J 1 y) -
        (matPartial (matPartial J 1) 0 y + matPartial (A 1) 0 y * J y + A 1 y * matPartial J 0 y)) = 0 :=
      sub_eq_zero.mpr hsub
    apply sub_eq_zero.mp
    rw [← h2]
    simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
    abel
  have hA_curv : matPartial (A 0) 1 y - matPartial (A 1) 0 y + A 1 y * A 0 y - A 0 y * A 1 y =
      (J y).det • riemannBlock p y₁ := by
    have hdA : ∀ i j : Fin 2, matPartial (A j) i y =
        matPartial J i y 0 j • gammaMat p 0 y₁ +
        J y 0 j • (J y 0 i • matPartial (gammaMat p 0) 0 y₁ +
          J y 1 i • matPartial (gammaMat p 0) 1 y₁) +
        (matPartial J i y 1 j • gammaMat p 1 y₁ +
        J y 1 j • (J y 0 i • matPartial (gammaMat p 1) 0 y₁ +
          J y 1 i • matPartial (gammaMat p 1) 1 y₁)) := by
      intro i j
      have hΓφ : ∀ a : Fin 2, ∀ r c, DifferentiableAt ℝ (fun u => gammaMat p a (φ u) r c) y :=
        fun a r c => (hΓ₁_d a r c).comp y hφ_d
      have hterm : ∀ a : Fin 2, ∀ r c,
          DifferentiableAt ℝ (fun u => (J u a j • gammaMat p a (φ u)) r c) y :=
        fun a r c => (hJ_d a j).mul (hΓφ a r c)
      have hfun : A j = fun u => J u 0 j • gammaMat p 0 (φ u) + J u 1 j • gammaMat p 1 (φ u) := by
        ext u r c; simp [A, J, φ, pullbackGamma, Fin.sum_univ_two]
      rw [hfun, matPartial_add (hterm 0) (hterm 1) i,
        matPartial_smul (hJ_d 0 j) (hΓφ 0) i,
        matPartial_smul (hJ_d 1 j) (hΓφ 1) i,
        matPartial_comp (hΓ₁_d 0) hφ_d i,
        matPartial_comp (hΓ₁_d 1) hφ_d i]
      simp only [Fin.sum_univ_two, hφ_y]
      rfl
    rw [hdA 1 0, hdA 0 1]
    have hsym0 : matPartial J 1 y 0 0 = matPartial J 0 y 0 1 := (transJac_deriv_symm p₀ p hy_U 0).symm
    have hsym1 : matPartial J 1 y 1 0 = matPartial J 0 y 1 1 := (transJac_deriv_symm p₀ p hy_U 1).symm
    have hφ_eq : transMap p₀ p y = y₁ := rfl
    have hJ_eq : transJac p₀ p y = J y := rfl
    ext r c
    simp only [riemannBlock, A, pullbackGamma, hφ_eq, hJ_eq, Matrix.sub_apply, Matrix.add_apply,
      Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.det_fin_two,
      Fin.sum_univ_two, hsym0, hsym1]
    ring
  have hJR : J y * riemannBlock p₀ y = (J y).det • (riemannBlock p y₁ * J y) := by
    rw [hJR_A, hA_curv, Matrix.smul_mul]
  calc metricInChart p₀ y * riemannBlock p₀ y
      = (J y)ᵀ * metricInChart p y₁ * (J y * riemannBlock p₀ y) := by
          rw [trans_metric p₀ p hy_U, Matrix.mul_assoc]
          rfl
    _ = (J y).det • ((J y)ᵀ * (metricInChart p y₁ * riemannBlock p y₁) * J y) := by
          rw [hJR, Matrix.mul_smul]
          congr 1
          simp only [Matrix.mul_assoc]
    _ = (J y).det • ((J y)ᵀ * (((metricInChart p y₁).det * gaussCurvature p) • skew2) * J y) := by
          rw [metric_mul_riemannBlock_eq_gauss p]
    _ = ((J y).det * ((metricInChart p y₁).det * gaussCurvature p)) •
          ((J y)ᵀ * skew2 * J y) := by
          rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    _ = ((J y).det * ((metricInChart p y₁).det * gaussCurvature p) * (J y).det) • skew2 := by
          rw [transpose_mul_skew2_mul, smul_smul]
    _ = ((metricInChart p₀ y).det * gaussCurvature p) • skew2 := by
          have hdet : (metricInChart p₀ y).det =
              (J y).det * (metricInChart p y₁).det * (J y).det := by
            rw [trans_metric p₀ p hy_U, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
            rfl
          rw [hdet]
          congr 1; ring

private lemma trans_det_and_codazzi
    [IsContMDiffRiemannianBundle (𝓡 2) ∞ E2 (fun x : S2 => TangentSpace (𝓡 2) x)]
    (B : (p : S2) → TangentSpace (𝓡 2) p →L[ℝ] TangentSpace (𝓡 2) p)
    (hB : IsIntrinsicShapeOperator B) (p₀ : S2) (y : E2) :
    (endomInChart B p₀ y).det = gaussCurvature ((extChartAt (𝓡 2) p₀).symm y) ∧
    (∀ k : Fin 2, codazziInChart B p₀ k 1 0 y = 0) := by
  let p : S2 := (extChartAt (𝓡 2) p₀).symm y
  let y₁ : E2 := extChartAt (𝓡 2) p p
  let J := transJac p₀ p
  let A := pullbackGamma p₀ p
  let φ := transMap p₀ p
  have hy_U : y ∈ transDom p₀ p := mem_extChartAt_source p
  have hU_open : IsOpen (transDom p₀ p) := transDom_open p₀ p
  have hφ_y : φ y = y₁ := rfl
  have hφ_d : DifferentiableAt ℝ φ y := transMap_diffAt p₀ p hy_U
  have hJ_d : ∀ r c, DifferentiableAt ℝ (fun u => J u r c) y := transJac_diffAt p₀ p hy_U
  have hdetB_y : (endomInChart B p₀ y).det = gaussCurvature p := by
    have h1 := congr_arg Matrix.det (trans_endom B p₀ p hy_U)
    rw [Matrix.det_mul, Matrix.det_mul] at h1
    have h2 : (endomInChart B p₀ y).det = (endomInChart B p y₁).det :=
      mul_left_cancel₀ (transJac_det_ne_zero p₀ p hy_U) (h1.trans (mul_comm _ _))
    exact h2.trans (hB.2.2.2.1 p)
  have hB₀_d : ∀ r c, DifferentiableAt ℝ (fun u => endomInChart B p₀ u r c) y := by
    intro r c
    have hcd : ContDiff ℝ 2 (fun u => endomInChart B p₀ u r c) := by
      rw [← contDiffOn_univ, ← chart_target p₀]
      exact hB.1 p₀ r c
    exact hcd.differentiable (by simp) y
  have hB₁_d : ∀ r c, DifferentiableAt ℝ (fun u => endomInChart B p u r c) (φ y) := by
    intro r c
    have hcd : ContDiff ℝ 2 (fun u => endomInChart B p u r c) := by
      rw [← contDiffOn_univ, ← chart_target p]
      exact hB.1 p r c
    exact hcd.differentiable (by simp) (φ y)
  have hcov_trans : ∀ j : Fin 2,
      J y * covBMat B p₀ j y = (∑ a : Fin 2, J y a j • covBMat B p a y₁) * J y := by
    intro j
    have hBφ_d : ∀ r c, DifferentiableAt ℝ (fun z => endomInChart B p (φ z) r c) y :=
      fun r c => (hB₁_d r c).comp y hφ_d
    have h1 : matPartial (fun z => J z * endomInChart B p₀ z) j y =
        matPartial (fun z => endomInChart B p (φ z) * J z) j y :=
      matPartial_congr_on hU_open (fun z hz => trans_endom B p₀ p hz) hy_U j
    rw [matPartial_mul hJ_d hB₀_d j, matPartial_mul hBφ_d hJ_d j,
      matPartial_comp hB₁_d hφ_d j, hφ_y] at h1
    have hJj : matPartial J j y = J y * gammaMat p₀ j y - A j y * J y :=
      eq_sub_of_add_eq (trans_gauge p₀ p hy_U j).symm
    have hBJ : endomInChart B p y₁ * J y = J y * endomInChart B p₀ y :=
      (trans_endom B p₀ p hy_U).symm
    rw [hJj] at h1
    have hsum_eq : (∑ a : Fin 2, J y a j • covBMat B p a y₁) * J y =
        (∑ a : Fin 2, (fderiv ℝ φ y (basisVec2 j) a) • matPartial (endomInChart B p) a y₁) * J y +
          A j y * (J y * endomInChart B p₀ y) - endomInChart B p y₁ * (A j y * J y) := by
      have hAj : A j y = J y 0 j • gammaMat p 0 y₁ + J y 1 j • gammaMat p 1 y₁ := by
        change ∑ a : Fin 2, J y a j • gammaMat p a y₁ = _
        rw [Fin.sum_univ_two]
      have hJ0 : fderiv ℝ φ y (basisVec2 j) 0 = J y 0 j := rfl
      have hJ1 : fderiv ℝ φ y (basisVec2 j) 1 = J y 1 j := rfl
      rw [hAj]
      simp only [covBMat, Fin.sum_univ_two, hJ0, hJ1, smul_sub, smul_add,
        Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_add,
        Matrix.mul_assoc, hBJ]
      abel
    rw [hsum_eq]
    unfold covBMat
    have h3 : ((J y * gammaMat p₀ j y - A j y * J y) * endomInChart B p₀ y +
        J y * matPartial (endomInChart B p₀) j y) -
      ((∑ a : Fin 2, (fderiv ℝ φ y (basisVec2 j) a) • matPartial (endomInChart B p) a y₁) * J y +
        endomInChart B p y₁ * (J y * gammaMat p₀ j y - A j y * J y)) = 0 :=
      sub_eq_zero.mpr h1
    have hBJ_G : endomInChart B p y₁ * (J y * gammaMat p₀ j y) =
        J y * (endomInChart B p₀ y * gammaMat p₀ j y) := by
      rw [← Matrix.mul_assoc, hBJ, Matrix.mul_assoc]
    apply sub_eq_zero.mp
    rw [← h3]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_assoc, hBJ_G]
    abel
  have hJcod : ∀ c : Fin 2,
      J y c 0 * codazziInChart B p₀ 0 1 0 y + J y c 1 * codazziInChart B p₀ 1 1 0 y = 0 := by
    intro c
    have h1 := congr_fun (congr_fun (hcov_trans 1) c) 0
    have h0 := congr_fun (congr_fun (hcov_trans 0) c) 1
    have hcod_p : codazziInChart B p c 1 0 y₁ = 0 := hB.2.2.2.2 p c 1 0
    rw [codazzi_eq_covBMat] at hcod_p
    rw [codazzi_eq_covBMat, codazzi_eq_covBMat]
    have hsub : (J y * covBMat B p₀ 1 y) c 0 - (J y * covBMat B p₀ 0 y) c 1 =
        ((∑ a : Fin 2, J y a 1 • covBMat B p a y₁) * J y) c 0 -
        ((∑ a : Fin 2, J y a 0 • covBMat B p a y₁) * J y) c 1 := by
      rw [h1, h0]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul] at hsub
    have hfac : J y c 0 * (covBMat B p₀ 1 y 0 0 - covBMat B p₀ 0 y 0 1) +
        J y c 1 * (covBMat B p₀ 1 y 1 0 - covBMat B p₀ 0 y 1 1) =
        (J y 0 0 * J y 1 1 - J y 0 1 * J y 1 0) *
          (covBMat B p 1 y₁ c 0 - covBMat B p 0 y₁ c 1) := by
      linear_combination hsub
    rw [hfac, hcod_p, mul_zero]
  have hdetJ : J y 0 0 * J y 1 1 - J y 0 1 * J y 1 0 ≠ 0 := by
    simpa [Matrix.det_fin_two] using transJac_det_ne_zero p₀ p hy_U
  have hc0 := hJcod 0
  have hc1 := hJcod 1
  refine ⟨hdetB_y, fun k => ?_⟩
  fin_cases k
  · have hmul : (J y 0 0 * J y 1 1 - J y 0 1 * J y 1 0) * codazziInChart B p₀ 0 1 0 y = 0 := by
      linear_combination J y 1 1 * hc0 - J y 0 1 * hc1
    exact (mul_eq_zero.mp hmul).resolve_left hdetJ
  · have hmul : (J y 0 0 * J y 1 1 - J y 0 1 * J y 1 0) * codazziInChart B p₀ 1 1 0 y = 0 := by
      linear_combination -J y 1 0 * hc0 + J y 0 0 * hc1
    exact (mul_eq_zero.mp hmul).resolve_left hdetJ

end Metric2

end OMA.P_mo_283568_R1_H2_R1_H1_R1_H1_R1_H2

open OMA.S_mo_283568 OMA.P_mo_283568_R1_H2_R1_H1_R1_H1_R1_H2 in
theorem result : OMA.R_mo_283568_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro _ _ B hB p₀ y
  dsimp only
  have hCurv := trans_curv p₀ y
  obtain ⟨hdetB, hCod⟩ := trans_det_and_codazzi B hB p₀ y
  let g := metricInChart p₀ y
  let Bm := endomInChart B p₀ y
  let sff : E2 → Matrix (Fin 2) (Fin 2) ℝ := fun z => metricInChart p₀ z * endomInChart B p₀ z
  have hg_diff : ∀ r c, DifferentiableAt ℝ (fun z => metricInChart p₀ z r c) y := fun r c =>
    (metric_smooth p₀ r c).differentiable (by simp) y
  have hB_diff : ∀ r c, DifferentiableAt ℝ (fun z => endomInChart B p₀ z r c) y := by
    intro r c
    have hcd : ContDiff ℝ 2 (fun z => endomInChart B p₀ z r c) := by
      rw [← contDiffOn_univ, ← chart_target p₀]
      exact hB.1 p₀ r c
    exact hcd.differentiable (by simp) y
  have hsff_diff : ∀ r c, DifferentiableAt ℝ (fun z => sff z r c) y :=
    diffAt_matMul hg_diff hB_diff
  let Bblock : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun r c => Bm r 0 * sff y c 1 - Bm r 1 * sff y c 0
  have hBblock_eq : g * Bblock = -((g.det * Bm.det) • skew2) := by
    have hs00 : skew2 0 0 = 0 := rfl
    have hs01 : skew2 0 1 = -1 := rfl
    have hs10 : skew2 1 0 = 1 := rfl
    have hs11 : skew2 1 1 = 0 := rfl
    ext r c
    fin_cases r <;> fin_cases c <;>
      simp [Bblock, sff, g, Bm, hs00, hs01, hs10, hs11, Matrix.mul_apply, Matrix.det_fin_two,
        Fin.sum_univ_two] <;> ring
  have hTopLeft : riemannBlock p₀ y + Bblock = 0 := by
    have hmul : g * (riemannBlock p₀ y + Bblock) = 0 := by
      rw [Matrix.mul_add, hCurv, hBblock_eq, ← hdetB]
      abel
    have h := congr_arg (fun M => g⁻¹ * M) hmul
    rw [← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (metric_det_ne_zero p₀ y)),
      Matrix.one_mul, Matrix.mul_zero] at h
    exact h
  have hBotLeft : ∀ c : Fin 2,
      partialDeriv2 (fun z => -sff z c 0) 1 y - partialDeriv2 (fun z => -sff z c 1) 0 y +
        (-sff y 0 1 * christoffelInChart p₀ 0 c 0 y + -sff y 1 1 * christoffelInChart p₀ 1 c 0 y) -
        (-sff y 0 0 * christoffelInChart p₀ 0 c 1 y + -sff y 1 0 * christoffelInChart p₀ 1 c 1 y) = 0 := by
    intro c
    rw [partialDeriv2_neg (hsff_diff c 0) 1, partialDeriv2_neg (hsff_diff c 1) 0]
    have hd0 : partialDeriv2 (fun z => sff z c 0) 1 y =
        (matPartial (metricInChart p₀) 1 y * Bm + g * matPartial (endomInChart B p₀) 1 y) c 0 := by
      have h := congr_fun (congr_fun (matPartial_mul hg_diff hB_diff 1) c) 0
      simpa [matPartial, sff, g, Bm] using h
    have hd1 : partialDeriv2 (fun z => sff z c 1) 0 y =
        (matPartial (metricInChart p₀) 0 y * Bm + g * matPartial (endomInChart B p₀) 0 y) c 1 := by
      have h := congr_fun (congr_fun (matPartial_mul hg_diff hB_diff 0) c) 1
      simpa [matPartial, sff, g, Bm] using h
    rw [hd0, hd1, gammaMat_compat p₀ 1 y, gammaMat_compat p₀ 0 y]
    have hcod0 := hCod 0
    have hcod1 := hCod 1
    rw [codazzi_eq_covBMat] at hcod0 hcod1
    simp only [covBMat, matPartial, gammaMat, sff, g, Bm, Matrix.add_apply, Matrix.sub_apply,
      Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_two] at hcod0 hcod1 ⊢
    have hcsym0 : christoffelInChart p₀ 0 1 0 y = christoffelInChart p₀ 0 0 1 y :=
      christoffel_symm p₀ 0 1 0 y
    have hcsym1 : christoffelInChart p₀ 1 1 0 y = christoffelInChart p₀ 1 0 1 y :=
      christoffel_symm p₀ 1 1 0 y
    simp only [hcsym0, hcsym1] at hcod0 hcod1 ⊢
    linear_combination -(metricInChart p₀ y c 0) * hcod0 - (metricInChart p₀ y c 1) * hcod1
  have hBotRight : (-sff y 0 1 * Bm 0 0 + -sff y 1 1 * Bm 1 0) -
      (-sff y 0 0 * Bm 0 1 + -sff y 1 0 * Bm 1 1) = 0 := by
    have hgsym := metric_symm p₀ 1 0 y
    simp only [sff, Bm, Matrix.mul_apply, Fin.sum_univ_two, hgsym]
    ring
  ext r c
  fin_cases r <;> fin_cases c
  · have h := congr_fun (congr_fun hTopLeft 0) 0
    simp only [riemannBlock, Bblock, matPartial, gammaMat, sff, Bm, Matrix.sub_apply,
      Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply, sum_three,
      Fin.sum_univ_two] at h ⊢
    linarith
  · have h := congr_fun (congr_fun hTopLeft 0) 1
    simp only [riemannBlock, Bblock, matPartial, gammaMat, sff, Bm, Matrix.sub_apply,
      Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply, sum_three,
      Fin.sum_univ_two] at h ⊢
    linarith
  · have h := hCod 0
    rw [codazzi_eq_covBMat] at h
    simp only [covBMat, matPartial, gammaMat, Matrix.sub_apply, Matrix.add_apply,
      Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply, sum_three, Fin.sum_univ_two] at h ⊢
    rw [christoffel_symm p₀ 0 1 0 y, christoffel_symm p₀ 1 1 0 y] at h
    rw [christoffel_symm p₀ 0 1 0 y]
    linarith
  · have h := congr_fun (congr_fun hTopLeft 1) 0
    simp only [riemannBlock, Bblock, matPartial, gammaMat, sff, Bm, Matrix.sub_apply,
      Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply, sum_three,
      Fin.sum_univ_two] at h ⊢
    linarith
  · have h := congr_fun (congr_fun hTopLeft 1) 1
    simp only [riemannBlock, Bblock, matPartial, gammaMat, sff, Bm, Matrix.sub_apply,
      Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply, sum_three,
      Fin.sum_univ_two] at h ⊢
    linarith
  · have h := hCod 1
    rw [codazzi_eq_covBMat] at h
    simp only [covBMat, matPartial, gammaMat, Matrix.sub_apply, Matrix.add_apply,
      Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply, sum_three, Fin.sum_univ_two] at h ⊢
    rw [christoffel_symm p₀ 0 1 0 y, christoffel_symm p₀ 1 1 0 y] at h
    rw [christoffel_symm p₀ 1 1 0 y]
    linarith
  · have h := hBotLeft 0
    simp only [sff, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply,
      Matrix.zero_apply, sum_three] at h ⊢
    linarith
  · have h := hBotLeft 1
    simp only [sff, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply,
      Matrix.zero_apply, sum_three] at h ⊢
    linarith
  · simp only [sff, Bm, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply,
      Matrix.zero_apply, sum_three, partialDeriv2_const] at hBotRight ⊢
    linarith

end Child1

namespace Child2

-- Credit: @bigdegenenergy

namespace OMA.P_mo_283568_R1_H2_R1_H1_R1_H1_R1_H3

open OMA.S_mo_283568 Bundle MeasureTheory Filter Topology
open scoped Bundle ContDiff Manifold

private abbrev Mat3 := E3 →L[ℝ] E3

private noncomputable def toE2 (u v : ℝ) : E2 :=
  u • basisVec2 0 + v • basisVec2 1

private lemma toE2_apply_zero (u v : ℝ) : toE2 u v 0 = u := by
  simp [toE2, basisVec2]

private lemma toE2_apply_one (u v : ℝ) : toE2 u v 1 = v := by
  simp [toE2, basisVec2]

private lemma toE2_eta (y : E2) : toE2 (y 0) (y 1) = y := by
  ext i
  fin_cases i
  · exact toE2_apply_zero (y 0) (y 1)
  · exact toE2_apply_one (y 0) (y 1)

private lemma continuous_toE2 : Continuous (fun p : ℝ × ℝ => toE2 p.1 p.2) := by
  unfold toE2
  fun_prop

private lemma hasDerivAt_toE2_fst (u v : ℝ) :
    HasDerivAt (fun s => toE2 s v) (basisVec2 0) u := by
  have h1 : HasDerivAt (fun s : ℝ => s • basisVec2 0) ((1 : ℝ) • basisVec2 0) u :=
    (hasDerivAt_id u).smul_const (basisVec2 0)
  simpa [toE2] using h1.add_const (v • basisVec2 1)

private lemma hasDerivAt_toE2_snd (u v : ℝ) :
    HasDerivAt (fun t => toE2 u t) (basisVec2 1) v := by
  have h1 : HasDerivAt (fun t : ℝ => t • basisVec2 1) ((1 : ℝ) • basisVec2 1) v :=
    (hasDerivAt_id v).smul_const (basisVec2 1)
  simpa [toE2] using h1.const_add (u • basisVec2 0)

private lemma abs_coord_le_norm_E2 (h : E2) (i : Fin 2) : |h i| ≤ ‖h‖ := by
  have h1 := PiLp.norm_apply_le h i
  simpa [Real.norm_eq_abs] using h1

private lemma norm_toE2_le (u v : ℝ) : ‖toE2 u v‖ ≤ |u| + |v| := by
  unfold toE2
  calc ‖u • basisVec2 0 + v • basisVec2 1‖
      ≤ ‖u • basisVec2 0‖ + ‖v • basisVec2 1‖ := norm_add_le _ _
    _ = |u| * ‖basisVec2 0‖ + |v| * ‖basisVec2 1‖ := by simp [norm_smul, Real.norm_eq_abs]
    _ = |u| + |v| := by simp [basisVec2]

private lemma hasFDerivAt_of_continuous_partials {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f D0 D1 : E2 → F} (y : E2)
    (hD0_cont : ContinuousAt D0 y)
    (h0 : ∀ u v : ℝ, HasDerivAt (fun s => f (toE2 s v)) (D0 (toE2 u v)) u)
    (h1 : HasDerivAt (fun t => f (toE2 (y 0) t)) (D1 y) (y 1)) :
    HasFDerivAt f
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight (D0 y)) +
       ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight (D1 y))) y := by
  let L : E2 →L[ℝ] F :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight (D0 y) +
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight (D1 y)
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hD0_ball : ∀ᶠ z in 𝓝 y, ‖D0 z - D0 y‖ ≤ c / 2 := by
    have hlt := Metric.tendsto_nhds.mp hD0_cont.tendsto (c / 2) (by linarith)
    filter_upwards [hlt] with z hz
    rw [dist_eq_norm] at hz
    exact hz.le
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.eventually_nhds_iff.mp hD0_ball
  have h1_o := (hasDerivAt_iff_isLittleO_nhds_zero.mp h1)
  rw [Asymptotics.isLittleO_iff] at h1_o
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.eventually_nhds_iff.mp (h1_o (by linarith : 0 < c / 2))
  refine Metric.eventually_nhds_iff.mpr ⟨min (δ₁ / 2) δ₂, lt_min (by linarith) hδ₂, ?_⟩
  intro h hh
  rw [dist_zero_right] at hh
  have hh1 : ‖h‖ < δ₁ / 2 := hh.trans_le (min_le_left _ _)
  have hh2 : ‖h‖ < δ₂ := hh.trans_le (min_le_right _ _)
  have hL : L h = h 0 • D0 y + h 1 • D1 y := rfl
  have hyh : y + h = toE2 (y 0 + h 0) (y 1 + h 1) := by
    ext i
    fin_cases i
    · simp [toE2_apply_zero]
    · simp [toE2_apply_one]
  have hy_f : f y = f (toE2 (y 0) (y 1)) := by rw [toE2_eta]
  have hsplit : f (y + h) - f y - L h =
      ((f (toE2 (y 0 + h 0) (y 1 + h 1)) - (y 0 + h 0) • D0 y) -
       (f (toE2 (y 0) (y 1 + h 1)) - (y 0) • D0 y)) +
      (f (toE2 (y 0) (y 1 + h 1)) - f (toE2 (y 0) (y 1)) - h 1 • D1 y) := by
    rw [hyh, hy_f, hL, add_smul]
    abel
  let g : ℝ → F := fun s => f (toE2 s (y 1 + h 1)) - s • D0 y
  have hg_diff : ∀ s ∈ Set.uIcc (y 0) (y 0 + h 0),
      HasDerivAt g (D0 (toE2 s (y 1 + h 1)) - D0 y) s := by
    intro s _
    have hs1 := h0 s (y 1 + h 1)
    have hs2 : HasDerivAt (fun r : ℝ => r • D0 y) (D0 y) s := by
      simpa using (hasDerivAt_id s).smul_const (D0 y)
    exact hs1.fun_sub hs2
  have hg_bound : ∀ s ∈ Set.uIcc (y 0) (y 0 + h 0),
      ‖D0 (toE2 s (y 1 + h 1)) - D0 y‖ ≤ c / 2 := by
    intro s hs
    apply hball₁
    rw [dist_eq_norm]
    have hdiff : toE2 s (y 1 + h 1) - y = toE2 (s - y 0) (h 1) := by
      ext i
      fin_cases i
      · simp [toE2_apply_zero]
      · simp [toE2_apply_one]
    rw [hdiff]
    have hs_dist : |s - y 0| ≤ |h 0| := by
      rcases le_total (y 0) (y 0 + h 0) with hle | hle
      · rw [Set.uIcc_of_le hle] at hs
        rw [abs_of_nonneg (by linarith [hs.1]), abs_of_nonneg (by linarith)]
        linarith [hs.2]
      · rw [Set.uIcc_of_ge hle] at hs
        rw [abs_of_nonpos (by linarith [hs.2]), abs_of_nonpos (by linarith)]
        linarith [hs.1]
    calc ‖toE2 (s - y 0) (h 1)‖ ≤ |s - y 0| + |h 1| := norm_toE2_le _ _
      _ ≤ |h 0| + |h 1| := by linarith
      _ ≤ ‖h‖ + ‖h‖ := add_le_add (abs_coord_le_norm_E2 h 0) (abs_coord_le_norm_E2 h 1)
      _ < δ₁ := by linarith
  have hpart1 : ‖g (y 0 + h 0) - g (y 0)‖ ≤ (c / 2) * |h 0| := by
    have hconv : Convex ℝ (Set.uIcc (y 0) (y 0 + h 0)) := convex_uIcc _ _
    have h1' := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := g) (f' := fun s => D0 (toE2 s (y 1 + h 1)) - D0 y)
      (fun s hs => (hg_diff s hs).hasDerivWithinAt) hg_bound hconv
      Set.left_mem_uIcc Set.right_mem_uIcc
    simpa [Real.norm_eq_abs] using h1'
  have hpart2 : ‖f (toE2 (y 0) (y 1 + h 1)) - f (toE2 (y 0) (y 1)) - h 1 • D1 y‖ ≤
      (c / 2) * |h 1| := by
    have hdist : dist (h 1) 0 < δ₂ := by
      rw [dist_zero_right, Real.norm_eq_abs]
      exact (abs_coord_le_norm_E2 h 1).trans_lt hh2
    have := hball₂ hdist
    simpa [Real.norm_eq_abs] using this
  rw [hsplit]
  calc ‖(g (y 0 + h 0) - g (y 0)) +
          (f (toE2 (y 0) (y 1 + h 1)) - f (toE2 (y 0) (y 1)) - h 1 • D1 y)‖
      ≤ ‖g (y 0 + h 0) - g (y 0)‖ +
          ‖f (toE2 (y 0) (y 1 + h 1)) - f (toE2 (y 0) (y 1)) - h 1 • D1 y‖ := norm_add_le _ _
    _ ≤ (c / 2) * |h 0| + (c / 2) * |h 1| := add_le_add hpart1 hpart2
    _ ≤ (c / 2) * ‖h‖ + (c / 2) * ‖h‖ := by
        gcongr
        · exact abs_coord_le_norm_E2 h 0
        · exact abs_coord_le_norm_E2 h 1
    _ = c * ‖h‖ := by ring

private noncomputable def mat3FrobSq (A : Mat3) : ℝ :=
  ∑ j : Fin 3, ‖A (basisVec3 j)‖ ^ 2

private lemma mat3FrobSq_nonneg (A : Mat3) : 0 ≤ mat3FrobSq A :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma mat3FrobSq_eq_zero_iff (A : Mat3) : mat3FrobSq A = 0 ↔ A = 0 := by
  constructor
  · intro h
    have hcol : ∀ j : Fin 3, A (basisVec3 j) = 0 := by
      intro j
      have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ =>
        sq_nonneg ‖A (basisVec3 k)‖)).mp h j (Finset.mem_univ j)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hj)
    ext v
    have hv : v = v 0 • basisVec3 0 + v 1 • basisVec3 1 + v 2 • basisVec3 2 := by
      ext k
      fin_cases k <;> simp [basisVec3]
    rw [hv]
    simp [map_add, map_smul, hcol]
  · rintro rfl
    simp [mat3FrobSq]

private lemma mat3_inner_mul_le (A M : Mat3) :
    ∑ j : Fin 3, inner ℝ (A (basisVec3 j)) ((A * M) (basisVec3 j)) ≤
      3 * ‖M‖ * mat3FrobSq A := by
  have h1 : ∀ j : Fin 3, (A * M) (basisVec3 j) =
      ∑ k : Fin 3, (M (basisVec3 j) k) • A (basisVec3 k) := by
    intro j
    have hMj : M (basisVec3 j) = ∑ k : Fin 3, (M (basisVec3 j) k) • basisVec3 k := by
      ext r
      fin_cases r <;> simp [basisVec3, Fin.sum_univ_three]
    change A (M (basisVec3 j)) = _
    conv_lhs => rw [hMj]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => map_smul A _ _
  have hsum : ∑ j : Fin 3, inner ℝ (A (basisVec3 j)) ((A * M) (basisVec3 j)) =
      ∑ j : Fin 3, ∑ k : Fin 3,
        (M (basisVec3 j) k) * inner ℝ (A (basisVec3 j)) (A (basisVec3 k)) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [h1 j, inner_sum]
    refine Finset.sum_congr rfl fun k _ => by rw [real_inner_smul_right]
  rw [hsum]
  have hle : ∑ j : Fin 3, ∑ k : Fin 3,
      (M (basisVec3 j) k) * inner ℝ (A (basisVec3 j)) (A (basisVec3 k)) ≤
      ∑ j : Fin 3, ∑ k : Fin 3,
        ‖M‖ * (‖A (basisVec3 j)‖ ^ 2 + ‖A (basisVec3 k)‖ ^ 2) / 2 := by
    refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
    have hMkj : |M (basisVec3 j) k| ≤ ‖M‖ := by
      have h_a : |M (basisVec3 j) k| ≤ ‖M (basisVec3 j)‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (M (basisVec3 j)) k
      have h_b : ‖M (basisVec3 j)‖ ≤ ‖M‖ * ‖basisVec3 j‖ := M.le_opNorm _
      have h_c : ‖basisVec3 j‖ = 1 := by simp [basisVec3]
      rw [h_c, mul_one] at h_b
      linarith
    have hcs : |inner ℝ (A (basisVec3 j)) (A (basisVec3 k))| ≤
        ‖A (basisVec3 j)‖ * ‖A (basisVec3 k)‖ := abs_real_inner_le_norm _ _
    have hterm : M (basisVec3 j) k * inner ℝ (A (basisVec3 j)) (A (basisVec3 k)) ≤
        |M (basisVec3 j) k| * |inner ℝ (A (basisVec3 j)) (A (basisVec3 k))| := by
      calc _ ≤ |M (basisVec3 j) k * inner ℝ (A (basisVec3 j)) (A (basisVec3 k))| := le_abs_self _
        _ = _ := abs_mul _ _
    have hprod : |M (basisVec3 j) k| * |inner ℝ (A (basisVec3 j)) (A (basisVec3 k))| ≤
        ‖M‖ * (‖A (basisVec3 j)‖ * ‖A (basisVec3 k)‖) := by
      gcongr
    have ham : ‖A (basisVec3 j)‖ * ‖A (basisVec3 k)‖ ≤
        (‖A (basisVec3 j)‖ ^ 2 + ‖A (basisVec3 k)‖ ^ 2) / 2 := by
      nlinarith [sq_nonneg (‖A (basisVec3 j)‖ - ‖A (basisVec3 k)‖)]
    have hMnn : 0 ≤ ‖M‖ := norm_nonneg M
    nlinarith
  refine hle.trans (le_of_eq ?_)
  unfold mat3FrobSq
  simp [Fin.sum_univ_three]
  ring

private lemma mat3_linear_ode_unique_right {W M : ℝ → Mat3} (hM : Continuous M)
    (hW : ∀ t : ℝ, HasDerivAt W (W t * M t) t) {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) (h0 : W t₀ = 0) :
    W t₁ = 0 := by
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := t₀) (b := t₁)).exists_bound_of_continuousOn hM.continuousOn
  let K' : ℝ := max K 0
  have hK' : ∀ t ∈ Set.Icc t₀ t₁, ‖M t‖ ≤ K' := fun t ht => (hK t ht).trans (le_max_left K 0)
  let φ : ℝ → ℝ := fun t => Real.exp (-6 * K' * t) * mat3FrobSq (W t)
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ
      (Real.exp (-6 * K' * t) *
        (-6 * K' * mat3FrobSq (W t) +
          2 * ∑ j : Fin 3, inner ℝ (W t (basisVec3 j)) ((W t * M t) (basisVec3 j)))) t := by
    intro t
    have hexp : HasDerivAt (fun s => Real.exp (-6 * K' * s))
        (Real.exp (-6 * K' * t) * (-6 * K')) t := by
      have hlin : HasDerivAt (fun s : ℝ => -6 * K' * s) (-6 * K') t := by
        simpa using (hasDerivAt_id t).const_mul (-6 * K')
      exact hlin.exp
    have hfrob : HasDerivAt (fun s => mat3FrobSq (W s))
        (2 * ∑ j : Fin 3, inner ℝ (W t (basisVec3 j)) ((W t * M t) (basisVec3 j))) t := by
      unfold mat3FrobSq
      have hterm : ∀ j : Fin 3, HasDerivAt (fun s => ‖W s (basisVec3 j)‖ ^ 2)
          (2 * inner ℝ (W t (basisVec3 j)) ((W t * M t) (basisVec3 j))) t := by
        intro j
        have hj : HasDerivAt (fun s => W s (basisVec3 j)) ((W t * M t) (basisVec3 j)) t :=
          (ContinuousLinearMap.apply ℝ E3 (basisVec3 j)).hasFDerivAt.comp_hasDerivAt t (hW t)
        have hinner := hj.inner ℝ hj
        have hfun : (fun s => ‖W s (basisVec3 j)‖ ^ 2) =
            fun s => inner ℝ (W s (basisVec3 j)) (W s (basisVec3 j)) := by
          funext s; rw [real_inner_self_eq_norm_sq]
        rw [hfun]
        refine hinner.congr_deriv ?_
        rw [real_inner_comm ((W t * M t) (basisVec3 j)) (W t (basisVec3 j))]
        ring
      have hsum : HasDerivAt (fun s => ∑ j : Fin 3, ‖W s (basisVec3 j)‖ ^ 2)
          (∑ j : Fin 3, 2 * inner ℝ (W t (basisVec3 j)) ((W t * M t) (basisVec3 j))) t :=
        HasDerivAt.fun_sum fun j _ => hterm j
      exact hsum.congr_deriv (Finset.mul_sum _ _ _).symm
    refine (hexp.fun_mul hfrob).congr_deriv ?_
    ring
  have hφ_anti : AntitoneOn φ (Set.Icc t₀ t₁) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc t₀ t₁)
      (fun t _ => (hφ_deriv t).continuousAt.continuousWithinAt)
      (fun t _ => (hφ_deriv t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [(hφ_deriv t).deriv]
    have htIcc : t ∈ Set.Icc t₀ t₁ := interior_subset ht
    have hMle : ‖M t‖ ≤ K' := hK' t htIcc
    have hin := mat3_inner_mul_le (W t) (M t)
    have hnn := mat3FrobSq_nonneg (W t)
    have hexp_pos : 0 ≤ Real.exp (-6 * K' * t) := (Real.exp_pos _).le
    refine mul_nonpos_of_nonneg_of_nonpos hexp_pos ?_
    nlinarith
  have hφ_le : φ t₁ ≤ φ t₀ := hφ_anti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  have hφ0 : φ t₀ = 0 := by simp [φ, h0, mat3FrobSq]
  have hφ1_nn : 0 ≤ φ t₁ := mul_nonneg (Real.exp_pos _).le (mat3FrobSq_nonneg (W t₁))
  have hφ1_eq : φ t₁ = 0 := le_antisymm (hφ_le.trans_eq hφ0) hφ1_nn
  have hfrob0 : mat3FrobSq (W t₁) = 0 := by
    rcases mul_eq_zero.mp hφ1_eq with hexp | h
    · exact absurd hexp (Real.exp_pos _).ne'
    · exact h
  exact (mat3FrobSq_eq_zero_iff (W t₁)).mp hfrob0

private lemma mat3_linear_ode_unique {W M : ℝ → Mat3} (hM : Continuous M)
    (hW : ∀ t : ℝ, HasDerivAt W (W t * M t) t) (t₀ : ℝ) (h0 : W t₀ = 0) :
    ∀ t : ℝ, W t = 0 := by
  intro t
  rcases le_total t₀ t with hle | hle
  · exact mat3_linear_ode_unique_right hM hW hle h0
  · let W' : ℝ → Mat3 := fun s => W (-s)
    let M' : ℝ → Mat3 := fun s => -(M (-s))
    have hM' : Continuous M' := (hM.comp continuous_neg).neg
    have hW' : ∀ s : ℝ, HasDerivAt W' (W' s * M' s) s := by
      intro s
      have hcomp : HasDerivAt W' ((-1 : ℝ) • (W (-s) * M (-s))) s :=
        (hW (-s)).scomp s (hasDerivAt_neg s)
      refine hcomp.congr_deriv ?_
      ext v
      simp [W', M']
    have h0' : W' (-t₀) = 0 := by simp [W', h0]
    have hres := mat3_linear_ode_unique_right hM' hW' (neg_le_neg hle) h0'
    simpa [W'] using hres

private lemma norm_integral_abs_sub_pow_le {f : ℝ → Mat3} {v₀ v C : ℝ} {n : ℕ}
    (_hC : 0 ≤ C) (hf : ∀ t ∈ Set.uIcc v₀ v, ‖f t‖ ≤ C * |t - v₀| ^ n / (n.factorial : ℝ)) :
    ‖∫ t in v₀..v, f t‖ ≤ C * |v - v₀| ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  rcases le_total v₀ v with hle | hle
  · have hbound : ∀ t ∈ Set.Ioc v₀ v, ‖f t‖ ≤ C * (t - v₀) ^ n / (n.factorial : ℝ) := by
      intro t ht
      have ht' : t ∈ Set.uIcc v₀ v := by rw [Set.uIcc_of_le hle]; exact ⟨ht.1.le, ht.2⟩
      have := hf t ht'
      rwa [abs_of_nonneg (by linarith [ht.1])] at this
    have hint : IntervalIntegrable (fun t => C * (t - v₀) ^ n / (n.factorial : ℝ)) volume v₀ v :=
      ((continuous_const.mul ((continuous_id.sub continuous_const).pow n)).div_const _).intervalIntegrable v₀ v
    have h1 := intervalIntegral.norm_integral_le_of_norm_le hle
      (Filter.Eventually.of_forall hbound) hint
    have hval : ∫ t in v₀..v, C * (t - v₀) ^ n / (n.factorial : ℝ) =
        C * (v - v₀) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
      have hderiv : ∀ t ∈ Set.uIcc v₀ v,
          HasDerivAt (fun s => C * (s - v₀) ^ (n + 1) / ((n + 1).factorial : ℝ))
            (C * (t - v₀) ^ n / (n.factorial : ℝ)) t := by
        intro t _
        have hd0 : HasDerivAt (fun s : ℝ => s - v₀) 1 t := (hasDerivAt_id t).sub_const v₀
        have hd1 : HasDerivAt (fun s : ℝ => (s - v₀) ^ (n + 1))
            (((n + 1 : ℕ) : ℝ) * (t - v₀) ^ n * 1) t := hd0.fun_pow (n + 1)
        have hd2 := (hd1.const_mul C).div_const ((n + 1).factorial : ℝ)
        refine hd2.congr_deriv ?_
        rw [Nat.factorial_succ]
        push_cast
        have hfac : ((n.factorial : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
        have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
        field_simp
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
      simp
    rw [hval] at h1
    rwa [abs_of_nonneg (by linarith)]
  · rw [intervalIntegral.integral_symm, norm_neg]
    have hbound : ∀ t ∈ Set.Ioc v v₀, ‖f t‖ ≤ C * (v₀ - t) ^ n / (n.factorial : ℝ) := by
      intro t ht
      have ht' : t ∈ Set.uIcc v₀ v := by rw [Set.uIcc_of_ge hle]; exact ⟨ht.1.le, ht.2⟩
      have := hf t ht'
      rwa [abs_of_nonpos (by linarith [ht.2]), neg_sub] at this
    have hint : IntervalIntegrable (fun t => C * (v₀ - t) ^ n / (n.factorial : ℝ)) volume v v₀ :=
      ((continuous_const.mul ((continuous_const.sub continuous_id).pow n)).div_const _).intervalIntegrable v v₀
    have h1 := intervalIntegral.norm_integral_le_of_norm_le hle
      (Filter.Eventually.of_forall hbound) hint
    have hval : ∫ t in v..v₀, C * (v₀ - t) ^ n / (n.factorial : ℝ) =
        C * (v₀ - v) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
      have hderiv : ∀ t ∈ Set.uIcc v v₀,
          HasDerivAt (fun s => -(C * (v₀ - s) ^ (n + 1) / ((n + 1).factorial : ℝ)))
            (C * (v₀ - t) ^ n / (n.factorial : ℝ)) t := by
        intro t _
        have hd0 : HasDerivAt (fun s : ℝ => v₀ - s) (-1 : ℝ) t := by
          simpa using (hasDerivAt_const t v₀).fun_sub (hasDerivAt_id t)
        have hd1 : HasDerivAt (fun s : ℝ => (v₀ - s) ^ (n + 1))
            (((n + 1 : ℕ) : ℝ) * (v₀ - t) ^ n * (-1 : ℝ)) t := hd0.fun_pow (n + 1)
        have hd2 := ((hd1.const_mul C).div_const ((n + 1).factorial : ℝ)).fun_neg
        refine hd2.congr_deriv ?_
        rw [Nat.factorial_succ]
        push_cast
        have hfac : ((n.factorial : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
        have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
        field_simp
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
      simp
    rw [hval] at h1
    rwa [abs_of_nonpos (by linarith), neg_sub]

private noncomputable def pbSeq (A : ℝ → Mat3) (M : ℝ → ℝ → Mat3) (v₀ : ℝ) :
    ℕ → ℝ → ℝ → Mat3
  | 0 => fun u _ => A u
  | n + 1 => fun u v => ∫ t in v₀..v, pbSeq A M v₀ n u t * M u t

private noncomputable def pbSeqU (A A' : ℝ → Mat3) (M Mu : ℝ → ℝ → Mat3) (v₀ : ℝ) :
    ℕ → ℝ → ℝ → Mat3
  | 0 => fun u _ => A' u
  | n + 1 => fun u v =>
      ∫ t in v₀..v, (pbSeqU A A' M Mu v₀ n u t * M u t + pbSeq A M v₀ n u t * Mu u t)

private lemma pbSeq_continuous {A : ℝ → Mat3} {M : ℝ → ℝ → Mat3} (v₀ : ℝ)
    (hA : Continuous A) (hM : Continuous (fun p : ℝ × ℝ => M p.1 p.2)) :
    ∀ n : ℕ, Continuous (fun p : ℝ × ℝ => pbSeq A M v₀ n p.1 p.2)
  | 0 => hA.comp continuous_fst
  | n + 1 => by
      have ih := pbSeq_continuous v₀ hA hM n
      have hprod : Continuous (fun p : ℝ × ℝ => pbSeq A M v₀ n p.1 p.2 * M p.1 p.2) := ih.mul hM
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
        (μ := volume) (a₀ := v₀) (f := fun (p : ℝ × ℝ) t => pbSeq A M v₀ n p.1 t * M p.1 t)
        (by
          have : Function.uncurry (fun (p : ℝ × ℝ) t => pbSeq A M v₀ n p.1 t * M p.1 t) =
              (fun q : ℝ × ℝ => pbSeq A M v₀ n q.1 q.2 * M q.1 q.2) ∘
                (fun r : (ℝ × ℝ) × ℝ => (r.1.1, r.2)) := rfl
          rw [this]
          exact hprod.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
        continuous_snd

private lemma pbSeqU_continuous {A A' : ℝ → Mat3} {M Mu : ℝ → ℝ → Mat3} (v₀ : ℝ)
    (hA : Continuous A) (hA' : Continuous A')
    (hM : Continuous (fun p : ℝ × ℝ => M p.1 p.2))
    (hMu : Continuous (fun p : ℝ × ℝ => Mu p.1 p.2)) :
    ∀ n : ℕ, Continuous (fun p : ℝ × ℝ => pbSeqU A A' M Mu v₀ n p.1 p.2)
  | 0 => hA'.comp continuous_fst
  | n + 1 => by
      have ih := pbSeqU_continuous v₀ hA hA' hM hMu n
      have ihY := pbSeq_continuous v₀ hA hM n
      have hcomb : Continuous (fun q : ℝ × ℝ =>
          pbSeqU A A' M Mu v₀ n q.1 q.2 * M q.1 q.2 +
          pbSeq A M v₀ n q.1 q.2 * Mu q.1 q.2) :=
        (ih.mul hM).add (ihY.mul hMu)
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
        (μ := volume) (a₀ := v₀)
        (f := fun (p : ℝ × ℝ) t =>
          pbSeqU A A' M Mu v₀ n p.1 t * M p.1 t + pbSeq A M v₀ n p.1 t * Mu p.1 t)
        (by
          have : Function.uncurry (fun (p : ℝ × ℝ) t =>
              pbSeqU A A' M Mu v₀ n p.1 t * M p.1 t + pbSeq A M v₀ n p.1 t * Mu p.1 t) =
              (fun q : ℝ × ℝ =>
                pbSeqU A A' M Mu v₀ n q.1 q.2 * M q.1 q.2 +
                pbSeq A M v₀ n q.1 q.2 * Mu q.1 q.2) ∘
                (fun r : (ℝ × ℝ) × ℝ => (r.1.1, r.2)) := rfl
          rw [this]
          exact hcomb.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
        continuous_snd

private lemma pbSeq_norm_le {A : ℝ → Mat3} {M : ℝ → ℝ → Mat3} {v₀ u₁ u₂ v₁ v₂ C B : ℝ}
    (hv₀ : v₀ ∈ Set.Icc v₁ v₂) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hA_bd : ∀ u ∈ Set.Icc u₁ u₂, ‖A u‖ ≤ C)
    (hM_bd : ∀ u ∈ Set.Icc u₁ u₂, ∀ v ∈ Set.Icc v₁ v₂, ‖M u v‖ ≤ B) :
    ∀ (n : ℕ), ∀ u ∈ Set.Icc u₁ u₂, ∀ v ∈ Set.Icc v₁ v₂,
      ‖pbSeq A M v₀ n u v‖ ≤ C * (B * |v - v₀|) ^ n / (n.factorial : ℝ)
  | 0, u, hu, _, _ => by
      simp [pbSeq]
      exact hA_bd u hu
  | n + 1, u, hu, v, hv => by
      have ih := pbSeq_norm_le hv₀ hC hB hA_bd hM_bd n
      have hcb : 0 ≤ C * B ^ (n + 1) := by positivity
      have hbound : ∀ t ∈ Set.uIcc v₀ v,
          ‖pbSeq A M v₀ n u t * M u t‖ ≤
            (C * B ^ (n + 1)) * |t - v₀| ^ n / (n.factorial : ℝ) := by
        intro t ht
        have ht_Icc : t ∈ Set.Icc v₁ v₂ := Set.uIcc_subset_Icc hv₀ hv ht
        have hY := ih u hu t ht_Icc
        have hM := hM_bd u hu t ht_Icc
        have hmul := norm_mul_le (pbSeq A M v₀ n u t) (M u t)
        have hpow : (B * |t - v₀|) ^ n = B ^ n * |t - v₀| ^ n := mul_pow B |t - v₀| n
        calc ‖pbSeq A M v₀ n u t * M u t‖
            ≤ ‖pbSeq A M v₀ n u t‖ * ‖M u t‖ := hmul
          _ ≤ (C * (B * |t - v₀|) ^ n / (n.factorial : ℝ)) * B := by gcongr
          _ = (C * B ^ (n + 1)) * |t - v₀| ^ n / (n.factorial : ℝ) := by
              rw [hpow, pow_succ]; ring
      have hres := norm_integral_abs_sub_pow_le hcb hbound
      simpa [pbSeq, mul_pow, mul_assoc] using hres

private lemma pbSeqU_norm_le {A A' : ℝ → Mat3} {M Mu : ℝ → ℝ → Mat3} {v₀ u₁ u₂ v₁ v₂ C B : ℝ}
    (hv₀ : v₀ ∈ Set.Icc v₁ v₂) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hA_bd : ∀ u ∈ Set.Icc u₁ u₂, ‖A u‖ ≤ C)
    (hA'_bd : ∀ u ∈ Set.Icc u₁ u₂, ‖A' u‖ ≤ C)
    (hM_bd : ∀ u ∈ Set.Icc u₁ u₂, ∀ v ∈ Set.Icc v₁ v₂, ‖M u v‖ ≤ B)
    (hMu_bd : ∀ u ∈ Set.Icc u₁ u₂, ∀ v ∈ Set.Icc v₁ v₂, ‖Mu u v‖ ≤ B) :
    ∀ (n : ℕ), ∀ u ∈ Set.Icc u₁ u₂, ∀ v ∈ Set.Icc v₁ v₂,
      ‖pbSeqU A A' M Mu v₀ n u v‖ ≤ ((n + 1 : ℕ) : ℝ) * C * (B * |v - v₀|) ^ n / (n.factorial : ℝ)
  | 0, u, hu, _, _ => by
      simp [pbSeqU]
      exact hA'_bd u hu
  | n + 1, u, hu, v, hv => by
      have ihZ := pbSeqU_norm_le hv₀ hC hB hA_bd hA'_bd hM_bd hMu_bd n
      have hY_all := pbSeq_norm_le hv₀ hC hB hA_bd hM_bd n
      have hcb : 0 ≤ ((n + 2 : ℕ) : ℝ) * C * B ^ (n + 1) := by positivity
      have hbound : ∀ t ∈ Set.uIcc v₀ v,
          ‖pbSeqU A A' M Mu v₀ n u t * M u t + pbSeq A M v₀ n u t * Mu u t‖ ≤
            (((n + 2 : ℕ) : ℝ) * C * B ^ (n + 1)) * |t - v₀| ^ n / (n.factorial : ℝ) := by
        intro t ht
        have ht_Icc : t ∈ Set.Icc v₁ v₂ := Set.uIcc_subset_Icc hv₀ hv ht
        have hZ := ihZ u hu t ht_Icc
        have hY := hY_all u hu t ht_Icc
        have hM := hM_bd u hu t ht_Icc
        have hMu := hMu_bd u hu t ht_Icc
        have hpow : (B * |t - v₀|) ^ n = B ^ n * |t - v₀| ^ n := mul_pow B |t - v₀| n
        calc ‖pbSeqU A A' M Mu v₀ n u t * M u t + pbSeq A M v₀ n u t * Mu u t‖
            ≤ ‖pbSeqU A A' M Mu v₀ n u t * M u t‖ + ‖pbSeq A M v₀ n u t * Mu u t‖ :=
              norm_add_le _ _
          _ ≤ ‖pbSeqU A A' M Mu v₀ n u t‖ * ‖M u t‖ +
                ‖pbSeq A M v₀ n u t‖ * ‖Mu u t‖ :=
              add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
          _ ≤ (((n + 1 : ℕ) : ℝ) * C * (B * |t - v₀|) ^ n / (n.factorial : ℝ)) * B +
                (C * (B * |t - v₀|) ^ n / (n.factorial : ℝ)) * B := by gcongr
          _ = (((n + 2 : ℕ) : ℝ) * C * B ^ (n + 1)) * |t - v₀| ^ n / (n.factorial : ℝ) := by
              rw [hpow, pow_succ]
              push_cast
              ring
      have hres := norm_integral_abs_sub_pow_le hcb hbound
      change ‖∫ t in v₀..v, _‖ ≤ _
      refine hres.trans (le_of_eq ?_)
      rw [mul_pow]
      push_cast
      ring

private lemma pbSeq_hasDerivAt_u {A A' : ℝ → Mat3} {M Mu : ℝ → ℝ → Mat3} (v₀ : ℝ)
    (hA : ∀ u : ℝ, HasDerivAt A (A' u) u) (hA' : Continuous A')
    (hM : Continuous (fun p : ℝ × ℝ => M p.1 p.2))
    (hMu : Continuous (fun p : ℝ × ℝ => Mu p.1 p.2))
    (hMd : ∀ u v : ℝ, HasDerivAt (fun s => M s v) (Mu u v) u) :
    ∀ (n : ℕ) (u v : ℝ), HasDerivAt (fun s => pbSeq A M v₀ n s v) (pbSeqU A A' M Mu v₀ n u v) u
  | 0, u, _ => hA u
  | n + 1, u, v => by
      have ih := pbSeq_hasDerivAt_u v₀ hA hA' hM hMu hMd n
      have hA_cont : Continuous A := continuous_iff_continuousAt.mpr fun x => (hA x).continuousAt
      have hYn_cont := pbSeq_continuous v₀ hA_cont hM n
      have hZn_cont := pbSeqU_continuous v₀ hA_cont hA' hM hMu n
      let F : ℝ → ℝ → Mat3 := fun s t => pbSeq A M v₀ n s t * M s t
      let F' : ℝ → ℝ → Mat3 := fun s t =>
        pbSeqU A A' M Mu v₀ n s t * M s t + pbSeq A M v₀ n s t * Mu s t
      have hF_cont : Continuous (fun p : ℝ × ℝ => F p.1 p.2) := hYn_cont.mul hM
      have hF'_cont : Continuous (fun p : ℝ × ℝ => F' p.1 p.2) :=
        (hZn_cont.mul hM).add (hYn_cont.mul hMu)
      let s_nbhd : Set ℝ := Set.Ioo (u - 1) (u + 1)
      have hs_mem : s_nbhd ∈ 𝓝 u := Ioo_mem_nhds (by linarith) (by linarith)
      obtain ⟨K, hK⟩ := ((isCompact_Icc (a := u - 1) (b := u + 1)).prod
        (isCompact_uIcc (a := v₀) (b := v))).exists_bound_of_continuousOn hF'_cont.continuousOn
      have hmain := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (F := F) (F' := F') (x₀ := u) (a := v₀) (b := v) (μ := volume)
        (bound := fun _ => max K 0) hs_mem
        (Filter.Eventually.of_forall fun x =>
          (hF_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
        ((hF_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable v₀ v)
        ((hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun t ht x hx => by
          have ht' : t ∈ Set.uIcc v₀ v := Set.uIoc_subset_uIcc ht
          have hx' : x ∈ Set.Icc (u - 1) (u + 1) := ⟨hx.1.le, hx.2.le⟩
          exact (hK (x, t) ⟨hx', ht'⟩).trans (le_max_left K 0))
        intervalIntegrable_const
        (Filter.Eventually.of_forall fun t _ x _ => (ih x t).fun_mul (hMd x t))
      exact hmain.2

private lemma summable_pow_div_fact (C x : ℝ) :
    Summable (fun n : ℕ => C * x ^ n / (n.factorial : ℝ)) := by
  have h := (Real.summable_pow_div_factorial x).mul_left C
  simpa [mul_div_assoc] using h

private lemma summable_succ_mul_pow_div_fact (C x : ℝ) :
    Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * C * x ^ n / (n.factorial : ℝ)) := by
  have h1 := summable_pow_div_fact C x
  have h2 : Summable (fun n : ℕ => (n : ℝ) * C * x ^ n / (n.factorial : ℝ)) := by
    rw [← summable_nat_add_iff 1]
    have hshift : (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * C * x ^ (n + 1) / ((n + 1).factorial : ℝ)) =
        fun n : ℕ => (C * x) * x ^ n / (n.factorial : ℝ) := by
      funext n
      rw [Nat.factorial_succ, pow_succ]
      push_cast
      have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
      field_simp
    rw [hshift]
    exact summable_pow_div_fact (C * x) x
  have hsum := h2.add h1
  refine hsum.congr fun n => ?_
  push_cast
  ring

private noncomputable def pbSol (A : ℝ → Mat3) (M : ℝ → ℝ → Mat3) (v₀ : ℝ) (u v : ℝ) : Mat3 :=
  ∑' n : ℕ, pbSeq A M v₀ n u v

private noncomputable def pbSolU (A A' : ℝ → Mat3) (M Mu : ℝ → ℝ → Mat3) (v₀ : ℝ) (u v : ℝ) : Mat3 :=
  ∑' n : ℕ, pbSeqU A A' M Mu v₀ n u v

private lemma pbSol_init (A : ℝ → Mat3) (M : ℝ → ℝ → Mat3) (v₀ u : ℝ) :
    pbSol A M v₀ u v₀ = A u := by
  unfold pbSol
  rw [tsum_eq_single 0]
  · rfl
  · intro n hn
    cases n with
    | zero => exact absurd rfl hn
    | succ k => simp [pbSeq]

private lemma pbSol_box_bounds {A : ℝ → Mat3} {M : ℝ → ℝ → Mat3} {v₀ u₁ u₂ v₁ v₂ : ℝ}
    (hA : Continuous A) (hM : Continuous (fun p : ℝ × ℝ => M p.1 p.2))
    (hv₀ : v₀ ∈ Set.Icc v₁ v₂) :
    ∃ C B : ℝ, 0 ≤ C ∧ 0 ≤ B ∧
      ∀ (n : ℕ), ∀ u ∈ Set.Icc u₁ u₂, ∀ v ∈ Set.Icc v₁ v₂,
        ‖pbSeq A M v₀ n u v‖ ≤ C * (B * max |v₁ - v₀| |v₂ - v₀|) ^ n / (n.factorial : ℝ) := by
  obtain ⟨C₀, hC₀⟩ := (isCompact_Icc (a := u₁) (b := u₂)).exists_bound_of_continuousOn hA.continuousOn
  obtain ⟨K₀, hK₀⟩ := ((isCompact_Icc (a := u₁) (b := u₂)).prod
    (isCompact_Icc (a := v₁) (b := v₂))).exists_bound_of_continuousOn hM.continuousOn
  let C : ℝ := max C₀ 0
  let B : ℝ := max K₀ 0
  refine ⟨C, B, le_max_right C₀ 0, le_max_right K₀ 0, fun n u hu v hv => ?_⟩
  have h1 := pbSeq_norm_le (C := C) (B := B) hv₀ (le_max_right C₀ 0) (le_max_right K₀ 0)
    (fun x hx => (hC₀ x hx).trans (le_max_left C₀ 0))
    (fun x hx y hy => (hK₀ (x, y) ⟨hx, hy⟩).trans (le_max_left K₀ 0))
    n u hu v hv
  refine h1.trans ?_
  have habs : |v - v₀| ≤ max |v₁ - v₀| |v₂ - v₀| := by
    rw [abs_le]
    constructor
    · have := neg_le_abs (v₁ - v₀)
      linarith [hv.1, hv₀.1, le_max_left |v₁ - v₀| |v₂ - v₀|]
    · have := le_abs_self (v₂ - v₀)
      linarith [hv.2, hv₀.2, le_max_right |v₁ - v₀| |v₂ - v₀|]
  gcongr

private lemma pbSol_continuous {A : ℝ → Mat3} {M : ℝ → ℝ → Mat3} {v₀ : ℝ}
    (hA : Continuous A) (hM : Continuous (fun p : ℝ × ℝ => M p.1 p.2)) :
    Continuous (fun p : ℝ × ℝ => pbSol A M v₀ p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro ⟨u, v⟩
  let u₁ := u - 1
  let u₂ := u + 1
  let v₁ := min v₀ v - 1
  let v₂ := max v₀ v + 1
  have hv₀ : v₀ ∈ Set.Icc v₁ v₂ := ⟨by linarith [min_le_left v₀ v], by linarith [le_max_left v₀ v]⟩
  obtain ⟨C, B, _, _, hbd⟩ := pbSol_box_bounds (u₁ := u₁) (u₂ := u₂) (v₁ := v₁) (v₂ := v₂) hA hM hv₀
  let s : Set (ℝ × ℝ) := Set.Icc u₁ u₂ ×ˢ Set.Icc v₁ v₂
  have hcontOn : ContinuousOn (fun p : ℝ × ℝ => pbSol A M v₀ p.1 p.2) s := by
    refine continuousOn_tsum (fun n => (pbSeq_continuous v₀ hA hM n).continuousOn)
      (summable_pow_div_fact C (B * max |v₁ - v₀| |v₂ - v₀|)) ?_
    intro n p hp
    exact hbd n p.1 hp.1 p.2 hp.2
  have hs_nhds : s ∈ 𝓝 (u, v) := by
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod
      (Icc_mem_nhds (by dsimp [u₁]; linarith) (by dsimp [u₂]; linarith))
      (Icc_mem_nhds (by dsimp [v₁]; linarith [min_le_right v₀ v])
        (by dsimp [v₂]; linarith [le_max_right v₀ v]))
  exact hcontOn.continuousAt hs_nhds

private lemma pbSol_integral_eq {A : ℝ → Mat3} {M : ℝ → ℝ → Mat3} {v₀ : ℝ}
    (hA : Continuous A) (hM : Continuous (fun p : ℝ × ℝ => M p.1 p.2)) (u v : ℝ) :
    pbSol A M v₀ u v = A u + ∫ t in v₀..v, pbSol A M v₀ u t * M u t := by
  let v₁ := min v₀ v
  let v₂ := max v₀ v
  have hv₀ : v₀ ∈ Set.Icc v₁ v₂ := ⟨min_le_left _ _, le_max_left _ _⟩
  obtain ⟨C, B, hC, hB, hbd⟩ := pbSol_box_bounds (u₁ := u) (u₂ := u) (v₁ := v₁) (v₂ := v₂) hA hM hv₀
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := v₁) (b := v₂)).exists_bound_of_continuousOn
    (hM.comp (continuous_const.prodMk continuous_id)).continuousOn
  let K' := max K 0
  let R := B * max |v₁ - v₀| |v₂ - v₀|
  have hsum_Y : ∀ t ∈ Set.Icc v₁ v₂, Summable (fun n => pbSeq A M v₀ n u t) := by
    intro t ht
    exact Summable.of_norm_bounded (summable_pow_div_fact C R) fun n =>
      hbd n u ⟨le_rfl, le_rfl⟩ t ht
  have hhasSum_int : HasSum (fun n : ℕ => ∫ t in v₀..v, pbSeq A M v₀ n u t * M u t)
      (∫ t in v₀..v, pbSol A M v₀ u t * M u t) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (bound := fun n _ => (K' * C) * R ^ n / (n.factorial : ℝ))
      (fun n => (((pbSeq_continuous v₀ hA hM n).mul hM).comp
        (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      ?_ ?_ ?_ ?_
    · intro n
      filter_upwards with t ht
      have ht_Icc : t ∈ Set.Icc v₁ v₂ := Set.uIoc_subset_uIcc ht
      have hm := norm_mul_le (pbSeq A M v₀ n u t) (M u t)
      have hY := hbd n u ⟨le_rfl, le_rfl⟩ t ht_Icc
      have hMt : ‖M u t‖ ≤ K' := (hK t ht_Icc).trans (le_max_left K 0)
      have hK'nn : 0 ≤ K' := le_max_right K 0
      calc ‖pbSeq A M v₀ n u t * M u t‖
          ≤ ‖pbSeq A M v₀ n u t‖ * ‖M u t‖ := hm
        _ ≤ (C * R ^ n / (n.factorial : ℝ)) * K' := by gcongr
        _ = (K' * C) * R ^ n / (n.factorial : ℝ) := by ring
    · filter_upwards with _ _
      exact summable_pow_div_fact (K' * C) R
    · exact intervalIntegrable_const
    · filter_upwards with t ht
      have ht_Icc : t ∈ Set.Icc v₁ v₂ := Set.uIoc_subset_uIcc ht
      have hlim : HasSum (fun n => pbSeq A M v₀ n u t) (pbSol A M v₀ u t) :=
        (hsum_Y t ht_Icc).hasSum
      let mulR : Mat3 →L[ℝ] Mat3 :=
        LinearMap.toContinuousLinearMap
          { toFun := fun X => X * M u t
            map_add' := fun X Y => add_mul X Y (M u t)
            map_smul' := fun r X => by ext v; simp }
      exact mulR.hasSum hlim
  have hsum_all := hsum_Y v ⟨min_le_right _ _, le_max_right _ _⟩
  unfold pbSol
  rw [hsum_all.tsum_eq_zero_add]
  change A u + ∑' n : ℕ, ∫ t in v₀..v, pbSeq A M v₀ n u t * M u t =
    A u + ∫ t in v₀..v, pbSol A M v₀ u t * M u t
  rw [hhasSum_int.tsum_eq]

private lemma pbSol_hasDerivAt_v {A : ℝ → Mat3} {M : ℝ → ℝ → Mat3} {v₀ : ℝ}
    (hA : Continuous A) (hM : Continuous (fun p : ℝ × ℝ => M p.1 p.2)) (u v : ℝ) :
    HasDerivAt (fun t => pbSol A M v₀ u t) (pbSol A M v₀ u v * M u v) v := by
  have hfun : (fun t => pbSol A M v₀ u t) =
      fun t => A u + ∫ s in v₀..t, pbSol A M v₀ u s * M u s := by
    funext t; exact pbSol_integral_eq hA hM u t
  rw [hfun]
  have hcont : Continuous (fun s => pbSol A M v₀ u s * M u s) :=
    ((pbSol_continuous hA hM).mul hM).comp (continuous_const.prodMk continuous_id)
  have hd := intervalIntegral.integral_hasDerivAt_right
    (hcont.intervalIntegrable v₀ v)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 v))
    hcont.continuousAt
  exact hd.const_add (A u)

private lemma pbSolU_box_bounds {A A' : ℝ → Mat3} {M Mu : ℝ → ℝ → Mat3} {v₀ u₁ u₂ v₁ v₂ : ℝ}
    (hA : Continuous A) (hA' : Continuous A')
    (hM : Continuous (fun p : ℝ × ℝ => M p.1 p.2))
    (hMu : Continuous (fun p : ℝ × ℝ => Mu p.1 p.2))
    (hv₀ : v₀ ∈ Set.Icc v₁ v₂) :
    ∃ C B : ℝ, 0 ≤ C ∧ 0 ≤ B ∧
      ∀ (n : ℕ), ∀ u ∈ Set.Icc u₁ u₂, ∀ v ∈ Set.Icc v₁ v₂,
        ‖pbSeq A M v₀ n u v‖ ≤ C * (B * max |v₁ - v₀| |v₂ - v₀|) ^ n / (n.factorial : ℝ) ∧
        ‖pbSeqU A A' M Mu v₀ n u v‖ ≤
          ((n + 1 : ℕ) : ℝ) * C * (B * max |v₁ - v₀| |v₂ - v₀|) ^ n / (n.factorial : ℝ) := by
  obtain ⟨C₁, hC₁⟩ := (isCompact_Icc (a := u₁) (b := u₂)).exists_bound_of_continuousOn hA.continuousOn
  obtain ⟨C₂, hC₂⟩ := (isCompact_Icc (a := u₁) (b := u₂)).exists_bound_of_continuousOn hA'.continuousOn
  obtain ⟨K₁, hK₁⟩ := ((isCompact_Icc (a := u₁) (b := u₂)).prod
    (isCompact_Icc (a := v₁) (b := v₂))).exists_bound_of_continuousOn hM.continuousOn
  obtain ⟨K₂, hK₂⟩ := ((isCompact_Icc (a := u₁) (b := u₂)).prod
    (isCompact_Icc (a := v₁) (b := v₂))).exists_bound_of_continuousOn hMu.continuousOn
  let C : ℝ := max (max C₁ C₂) 0
  let B : ℝ := max (max K₁ K₂) 0
  have hC : 0 ≤ C := le_max_right (max C₁ C₂) 0
  have hB : 0 ≤ B := le_max_right (max K₁ K₂) 0
  refine ⟨C, B, hC, hB, fun n u hu v hv => ?_⟩
  have habs : |v - v₀| ≤ max |v₁ - v₀| |v₂ - v₀| := by
    rw [abs_le]
    constructor
    · have := neg_le_abs (v₁ - v₀)
      linarith [hv.1, hv₀.1, le_max_left |v₁ - v₀| |v₂ - v₀|]
    · have := le_abs_self (v₂ - v₀)
      linarith [hv.2, hv₀.2, le_max_right |v₁ - v₀| |v₂ - v₀|]
  have hA_bd : ∀ x ∈ Set.Icc u₁ u₂, ‖A x‖ ≤ C :=
    fun x hx => (hC₁ x hx).trans ((le_max_left C₁ C₂).trans (le_max_left (max C₁ C₂) 0))
  have hA'_bd : ∀ x ∈ Set.Icc u₁ u₂, ‖A' x‖ ≤ C :=
    fun x hx => (hC₂ x hx).trans ((le_max_right C₁ C₂).trans (le_max_left (max C₁ C₂) 0))
  have hM_bd : ∀ x ∈ Set.Icc u₁ u₂, ∀ y ∈ Set.Icc v₁ v₂, ‖M x y‖ ≤ B :=
    fun x hx y hy => (hK₁ (x, y) ⟨hx, hy⟩).trans ((le_max_left K₁ K₂).trans (le_max_left (max K₁ K₂) 0))
  have hMu_bd : ∀ x ∈ Set.Icc u₁ u₂, ∀ y ∈ Set.Icc v₁ v₂, ‖Mu x y‖ ≤ B :=
    fun x hx y hy => (hK₂ (x, y) ⟨hx, hy⟩).trans ((le_max_right K₁ K₂).trans (le_max_left (max K₁ K₂) 0))
  constructor
  · exact (pbSeq_norm_le hv₀ hC hB hA_bd hM_bd n u hu v hv).trans (by gcongr)
  · exact (pbSeqU_norm_le hv₀ hC hB hA_bd hA'_bd hM_bd hMu_bd n u hu v hv).trans (by gcongr)

private lemma pbSolU_continuous {A A' : ℝ → Mat3} {M Mu : ℝ → ℝ → Mat3} {v₀ : ℝ}
    (hA : Continuous A) (hA' : Continuous A')
    (hM : Continuous (fun p : ℝ × ℝ => M p.1 p.2))
    (hMu : Continuous (fun p : ℝ × ℝ => Mu p.1 p.2)) :
    Continuous (fun p : ℝ × ℝ => pbSolU A A' M Mu v₀ p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro ⟨u, v⟩
  let u₁ := u - 1
  let u₂ := u + 1
  let v₁ := min v₀ v - 1
  let v₂ := max v₀ v + 1
  have hv₀ : v₀ ∈ Set.Icc v₁ v₂ := ⟨by linarith [min_le_left v₀ v], by linarith [le_max_left v₀ v]⟩
  obtain ⟨C, B, _, _, hbd⟩ := pbSolU_box_bounds (u₁ := u₁) (u₂ := u₂) (v₁ := v₁) (v₂ := v₂)
    hA hA' hM hMu hv₀
  let s : Set (ℝ × ℝ) := Set.Icc u₁ u₂ ×ˢ Set.Icc v₁ v₂
  have hcontOn : ContinuousOn (fun p : ℝ × ℝ => pbSolU A A' M Mu v₀ p.1 p.2) s := by
    refine continuousOn_tsum (fun n => (pbSeqU_continuous v₀ hA hA' hM hMu n).continuousOn)
      (summable_succ_mul_pow_div_fact C (B * max |v₁ - v₀| |v₂ - v₀|)) ?_
    intro n p hp
    exact (hbd n p.1 hp.1 p.2 hp.2).2
  have hs_nhds : s ∈ 𝓝 (u, v) := by
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod
      (Icc_mem_nhds (by dsimp [u₁]; linarith) (by dsimp [u₂]; linarith))
      (Icc_mem_nhds (by dsimp [v₁]; linarith [min_le_right v₀ v])
        (by dsimp [v₂]; linarith [le_max_right v₀ v]))
  exact hcontOn.continuousAt hs_nhds

private lemma pbSol_hasDerivAt_u {A A' : ℝ → Mat3} {M Mu : ℝ → ℝ → Mat3} {v₀ : ℝ}
    (hA : ∀ u : ℝ, HasDerivAt A (A' u) u) (hA' : Continuous A')
    (hM : Continuous (fun p : ℝ × ℝ => M p.1 p.2))
    (hMu : Continuous (fun p : ℝ × ℝ => Mu p.1 p.2))
    (hMd : ∀ u v : ℝ, HasDerivAt (fun s => M s v) (Mu u v) u) (u v : ℝ) :
    HasDerivAt (fun s => pbSol A M v₀ s v) (pbSolU A A' M Mu v₀ u v) u := by
  have hA_cont : Continuous A := continuous_iff_continuousAt.mpr fun x => (hA x).continuousAt
  let u₁ := u - 1
  let u₂ := u + 1
  let v₁ := min v₀ v
  let v₂ := max v₀ v
  have hv₀ : v₀ ∈ Set.Icc v₁ v₂ := ⟨min_le_left _ _, le_max_left _ _⟩
  obtain ⟨C, B, _, _, hbd⟩ := pbSolU_box_bounds (u₁ := u₁) (u₂ := u₂) (v₁ := v₁) (v₂ := v₂)
    hA_cont hA' hM hMu hv₀
  let R := B * max |v₁ - v₀| |v₂ - v₀|
  exact hasDerivAt_tsum_of_isPreconnected
    (u := fun n => ((n + 1 : ℕ) : ℝ) * C * R ^ n / (n.factorial : ℝ))
    (t := Set.Ioo u₁ u₂)
    (summable_succ_mul_pow_div_fact C R)
    isOpen_Ioo
    isPreconnected_Ioo
    (fun n x _ => pbSeq_hasDerivAt_u v₀ hA hA' hM hMu hMd n x v)
    (fun n x hx => (hbd n x ⟨hx.1.le, hx.2.le⟩ v ⟨min_le_right _ _, le_max_right _ _⟩).2)
    (y₀ := u)
    ⟨by dsimp [u₁]; linarith, by dsimp [u₂]; linarith⟩
    (Summable.of_norm_bounded (summable_pow_div_fact C R) fun n =>
      (hbd n u ⟨by dsimp [u₁]; linarith, by dsimp [u₂]; linarith⟩ v
        ⟨min_le_right _ _, le_max_right _ _⟩).1)
    ⟨by dsimp [u₁]; linarith, by dsimp [u₂]; linarith⟩

private lemma pbSolU_integral_eq {A A' : ℝ → Mat3} {M Mu : ℝ → ℝ → Mat3} {v₀ : ℝ}
    (hA : Continuous A) (hA' : Continuous A')
    (hM : Continuous (fun p : ℝ × ℝ => M p.1 p.2))
    (hMu : Continuous (fun p : ℝ × ℝ => Mu p.1 p.2)) (u v : ℝ) :
    pbSolU A A' M Mu v₀ u v =
      A' u + ∫ t in v₀..v, (pbSolU A A' M Mu v₀ u t * M u t + pbSol A M v₀ u t * Mu u t) := by
  let v₁ := min v₀ v
  let v₂ := max v₀ v
  have hv₀ : v₀ ∈ Set.Icc v₁ v₂ := ⟨min_le_left _ _, le_max_left _ _⟩
  obtain ⟨C, B, hC, hB, hbd⟩ := pbSolU_box_bounds (u₁ := u) (u₂ := u) (v₁ := v₁) (v₂ := v₂)
    hA hA' hM hMu hv₀
  obtain ⟨K₁, hK₁⟩ := (isCompact_Icc (a := v₁) (b := v₂)).exists_bound_of_continuousOn
    (hM.comp (continuous_const.prodMk continuous_id)).continuousOn
  obtain ⟨K₂, hK₂⟩ := (isCompact_Icc (a := v₁) (b := v₂)).exists_bound_of_continuousOn
    (hMu.comp (continuous_const.prodMk continuous_id)).continuousOn
  let K' := max (max K₁ K₂) 0
  have hK'nn : 0 ≤ K' := le_max_right (max K₁ K₂) 0
  let R := B * max |v₁ - v₀| |v₂ - v₀|
  have hsum_Y : ∀ t ∈ Set.Icc v₁ v₂, Summable (fun n => pbSeq A M v₀ n u t) := fun t ht =>
    Summable.of_norm_bounded (summable_pow_div_fact C R) fun n =>
      (hbd n u ⟨le_rfl, le_rfl⟩ t ht).1
  have hsum_Z : ∀ t ∈ Set.Icc v₁ v₂, Summable (fun n => pbSeqU A A' M Mu v₀ n u t) := fun t ht =>
    Summable.of_norm_bounded (summable_succ_mul_pow_div_fact C R) fun n =>
      (hbd n u ⟨le_rfl, le_rfl⟩ t ht).2
  have hhasSum_int : HasSum
      (fun n : ℕ => ∫ t in v₀..v,
        (pbSeqU A A' M Mu v₀ n u t * M u t + pbSeq A M v₀ n u t * Mu u t))
      (∫ t in v₀..v, (pbSolU A A' M Mu v₀ u t * M u t + pbSol A M v₀ u t * Mu u t)) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (bound := fun n _ => ((n + 1 : ℕ) : ℝ) * (2 * K' * C) * R ^ n / (n.factorial : ℝ))
      (fun n => ((((pbSeqU_continuous v₀ hA hA' hM hMu n).mul hM).add
        ((pbSeq_continuous v₀ hA hM n).mul hMu)).comp
        (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      ?_ ?_ ?_ ?_
    · intro n
      filter_upwards with t ht
      have ht_Icc : t ∈ Set.Icc v₁ v₂ := Set.uIoc_subset_uIcc ht
      have hY := (hbd n u ⟨le_rfl, le_rfl⟩ t ht_Icc).1
      have hZ := (hbd n u ⟨le_rfl, le_rfl⟩ t ht_Icc).2
      have hMt : ‖M u t‖ ≤ K' :=
        (hK₁ t ht_Icc).trans ((le_max_left K₁ K₂).trans (le_max_left (max K₁ K₂) 0))
      have hMut : ‖Mu u t‖ ≤ K' :=
        (hK₂ t ht_Icc).trans ((le_max_right K₁ K₂).trans (le_max_left (max K₁ K₂) 0))
      have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by norm_cast; omega
      have hRnn : 0 ≤ R ^ n := by positivity
      calc ‖pbSeqU A A' M Mu v₀ n u t * M u t + pbSeq A M v₀ n u t * Mu u t‖
          ≤ ‖pbSeqU A A' M Mu v₀ n u t * M u t‖ + ‖pbSeq A M v₀ n u t * Mu u t‖ :=
            norm_add_le _ _
        _ ≤ ‖pbSeqU A A' M Mu v₀ n u t‖ * ‖M u t‖ +
              ‖pbSeq A M v₀ n u t‖ * ‖Mu u t‖ :=
            add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
        _ ≤ (((n + 1 : ℕ) : ℝ) * C * R ^ n / (n.factorial : ℝ)) * K' +
              (C * R ^ n / (n.factorial : ℝ)) * K' := by gcongr
        _ ≤ (((n + 1 : ℕ) : ℝ) * C * R ^ n / (n.factorial : ℝ)) * K' +
              (((n + 1 : ℕ) : ℝ) * C * R ^ n / (n.factorial : ℝ)) * K' := by
            gcongr
            nlinarith [mul_nonneg hC hRnn]
        _ = ((n + 1 : ℕ) : ℝ) * (2 * K' * C) * R ^ n / (n.factorial : ℝ) := by ring
    · filter_upwards with _ _
      exact summable_succ_mul_pow_div_fact (2 * K' * C) R
    · exact intervalIntegrable_const
    · filter_upwards with t ht
      have ht_Icc : t ∈ Set.Icc v₁ v₂ := Set.uIoc_subset_uIcc ht
      let mulM : Mat3 →L[ℝ] Mat3 :=
        LinearMap.toContinuousLinearMap
          { toFun := fun X => X * M u t
            map_add' := fun X Y => add_mul X Y (M u t)
            map_smul' := fun r X => by ext v; simp }
      let mulMu : Mat3 →L[ℝ] Mat3 :=
        LinearMap.toContinuousLinearMap
          { toFun := fun X => X * Mu u t
            map_add' := fun X Y => add_mul X Y (Mu u t)
            map_smul' := fun r X => by ext v; simp }
      exact (mulM.hasSum (hsum_Z t ht_Icc).hasSum).add (mulMu.hasSum (hsum_Y t ht_Icc).hasSum)
  have hsum_all := hsum_Z v ⟨min_le_right _ _, le_max_right _ _⟩
  unfold pbSolU
  rw [hsum_all.tsum_eq_zero_add]
  change A' u + ∑' n : ℕ, ∫ t in v₀..v,
      (pbSeqU A A' M Mu v₀ n u t * M u t + pbSeq A M v₀ n u t * Mu u t) =
    A' u + ∫ t in v₀..v, (pbSolU A A' M Mu v₀ u t * M u t + pbSol A M v₀ u t * Mu u t)
  rw [hhasSum_int.tsum_eq]

private lemma pbSolU_hasDerivAt_v {A A' : ℝ → Mat3} {M Mu : ℝ → ℝ → Mat3} {v₀ : ℝ}
    (hA : Continuous A) (hA' : Continuous A')
    (hM : Continuous (fun p : ℝ × ℝ => M p.1 p.2))
    (hMu : Continuous (fun p : ℝ × ℝ => Mu p.1 p.2)) (u v : ℝ) :
    HasDerivAt (fun t => pbSolU A A' M Mu v₀ u t)
      (pbSolU A A' M Mu v₀ u v * M u v + pbSol A M v₀ u v * Mu u v) v := by
  have hfun : (fun t => pbSolU A A' M Mu v₀ u t) =
      fun t => A' u + ∫ s in v₀..t,
        (pbSolU A A' M Mu v₀ u s * M u s + pbSol A M v₀ u s * Mu u s) := by
    funext t; exact pbSolU_integral_eq hA hA' hM hMu u t
  rw [hfun]
  have hcont : Continuous (fun s =>
      pbSolU A A' M Mu v₀ u s * M u s + pbSol A M v₀ u s * Mu u s) :=
    (((pbSolU_continuous hA hA' hM hMu).mul hM).add
      ((pbSol_continuous hA hM).mul hMu)).comp
      (continuous_const.prodMk continuous_id)
  exact (intervalIntegral.integral_hasDerivAt_right
    (hcont.intervalIntegrable v₀ v)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 v))
    hcont.continuousAt).const_add (A' u)

private lemma pbSolU_init (A A' : ℝ → Mat3) (M Mu : ℝ → ℝ → Mat3) (v₀ u : ℝ) :
    pbSolU A A' M Mu v₀ u v₀ = A' u := by
  unfold pbSolU
  rw [tsum_eq_single 0]
  · rfl
  · intro n hn
    cases n with
    | zero => exact absurd rfl hn
    | succ k => simp [pbSeqU]

private theorem global_linear_frobenius_R2
    (M0 M1 : E2 → Mat3)
    (hM0 : ContDiff ℝ 1 M0) (hM1 : ContDiff ℝ 1 M1)
    (hfrob : ∀ y : E2,
      fderiv ℝ M0 y (basisVec2 1) - fderiv ℝ M1 y (basisVec2 0) +
        M1 y * M0 y - M0 y * M1 y = 0)
    (y₀ : E2) (E₀ : Mat3) :
    ∃ E : E2 → Mat3,
      ContDiff ℝ 2 E ∧
      E y₀ = E₀ ∧
      (∀ y : E2, fderiv ℝ E y (basisVec2 0) = E y * M0 y) ∧
      (∀ y : E2, fderiv ℝ E y (basisVec2 1) = E y * M1 y) := by
  let u₀ : ℝ := y₀ 0
  let v₀ : ℝ := y₀ 1
  let M0p : ℝ → ℝ → Mat3 := fun u v => M0 (toE2 u v)
  let M1p : ℝ → ℝ → Mat3 := fun u v => M1 (toE2 u v)
  let M1u : ℝ → ℝ → Mat3 := fun u v => fderiv ℝ M1 (toE2 u v) (basisVec2 0)
  let M0v : ℝ → ℝ → Mat3 := fun u v => fderiv ℝ M0 (toE2 u v) (basisVec2 1)
  have hM0_cont : Continuous (fun p : ℝ × ℝ => M0p p.1 p.2) := hM0.continuous.comp continuous_toE2
  have hM1_cont : Continuous (fun p : ℝ × ℝ => M1p p.1 p.2) := hM1.continuous.comp continuous_toE2
  have hM1u_cont : Continuous (fun p : ℝ × ℝ => M1u p.1 p.2) := by
    have h1 : Continuous (fun y : E2 => fderiv ℝ M1 y (basisVec2 0)) :=
      (ContinuousLinearMap.apply ℝ Mat3 (basisVec2 0)).continuous.comp (hM1.continuous_fderiv one_ne_zero)
    exact h1.comp continuous_toE2
  have hM1_du : ∀ u v : ℝ, HasDerivAt (fun s => M1p s v) (M1u u v) u := fun u v =>
    ((hM1.differentiable one_ne_zero (toE2 u v)).hasFDerivAt).comp_hasDerivAt u (hasDerivAt_toE2_fst u v)
  have hM0_dv : ∀ u v : ℝ, HasDerivAt (fun t => M0p u t) (M0v u v) v := fun u v =>
    ((hM0.differentiable one_ne_zero (toE2 u v)).hasFDerivAt).comp_hasDerivAt v (hasDerivAt_toE2_snd u v)
  let A : ℝ → Mat3 := fun u => pbSol (fun _ => E₀) (fun _ s => M0p s v₀) u₀ 0 u
  have hM0_line_cont : Continuous (fun p : ℝ × ℝ => M0p p.2 v₀) :=
    hM0_cont.comp (continuous_snd.prodMk continuous_const)
  have hA_init : A u₀ = E₀ := pbSol_init _ _ u₀ 0
  have hA_deriv : ∀ u : ℝ, HasDerivAt A (A u * M0p u v₀) u := fun u =>
    pbSol_hasDerivAt_v continuous_const hM0_line_cont 0 u
  have hA_cont : Continuous A := continuous_iff_continuousAt.mpr fun u => (hA_deriv u).continuousAt
  let A' : ℝ → Mat3 := fun u => A u * M0p u v₀
  have hA'_cont : Continuous A' :=
    hA_cont.mul (hM0_cont.comp (continuous_id.prodMk continuous_const))
  let Ep : ℝ → ℝ → Mat3 := pbSol A M1p v₀
  let Epu : ℝ → ℝ → Mat3 := pbSolU A A' M1p M1u v₀
  have hEp_init : ∀ u : ℝ, Ep u v₀ = A u := pbSol_init A M1p v₀
  have hEpu_init : ∀ u : ℝ, Epu u v₀ = A' u := pbSolU_init A A' M1p M1u v₀
  have hEp_dv : ∀ u v : ℝ, HasDerivAt (fun t => Ep u t) (Ep u v * M1p u v) v :=
    pbSol_hasDerivAt_v hA_cont hM1_cont
  have hEp_du : ∀ u v : ℝ, HasDerivAt (fun s => Ep s v) (Epu u v) u :=
    pbSol_hasDerivAt_u hA_deriv hA'_cont hM1_cont hM1u_cont hM1_du
  have hEpu_dv : ∀ u v : ℝ, HasDerivAt (fun t => Epu u t)
      (Epu u v * M1p u v + Ep u v * M1u u v) v :=
    pbSolU_hasDerivAt_v hA_cont hA'_cont hM1_cont hM1u_cont
  have hW_zero : ∀ u v : ℝ, Epu u v = Ep u v * M0p u v := by
    intro u v
    let W : ℝ → Mat3 := fun t => Epu u t - Ep u t * M0p u t
    have hW0 : W v₀ = 0 := by
      simp [W, hEpu_init u, hEp_init u, A']
    have hW_deriv : ∀ t : ℝ, HasDerivAt W (W t * M1p u t) t := by
      intro t
      have hd1 := hEpu_dv u t
      have hd2 := (hEp_dv u t).fun_mul (hM0_dv u t)
      have hd := hd1.fun_sub hd2
      refine hd.congr_deriv ?_
      have hf := hfrob (toE2 u t)
      change M0v u t - M1u u t + M1p u t * M0p u t - M0p u t * M1p u t = 0 at hf
      have hkey : M1u u t - M1p u t * M0p u t - M0v u t = -(M0p u t * M1p u t) := by
        calc M1u u t - M1p u t * M0p u t - M0v u t
            = -(M0v u t - M1u u t + M1p u t * M0p u t - M0p u t * M1p u t) -
                M0p u t * M1p u t := by abel
          _ = -0 - M0p u t * M1p u t := by rw [hf]
          _ = -(M0p u t * M1p u t) := by abel
      change _ = (Epu u t - Ep u t * M0p u t) * M1p u t
      rw [sub_mul, mul_assoc, mul_assoc]
      calc Epu u t * M1p u t + Ep u t * M1u u t -
              (Ep u t * (M1p u t * M0p u t) + Ep u t * M0v u t)
          = Epu u t * M1p u t + Ep u t * (M1u u t - M1p u t * M0p u t - M0v u t) := by
              rw [mul_sub, mul_sub]; abel
        _ = Epu u t * M1p u t + Ep u t * (-(M0p u t * M1p u t)) := by
              rw [hkey]
        _ = Epu u t * M1p u t - Ep u t * (M0p u t * M1p u t) := by
              ext w; simp; abel
    have hW_eq := mat3_linear_ode_unique
      (hM1_cont.comp (continuous_const.prodMk continuous_id)) hW_deriv v₀ hW0 v
    exact sub_eq_zero.mp hW_eq
  let E : E2 → Mat3 := fun y => Ep (y 0) (y 1)
  have hE_cont : Continuous E := by
    have hproj : Continuous (fun y : E2 => (y 0, y 1)) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.prodMk
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
    exact (pbSol_continuous hA_cont hM1_cont).comp hproj
  have hE_fderiv : ∀ y : E2, HasFDerivAt E
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight (E y * M0 y)) +
       ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight (E y * M1 y))) y := by
    intro y
    refine hasFDerivAt_of_continuous_partials (D0 := fun z => E z * M0 z) (D1 := fun z => E z * M1 z) y
      (hE_cont.mul hM0.continuous).continuousAt ?_ ?_
    · intro u v
      have hfun : (fun s => E (toE2 s v)) = fun s => Ep s v := by
        funext s; simp [E, toE2_apply_zero, toE2_apply_one]
      rw [hfun]
      have hd := hEp_du u v
      rw [hW_zero u v] at hd
      simpa [E, M0p, toE2_apply_zero, toE2_apply_one] using hd
    · have hfun : (fun t => E (toE2 (y 0) t)) = fun t => Ep (y 0) t := by
        funext t; simp [E, toE2_apply_zero, toE2_apply_one]
      rw [hfun]
      simpa [E, M1p, toE2_eta] using hEp_dv (y 0) (y 1)
  have hE_d0 : ∀ y : E2, fderiv ℝ E y (basisVec2 0) = E y * M0 y := by
    intro y
    rw [(hE_fderiv y).fderiv]
    simp [basisVec2]
  have hE_d1 : ∀ y : E2, fderiv ℝ E y (basisVec2 1) = E y * M1 y := by
    intro y
    rw [(hE_fderiv y).fderiv]
    simp [basisVec2]
  have hE_diff : Differentiable ℝ E := fun y => (hE_fderiv y).differentiableAt
  have hE_fderiv_eq : ∀ (v : E2) (y : E2),
      fderiv ℝ E y v = v 0 • (E y * M0 y) + v 1 • (E y * M1 y) := by
    intro v y
    rw [(hE_fderiv y).fderiv]
    rfl
  have hE_c1 : ContDiff ℝ 1 E := by
    rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 by norm_num, contDiff_succ_iff_fderiv_apply]
    refine ⟨hE_diff, by simp, fun v => ?_⟩
    have hfun : (fun x => fderiv ℝ E x v) = fun x => v 0 • (E x * M0 x) + v 1 • (E x * M1 x) :=
      funext (hE_fderiv_eq v)
    rw [hfun, Nat.cast_zero, contDiff_zero]
    exact ((continuous_const (y := v 0)).smul (hE_cont.mul hM0.continuous)).add
      ((continuous_const (y := v 1)).smul (hE_cont.mul hM1.continuous))
  have hE_c2 : ContDiff ℝ 2 E := by
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by norm_num, contDiff_succ_iff_fderiv_apply]
    refine ⟨hE_diff, by simp, fun v => ?_⟩
    have hfun : (fun x => fderiv ℝ E x v) = fun x => v 0 • (E x * M0 x) + v 1 • (E x * M1 x) :=
      funext (hE_fderiv_eq v)
    rw [hfun]
    exact ((hE_c1.mul hM0).const_smul (v 0)).add ((hE_c1.mul hM1).const_smul (v 1))
  refine ⟨E, hE_c2, ?_, hE_d0, hE_d1⟩
  simp [E, Ep, u₀, v₀, hEp_init, hA_init]


end OMA.P_mo_283568_R1_H2_R1_H1_R1_H1_R1_H3

theorem result : OMA.R_mo_283568_R1_H2_R1_H1_R1_H1_R1.H3 :=
  OMA.P_mo_283568_R1_H2_R1_H1_R1_H1_R1_H3.global_linear_frobenius_R2

end Child2

theorem OMA.solution : OMA.R_mo_283568_R1_H2_R1_H1_R1.H1 :=
  OMA.R_mo_283568_R1_H2_R1_H1_R1_H1_R1.main Child0.result Child1.result Child2.result
