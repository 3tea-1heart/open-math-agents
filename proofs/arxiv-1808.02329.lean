import OMAStatements.S_arxiv_1808_02329
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.VectorField
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
section
open OMA.S_arxiv_1808_02329

open Bundle Manifold MeasureTheory
open scoped ContDiff ComplexConjugate

universe u

/-! ### Displacement -/

theorem dist_apply_self_le {M : Type u} [MetricSpace M] (f : M ≃ᵢ M) (p q : M) :
    dist (f q) q ≤ 2 * dist q p + dist (f p) p := by
  have h1 := dist_triangle4 (f q) (f p) p q
  have h2 : dist (f q) (f p) = dist q p := f.dist_eq q p
  have h3 : dist p q = dist q p := dist_comm p q
  linarith

theorem displacement_mem_upperBounds {M : Type u} [MetricSpace M] (f : M ≃ᵢ M) (p : M) (r : ℝ) :
    2 * r + dist (f p) p ∈ upperBounds ((fun q => dist (f q) q) '' Metric.ball p r) := by
  rintro _ ⟨q, hq, rfl⟩
  have h1 := dist_apply_self_le f p q
  have h2 : dist q p < r := hq
  show dist (f q) q ≤ _
  linarith

theorem displacement_bddAbove {M : Type u} [MetricSpace M] (f : M ≃ᵢ M) (p : M) (r : ℝ) :
    BddAbove ((fun q => dist (f q) q) '' Metric.ball p r) :=
  ⟨_, displacement_mem_upperBounds f p r⟩

theorem le_displacement {M : Type u} [MetricSpace M] (f : M ≃ᵢ M) {p q : M} {r : ℝ}
    (hq : q ∈ Metric.ball p r) : dist (f q) q ≤ displacement f p r :=
  le_csSup (displacement_bddAbove f p r) ⟨q, hq, rfl⟩

theorem displacement_le {M : Type u} [MetricSpace M] (f : M ≃ᵢ M) {p : M} {r C : ℝ} (hr : 0 < r)
    (h : ∀ q ∈ Metric.ball p r, dist (f q) q ≤ C) : displacement f p r ≤ C := by
  refine csSup_le ⟨_, p, Metric.mem_ball_self hr, rfl⟩ ?_
  rintro _ ⟨q, hq, rfl⟩
  exact h q hq

theorem displacement_nonneg {M : Type u} [MetricSpace M] (f : M ≃ᵢ M) (p : M) (r : ℝ) :
    0 ≤ displacement f p r := by
  refine Real.sSup_nonneg ?_
  rintro _ ⟨q, _, rfl⟩
  exact dist_nonneg

theorem displacement_mono {M : Type u} [MetricSpace M] (f : M ≃ᵢ M) (p : M) {r s : ℝ}
    (hr : 0 < r) (h : r ≤ s) : displacement f p r ≤ displacement f p s :=
  displacement_le f hr fun _ hq => le_displacement f (Metric.ball_subset_ball h hq)

theorem displacement_le_add {M : Type u} [MetricSpace M] (f : M ≃ᵢ M) (p : M) {r : ℝ}
    (hr : 0 < r) : displacement f p r ≤ 2 * r + dist (f p) p :=
  displacement_le f hr fun q hq => displacement_mem_upperBounds f p r ⟨q, hq, rfl⟩

/-! ### Reduction -/

/-- Pointed manifolds as in the statement, one for every `c > 0`, with relative displacement at
least `δ` at a scale `s ≤ 1` and less than `c` at a smaller scale `r`. -/
def CollapsingFamily (n : ℕ) (v δ : ℝ) : Prop :=
  ∀ c : ℝ, 0 < c → ∃ (M : Type u) (_ : MetricSpace M) (_ : CompleteSpace M) (_ : ConnectedSpace M)
    (_ : SecondCountableTopology M) (_ : ChartedSpace (Coordinates n) M)
    (_ : IsManifold (Model n) ∞ M) (g : SmoothMetric n M) (p : M) (f : M ≃ᵢ M) (s r : ℝ),
    HasRiemannianDistance g ∧ HasRicciLowerBound g (1 - (n : ℝ)) ∧ v ≤ unitBallVolume n p ∧
      0 < s ∧ s ≤ 1 ∧ 0 < r ∧ r ≤ s ∧ δ ≤ displacement f p s / s ∧ displacement f p r / r < c

theorem not_main_iff :
    ¬ (type_of% @OMA.S_arxiv_1808_02329.main.{u}) ↔
      ∃ (n : ℕ) (v δ : ℝ), 0 < v ∧ 0 < δ ∧ CollapsingFamily.{u} n v δ := by
  constructor
  · intro h
    by_contra hne
    apply h
    intro n v hv
    have key : ∀ δ : ℝ, 0 < δ → ¬ CollapsingFamily.{u} n v δ :=
      fun δ hδ hf => hne ⟨n, v, δ, hv, hδ, hf⟩
    simp only [CollapsingFamily, not_forall] at key
    choose c hc hcf using key
    refine ⟨fun δ => if h : 0 < δ then c δ h else 1, fun δ hδ => ?_, ?_⟩
    · simp only [hδ, dif_pos]
      exact hc δ hδ
    · intro M _ _ _ _ _ _ g hd hric p hvol f δ s hδ hs hs1 hle r hr hrs
      simp only [hδ, dif_pos]
      by_contra hlt
      exact hcf δ hδ ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
        inferInstance, g, p, f, s, r, hd, hric, hvol, hs, hs1, hr, hrs, hle, not_le.mp hlt⟩
  · rintro ⟨n, v, δ, hv, hδ, hf⟩ h
    obtain ⟨Φ, hΦ, H⟩ := h n v hv
    obtain ⟨M, _, _, _, _, _, _, g, p, f, s, r, hd, hric, hvol, hs, hs1, hr, hrs, hle, hlt⟩ :=
      hf (Φ δ) (hΦ δ hδ)
    exact absurd (H M g hd hric p hvol f δ s hδ hs hs1 hle r hr hrs) (not_le.mpr hlt)

theorem disproof_of_family {n : ℕ} {v δ : ℝ} (hv : 0 < v) (hδ : 0 < δ)
    (h : CollapsingFamily.{u} n v δ) : ¬ (type_of% @OMA.S_arxiv_1808_02329.main.{u}) :=
  not_main_iff.mpr ⟨n, v, δ, hv, hδ, h⟩

/-! ### Dimension zero -/

theorem subsingleton_of_dim_zero (M : Type u) [TopologicalSpace M] [ChartedSpace (Coordinates 0) M]
    [PreconnectedSpace M] : Subsingleton M := by
  have : DiscreteTopology M := ChartedSpace.discreteTopology (Coordinates 0) M
  exact Set.subsingleton_univ_iff.mp isPreconnected_univ.subsingleton

theorem displacement_eq_zero_of_subsingleton {M : Type u} [MetricSpace M] [Subsingleton M]
    (f : M ≃ᵢ M) (p : M) (r : ℝ) (hr : 0 < r) : displacement f p r = 0 := by
  refine le_antisymm (displacement_le f hr fun q _ => ?_) (displacement_nonneg f p r)
  rw [Subsingleton.elim (f q) q, dist_self]

theorem not_collapsingFamily_zero {v δ : ℝ} (hδ : 0 < δ) : ¬ CollapsingFamily.{u} 0 v δ := by
  intro h
  obtain ⟨M, _, _, _, _, _, _, g, p, f, s, r, -, -, -, hs, -, -, -, hle, -⟩ := h 1 one_pos
  have := subsingleton_of_dim_zero M
  rw [displacement_eq_zero_of_subsingleton f p s hs, zero_div] at hle
  exact absurd hle (not_le.mpr hδ)

/-! ### Clutching map -/

/-- The squared scale of the clutching matrix. -/
noncomputable def clutchNorm (w1 w2 : ℂ) : ℝ := ‖w1‖ ^ 2 + ‖w2‖ ^ 4

/-- The unnormalised clutching matrix. -/
noncomputable def clutchMatrix (w1 w2 : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![conj w2 ^ 2, w1; -conj w1, w2 ^ 2]

/-- The clutching map, with values in `SU(2)` away from the origin. -/
noncomputable def clutch (w1 w2 : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (((Real.sqrt (clutchNorm w1 w2))⁻¹ : ℝ) : ℂ) • clutchMatrix w1 w2

theorem clutchNorm_pos {w1 w2 : ℂ} (h : (w1, w2) ≠ 0) : 0 < clutchNorm w1 w2 := by
  unfold clutchNorm
  by_cases h1 : w1 = 0
  · have h2 : w2 ≠ 0 := fun h2 => h (by rw [h1, h2]; rfl)
    have := norm_pos_iff.mpr h2
    positivity
  · have := norm_pos_iff.mpr h1
    positivity

theorem clutchNorm_ofReal (w1 w2 : ℂ) :
    (clutchNorm w1 w2 : ℂ) = w1 * conj w1 + (w2 * conj w2) ^ 2 := by
  rw [Complex.mul_conj', Complex.mul_conj', clutchNorm]
  push_cast
  ring

theorem det_clutchMatrix (w1 w2 : ℂ) : (clutchMatrix w1 w2).det = clutchNorm w1 w2 := by
  rw [clutchNorm_ofReal, clutchMatrix, Matrix.det_fin_two_of]
  ring

theorem clutchMatrix_mul_star (w1 w2 : ℂ) :
    clutchMatrix w1 w2 * star (clutchMatrix w1 w2) = (clutchNorm w1 w2 : ℂ) • 1 := by
  rw [clutchNorm_ofReal]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [clutchMatrix, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply] <;> ring

theorem clutch_mem {w1 w2 : ℂ} (h : (w1, w2) ≠ 0) :
    clutch w1 w2 ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  have hN := clutchNorm_pos h
  have hsq : (Real.sqrt (clutchNorm w1 w2))⁻¹ * (Real.sqrt (clutchNorm w1 w2))⁻¹ *
      clutchNorm w1 w2 = 1 := by
    rw [← mul_inv, Real.mul_self_sqrt hN.le, inv_mul_cancel₀ hN.ne']
  have hsqC : (((Real.sqrt (clutchNorm w1 w2))⁻¹ : ℝ) : ℂ) *
      (((Real.sqrt (clutchNorm w1 w2))⁻¹ : ℝ) : ℂ) * (clutchNorm w1 w2 : ℂ) = 1 := by
    exact_mod_cast hsq
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  constructor
  · rw [clutch, star_smul, Matrix.smul_mul, Matrix.mul_smul, clutchMatrix_mul_star, smul_smul,
      smul_smul, Complex.star_def, Complex.conj_ofReal, hsqC, one_smul]
  · rw [clutch, Matrix.det_smul, Fintype.card_fin, det_clutchMatrix, pow_two, hsqC]

theorem clutchNorm_equivariant {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (w1 w2 : ℂ) :
    clutchNorm (a * w1) (b * w2) = clutchNorm w1 w2 := by
  simp [clutchNorm, ha, hb]

theorem clutch_equivariant {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (w1 w2 : ℂ) :
    clutch (a * w1) (b * w2) = Matrix.diagonal ![a * conj b, b] * clutch w1 w2 *
      Matrix.diagonal ![conj a * conj b, b] := by
  have ha' : a * conj a = 1 := by rw [Complex.mul_conj', ha]; norm_num
  have hb' : b * conj b = 1 := by rw [Complex.mul_conj', hb]; norm_num
  rw [clutch, clutch, clutchNorm_equivariant ha hb, Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [clutchMatrix, Matrix.mul_diagonal, Matrix.diagonal_mul]
  · linear_combination (-(conj b ^ 2 * conj w2 ^ 2)) * ha'
  · linear_combination (-(a * w1)) * hb'
  · linear_combination (-(conj a * conj w1)) * hb'
  · ring

theorem clutch_mulVec_equivariant {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (w1 w2 q1 q2 : ℂ) :
    (clutch (a * w1) (b * w2)).mulVec ![a * b * q1, conj b * q2] =
      ![a * conj b * (clutch w1 w2).mulVec ![q1, q2] 0, b * (clutch w1 w2).mulVec ![q1, q2] 1] := by
  have ha' : a * conj a = 1 := by rw [Complex.mul_conj', ha]; norm_num
  have hb' : b * conj b = 1 := by rw [Complex.mul_conj', hb]; norm_num
  rw [clutch_equivariant ha hb]
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_diagonal, Matrix.diagonal_mul]
  · linear_combination (a * conj b * clutch w1 w2 0 0 * q1 * (b * conj b)) * ha' +
      (a * conj b * clutch w1 w2 0 0 * q1 + a * conj b * clutch w1 w2 0 1 * q2) * hb'
  · linear_combination (b * clutch w1 w2 1 0 * q1 * (b * conj b)) * ha' +
      (b * clutch w1 w2 1 0 * q1 + b * clutch w1 w2 1 1 * q2) * hb'

/-! ### The bundle map -/

theorem norm_sq_mulVec_of_mem_unitary {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A ∈ Matrix.unitaryGroup (Fin 2) ℂ) (q : Fin 2 → ℂ) :
    ‖A.mulVec q 0‖ ^ 2 + ‖A.mulVec q 1‖ ^ 2 = ‖q 0‖ ^ 2 + ‖q 1‖ ^ 2 := by
  have key : ∀ x : Fin 2 → ℂ, ((‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 : ℝ) : ℂ) = dotProduct (star x) x := by
    intro x
    simp [dotProduct, Fin.sum_univ_two, Complex.conj_mul']
  have h : dotProduct (star (A.mulVec q)) (A.mulVec q) = dotProduct (star q) q := by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      ← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff'.mp hA, Matrix.one_mulVec]
  rw [← key, ← key] at h
  exact_mod_cast h

theorem norm_sq_clutch_mulVec {w1 w2 : ℂ} (h : (w1, w2) ≠ 0) (q : Fin 2 → ℂ) :
    ‖(clutch w1 w2).mulVec q 0‖ ^ 2 + ‖(clutch w1 w2).mulVec q 1‖ ^ 2 = ‖q 0‖ ^ 2 + ‖q 1‖ ^ 2 :=
  norm_sq_mulVec_of_mem_unitary (Matrix.mem_specialUnitaryGroup_iff.mp (clutch_mem h)).1 q

/-- The bundle map `(w, q) ↦ (w, u(w) q)` over the punctured plane. -/
noncomputable def clutchEquiv :
    {w : ℂ × ℂ // w ≠ 0} × (Fin 2 → ℂ) ≃ {w : ℂ × ℂ // w ≠ 0} × (Fin 2 → ℂ) where
  toFun x := (x.1, (clutch x.1.1.1 x.1.1.2).mulVec x.2)
  invFun x := (x.1, (star (clutch x.1.1.1 x.1.1.2)).mulVec x.2)
  left_inv x := by
    have h := (Matrix.mem_specialUnitaryGroup_iff.mp (clutch_mem x.1.2)).1
    simp only [Matrix.mulVec_mulVec, Matrix.mem_unitaryGroup_iff'.mp h, Matrix.one_mulVec]
  right_inv x := by
    have h := (Matrix.mem_specialUnitaryGroup_iff.mp (clutch_mem x.1.2)).1
    simp only [Matrix.mulVec_mulVec, Matrix.mem_unitaryGroup_iff.mp h, Matrix.one_mulVec]

theorem contDiff_clutchNorm : ContDiff ℝ ∞ (fun w : ℂ × ℂ => clutchNorm w.1 w.2) := by
  have h : (fun w : ℂ × ℂ => clutchNorm w.1 w.2) = fun w => ‖w.1‖ ^ 2 + (‖w.2‖ ^ 2) ^ 2 := by
    ext w
    rw [clutchNorm]
    ring
  rw [h]
  exact (contDiff_fst.norm_sq ℝ).add ((contDiff_snd.norm_sq ℝ).pow 2)

theorem contDiff_clutchMatrix (i j : Fin 2) :
    ContDiff ℝ ∞ (fun w : ℂ × ℂ => clutchMatrix w.1 w.2 i j) := by
  have hc : ContDiff ℝ ∞ (fun z : ℂ => conj z) := Complex.conjCLE.contDiff
  fin_cases i <;> fin_cases j
  · exact (hc.comp contDiff_snd).pow 2
  · exact contDiff_fst
  · exact (hc.comp contDiff_fst).neg
  · exact contDiff_snd.pow 2

theorem contDiffAt_clutch {w : ℂ × ℂ} (hw : w ≠ 0) (i j : Fin 2) :
    ContDiffAt ℝ ∞ (fun w : ℂ × ℂ => clutch w.1 w.2 i j) w := by
  have hN : 0 < clutchNorm w.1 w.2 := clutchNorm_pos hw
  have h1 : ContDiffAt ℝ ∞ (fun w : ℂ × ℂ => (Real.sqrt (clutchNorm w.1 w.2))⁻¹) w :=
    (contDiff_clutchNorm.contDiffAt.sqrt hN.ne').inv (Real.sqrt_pos.mpr hN).ne'
  have h2 : ContDiffAt ℝ ∞
      (fun w : ℂ × ℂ => (((Real.sqrt (clutchNorm w.1 w.2))⁻¹ : ℝ) : ℂ)) w :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp w h1
  exact h2.mul (contDiff_clutchMatrix i j).contDiffAt

/-! ### Scale-invariant displacement and a universe-polymorphic ambient space -/

theorem le_displacement_div {M : Type u} [MetricSpace M] (f : M ≃ᵢ M) {p q : M} {s δ : ℝ}
    (hs : 0 < s) (hq : q ∈ Metric.ball p s) (h : δ * s ≤ dist (f q) q) :
    δ ≤ displacement f p s / s :=
  (le_div_iff₀ hs).mpr (h.trans (le_displacement f hq))

theorem displacement_div_lt {M : Type u} [MetricSpace M] (f : M ≃ᵢ M) {p : M} {r c C : ℝ}
    (hr : 0 < r) (h : ∀ q ∈ Metric.ball p r, dist (f q) q ≤ C) (hC : C < c * r) :
    displacement f p r / r < c :=
  (div_lt_iff₀ hr).mpr ((displacement_le f hr h).trans_lt hC)

/-- Euclidean space of dimension `m` living in `Type u`, to build manifolds in any universe. -/
abbrev LiftedSpace (m : ℕ) : Type u := EuclideanSpace ℝ (ULift.{u} (Fin m))

theorem finrank_liftedSpace (m : ℕ) : Module.finrank ℝ (LiftedSpace.{u} m) = m := by
  simp

end

section
open OMA.S_arxiv_1808_02329

open Bundle Manifold MeasureTheory Topology Set Filter
open scoped BigOperators ContDiff

universe u

noncomputable section

namespace OneChart

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]

/-- All preferred charts coincide. -/
def SingleChart (n : ℕ) (M : Type u) [TopologicalSpace M] [ChartedSpace (Coordinates n) M] : Prop :=
  ∀ p q : M, chartAt (Coordinates n) p = chartAt (Coordinates n) q

theorem SingleChart.ext (h : SingleChart n M) (p q : M) :
    extChartAt (Model n) p = extChartAt (Model n) q := by
  unfold extChartAt
  rw [h p q]

theorem SingleChart.mem_source (h : SingleChart n M) (p q : M) :
    q ∈ (chartAt (Coordinates n) p).source := by
  rw [h p q]; exact mem_chart_source _ q

theorem SingleChart.hasMFDerivAt_symm (h : SingleChart n M) (p : M) {x : Coordinates n}
    (hx : x ∈ (extChartAt (Model n) p).target) :
    HasMFDerivAt (Model n) (Model n) (extChartAt (Model n) p).symm x
      (ContinuousLinearMap.id ℝ (Coordinates n)) := by
  refine ⟨continuousAt_extChartAt_symm'' hx, ?_⟩
  have hopen : IsOpen (extChartAt (Model n) p).target := isOpen_extChartAt_target p
  have hev : (writtenInExtChartAt (Model n) (Model n) x (extChartAt (Model n) p).symm)
      =ᶠ[𝓝 x] id := by
    filter_upwards [hopen.mem_nhds hx] with y hy
    change extChartAt (Model n) ((extChartAt (Model n) p).symm x)
      ((extChartAt (Model n) p).symm y) = y
    rw [h.ext _ p]
    exact (extChartAt (Model n) p).right_inv hy
  exact ((hasFDerivAt_id x).congr_of_eventuallyEq hev).hasFDerivWithinAt

theorem SingleChart.trivialization_symm [IsManifold (Model n) ∞ M]
    (h : SingleChart n M) (p q : M) (v : Coordinates n) :
    (trivializationAt (Coordinates n) (TangentSpace (Model n) : M → Type) p).symm q v = v := by
  have hq := h.mem_source p q
  have h1 := TangentBundle.symmL_trivializationAt_eq_core (I := Model n) hq
  have h2 := congrArg (fun T : Coordinates n →L[ℝ] Coordinates n => T v) h1
  have h3 : achart (Coordinates n) p = achart (Coordinates n) q := Subtype.ext (h p q)
  have h4 : (tangentBundleCore (Model n) M).coordChange (achart (Coordinates n) p)
      (achart (Coordinates n) q) q v = v := by
    rw [h3]
    exact (tangentBundleCore (Model n) M).coordChange_self _ q (mem_chart_source _ q) v
  have h5 := Bundle.Trivialization.symmL_apply (R := ℝ)
    (trivializationAt (Coordinates n) (TangentSpace (Model n) : M → Type) p)
    (b := q) (by simpa using hq) v
  exact h5.symm.trans (h2.trans h4)

theorem posDef_isVonNBounded (B : Coordinates n →L[ℝ] Coordinates n →L[ℝ] ℝ)
    (hB : ∀ v, v ≠ 0 → 0 < B v v) :
    Bornology.IsVonNBounded ℝ {v : Coordinates n | B v v < 1} := by
  have hc : Continuous fun v : Coordinates n => B v v := by fun_prop
  obtain ⟨m, hm, hmin⟩ := (isCompact_sphere (0 : Coordinates n) 1).exists_forall_le'
    hc.continuousOn (a := 0) (fun v hv => hB v (by
      rintro rfl; simp at hv))
  rw [NormedSpace.isVonNBounded_iff']
  refine ⟨1 + 1 / m, fun v hv => ?_⟩
  have hv' : B v v < 1 := hv
  by_cases h1 : ‖v‖ ≤ 1
  · have : 0 < 1 / m := by positivity
    linarith
  push Not at h1
  have hpos : 0 < ‖v‖ := by linarith
  have h2 := hmin (‖v‖⁻¹ • v) (by simp [norm_smul, hpos.ne'])
  have h3 : B (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) = ‖v‖⁻¹ * (‖v‖⁻¹ * B v v) := by simp
  rw [h3] at h2
  have h4 : m * (‖v‖ * ‖v‖) ≤ B v v := by
    calc m * (‖v‖ * ‖v‖) ≤ (‖v‖⁻¹ * (‖v‖⁻¹ * B v v)) * (‖v‖ * ‖v‖) := by gcongr
      _ = B v v := by field_simp
  have h5 : ‖v‖ ≤ 1 / m := by
    rw [le_div_iff₀ hm]
    nlinarith [mul_pos hm hpos]
  linarith

/-- The Riemannian metric with matrix function G in the single chart. -/
def metricOf [IsManifold (Model n) ∞ M] (h : SingleChart n M)
    (G : Coordinates n → Coordinates n →L[ℝ] Coordinates n →L[ℝ] ℝ)
    (hG : ∀ p : M, ContDiffAt ℝ ∞ G (extChartAt (Model n) p p))
    (hsymm : ∀ (p : M) (v w : Coordinates n),
      G (extChartAt (Model n) p p) v w = G (extChartAt (Model n) p p) w v)
    (hpos : ∀ (p : M) (v : Coordinates n), v ≠ 0 → 0 < G (extChartAt (Model n) p p) v v) :
    ContMDiffRiemannianMetric (Model n) ∞ (Coordinates n)
      (fun x : M => TangentSpace (Model n) x) where
  inner x := G (extChartAt (Model n) x x)
  symm x v w := hsymm x v w
  pos x v hv := hpos x v hv
  isVonNBounded x := posDef_isVonNBounded _ (hpos x)
  contMDiff := by
    intro x
    refine (contMDiffAt_section (F := Coordinates n →L[ℝ] Coordinates n →L[ℝ] ℝ)
      (E := fun y : M => TangentSpace (Model n) y →L[ℝ] TangentSpace (Model n) y →L[ℝ] ℝ)
      (s := fun y : M => G (extChartAt (Model n) y y)) x).2 ?_
    have key : ContMDiffAt (Model n) 𝓘(ℝ, Coordinates n →L[ℝ] Coordinates n →L[ℝ] ℝ) ∞
        (fun y : M => G (extChartAt (Model n) x y)) x :=
      (hG x).contMDiffAt.comp x contMDiffAt_extChartAt
    refine key.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
    have hy : y ∈ (trivializationAt (Coordinates n)
        (TangentSpace (Model n) : M → Type) x).baseSet := by simpa using h.mem_source x y
    have e1 := inCoordinates_apply_eq₂ (𝕜 := ℝ)
      (F₁ := Coordinates n) (E₁ := (TangentSpace (Model n) : M → Type))
      (F₂ := Coordinates n) (E₂ := (TangentSpace (Model n) : M → Type))
      (F₃ := ℝ) (E₃ := Bundle.Trivial M ℝ) (x₀ := x) (x := y)
      (ϕ := G (extChartAt (Model n) y y)) (v := v) (w := w) hy hy (Set.mem_univ _)
    have e2 : (trivializationAt ℝ (Bundle.Trivial M ℝ) x).linearMapAt ℝ y = LinearMap.id :=
      Bundle.Trivial.linearMapAt_trivialization ℝ M ℝ y
    refine e1.trans ((congrArg (fun T : ℝ →ₗ[ℝ] ℝ => T _) e2).trans ?_)
    refine (congrArg₂ (fun a b : Coordinates n => G (extChartAt (Model n) y y) a b)
      (h.trivialization_symm x y v) (h.trivialization_symm x y w)).trans ?_
    rw [h.ext x y]

theorem metricOf_inner [IsManifold (Model n) ∞ M] (h : SingleChart n M)
    (G : Coordinates n → Coordinates n →L[ℝ] Coordinates n →L[ℝ] ℝ) (hG) (hsymm) (hpos) (x : M) :
    (metricOf h G hG hsymm hpos).inner x = G (extChartAt (Model n) x x) := rfl

end OneChart

namespace OneChart

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
  [IsManifold (Model n) ∞ M]

/-- Smooth metrics on a manifold which has a topology but no distance yet. -/
abbrev TopMetric (n : ℕ) (M : Type u) [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
    [IsManifold (Model n) ∞ M] :=
  ContMDiffRiemannianMetric (Model n) ∞ (Coordinates n) (fun x : M => TangentSpace (Model n) x)

/-- The extended distance of a metric; its topology is the given one by definition. -/
abbrev emetricOf [T3Space M] (g : TopMetric n M) : EMetricSpace M :=
  letI : RiemannianBundle (fun x : M => TangentSpace (Model n) x) := ⟨g.toRiemannianMetric⟩
  haveI : IsContinuousRiemannianBundle (Coordinates n)
    (fun x : M => TangentSpace (Model n) x) := ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  haveI : IsManifold (Model n) 1 M := IsManifold.of_le (n := ∞) (by simp)
  EMetricSpace.ofRiemannianMetric (Model n) M

theorem emetricOf_ne_top [T3Space M] [PreconnectedSpace M] (g : TopMetric n M) (x y : M) :
    (emetricOf g).edist x y ≠ ⊤ := by
  let _ := emetricOf g
  have hc : IsClopen (Metric.eball x ⊤) := ⟨Metric.isClosed_eball_top, Metric.isOpen_eball⟩
  have hu : Metric.eball x ⊤ = univ := hc.eq_univ ⟨x, by simp⟩
  have hy : y ∈ Metric.eball x ⊤ := by rw [hu]; trivial
  rw [Metric.mem_eball'] at hy
  exact hy.ne

/-- The distance of a metric on a connected manifold. -/
abbrev distOf [T3Space M] [PreconnectedSpace M] (g : TopMetric n M) : MetricSpace M :=
  letI := emetricOf g
  EMetricSpace.toMetricSpace (emetricOf_ne_top g)

theorem distOf_topology [T3Space M] [PreconnectedSpace M] (g : TopMetric n M) :
    (distOf g).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
      (inferInstance : TopologicalSpace M) := rfl

/-- The manifold M with the distance of g as its metric space structure. -/
def Riem (_g : TopMetric n M) : Type u := M

variable [T3Space M] [PreconnectedSpace M] (g : TopMetric n M)

instance : MetricSpace (Riem g) := distOf (M := M) g

instance : ChartedSpace (Coordinates n) (Riem g) :=
  (inferInstance : ChartedSpace (Coordinates n) M)

instance : IsManifold (Model n) ∞ (Riem g) :=
  (inferInstance : IsManifold (Model n) ∞ M)

/-- The metric g on Riem g. -/
def riemMetric : SmoothMetric n (Riem g) := g

theorem riemMetric_inner (x : M) (v w : Coordinates n) :
    (riemMetric g).inner x v w = g.inner x v w := rfl

instance [ConnectedSpace M] : ConnectedSpace (Riem g) := (inferInstance : ConnectedSpace M)

instance [SecondCountableTopology M] : SecondCountableTopology (Riem g) :=
  (inferInstance : SecondCountableTopology M)

theorem hasRiemannianDistance_riemMetric : HasRiemannianDistance (riemMetric g) := by
  letI : RiemannianBundle (fun x : Riem g => TangentSpace (Model n) x) :=
    ⟨(riemMetric g).toRiemannianMetric⟩
  have h : IsRiemannianManifold (Model n) (Riem g) := ⟨fun x y => rfl⟩
  exact h

end OneChart

namespace OneChart

variable {n : ℕ}

/-- Christoffel symbols of a matrix function. -/
def christoffelM (A : Coordinates n → Matrix (Fin n) (Fin n) ℝ) (x : Coordinates n)
    (k i j : Fin n) : ℝ :=
  (1 / 2) * ∑ l, ((A x)⁻¹) k l *
    (coordinateDeriv i (fun y => A y j l) x + coordinateDeriv j (fun y => A y i l) x -
      coordinateDeriv l (fun y => A y i j) x)

/-- Ricci components of a matrix function. -/
def ricciM (A : Coordinates n → Matrix (Fin n) (Fin n) ℝ) (x : Coordinates n)
    (i j : Fin n) : ℝ :=
  ∑ k, (coordinateDeriv k (fun y => christoffelM A y k i j) x -
    coordinateDeriv j (fun y => christoffelM A y k i k) x +
    ∑ l, (christoffelM A x k k l * christoffelM A x l i j -
      christoffelM A x k j l * christoffelM A x l i k))

theorem coordinateDeriv_congr {f f' : Coordinates n → ℝ} {x : Coordinates n}
    (h : f =ᶠ[𝓝 x] f') (i : Fin n) : coordinateDeriv i f x = coordinateDeriv i f' x := by
  unfold coordinateDeriv
  rw [h.fderiv_eq]

theorem christoffelM_congr {A B : Coordinates n → Matrix (Fin n) (Fin n) ℝ} {x : Coordinates n}
    (h : A =ᶠ[𝓝 x] B) (k i j : Fin n) : christoffelM A x k i j = christoffelM B x k i j := by
  have e : ∀ a b : Fin n, (fun y => A y a b) =ᶠ[𝓝 x] fun y => B y a b := fun a b => by
    filter_upwards [h] with y hy
    rw [hy]
  unfold christoffelM
  rw [h.eq_of_nhds]
  refine congrArg _ (Finset.sum_congr rfl fun l _ => ?_)
  rw [coordinateDeriv_congr (e j l), coordinateDeriv_congr (e i l), coordinateDeriv_congr (e i j)]

theorem ricciM_congr {A B : Coordinates n → Matrix (Fin n) (Fin n) ℝ} {x : Coordinates n}
    (h : A =ᶠ[𝓝 x] B) (i j : Fin n) : ricciM A x i j = ricciM B x i j := by
  have e : ∀ a b c : Fin n, (fun y => christoffelM A y a b c) =ᶠ[𝓝 x]
      fun y => christoffelM B y a b c := fun a b c => by
    filter_upwards [h.eventuallyEq_nhds] with y hy
    exact christoffelM_congr hy a b c
  unfold ricciM
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [coordinateDeriv_congr (e k i j), coordinateDeriv_congr (e k i k)]
  simp only [christoffelM_congr h]

variable {M : Type u} [MetricSpace M] [ChartedSpace (Coordinates n) M]
  [IsManifold (Model n) ∞ M]

theorem ricciComponents_eq (g : SmoothMetric n M) (p : M) (x : Coordinates n) (i j : Fin n) :
    ricciComponents g p x i j = ricciM (metricComponents g p) x i j := rfl

/-- The matrix function of a field of bilinear forms. -/
def matrixOf (G : Coordinates n → Coordinates n →L[ℝ] Coordinates n →L[ℝ] ℝ)
    (x : Coordinates n) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => G x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

/-- The Ricci bound follows from the bound for the matrix function on the open set U. -/
theorem hasRicciLowerBound_of_matrix (g : SmoothMetric n M) (K : ℝ) {U : Set (Coordinates n)}
    (hU : IsOpen U) (A : Coordinates n → Matrix (Fin n) (Fin n) ℝ)
    (hmem : ∀ p : M, extChartAt (Model n) p p ∈ U)
    (hA : ∀ (p : M), ∀ x ∈ U, metricComponents g p x = A x)
    (hR : ∀ x ∈ U, ∀ v : Coordinates n, K * (∑ i, ∑ j, A x i j * v i * v j) ≤
      ∑ i, ∑ j, ricciM A x i j * v i * v j) :
    HasRicciLowerBound g K := by
  intro p v x
  have hx : x ∈ U := hmem p
  have hev : metricComponents g p =ᶠ[𝓝 x] A := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact hA p y hy
  have h := hR x hx v
  rw [← hA p x hx] at h
  simp only [ricciComponents_eq, ricciM_congr hev]
  exact h

end OneChart

namespace OneChart

variable {n : ℕ}

theorem SingleChart.metricComponents_eq {M : Type u} [MetricSpace M]
    [ChartedSpace (Coordinates n) M] [IsManifold (Model n) ∞ M] (h : SingleChart n M)
    (g : SmoothMetric n M) (G : Coordinates n → Coordinates n →L[ℝ] Coordinates n →L[ℝ] ℝ)
    (hg : ∀ (q : M) (v w : Coordinates n),
      g.inner q v w = G (extChartAt (Model n) q q) v w)
    (p : M) {x : Coordinates n} (hx : x ∈ (extChartAt (Model n) p).target) :
    metricComponents g p x = matrixOf G x := by
  have hd := (h.hasMFDerivAt_symm p hx).mfderiv
  have e : ∀ v : Coordinates n,
      (mfderiv (Model n) (Model n) (extChartAt (Model n) p).symm x) v = v := fun v =>
    congrArg (fun T : Coordinates n →L[ℝ] Coordinates n => T v) hd
  funext i j
  refine (hg ((extChartAt (Model n) p).symm x) _ _).trans ?_
  rw [h.ext ((extChartAt (Model n) p).symm x) p, (extChartAt (Model n) p).right_inv hx]
  exact congrArg₂ (fun a b : Coordinates n => G x a b) (e _) (e _)

/-- An open connected set of coordinates with a smooth metric matrix. -/
structure ChartData (n : ℕ) where
  U : Set (Coordinates n)
  isOpen : IsOpen U
  conn : IsConnected U
  G : Coordinates n → Coordinates n →L[ℝ] Coordinates n →L[ℝ] ℝ
  smooth : ContDiffOn ℝ ∞ G U
  symm : ∀ x ∈ U, ∀ v w, G x v w = G x w v
  pos : ∀ x ∈ U, ∀ v, v ≠ 0 → 0 < G x v v

namespace ChartData

variable (D : ChartData n)

/-- The points of U in universe u, with the subspace topology. -/
def Pt : Type u := ULift.{u} D.U

instance : TopologicalSpace (Pt.{u} D) := (inferInstance : TopologicalSpace (ULift.{u} D.U))

/-- The inclusion in the coordinate space. -/
def ptCoe (x : Pt.{u} D) : Coordinates n := (ULift.down x).1

theorem isOpenEmbedding_ptCoe : IsOpenEmbedding (ptCoe.{u} D) :=
  D.isOpen.isOpenEmbedding_subtypeVal.comp
    (Homeomorph.ulift.{u} (X := D.U)).isOpenEmbedding

theorem ptCoe_mem (x : Pt.{u} D) : D.ptCoe x ∈ D.U := (ULift.down x).2

theorem range_ptCoe : range (ptCoe.{u} D) = D.U := by
  ext x
  exact ⟨by rintro ⟨y, rfl⟩; exact D.ptCoe_mem y, fun hx => ⟨ULift.up ⟨x, hx⟩, rfl⟩⟩

instance : T3Space (Pt.{u} D) := D.isOpenEmbedding_ptCoe.isEmbedding.t3Space

instance : SecondCountableTopology (Pt.{u} D) :=
  D.isOpenEmbedding_ptCoe.isEmbedding.secondCountableTopology

instance : ConnectedSpace (Pt.{u} D) :=
  haveI : ConnectedSpace D.U := isConnected_iff_connectedSpace.1 D.conn
  (Homeomorph.ulift.{u} (X := D.U)).symm.surjective.connectedSpace
    (Homeomorph.ulift.{u} (X := D.U)).symm.continuous

instance : ChartedSpace (Coordinates n) (Pt.{u} D) :=
  D.isOpenEmbedding_ptCoe.singletonChartedSpace

instance : IsManifold (Model n) ∞ (Pt.{u} D) :=
  D.isOpenEmbedding_ptCoe.isManifold_singleton

theorem singleChart_pt : SingleChart n (Pt.{u} D) := fun _ _ => rfl

theorem extChartAt_pt (p q : Pt.{u} D) : extChartAt (Model n) p q = D.ptCoe q := rfl

theorem extChartAt_pt_target (p : Pt.{u} D) : (extChartAt (Model n) p).target = D.U := by
  rw [← D.range_ptCoe, extChartAt_target]
  simp only [modelWithCornersSelf_coe_symm, modelWithCornersSelf_coe, range_id, inter_univ,
    preimage_id]
  exact D.isOpenEmbedding_ptCoe.toOpenPartialHomeomorph_target

/-- The metric on Pt. -/
def topMetric : TopMetric n (Pt.{u} D) :=
  metricOf D.singleChart_pt D.G
    (fun p => D.smooth.contDiffAt (D.isOpen.mem_nhds (D.ptCoe_mem p)))
    (fun p => D.symm _ (D.ptCoe_mem p)) (fun p => D.pos _ (D.ptCoe_mem p))

/-- The Riemannian manifold (U, G) with its Riemannian distance. -/
abbrev Space : Type u := Riem (topMetric.{u} D)

/-- The smooth metric G on Space. -/
def metric : SmoothMetric n (Space.{u} D) := riemMetric D.topMetric

/-- The global chart. -/
def coe (x : Space.{u} D) : Coordinates n := D.ptCoe x

theorem isOpenEmbedding_coe : IsOpenEmbedding (coe.{u} D) := D.isOpenEmbedding_ptCoe

theorem range_coe : range (coe.{u} D) = D.U := D.range_ptCoe

theorem coe_mem (x : Space.{u} D) : D.coe x ∈ D.U := D.ptCoe_mem x

/-- The inverse of the global chart. -/
def ofCoord (x : Coordinates n) (hx : x ∈ D.U) : Space.{u} D := ULift.up ⟨x, hx⟩

theorem coe_ofCoord (x : Coordinates n) (hx : x ∈ D.U) : D.coe (ofCoord.{u} D x hx) = x := rfl

theorem ofCoord_coe (x : Space.{u} D) : D.ofCoord (D.coe x) (D.coe_mem x) = x := rfl

theorem singleChart : SingleChart n (Space.{u} D) := D.singleChart_pt

theorem extChartAt_apply (p q : Space.{u} D) : extChartAt (Model n) p q = D.coe q := rfl

theorem extChartAt_target (p : Space.{u} D) : (extChartAt (Model n) p).target = D.U :=
  D.extChartAt_pt_target p

theorem metric_inner (x : Space.{u} D) (v w : Coordinates n) :
    D.metric.inner x v w = D.G (D.coe x) v w := rfl

theorem hasRiemannianDistance : HasRiemannianDistance (metric.{u} D) :=
  hasRiemannianDistance_riemMetric _

theorem metricComponents_eq (p : Space.{u} D) {x : Coordinates n} (hx : x ∈ D.U) :
    metricComponents D.metric p x = matrixOf D.G x :=
  D.singleChart.metricComponents_eq D.metric D.G (fun _ _ _ => rfl) p
    (by rw [D.extChartAt_target]; exact hx)

theorem hasRicciLowerBound (K : ℝ)
    (hR : ∀ x ∈ D.U, ∀ v : Coordinates n,
      K * (∑ i, ∑ j, matrixOf D.G x i j * v i * v j) ≤
        ∑ i, ∑ j, ricciM (matrixOf D.G) x i j * v i * v j) :
    HasRicciLowerBound (metric.{u} D) K :=
  hasRicciLowerBound_of_matrix D.metric K D.isOpen (matrixOf D.G)
    (fun p => D.coe_mem p) (fun p _ hx => D.metricComponents_eq p hx) hR

theorem coe_mem_target (p x : Space.{u} D) : D.coe x ∈ (extChartAt (Model n) p).target := by
  rw [D.extChartAt_target]; exact D.coe_mem x

theorem extChartAt_symm_coe (p x : Space.{u} D) :
    (extChartAt (Model n) p).symm (D.coe x) = x :=
  (extChartAt (Model n) p).left_inv (by
    rw [extChartAt_source]; exact D.singleChart.mem_source p x)

theorem contMDiff_coe : ContMDiff (Model n) (Model n) ∞ (coe.{u} D) := fun x =>
  (contMDiffAt_extChartAt : ContMDiffAt (Model n) (Model n) ∞ (extChartAt (Model n) x) x)

/-- The derivative of the global chart is the identity. -/
theorem hasMFDerivAt_coe (x : Space.{u} D) :
    HasMFDerivAt (Model n) (Model n) (coe.{u} D) x
      (ContinuousLinearMap.id ℝ (Coordinates n)) := by
  refine ⟨D.isOpenEmbedding_coe.continuous.continuousAt, ?_⟩
  have hopen : IsOpen (extChartAt (Model n) x).target := isOpen_extChartAt_target x
  have hev : writtenInExtChartAt (Model n) (Model n) x (coe.{u} D) =ᶠ[𝓝 (D.coe x)] id := by
    filter_upwards [hopen.mem_nhds (D.coe_mem_target x x)] with y hy
    exact (extChartAt (Model n) x).right_inv hy
  exact ((hasFDerivAt_id (D.coe x)).congr_of_eventuallyEq hev).hasFDerivWithinAt

/-- Derivatives of functions of the coordinates. -/
theorem hasMFDerivAt_comp_coe {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : Coordinates n → V} (x : Space.{u} D) {f' : Coordinates n →L[ℝ] V}
    (hf : HasFDerivAt f f' (D.coe x)) :
    HasMFDerivAt (Model n) 𝓘(ℝ, V) (fun y : Space.{u} D => f (D.coe y)) x f' :=
  (hf.hasMFDerivAt.comp x (D.hasMFDerivAt_coe x)).congr_mfderiv (ContinuousLinearMap.comp_id f')

/-- Smooth functions of the coordinates are smooth on the manifold. -/
theorem contMDiff_comp_coe {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {k : WithTop ℕ∞} (hk : k ≤ ∞) {f : Coordinates n → V} (hf : ContDiffOn ℝ k f D.U) :
    ContMDiff (Model n) 𝓘(ℝ, V) k (fun y : Space.{u} D => f (D.coe y)) := fun x =>
  (hf.contDiffAt (D.isOpen.mem_nhds (D.coe_mem x))).contMDiffAt.comp x
    ((D.contMDiff_coe x).of_le hk)

section Into

variable {F H N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {J : ModelWithCorners ℝ F H} [TopologicalSpace N] [ChartedSpace H N]

/-- A map into the manifold is smooth when its coordinates are. -/
theorem contMDiffOn_of_coe {k : WithTop ℕ∞} (hk : k ≤ ∞) {f : N → Space.{u} D} {s : Set N}
    (h : ContMDiffOn J (Model n) k (fun t => D.coe (f t)) s) : ContMDiffOn J (Model n) k f s := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨t0, _⟩
  · intro t ht
    exact ht.elim
  have h1 := ((contMDiffOn_extChartAt_symm (I := Model n) (n := ∞) (f t0)).of_le hk).comp h
    (fun t _ => D.coe_mem_target (f t0) (f t))
  exact h1.congr fun t _ => (D.extChartAt_symm_coe (f t0) (f t)).symm

/-- The derivative of a map into the manifold is that of its coordinates. -/
theorem hasMFDerivAt_of_coe {f : N → Space.{u} D} {t : N} {f' : F →L[ℝ] Coordinates n}
    (h : HasMFDerivAt J (Model n) (fun t => D.coe (f t)) t f') :
    HasMFDerivAt J (Model n) f t f' := by
  have h1 := (D.singleChart.hasMFDerivAt_symm (f t) (D.coe_mem_target (f t) (f t))).comp t h
  exact (h1.congr_mfderiv (ContinuousLinearMap.id_comp f')).congr_of_eventuallyEq
    (Eventually.of_forall fun s => (D.extChartAt_symm_coe (f t) (f s)).symm)

end Into

theorem enorm_tangent (x : Space.{u} D) (v : TangentSpace (Model n) x) :
    letI : RiemannianBundle (fun x : Space.{u} D => TangentSpace (Model n) x) :=
      ⟨D.metric.toRiemannianMetric⟩
    ‖v‖ₑ = ENNReal.ofReal √(D.G (D.coe x) v v) := by
  let _ : RiemannianBundle (fun x : Space.{u} D => TangentSpace (Model n) x) :=
    ⟨D.metric.toRiemannianMetric⟩
  rw [← ofReal_norm, norm_eq_sqrt_real_inner]
  rfl

/-- The map between two manifolds given by a map of the coordinates. -/
def map (D D' : ChartData n) (φ : Coordinates n → Coordinates n) (hφ : MapsTo φ D.U D'.U)
    (x : Space.{u} D) : Space.{u} D' := D'.ofCoord (φ (D.coe x)) (hφ (D.coe_mem x))

theorem coe_map (D D' : ChartData n) (φ : Coordinates n → Coordinates n)
    (hφ : MapsTo φ D.U D'.U) (x : Space.{u} D) :
    D'.coe (map D D' φ hφ x) = φ (D.coe x) := rfl

/-- A map of the coordinates which does not increase the metric does not increase distances. -/
theorem edist_map_le (D D' : ChartData n) (φ : Coordinates n → Coordinates n)
    (hφ : MapsTo φ D.U D'.U) (hs : ContDiffOn ℝ 1 φ D.U)
    (hG : ∀ x ∈ D.U, ∀ v, D'.G (φ x) (fderiv ℝ φ x v) (fderiv ℝ φ x v) ≤ D.G x v v)
    (x y : Space.{u} D) :
    edist (map D D' φ hφ x) (map D D' φ hφ y) ≤ edist x y := by
  let _ : RiemannianBundle (fun x : Space.{u} D => TangentSpace (Model n) x) :=
    ⟨D.metric.toRiemannianMetric⟩
  let _ : RiemannianBundle (fun x : Space.{u} D' => TangentSpace (Model n) x) :=
    ⟨D'.metric.toRiemannianMetric⟩
  have h1 : IsRiemannianManifold (Model n) (Space.{u} D) := D.hasRiemannianDistance
  have h2 : IsRiemannianManifold (Model n) (Space.{u} D') := D'.hasRiemannianDistance
  rw [h1.out, h2.out]
  by_contra hlt
  obtain ⟨γ, hγ0, hγ1, hγ, hl, -, -⟩ :=
    exists_lt_locally_constant_of_riemannianEDist_lt (not_le.1 hlt) zero_lt_one
  have hone : (1 : WithTop ℕ∞) ≤ ∞ := by simp
  have hsm : ContMDiff (Model n) (Model n) 1 (map.{u} D D' φ hφ) :=
    contMDiffOn_univ.1 (D'.contMDiffOn_of_coe hone
      (contMDiffOn_univ.2 (D.contMDiff_comp_coe hone hs)))
  have hle := riemannianEDist_le_pathELength (I := Model n) (γ := map.{u} D D' φ hφ ∘ γ)
    (a := 0) (b := 1) (hsm.comp hγ).contMDiffOn (congrArg (map.{u} D D' φ hφ) hγ0)
    (congrArg (map.{u} D D' φ hφ) hγ1) zero_le_one
  refine absurd (hle.trans_lt (lt_of_le_of_lt ?_ hl)) (lt_irrefl _)
  rw [pathELength_eq_lintegral_mfderiv_Icc, pathELength_eq_lintegral_mfderiv_Icc]
  refine lintegral_mono fun t => ?_
  have hx := D.coe_mem (γ t)
  have hfd : HasFDerivAt φ (fderiv ℝ φ (D.coe (γ t))) (D.coe (γ t)) :=
    ((hs.contDiffAt (D.isOpen.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
  have hd : HasMFDerivAt (Model n) (Model n) (map.{u} D D' φ hφ) (γ t)
      (fderiv ℝ φ (D.coe (γ t))) :=
    D'.hasMFDerivAt_of_coe (f := map.{u} D D' φ hφ) (D.hasMFDerivAt_comp_coe (γ t) hfd)
  have hγd := (hγ.mdifferentiable one_ne_zero t).hasMFDerivAt
  have hc := (hd.comp t hγd).mfderiv
  refine (le_of_eq (D'.enorm_tangent _ _)).trans
    (le_trans ?_ (le_of_eq (D.enorm_tangent _ _).symm))
  refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_)
  refine le_of_eq_of_le ?_ (hG _ hx (mfderiv 𝓘(ℝ, ℝ) (Model n) γ t (1 : ℝ)))
  exact congrArg (fun T : ℝ →L[ℝ] Coordinates n =>
    D'.G (φ (D.coe (γ t))) (T 1) (T 1)) hc

/-- Inverse maps of the coordinates which do not increase the metrics give an isometry. -/
def isometryEquiv (D D' : ChartData n) (φ ψ : Coordinates n → Coordinates n)
    (hφ : MapsTo φ D.U D'.U) (hψ : MapsTo ψ D'.U D.U)
    (hl : ∀ x ∈ D.U, ψ (φ x) = x) (hr : ∀ x ∈ D'.U, φ (ψ x) = x)
    (hsφ : ContDiffOn ℝ 1 φ D.U) (hsψ : ContDiffOn ℝ 1 ψ D'.U)
    (hG : ∀ x ∈ D.U, ∀ v, D'.G (φ x) (fderiv ℝ φ x v) (fderiv ℝ φ x v) ≤ D.G x v v)
    (hG' : ∀ x ∈ D'.U, ∀ v, D.G (ψ x) (fderiv ℝ ψ x v) (fderiv ℝ ψ x v) ≤ D'.G x v v) :
    Space.{u} D ≃ᵢ Space.{u} D' :=
  have hli : ∀ x : Space.{u} D, map D' D ψ hψ (map D D' φ hφ x) = x := fun x =>
    D.isOpenEmbedding_coe.injective (hl _ (D.coe_mem x))
  { toFun := map D D' φ hφ
    invFun := map D' D ψ hψ
    left_inv := hli
    right_inv := fun x => D'.isOpenEmbedding_coe.injective (hr _ (D'.coe_mem x))
    isometry_toFun := fun x y => le_antisymm (edist_map_le D D' φ hφ hsφ hG x y) (by
      have h := edist_map_le D' D ψ hψ hsψ hG' (map D D' φ hφ x) (map D D' φ hφ y)
      rwa [hli, hli] at h) }

/-- A linear map which preserves U and the metric is an isometry. -/
def linearIsometry (A : Coordinates n ≃L[ℝ] Coordinates n) (hU : ∀ x, A x ∈ D.U ↔ x ∈ D.U)
    (hG : ∀ x ∈ D.U, ∀ v, D.G (A x) (A v) (A v) = D.G x v v) :
    Space.{u} D ≃ᵢ Space.{u} D :=
  isometryEquiv D D A A.symm (fun x hx => (hU x).2 hx)
    (fun x hx => (hU _).1 (by rwa [A.apply_symm_apply]))
    (fun x _ => A.symm_apply_apply x) (fun x _ => A.apply_symm_apply x)
    A.contDiff.contDiffOn A.symm.contDiff.contDiffOn
    (fun x hx v => by rw [A.hasFDerivAt.fderiv]; exact (hG x hx v).le)
    (fun x hx v => by
      rw [A.symm.hasFDerivAt.fderiv]
      have h := hG (A.symm x) ((hU _).1 (by rwa [A.apply_symm_apply])) (A.symm v)
      rw [A.apply_symm_apply, A.apply_symm_apply] at h
      exact h.symm.le)

theorem coe_linearIsometry (A : Coordinates n ≃L[ℝ] Coordinates n)
    (hU : ∀ x, A x ∈ D.U ↔ x ∈ D.U)
    (hG : ∀ x ∈ D.U, ∀ v, D.G (A x) (A v) (A v) = D.G x v v) (x : Space.{u} D) :
    D.coe (D.linearIsometry A hU hG x) = A (D.coe x) := rfl

end ChartData

end OneChart

end

open scoped ENNReal NNReal

section MetricFacts

variable {n : ℕ} {M : Type u} [MetricSpace M] [ChartedSpace (Coordinates n) M]
  [IsManifold (Model n) ∞ M]

/-- The length of a tangent vector for `g`. -/
noncomputable def gNorm (g : SmoothMetric n M) (x : M) (v : Coordinates n) : ℝ :=
  Real.sqrt (g.inner x v v)

theorem gNorm_nonneg (g : SmoothMetric n M) (x : M) (v : Coordinates n) : 0 ≤ gNorm g x v :=
  Real.sqrt_nonneg _

theorem enorm_eq_gNorm (g : SmoothMetric n M) (x : M) (v : TangentSpace (Model n) x) :
    letI : RiemannianBundle (fun x : M => TangentSpace (Model n) x) := ⟨g.toRiemannianMetric⟩
    ‖v‖ₑ = ENNReal.ofReal (gNorm g x v) := by
  let : RiemannianBundle (fun x : M => TangentSpace (Model n) x) := ⟨g.toRiemannianMetric⟩
  rw [← ofReal_norm, norm_eq_sqrt_real_inner]
  rfl

/-- The length of a curve for `g`. -/
noncomputable def gLength (g : SmoothMetric n M) (γ : ℝ → M) (a b : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Icc a b, ENNReal.ofReal (gNorm g (γ t) (mfderiv 𝓘(ℝ, ℝ) (Model n) γ t (1 : ℝ)))

theorem edist_le_gLength {g : SmoothMetric n M} (h : HasRiemannianDistance g) {γ : ℝ → M}
    {a b : ℝ} (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (Model n) 1 γ (Icc a b)) (hab : a ≤ b) :
    edist (γ a) (γ b) ≤ gLength g γ a b := by
  let : RiemannianBundle (fun x : M => TangentSpace (Model n) x) := ⟨g.toRiemannianMetric⟩
  have h' : IsRiemannianManifold (Model n) M := h
  rw [h'.out]
  refine (riemannianEDist_le_pathELength hγ rfl rfl hab).trans_eq ?_
  rw [pathELength_eq_lintegral_mfderiv_Icc]
  exact lintegral_congr fun t => enorm_eq_gNorm g (γ t) _

theorem exists_curve_of_edist_lt {g : SmoothMetric n M} (h : HasRiemannianDistance g) {x y : M}
    {r : ℝ≥0∞} (hr : edist x y < r) :
    ∃ γ : ℝ → M, γ 0 = x ∧ γ 1 = y ∧ ContMDiff 𝓘(ℝ, ℝ) (Model n) 1 γ ∧ gLength g γ 0 1 < r := by
  let : RiemannianBundle (fun x : M => TangentSpace (Model n) x) := ⟨g.toRiemannianMetric⟩
  have h' : IsRiemannianManifold (Model n) M := h
  rw [h'.out] at hr
  obtain ⟨γ, h0, h1, hγ, hl, -, -⟩ :=
    exists_lt_locally_constant_of_riemannianEDist_lt hr zero_lt_one
  refine ⟨γ, h0, h1, hγ, lt_of_eq_of_lt ?_ hl⟩
  rw [pathELength_eq_lintegral_mfderiv_Icc]
  exact lintegral_congr fun t => (enorm_eq_gNorm g (γ t) _).symm

/-- Upper bound for the distance by the speed of a curve. -/
theorem dist_le_of_speed_le {g : SmoothMetric n M} (h : HasRiemannianDistance g) {γ : ℝ → M}
    {a b C : ℝ} (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (Model n) 1 γ (Icc a b)) (hab : a ≤ b) (hC : 0 ≤ C)
    (hs : ∀ t ∈ Icc a b, gNorm g (γ t) (mfderiv 𝓘(ℝ, ℝ) (Model n) γ t (1 : ℝ)) ≤ C) :
    dist (γ a) (γ b) ≤ C * (b - a) := by
  have h1 : edist (γ a) (γ b) ≤ ENNReal.ofReal (C * (b - a)) := by
    refine (edist_le_gLength h hγ hab).trans ?_
    refine (setLIntegral_mono' measurableSet_Icc fun t ht =>
      ENNReal.ofReal_le_ofReal (hs t ht)).trans ?_
    rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul hC]
  rw [edist_dist] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC (sub_nonneg.mpr hab))).mp h1

theorem le_mul_of_forall_gt {D L d : ℝ} (hL : 0 ≤ L) (h : ∀ r, d < r → D ≤ L * r) :
    D ≤ L * d := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hL1 : 0 < L + 1 := by linarith
  have h1 := h (d + ε / (L + 1)) (by have := div_pos hε hL1; linarith)
  have h2 : L * (ε / (L + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ hL1]
    nlinarith
  linarith

/-- A function into a normed space whose derivative is bounded for `g` is Lipschitz. -/
theorem dist_le_of_mfderiv_le {g : SmoothMetric n M} (h : HasRiemannianDistance g)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {F : M → V} {L : ℝ} (hL : 0 ≤ L)
    (hF : ContMDiff (Model n) 𝓘(ℝ, V) 1 F)
    (hd : ∀ (x : M) (v : Coordinates n),
      @norm V _ (mfderiv (Model n) 𝓘(ℝ, V) F x v) ≤ L * gNorm g x v) (x y : M) :
    dist (F x) (F y) ≤ L * dist x y := by
  refine le_mul_of_forall_gt hL fun r hr => ?_
  have hr0 : 0 < r := dist_nonneg.trans_lt hr
  have hr' : edist x y < ENNReal.ofReal r := by
    rw [edist_dist]
    exact (ENNReal.ofReal_lt_ofReal_iff hr0).mpr hr
  obtain ⟨γ, h0, h1, hγ, hl⟩ := exists_curve_of_edist_lt h hr'
  have hcomp : ContDiff ℝ 1 (F ∘ γ) := contMDiff_iff_contDiff.mp (hF.comp hγ)
  have hder : ∀ t, ‖deriv (F ∘ γ) t‖ₑ ≤ ENNReal.ofReal L *
      ENNReal.ofReal (gNorm g (γ t) (mfderiv 𝓘(ℝ, ℝ) (Model n) γ t (1 : ℝ))) := by
    intro t
    have e1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, V) (F ∘ γ) t =
        (mfderiv (Model n) 𝓘(ℝ, V) F (γ t)).comp (mfderiv 𝓘(ℝ, ℝ) (Model n) γ t) :=
      mfderiv_comp t (hF.mdifferentiable one_ne_zero (γ t)) (hγ.mdifferentiable one_ne_zero t)
    have e2 : deriv (F ∘ γ) t =
        mfderiv (Model n) 𝓘(ℝ, V) F (γ t) (mfderiv 𝓘(ℝ, ℝ) (Model n) γ t (1 : ℝ)) := by
      rw [← fderiv_apply_one_eq_deriv, ← mfderiv_eq_fderiv, e1]
      rfl
    rw [← ENNReal.ofReal_mul hL, ← ofReal_norm, e2]
    exact ENNReal.ofReal_le_ofReal (hd (γ t) _)
  have h2 : edist (F y) (F x) ≤ ENNReal.ofReal (L * r) := by
    calc edist (F y) (F x) = ‖(F ∘ γ) 1 - (F ∘ γ) 0‖ₑ := by
          rw [edist_eq_enorm_sub, Function.comp_apply, Function.comp_apply, h0, h1]
      _ ≤ ∫⁻ t in Icc (0 : ℝ) 1, ‖deriv (F ∘ γ) t‖ₑ :=
          enorm_sub_le_lintegral_deriv_of_contDiffOn_Icc hcomp.contDiffOn zero_le_one
      _ ≤ ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal L *
            ENNReal.ofReal (gNorm g (γ t) (mfderiv 𝓘(ℝ, ℝ) (Model n) γ t (1 : ℝ))) :=
          lintegral_mono hder
      _ = ENNReal.ofReal L * gLength g γ 0 1 :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal L * ENNReal.ofReal r := by gcongr
      _ = ENNReal.ofReal (L * r) := (ENNReal.ofReal_mul hL).symm
  rw [edist_dist] at h2
  rw [dist_comm]
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hL hr0.le)).mp h2

theorem lipschitzWith_of_mfderiv_le {g : SmoothMetric n M} (h : HasRiemannianDistance g)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {F : M → V} {L : ℝ} (hL : 0 ≤ L)
    (hF : ContMDiff (Model n) 𝓘(ℝ, V) 1 F)
    (hd : ∀ (x : M) (v : Coordinates n),
      @norm V _ (mfderiv (Model n) 𝓘(ℝ, V) F x v) ≤ L * gNorm g x v) :
    LipschitzWith (Real.toNNReal L) F :=
  LipschitzWith.of_dist_le_mul fun x y => by
    rw [Real.coe_toNNReal L hL]
    exact dist_le_of_mfderiv_le h hL hF hd x y

/-- Balls are compact as soon as a Lipschitz map has compact preimages of balls. -/
theorem properSpace_of_lipschitz {X V : Type*} [MetricSpace X] [PseudoMetricSpace V] {F : X → V}
    {L : ℝ≥0} (hF : LipschitzWith L F) (hc : ∀ (c : V) (r : ℝ),
      IsCompact (F ⁻¹' Metric.closedBall c r)) : ProperSpace X :=
  ⟨fun x r => (hc (F x) (L * r)).of_isClosed_subset Metric.isClosed_closedBall fun y hy =>
    (hF.dist_le_mul y x).trans (by gcongr; exact hy)⟩

theorem completeSpace_of_lipschitz {X V : Type*} [MetricSpace X] [PseudoMetricSpace V] {F : X → V}
    {L : ℝ≥0} (hF : LipschitzWith L F) (hc : ∀ (c : V) (r : ℝ),
      IsCompact (F ⁻¹' Metric.closedBall c r)) : CompleteSpace X :=
  have := properSpace_of_lipschitz hF hc
  inferInstance

end MetricFacts

section Maps

variable {n : ℕ} {M : Type u} [MetricSpace M] [ChartedSpace (Coordinates n) M]
  [IsManifold (Model n) ∞ M]

/-- A `C^1` map between Riemannian manifolds stretching tangent vectors by at most `L` is
`L`-Lipschitz. -/
theorem dist_map_le_of_mfderiv_le {n' : ℕ} {M' : Type*} [MetricSpace M']
    [ChartedSpace (Coordinates n') M'] [IsManifold (Model n') ∞ M'] {g : SmoothMetric n M}
    (h : HasRiemannianDistance g) {g' : SmoothMetric n' M'} (h' : HasRiemannianDistance g')
    {φ : M → M'} {L : ℝ} (hL : 0 ≤ L) (hφ : ContMDiff (Model n) (Model n') 1 φ)
    (hd : ∀ (x : M) (v : Coordinates n),
      gNorm g' (φ x) (mfderiv (Model n) (Model n') φ x v) ≤ L * gNorm g x v) (x y : M) :
    dist (φ x) (φ y) ≤ L * dist x y := by
  refine le_mul_of_forall_gt hL fun r hr => ?_
  have hr0 : 0 < r := dist_nonneg.trans_lt hr
  have hr' : edist x y < ENNReal.ofReal r := by
    rw [edist_dist]
    exact (ENNReal.ofReal_lt_ofReal_iff hr0).mpr hr
  obtain ⟨γ, h0, h1, hγ, hl⟩ := exists_curve_of_edist_lt h hr'
  have hder : ∀ t, ENNReal.ofReal
      (gNorm g' ((φ ∘ γ) t) (mfderiv 𝓘(ℝ, ℝ) (Model n') (φ ∘ γ) t (1 : ℝ))) ≤ ENNReal.ofReal L *
      ENNReal.ofReal (gNorm g (γ t) (mfderiv 𝓘(ℝ, ℝ) (Model n) γ t (1 : ℝ))) := by
    intro t
    have e1 : mfderiv 𝓘(ℝ, ℝ) (Model n') (φ ∘ γ) t =
        (mfderiv (Model n) (Model n') φ (γ t)).comp (mfderiv 𝓘(ℝ, ℝ) (Model n) γ t) :=
      mfderiv_comp t (hφ.mdifferentiable one_ne_zero (γ t)) (hγ.mdifferentiable one_ne_zero t)
    rw [← ENNReal.ofReal_mul hL, e1]
    exact ENNReal.ofReal_le_ofReal (hd (γ t) _)
  have h2 : edist (φ x) (φ y) ≤ ENNReal.ofReal (L * r) := by
    calc edist (φ x) (φ y) = edist ((φ ∘ γ) 0) ((φ ∘ γ) 1) := by
          rw [Function.comp_apply, Function.comp_apply, h0, h1]
      _ ≤ gLength g' (φ ∘ γ) 0 1 := edist_le_gLength h' (hφ.comp hγ).contMDiffOn zero_le_one
      _ ≤ ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal L *
            ENNReal.ofReal (gNorm g (γ t) (mfderiv 𝓘(ℝ, ℝ) (Model n) γ t (1 : ℝ))) :=
          lintegral_mono hder
      _ = ENNReal.ofReal L * gLength g γ 0 1 :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal L * ENNReal.ofReal r := by gcongr
      _ = ENNReal.ofReal (L * r) := (ENNReal.ofReal_mul hL).symm
  rw [edist_dist] at h2
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hL hr0.le)).mp h2

/-- The inverse of a metric preserving bijection preserves the metric. -/
theorem gNorm_symm_of_preserving {g : SmoothMetric n M} (φ : M ≃ M)
    (hφ : ContMDiff (Model n) (Model n) 1 φ) (hψ : ContMDiff (Model n) (Model n) 1 φ.symm)
    (hg : ∀ (x : M) (v : Coordinates n),
      gNorm g (φ x) (mfderiv (Model n) (Model n) φ x v) = gNorm g x v) (y : M)
    (w : Coordinates n) :
    gNorm g (φ.symm y) (mfderiv (Model n) (Model n) φ.symm y w) = gNorm g y w := by
  have e1 : mfderiv (Model n) (Model n) (φ ∘ φ.symm) y =
      (mfderiv (Model n) (Model n) φ (φ.symm y)).comp (mfderiv (Model n) (Model n) φ.symm y) :=
    mfderiv_comp y (hφ.mdifferentiable one_ne_zero _) (hψ.mdifferentiable one_ne_zero y)
  have e2 : mfderiv (Model n) (Model n) (φ ∘ φ.symm) y =
      ContinuousLinearMap.id ℝ (TangentSpace (Model n) y) := by
    rw [φ.self_comp_symm]
    exact mfderiv_id
  have e3 : mfderiv (Model n) (Model n) φ (φ.symm y)
      (mfderiv (Model n) (Model n) φ.symm y w) = w := by
    have := congrArg (fun A : Coordinates n →L[ℝ] Coordinates n => A w) (e1.symm.trans e2)
    exact this
  have h1 := hg (φ.symm y) (mfderiv (Model n) (Model n) φ.symm y w)
  rw [e3] at h1
  rw [← h1, φ.apply_symm_apply]

/-- A diffeomorphism preserving `g` is an isometry of the distance. -/
noncomputable def isometryOfPreserving {g : SmoothMetric n M} (h : HasRiemannianDistance g)
    (φ : M ≃ M) (hφ : ContMDiff (Model n) (Model n) 1 φ)
    (hψ : ContMDiff (Model n) (Model n) 1 φ.symm)
    (hg : ∀ (x : M) (v : Coordinates n),
      gNorm g (φ x) (mfderiv (Model n) (Model n) φ x v) = gNorm g x v) : M ≃ᵢ M where
  toEquiv := φ
  isometry_toFun := Isometry.of_dist_eq fun x y => by
    refine le_antisymm ?_ ?_
    · have := dist_map_le_of_mfderiv_le h h zero_le_one hφ
        (fun x v => by rw [one_mul]; exact (hg x v).le) x y
      rwa [one_mul] at this
    · have := dist_map_le_of_mfderiv_le h h zero_le_one hψ
        (fun x v => by rw [one_mul]; exact (gNorm_symm_of_preserving φ hφ hψ hg x v).le)
        (φ x) (φ y)
      rwa [one_mul, φ.symm_apply_apply, φ.symm_apply_apply] at this

@[simp]
theorem isometryOfPreserving_apply {g : SmoothMetric n M} (h : HasRiemannianDistance g)
    (φ : M ≃ M) (hφ : ContMDiff (Model n) (Model n) 1 φ)
    (hψ : ContMDiff (Model n) (Model n) 1 φ.symm)
    (hg : ∀ (x : M) (v : Coordinates n),
      gNorm g (φ x) (mfderiv (Model n) (Model n) φ x v) = gNorm g x v) (x : M) :
    isometryOfPreserving h φ hφ hψ hg x = φ x := rfl

/-- The form with the full metric tensor. -/
theorem exists_isometry_of_preserving {g : SmoothMetric n M} (h : HasRiemannianDistance g)
    (φ : M ≃ M) (hφ : ContMDiff (Model n) (Model n) 1 φ)
    (hψ : ContMDiff (Model n) (Model n) 1 φ.symm)
    (hg : ∀ (x : M) (v : TangentSpace (Model n) x),
      g.inner (φ x) (mfderiv (Model n) (Model n) φ x v) (mfderiv (Model n) (Model n) φ x v) =
        g.inner x v v) : ∃ f : M ≃ᵢ M, ∀ x, f x = φ x :=
  ⟨isometryOfPreserving h φ hφ hψ fun x v => congrArg Real.sqrt (hg x v), fun _ => rfl⟩

end Maps

section Volume

theorem hausdorff_isAddHaar (n : ℕ) :
    (Measure.hausdorffMeasure (n : ℝ) : Measure (Coordinates n)).IsAddHaarMeasure := by
  have h := isAddHaarMeasure_hausdorffMeasure (E := Coordinates n)
  rwa [finrank_euclideanSpace_fin] at h

theorem hausdorff_ball (n : ℕ) (c : Coordinates n) {ρ : ℝ} (hρ : 0 < ρ) :
    Measure.hausdorffMeasure (n : ℝ) (Metric.ball c ρ) =
      ENNReal.ofReal (ρ ^ n) * Measure.hausdorffMeasure (n : ℝ) (Metric.ball (0 : Coordinates n) 1) := by
  have := hausdorff_isAddHaar n
  have h := Measure.addHaar_ball_of_pos (Measure.hausdorffMeasure (n : ℝ)) c hρ
  rwa [finrank_euclideanSpace_fin] at h

/-- Volume from below by a Lipschitz map onto a Euclidean ball. -/
theorem unitBallVolume_ge {n : ℕ} {M : Type u} [MetricSpace M] {p : M} {F : M → Coordinates n}
    {L : ℝ≥0} (hL : 0 < L) (hF : LipschitzOnWith L F (Metric.ball p 1)) {c : Coordinates n} {ρ : ℝ}
    (hρ : 0 < ρ) (hsub : Metric.ball c ρ ⊆ F '' Metric.ball p 1)
    (hfin : @Measure.hausdorffMeasure M _ (borel M) (@BorelSpace.mk M _ (borel M) rfl) (n : ℝ)
      (Metric.ball p 1) ≠ ⊤) :
    (ρ / L) ^ n * (volume (Metric.ball (0 : Coordinates n) 1)).toReal ≤ unitBallVolume n p := by
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  have := hausdorff_isAddHaar n
  have hfin' : Measure.hausdorffMeasure (n : ℝ) (Metric.ball p 1) ≠ ⊤ := hfin
  set m : ℝ := (Measure.hausdorffMeasure (n : ℝ) (Metric.ball (0 : Coordinates n) 1)).toReal with hm
  set V : ℝ := (volume (Metric.ball (0 : Coordinates n) 1)).toReal with hV
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  have hmtop : Measure.hausdorffMeasure (n : ℝ) (Metric.ball (0 : Coordinates n) 1) ≠ ⊤ :=
    measure_ball_lt_top.ne
  have hm0 : 0 < m :=
    ENNReal.toReal_pos (Metric.measure_ball_pos _ _ one_pos).ne' hmtop
  have h1 : ENNReal.ofReal (ρ ^ n) *
      Measure.hausdorffMeasure (n : ℝ) (Metric.ball (0 : Coordinates n) 1) ≤
      (L : ℝ≥0∞) ^ (n : ℝ) * Measure.hausdorffMeasure (n : ℝ) (Metric.ball p 1) := by
    rw [← hausdorff_ball n c hρ]
    exact (measure_mono hsub).trans (hF.hausdorffMeasure_image_le (Nat.cast_nonneg n))
  have h2 : ρ ^ n * m ≤ (L : ℝ) ^ n *
      (Measure.hausdorffMeasure (n : ℝ) (Metric.ball p 1)).toReal := by
    have h3 := ENNReal.toReal_mono (by
      rw [ENNReal.rpow_natCast]
      exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top) hfin') h1
    rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
      ENNReal.rpow_natCast, ENNReal.toReal_pow, ENNReal.coe_toReal] at h3
  have hL0 : (0 : ℝ) < (L : ℝ) ^ n := pow_pos (NNReal.coe_pos.mpr hL) n
  have h4 : (ρ / L) ^ n * m ≤ (Measure.hausdorffMeasure (n : ℝ) (Metric.ball p 1)).toReal := by
    rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ hL0]
    linarith
  show (ρ / L) ^ n * V ≤ (Measure.hausdorffMeasure (n : ℝ) (Metric.ball p 1)).toReal * (V / m)
  calc (ρ / L) ^ n * V = (ρ / L) ^ n * m * (V / m) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right h4 (div_nonneg hV0 hm0.le)

/-- A set covered near each point of a compact set by Lipschitz images of bounded sets has finite
Hausdorff measure. -/
theorem hausdorff_lt_top_of_local {n : ℕ} {M : Type u} [MetricSpace M] [MeasurableSpace M]
    [BorelSpace M] {K : Set M} (hK : IsCompact K)
    (hloc : ∀ x ∈ K, ∃ (s : Set (Coordinates n)) (f : Coordinates n → M) (C : ℝ≥0),
      Bornology.IsBounded s ∧ LipschitzOnWith C f s ∧ f '' s ∈ nhds x) :
    Measure.hausdorffMeasure (n : ℝ) K < ⊤ := by
  have := hausdorff_isAddHaar n
  refine hK.measure_lt_top_of_nhdsWithin fun x hx => ?_
  obtain ⟨s, f, C, hs, hf, hx'⟩ := hloc x hx
  refine ⟨f '' s, mem_nhdsWithin_of_mem_nhds hx', ?_⟩
  refine (hf.hausdorffMeasure_image_le (Nat.cast_nonneg n)).trans_lt ?_
  rw [ENNReal.rpow_natCast]
  exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top) hs.measure_lt_top

end Volume

section Finite

variable {n : ℕ} {M : Type u} [MetricSpace M] [ChartedSpace (Coordinates n) M]
  [IsManifold (Model n) ∞ M]

theorem eventually_gNorm_chart_symm_le (g : SmoothMetric n M) (x : M) :
    ∃ C : ℝ≥0, ∀ᶠ y in nhds (extChartAt (Model n) x x), ∀ v : Coordinates n,
      gNorm g ((extChartAt (Model n) x).symm y)
        (mfderiv (Model n) (Model n) (extChartAt (Model n) x).symm y v) ≤ C * ‖v‖ := by
  let : RiemannianBundle (fun x : M => TangentSpace (Model n) x) := ⟨g.toRiemannianMetric⟩
  have : IsContinuousRiemannianBundle (Coordinates n) (fun x : M => TangentSpace (Model n) x) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  let i1 : ∀ y : Coordinates n, NormedAddCommGroup (TangentSpace (Model n) y) :=
    fun y => normedAddCommGroupTangentSpaceVectorSpace y
  let i2 : ∀ y : Coordinates n, NormedSpace ℝ (TangentSpace (Model n) y) :=
    fun y => normedSpaceTangentSpaceVectorSpace y
  obtain ⟨C, -, hC⟩ := eventually_enorm_mfderivWithin_symm_extChartAt_lt (Model n) x
  refine ⟨C, ?_⟩
  rw [ModelWithCorners.range_eq_univ, nhdsWithin_univ] at hC
  filter_upwards [hC] with y hy v
  rw [mfderivWithin_univ] at hy
  have h1 := (ContinuousLinearMap.le_opENorm
    (mfderiv (Model n) (Model n) (extChartAt (Model n) x).symm y) v).trans
    (mul_le_mul_left hy.le _)
  have h2 : ENNReal.ofReal (gNorm g ((extChartAt (Model n) x).symm y)
      (mfderiv (Model n) (Model n) (extChartAt (Model n) x).symm y v)) ≤
      ENNReal.ofReal (C * ‖v‖) := by
    rw [← enorm_eq_gNorm, ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal, ofReal_norm]
    exact h1
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h2

/-- Near every point the inverse chart is Lipschitz on a Euclidean ball. -/
theorem exists_lipschitz_chart {g : SmoothMetric n M} (h : HasRiemannianDistance g) (x : M) :
    ∃ (s : Set (Coordinates n)) (f : Coordinates n → M) (C : ℝ≥0),
      Bornology.IsBounded s ∧ LipschitzOnWith C f s ∧ f '' s ∈ nhds x := by
  obtain ⟨C, hC⟩ := eventually_gNorm_chart_symm_le g x
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (extChartAt_target_mem_nhds (I := Model n) x) hC)
  refine ⟨Metric.ball (extChartAt (Model n) x x) r, (extChartAt (Model n) x).symm, C,
    Metric.isBounded_ball, ?_, ?_⟩
  · refine LipschitzOnWith.of_dist_le_mul fun y hy z hz => ?_
    have hseg : ∀ t ∈ Icc (0 : ℝ) 1, y + t • (z - y) ∈ Metric.ball (extChartAt (Model n) x x) r :=
      fun t ht => (convex_ball _ _).add_smul_sub_mem hy hz ht
    have hline : ContDiff ℝ 1 (fun t : ℝ => y + t • (z - y)) := by fun_prop
    have hγ : ContMDiffOn 𝓘(ℝ, ℝ) (Model n) 1
        ((extChartAt (Model n) x).symm ∘ fun t : ℝ => y + t • (z - y)) (Icc 0 1) :=
      ((contMDiffOn_extChartAt_symm (n := 1) x).comp hline.contMDiff.contMDiffOn
        fun t ht => (hsub (hseg t ht)).1)
    have key := dist_le_of_speed_le h hγ zero_le_one (C := C * ‖z - y‖) (by positivity) ?_
    · simpa [dist_eq_norm, norm_sub_rev] using key
    · intro t ht
      have h1 : MDifferentiableAt (Model n) (Model n) (extChartAt (Model n) x).symm
          (y + t • (z - y)) := by
        have := mdifferentiableWithinAt_extChartAt_symm (I := Model n) (hsub (hseg t ht)).1
        rwa [ModelWithCorners.range_eq_univ, mdifferentiableWithinAt_univ] at this
      have h2 : HasDerivAt (fun t : ℝ => y + t • (z - y)) (z - y) t := by
        simpa using ((hasDerivAt_id t).smul_const (z - y)).const_add y
      have e1 := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := Model n) (I'' := Model n) t h1
        h2.differentiableAt.mdifferentiableAt
      have e2 : mfderiv 𝓘(ℝ, ℝ) (Model n) (fun t : ℝ => y + t • (z - y)) t (1 : ℝ) = z - y := by
        rw [mfderiv_eq_fderiv]
        exact (fderiv_apply_one_eq_deriv).trans h2.deriv
      have e3 : mfderiv 𝓘(ℝ, ℝ) (Model n)
          ((extChartAt (Model n) x).symm ∘ fun t : ℝ => y + t • (z - y)) t (1 : ℝ) =
          mfderiv (Model n) (Model n) (extChartAt (Model n) x).symm (y + t • (z - y)) (z - y) := by
        rw [e1]
        exact congrArg _ e2
      rw [e3]
      exact (hsub (hseg t ht)).2 (z - y)
  · have hs : Metric.ball (extChartAt (Model n) x x) r ⊆ (extChartAt (Model n) x).target :=
      fun y hy => (hsub hy).1
    rw [PartialEquiv.symm_image_eq_source_inter_preimage _ hs]
    exact Filter.inter_mem (extChartAt_source_mem_nhds x)
      ((continuousAt_extChartAt x).preimage_mem_nhds (Metric.ball_mem_nhds _ hr))

/-- Compact sets have finite `n`-dimensional Hausdorff measure. -/
theorem hausdorff_lt_top_of_isCompact {g : SmoothMetric n M} (h : HasRiemannianDistance g)
    [MeasurableSpace M] [BorelSpace M] {K : Set M} (hK : IsCompact K) :
    Measure.hausdorffMeasure (n : ℝ) K < ⊤ :=
  hausdorff_lt_top_of_local hK fun x _ => exists_lipschitz_chart h x

/-- The lower volume bound without a finiteness hypothesis. -/
theorem unitBallVolume_ge_of_isCompact {g : SmoothMetric n M} (h : HasRiemannianDistance g) {p : M}
    (hK : IsCompact (Metric.closedBall p 1)) {F : M → Coordinates n} {L : ℝ≥0} (hL : 0 < L)
    (hF : LipschitzOnWith L F (Metric.ball p 1)) {c : Coordinates n} {ρ : ℝ} (hρ : 0 < ρ)
    (hsub : Metric.ball c ρ ⊆ F '' Metric.ball p 1) :
    (ρ / L) ^ n * (volume (Metric.ball (0 : Coordinates n) 1)).toReal ≤ unitBallVolume n p := by
  refine unitBallVolume_ge hL hF hρ hsub ?_
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  exact ((measure_mono Metric.ball_subset_closedBall).trans_lt
    (hausdorff_lt_top_of_isCompact h hK)).ne

end Finite

section Local

variable {n : ℕ} {M : Type u} [MetricSpace M] [ChartedSpace (Coordinates n) M]
  [IsManifold (Model n) ∞ M]

/-- Points on a curve shorter than `R` stay in the ball of radius `R` around its start. -/
theorem mem_ball_of_gLength_lt {g : SmoothMetric n M} (h : HasRiemannianDistance g) {γ : ℝ → M}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) (Model n) 1 γ) {R : ℝ} (hl : gLength g γ 0 1 < ENNReal.ofReal R)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : γ t ∈ Metric.ball (γ 0) R := by
  have h1 : edist (γ 0) (γ t) < ENNReal.ofReal R :=
    ((edist_le_gLength h hγ.contMDiffOn ht.1).trans
      (lintegral_mono_set (Icc_subset_Icc_right ht.2))).trans_lt hl
  have hR : 0 < R := ENNReal.ofReal_pos.mp (bot_le.trans_lt hl)
  rw [edist_dist] at h1
  rw [Metric.mem_ball']
  exact (ENNReal.ofReal_lt_ofReal_iff hR).mp h1

/-- Local Lipschitz bound: only the derivative on the ball of radius `R` around `x` matters, for
points at distance less than `R` from `x`. -/
theorem dist_le_of_mfderiv_le_ball {g : SmoothMetric n M} (h : HasRiemannianDistance g)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {F : M → V} {L R : ℝ} (hL : 0 ≤ L)
    {x y : M} (hF : ContMDiffOn (Model n) 𝓘(ℝ, V) 1 F (Metric.ball x R))
    (hd : ∀ z ∈ Metric.ball x R, ∀ v : Coordinates n,
      @norm V _ (mfderiv (Model n) 𝓘(ℝ, V) F z v) ≤ L * gNorm g z v) (hxy : dist x y < R) :
    dist (F x) (F y) ≤ L * dist x y := by
  have main : ∀ r, dist x y < r → r ≤ R → dist (F x) (F y) ≤ L * r := by
    intro r hr hrR
    have hr0 : 0 < r := dist_nonneg.trans_lt hr
    have hr' : edist x y < ENNReal.ofReal r := by
      rw [edist_dist]
      exact (ENNReal.ofReal_lt_ofReal_iff hr0).mpr hr
    obtain ⟨γ, h0, h1, hγ, hl⟩ := exists_curve_of_edist_lt h hr'
    have hmem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Metric.ball x R := by
      intro t ht
      have := mem_ball_of_gLength_lt h hγ hl ht
      rw [h0] at this
      exact Metric.ball_subset_ball hrR this
    have hcomp : ContDiffOn ℝ 1 (F ∘ γ) (Icc 0 1) :=
      contMDiffOn_iff_contDiffOn.mp (hF.comp hγ.contMDiffOn hmem)
    have hder : ∀ t ∈ Icc (0 : ℝ) 1, ‖deriv (F ∘ γ) t‖ₑ ≤ ENNReal.ofReal L *
        ENNReal.ofReal (gNorm g (γ t) (mfderiv 𝓘(ℝ, ℝ) (Model n) γ t (1 : ℝ))) := by
      intro t ht
      have hFt : MDifferentiableAt (Model n) 𝓘(ℝ, V) F (γ t) :=
        (hF.contMDiffAt (Metric.isOpen_ball.mem_nhds (hmem t ht))).mdifferentiableAt one_ne_zero
      have e1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, V) (F ∘ γ) t =
          (mfderiv (Model n) 𝓘(ℝ, V) F (γ t)).comp (mfderiv 𝓘(ℝ, ℝ) (Model n) γ t) :=
        mfderiv_comp t hFt (hγ.mdifferentiable one_ne_zero t)
      have e2 : deriv (F ∘ γ) t =
          mfderiv (Model n) 𝓘(ℝ, V) F (γ t) (mfderiv 𝓘(ℝ, ℝ) (Model n) γ t (1 : ℝ)) := by
        rw [← fderiv_apply_one_eq_deriv, ← mfderiv_eq_fderiv, e1]
        rfl
      rw [← ENNReal.ofReal_mul hL, ← ofReal_norm, e2]
      exact ENNReal.ofReal_le_ofReal (hd (γ t) (hmem t ht) _)
    have h2 : edist (F y) (F x) ≤ ENNReal.ofReal (L * r) := by
      calc edist (F y) (F x) = ‖(F ∘ γ) 1 - (F ∘ γ) 0‖ₑ := by
            rw [edist_eq_enorm_sub, Function.comp_apply, Function.comp_apply, h0, h1]
        _ ≤ ∫⁻ t in Icc (0 : ℝ) 1, ‖deriv (F ∘ γ) t‖ₑ :=
            enorm_sub_le_lintegral_deriv_of_contDiffOn_Icc hcomp zero_le_one
        _ ≤ ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal L *
              ENNReal.ofReal (gNorm g (γ t) (mfderiv 𝓘(ℝ, ℝ) (Model n) γ t (1 : ℝ))) :=
            setLIntegral_mono' measurableSet_Icc hder
        _ = ENNReal.ofReal L * gLength g γ 0 1 :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal L * ENNReal.ofReal r := by gcongr
        _ = ENNReal.ofReal (L * r) := (ENNReal.ofReal_mul hL).symm
    rw [edist_dist] at h2
    rw [dist_comm]
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hL hr0.le)).mp h2
  refine le_mul_of_forall_gt hL fun r hr => ?_
  exact (main (min r R) (lt_min hr hxy) (min_le_right _ _)).trans
    (mul_le_mul_of_nonneg_left (min_le_left _ _) hL)

/-- Lower bound for distances from a function controlled only on the ball of radius `R`: either
the points are at distance at least `R` or the function sees their distance. -/
theorem min_le_dist_of_mfderiv_le_ball {g : SmoothMetric n M} (h : HasRiemannianDistance g)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {F : M → V} {L R : ℝ} (hL : 0 < L)
    {x y : M} (hF : ContMDiffOn (Model n) 𝓘(ℝ, V) 1 F (Metric.ball x R))
    (hd : ∀ z ∈ Metric.ball x R, ∀ v : Coordinates n,
      @norm V _ (mfderiv (Model n) 𝓘(ℝ, V) F z v) ≤ L * gNorm g z v) :
    min R (dist (F x) (F y) / L) ≤ dist x y := by
  by_cases hxy : dist x y < R
  · refine (min_le_right _ _).trans ?_
    rw [div_le_iff₀ hL, mul_comm]
    exact dist_le_of_mfderiv_le_ball h hL.le hF hd hxy
  · exact (min_le_left _ _).trans (not_lt.mp hxy)

/-- A function with derivative bounded on the ball of radius `3 r` is Lipschitz on the ball of
radius `r`. -/
theorem lipschitzOnWith_ball_of_mfderiv_le {g : SmoothMetric n M} (h : HasRiemannianDistance g)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {F : M → V} {L : ℝ≥0} {p : M} {r : ℝ}
    (hF : ContMDiffOn (Model n) 𝓘(ℝ, V) 1 F (Metric.ball p (3 * r)))
    (hd : ∀ z ∈ Metric.ball p (3 * r), ∀ v : Coordinates n,
      @norm V _ (mfderiv (Model n) 𝓘(ℝ, V) F z v) ≤ L * gNorm g z v) :
    LipschitzOnWith L F (Metric.ball p r) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  have hx' : dist x p < r := hx
  have hy' : dist y p < r := hy
  have hsub : Metric.ball x (2 * r) ⊆ Metric.ball p (3 * r) :=
    Metric.ball_subset_ball' (by linarith)
  exact dist_le_of_mfderiv_le_ball h L.coe_nonneg (hF.mono hsub) (fun z hz => hd z (hsub hz))
    ((dist_triangle_right x y p).trans_lt (by linarith))

/-- The volume bound with all hypotheses on the metric tensor. -/
theorem unitBallVolume_ge_of_mfderiv_le {g : SmoothMetric n M} (h : HasRiemannianDistance g) {p : M}
    (hK : IsCompact (Metric.closedBall p 1)) {F : M → Coordinates n} {L : ℝ} (hL : 0 < L)
    (hF : ContMDiffOn (Model n) (Model n) 1 F (Metric.ball p 3))
    (hd : ∀ z ∈ Metric.ball p 3, ∀ v : Coordinates n,
      @norm (Coordinates n) _ (mfderiv (Model n) (Model n) F z v) ≤ L * gNorm g z v)
    {c : Coordinates n} {ρ : ℝ} (hρ : 0 < ρ) (hsub : Metric.ball c ρ ⊆ F '' Metric.ball p 1) :
    (ρ / L) ^ n * (volume (Metric.ball (0 : Coordinates n) 1)).toReal ≤ unitBallVolume n p := by
  have hF' : ContMDiffOn (Model n) (Model n) 1 F (Metric.ball p (3 * 1)) := by rwa [mul_one]
  exact unitBallVolume_ge_of_isCompact h hK (L := ⟨L, hL.le⟩) hL
    (lipschitzOnWith_ball_of_mfderiv_le h hF' fun z hz v => hd z (by rwa [mul_one] at hz) v) hρ hsub

/-- Compact balls from finitely many scalar functions or one vector function with bounded
derivative and compact preimages of balls. -/
theorem properSpace_of_mfderiv_le {g : SmoothMetric n M} (h : HasRiemannianDistance g)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {F : M → V} {L : ℝ} (hL : 0 ≤ L)
    (hF : ContMDiff (Model n) 𝓘(ℝ, V) 1 F)
    (hd : ∀ (x : M) (v : Coordinates n),
      @norm V _ (mfderiv (Model n) 𝓘(ℝ, V) F x v) ≤ L * gNorm g x v)
    (hc : ∀ (c : V) (r : ℝ), IsCompact (F ⁻¹' Metric.closedBall c r)) : ProperSpace M :=
  properSpace_of_lipschitz (lipschitzWith_of_mfderiv_le h hL hF hd) hc

/-- The same for two real functions `a`, `b`, such as a radius and a logarithm. -/
theorem properSpace_of_two {g : SmoothMetric n M} (h : HasRiemannianDistance g)
    {a b : M → ℝ} {L : ℝ} (hL : 0 ≤ L) (ha : ContMDiff (Model n) 𝓘(ℝ, ℝ) 1 a)
    (hb : ContMDiff (Model n) 𝓘(ℝ, ℝ) 1 b)
    (hda : ∀ (x : M) (v : Coordinates n),
      @norm ℝ _ (mfderiv (Model n) 𝓘(ℝ, ℝ) a x v) ≤ L * gNorm g x v)
    (hdb : ∀ (x : M) (v : Coordinates n),
      @norm ℝ _ (mfderiv (Model n) 𝓘(ℝ, ℝ) b x v) ≤ L * gNorm g x v)
    (hc : ∀ r : ℝ, IsCompact {x | |a x| ≤ r ∧ |b x| ≤ r}) : ProperSpace M := by
  refine ⟨fun x r => ?_⟩
  refine (hc (max |a x| |b x| + L * r)).of_isClosed_subset Metric.isClosed_closedBall
    fun y hy => ?_
  have hy' : L * dist y x ≤ L * r := mul_le_mul_of_nonneg_left hy hL
  have h1 := (dist_le_of_mfderiv_le h hL ha hda y x).trans hy'
  have h2 := (dist_le_of_mfderiv_le h hL hb hdb y x).trans hy'
  rw [Real.dist_eq] at h1 h2
  have h3 := abs_sub_abs_le_abs_sub (a y) (a x)
  have h4 := abs_sub_abs_le_abs_sub (b y) (b x)
  have h5 := le_max_left |a x| |b x|
  have h6 := le_max_right |a x| |b x|
  exact ⟨by linarith, by linarith⟩

end Local

section Glue

variable {n : ℕ} {M : Type u} [MetricSpace M] [ChartedSpace (Coordinates n) M]
  [IsManifold (Model n) ∞ M]

theorem inner_self_nonneg' (g : SmoothMetric n M) (x : M) (v : Coordinates n) :
    0 ≤ g.inner x v v := by
  by_cases hv : v = 0
  · subst hv
    exact (map_zero (g.inner x (0 : Coordinates n))).ge
  · exact (g.pos x v hv).le

theorem gNorm_sq (g : SmoothMetric n M) (x : M) (v : Coordinates n) :
    gNorm g x v ^ 2 = g.inner x v v :=
  Real.sq_sqrt (inner_self_nonneg' g x v)

theorem gNorm_le_of_inner_le (g : SmoothMetric n M) (x : M) (v : Coordinates n) {C : ℝ}
    (hC : 0 ≤ C) (h : g.inner x v v ≤ C ^ 2) : gNorm g x v ≤ C :=
  Real.sqrt_le_iff.mpr ⟨hC, h⟩

theorem le_mul_gNorm_of_sq_le (g : SmoothMetric n M) (x : M) (v : Coordinates n) {a L : ℝ}
    (hL : 0 ≤ L) (h : a ^ 2 ≤ L ^ 2 * g.inner x v v) : a ≤ L * gNorm g x v := by
  refine le_of_sq_le_sq ?_ (mul_nonneg hL (gNorm_nonneg g x v))
  rwa [mul_pow, gNorm_sq]

/-- Small relative displacement from short curves joining `q` to `f q`. -/
theorem displacement_div_lt_of_curves {g : SmoothMetric n M} (h : HasRiemannianDistance g)
    (f : M ≃ᵢ M) {p : M} {r c C T : ℝ} (hr : 0 < r) (hT : 0 ≤ T) (hC : 0 ≤ C)
    (hcurve : ∀ q ∈ Metric.ball p r, ∃ γ : ℝ → M, γ 0 = q ∧ γ T = f q ∧
      ContMDiffOn 𝓘(ℝ, ℝ) (Model n) 1 γ (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, gNorm g (γ t) (mfderiv 𝓘(ℝ, ℝ) (Model n) γ t (1 : ℝ)) ≤ C)
    (hlt : C * T < c * r) : displacement f p r / r < c := by
  rw [div_lt_iff₀ hr]
  refine lt_of_le_of_lt (csSup_le ⟨_, p, Metric.mem_ball_self hr, rfl⟩ ?_) hlt
  rintro _ ⟨q, hq, rfl⟩
  obtain ⟨γ, h0, h1, hγ, hs⟩ := hcurve q hq
  have key := dist_le_of_speed_le h hγ hT hC hs
  rw [h0, h1, sub_zero, dist_comm] at key
  exact key

/-- Large relative displacement from a function separating `q` and `f q`, controlled only on the
ball of radius `R` around `q`. -/
theorem le_displacement_div_of_function {g : SmoothMetric n M} (h : HasRiemannianDistance g)
    (f : M ≃ᵢ M) {p q : M} {s δ L R : ℝ} (hs : 0 < s) (hL : 0 < L) (hq : q ∈ Metric.ball p s)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {F : M → V}
    (hF : ContMDiffOn (Model n) 𝓘(ℝ, V) 1 F (Metric.ball q R))
    (hd : ∀ z ∈ Metric.ball q R, ∀ v : Coordinates n,
      @norm V _ (mfderiv (Model n) 𝓘(ℝ, V) F z v) ≤ L * gNorm g z v)
    (hR : δ * s ≤ R) (hsep : δ * s * L ≤ dist (F q) (F (f q))) :
    δ ≤ displacement f p s / s := by
  have h1 : δ * s ≤ dist (f q) q := by
    rw [dist_comm]
    exact (le_min hR ((le_div_iff₀ hL).mpr hsep)).trans (min_le_dist_of_mfderiv_le_ball h hL hF hd)
  have hb : BddAbove ((fun q => dist (f q) q) '' Metric.ball p s) := by
    refine ⟨2 * s + dist (f p) p, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have h2 := dist_triangle4 (f z) (f p) p z
    have h3 : dist (f z) (f p) = dist z p := f.dist_eq z p
    have h4 : dist p z = dist z p := dist_comm p z
    have h5 : dist z p < s := hz
    show dist (f z) z ≤ _
    linarith
  rw [le_div_iff₀ hs]
  exact h1.trans (le_csSup hb ⟨q, hq, rfl⟩)

/-- A curve given with its derivative in coordinates of a single map: the distance bound from
`HasMFDerivAt`. -/
theorem dist_le_of_hasMFDerivAt {g : SmoothMetric n M} (h : HasRiemannianDistance g) {γ : ℝ → M}
    {a b C : ℝ} (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (Model n) 1 γ (Icc a b)) (hab : a ≤ b) (hC : 0 ≤ C)
    {γ' : ℝ → ℝ →L[ℝ] Coordinates n}
    (hd : ∀ t ∈ Icc a b, HasMFDerivAt 𝓘(ℝ, ℝ) (Model n) γ t (γ' t))
    (hs : ∀ t ∈ Icc a b, g.inner (γ t) (γ' t 1) (γ' t 1) ≤ C ^ 2) :
    dist (γ a) (γ b) ≤ C * (b - a) := by
  refine dist_le_of_speed_le h hγ hab hC fun t ht => ?_
  rw [(hd t ht).mfderiv]
  exact gNorm_le_of_inner_le g _ _ hC (hs t ht)

end Glue

/-! ### The metric space facts for an open set of coordinates -/

namespace OneChart

namespace ChartData

variable {n : ℕ} (D : ChartData n) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem gNorm_metric (x : Space.{u} D) (v : Coordinates n) :
    gNorm D.metric x v = Real.sqrt (D.G (D.coe x) v v) := rfl

theorem norm_mfderiv_comp_coe_le {F : Coordinates n → V} {L : ℝ} (hL : 0 ≤ L)
    (hF : ContDiffOn ℝ 1 F D.U) (x : Space.{u} D)
    (hd : ∀ v, ‖fderiv ℝ F (D.coe x) v‖ ^ 2 ≤ L ^ 2 * D.G (D.coe x) v v) (v : Coordinates n) :
    @norm V _ (mfderiv (Model n) 𝓘(ℝ, V) (fun y : Space.{u} D => F (D.coe y)) x v) ≤
      L * gNorm D.metric x v := by
  have hfd : HasFDerivAt F (fderiv ℝ F (D.coe x)) (D.coe x) :=
    ((hF.contDiffAt (D.isOpen.mem_nhds (D.coe_mem x))).differentiableAt one_ne_zero).hasFDerivAt
  rw [(D.hasMFDerivAt_comp_coe x hfd).mfderiv]
  exact le_mul_gNorm_of_sq_le D.metric x v hL (hd v)

theorem contMDiff_one_comp_coe {F : Coordinates n → V} (hF : ContDiffOn ℝ 1 F D.U) :
    ContMDiff (Model n) 𝓘(ℝ, V) 1 (fun y : Space.{u} D => F (D.coe y)) :=
  D.contMDiff_comp_coe (by simp) hF

/-- Item 1 in coordinates. -/
theorem dist_comp_coe_le {F : Coordinates n → V} {L : ℝ} (hL : 0 ≤ L)
    (hF : ContDiffOn ℝ 1 F D.U)
    (hd : ∀ x ∈ D.U, ∀ v, ‖fderiv ℝ F x v‖ ^ 2 ≤ L ^ 2 * D.G x v v) (x y : Space.{u} D) :
    dist (F (D.coe x)) (F (D.coe y)) ≤ L * dist x y :=
  dist_le_of_mfderiv_le D.hasRiemannianDistance hL (D.contMDiff_one_comp_coe hF)
    (fun z v => D.norm_mfderiv_comp_coe_le hL hF z (hd _ (D.coe_mem z)) v) x y

/-- Item 1 in coordinates, with the derivative bound only on a ball. -/
theorem min_le_dist_of_ball {F : Coordinates n → V} {L R : ℝ} (hL : 0 < L)
    (hF : ContDiffOn ℝ 1 F D.U) (x y : Space.{u} D)
    (hd : ∀ z ∈ Metric.ball x R, ∀ v,
      ‖fderiv ℝ F (D.coe z) v‖ ^ 2 ≤ L ^ 2 * D.G (D.coe z) v v) :
    min R (dist (F (D.coe x)) (F (D.coe y)) / L) ≤ dist x y :=
  min_le_dist_of_mfderiv_le_ball D.hasRiemannianDistance (F := fun y => F (D.coe y)) hL
    (D.contMDiff_one_comp_coe hF).contMDiffOn
    (fun z hz v => D.norm_mfderiv_comp_coe_le hL.le hF z (hd z hz) v)

/-- A curve of coordinates gives a curve in the manifold with the same derivative. -/
theorem exists_curve (x : Space.{u} D) {c : ℝ → Coordinates n} (hc : ContDiff ℝ 1 c) {s : Set ℝ}
    (hs : ∀ t ∈ s, c t ∈ D.U) :
    ∃ γ : ℝ → Space.{u} D, (∀ t ∈ s, D.coe (γ t) = c t) ∧
      ContMDiffOn 𝓘(ℝ, ℝ) (Model n) 1 γ s ∧
      ∀ t ∈ s, HasMFDerivAt 𝓘(ℝ, ℝ) (Model n) γ t (fderiv ℝ c t) := by
  have ht : ∀ t ∈ s, c t ∈ (extChartAt (Model n) x).target := fun t h => by
    rw [D.extChartAt_target]
    exact hs t h
  refine ⟨(extChartAt (Model n) x).symm ∘ c, fun t h => (extChartAt (Model n) x).right_inv (ht t h),
    (contMDiffOn_extChartAt_symm (n := 1) x).comp hc.contMDiff.contMDiffOn ht, fun t h => ?_⟩
  have h1 := (D.singleChart.hasMFDerivAt_symm x (ht t h)).comp t
    (hc.differentiable one_ne_zero t).hasFDerivAt.hasMFDerivAt
  exact h1.congr_mfderiv (ContinuousLinearMap.id_comp _)

/-- Item 2 in coordinates. -/
theorem dist_le_of_curve {x y : Space.{u} D} {c : ℝ → Coordinates n} {a b C : ℝ} (hab : a ≤ b)
    (hC : 0 ≤ C) (hc : ContDiff ℝ 1 c) (ha : c a = D.coe x) (hb : c b = D.coe y)
    (hU : ∀ t ∈ Icc a b, c t ∈ D.U)
    (hs : ∀ t ∈ Icc a b, D.G (c t) (deriv c t) (deriv c t) ≤ C ^ 2) :
    dist x y ≤ C * (b - a) := by
  obtain ⟨γ, hγ, h1, h2⟩ := D.exists_curve x hc hU
  have key := dist_le_of_hasMFDerivAt D.hasRiemannianDistance h1 hab hC h2 (by
    intro t ht
    have h3 := hs t ht
    rw [← hγ t ht] at h3
    exact h3)
  have hx : γ a = x := D.isOpenEmbedding_coe.injective ((hγ a (left_mem_Icc.mpr hab)).trans ha)
  have hy : γ b = y := D.isOpenEmbedding_coe.injective ((hγ b (right_mem_Icc.mpr hab)).trans hb)
  rwa [hx, hy] at key

theorem isCompact_preimage_coe {K : Set (Coordinates n)} (hK : IsCompact K) (hU : K ⊆ D.U) :
    IsCompact (D.coe ⁻¹' K : Set (Space.{u} D)) :=
  D.isOpenEmbedding_coe.isInducing.isCompact_preimage_iff (by rwa [D.range_coe]) |>.mpr hK

/-- Item 3 in coordinates: two functions with bounded derivative and compact sublevel sets. -/
theorem properSpace_of_two {a b : Coordinates n → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (ha : ContDiffOn ℝ 1 a D.U) (hb : ContDiffOn ℝ 1 b D.U)
    (hda : ∀ x ∈ D.U, ∀ v, (fderiv ℝ a x v) ^ 2 ≤ L ^ 2 * D.G x v v)
    (hdb : ∀ x ∈ D.U, ∀ v, (fderiv ℝ b x v) ^ 2 ≤ L ^ 2 * D.G x v v)
    (hc : ∀ r : ℝ, IsCompact {x | x ∈ D.U ∧ |a x| ≤ r ∧ |b x| ≤ r}) :
    ProperSpace (Space.{u} D) := by
  refine _root_.properSpace_of_two D.hasRiemannianDistance (a := fun x => a (D.coe x))
    (b := fun x => b (D.coe x)) hL (D.contMDiff_one_comp_coe ha) (D.contMDiff_one_comp_coe hb)
    (fun z v => D.norm_mfderiv_comp_coe_le hL ha z (fun v => ?_) v)
    (fun z v => D.norm_mfderiv_comp_coe_le hL hb z (fun v => ?_) v) fun r => ?_
  · rw [Real.norm_eq_abs, sq_abs]
    exact hda _ (D.coe_mem z) v
  · rw [Real.norm_eq_abs, sq_abs]
    exact hdb _ (D.coe_mem z) v
  · have h1 := D.isCompact_preimage_coe (hc r) fun x hx => hx.1
    have h2 : (D.coe ⁻¹' {x | x ∈ D.U ∧ |a x| ≤ r ∧ |b x| ≤ r} : Set (Space.{u} D)) =
        {x | |a (D.coe x)| ≤ r ∧ |b (D.coe x)| ≤ r} :=
      Set.ext fun x => ⟨fun hx => hx.2, fun hx => ⟨D.coe_mem x, hx⟩⟩
    rwa [h2] at h1

/-- Item 5 in coordinates. -/
theorem unitBallVolume_ge [ProperSpace (Space.{u} D)] (p : Space.{u} D)
    {F : Coordinates n → Coordinates n} {L : ℝ} (hL : 0 < L) (hF : ContDiffOn ℝ 1 F D.U)
    (hd : ∀ z ∈ Metric.ball p 3, ∀ v,
      ‖fderiv ℝ F (D.coe z) v‖ ^ 2 ≤ L ^ 2 * D.G (D.coe z) v v)
    {c : Coordinates n} {ρ : ℝ} (hρ : 0 < ρ)
    (hsub : ∀ y ∈ Metric.ball c ρ, ∃ x ∈ Metric.ball p 1, F (D.coe x) = y) :
    (ρ / L) ^ n * (volume (Metric.ball (0 : Coordinates n) 1)).toReal ≤ unitBallVolume n p :=
  unitBallVolume_ge_of_mfderiv_le D.hasRiemannianDistance (isCompact_closedBall p 1)
    (F := fun y => F (D.coe y)) hL (D.contMDiff_one_comp_coe hF).contMDiffOn
    (fun z hz v => D.norm_mfderiv_comp_coe_le hL.le hF z (hd z hz) v) hρ hsub

/-- Small relative displacement in coordinates. -/
theorem displacement_div_lt (f : Space.{u} D ≃ᵢ Space.{u} D) {p : Space.{u} D} {r e C T : ℝ}
    (hr : 0 < r) (hT : 0 ≤ T) (hC : 0 ≤ C)
    (hcurve : ∀ q ∈ Metric.ball p r, ∃ c : ℝ → Coordinates n, ContDiff ℝ 1 c ∧
      c 0 = D.coe q ∧ c T = D.coe (f q) ∧ ∀ t ∈ Icc 0 T, c t ∈ D.U ∧
        D.G (c t) (deriv c t) (deriv c t) ≤ C ^ 2)
    (hlt : C * T < e * r) : displacement f p r / r < e := by
  rw [div_lt_iff₀ hr]
  refine lt_of_le_of_lt (csSup_le ⟨_, p, Metric.mem_ball_self hr, rfl⟩ ?_) hlt
  rintro _ ⟨q, hq, rfl⟩
  obtain ⟨c, hc, h0, h1, hs⟩ := hcurve q hq
  have key := D.dist_le_of_curve hT hC hc h0 h1 (fun t ht => (hs t ht).1) fun t ht => (hs t ht).2
  rw [sub_zero, dist_comm] at key
  exact key

/-- Large relative displacement in coordinates. -/
theorem le_displacement_div (f : Space.{u} D ≃ᵢ Space.{u} D) {p q : Space.{u} D} {s δ L R : ℝ}
    (hs : 0 < s) (hL : 0 < L) (hq : q ∈ Metric.ball p s) {F : Coordinates n → V}
    (hF : ContDiffOn ℝ 1 F D.U)
    (hd : ∀ z ∈ Metric.ball q R, ∀ v,
      ‖fderiv ℝ F (D.coe z) v‖ ^ 2 ≤ L ^ 2 * D.G (D.coe z) v v)
    (hR : δ * s ≤ R) (hsep : δ * s * L ≤ dist (F (D.coe q)) (F (D.coe (f q)))) :
    δ ≤ displacement f p s / s :=
  le_displacement_div_of_function D.hasRiemannianDistance f hs hL hq (F := fun y => F (D.coe y))
    (D.contMDiff_one_comp_coe hF).contMDiffOn
    (fun z hz v => D.norm_mfderiv_comp_coe_le hL.le hF z (hd z hz) v) hR hsep

end ChartData

end OneChart

/-! ### Constant scaling and nonnegative Ricci curvature -/

namespace OneChart

variable {n : ℕ}

theorem coordinateDeriv_const_mul (c : ℝ) (i : Fin n) (f : Coordinates n → ℝ) (x : Coordinates n) :
    coordinateDeriv i (fun y => c * f y) x = c * coordinateDeriv i f x := by
  have h : fderiv ℝ (c • f) x = c • fderiv ℝ f x := congrFun (fderiv_const_smul_field c) x
  exact congrArg (fun T : Coordinates n →L[ℝ] ℝ => T (EuclideanSpace.single i 1)) h

theorem inv_const_smul_matrix {c : ℝ} (hc : c ≠ 0) (A : Matrix (Fin n) (Fin n) ℝ) :
    (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  by_cases h : IsUnit A.det
  · exact Matrix.inv_smul' A (Units.mk0 c hc) h
  · have h' : ¬ IsUnit (c • A).det := by
      rw [Matrix.det_smul, isUnit_iff_ne_zero, not_not]
      rw [isUnit_iff_ne_zero, not_not] at h
      rw [h, mul_zero]
    rw [Matrix.nonsing_inv_apply_not_isUnit _ h, Matrix.nonsing_inv_apply_not_isUnit _ h',
      smul_zero]

theorem christoffelM_const_smul {c : ℝ} (hc : c ≠ 0)
    (A : Coordinates n → Matrix (Fin n) (Fin n) ℝ) (x : Coordinates n) (k i j : Fin n) :
    christoffelM (fun y => c • A y) x k i j = christoffelM A x k i j := by
  unfold christoffelM
  refine congrArg _ (Finset.sum_congr rfl fun l _ => ?_)
  have e : ∀ m a b : Fin n, coordinateDeriv m (fun y => (c • A y) a b) x =
      c * coordinateDeriv m (fun y => A y a b) x := fun m a b =>
    coordinateDeriv_const_mul c m (fun y => A y a b) x
  have h : c⁻¹ * c = 1 := inv_mul_cancel₀ hc
  rw [inv_const_smul_matrix hc, e, e, e, Matrix.smul_apply, smul_eq_mul]
  generalize (A x)⁻¹ k l = I
  linear_combination (I * (coordinateDeriv i (fun y => A y j l) x +
    coordinateDeriv j (fun y => A y i l) x - coordinateDeriv l (fun y => A y i j) x)) * h

/-- The Ricci tensor does not change when the metric is multiplied by a constant. -/
theorem ricciM_const_smul {c : ℝ} (hc : c ≠ 0)
    (A : Coordinates n → Matrix (Fin n) (Fin n) ℝ) :
    ricciM (fun y => c • A y) = ricciM A := by
  have e : christoffelM (fun y => c • A y) = christoffelM A := by
    funext x k i j
    exact christoffelM_const_smul hc A x k i j
  funext x i j
  unfold ricciM
  rw [e]

theorem sum_matrixOf (G : Coordinates n → Coordinates n →L[ℝ] Coordinates n →L[ℝ] ℝ)
    (x v : Coordinates n) : ∑ i, ∑ j, matrixOf G x i j * v i * v j = G x v v := by
  have hv : v = ∑ i, v i • (EuclideanSpace.single i (1 : ℝ) : Coordinates n) := by
    have h := (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v
    simpa using h.symm
  have h2 : ∀ w : Coordinates n, G x w v = ∑ j, v j * G x w (EuclideanSpace.single j 1) := by
    intro w
    conv_lhs => rw [hv]
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul]
  have h3 : ∀ w : Coordinates n, G x v w = ∑ i, v i * G x (EuclideanSpace.single i 1) w := by
    intro w
    conv_lhs => rw [hv]
    rw [map_sum, sum_apply]
    exact Finset.sum_congr rfl fun j _ => by
      rw [map_smul, smul_apply, smul_eq_mul]
  rw [h3]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h2, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [matrixOf]; ring

namespace ChartData

variable (D : ChartData n)

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1000000 in
/-- The metric multiplied by a positive constant. -/
noncomputable def scale (c : ℝ) (hc : 0 < c) : ChartData n where
  U := D.U
  isOpen := D.isOpen
  conn := D.conn
  G := fun x => c • D.G x
  smooth := D.smooth.const_smul c
  symm := fun x hx v w => congrArg (fun t => c * t) (D.symm x hx v w)
  pos := fun x hx v hv => mul_pos hc (D.pos x hx v hv)

theorem scale_U (c : ℝ) (hc : 0 < c) : (D.scale c hc).U = D.U := rfl

theorem scale_G (c : ℝ) (hc : 0 < c) (x v w : Coordinates n) :
    (D.scale c hc).G x v w = c * D.G x v w := rfl

theorem nonneg {x : Coordinates n} (hx : x ∈ D.U) (v : Coordinates n) : 0 ≤ D.G x v v := by
  by_cases hv : v = 0
  · subst hv
    exact (map_zero (D.G x 0)).ge
  · exact (D.pos x hx v hv).le

/-- The Ricci hypothesis of the statement from nonnegative Ricci curvature. -/
theorem hasRicciLowerBound_of_nonneg (hn : 1 ≤ n)
    (hR : ∀ x ∈ D.U, ∀ v : Coordinates n, 0 ≤ ∑ i, ∑ j, ricciM (matrixOf D.G) x i j * v i * v j) :
    HasRicciLowerBound (metric.{u} D) (1 - (n : ℝ)) := by
  refine D.hasRicciLowerBound _ fun x hx v => le_trans ?_ (hR x hx v)
  rw [sum_matrixOf]
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (D.nonneg hx v)

/-- The same after multiplying the metric by a constant. -/
theorem hasRicciLowerBound_scale (hn : 1 ≤ n) (c : ℝ) (hc : 0 < c)
    (hR : ∀ x ∈ D.U, ∀ v : Coordinates n, 0 ≤ ∑ i, ∑ j, ricciM (matrixOf D.G) x i j * v i * v j) :
    HasRicciLowerBound (metric.{u} (D.scale c hc)) (1 - (n : ℝ)) := by
  refine (D.scale c hc).hasRicciLowerBound_of_nonneg hn fun x hx v => ?_
  have h : matrixOf (D.scale c hc).G = fun y => c • matrixOf D.G y := by
    funext y i j
    exact D.scale_G c hc y _ _
  rw [h, ricciM_const_smul hc.ne']
  exact hR x hx v

end ChartData

end OneChart

end

section
open OMA.S_arxiv_1808_02329

namespace FrameRicci

theorem sum3_rot {n : ℕ} (f : Fin n → Fin n → Fin n → ℝ) :
    ∑ i, ∑ j, ∑ m, f i j m = ∑ m, ∑ i, ∑ j, f i j m := by
  calc _ = ∑ i, ∑ m, ∑ j, f i j m := Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

theorem sum3_rev {n : ℕ} (f : Fin n → Fin n → Fin n → ℝ) :
    ∑ i, ∑ j, ∑ s, f i j s = ∑ s, ∑ j, ∑ i, f i j s := by
  rw [sum3_rot]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_comm

/-- An orthonormal frame gives the inverse metric. -/
theorem frame_mat {n : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (e : Fin n → Fin n → ℝ)
    (hon : ∀ a b, ∑ i, ∑ j, G i j * e a i * e b j = if a = b then 1 else 0) :
    (∀ i j, ∑ a, e a i * ∑ k, G j k * e a k = if i = j then 1 else 0) ∧
    (∀ i j, G⁻¹ i j = ∑ a, e a i * e a j) ∧
    (∀ i j, ∑ k, G i k * G⁻¹ k j = if i = j then 1 else 0) := by
  let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of e
  have h1 : A * (G * A.transpose) = 1 := by
    ext a b
    rw [Matrix.one_apply, ← hon a b, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    show e a i * (G i j * e b j) = _
    ring
  have h2 : G * (A.transpose * A) = 1 := by
    rw [← Matrix.mul_assoc]
    exact mul_eq_one_comm.mp h1
  have h3 : G⁻¹ = A.transpose * A := Matrix.inv_eq_right_inv h2
  refine ⟨fun i j => ?_, fun i j => ?_, fun i j => ?_⟩
  · have h4 := congrFun (congrFun h2 j) i
    rw [Matrix.one_apply, Matrix.mul_apply] at h4
    have h5 : (if i = j then (1 : ℝ) else 0) = if j = i then 1 else 0 := by
      simp only [eq_comm]
    rw [h5, ← h4]
    simp_rw [Matrix.mul_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => ?_
    show e a i * (G j k * e a k) = G j k * (e a k * e a i)
    ring
  · rw [h3, Matrix.mul_apply]
    rfl
  · rw [← h3] at h2
    have h4 := congrFun (congrFun h2 i) j
    rw [Matrix.one_apply, Matrix.mul_apply] at h4
    exact h4

/-- The Koszul formula in an orthonormal frame, pointwise algebra. -/
theorem koszul_alg {n : ℕ} (G Gi : Fin n → Fin n → ℝ) (dG : Fin n → Fin n → Fin n → ℝ)
    (e : Fin n → Fin n → ℝ) (de : Fin n → Fin n → Fin n → ℝ)
    (c Γ : Fin n → Fin n → Fin n → ℝ)
    (hGs : ∀ i j, G i j = G j i) (hdGs : ∀ m i j, dG m i j = dG m j i)
    (hinv : ∀ i j, ∑ k, G i k * Gi k j = if i = j then 1 else 0)
    (hon : ∀ a b, ∑ i, ∑ j, G i j * e a i * e b j = if a = b then 1 else 0)
    (hdual : ∀ i j, ∑ a, e a i * ∑ k, G j k * e a k = if i = j then 1 else 0)
    (hΓ : ∀ k i j, Γ k i j = (1 / 2) * ∑ l, Gi k l * (dG i j l + dG j i l - dG l i j))
    (hdon : ∀ m a b, ∑ i, ∑ j, (dG m i j * e a i * e b j + G i j * de a m i * e b j
      + G i j * e a i * de b m j) = 0)
    (hc : ∀ a b k, ∑ i, (e a i * de b i k - e b i * de a i k) = ∑ d, c a b d * e d k)
    (a b k : Fin n) :
    ∑ i, e a i * (de b i k + ∑ j, Γ k i j * e b j)
      = ∑ d, ((c a b d - c b d a + c d a b) / 2) * e d k := by
  have hL : ∀ l i j, ∑ k, G k l * Γ k i j = (dG i j l + dG j i l - dG l i j) / 2 := by
    intro l i j
    have h1 : ∑ k, G k l * Γ k i j
        = (1 / 2) * ∑ s, (∑ k, G l k * Gi k s) * (dG i j s + dG j i s - dG s i j) := by
      simp_rw [hΓ, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun k _ => ?_
      rw [hGs k l]; ring
    rw [h1]
    simp_rw [hinv, ite_mul, zero_mul, one_mul]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
    ring
  let v : Fin n → Fin n → Fin n → ℝ := fun a b k => ∑ i, e a i * (de b i k + ∑ j, Γ k i j * e b j)
  let P : Fin n → Fin n → Fin n → ℝ := fun a b d => ∑ i, ∑ j, G i j * v a b i * e d j
  let S : Fin n → Fin n → Fin n → ℝ := fun a b d =>
    ∑ m, ∑ i, ∑ j, G i j * de b m i * e d j * e a m
  let Q : Fin n → Fin n → Fin n → ℝ := fun a b d =>
    ∑ m, ∑ i, ∑ j, ((dG m i j + dG i m j - dG j m i) / 2) * e a m * e b i * e d j
  have hP : ∀ a b d, P a b d = S a b d + Q a b d := by
    intro a b d
    have h1 : P a b d = ∑ i, ∑ j, ∑ m, (G i j * de b m i * e d j * e a m
        + ∑ s, G i j * Γ i m s * e a m * e b s * e d j) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      show G i j * (∑ m, e a m * (de b m i + ∑ s, Γ i m s * e b s)) * e d j = _
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      have h2 : ∑ s, G i j * Γ i m s * e a m * e b s * e d j
          = G i j * e a m * e d j * ∑ s, Γ i m s * e b s := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ => by ring
      rw [h2]; ring
    rw [h1]
    simp_rw [Finset.sum_add_distrib]
    congr 1
    · exact sum3_rot _
    · rw [sum3_rot]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [sum3_rev]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun j _ => ?_
      rw [← hL j m s, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  have hA : ∀ a b d, P a b d + P a d b = 0 := by
    intro a b d
    have h0 : ∑ m, e a m * (∑ i, ∑ j, (dG m i j * e b i * e d j + G i j * de b m i * e d j
        + G i j * e b i * de d m j)) = 0 :=
      Finset.sum_eq_zero fun m _ => by rw [hdon, mul_zero]
    rw [hP, hP, ← h0]
    have hS : S a d b = ∑ m, ∑ i, ∑ j, G i j * e b i * de d m j * e a m := by
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hGs j i]; ring
    have hQ : Q a d b = ∑ m, ∑ i, ∑ j,
        ((dG m j i + dG j m i - dG i m j) / 2) * e a m * e d j * e b i :=
      Finset.sum_congr rfl fun m _ => Finset.sum_comm
    rw [hS, hQ]
    simp only [S, Q]
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => ?_
    rw [hdGs m j i]; ring
  have hB : ∀ a b d, P a b d - P b a d = c a b d := by
    intro a b d
    have hQ : Q b a d = Q a b d := by
      show ∑ m, ∑ i, ∑ j, _ = ∑ m, ∑ i, ∑ j, _
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => ?_
      rw [hdGs j i m]; ring
    have hS : S a b d - S b a d = ∑ s, c a b s * ∑ i, ∑ j, G i j * e s i * e d j := by
      have h1 : S a b d - S b a d
          = ∑ i, ∑ j, G i j * (∑ m, (e a m * de b m i - e b m * de a m i)) * e d j := by
        simp only [S]
        simp_rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Eq.trans ?_ (sum3_rot _).symm
        refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun i _ =>
          Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [h1]
      simp_rw [hc, Finset.mul_sum, Finset.sum_mul]
      rw [sum3_rot]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hP, hP, hQ]
    simp_rw [hon, mul_ite, mul_zero, mul_one] at hS
    rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)] at hS
    linarith
  have hK : ∀ d, P a b d = (c a b d - c b d a + c d a b) / 2 := by
    intro d
    rw [← hB a b d, ← hB b d a, ← hB d a b]
    linarith [hA a b d, hA b d a, hA d a b, hA b a d, hA d b a]
  show v a b k = _
  simp_rw [← hK]
  have h1 : ∑ d, P a b d * e d k = ∑ i, v a b i * ∑ d, e d k * ∑ j, G i j * e d j := by
    simp only [P]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun d _ =>
        Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [h1]
  simp_rw [hdual, mul_ite, mul_zero, mul_one]
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]

end FrameRicci

namespace FrameRicci

/-- Ricci identity, pointwise algebra; T is the covariant derivative of w. -/
theorem ric_alg {n : ℕ} (Γ : Fin n → Fin n → Fin n → ℝ) (dΓ : Fin n → Fin n → Fin n → Fin n → ℝ)
    (w : Fin n → ℝ) (dw : Fin n → Fin n → ℝ) (ddw : Fin n → Fin n → Fin n → ℝ)
    (T : Fin n → Fin n → ℝ) (dT : Fin n → Fin n → Fin n → ℝ)
    (hΓ : ∀ k i j, Γ k i j = Γ k j i) (hdΓ : ∀ m k i j, dΓ m k i j = dΓ m k j i)
    (hdd : ∀ m l k, ddw m l k = ddw l m k)
    (hT : ∀ k j, T k j = dw j k + ∑ i, Γ k j i * w i)
    (hdT : ∀ m k j, dT m k j = ddw m j k + ∑ i, (dΓ m k j i * w i + Γ k j i * dw m i))
    (j : Fin n) :
    ∑ i, (∑ k, (dΓ k k i j - dΓ j k i k + ∑ l, (Γ k k l * Γ l i j - Γ k j l * Γ l i k))) * w i
      = ∑ k, (dT k k j - dT j k k) + ∑ k, ∑ l, (Γ k k l * T l j - Γ l k j * T k l) := by
  have h0 : ∑ k, ∑ l, (Γ k k l * T l j - Γ l k j * T k l)
      = ∑ k, ∑ l, (Γ k k l * T l j - Γ k j l * T l k) := by
    simp_rw [Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [hΓ k l j]
  rw [h0, ← Finset.sum_add_distrib]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e1 : dT k k j = ddw k j k + ∑ i, dΓ k k j i * w i + ∑ i, Γ k j i * dw k i := by
    rw [hdT, Finset.sum_add_distrib]; ring
  have e2 : dT j k k = ddw j k k + ∑ i, dΓ j k k i * w i + ∑ i, Γ k k i * dw j i := by
    rw [hdT, Finset.sum_add_distrib]; ring
  have e3 : ∑ l, (Γ k k l * T l j - Γ k j l * T l k)
      = ∑ l, Γ k k l * dw j l - ∑ l, Γ k j l * dw k l
        + ∑ i, (∑ l, (Γ k k l * Γ l i j - Γ k j l * Γ l i k)) * w i := by
    have h1 : ∑ i, (∑ l, (Γ k k l * Γ l i j - Γ k j l * Γ l i k)) * w i
        = ∑ l, ∑ i, (Γ k k l * Γ l i j - Γ k j l * Γ l i k) * w i := by
      simp_rw [Finset.sum_mul]
      exact Finset.sum_comm
    rw [h1, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    have h2 : ∑ i, (Γ k k l * Γ l i j - Γ k j l * Γ l i k) * w i
        = Γ k k l * ∑ i, Γ l j i * w i - Γ k j l * ∑ i, Γ l k i * w i := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hΓ l i j, hΓ l i k]; ring
    rw [h2, hT, hT]; ring
  have e4 : ∑ i, (dΓ k k i j - dΓ j k i k + ∑ l, (Γ k k l * Γ l i j - Γ k j l * Γ l i k)) * w i
      = ∑ i, dΓ k k j i * w i - ∑ i, dΓ j k k i * w i
        + ∑ i, (∑ l, (Γ k k l * Γ l i j - Γ k j l * Γ l i k)) * w i := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hdΓ k k i j, hdΓ j k i k]; ring
  rw [e1, e2, e3, e4]
  linarith [hdd k j k]

/-- Trace of an endomorphism in a frame. -/
theorem trace_frame {n : ℕ} (e θ g A : Fin n → Fin n → ℝ)
    (h1 : ∀ k i, ∑ a, θ a k * e a i = if k = i then 1 else 0)
    (h2 : ∀ a d, ∑ k, θ a k * e d k = if a = d then 1 else 0)
    (hA : ∀ a k, ∑ i, e a i * A k i = ∑ d, g a d * e d k) :
    ∑ k, A k k = ∑ a, g a a := by
  have h3 : ∑ a, ∑ k, θ a k * ∑ i, e a i * A k i = ∑ k, A k k := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h4 : ∑ a, θ a k * ∑ i, e a i * A k i = ∑ i, (∑ a, θ a k * e a i) * A k i := by
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => by ring
    rw [h4]
    simp_rw [h1, ite_mul, zero_mul, one_mul]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
  rw [← h3]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h4 : ∑ k, θ a k * ∑ i, e a i * A k i = ∑ d, g a d * ∑ k, θ a k * e d k := by
    simp_rw [hA, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => by ring
  rw [h4]
  simp_rw [h2, mul_ite, mul_zero, mul_one]
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]

/-- Contraction of the Ricci identity with a frame, pointwise algebra. -/
theorem contract_alg {n : ℕ} (Γ : Fin n → Fin n → Fin n → ℝ) (e : Fin n → Fin n → ℝ)
    (de T g : Fin n → Fin n → Fin n → ℝ) (dT dg : Fin n → Fin n → Fin n → Fin n → ℝ)
    (hT : ∀ b k j, T b k j = de b j k + ∑ i, Γ k j i * e b i)
    (htr : ∀ b, ∑ k, T b k k = ∑ a, g a b a)
    (hdtr : ∀ b j, ∑ k, dT b j k k = ∑ a, dg j a b a)
    (htr2 : ∀ s b, ∑ k, ∑ l, T b k l * T s l k = ∑ a, ∑ d, g a s d * g d b a)
    (hK : ∀ a b k, ∑ i, e a i * T b k i = ∑ d, g a b d * e d k)
    (hdK : ∀ m s b k, ∑ j, (de s m j * T b k j + e s j * dT b m k j)
      = ∑ d, (dg m s b d * e d k + g s b d * de d m k))
    (s b : Fin n) :
    ∑ j, e s j * (∑ k, (dT b k k j - dT b j k k)
        + ∑ k, ∑ l, (Γ k k l * T b l j - Γ l k j * T b k l))
      = ∑ a, (∑ m, e a m * dg m s b a - ∑ m, e s m * dg m a b a)
        + ∑ a, ∑ d, (g s b d * g a d a - g a s d * g d b a) := by
  have p1 : ∑ j, e s j * ∑ k, dT b k k j = ∑ k, ∑ d, dg k s b d * e d k
      + ∑ k, ∑ d, g s b d * de d k k - ∑ k, ∑ j, de s k j * T b k j := by
    have h1 : ∑ k, ∑ j, (de s k j * T b k j + e s j * dT b k k j)
        = ∑ k, ∑ d, (dg k s b d * e d k + g s b d * de d k k) :=
      Finset.sum_congr rfl fun k _ => hdK k s b k
    simp_rw [Finset.sum_add_distrib] at h1
    have h2 : ∑ j, e s j * ∑ k, dT b k k j = ∑ k, ∑ j, e s j * dT b k k j := by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_comm
    linarith
  have p2 : ∑ j, e s j * ∑ k, dT b j k k = ∑ a, ∑ m, e s m * dg m a b a := by
    simp_rw [hdtr, Finset.mul_sum]
    exact Finset.sum_comm
  have p3 : ∑ j, e s j * ∑ k, ∑ l, Γ k k l * T b l j
      = ∑ k, ∑ l, Γ k k l * ∑ d, g s b d * e d l := by
    simp_rw [← hK, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by ring
  have p4 : ∑ j, e s j * ∑ k, ∑ l, Γ l k j * T b k l
      = ∑ k, ∑ l, T b k l * T s l k - ∑ k, ∑ l, de s k l * T b k l := by
    rw [← Finset.sum_sub_distrib]
    simp_rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hT s l k, mul_add, Finset.mul_sum]
    have : ∑ j, e s j * (Γ l k j * T b k l) = ∑ j, T b k l * (Γ l k j * e s j) :=
      Finset.sum_congr rfl fun j _ => by ring
    rw [this]; ring
  have p5 : ∑ a, ∑ d, g s b d * g a d a = ∑ k, ∑ d, g s b d * de d k k
      + ∑ k, ∑ l, Γ k k l * ∑ d, g s b d * e d l := by
    have h1 : ∑ a, ∑ d, g s b d * g a d a = ∑ d, g s b d * ∑ k, T d k k := by
      simp_rw [htr, Finset.mul_sum]
      exact Finset.sum_comm
    rw [h1]
    simp_rw [hT, Finset.sum_add_distrib, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
    congr 1
    · exact Finset.sum_comm
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by ring
  have p6 : ∑ a, ∑ m, e a m * dg m s b a = ∑ k, ∑ d, dg k s b d * e d k := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by ring
  have hl : ∑ j, e s j * (∑ k, (dT b k k j - dT b j k k)
        + ∑ k, ∑ l, (Γ k k l * T b l j - Γ l k j * T b k l))
      = ∑ j, e s j * ∑ k, dT b k k j - ∑ j, e s j * ∑ k, dT b j k k
        + ∑ j, e s j * ∑ k, ∑ l, Γ k k l * T b l j
        - ∑ j, e s j * ∑ k, ∑ l, Γ l k j * T b k l := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp_rw [Finset.sum_sub_distrib]
    ring
  rw [hl, p1, p2, p3, p4]
  simp_rw [Finset.sum_sub_distrib]
  rw [p5, p6, htr2]
  ring

end FrameRicci

namespace FrameRicci
open Bundle Manifold
open scoped ContDiff Topology

/-- The formula of `christoffel` for a matrix function. -/
noncomputable def chrF {n : ℕ} (G : Coordinates n → Matrix (Fin n) (Fin n) ℝ) (x : Coordinates n)
    (k i j : Fin n) : ℝ :=
  (1 / 2) * ∑ l, ((G x)⁻¹) k l *
    (coordinateDeriv i (fun y => G y j l) x + coordinateDeriv j (fun y => G y i l) x -
      coordinateDeriv l (fun y => G y i j) x)

/-- The formula of `ricciComponents` for a matrix function. -/
noncomputable def ricF {n : ℕ} (G : Coordinates n → Matrix (Fin n) (Fin n) ℝ) (x : Coordinates n)
    (i j : Fin n) : ℝ :=
  ∑ k, (coordinateDeriv k (fun y => chrF G y k i j) x -
    coordinateDeriv j (fun y => chrF G y k i k) x +
    ∑ l, (chrF G x k k l * chrF G x l i j - chrF G x k j l * chrF G x l i k))

theorem christoffel_eq_chrF {n : ℕ} {M : Type*} [MetricSpace M] [ChartedSpace (Coordinates n) M]
    [IsManifold (Model n) ∞ M] (g : SmoothMetric n M) (p : M) (x : Coordinates n)
    (k i j : Fin n) : christoffel g p x k i j = chrF (metricComponents g p) x k i j := rfl

theorem ricciComponents_eq_ricF {n : ℕ} {M : Type*} [MetricSpace M]
    [ChartedSpace (Coordinates n) M] [IsManifold (Model n) ∞ M] (g : SmoothMetric n M) (p : M)
    (x : Coordinates n) (i j : Fin n) :
    ricciComponents g p x i j = ricF (metricComponents g p) x i j := rfl

variable {n : ℕ} {x : Coordinates n}

theorem cd_congr {f h : Coordinates n → ℝ} (H : f =ᶠ[𝓝 x] h) (i : Fin n) :
    coordinateDeriv i f x = coordinateDeriv i h x := by
  unfold coordinateDeriv
  rw [H.fderiv_eq]

theorem chrF_congr {G H : Coordinates n → Matrix (Fin n) (Fin n) ℝ} (h : G =ᶠ[𝓝 x] H) :
    chrF G x = chrF H x := by
  funext k i j
  unfold chrF
  have h1 : ∀ m i j, coordinateDeriv m (fun y => G y i j) x
      = coordinateDeriv m (fun y => H y i j) x := fun m i j =>
    cd_congr (h.mono fun y hy => congrFun (congrFun hy i) j) m
  simp_rw [h1, h.self_of_nhds]

/-- Ricci only depends on the germ of the metric. -/
theorem ricF_congr {G H : Coordinates n → Matrix (Fin n) (Fin n) ℝ} (h : G =ᶠ[𝓝 x] H) :
    ricF G x = ricF H x := by
  have h2 : ∀ᶠ y in 𝓝 x, chrF G y = chrF H y := h.eventually_nhds.mono fun y hy => chrF_congr hy
  funext i j
  unfold ricF
  have h1 : ∀ m k i j, coordinateDeriv m (fun y => chrF G y k i j) x
      = coordinateDeriv m (fun y => chrF H y k i j) x := fun m k i j =>
    cd_congr (h2.mono fun y hy => congrFun (congrFun (congrFun hy k) i) j) m
  simp_rw [h1, chrF_congr h]

theorem cd_const (r : ℝ) (i : Fin n) : coordinateDeriv i (fun _ => r) x = 0 := by
  unfold coordinateDeriv
  rw [fderiv_fun_const]
  rfl

theorem cd_add {f h : Coordinates n → ℝ} (hf : DifferentiableAt ℝ f x)
    (hh : DifferentiableAt ℝ h x) (i : Fin n) :
    coordinateDeriv i (fun y => f y + h y) x = coordinateDeriv i f x + coordinateDeriv i h x := by
  unfold coordinateDeriv
  rw [fderiv_fun_add hf hh]
  rfl

theorem cd_mul {f h : Coordinates n → ℝ} (hf : DifferentiableAt ℝ f x)
    (hh : DifferentiableAt ℝ h x) (i : Fin n) :
    coordinateDeriv i (fun y => f y * h y) x
      = coordinateDeriv i f x * h x + f x * coordinateDeriv i h x := by
  unfold coordinateDeriv
  rw [fderiv_fun_mul hf hh]
  simp
  ring

theorem cd_sum {F : Fin n → Coordinates n → ℝ} (hF : ∀ s, DifferentiableAt ℝ (F s) x)
    (i : Fin n) :
    coordinateDeriv i (fun y => ∑ s, F s y) x = ∑ s, coordinateDeriv i (F s) x := by
  unfold coordinateDeriv
  rw [fderiv_fun_sum fun s _ => hF s, sum_apply]

theorem cd_sum_mul {F H : Fin n → Coordinates n → ℝ} (hF : ∀ s, DifferentiableAt ℝ (F s) x)
    (hH : ∀ s, DifferentiableAt ℝ (H s) x) (i : Fin n) :
    coordinateDeriv i (fun y => ∑ s, F s y * H s y) x
      = ∑ s, (coordinateDeriv i (F s) x * H s x + F s x * coordinateDeriv i (H s) x) := by
  rw [cd_sum fun s => (hF s).fun_mul (hH s)]
  exact Finset.sum_congr rfl fun s _ => cd_mul (hF s) (hH s) i

theorem fderiv_eq_sum_cd (f : Coordinates n → ℝ) (v : Coordinates n) :
    fderiv ℝ f x v = ∑ i, v i * coordinateDeriv i f x := by
  have h1 : v = ∑ i, v i • (EuclideanSpace.single i (1 : ℝ) : Coordinates n) := by
    have h2 := (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v
    simpa using h2.symm
  conv_lhs => rw [h1]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul]; rfl

theorem ev_diff {f : Coordinates n → ℝ} (hf : ContDiffAt ℝ 2 f x) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
  (hf.eventually (by simp)).mono fun _ h => h.differentiableAt (by simp)

theorem diff_cd {f : Coordinates n → ℝ} (hf : ContDiffAt ℝ 2 f x) (i : Fin n) :
    DifferentiableAt ℝ (fun y => coordinateDeriv i f y) x := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ f) x := hf.fderiv_right (by norm_num)
  exact (h1.differentiableAt (by simp)).clm_apply (differentiableAt_const _)

theorem cd_comm {f : Coordinates n → ℝ} (hf : ContDiffAt ℝ 2 f x) (i j : Fin n) :
    coordinateDeriv i (fun y => coordinateDeriv j f y) x
      = coordinateDeriv j (fun y => coordinateDeriv i f y) x := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ f) x := hf.fderiv_right (by norm_num)
  have h2 : ∀ i j : Fin n, coordinateDeriv i (fun y => coordinateDeriv j f y) x
      = fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    intro i j
    unfold coordinateDeriv
    rw [fderiv_clm_apply (h1.differentiableAt (by simp)) (differentiableAt_const _)]
    simp
  rw [h2, h2]
  exact hf.isSymmSndFDerivAt (by simp) _ _

end FrameRicci

namespace FrameRicci
open Bundle Manifold
open scoped ContDiff Topology

variable {n : ℕ} {x : Coordinates n}

/-- Connection coefficients of an orthonormal frame with structure functions c. -/
noncomputable def gam (c : Fin n → Fin n → Fin n → Coordinates n → ℝ) (a b d : Fin n)
    (y : Coordinates n) : ℝ :=
  (c a b d y - c b d a y + c d a b y) / 2

/-- Covariant derivative of the vector field W in coordinates. -/
noncomputable def covF (G : Coordinates n → Matrix (Fin n) (Fin n) ℝ)
    (W : Coordinates n → Coordinates n) (y : Coordinates n) (k j : Fin n) : ℝ :=
  coordinateDeriv j (fun z => W z k) y + ∑ i, chrF G y k j i * W y i

theorem frame_dual (G : Matrix (Fin n) (Fin n) ℝ) (e : Fin n → Fin n → ℝ)
    (hon : ∀ a b, ∑ i, ∑ j, G i j * e a i * e b j = if a = b then 1 else 0) :
    (∀ k i, ∑ a, (∑ j, G k j * e a j) * e a i = if k = i then 1 else 0) ∧
    (∀ a d, ∑ k, (∑ j, G k j * e a j) * e d k = if a = d then 1 else 0) := by
  refine ⟨fun k i => ?_, fun a d => ?_⟩
  · have h1 := (frame_mat G e hon).1 i k
    have h2 : (if k = i then (1 : ℝ) else 0) = if i = k then 1 else 0 := by simp only [eq_comm]
    rw [h2, ← h1]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  · have h2 : (if a = d then (1 : ℝ) else 0) = if d = a then 1 else 0 := by simp only [eq_comm]
    rw [h2, ← hon d a]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring

/-- Koszul formula: the covariant derivatives of an orthonormal frame in the frame. -/
theorem koszul_at {G : Coordinates n → Matrix (Fin n) (Fin n) ℝ} {y : Coordinates n}
    {E : Fin n → Coordinates n → Coordinates n} {c : Fin n → Fin n → Fin n → Coordinates n → ℝ}
    (hG : ∀ i j, DifferentiableAt ℝ (fun z => G z i j) y)
    (hE : ∀ a i, DifferentiableAt ℝ (fun z => E a z i) y)
    (hsym : ∀ᶠ z in 𝓝 y, ∀ i j, G z i j = G z j i)
    (hon : ∀ᶠ z in 𝓝 y, ∀ a b,
      ∑ i, ∑ j, G z i j * E a z i * E b z j = if a = b then 1 else 0)
    (hbr : ∀ a b k, ∑ i, (E a y i * coordinateDeriv i (fun z => E b z k) y
      - E b y i * coordinateDeriv i (fun z => E a z k) y) = ∑ d, c a b d y * E d y k)
    (a b k : Fin n) :
    ∑ i, E a y i * covF G (E b) y k i = ∑ d, gam c a b d y * E d y k := by
  obtain ⟨h1, -, h3⟩ := frame_mat (G y) (fun a i => E a y i) hon.self_of_nhds
  refine koszul_alg (G y) ((G y)⁻¹ : Matrix (Fin n) (Fin n) ℝ) (fun m i j => coordinateDeriv m (fun z => G z i j) y)
    (fun a i => E a y i) (fun b m k => coordinateDeriv m (fun z => E b z k) y)
    (fun a b d => c a b d y) (chrF G y) hsym.self_of_nhds
    (fun m i j => cd_congr (hsym.mono fun z h => h i j) m) h3 hon.self_of_nhds h1
    (fun k i j => rfl) ?_ hbr a b k
  intro m a b
  have h : coordinateDeriv m (fun z => ∑ i, ∑ j, G z i j * E a z i * E b z j) y = 0 := by
    rw [cd_congr (hon.mono fun z h => h a b) m]
    exact cd_const _ _
  rw [← h, cd_sum fun i => DifferentiableAt.fun_sum fun j _ =>
    ((hG i j).fun_mul (hE a i)).fun_mul (hE b j)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [cd_sum fun j => ((hG i j).fun_mul (hE a i)).fun_mul (hE b j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [cd_mul ((hG i j).fun_mul (hE a i)) (hE b j), cd_mul (hG i j) (hE a i)]
  ring

/-- Ricci curvature in an orthonormal frame, two-term form. -/
theorem ricF_frame' {G : Coordinates n → Matrix (Fin n) (Fin n) ℝ}
    {E : Fin n → Coordinates n → Coordinates n} {c : Fin n → Fin n → Fin n → Coordinates n → ℝ}
    (hG : ∀ i j, ContDiffAt ℝ 2 (fun y => G y i j) x)
    (hE : ∀ a i, ContDiffAt ℝ 2 (fun y => E a y i) x)
    (hc : ∀ a b d, DifferentiableAt ℝ (c a b d) x)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ i j, G y i j = G y j i)
    (hon : ∀ᶠ y in 𝓝 x, ∀ a b,
      ∑ i, ∑ j, G y i j * E a y i * E b y j = if a = b then 1 else 0)
    (hbr : ∀ᶠ y in 𝓝 x, ∀ a b k, ∑ i, (E a y i * coordinateDeriv i (fun z => E b z k) y
      - E b y i * coordinateDeriv i (fun z => E a z k) y) = ∑ d, c a b d y * E d y k)
    (s b : Fin n) :
    ∑ i, ∑ j, ricF G x i j * E b x i * E s x j
      = ∑ a, (fderiv ℝ (gam c s b a) x (E a x) - fderiv ℝ (gam c a b a) x (E s x))
        + ∑ a, ∑ d, (gam c s b d x * gam c a d a x - gam c a s d x * gam c d b a x) := by
  have hG' : ∀ᶠ y in 𝓝 x, ∀ i j, DifferentiableAt ℝ (fun z => G z i j) y :=
    Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => ev_diff (hG i j)
  have hE' : ∀ᶠ y in 𝓝 x, ∀ a i, DifferentiableAt ℝ (fun z => E a z i) y :=
    Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => ev_diff (hE i j)
  have hK : ∀ᶠ y in 𝓝 x, ∀ a b k,
      ∑ i, E a y i * covF G (E b) y k i = ∑ d, gam c a b d y * E d y k := by
    filter_upwards [hG', hE', hsym.eventually_nhds, hon.eventually_nhds, hbr]
      with y h1 h2 h3 h4 h5
    exact koszul_at h1 h2 h3 h4 h5
  have hGi : ∀ k l, DifferentiableAt ℝ (fun y => (G y)⁻¹ k l) x := by
    intro k l
    have h1 : DifferentiableAt ℝ (fun y => ∑ a, E a y k * E a y l) x :=
      DifferentiableAt.fun_sum fun a _ => (hE'.self_of_nhds a k).fun_mul (hE'.self_of_nhds a l)
    refine h1.congr_of_eventuallyEq (hon.mono fun y hy => ?_)
    exact (frame_mat (G y) (fun a i => E a y i) hy).2.1 k l
  have hΓd : ∀ k i j, DifferentiableAt ℝ (fun y => chrF G y k i j) x := by
    intro k i j
    unfold chrF
    exact (DifferentiableAt.fun_sum fun l _ => (hGi k l).fun_mul
      (((diff_cd (hG j l) i).fun_add (diff_cd (hG i l) j)).fun_sub (diff_cd (hG i j) l))).const_mul _
  have hEx := hE'.self_of_nhds
  have hTd : ∀ b k j, DifferentiableAt ℝ (fun y => covF G (E b) y k j) x := by
    intro b k j
    unfold covF
    exact (diff_cd (hE b k) j).fun_add
      (DifferentiableAt.fun_sum fun i _ => (hΓd k j i).fun_mul (hEx b i))
  have hgd : ∀ a b d, DifferentiableAt ℝ (gam c a b d) x := by
    intro a b d
    have h := (((hc a b d).fun_sub (hc b d a)).fun_add (hc d a b)).mul_const ((2 : ℝ)⁻¹)
    unfold gam
    simpa only [div_eq_mul_inv] using h
  have hchr : ∀ᶠ y in 𝓝 x, ∀ k i j, chrF G y k i j = chrF G y k j i := by
    filter_upwards [hsym.eventually_nhds] with y hy k i j
    unfold chrF
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [cd_congr (hy.mono fun z h => h i j) l]
    ring
  have htr : ∀ᶠ y in 𝓝 x, ∀ b, ∑ k, covF G (E b) y k k = ∑ a, gam c a b a y := by
    filter_upwards [hon, hK] with y h1 h2 b
    obtain ⟨h3, h4⟩ := frame_dual (G y) (fun a i => E a y i) h1
    exact trace_frame (fun a i => E a y i) _ (fun a d => gam c a b d y) (covF G (E b) y) h3 h4
      fun a k => h2 a b k
  have hric : ∀ j, ∑ i, ricF G x i j * E b x i
      = ∑ k, (coordinateDeriv k (fun y => covF G (E b) y k j) x
          - coordinateDeriv j (fun y => covF G (E b) y k k) x)
        + ∑ k, ∑ l, (chrF G x k k l * covF G (E b) x l j
          - chrF G x l k j * covF G (E b) x k l) := by
    intro j
    refine ric_alg (chrF G x) (fun m k i j => coordinateDeriv m (fun y => chrF G y k i j) x)
      (fun i => E b x i) (fun m k => coordinateDeriv m (fun z => E b z k) x)
      (fun m l k => coordinateDeriv m (fun y => coordinateDeriv l (fun z => E b z k) y) x)
      (covF G (E b) x) (fun m k j => coordinateDeriv m (fun y => covF G (E b) y k j) x)
      hchr.self_of_nhds (fun m k i j => cd_congr (hchr.mono fun y h => h k i j) m)
      (fun m l k => cd_comm (hE b k) m l) (fun k j => rfl) ?_ j
    intro m k j
    unfold covF
    rw [cd_add (diff_cd (hE b k) j)
      (DifferentiableAt.fun_sum fun i _ => (hΓd k j i).fun_mul (hEx b i)),
      cd_sum_mul (fun i => hΓd k j i) (fun i => hEx b i)]
  have hL : ∑ i, ∑ j, ricF G x i j * E b x i * E s x j
      = ∑ j, E s x j * ∑ i, ricF G x i j * E b x i := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  rw [hL]
  simp_rw [hric, fderiv_eq_sum_cd]
  refine contract_alg (chrF G x) (fun a i => E a x i)
    (fun b m k => coordinateDeriv m (fun z => E b z k) x) (fun b => covF G (E b) x)
    (fun a b d => gam c a b d x)
    (fun b m k j => coordinateDeriv m (fun y => covF G (E b) y k j) x)
    (fun m a b d => coordinateDeriv m (gam c a b d) x)
    (fun b k j => rfl) htr.self_of_nhds ?_ ?_ hK.self_of_nhds ?_ s b
  · intro b j
    rw [← cd_sum fun k => hTd b k k, ← cd_sum fun a => hgd a b a]
    exact cd_congr (htr.mono fun y h => h b) j
  · intro s b
    obtain ⟨h3, h4⟩ := frame_dual (G x) (fun a i => E a x i) hon.self_of_nhds
    refine trace_frame (fun a i => E a x i) _
      (fun a f => ∑ d, gam c a s d x * gam c d b f x)
      (fun k i => ∑ l, covF G (E b) x k l * covF G (E s) x l i) h3 h4 fun a k => ?_
    have h5 : ∑ i, E a x i * ∑ l, covF G (E b) x k l * covF G (E s) x l i
        = ∑ l, covF G (E b) x k l * ∑ i, E a x i * covF G (E s) x l i := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    have h6 : ∑ l, covF G (E b) x k l * ∑ d, gam c a s d x * E d x l
        = ∑ d, gam c a s d x * ∑ l, E d x l * covF G (E b) x k l := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    show ∑ i, E a x i * ∑ l, covF G (E b) x k l * covF G (E s) x l i = _
    rw [h5]
    simp_rw [hK.self_of_nhds]
    rw [h6]
    simp_rw [hK.self_of_nhds, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  · intro m s b k
    rw [← cd_sum_mul (fun i => hEx s i) (fun i => hTd b k i),
      ← cd_sum_mul (fun d => hgd s b d) (fun d => hEx d k)]
    exact cd_congr (hK.mono fun y h => h s b k) m

end FrameRicci

namespace FrameRicci
open Bundle Manifold
open scoped ContDiff Topology

variable {n : ℕ} {x : Coordinates n}

/-- Structure functions of a frame are antisymmetric in the first two indices. -/
theorem struct_anti {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} {e : Fin n → Fin n → ℝ}
    {de c : Fin n → Fin n → Fin n → ℝ}
    (hon : ∀ a b, ∑ i, ∑ j, G i j * e a i * e b j = if a = b then 1 else 0)
    (hbr : ∀ a b k, ∑ i, (e a i * de b i k - e b i * de a i k) = ∑ d, c a b d * e d k)
    (a b d : Fin n) : c a b d = - c b a d := by
  have h2 := (frame_dual G e hon).2
  have key : ∀ a b f, c a b f
      = ∑ k, (∑ j, G k j * e f j) * ∑ i, (e a i * de b i k - e b i * de a i k) := by
    intro a b f
    have h3 : ∑ k, (∑ j, G k j * e f j) * ∑ d, c a b d * e d k
        = ∑ d, c a b d * ∑ k, (∑ j, G k j * e f j) * e d k := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun k _ => by ring
    simp_rw [hbr]
    rw [h3]
    simp_rw [h2, mul_ite, mul_zero, mul_one]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
  rw [key a b d, key b a d, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mul_neg, ← Finset.sum_neg_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Ricci curvature in an orthonormal frame, with the structure functions explicit. -/
theorem ricF_frame_swap {G : Coordinates n → Matrix (Fin n) (Fin n) ℝ}
    {E : Fin n → Coordinates n → Coordinates n} {c : Fin n → Fin n → Fin n → Coordinates n → ℝ}
    (hG : ∀ i j, ContDiffAt ℝ 2 (fun y => G y i j) x)
    (hE : ∀ a i, ContDiffAt ℝ 2 (fun y => E a y i) x)
    (hc : ∀ a b d, DifferentiableAt ℝ (c a b d) x)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ i j, G y i j = G y j i)
    (hon : ∀ᶠ y in 𝓝 x, ∀ a b,
      ∑ i, ∑ j, G y i j * E a y i * E b y j = if a = b then 1 else 0)
    (hbr : ∀ᶠ y in 𝓝 x, ∀ a b k, ∑ i, (E a y i * coordinateDeriv i (fun z => E b z k) y
      - E b y i * coordinateDeriv i (fun z => E a z k) y) = ∑ d, c a b d y * E d y k)
    (b e : Fin n) :
    ∑ i, ∑ j, ricF G x i j * E e x i * E b x j
      = ∑ a, (fderiv ℝ (gam c b e a) x (E a x) - fderiv ℝ (gam c a e a) x (E b x))
        + ∑ a, ∑ d, (gam c b e d x * gam c a d a x - gam c a e d x * gam c b d a x
          - c a b d x * gam c d e a x) := by
  rw [ricF_frame' hG hE hc hsym hon hbr b e]
  have ha : ∀ a b d, c a b d x = - c b a d x := fun a b d =>
    struct_anti (G := G x) (e := fun a i => E a x i)
      (de := fun b i k => coordinateDeriv i (fun z => E b z k) x)
      (c := fun a b d => c a b d x) hon.self_of_nhds hbr.self_of_nhds a b d
  have h1 : ∀ a b d, c a b d x = gam c a b d x - gam c b a d x := by
    intro a b d
    unfold gam
    linarith [ha a b d, ha b d a, ha d a b]
  have h2 : ∀ a b d, gam c a b d x = - gam c a d b x := by
    intro a b d
    unfold gam
    linarith [ha a b d, ha b d a, ha d a b]
  congr 1
  simp_rw [Finset.sum_sub_distrib]
  have h3 : ∑ a, ∑ d, gam c a e d x * gam c b d a x
      = ∑ a, ∑ d, gam c b a d x * gam c d e a x := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => mul_comm _ _
  have h4 : ∑ a, ∑ d, c a b d x * gam c d e a x
      = ∑ a, ∑ d, gam c a b d x * gam c d e a x - ∑ a, ∑ d, gam c b a d x * gam c d e a x := by
    simp_rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => ?_
    rw [h1 a b d]; ring
  rw [h3, h4]
  ring

/-- Contraction: the coordinate Ricci form is symmetric. -/
theorem ricF_symm {G : Coordinates n → Matrix (Fin n) (Fin n) ℝ}
    (hG : ∀ i j, ContDiffAt ℝ 2 (fun y => G y i j) x)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ i j, G y i j = G y j i)
    (hGi : ∀ k l, DifferentiableAt ℝ (fun y => (G y)⁻¹ k l) x)
    (hinv : ∀ᶠ y in 𝓝 x, G y * (G y)⁻¹ = 1) (i j : Fin n) :
    ricF G x i j = ricF G x j i := by
  have hchr : ∀ᶠ y in 𝓝 x, ∀ k i j, chrF G y k i j = chrF G y k j i := by
    filter_upwards [hsym.eventually_nhds] with y hy k i j
    unfold chrF
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [cd_congr (hy.mono fun z h => h i j) l]
    ring
  have hGs : ∀ᶠ y in 𝓝 x, ∀ k l, (G y)⁻¹ k l = (G y)⁻¹ l k := by
    filter_upwards [hsym] with y hy k l
    have h1 : (G y).transpose = G y := by
      ext i j
      exact hy j i
    have h2 : ((G y)⁻¹).transpose = (G y)⁻¹ := by rw [Matrix.transpose_nonsing_inv, h1]
    exact congrFun (congrFun h2 l) k
  have htr : ∀ᶠ y in 𝓝 x, ∀ i, ∑ k, chrF G y k i k
      = (1 / 2) * ∑ k, ∑ l, (G y)⁻¹ k l * coordinateDeriv i (fun z => G z k l) y := by
    filter_upwards [hGs, hsym.eventually_nhds] with y h1 h2 i
    unfold chrF
    rw [← Finset.mul_sum]
    congr 1
    have h3 : ∑ k, ∑ l, (G y)⁻¹ k l * coordinateDeriv k (fun z => G z i l) y
        = ∑ k, ∑ l, (G y)⁻¹ k l * coordinateDeriv l (fun z => G z i k) y := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by rw [h1 l k]
    simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [h3]; ring
  -- derivative of the inverse
  have hdinv : ∀ m, (Matrix.of fun k l => coordinateDeriv m (fun y => (G y)⁻¹ k l) x)
      = -((G x)⁻¹ * (Matrix.of fun k l => coordinateDeriv m (fun y => G y k l) x) * (G x)⁻¹) := by
    intro m
    have hx := hinv.self_of_nhds
    have h1 : (Matrix.of fun k l => coordinateDeriv m (fun y => G y k l) x) * (G x)⁻¹
        + G x * (Matrix.of fun k l => coordinateDeriv m (fun y => (G y)⁻¹ k l) x) = 0 := by
      ext k l
      have h2 : coordinateDeriv m (fun y => ∑ s, G y k s * (G y)⁻¹ s l) x = 0 := by
        rw [cd_congr (h := fun _ => (1 : Matrix (Fin n) (Fin n) ℝ) k l) (hinv.mono fun y hy => by
          rw [← hy, Matrix.mul_apply]) m]
        exact cd_const _ _
      rw [cd_sum_mul (fun s => (hG k s).differentiableAt (by simp)) (fun s => hGi s l),
        Finset.sum_add_distrib] at h2
      rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
      exact h2
    have h3 : (G x)⁻¹ * G x = 1 := mul_eq_one_comm.mp hx
    have h4 := congrArg (fun A => (G x)⁻¹ * A) h1
    simp only [mul_add, ← mul_assoc, h3, one_mul, mul_zero] at h4
    exact eq_neg_of_add_eq_zero_right h4
  have hdtr : ∀ i m, coordinateDeriv m (fun y => ∑ k, chrF G y k i k) x
      = (1 / 2) * (-(((G x)⁻¹ * (Matrix.of fun k l => coordinateDeriv m (fun y => G y k l) x)
          * (G x)⁻¹) * (Matrix.of fun k l => coordinateDeriv i (fun y => G y k l) x)).trace
        + ∑ k, ∑ l, (G x)⁻¹ k l
          * coordinateDeriv m (fun y => coordinateDeriv i (fun z => G z k l) y) x) := by
    intro i m
    have hd1 : ∀ k l, DifferentiableAt ℝ
        (fun y => (G y)⁻¹ k l * coordinateDeriv i (fun z => G z k l) y) x := fun k l =>
      (hGi k l).fun_mul (diff_cd (hG k l) i)
    rw [cd_congr (htr.mono fun y h => h i) m, cd_mul (differentiableAt_const _)
      (DifferentiableAt.fun_sum fun k _ => DifferentiableAt.fun_sum fun l _ => hd1 k l),
      cd_const, zero_mul, zero_add]
    congr 1
    rw [cd_sum fun k => DifferentiableAt.fun_sum fun l _ => hd1 k l]
    simp_rw [cd_sum_mul (fun l => hGi _ l) (fun l => diff_cd (hG _ l) i),
      Finset.sum_add_distrib]
    congr 1
    rw [← Matrix.trace_neg, ← Matrix.neg_mul, ← hdinv m]
    unfold Matrix.trace
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    show _ = coordinateDeriv m (fun y => (G y)⁻¹ k l) x * coordinateDeriv i (fun y => G y l k) x
    rw [cd_congr (hsym.mono fun y h => h k l) i]
  have ht : ∀ A B C : Matrix (Fin n) (Fin n) ℝ, (C * A * C * B).trace = (C * B * C * A).trace := by
    intro A B C
    rw [mul_assoc (C * A) C B, Matrix.trace_mul_comm, ← mul_assoc]
  have h2 : coordinateDeriv j (fun y => ∑ k, chrF G y k i k) x
      = coordinateDeriv i (fun y => ∑ k, chrF G y k j k) x := by
    rw [hdtr, hdtr, ht]
    congr 2
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by
      rw [cd_comm (hG k l) j i]
  have hΓd : ∀ k i j, DifferentiableAt ℝ (fun y => chrF G y k i j) x := by
    intro k i j
    unfold chrF
    exact (DifferentiableAt.fun_sum fun l _ => (hGi k l).fun_mul
      (((diff_cd (hG j l) i).fun_add (diff_cd (hG i l) j)).fun_sub (diff_cd (hG i j) l))).const_mul _
  have hR : ∀ i j, ricF G x i j = ∑ k, coordinateDeriv k (fun y => chrF G y k i j) x
      - coordinateDeriv j (fun y => ∑ k, chrF G y k i k) x
      + (∑ k, ∑ l, chrF G x k k l * chrF G x l i j
        - ∑ k, ∑ l, chrF G x k j l * chrF G x l i k) := by
    intro i j
    rw [cd_sum fun k => hΓd k i k]
    unfold ricF
    simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have ha : ∑ k, coordinateDeriv k (fun y => chrF G y k i j) x
      = ∑ k, coordinateDeriv k (fun y => chrF G y k j i) x :=
    Finset.sum_congr rfl fun k _ => cd_congr (hchr.mono fun y h => h k i j) k
  have hb : ∑ k, ∑ l, chrF G x k k l * chrF G x l i j
      = ∑ k, ∑ l, chrF G x k k l * chrF G x l j i :=
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by
      rw [hchr.self_of_nhds l i j]
  have hc : ∑ k, ∑ l, chrF G x k j l * chrF G x l i k
      = ∑ k, ∑ l, chrF G x k i l * chrF G x l j k := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => mul_comm _ _
  rw [hR i j, hR j i, h2, ha, hb, hc]

/-- The orthonormal frame formula for the Ricci tensor. -/
theorem ricF_frame {G : Coordinates n → Matrix (Fin n) (Fin n) ℝ}
    {E : Fin n → Coordinates n → Coordinates n} {c : Fin n → Fin n → Fin n → Coordinates n → ℝ}
    (hG : ∀ i j, ContDiffAt ℝ 2 (fun y => G y i j) x)
    (hE : ∀ a i, ContDiffAt ℝ 2 (fun y => E a y i) x)
    (hc : ∀ a b d, DifferentiableAt ℝ (c a b d) x)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ i j, G y i j = G y j i)
    (hon : ∀ᶠ y in 𝓝 x, ∀ a b,
      ∑ i, ∑ j, G y i j * E a y i * E b y j = if a = b then 1 else 0)
    (hbr : ∀ᶠ y in 𝓝 x, ∀ a b k, ∑ i, (E a y i * coordinateDeriv i (fun z => E b z k) y
      - E b y i * coordinateDeriv i (fun z => E a z k) y) = ∑ d, c a b d y * E d y k)
    (b e : Fin n) :
    ∑ i, ∑ j, ricF G x i j * E b x i * E e x j
      = ∑ a, (fderiv ℝ (gam c b e a) x (E a x) - fderiv ℝ (gam c a e a) x (E b x))
        + ∑ a, ∑ d, (gam c b e d x * gam c a d a x - gam c a e d x * gam c b d a x
          - c a b d x * gam c d e a x) := by
  have hEx : ∀ a i, DifferentiableAt ℝ (fun y => E a y i) x := fun a i =>
    (hE a i).differentiableAt (by simp)
  have hGi : ∀ k l, DifferentiableAt ℝ (fun y => (G y)⁻¹ k l) x := by
    intro k l
    have h1 : DifferentiableAt ℝ (fun y => ∑ a, E a y k * E a y l) x :=
      DifferentiableAt.fun_sum fun a _ => (hEx a k).fun_mul (hEx a l)
    refine h1.congr_of_eventuallyEq (hon.mono fun y hy => ?_)
    exact (frame_mat (G y) (fun a i => E a y i) hy).2.1 k l
  have hinv : ∀ᶠ y in 𝓝 x, G y * (G y)⁻¹ = 1 := by
    filter_upwards [hon] with y hy
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    exact (frame_mat (G y) (fun a i => E a y i) hy).2.2 i j
  rw [← ricF_frame_swap hG hE hc hsym hon hbr b e, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [ricF_symm hG hsym hGi hinv j i]
  ring

end FrameRicci

namespace FrameRicci
open Bundle Manifold
open scoped ContDiff Topology

variable {n : ℕ} {x : Coordinates n}

/-- Structure functions through the dual frame. -/
theorem struct_eq {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} {e : Fin n → Fin n → ℝ}
    {de c : Fin n → Fin n → Fin n → ℝ}
    (hon : ∀ a b, ∑ i, ∑ j, G i j * e a i * e b j = if a = b then 1 else 0)
    (hbr : ∀ a b k, ∑ i, (e a i * de b i k - e b i * de a i k) = ∑ d, c a b d * e d k)
    (a b f : Fin n) : c a b f
      = ∑ k, (∑ j, G k j * e f j) * ∑ i, (e a i * de b i k - e b i * de a i k) := by
  have h2 := (frame_dual G e hon).2
  have h3 : ∑ k, (∑ j, G k j * e f j) * ∑ d, c a b d * e d k
      = ∑ d, c a b d * ∑ k, (∑ j, G k j * e f j) * e d k := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun k _ => by ring
  simp_rw [hbr]
  rw [h3]
  simp_rw [h2, mul_ite, mul_zero, mul_one]
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]

/-- Structure functions of a smooth frame are automatically differentiable. -/
theorem struct_diff {G : Coordinates n → Matrix (Fin n) (Fin n) ℝ}
    {E : Fin n → Coordinates n → Coordinates n} {c : Fin n → Fin n → Fin n → Coordinates n → ℝ}
    (hG : ∀ i j, ContDiffAt ℝ 2 (fun y => G y i j) x)
    (hE : ∀ a i, ContDiffAt ℝ 2 (fun y => E a y i) x)
    (hon : ∀ᶠ y in 𝓝 x, ∀ a b,
      ∑ i, ∑ j, G y i j * E a y i * E b y j = if a = b then 1 else 0)
    (hbr : ∀ᶠ y in 𝓝 x, ∀ a b k, ∑ i, (E a y i * coordinateDeriv i (fun z => E b z k) y
      - E b y i * coordinateDeriv i (fun z => E a z k) y) = ∑ d, c a b d y * E d y k)
    (a b d : Fin n) : DifferentiableAt ℝ (c a b d) x := by
  have hEx : ∀ a i, DifferentiableAt ℝ (fun y => E a y i) x := fun a i =>
    (hE a i).differentiableAt (by simp)
  have hGx : ∀ i j, DifferentiableAt ℝ (fun y => G y i j) x := fun a i =>
    (hG a i).differentiableAt (by simp)
  have h1 : DifferentiableAt ℝ (fun y => ∑ k, (∑ j, G y k j * E d y j)
      * ∑ i, (E a y i * coordinateDeriv i (fun z => E b z k) y
        - E b y i * coordinateDeriv i (fun z => E a z k) y)) x :=
    DifferentiableAt.fun_sum fun k _ =>
      (DifferentiableAt.fun_sum fun j _ => (hGx k j).fun_mul (hEx d j)).fun_mul
      (DifferentiableAt.fun_sum fun i _ =>
        ((hEx a i).fun_mul (diff_cd (hE b k) i)).fun_sub
          ((hEx b i).fun_mul (diff_cd (hE a k) i)))
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [hon, hbr] with y h2 h3
  exact struct_eq (G := G y) (e := fun a i => E a y i)
    (de := fun b i k => coordinateDeriv i (fun z => E b z k) y)
    (c := fun a b d => c a b d y) h2 h3 a b d

/-- The Ricci matrix in a frame, from the structure functions. -/
noncomputable def frameRic (c : Fin n → Fin n → Fin n → Coordinates n → ℝ)
    (E : Fin n → Coordinates n → Coordinates n) (b e : Fin n) (x : Coordinates n) : ℝ :=
  ∑ a, (fderiv ℝ (gam c b e a) x (E a x) - fderiv ℝ (gam c a e a) x (E b x))
    + ∑ a, ∑ d, (gam c b e d x * gam c a d a x - gam c a e d x * gam c b d a x
      - c a b d x * gam c d e a x)

/-- A quadratic form in a frame. -/
theorem quad_frame {n : ℕ} (A : Fin n → Fin n → ℝ) (e : Fin n → Fin n → ℝ) (t v : Fin n → ℝ)
    (hv : ∀ i, v i = ∑ b, t b * e b i) :
    ∑ i, ∑ j, A i j * v i * v j
      = ∑ b, ∑ c, (∑ i, ∑ j, A i j * e b i * e c j) * t b * t c := by
  have h1 : ∀ j, ∑ i, A i j * v i = ∑ b, t b * ∑ i, A i j * e b i := by
    intro j
    simp_rw [hv, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun k _ => by ring
  have h2 : ∑ i, ∑ j, A i j * v i * v j = ∑ b, ∑ j, t b * (∑ i, A i j * e b i) * v j := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, h1, Finset.sum_mul]
    exact Finset.sum_comm
  rw [h2]
  refine Finset.sum_congr rfl fun b _ => ?_
  have h3 : ∀ c, (∑ i, ∑ j, A i j * e b i * e c j) * t b * t c
      = ∑ j, t b * (∑ i, A i j * e b i) * (t c * e c j) := by
    intro c
    rw [Finset.sum_comm, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul]; ring
  simp_rw [h3]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hv j, Finset.mul_sum]

/-- Lower Ricci bound in coordinates from the frame matrix, in the shape of
`HasRicciLowerBound`. -/
theorem ricF_lower_of_frame {G : Coordinates n → Matrix (Fin n) (Fin n) ℝ}
    {E : Fin n → Coordinates n → Coordinates n} {c : Fin n → Fin n → Fin n → Coordinates n → ℝ}
    (hG : ∀ i j, ContDiffAt ℝ 2 (fun y => G y i j) x)
    (hE : ∀ a i, ContDiffAt ℝ 2 (fun y => E a y i) x)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ i j, G y i j = G y j i)
    (hon : ∀ᶠ y in 𝓝 x, ∀ a b,
      ∑ i, ∑ j, G y i j * E a y i * E b y j = if a = b then 1 else 0)
    (hbr : ∀ᶠ y in 𝓝 x, ∀ a b k, ∑ i, (E a y i * coordinateDeriv i (fun z => E b z k) y
      - E b y i * coordinateDeriv i (fun z => E a z k) y) = ∑ d, c a b d y * E d y k)
    {K : ℝ} (hK : ∀ t : Fin n → ℝ,
      K * ∑ b, t b ^ 2 ≤ ∑ b, ∑ e, frameRic c E b e x * t b * t e)
    (v : Fin n → ℝ) :
    K * (∑ i, ∑ j, G x i j * v i * v j) ≤ ∑ i, ∑ j, ricF G x i j * v i * v j := by
  have honx := hon.self_of_nhds
  have h1 := (frame_dual (G x) (fun a i => E a x i) honx).1
  have hv : ∀ i, v i = ∑ b, (∑ k, (∑ j, G x k j * E b x j) * v k) * E b x i := by
    intro i
    have aux : ∀ θ : Fin n → Fin n → ℝ, ∑ b, (∑ k, θ b k * v k) * E b x i
        = ∑ k, v k * ∑ b, θ b k * E b x i := by
      intro θ
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun k _ => by ring
    rw [aux fun b k => ∑ j, G x k j * E b x j]
    simp_rw [h1, mul_ite, mul_zero, mul_one]
    rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
  rw [quad_frame (G x) (fun a i => E a x i) _ v hv,
    quad_frame (ricF G x) (fun a i => E a x i) _ v hv]
  simp_rw [honx, ricF_frame hG hE (struct_diff hG hE hon hbr) hsym hon hbr]
  refine le_trans (le_of_eq ?_) (hK _)
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  simp_rw [ite_mul, zero_mul, one_mul]
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
  ring

/-- The frame matrix is unchanged under pull-back by a differentiable map. -/
theorem frameRic_pullback {c : Fin n → Fin n → Fin n → Coordinates n → ℝ}
    {E E' : Fin n → Coordinates n → Coordinates n} {F : Coordinates n → Coordinates n}
    (hF : DifferentiableAt ℝ F x) (hc : ∀ a b d, DifferentiableAt ℝ (c a b d) (F x))
    (hE : ∀ a, fderiv ℝ F x (E' a x) = E a (F x)) (b e : Fin n) :
    frameRic (fun a b d y => c a b d (F y)) E' b e x = frameRic c E b e (F x) := by
  have hgd : ∀ a b d, DifferentiableAt ℝ (gam c a b d) (F x) := by
    intro a b d
    have h := (((hc a b d).fun_sub (hc b d a)).fun_add (hc d a b)).mul_const ((2 : ℝ)⁻¹)
    unfold gam
    simpa only [div_eq_mul_inv] using h
  have h1 : ∀ a b d s, fderiv ℝ (gam (fun a b d y => c a b d (F y)) a b d) x (E' s x)
      = fderiv ℝ (gam c a b d) (F x) (E s (F x)) := by
    intro a b d s
    have h2 : gam (fun a b d y => c a b d (F y)) a b d = gam c a b d ∘ F := rfl
    rw [h2, fderiv_comp x (hgd a b d) hF, ← hE s]
    rfl
  unfold frameRic
  simp_rw [h1]
  rfl

end FrameRicci

namespace FrameRicci
open Bundle Manifold
open scoped ContDiff Topology

variable {n : ℕ} {x : Coordinates n}

theorem fderiv_comp_coord {W : Coordinates n → Coordinates n} (hW : DifferentiableAt ℝ W x)
    (v : Coordinates n) (k : Fin n) : (fderiv ℝ W x v) k = fderiv ℝ (fun z => W z k) x v := by
  have h1 : (fun z => W z k) = (EuclideanSpace.proj k : Coordinates n →L[ℝ] ℝ) ∘ W := rfl
  have h2 := ((EuclideanSpace.proj k : Coordinates n →L[ℝ] ℝ).hasFDerivAt.comp x
    hW.hasFDerivAt).fderiv
  rw [h1, h2]
  rfl

/-- Components of the Lie bracket, in the form used by the frame formula. -/
theorem lieBracket_coord {V W : Coordinates n → Coordinates n} (hV : DifferentiableAt ℝ V x)
    (hW : DifferentiableAt ℝ W x) (k : Fin n) :
    (VectorField.lieBracket ℝ V W x) k
      = ∑ i, (V x i * coordinateDeriv i (fun z => W z k) x
        - W x i * coordinateDeriv i (fun z => V z k) x) := by
  rw [Finset.sum_sub_distrib, ← fderiv_eq_sum_cd, ← fderiv_eq_sum_cd, ← fderiv_comp_coord hV,
    ← fderiv_comp_coord hW]
  rfl

theorem bracket_coord {E : Fin n → Coordinates n → Coordinates n}
    {c : Fin n → Fin n → Fin n → Coordinates n → ℝ} (hE : ∀ a, ContDiffAt ℝ 2 (E a) x)
    (hbr : ∀ᶠ y in 𝓝 x, ∀ a b,
      VectorField.lieBracket ℝ (E a) (E b) y = ∑ d, c a b d y • E d y) :
    ∀ᶠ y in 𝓝 x, ∀ a b k, ∑ i, (E a y i * coordinateDeriv i (fun z => E b z k) y
      - E b y i * coordinateDeriv i (fun z => E a z k) y) = ∑ d, c a b d y * E d y k := by
  have hE' : ∀ᶠ y in 𝓝 x, ∀ a, DifferentiableAt ℝ (E a) y :=
    Filter.eventually_all.mpr fun a =>
      ((hE a).eventually (by simp)).mono fun _ h => h.differentiableAt (by simp)
  filter_upwards [hE', hbr] with y h1 h2 a b k
  rw [← lieBracket_coord (h1 a) (h1 b) k, h2 a b]
  simp

/-- Lower Ricci bound from an orthonormal frame, vector field version. -/
theorem ricF_lower {G : Coordinates n → Matrix (Fin n) (Fin n) ℝ}
    {E : Fin n → Coordinates n → Coordinates n} {c : Fin n → Fin n → Fin n → Coordinates n → ℝ}
    (hG : ∀ i j, ContDiffAt ℝ 2 (fun y => G y i j) x) (hE : ∀ a, ContDiffAt ℝ 2 (E a) x)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ i j, G y i j = G y j i)
    (hon : ∀ᶠ y in 𝓝 x, ∀ a b,
      ∑ i, ∑ j, G y i j * E a y i * E b y j = if a = b then 1 else 0)
    (hbr : ∀ᶠ y in 𝓝 x, ∀ a b,
      VectorField.lieBracket ℝ (E a) (E b) y = ∑ d, c a b d y • E d y)
    {K : ℝ} (hK : ∀ t : Fin n → ℝ,
      K * ∑ b, t b ^ 2 ≤ ∑ b, ∑ e, frameRic c E b e x * t b * t e)
    (v : Fin n → ℝ) :
    K * (∑ i, ∑ j, G x i j * v i * v j) ≤ ∑ i, ∑ j, ricF G x i j * v i * v j :=
  ricF_lower_of_frame hG (fun a i => (contDiffAt_euclidean.mp (hE a)) i) hsym hon
    (bracket_coord hE hbr) hK v

end FrameRicci

namespace FrameRicci
open Bundle Manifold
open scoped ContDiff Topology

variable {n : ℕ} {x : Coordinates n}

/-- Pull-back of a metric in coordinates. -/
noncomputable def pullG (F : Coordinates n → Coordinates n)
    (H : Coordinates n → Matrix (Fin n) (Fin n) ℝ) (y : Coordinates n) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => ∑ k, ∑ l, H (F y) k l * coordinateDeriv i (fun z => F z k) y
    * coordinateDeriv j (fun z => F z l) y

theorem pull_alg {n : ℕ} (H D : Fin n → Fin n → ℝ) (a b : Fin n → ℝ) :
    ∑ i, ∑ j, (∑ k, ∑ l, H k l * D i k * D j l) * a i * b j
      = ∑ k, ∑ l, H k l * (∑ i, a i * D i k) * (∑ j, b j * D j l) := by
  have h1 : ∀ k l, H k l * (∑ i, a i * D i k) * (∑ j, b j * D j l)
      = ∑ i, ∑ j, H k l * D i k * D j l * a i * b j := by
    intro k l
    rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp_rw [h1]
  rw [sum3_rot]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum3_rot]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp_rw [Finset.sum_mul]

theorem ev_invertible {F : Coordinates n → Coordinates n} (hF : ContDiffAt ℝ 3 F x)
    (hFi : (fderiv ℝ F x).IsInvertible) : ∀ᶠ y in 𝓝 x, (fderiv ℝ F y).IsInvertible := by
  obtain ⟨e, he⟩ := hFi
  have h1 : ContDiffAt ℝ 2 (fderiv ℝ F) x := hF.fderiv_right (by norm_num)
  have h2 := e.nhds
  rw [he] at h2
  filter_upwards [h1.continuousAt.preimage_mem_nhds h2] with y hy
  exact hy

/-- Lower Ricci bound for the pull-back of a metric by a local diffeomorphism, from an
orthonormal frame of the target metric. -/
theorem ricF_lower_pullback {H : Coordinates n → Matrix (Fin n) (Fin n) ℝ}
    {F : Coordinates n → Coordinates n}
    {E : Fin n → Coordinates n → Coordinates n} {c : Fin n → Fin n → Fin n → Coordinates n → ℝ}
    (hF : ContDiffAt ℝ 3 F x) (hFi : (fderiv ℝ F x).IsInvertible)
    (hH : ∀ i j, ContDiffAt ℝ 2 (fun y => H y i j) (F x)) (hE : ∀ a, ContDiffAt ℝ 2 (E a) (F x))
    (hsym : ∀ᶠ y in 𝓝 (F x), ∀ i j, H y i j = H y j i)
    (hon : ∀ᶠ y in 𝓝 (F x), ∀ a b,
      ∑ i, ∑ j, H y i j * E a y i * E b y j = if a = b then 1 else 0)
    (hbr : ∀ᶠ y in 𝓝 (F x), ∀ a b,
      VectorField.lieBracket ℝ (E a) (E b) y = ∑ d, c a b d y • E d y)
    {K : ℝ} (hK : ∀ t : Fin n → ℝ,
      K * ∑ b, t b ^ 2 ≤ ∑ b, ∑ e, frameRic c E b e (F x) * t b * t e)
    (v : Fin n → ℝ) :
    K * (∑ i, ∑ j, pullG F H x i j * v i * v j) ≤ ∑ i, ∑ j, ricF (pullG F H) x i j * v i * v j := by
  have hF2 : ContDiffAt ℝ 2 F x := hF.of_le (by norm_num)
  have hdF : ContDiffAt ℝ 2 (fderiv ℝ F) x := hF.fderiv_right (by norm_num)
  have hFc : ∀ k, ContDiffAt ℝ 3 (fun z => F z k) x := contDiffAt_euclidean.mp hF
  have hcd : ∀ i k, ContDiffAt ℝ 2 (fun y => coordinateDeriv i (fun z => F z k) y) x := by
    intro i k
    have h1 : ContDiffAt ℝ 2 (fderiv ℝ (fun z => F z k)) x := (hFc k).fderiv_right (by norm_num)
    exact h1.clm_apply contDiffAt_const
  have hinv := ev_invertible hF hFi
  have happ : ∀ᶠ y in 𝓝 x, ∀ a, fderiv ℝ F y (VectorField.pullback ℝ F (E a) y) = E a (F y) := by
    filter_upwards [hinv] with y hy a
    exact (hy.inverse_apply_eq.mp rfl).symm
  have hFd : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ F y :=
    (hF2.eventually (by simp)).mono fun _ h => h.differentiableAt (by simp)
  have hE' : ∀ a, ContDiffAt ℝ 2 (VectorField.pullback ℝ F (E a)) x := by
    intro a
    have h1 : ContDiffAt ℝ 2 (fun y => (fderiv ℝ F y).inverse) x :=
      hFi.contDiffAt_map_inverse.comp x hdF
    exact h1.clm_apply ((hE a).comp x hF2)
  have hct := hF.continuousAt
  have hon' : ∀ᶠ y in 𝓝 x, ∀ a b, ∑ i, ∑ j, pullG F H y i j
      * VectorField.pullback ℝ F (E a) y i * VectorField.pullback ℝ F (E b) y j
        = if a = b then 1 else 0 := by
    filter_upwards [hct.eventually hon, happ, hFd] with y h1 h2 h3 a b
    rw [← h1 a b]
    have h4 : ∀ a k, E a (F y) k = ∑ i, VectorField.pullback ℝ F (E a) y i
        * coordinateDeriv i (fun z => F z k) y := by
      intro a k
      rw [← h2 a, fderiv_comp_coord h3, fderiv_eq_sum_cd]
    simp_rw [h4]
    exact pull_alg (H (F y)) (fun i k => coordinateDeriv i (fun z => F z k) y) _ _
  have hbr' : ∀ᶠ y in 𝓝 x, ∀ a b,
      VectorField.lieBracket ℝ (VectorField.pullback ℝ F (E a)) (VectorField.pullback ℝ F (E b)) y
        = ∑ d, c a b d (F y) • VectorField.pullback ℝ F (E d) y := by
    have h0 : ∀ᶠ z in 𝓝 (F x), ∀ a, DifferentiableAt ℝ (E a) z :=
      Filter.eventually_all.mpr fun a =>
        ((hE a).eventually (by simp)).mono fun _ h => h.differentiableAt (by simp)
    filter_upwards [hct.eventually hbr, hct.eventually h0, hF2.eventually (by simp)]
      with y h1 h2 h3 a b
    rw [← VectorField.pullback_lieBracket (n := 2) (by simp) h3 (h2 a) (h2 b)]
    show (fderiv ℝ F y).inverse _ = _
    rw [h1 a b, map_sum]
    exact Finset.sum_congr rfl fun d _ => by rw [map_smul]; rfl
  have hc : ∀ a b d, DifferentiableAt ℝ (c a b d) (F x) :=
    struct_diff hH (fun a i => (contDiffAt_euclidean.mp (hE a)) i) hon (bracket_coord hE hbr)
  refine ricF_lower (c := fun a b d y => c a b d (F y)) ?_ hE' ?_ hon' hbr' (fun t => ?_) v
  · intro i j
    unfold pullG
    exact ContDiffAt.sum fun k _ => ContDiffAt.sum fun l _ =>
      (((hH k l).comp x hF2).mul (hcd i k)).mul (hcd j l)
  · filter_upwards [hct.eventually hsym] with y hy i j
    unfold pullG
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [hy l k]; ring
  · simp_rw [frameRic_pullback (hF2.differentiableAt (by simp)) hc happ.self_of_nhds]
    exact hK t

/-- The orthonormal frame formula, short form: no hypothesis on the structure functions. -/
theorem ricF_eq_frameRic {G : Coordinates n → Matrix (Fin n) (Fin n) ℝ}
    {E : Fin n → Coordinates n → Coordinates n} {c : Fin n → Fin n → Fin n → Coordinates n → ℝ}
    (hG : ∀ i j, ContDiffAt ℝ 2 (fun y => G y i j) x) (hE : ∀ a, ContDiffAt ℝ 2 (E a) x)
    (hsym : ∀ᶠ y in 𝓝 x, ∀ i j, G y i j = G y j i)
    (hon : ∀ᶠ y in 𝓝 x, ∀ a b,
      ∑ i, ∑ j, G y i j * E a y i * E b y j = if a = b then 1 else 0)
    (hbr : ∀ᶠ y in 𝓝 x, ∀ a b,
      VectorField.lieBracket ℝ (E a) (E b) y = ∑ d, c a b d y • E d y) (b e : Fin n) :
    ∑ i, ∑ j, ricF G x i j * E b x i * E e x j = frameRic c E b e x :=
  have hE' : ∀ a i, ContDiffAt ℝ 2 (fun y => E a y i) x :=
    fun a i => (contDiffAt_euclidean.mp (hE a)) i
  ricF_frame hG hE' (struct_diff hG hE' hon (bracket_coord hE hbr)) hsym hon
    (bracket_coord hE hbr) b e

/-- The bound for the metric components of the manifold itself, from the local model. -/
theorem ricciComponents_lower {M : Type*} [MetricSpace M] [ChartedSpace (Coordinates n) M]
    [IsManifold (Model n) ∞ M] (g : SmoothMetric n M) (p : M) (x : Coordinates n)
    {G : Coordinates n → Matrix (Fin n) (Fin n) ℝ} (hG : metricComponents g p =ᶠ[𝓝 x] G) {K : ℝ}
    (h : ∀ v : Fin n → ℝ, K * (∑ i, ∑ j, G x i j * v i * v j)
      ≤ ∑ i, ∑ j, ricF G x i j * v i * v j) (v : Fin n → ℝ) :
    K * (∑ i, ∑ j, metricComponents g p x i j * v i * v j)
      ≤ ∑ i, ∑ j, ricciComponents g p x i j * v i * v j := by
  simp_rw [ricciComponents_eq_ricF, ricF_congr hG, hG.self_of_nhds]
  exact h v

end FrameRicci


end

section
open OMA.S_arxiv_1808_02329

namespace Frame8
open scoped Topology

/-- The four kinds of indices: radial, z-sphere, b-sphere, b-radial. -/
inductive Kd
  | o | v | w | l

def knd : Fin 8 → Kd := ![.o, .v, .v, .v, .w, .w, .w, .l]
def idx : Fin 8 → Fin 3 := ![0, 0, 1, 2, 0, 1, 2, 0]
def iv : Fin 3 → Fin 8 := ![1, 2, 3]
def iw : Fin 3 → Fin 8 := ![4, 5, 6]

def epsz : Fin 3 → Fin 3 → Fin 3 → ℤ :=
  ![![![0, 0, 0], ![0, 0, 1], ![0, -1, 0]], ![![0, 0, -1], ![0, 0, 0], ![1, 0, 0]],
    ![![0, 1, 0], ![-1, 0, 0], ![0, 0, 0]]]

/-- The Levi-Civita symbol. -/
def eps (i j k : Fin 3) : ℝ := (epsz i j k : ℝ)

/-- The integer matrices of the eight linear fields
z, z i, z j, z k, i b, j b, k b, b. -/
def Mz : Fin 8 → Fin 8 → Fin 8 → ℤ :=
  ![![![1,0,0,0,0,0,0,0], ![0,1,0,0,0,0,0,0], ![0,0,1,0,0,0,0,0], ![0,0,0,1,0,0,0,0],
      ![0,0,0,0,0,0,0,0], ![0,0,0,0,0,0,0,0], ![0,0,0,0,0,0,0,0], ![0,0,0,0,0,0,0,0]],
    ![![0,-1,0,0,0,0,0,0], ![1,0,0,0,0,0,0,0], ![0,0,0,1,0,0,0,0], ![0,0,-1,0,0,0,0,0],
      ![0,0,0,0,0,0,0,0], ![0,0,0,0,0,0,0,0], ![0,0,0,0,0,0,0,0], ![0,0,0,0,0,0,0,0]],
    ![![0,0,-1,0,0,0,0,0], ![0,0,0,-1,0,0,0,0], ![1,0,0,0,0,0,0,0], ![0,1,0,0,0,0,0,0],
      ![0,0,0,0,0,0,0,0], ![0,0,0,0,0,0,0,0], ![0,0,0,0,0,0,0,0], ![0,0,0,0,0,0,0,0]],
    ![![0,0,0,-1,0,0,0,0], ![0,0,1,0,0,0,0,0], ![0,-1,0,0,0,0,0,0], ![1,0,0,0,0,0,0,0],
      ![0,0,0,0,0,0,0,0], ![0,0,0,0,0,0,0,0], ![0,0,0,0,0,0,0,0], ![0,0,0,0,0,0,0,0]],
    ![![0,0,0,0,0,0,0,0], ![0,0,0,0,0,0,0,0], ![0,0,0,0,0,0,0,0], ![0,0,0,0,0,0,0,0],
      ![0,0,0,0,0,-1,0,0], ![0,0,0,0,1,0,0,0], ![0,0,0,0,0,0,0,-1], ![0,0,0,0,0,0,1,0]],
    ![![0,0,0,0,0,0,0,0], ![0,0,0,0,0,0,0,0], ![0,0,0,0,0,0,0,0], ![0,0,0,0,0,0,0,0],
      ![0,0,0,0,0,0,-1,0], ![0,0,0,0,0,0,0,1], ![0,0,0,0,1,0,0,0], ![0,0,0,0,0,-1,0,0]],
    ![![0,0,0,0,0,0,0,0], ![0,0,0,0,0,0,0,0], ![0,0,0,0,0,0,0,0], ![0,0,0,0,0,0,0,0],
      ![0,0,0,0,0,0,0,-1], ![0,0,0,0,0,0,-1,0], ![0,0,0,0,0,1,0,0], ![0,0,0,0,1,0,0,0]],
    ![![0,0,0,0,0,0,0,0], ![0,0,0,0,0,0,0,0], ![0,0,0,0,0,0,0,0], ![0,0,0,0,0,0,0,0],
      ![0,0,0,0,1,0,0,0], ![0,0,0,0,0,1,0,0], ![0,0,0,0,0,0,1,0], ![0,0,0,0,0,0,0,1]]]

def qT : Kd → Kd → Kd → Fin 3 → Fin 3 → Fin 3 → ℤ
  | .v, .v, .v, i, j, k => 2 * epsz i j k
  | .w, .w, .w, i, j, k => -2 * epsz i j k
  | _, _, _, _, _, _ => 0

/-- Structure constants of the linear fields. -/
def qz (d e f : Fin 8) : ℤ := qT (knd d) (knd e) (knd f) (idx d) (idx e) (idx f)

theorem comm_dec : ∀ d e i j : Fin 8,
    ∑ k, (Mz e i k * Mz d k j - Mz d i k * Mz e k j) = ∑ f, qz d e f * Mz f i j := by
  decide +kernel

theorem orth_dec : ∀ d e j k : Fin 8,
    ∑ i, (Mz d i j * Mz e i k + Mz d i k * Mz e i j)
      = if d = e ∧ j = k ∧ ((d.val < 4 ∧ j.val < 4) ∨ (4 ≤ d.val ∧ 4 ≤ j.val)) then 2 else 0 := by
  decide +kernel

/-- The eight linear fields. -/
noncomputable def B (d : Fin 8) : Coordinates 8 →L[ℝ] Coordinates 8 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 (fun i => ∑ j, (Mz d i j : ℝ) * x j)
      map_add' := by
        intro x y; ext i
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro c x; ext i
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring }

theorem B_apply (d : Fin 8) (x : Coordinates 8) (i : Fin 8) :
    B d x i = ∑ j, (Mz d i j : ℝ) * x j := rfl

theorem B_comp (d e : Fin 8) (x : Coordinates 8) (i : Fin 8) :
    B e (B d x) i = ∑ j, (∑ k, (Mz e i k : ℝ) * Mz d k j) * x j := by
  simp_rw [B_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

/-- Commutators of the linear fields. -/
theorem B_comm (d e : Fin 8) (x : Coordinates 8) :
    B e (B d x) - B d (B e x) = ∑ f, (qz d e f : ℝ) • B f x := by
  ext i
  have key : ∀ j, ∑ k, ((Mz e i k : ℝ) * Mz d k j - Mz d i k * Mz e k j)
      = ∑ f, (qz d e f : ℝ) * Mz f i j := fun j => by exact_mod_cast comm_dec d e i j
  have h1 : (B e (B d x) - B d (B e x)) i = B e (B d x) i - B d (B e x) i := rfl
  have h2 : (∑ f, (qz d e f : ℝ) • B f x) i = ∑ f, (qz d e f : ℝ) * B f x i := by simp
  rw [h1, h2, B_comp, B_comp, ← Finset.sum_sub_distrib]
  simp_rw [B_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← sub_mul, ← Finset.sum_sub_distrib, key j, Finset.sum_mul]
  exact Finset.sum_congr rfl fun f _ => by ring

/-- Lie brackets of the linear fields. -/
theorem lieBracket_B (d e : Fin 8) (x : Coordinates 8) :
    VectorField.lieBracket ℝ (fun y => B d y) (fun y => B e y) x
      = ∑ f, (qz d e f : ℝ) • B f x := by
  rw [← B_comm, VectorField.lieBracket]
  have h1 : fderiv ℝ (fun y => B e y) x = B e := (B e).hasFDerivAt.fderiv
  have h2 : fderiv ℝ (fun y => B d y) x = B d := (B d).hasFDerivAt.fderiv
  rw [h1, h2]

noncomputable def nz (x : Coordinates 8) : ℝ := x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2
noncomputable def nb (x : Coordinates 8) : ℝ := x 4 ^ 2 + x 5 ^ 2 + x 6 ^ 2 + x 7 ^ 2
noncomputable def rz (x : Coordinates 8) : ℝ := √(nz x)

/-- The square length of the d-th linear field. -/
noncomputable def len (d : Fin 8) (x : Coordinates 8) : ℝ := if d.val < 4 then nz x else nb x

theorem orth (d e : Fin 8) (x : Coordinates 8) :
    ∑ i, B d x i * B e x i = if d = e then len d x else 0 := by
  have key : ∀ j k, ∑ i, ((Mz d i j : ℝ) * Mz e i k + Mz d i k * Mz e i j)
      = if d = e ∧ j = k ∧ ((d.val < 4 ∧ j.val < 4) ∨ (4 ≤ d.val ∧ 4 ≤ j.val)) then 2 else 0 :=
    fun j k => by
      have h := orth_dec d e j k
      split_ifs at h ⊢ <;> exact_mod_cast h
  have h1 : ∑ i, B d x i * B e x i
      = ∑ j, ∑ k, (∑ i, (Mz d i j : ℝ) * Mz e i k) * (x j * x k) := by
    simp_rw [B_apply, Finset.sum_mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
  have h2 : ∑ i, B d x i * B e x i
      = ∑ j, ∑ k, (∑ i, (Mz d i k : ℝ) * Mz e i j) * (x j * x k) := by
    rw [h1, Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
  have h3 : 2 * ∑ i, B d x i * B e x i = ∑ j, ∑ k, (if d = e ∧ j = k ∧
      ((d.val < 4 ∧ j.val < 4) ∨ (4 ≤ d.val ∧ 4 ≤ j.val)) then (2 : ℝ) else 0) * (x j * x k) := by
    rw [two_mul]
    nth_rewrite 1 [h1]
    rw [h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← add_mul, ← Finset.sum_add_distrib, key]
  by_cases hde : d = e
  · subst hde
    by_cases hd : d.val < 4
    · have hd' : ¬ 4 ≤ d.val := by omega
      simp [hd, hd', Fin.sum_univ_eight, len, nz] at h3 ⊢
      linarith
    · have hd' : 4 ≤ d.val := by omega
      simp [hd, hd', Fin.sum_univ_eight, len, nb] at h3 ⊢
      linarith
  · simp [hde] at h3 ⊢
    exact h3

theorem B_zero_apply (x : Coordinates 8) (i : Fin 8) :
    B 0 x i = if i.val < 4 then x i else 0 := by
  rw [B_apply]; fin_cases i <;> simp [Mz, Fin.sum_univ_eight]

theorem hasFDerivAt_nz (x : Coordinates 8) :
    ∃ L : Coordinates 8 →L[ℝ] ℝ, HasFDerivAt nz L x ∧ ∀ v, L v = 2 * ∑ i, B 0 x i * v i := by
  have h : ∀ i : Fin 8, HasFDerivAt (fun y : Coordinates 8 => y i)
      (EuclideanSpace.proj i : Coordinates 8 →L[ℝ] ℝ) x := fun i =>
    (EuclideanSpace.proj i : Coordinates 8 →L[ℝ] ℝ).hasFDerivAt
  refine ⟨_, ((((h 0).pow 2).add ((h 1).pow 2)).add ((h 2).pow 2)).add ((h 3).pow 2), ?_⟩
  intro v
  simp [B_zero_apply, Fin.sum_univ_eight]
  ring

theorem rz_pos {x : Coordinates 8} (hx : 0 < nz x) : 0 < rz x := Real.sqrt_pos.mpr hx

/-- Derivative of a function of the radius along the linear fields. -/
theorem fderiv_radial {x : Coordinates 8} (hx : 0 < nz x) {f : ℝ → ℝ} {f' : ℝ}
    (hf : HasDerivAt f f' (rz x)) :
    DifferentiableAt ℝ (fun y => f (rz y)) x ∧
      ∀ d, fderiv ℝ (fun y => f (rz y)) x (B d x) = if d = 0 then f' * rz x else 0 := by
  obtain ⟨L, hL, hLv⟩ := hasFDerivAt_nz x
  have hr : HasFDerivAt rz ((1 / (2 * √(nz x))) • L) x := hL.sqrt hx.ne'
  have h := hf.comp_hasFDerivAt x hr
  refine ⟨h.differentiableAt, fun d => ?_⟩
  have h' : fderiv ℝ (fun y => f (rz y)) x = f' • ((1 / (2 * √(nz x))) • L) := h.fderiv
  have hp := rz_pos hx
  have hs : rz x * rz x = nz x := Real.mul_self_sqrt hx.le
  rw [h']
  simp only [smul_apply, smul_eq_mul, hLv, orth]
  change f' * (1 / (2 * rz x) * _) = _
  by_cases hd : d = 0
  · subst hd
    simp only [len, if_true]
    rw [if_pos (by decide), ← hs]
    field_simp
  · rw [if_neg hd, if_neg (Ne.symm hd)]; simp

end Frame8
namespace Frame8

/-- Bracket of two combinations of linear fields. -/
theorem lb_sum {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : ι → V →L[ℝ] V) (m m' : ι → V → ℝ) (x : V)
    (hm : ∀ d, DifferentiableAt ℝ (m d) x) (hm' : ∀ d, DifferentiableAt ℝ (m' d) x) :
    VectorField.lieBracket ℝ (fun y => ∑ d, m d y • B d y) (fun y => ∑ d, m' d y • B d y) x
      = ∑ e, (∑ d, (m d x * fderiv ℝ (m' e) x (B d x) - m' d x * fderiv ℝ (m e) x (B d x)))
          • B e x
        + ∑ d, ∑ e, (m d x * m' e x) • (B e (B d x) - B d (B e x)) := by
  have h : ∀ m : ι → V → ℝ, (∀ d, DifferentiableAt ℝ (m d) x) → ∀ v,
      fderiv ℝ (fun y => ∑ d, m d y • B d y) x v
        = ∑ d, (m d x • B d v + fderiv ℝ (m d) x v • B d x) := by
    intro m hm v
    have h1 := HasFDerivAt.fun_sum (u := Finset.univ)
      fun d _ => (hm d).hasFDerivAt.smul (B d).hasFDerivAt
    have h2 : fderiv ℝ (fun y => ∑ d, m d y • B d y) x = _ := h1.fderiv
    rw [h2]
    simp
  rw [VectorField.lieBracket, h m' hm', h m hm]
  simp only [map_sum, map_smul, smul_eq_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    sub_smul, smul_sub, Finset.sum_smul, Finset.smul_sum, smul_smul]
  have e1 : ∑ d, ∑ e, (m d x * m' e x) • B e (B d x)
      = ∑ e, ∑ d, (m' e x * m d x) • B e (B d x) := by
    rw [Finset.sum_comm]; simp_rw [mul_comm]
  rw [e1]
  abel

end Frame8
namespace Frame8

theorem sum8 {V : Type*} [AddCommMonoid V] (f : Fin 8 → V) :
    ∑ d, f d = f 0 + ∑ k, f (iv k) + ∑ k, f (iw k) + f 7 := by
  simp only [Fin.sum_univ_eight, Fin.sum_univ_three]
  change _ = f 0 + (f 1 + f 2 + f 3) + (f 4 + f 5 + f 6) + f 7
  simp only [add_assoc]

theorem eps_cast (i j k : Fin 3) : (epsz i j k : ℝ) = eps i j k := rfl

theorem cyc (a b c : Fin 3) : eps a b c = eps c a b := by
  have h : ∀ a b c, epsz a b c = epsz c a b := by decide
  exact congrArg _ (h a b c)

theorem asym (a b c : Fin 3) : eps a b c = -eps b a c := by
  have h : ∀ a b c, epsz a b c = -epsz b a c := by decide
  rw [eps, eps, h a b c]; simp

theorem cases8 : ∀ a : Fin 8, a = 0 ∨ (∃ i, a = iv i) ∨ (∃ i, a = iw i) ∨ a = 7 := by decide

theorem knd_0 : knd 0 = .o := rfl
theorem knd_7 : knd 7 = .l := rfl
theorem knd_iv (i : Fin 3) : knd (iv i) = .v := by fin_cases i <;> rfl
theorem knd_iw (i : Fin 3) : knd (iw i) = .w := by fin_cases i <;> rfl
theorem idx_iv (i : Fin 3) : idx (iv i) = i := by fin_cases i <;> rfl
theorem idx_iw (i : Fin 3) : idx (iw i) = i := by fin_cases i <;> rfl

/-- Coefficients of the frame in the linear fields. -/
noncomputable def mT (r p q s h : ℝ) (A : Fin 3 → Fin 3 → ℝ) : Kd → Kd → Fin 3 → Fin 3 → ℝ
  | .o, .o, _, _ => r⁻¹
  | .v, .v, i, k => if i = k then p⁻¹ else 0
  | .v, .w, i, a => -(s / p) * A i a
  | .w, .w, a, b => if a = b then q⁻¹ else 0
  | .l, .l, _, _ => h⁻¹
  | _, _, _, _ => 0

/-- Derivatives of these coefficients along the linear fields (last index). -/
noncomputable def dT (r p p' q q' s s' : ℝ) (A : Fin 3 → Fin 3 → ℝ)
    (β : Fin 3 → Fin 3 → Fin 3 → ℝ) : Kd → Kd → Kd → Fin 3 → Fin 3 → Fin 3 → ℝ
  | .o, .o, .o, _, _, _ => -(r ^ 2)⁻¹ * r
  | .v, .v, .o, i, k, _ => if i = k then -p' / p ^ 2 * r else 0
  | .v, .w, .o, i, a, _ => -((s' * p - s * p') / p ^ 2 * r) * A i a
  | .v, .w, .v, i, a, l => -(s / p) * β l i a
  | .w, .w, .o, a, b, _ => if a = b then -q' / q ^ 2 * r else 0
  | _, _, _, _, _, _ => 0

/-- Structure functions of the frame. -/
noncomputable def cT (p p' q q' s s' : ℝ) (A : Fin 3 → Fin 3 → ℝ) :
    Kd → Kd → Kd → Fin 3 → Fin 3 → Fin 3 → ℝ
  | .o, .v, .v, _, j, k => if j = k then -(p' / p) else 0
  | .v, .o, .v, i, _, k => if i = k then p' / p else 0
  | .o, .v, .w, _, j, a => -(s' * q / p) * A j a
  | .v, .o, .w, i, _, a => s' * q / p * A i a
  | .o, .w, .w, _, b, d => if b = d then -(q' / q) else 0
  | .w, .o, .w, b, _, d => if b = d then q' / q else 0
  | .v, .v, .v, i, j, k => 2 / p * eps i j k
  | .v, .v, .w, i, j, a => q / p ^ 2 * (2 * (s - s ^ 2)) * ∑ b, ∑ d, eps a b d * A i b * A j d
  | .w, .w, .w, a, b, d => -(2 / q) * eps a b d
  | .v, .w, .w, i, b, d => 2 * s / p * ∑ c, A i c * eps c b d
  | .w, .v, .w, b, i, d => -(2 * s / p) * ∑ c, A i c * eps c b d
  | _, _, _, _, _, _ => 0

set_option maxHeartbeats 4000000 in
/-- The bracket table in scalar form. -/
theorem table (r p p' q q' s s' h : ℝ) (A : Fin 3 → Fin 3 → ℝ) (β : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (hr : r ≠ 0) (hp : p ≠ 0) (hq : q ≠ 0)
    (hβ : ∀ i j a, β i j a - β j i a
      = ∑ k, 2 * eps i j k * A k a - ∑ b, ∑ d, 2 * eps a b d * A i b * A j d)
    (a b e : Fin 8) :
    ∑ d, (mT r p q s h A (knd a) (knd d) (idx a) (idx d)
          * dT r p p' q q' s s' A β (knd b) (knd e) (knd d) (idx b) (idx e) (idx d)
        - mT r p q s h A (knd b) (knd d) (idx b) (idx d)
          * dT r p p' q q' s s' A β (knd a) (knd e) (knd d) (idx a) (idx e) (idx d))
      + ∑ d, ∑ f, mT r p q s h A (knd a) (knd d) (idx a) (idx d)
          * mT r p q s h A (knd b) (knd f) (idx b) (idx f)
          * (qT (knd d) (knd f) (knd e) (idx d) (idx f) (idx e) : ℝ)
      = ∑ d, cT p p' q q' s s' A (knd a) (knd b) (knd d) (idx a) (idx b) (idx d)
          * mT r p q s h A (knd d) (knd e) (idx d) (idx e) := by
  simp only [sum8, knd_0, knd_7, knd_iv, knd_iw, idx_iv, idx_iw]
  rcases cases8 a with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl <;>
  rcases cases8 b with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ | rfl <;>
  rcases cases8 e with rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩ | rfl <;>
  simp only [knd_0, knd_7, knd_iv, knd_iw, idx_iv, idx_iw, mT, dT, cT, qT, mul_zero, zero_mul,
    Int.cast_zero, Finset.sum_const_zero, add_zero, zero_add, sub_zero, zero_sub, neg_zero,
    ite_mul, mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, sub_self,
    Finset.sum_neg_distrib, Int.cast_mul, Int.cast_ofNat, Int.cast_neg, eps_cast, ite_self,
    Finset.sum_sub_distrib]
  case inr.inl.inr.inl.inr.inr.inl =>
    have h1 := hβ i j k
    simp only [cyc _ _ k]
    simp only [Fin.sum_univ_three] at h1 ⊢
    field_simp
    linear_combination (-s) * h1
  case inr.inr.inl.inr.inl.inr.inr.inl =>
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, asym i _ k, Fin.sum_univ_three]
    field_simp
    ring
  all_goals try simp only [Fin.sum_univ_three]
  all_goals
    first
    | (split_ifs <;> first | (simp; done) | (field_simp; done) | (field_simp; ring))
    | (field_simp; done)
    | (field_simp; ring)

end Frame8
namespace Frame8

section frame
variable (ρ1 ρ2 s : ℝ → ℝ) (h : ℝ) (α : Fin 3 → Fin 3 → Coordinates 8 → ℝ)

/-- Coefficient functions of the frame. -/
noncomputable def mm (a d : Fin 8) (x : Coordinates 8) : ℝ :=
  mT (rz x) (ρ1 (rz x)) (ρ2 (rz x)) (s (rz x)) h (fun i a => α i a x) (knd a) (knd d) (idx a) (idx d)

/-- The frame. -/
noncomputable def E (a : Fin 8) (x : Coordinates 8) : Coordinates 8 :=
  ∑ d, mm ρ1 ρ2 s h α a d x • B d x

/-- The structure functions. -/
noncomputable def cc (a b d : Fin 8) (x : Coordinates 8) : ℝ :=
  cT (ρ1 (rz x)) (deriv ρ1 (rz x)) (ρ2 (rz x)) (deriv ρ2 (rz x)) (s (rz x)) (deriv s (rz x))
    (fun i a => α i a x) (knd a) (knd b) (knd d) (idx a) (idx b) (idx d)

theorem E_o (x : Coordinates 8) : E ρ1 ρ2 s h α 0 x = (rz x)⁻¹ • B 0 x := by
  simp [E, sum8, mm, knd_0, knd_7, knd_iv, knd_iw, mT]

theorem E_v (i : Fin 3) (x : Coordinates 8) : E ρ1 ρ2 s h α (iv i) x
    = (ρ1 (rz x))⁻¹ • B (iv i) x
      - (s (rz x) / ρ1 (rz x)) • ∑ a, α i a x • B (iw a) x := by
  simp [E, sum8, mm, knd_0, knd_7, knd_iv, knd_iw, idx_iv, idx_iw, mT, Finset.smul_sum, smul_smul,
    sub_eq_add_neg, neg_smul, ite_smul]

theorem E_w (a : Fin 3) (x : Coordinates 8) : E ρ1 ρ2 s h α (iw a) x
    = (ρ2 (rz x))⁻¹ • B (iw a) x := by
  simp [E, sum8, mm, knd_0, knd_7, knd_iv, knd_iw, idx_iv, idx_iw, mT, ite_smul]

theorem E_l (x : Coordinates 8) : E ρ1 ρ2 s h α 7 x = h⁻¹ • B 7 x := by
  simp [E, sum8, mm, knd_0, knd_7, knd_iv, knd_iw, mT]

variable {ρ1 ρ2 s h α}

theorem mm_deriv {x : Coordinates 8} (hx : 0 < nz x) (h1 : ρ1 (rz x) ≠ 0) (h2 : ρ2 (rz x) ≠ 0)
    (d1 : DifferentiableAt ℝ ρ1 (rz x)) (d2 : DifferentiableAt ℝ ρ2 (rz x))
    (ds : DifferentiableAt ℝ s (rz x)) (dα : ∀ i a, DifferentiableAt ℝ (α i a) x)
    (αo : ∀ i a, fderiv ℝ (α i a) x (B 0 x) = 0)
    (αw : ∀ i a b, fderiv ℝ (α i a) x (B (iw b) x) = 0)
    (αl : ∀ i a, fderiv ℝ (α i a) x (B 7 x) = 0) (a e : Fin 8) :
    DifferentiableAt ℝ (mm ρ1 ρ2 s h α a e) x ∧ ∀ d,
      fderiv ℝ (mm ρ1 ρ2 s h α a e) x (B d x)
        = dT (rz x) (ρ1 (rz x)) (deriv ρ1 (rz x)) (ρ2 (rz x)) (deriv ρ2 (rz x)) (s (rz x))
          (deriv s (rz x)) (fun i a => α i a x) (fun l i a => fderiv ℝ (α i a) x (B (iv l) x))
          (knd a) (knd e) (knd d) (idx a) (idx e) (idx d) := by
  have hr := (rz_pos hx).ne'
  have g0 := fderiv_radial hx (hasDerivAt_inv hr)
  have g1 := fderiv_radial hx (d1.hasDerivAt.fun_inv h1)
  have g2 := fderiv_radial hx (d2.hasDerivAt.fun_inv h2)
  have g3 := fderiv_radial hx (ds.hasDerivAt.fun_div d1.hasDerivAt h1)
  have z1 : ∀ i, iv i ≠ 0 := by decide
  have z2 : ∀ i, iw i ≠ 0 := by decide
  have z3 : (7 : Fin 8) ≠ 0 := by decide
  have key : ∀ (c : ℝ), DifferentiableAt ℝ (fun _ : Coordinates 8 => c) x ∧ ∀ d,
      fderiv ℝ (fun _ : Coordinates 8 => c) x (B d x) = 0 := fun c =>
    ⟨differentiableAt_const c, fun d => by simp⟩
  have gA : ∀ i k, DifferentiableAt ℝ (fun y => -(s (rz y) / ρ1 (rz y)) * α i k y) x ∧ ∀ d,
      fderiv ℝ (fun y => -(s (rz y) / ρ1 (rz y)) * α i k y) x (B d x)
        = -(s (rz x) / ρ1 (rz x)) * fderiv ℝ (α i k) x (B d x)
          - α i k x * fderiv ℝ (fun y => s (rz y) / ρ1 (rz y)) x (B d x) := fun i k => by
    have := g3.1.hasFDerivAt.fun_neg.mul (dα i k).hasFDerivAt
    refine ⟨this.differentiableAt, fun d => ?_⟩
    have h' : fderiv ℝ (fun y => -(s (rz y) / ρ1 (rz y)) * α i k y) x = _ := this.fderiv
    rw [h']
    simp
    ring
  rcases cases8 a with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl <;>
  rcases cases8 e with rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩ | rfl <;>
  unfold mm <;>
  simp only [knd_0, knd_7, knd_iv, knd_iw, idx_iv, idx_iw, mT]
  case inl.inl =>
    refine ⟨g0.1, fun d => ?_⟩
    rw [g0.2]
    rcases cases8 d with rfl | ⟨l, rfl⟩ | ⟨l, rfl⟩ | rfl <;>
      simp [knd_0, knd_7, knd_iv, knd_iw, dT, z1, z2, z3]
  case inr.inl.inr.inl =>
    by_cases hik : i = k
    · simp only [hik, if_true]
      refine ⟨g1.1, fun d => ?_⟩
      rw [g1.2]
      rcases cases8 d with rfl | ⟨l, rfl⟩ | ⟨l, rfl⟩ | rfl <;>
        simp [knd_0, knd_7, knd_iv, knd_iw, dT, z1, z2, z3]
    · simp only [hik, if_false]
      refine ⟨(key 0).1, fun d => ?_⟩
      rw [(key 0).2]
      rcases cases8 d with rfl | ⟨l, rfl⟩ | ⟨l, rfl⟩ | rfl <;>
        simp [knd_0, knd_7, knd_iv, knd_iw, dT, hik]
  case inr.inl.inr.inr.inl =>
    refine ⟨(gA i k).1, fun d => ?_⟩
    rw [(gA i k).2, g3.2]
    rcases cases8 d with rfl | ⟨l, rfl⟩ | ⟨l, rfl⟩ | rfl
    · simp [knd_0, knd_iv, knd_iw, idx_iv, idx_iw, dT, αo]; ring
    · simp [knd_iv, knd_iw, idx_iv, idx_iw, dT, z1]
    · simp [knd_iv, knd_iw, idx_iv, idx_iw, dT, z2, αw]
    · simp [knd_7, knd_iv, knd_iw, idx_iv, idx_iw, dT, z3, αl]
  case inr.inr.inl.inr.inr.inl =>
    by_cases hik : i = k
    · simp only [hik, if_true]
      refine ⟨g2.1, fun d => ?_⟩
      rw [g2.2]
      rcases cases8 d with rfl | ⟨l, rfl⟩ | ⟨l, rfl⟩ | rfl <;>
        simp [knd_0, knd_7, knd_iv, knd_iw, dT, z1, z2, z3]
    · simp only [hik, if_false]
      refine ⟨(key 0).1, fun d => ?_⟩
      rw [(key 0).2]
      rcases cases8 d with rfl | ⟨l, rfl⟩ | ⟨l, rfl⟩ | rfl <;>
        simp [knd_0, knd_7, knd_iv, knd_iw, dT, hik]
  all_goals
    refine ⟨(key _).1, fun d => ?_⟩
    rw [(key _).2]
    rcases cases8 d with rfl | ⟨l, rfl⟩ | ⟨l, rfl⟩ | rfl <;>
      simp [knd_0, knd_7, knd_iv, knd_iw, dT]

end frame

end Frame8
namespace Frame8

section frame
variable {ρ1 ρ2 s : ℝ → ℝ} {h : ℝ} {α : Fin 3 → Fin 3 → Coordinates 8 → ℝ}

/-- The bracket table of the frame, with the explicit structure functions cc. -/
theorem bracket_table {x : Coordinates 8} (hx : 0 < nz x) (h1 : ρ1 (rz x) ≠ 0)
    (h2 : ρ2 (rz x) ≠ 0)
    (d1 : DifferentiableAt ℝ ρ1 (rz x)) (d2 : DifferentiableAt ℝ ρ2 (rz x))
    (ds : DifferentiableAt ℝ s (rz x)) (dα : ∀ i a, DifferentiableAt ℝ (α i a) x)
    (αo : ∀ i a, fderiv ℝ (α i a) x (B 0 x) = 0)
    (αw : ∀ i a b, fderiv ℝ (α i a) x (B (iw b) x) = 0)
    (αl : ∀ i a, fderiv ℝ (α i a) x (B 7 x) = 0)
    (mc : ∀ i j a, fderiv ℝ (α j a) x (B (iv i) x) - fderiv ℝ (α i a) x (B (iv j) x)
      = ∑ k, 2 * eps i j k * α k a x - ∑ b, ∑ d, 2 * eps a b d * α i b x * α j d x)
    (a b : Fin 8) :
    VectorField.lieBracket ℝ (E ρ1 ρ2 s h α a) (E ρ1 ρ2 s h α b) x
      = ∑ d, cc ρ1 ρ2 s α a b d x • E ρ1 ρ2 s h α d x := by
  have hd := mm_deriv (h := h) hx h1 h2 d1 d2 ds dα αo αw αl
  have h3 := lb_sum B (mm ρ1 ρ2 s h α a) (mm ρ1 ρ2 s h α b) x (fun d => (hd a d).1)
    (fun d => (hd b d).1)
  change VectorField.lieBracket ℝ (fun y => ∑ d, mm ρ1 ρ2 s h α a d y • B d y)
    (fun y => ∑ d, mm ρ1 ρ2 s h α b d y • B d y) x = _
  rw [h3]
  have h4 : ∑ d, ∑ e, (mm ρ1 ρ2 s h α a d x * mm ρ1 ρ2 s h α b e x)
        • (B e (B d x) - B d (B e x))
      = ∑ e, (∑ d, ∑ f, mm ρ1 ρ2 s h α a d x * mm ρ1 ρ2 s h α b f x * (qz d f e : ℝ))
        • B e x := by
    simp_rw [B_comm, Finset.smul_sum, Finset.sum_smul, smul_smul]
    rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun _ => Finset.univ) (by simp)]
    rw [Finset.sum_comm]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun e d => ∑ f, (mm ρ1 ρ2 s h α a d x * mm ρ1 ρ2 s h α b f x * (qz d f e : ℝ)) • B e x)]
    exact Finset.sum_congr rfl fun d _ => Finset.sum_comm
  have h5 : ∑ d, cc ρ1 ρ2 s α a b d x • E ρ1 ρ2 s h α d x
      = ∑ e, (∑ d, cc ρ1 ρ2 s α a b d x * mm ρ1 ρ2 s h α d e x) • B e x := by
    simp_rw [E, Finset.smul_sum, Finset.sum_smul, smul_smul]
    exact Finset.sum_comm
  rw [h4, h5, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← add_smul]
  congr 1
  have h6 := table (rz x) (ρ1 (rz x)) (deriv ρ1 (rz x)) (ρ2 (rz x)) (deriv ρ2 (rz x)) (s (rz x))
    (deriv s (rz x)) h (fun i a => α i a x) (fun l i a => fderiv ℝ (α i a) x (B (iv l) x))
    (rz_pos hx).ne' h1 h2 mc a b e
  simp only [(hd _ _).2]
  exact h6

end frame

end Frame8
namespace Frame8

section metric
variable (ρ1 ρ2 s : ℝ → ℝ) (h : ℝ) (α : Fin 3 → Fin 3 → Coordinates 8 → ℝ)

/-- Coefficients of the dual coframe. -/
noncomputable def wT (r p q s h : ℝ) (A : Fin 3 → Fin 3 → ℝ) : Kd → Kd → Fin 3 → Fin 3 → ℝ
  | .o, .o, _, _ => r
  | .v, .v, i, k => if i = k then p else 0
  | .w, .v, a, i => q * s * A i a
  | .w, .w, a, b => if a = b then q else 0
  | .l, .l, _, _ => h
  | _, _, _, _ => 0

noncomputable def ww (a d : Fin 8) (x : Coordinates 8) : ℝ :=
  wT (rz x) (ρ1 (rz x)) (ρ2 (rz x)) (s (rz x)) h (fun i a => α i a x) (knd a) (knd d) (idx a) (idx d)

/-- The dual coframe. -/
noncomputable def θ (a : Fin 8) (x : Coordinates 8) (i : Fin 8) : ℝ :=
  ∑ d, ww ρ1 ρ2 s h α a d x * (B d x i / len d x)

/-- The metric which makes the frame orthonormal. -/
noncomputable def GG (x : Coordinates 8) : Matrix (Fin 8) (Fin 8) ℝ :=
  fun i j => ∑ a, θ ρ1 ρ2 s h α a x i * θ ρ1 ρ2 s h α a x j

theorem GG_symm (x : Coordinates 8) (i j : Fin 8) :
    GG ρ1 ρ2 s h α x i j = GG ρ1 ρ2 s h α x j i :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

variable {ρ1 ρ2 s h α}

theorem len_ne {x : Coordinates 8} (hx : 0 < nz x) (hb : 0 < nb x) (d : Fin 8) : len d x ≠ 0 := by
  unfold len; split_ifs
  · exact hx.ne'
  · exact hb.ne'

theorem ww_mm {x : Coordinates 8} (hx : 0 < nz x) (h1 : ρ1 (rz x) ≠ 0) (h2 : ρ2 (rz x) ≠ 0)
    (hh : h ≠ 0) (a b : Fin 8) :
    ∑ d, ww ρ1 ρ2 s h α a d x * mm ρ1 ρ2 s h α b d x = if a = b then 1 else 0 := by
  have hr := (rz_pos hx).ne'
  have y1 : ∀ i, iv i ≠ 0 := by decide
  have y2 : ∀ i, iw i ≠ 0 := by decide
  have y3 : ∀ i, iv i ≠ 7 := by decide
  have y4 : ∀ i, iw i ≠ 7 := by decide
  have y5 : ∀ i j, iv i ≠ iw j := by decide
  have y6 : ∀ i j, (iv i = iv j) = (i = j) := fun i j =>
    propext ((by decide : ∀ i j, iv i = iv j ↔ i = j) i j)
  have y7 : ∀ i j, (iw i = iw j) = (i = j) := fun i j =>
    propext ((by decide : ∀ i j, iw i = iw j ↔ i = j) i j)
  simp only [sum8, ww, mm, knd_0, knd_7, knd_iv, knd_iw, idx_iv, idx_iw]
  rcases cases8 a with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl <;>
  rcases cases8 b with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ | rfl <;>
  simp [knd_0, knd_7, knd_iv, knd_iw, idx_iv, idx_iw, mT, wT, y1, y2, y3, y4, y5, y6, y7, hr, h1,
    h2, hh, (y1 _).symm, (y2 _).symm, (y3 _).symm, (y4 _).symm, (y5 _ _).symm]
  ring

theorem θ_E {x : Coordinates 8} (hx : 0 < nz x) (hb : 0 < nb x) (h1 : ρ1 (rz x) ≠ 0)
    (h2 : ρ2 (rz x) ≠ 0) (hh : h ≠ 0) (a b : Fin 8) :
    ∑ i, θ ρ1 ρ2 s h α a x i * E ρ1 ρ2 s h α b x i = if a = b then 1 else 0 := by
  rw [← ww_mm (s := s) (α := α) hx h1 h2 hh a b]
  have e1 : ∀ i, E ρ1 ρ2 s h α b x i = ∑ e, mm ρ1 ρ2 s h α b e x * B e x i := fun i => by
    simp [E]
  simp_rw [e1, θ, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.sum_comm]
  have e2 : ∀ e, ∑ i, ww ρ1 ρ2 s h α a d x * (B d x i / len d x)
        * (mm ρ1 ρ2 s h α b e x * B e x i)
      = ww ρ1 ρ2 s h α a d x * mm ρ1 ρ2 s h α b e x / len d x * (if d = e then len d x else 0) := by
    intro e
    rw [← orth, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp_rw [e2]
  have := len_ne hx hb d
  simp [this]

/-- The frame is orthonormal for GG. -/
theorem GG_orthonormal {x : Coordinates 8} (hx : 0 < nz x) (hb : 0 < nb x) (h1 : ρ1 (rz x) ≠ 0)
    (h2 : ρ2 (rz x) ≠ 0) (hh : h ≠ 0) (a b : Fin 8) :
    ∑ i, ∑ j, GG ρ1 ρ2 s h α x i j * E ρ1 ρ2 s h α a x i * E ρ1 ρ2 s h α b x j
      = if a = b then 1 else 0 := by
  have e : ∑ i, ∑ j, GG ρ1 ρ2 s h α x i j * E ρ1 ρ2 s h α a x i * E ρ1 ρ2 s h α b x j
      = ∑ c, (∑ i, θ ρ1 ρ2 s h α c x i * E ρ1 ρ2 s h α a x i)
          * (∑ j, θ ρ1 ρ2 s h α c x j * E ρ1 ρ2 s h α b x j) := by
    simp_rw [GG, Finset.sum_mul_sum, Finset.sum_mul]
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun c _ => by ring
  rw [e]
  simp_rw [θ_E hx hb h1 h2 hh]
  simp [eq_comm]

theorem contDiffAt_rz {k : WithTop ℕ∞} {x : Coordinates 8} (hx : 0 < nz x) :
    ContDiffAt ℝ k rz x := by
  have h : ContDiff ℝ k nz := by unfold nz; fun_prop
  exact h.contDiffAt.sqrt hx.ne'

theorem contDiffAt_B {k : WithTop ℕ∞} (d i : Fin 8) (x : Coordinates 8) :
    ContDiffAt ℝ k (fun y => B d y i) x :=
  (contDiffAt_euclidean.mp (B d).contDiff.contDiffAt) i

theorem contDiffAt_len {k : WithTop ℕ∞} (d : Fin 8) (x : Coordinates 8) :
    ContDiffAt ℝ k (len d) x := by
  have h1 : ContDiff ℝ k nz := by unfold nz; fun_prop
  have h2 : ContDiff ℝ k nb := by unfold nb; fun_prop
  unfold len; split_ifs
  · exact h1.contDiffAt
  · exact h2.contDiffAt

variable {k : WithTop ℕ∞} {x : Coordinates 8}

theorem contDiffAt_mm (hx : 0 < nz x) (h1 : ρ1 (rz x) ≠ 0)
    (h2 : ρ2 (rz x) ≠ 0) (c1 : ContDiffAt ℝ k ρ1 (rz x)) (c2 : ContDiffAt ℝ k ρ2 (rz x))
    (cs : ContDiffAt ℝ k s (rz x)) (cα : ∀ i a, ContDiffAt ℝ k (α i a) x) (a d : Fin 8) :
    ContDiffAt ℝ k (mm ρ1 ρ2 s h α a d) x := by
  have hr := contDiffAt_rz (k := k) hx
  have hr0 := (rz_pos hx).ne'
  have g1 : ContDiffAt ℝ k (fun y => ρ1 (rz y)) x := c1.comp x hr
  have g2 : ContDiffAt ℝ k (fun y => ρ2 (rz y)) x := c2.comp x hr
  have g3 : ContDiffAt ℝ k (fun y => s (rz y)) x := cs.comp x hr
  unfold mm
  generalize knd a = u, knd d = v, idx a = i, idx d = j
  cases u <;> cases v <;> simp only [mT] <;> try exact contDiffAt_const
  · exact hr.inv hr0
  · split_ifs
    · exact g1.inv h1
    · exact contDiffAt_const
  · exact (g3.div g1 h1).neg.mul (cα i j)
  · split_ifs
    · exact g2.inv h2
    · exact contDiffAt_const

theorem contDiffAt_E (hx : 0 < nz x) (h1 : ρ1 (rz x) ≠ 0)
    (h2 : ρ2 (rz x) ≠ 0) (c1 : ContDiffAt ℝ k ρ1 (rz x)) (c2 : ContDiffAt ℝ k ρ2 (rz x))
    (cs : ContDiffAt ℝ k s (rz x)) (cα : ∀ i a, ContDiffAt ℝ k (α i a) x) (a : Fin 8) :
    ContDiffAt ℝ k (E ρ1 ρ2 s h α a) x :=
  ContDiffAt.sum fun d _ =>
    (contDiffAt_mm hx h1 h2 c1 c2 cs cα a d).smul (B d).contDiff.contDiffAt

theorem contDiffAt_ww (hx : 0 < nz x)
    (c1 : ContDiffAt ℝ k ρ1 (rz x)) (c2 : ContDiffAt ℝ k ρ2 (rz x))
    (cs : ContDiffAt ℝ k s (rz x)) (cα : ∀ i a, ContDiffAt ℝ k (α i a) x) (a d : Fin 8) :
    ContDiffAt ℝ k (ww ρ1 ρ2 s h α a d) x := by
  have hr := contDiffAt_rz (k := k) hx
  have g1 : ContDiffAt ℝ k (fun y => ρ1 (rz y)) x := c1.comp x hr
  have g2 : ContDiffAt ℝ k (fun y => ρ2 (rz y)) x := c2.comp x hr
  have g3 : ContDiffAt ℝ k (fun y => s (rz y)) x := cs.comp x hr
  unfold ww
  generalize knd a = u, knd d = v, idx a = i, idx d = j
  cases u <;> cases v <;> simp only [wT] <;> try exact contDiffAt_const
  · exact hr
  · split_ifs
    · exact g1
    · exact contDiffAt_const
  · exact (g2.mul g3).mul (cα j i)
  · split_ifs
    · exact g2
    · exact contDiffAt_const

/-- The metric is as smooth as the data. -/
theorem contDiffAt_GG (hx : 0 < nz x) (hb : 0 < nb x)
    (c1 : ContDiffAt ℝ k ρ1 (rz x)) (c2 : ContDiffAt ℝ k ρ2 (rz x))
    (cs : ContDiffAt ℝ k s (rz x)) (cα : ∀ i a, ContDiffAt ℝ k (α i a) x) (i j : Fin 8) :
    ContDiffAt ℝ k (fun y => GG ρ1 ρ2 s h α y i j) x := by
  have h1 : ∀ a i, ContDiffAt ℝ k (fun y => θ ρ1 ρ2 s h α a y i) x := fun a i =>
    ContDiffAt.sum fun d _ => (contDiffAt_ww hx c1 c2 cs cα a d).mul
      ((contDiffAt_B d i x).div (contDiffAt_len d x) (len_ne hx hb d))
  exact ContDiffAt.sum fun a _ => (h1 a i).mul (h1 a j)

end metric

end Frame8
namespace Frame8
open scoped Topology ContDiff

/-- The data of the frame on the open set where z and b do not vanish. -/
structure Data (ρ1 ρ2 s : ℝ → ℝ) (h : ℝ) (α : Fin 3 → Fin 3 → Coordinates 8 → ℝ) : Prop where
  h_pos : 0 < h
  pos1 : ∀ r, 0 < r → 0 < ρ1 r
  pos2 : ∀ r, 0 < r → 0 < ρ2 r
  smooth1 : ∀ r, 0 < r → ContDiffAt ℝ ∞ ρ1 r
  smooth2 : ∀ r, 0 < r → ContDiffAt ℝ ∞ ρ2 r
  smooths : ∀ r, 0 < r → ContDiffAt ℝ ∞ s r
  smoothα : ∀ x, 0 < nz x → 0 < nb x → ∀ i a, ContDiffAt ℝ ∞ (α i a) x
  radial : ∀ x, 0 < nz x → 0 < nb x → ∀ i a, fderiv ℝ (α i a) x (B 0 x) = 0
  vert : ∀ x, 0 < nz x → 0 < nb x → ∀ i a b, fderiv ℝ (α i a) x (B (iw b) x) = 0
  vertl : ∀ x, 0 < nz x → 0 < nb x → ∀ i a, fderiv ℝ (α i a) x (B 7 x) = 0
  maurer : ∀ x, 0 < nz x → 0 < nb x → ∀ i j a,
    fderiv ℝ (α j a) x (B (iv i) x) - fderiv ℝ (α i a) x (B (iv j) x)
      = ∑ k, 2 * eps i j k * α k a x - ∑ b, ∑ d, 2 * eps a b d * α i b x * α j d x

theorem isOpen_V : IsOpen {x : Coordinates 8 | 0 < nz x ∧ 0 < nb x} := by
  have h1 : Continuous nz := by unfold nz; fun_prop
  have h2 : Continuous nb := by unfold nb; fun_prop
  exact (isOpen_lt continuous_const h1).inter (isOpen_lt continuous_const h2)

/-- All frame hypotheses of the Ricci formula, at every point with z and b not zero. -/
theorem Data.facts {ρ1 ρ2 s : ℝ → ℝ} {h : ℝ} {α : Fin 3 → Fin 3 → Coordinates 8 → ℝ}
    (D : Data ρ1 ρ2 s h α) {x : Coordinates 8} (hx : 0 < nz x) (hb : 0 < nb x) :
    (∀ i j, ContDiffAt ℝ ∞ (fun y => GG ρ1 ρ2 s h α y i j) x)
    ∧ (∀ a, ContDiffAt ℝ ∞ (E ρ1 ρ2 s h α a) x)
    ∧ (∀ᶠ y in 𝓝 x, ∀ i j, GG ρ1 ρ2 s h α y i j = GG ρ1 ρ2 s h α y j i)
    ∧ (∀ᶠ y in 𝓝 x, ∀ a b, ∑ i, ∑ j,
        GG ρ1 ρ2 s h α y i j * E ρ1 ρ2 s h α a y i * E ρ1 ρ2 s h α b y j = if a = b then 1 else 0)
    ∧ (∀ᶠ y in 𝓝 x, ∀ a b, VectorField.lieBracket ℝ (E ρ1 ρ2 s h α a) (E ρ1 ρ2 s h α b) y
        = ∑ d, cc ρ1 ρ2 s α a b d y • E ρ1 ρ2 s h α d y) := by
  have hr := rz_pos hx
  have hV : ∀ᶠ y in 𝓝 x, 0 < nz y ∧ 0 < nb y := isOpen_V.mem_nhds ⟨hx, hb⟩
  refine ⟨contDiffAt_GG hx hb (D.smooth1 _ hr) (D.smooth2 _ hr) (D.smooths _ hr)
      (D.smoothα x hx hb),
    contDiffAt_E hx (D.pos1 _ hr).ne' (D.pos2 _ hr).ne' (D.smooth1 _ hr) (D.smooth2 _ hr)
      (D.smooths _ hr) (D.smoothα x hx hb),
    Filter.Eventually.of_forall (GG_symm ρ1 ρ2 s h α), ?_, ?_⟩
  · filter_upwards [hV] with y hy a b
    have hr := rz_pos hy.1
    exact GG_orthonormal hy.1 hy.2 (D.pos1 _ hr).ne' (D.pos2 _ hr).ne' D.h_pos.ne' a b
  · filter_upwards [hV] with y hy a b
    have hr := rz_pos hy.1
    exact bracket_table hy.1 (D.pos1 _ hr).ne' (D.pos2 _ hr).ne'
      ((D.smooth1 _ hr).differentiableAt (by simp)) ((D.smooth2 _ hr).differentiableAt (by simp))
      ((D.smooths _ hr).differentiableAt (by simp))
      (fun i a => (D.smoothα y hy.1 hy.2 i a).differentiableAt (by simp))
      (D.radial y hy.1 hy.2) (D.vert y hy.1 hy.2) (D.vertl y hy.1 hy.2) (D.maurer y hy.1 hy.2) a b

end Frame8
namespace Frame8

/-- The metric as a sum of squares of the coframe. -/
theorem GG_quad (ρ1 ρ2 s : ℝ → ℝ) (h : ℝ) (α : Fin 3 → Fin 3 → Coordinates 8 → ℝ)
    (x : Coordinates 8) (v : Fin 8 → ℝ) :
    ∑ i, ∑ j, GG ρ1 ρ2 s h α x i j * v i * v j
      = ∑ a, (∑ i, θ ρ1 ρ2 s h α a x i * v i) ^ 2 := by
  simp_rw [sq, Finset.sum_mul_sum, GG, Finset.sum_mul]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun c _ => by ring

theorem comp_dec : ∀ i j k l : Fin 8,
    (Mz 0 i k * Mz 0 j l + Mz 0 i l * Mz 0 j k
      + ∑ a, (Mz (iv a) i k * Mz (iv a) j l + Mz (iv a) i l * Mz (iv a) j k)
      = if i = j ∧ k = l ∧ i.val < 4 ∧ k.val < 4 then 2 else 0)
    ∧ (Mz 7 i k * Mz 7 j l + Mz 7 i l * Mz 7 j k
      + ∑ a, (Mz (iw a) i k * Mz (iw a) j l + Mz (iw a) i l * Mz (iw a) j k)
      = if i = j ∧ k = l ∧ 4 ≤ i.val ∧ 4 ≤ k.val then 2 else 0) := by
  decide +kernel

theorem quad_polar (M : Fin 8 → Fin 8 → Fin 8 → ℝ) (t : Fin 4 → Fin 8) (i j : Fin 8)
    (x : Fin 8 → ℝ) :
    2 * ∑ d, (∑ k, M (t d) i k * x k) * (∑ l, M (t d) j l * x l)
      = ∑ k, ∑ l, (∑ d, (M (t d) i k * M (t d) j l + M (t d) i l * M (t d) j k)) * (x k * x l) := by
  have e1 : ∀ d, 2 * ((∑ k, M (t d) i k * x k) * (∑ l, M (t d) j l * x l))
      = ∑ k, ∑ l, (M (t d) i k * M (t d) j l + M (t d) i l * M (t d) j k) * (x k * x l) := by
    intro d
    have e2 : (∑ k, M (t d) i k * x k) * (∑ l, M (t d) j l * x l)
        = ∑ k, ∑ l, M (t d) i k * M (t d) j l * (x k * x l) := by
      rw [Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    have e3 : (∑ k, M (t d) i k * x k) * (∑ l, M (t d) j l * x l)
        = ∑ k, ∑ l, M (t d) i l * M (t d) j k * (x k * x l) := by
      rw [e2, Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    rw [two_mul]
    nth_rewrite 1 [e2]
    rw [e3, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [Finset.mul_sum]
  simp_rw [e1, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]

/-- The four z-fields are an orthogonal basis of the z-space. -/
theorem complete_z (x : Coordinates 8) (i j : Fin 8) :
    B 0 x i * B 0 x j + ∑ a, B (iv a) x i * B (iv a) x j
      = if i = j ∧ i.val < 4 then nz x else 0 := by
  have h := quad_polar (fun d i j => (Mz d i j : ℝ)) (Fin.cons 0 iv) i j x
  have key : ∀ k l, ∑ d : Fin 4, ((Mz ((Fin.cons 0 iv : Fin 4 → Fin 8) d) i k : ℝ)
        * Mz ((Fin.cons 0 iv : Fin 4 → Fin 8) d) j l
        + Mz ((Fin.cons 0 iv : Fin 4 → Fin 8) d) i l * Mz ((Fin.cons 0 iv : Fin 4 → Fin 8) d) j k)
      = if i = j ∧ k = l ∧ i.val < 4 ∧ k.val < 4 then 2 else 0 := fun k l => by
    have h := (comp_dec i j k l).1
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    split_ifs at h ⊢ <;> exact_mod_cast h
  simp_rw [key] at h
  rw [Fin.sum_univ_succ] at h
  simp only [Fin.cons_zero, Fin.cons_succ, ← B_apply] at h
  by_cases hij : i = j ∧ i.val < 4
  · obtain ⟨rfl, hi⟩ := hij
    simp [hi, Fin.sum_univ_eight, nz] at h ⊢
    linarith
  · have : ∀ k l : Fin 8, ¬ (i = j ∧ k = l ∧ i.val < 4 ∧ k.val < 4) :=
      fun k l hh => hij ⟨hh.1, hh.2.2.1⟩
    simp only [this, if_false, zero_mul, Finset.sum_const_zero] at h
    rw [if_neg hij]; linarith

/-- The four b-fields are an orthogonal basis of the b-space. -/
theorem complete_b (x : Coordinates 8) (i j : Fin 8) :
    B 7 x i * B 7 x j + ∑ a, B (iw a) x i * B (iw a) x j
      = if i = j ∧ 4 ≤ i.val then nb x else 0 := by
  have h := quad_polar (fun d i j => (Mz d i j : ℝ)) (Fin.cons 7 iw) i j x
  have key : ∀ k l, ∑ d : Fin 4, ((Mz ((Fin.cons 7 iw : Fin 4 → Fin 8) d) i k : ℝ)
        * Mz ((Fin.cons 7 iw : Fin 4 → Fin 8) d) j l
        + Mz ((Fin.cons 7 iw : Fin 4 → Fin 8) d) i l * Mz ((Fin.cons 7 iw : Fin 4 → Fin 8) d) j k)
      = if i = j ∧ k = l ∧ 4 ≤ i.val ∧ 4 ≤ k.val then 2 else 0 := fun k l => by
    have h := (comp_dec i j k l).2
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    split_ifs at h ⊢ <;> exact_mod_cast h
  simp_rw [key] at h
  rw [Fin.sum_univ_succ] at h
  simp only [Fin.cons_zero, Fin.cons_succ, ← B_apply] at h
  by_cases hij : i = j ∧ 4 ≤ i.val
  · obtain ⟨rfl, hi⟩ := hij
    simp [hi, Fin.sum_univ_eight, nb] at h ⊢
    linarith
  · have : ∀ k l : Fin 8, ¬ (i = j ∧ k = l ∧ 4 ≤ i.val ∧ 4 ≤ k.val) :=
      fun k l hh => hij ⟨hh.1, hh.2.2.1⟩
    simp only [this, if_false, zero_mul, Finset.sum_const_zero] at h
    rw [if_neg hij]; linarith

/-- The flat core: with radius function r, no connection and vertical size h the metric is
|dz|^2 + h^2 |db|^2 / |b|^2, which extends smoothly over z = 0. -/
theorem GG_core {ρ1 ρ2 s : ℝ → ℝ} {h : ℝ} {α : Fin 3 → Fin 3 → Coordinates 8 → ℝ}
    {x : Coordinates 8} (hx : 0 < nz x) (hb : 0 < nb x) (h1 : ρ1 (rz x) = rz x)
    (h2 : ρ2 (rz x) = h) (hs : s (rz x) = 0) (i j : Fin 8) :
    GG ρ1 ρ2 s h α x i j
      = if i = j then (if i.val < 4 then 1 else h ^ 2 / nb x) else 0 := by
  have hr : rz x * rz x = nz x := Real.mul_self_sqrt hx.le
  have l0 : len 0 x = nz x := rfl
  have l7 : len 7 x = nb x := rfl
  have lv : ∀ a, len (iv a) x = nz x := fun a => by fin_cases a <;> rfl
  have lw : ∀ a, len (iw a) x = nb x := fun a => by fin_cases a <;> rfl
  have cz := complete_z x i j
  have cb := complete_b x i j
  have e : GG ρ1 ρ2 s h α x i j
      = rz x * rz x / nz x ^ 2 * (B 0 x i * B 0 x j + ∑ a, B (iv a) x i * B (iv a) x j)
        + h ^ 2 / nb x ^ 2 * (B 7 x i * B 7 x j + ∑ a, B (iw a) x i * B (iw a) x j) := by
    simp only [GG, θ, ww, sum8, knd_0, knd_7, knd_iv, knd_iw, idx_iv, idx_iw, wT, h1, h2, hs, l0,
      l7, lv, lw, zero_mul, mul_zero, Finset.sum_const_zero, add_zero, zero_add, ite_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    simp only [Fin.sum_univ_three]
    ring
  rw [e, cz, cb, hr]
  by_cases hij : i = j
  · by_cases hi : i.val < 4
    · have hi' : ¬ 4 ≤ i.val := by omega
      simp only [hij, true_and, if_true]
      rw [hij] at hi hi'
      simp only [hi, hi', if_true, if_false]
      field_simp
      try ring
    · have hi' : 4 ≤ i.val := by omega
      simp only [hij, true_and, if_true]
      rw [hij] at hi hi'
      simp only [hi, hi', if_true, if_false]
      field_simp
      try ring
  · simp [hij]

end Frame8
namespace Frame8

/-- The curvature-type term of the connection. -/
noncomputable def FT (p q s : ℝ) (A : Fin 3 → Fin 3 → ℝ) (i j a : Fin 3) : ℝ :=
  q / p ^ 2 * (2 * (s - s ^ 2)) * ∑ b, ∑ d, eps a b d * A i b * A j d

/-- Connection coefficients of the frame, first index the direction. -/
noncomputable def gT (p p' q q' s s' : ℝ) (A : Fin 3 → Fin 3 → ℝ) :
    Kd → Kd → Kd → Fin 3 → Fin 3 → Fin 3 → ℝ
  | .v, .v, .o, i, j, _ => if i = j then -(p' / p) else 0
  | .v, .o, .v, i, _, j => if i = j then p' / p else 0
  | .w, .w, .o, i, j, _ => if i = j then -(q' / q) else 0
  | .w, .o, .w, i, _, j => if i = j then q' / q else 0
  | .o, .v, .w, _, j, a => -(s' * q / (2 * p)) * A j a
  | .o, .w, .v, _, a, j => s' * q / (2 * p) * A j a
  | .v, .o, .w, i, _, a => s' * q / (2 * p) * A i a
  | .v, .w, .o, i, a, _ => -(s' * q / (2 * p)) * A i a
  | .w, .o, .v, a, _, i => s' * q / (2 * p) * A i a
  | .w, .v, .o, a, i, _ => -(s' * q / (2 * p)) * A i a
  | .v, .v, .v, i, j, k => eps i j k / p
  | .w, .w, .w, a, b, d => -(eps a b d / q)
  | .v, .v, .w, i, j, a => FT p q s A i j a / 2
  | .v, .w, .v, i, a, j => -(FT p q s A i j a / 2)
  | .w, .v, .v, a, i, j => -(FT p q s A i j a / 2)
  | .v, .w, .w, i, b, d => 2 * s / p * ∑ c, A i c * eps c b d
  | _, _, _, _, _, _ => 0

theorem FT_anti (p q s : ℝ) (A : Fin 3 → Fin 3 → ℝ) (i j a : Fin 3) :
    FT p q s A j i a = -FT p q s A i j a := by
  fin_cases a <;> simp [FT, eps, epsz, Fin.sum_univ_three] <;> ring

theorem asym' (a b c : Fin 3) : eps a b c = -eps a c b := by
  rw [cyc a b c, cyc a c b, cyc c a b, cyc b a c, asym b c a]

theorem gamma_table (p p' q q' s s' : ℝ) (A : Fin 3 → Fin 3 → ℝ) (u v w : Kd) (i j k : Fin 3) :
    (cT p p' q q' s s' A u v w i j k - cT p p' q q' s s' A v w u j k i
      + cT p p' q q' s s' A w u v k i j) / 2 = gT p p' q q' s s' A u v w i j k := by
  cases u <;> cases v <;> cases w <;> simp only [cT, gT, ← FT.eq_1]
  case v.v.v => rw [cyc k i j, cyc j k i]; ring
  case w.w.w => rw [cyc k i j, cyc j k i]; ring
  case v.w.v => rw [FT_anti p q s A i k j]; ring
  case v.w.w => simp only [asym' _ k j, mul_neg, Finset.sum_neg_distrib]; ring
  case w.v.w => simp only [asym' _ k i, mul_neg, Finset.sum_neg_distrib]; ring
  case w.w.v => simp only [asym' _ j i, mul_neg, Finset.sum_neg_distrib]; ring
  all_goals
    first
    | ring1
    | (split_ifs <;> first | ring1 | (exfalso; simp_all; done))

theorem gam_cc (ρ1 ρ2 s : ℝ → ℝ) (α : Fin 3 → Fin 3 → Coordinates 8 → ℝ) (a b d : Fin 8)
    (x : Coordinates 8) :
    (cc ρ1 ρ2 s α a b d x - cc ρ1 ρ2 s α b d a x + cc ρ1 ρ2 s α d a b x) / 2
      = gT (ρ1 (rz x)) (deriv ρ1 (rz x)) (ρ2 (rz x)) (deriv ρ2 (rz x)) (s (rz x)) (deriv s (rz x))
        (fun i a => α i a x) (knd a) (knd b) (knd d) (idx a) (idx b) (idx d) :=
  gamma_table _ _ _ _ _ _ _ _ _ _ _ _ _

end Frame8
namespace Frame8

theorem eps_iji (i j : Fin 3) : eps i j i = 0 := by
  fin_cases i <;> fin_cases j <;> simp [eps, epsz]

theorem FT_self (p q s : ℝ) (A : Fin 3 → Fin 3 → ℝ) (i a : Fin 3) : FT p q s A i i a = 0 := by
  have := FT_anti p q s A i i a
  linarith

/-- Trace of the connection coefficients: only the radial direction has mean curvature. -/
theorem gamma_trace (p p' q q' s s' : ℝ) (A : Fin 3 → Fin 3 → ℝ) (e : Fin 8) :
    ∑ a, gT p p' q q' s s' A (knd a) (knd e) (knd a) (idx a) (idx e) (idx a)
      = if e = 0 then 3 * (p' / p + q' / q) else 0 := by
  have y1 : ∀ i, iv i ≠ 0 := by decide
  have y2 : ∀ i, iw i ≠ 0 := by decide
  rcases cases8 e with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ | rfl <;>
    simp [sum8, knd_0, knd_7, knd_iv, knd_iw, idx_iv, idx_iw, gT, eps_iji, FT_self, y1, y2]
  ring

variable {ρ1 ρ2 s : ℝ → ℝ} {h : ℝ} {α : Fin 3 → Fin 3 → Coordinates 8 → ℝ}

/-- Derivative of a radial function along the frame. -/
theorem fderiv_E_radial {x : Coordinates 8} (hx : 0 < nz x) {f : ℝ → ℝ} {f' : ℝ}
    (hf : HasDerivAt f f' (rz x)) (a : Fin 8) :
    fderiv ℝ (fun y => f (rz y)) x (E ρ1 ρ2 s h α a x) = if a = 0 then f' else 0 := by
  have g := (fderiv_radial hx hf).2
  have hr := (rz_pos hx).ne'
  have y1 : ∀ i, iv i ≠ 0 := by decide
  have y2 : ∀ i, iw i ≠ 0 := by decide
  have y3 : (7 : Fin 8) ≠ 0 := by decide
  rcases cases8 a with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ | rfl
  · rw [E_o, map_smul, g, if_pos rfl, if_pos rfl, smul_eq_mul]
    field_simp
  · simp [E_v, map_sum, g, y1, y2]
  · simp [E_w, g, y2]
  · simp [E_l, g, y3]

/-- Derivative of the connection coefficients along the frame. -/
theorem fderiv_E_conn {x : Coordinates 8}
    (αo : ∀ i a, fderiv ℝ (α i a) x (B 0 x) = 0)
    (αw : ∀ i a b, fderiv ℝ (α i a) x (B (iw b) x) = 0)
    (αl : ∀ i a, fderiv ℝ (α i a) x (B 7 x) = 0) (i c : Fin 3) :
    fderiv ℝ (α i c) x (E ρ1 ρ2 s h α 0 x) = 0
    ∧ (∀ l, fderiv ℝ (α i c) x (E ρ1 ρ2 s h α (iv l) x)
        = (ρ1 (rz x))⁻¹ * fderiv ℝ (α i c) x (B (iv l) x))
    ∧ (∀ b, fderiv ℝ (α i c) x (E ρ1 ρ2 s h α (iw b) x) = 0)
    ∧ fderiv ℝ (α i c) x (E ρ1 ρ2 s h α 7 x) = 0 := by
  refine ⟨?_, fun l => ?_, fun b => ?_, ?_⟩
  · simp [E_o, αo]
  · simp [E_v, map_sum, αw]
  · simp [E_w, αw]
  · simp [E_l, αl]

end Frame8

namespace Frame8

/-- Ricci of the explicit metric in the explicit frame. -/
theorem Data.ricci {ρ1 ρ2 s : ℝ → ℝ} {h : ℝ} {α : Fin 3 → Fin 3 → Coordinates 8 → ℝ}
    (D : Data ρ1 ρ2 s h α) {x : Coordinates 8} (hx : 0 < nz x) (hb : 0 < nb x) (b e : Fin 8) :
    ∑ i, ∑ j, FrameRicci.ricF (GG ρ1 ρ2 s h α) x i j * E ρ1 ρ2 s h α b x i * E ρ1 ρ2 s h α e x j
      = FrameRicci.frameRic (cc ρ1 ρ2 s α) (E ρ1 ρ2 s h α) b e x := by
  obtain ⟨f1, f2, f3, f4, f5⟩ := D.facts hx hb
  exact FrameRicci.ricF_eq_frameRic (fun i j => by exact_mod_cast contDiffAt_infty.mp (f1 i j) 2)
    (fun a => by exact_mod_cast contDiffAt_infty.mp (f2 a) 2) f3 f4 f5 b e

/-- Lower Ricci bound for the pull-back of the explicit metric. -/
theorem Data.ricci_pullback {ρ1 ρ2 s : ℝ → ℝ} {h : ℝ} {α : Fin 3 → Fin 3 → Coordinates 8 → ℝ}
    (D : Data ρ1 ρ2 s h α) {F : Coordinates 8 → Coordinates 8} {x : Coordinates 8}
    (hx : 0 < nz (F x)) (hb : 0 < nb (F x))
    (hF : ContDiffAt ℝ 3 F x) (hFi : (fderiv ℝ F x).IsInvertible)
    {K : ℝ} (hK : ∀ t : Fin 8 → ℝ, K * ∑ b, t b ^ 2
      ≤ ∑ b, ∑ e, FrameRicci.frameRic (cc ρ1 ρ2 s α) (E ρ1 ρ2 s h α) b e (F x) * t b * t e)
    (v : Fin 8 → ℝ) :
    K * (∑ i, ∑ j, FrameRicci.pullG F (GG ρ1 ρ2 s h α) x i j * v i * v j)
      ≤ ∑ i, ∑ j, FrameRicci.ricF (FrameRicci.pullG F (GG ρ1 ρ2 s h α)) x i j * v i * v j := by
  obtain ⟨f1, f2, f3, f4, f5⟩ := D.facts hx hb
  exact FrameRicci.ricF_lower_pullback hF hFi
    (fun i j => by exact_mod_cast contDiffAt_infty.mp (f1 i j) 2)
    (fun a => by exact_mod_cast contDiffAt_infty.mp (f2 a) 2) f3 f4 f5 hK v

end Frame8
namespace Frame8

/-- Mean curvature of the radial spheres. -/
noncomputable def HH (ρ1 ρ2 : ℝ → ℝ) (y : Coordinates 8) : ℝ :=
  3 * (deriv ρ1 (rz y) / ρ1 (rz y) + deriv ρ2 (rz y) / ρ2 (rz y))

theorem gam_eq (ρ1 ρ2 s : ℝ → ℝ) (α : Fin 3 → Fin 3 → Coordinates 8 → ℝ) (a b d : Fin 8)
    (x : Coordinates 8) :
    FrameRicci.gam (cc ρ1 ρ2 s α) a b d x
      = gT (ρ1 (rz x)) (deriv ρ1 (rz x)) (ρ2 (rz x)) (deriv ρ2 (rz x)) (s (rz x)) (deriv s (rz x))
        (fun i a => α i a x) (knd a) (knd b) (knd d) (idx a) (idx b) (idx d) :=
  gam_cc ρ1 ρ2 s α a b d x

theorem gam_tr (ρ1 ρ2 s : ℝ → ℝ) (α : Fin 3 → Fin 3 → Coordinates 8 → ℝ) (e : Fin 8)
    (x : Coordinates 8) :
    ∑ a, FrameRicci.gam (cc ρ1 ρ2 s α) a e a x = if e = 0 then HH ρ1 ρ2 x else 0 := by
  simp_rw [gam_eq]
  exact gamma_trace _ _ _ _ _ _ _ e

/-- Ricci in the frame, with the traces evaluated. -/
theorem Data.frameRic_eq {ρ1 ρ2 s : ℝ → ℝ} {h : ℝ} {α : Fin 3 → Fin 3 → Coordinates 8 → ℝ}
    (D : Data ρ1 ρ2 s h α) {x : Coordinates 8} (hx : 0 < nz x) (hb : 0 < nb x) (b e : Fin 8) :
    FrameRicci.frameRic (cc ρ1 ρ2 s α) (E ρ1 ρ2 s h α) b e x
      = ∑ a, fderiv ℝ (FrameRicci.gam (cc ρ1 ρ2 s α) b e a) x (E ρ1 ρ2 s h α a x)
        - fderiv ℝ (fun y => if e = 0 then HH ρ1 ρ2 y else 0) x (E ρ1 ρ2 s h α b x)
        + FrameRicci.gam (cc ρ1 ρ2 s α) b e 0 x * HH ρ1 ρ2 x
        - ∑ a, ∑ d, (FrameRicci.gam (cc ρ1 ρ2 s α) a e d x * FrameRicci.gam (cc ρ1 ρ2 s α) b d a x
          + cc ρ1 ρ2 s α a b d x * FrameRicci.gam (cc ρ1 ρ2 s α) d e a x) := by
  obtain ⟨f1, f2, f3, f4, f5⟩ := D.facts hx hb
  have k1 : ∀ i j, ContDiffAt ℝ 2 (fun y => GG ρ1 ρ2 s h α y i j) x := fun i j => by
    exact_mod_cast contDiffAt_infty.mp (f1 i j) 2
  have k2 : ∀ a, ContDiffAt ℝ 2 (E ρ1 ρ2 s h α a) x := fun a => by
    exact_mod_cast contDiffAt_infty.mp (f2 a) 2
  have dc := FrameRicci.struct_diff k1 (fun a i => (contDiffAt_euclidean.mp (k2 a)) i) f4
    (FrameRicci.bracket_coord k2 f5)
  have dg : ∀ a b d, DifferentiableAt ℝ (FrameRicci.gam (cc ρ1 ρ2 s α) a b d) x := fun a b d => by
    have h := ((dc a b d).fun_sub (dc b d a)).fun_add (dc d a b)
    have h2 := h.mul_const (1 / 2 : ℝ)
    have h3 : FrameRicci.gam (cc ρ1 ρ2 s α) a b d = fun y => (cc ρ1 ρ2 s α a b d y
        - cc ρ1 ρ2 s α b d a y + cc ρ1 ρ2 s α d a b y) * (1 / 2 : ℝ) := by
      funext y; rw [FrameRicci.gam]; ring
    rw [h3]; exact h2
  have s1 : ∑ a, fderiv ℝ (FrameRicci.gam (cc ρ1 ρ2 s α) a e a) x (E ρ1 ρ2 s h α b x)
      = fderiv ℝ (fun y => if e = 0 then HH ρ1 ρ2 y else 0) x (E ρ1 ρ2 s h α b x) := by
    have h1 : (fun y => if e = 0 then HH ρ1 ρ2 y else 0)
        = fun y => ∑ a, FrameRicci.gam (cc ρ1 ρ2 s α) a e a y :=
      funext fun y => (gam_tr ρ1 ρ2 s α e y).symm
    rw [h1, fderiv_fun_sum fun a _ => dg a e a]
    simp
  have s2 : ∑ a, ∑ d, FrameRicci.gam (cc ρ1 ρ2 s α) b e d x * FrameRicci.gam (cc ρ1 ρ2 s α) a d a x
      = FrameRicci.gam (cc ρ1 ρ2 s α) b e 0 x * HH ρ1 ρ2 x := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, gam_tr]
    simp
  rw [← s1, ← s2, FrameRicci.frameRic]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  ring

end Frame8
namespace Frame8

theorem diff_deriv {f : ℝ → ℝ} {r : ℝ} (hf : ContDiffAt ℝ 2 f r) :
    DifferentiableAt ℝ (deriv f) r := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ f) r := hf.fderiv_right (by norm_num)
  exact (h1.differentiableAt (by simp)).clm_apply (differentiableAt_const (1 : ℝ))

/-- Radial Ricci curvature of the explicit metric. -/
theorem Data.frameRic_00 {ρ1 ρ2 s : ℝ → ℝ} {h : ℝ} {α : Fin 3 → Fin 3 → Coordinates 8 → ℝ}
    (D : Data ρ1 ρ2 s h α) {x : Coordinates 8} (hx : 0 < nz x) (hb : 0 < nb x) :
    FrameRicci.frameRic (cc ρ1 ρ2 s α) (E ρ1 ρ2 s h α) 0 0 x
      = -3 * (deriv (deriv ρ1) (rz x) / ρ1 (rz x) + deriv (deriv ρ2) (rz x) / ρ2 (rz x))
        - 1 / 2 * (deriv s (rz x) * ρ2 (rz x) / ρ1 (rz x)) ^ 2 * ∑ i, ∑ a, α i a x ^ 2 := by
  have hr := rz_pos hx
  have p1 := (D.pos1 _ hr).ne'
  have p2 := (D.pos2 _ hr).ne'
  have c1 : ContDiffAt ℝ 2 ρ1 (rz x) := by exact_mod_cast contDiffAt_infty.mp (D.smooth1 _ hr) 2
  have c2 : ContDiffAt ℝ 2 ρ2 (rz x) := by exact_mod_cast contDiffAt_infty.mp (D.smooth2 _ hr) 2
  have z : ∀ a, FrameRicci.gam (cc ρ1 ρ2 s α) 0 0 a = fun _ => 0 := fun a => funext fun y => by
    rw [gam_eq]
    rcases cases8 a with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ | rfl <;>
      simp only [knd_0, knd_7, knd_iv, knd_iw, gT]
  have hF := (((diff_deriv c1).hasDerivAt.fun_div (c1.differentiableAt (by simp)).hasDerivAt p1).fun_add
    ((diff_deriv c2).hasDerivAt.fun_div (c2.differentiableAt (by simp)).hasDerivAt p2)).const_mul 3
  have hH : fderiv ℝ (fun y => if (0 : Fin 8) = 0 then HH ρ1 ρ2 y else 0) x (E ρ1 ρ2 s h α 0 x)
      = _ := fderiv_E_radial hx hF 0
  rw [D.frameRic_eq hx hb, hH]
  simp only [z, if_true]
  simp only [sum8, gam_eq, cc, knd_0, knd_7, knd_iv, knd_iw, idx_iv, idx_iw, gT, cT, mul_zero,
    zero_mul, add_zero, zero_add, Finset.sum_const_zero]
  generalize deriv (deriv ρ1) (rz x) = p'' at *
  generalize deriv (deriv ρ2) (rz x) = q'' at *
  generalize deriv ρ1 (rz x) = p' at *
  generalize deriv ρ2 (rz x) = q' at *
  generalize deriv s (rz x) = s' at *
  generalize ρ1 (rz x) = p at *
  generalize ρ2 (rz x) = q at *
  simp [Fin.sum_univ_three]
  field_simp
  ring

end Frame8
namespace Frame8

/-- The direction of b is Ricci flat and splits off. -/
theorem Data.frameRic_7 {ρ1 ρ2 s : ℝ → ℝ} {h : ℝ} {α : Fin 3 → Fin 3 → Coordinates 8 → ℝ}
    (D : Data ρ1 ρ2 s h α) {x : Coordinates 8} (hx : 0 < nz x) (hb : 0 < nb x) (e : Fin 8) :
    FrameRicci.frameRic (cc ρ1 ρ2 s α) (E ρ1 ρ2 s h α) 7 e x = 0
    ∧ FrameRicci.frameRic (cc ρ1 ρ2 s α) (E ρ1 ρ2 s h α) e 7 x = 0 := by
  have hr := rz_pos hx
  have p1 := (D.pos1 _ hr).ne'
  have p2 := (D.pos2 _ hr).ne'
  have c1 : ContDiffAt ℝ 2 ρ1 (rz x) := by exact_mod_cast contDiffAt_infty.mp (D.smooth1 _ hr) 2
  have c2 : ContDiffAt ℝ 2 ρ2 (rz x) := by exact_mod_cast contDiffAt_infty.mp (D.smooth2 _ hr) 2
  have z1 : ∀ e a, FrameRicci.gam (cc ρ1 ρ2 s α) 7 e a = fun _ => 0 := fun e a =>
    funext fun y => by
      rw [gam_eq, knd_7]
      generalize knd e = u, knd a = w
      cases u <;> cases w <;> simp only [gT]
  have z2 : ∀ e a, FrameRicci.gam (cc ρ1 ρ2 s α) e 7 a = fun _ => 0 := fun e a =>
    funext fun y => by
      rw [gam_eq, knd_7]
      generalize knd e = u, knd a = w
      cases u <;> cases w <;> simp only [gT]
  have z3 : ∀ a d, cc ρ1 ρ2 s α a 7 d x = 0 := fun a d => by
    rw [cc, knd_7]
    generalize knd a = u, knd d = w
    cases u <;> cases w <;> simp only [cT]
  have hF := (((diff_deriv c1).hasDerivAt.fun_div (c1.differentiableAt (by simp)).hasDerivAt p1).fun_add
    ((diff_deriv c2).hasDerivAt.fun_div (c2.differentiableAt (by simp)).hasDerivAt p2)).const_mul 3
  have hH : fderiv ℝ (HH ρ1 ρ2) x (E ρ1 ρ2 s h α 7 x) = 0 := by
    have h1 := fderiv_E_radial (ρ1 := ρ1) (ρ2 := ρ2) (s := s) (h := h) (α := α) hx hF 7
    rw [if_neg (by decide)] at h1
    exact h1
  constructor
  · rw [D.frameRic_eq hx hb]
    simp only [z1, z3]
    by_cases he : e = 0
    · simp [he, hH]
    · simp [he]
  · rw [D.frameRic_eq hx hb]
    have h7 : (7 : Fin 8) ≠ 0 := by decide
    simp [z2, h7]

end Frame8

end

section
open OMA.S_arxiv_1808_02329

open scoped ContDiff ComplexConjugate


/-! ### The chain on pairs of nonzero vectors -/

/-- Pairs of vectors of the complex plane. -/
abbrev ChPair := (ℂ × ℂ) × (ℂ × ℂ)

/-- Pairs of nonzero vectors. -/
def chW : Set ChPair := {x | x.1 ≠ 0 ∧ x.2 ≠ 0}

/-- The Euclidean length on the complex plane. -/
noncomputable def chNrm (z : ℂ × ℂ) : ℝ := Real.sqrt (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)

/-- The unit direction. -/
noncomputable def chDir (z : ℂ × ℂ) : ℂ × ℂ := (chNrm z)⁻¹ • z

/-- The action of a matrix on a pair. -/
def chAct (A : Matrix (Fin 2) (Fin 2) ℂ) (b : ℂ × ℂ) : ℂ × ℂ :=
  (A 0 0 * b.1 + A 0 1 * b.2, A 1 0 * b.1 + A 1 1 * b.2)

/-- The clutching map read on unit directions. -/
noncomputable def chU (z : ℂ × ℂ) : Matrix (Fin 2) (Fin 2) ℂ := clutch (chDir z).1 (chDir z).2

/-- The bundle map `F`. -/
noncomputable def chF (x : ChPair) : ChPair := (x.1, chAct (chU x.1) x.2)

/-- The inverse of the bundle map `F`. -/
noncomputable def chG (x : ChPair) : ChPair := (x.1, chAct (star (chU x.1)) x.2)

/-- Conjugation of the second coordinate. -/
def chConj (z : ℂ × ℂ) : ℂ × ℂ := (z.1, conj z.2)

/-- The swap of unit directions, lengths kept in place. -/
noncomputable def chSwap (x : ChPair) : ChPair :=
  (chNrm x.1 • chDir x.2, chNrm x.2 • chDir x.1)

/-- The flip on the base. -/
def chFlip (x : ChPair) : ChPair := (chConj x.1, x.2)

/-- The map `J`: swap of unit directions with flip, lengths kept in place. -/
noncomputable def chJ (x : ChPair) : ChPair := chFlip (chSwap x)

/-- The inverse of `J`. -/
noncomputable def chJinv (x : ChPair) : ChPair := chSwap (chFlip x)

/-- The chain. -/
noncomputable def chPsi : ℕ → ChPair → ChPair
  | 0 => fun x => chG (chSwap x)
  | m + 1 => fun x => chG (chJ (chPsi m x))

/-- The inverse chain. -/
noncomputable def chPsiInv : ℕ → ChPair → ChPair
  | 0 => fun x => chSwap (chF x)
  | m + 1 => fun x => chPsiInv m (chJinv (chF x))

theorem chNrm_pos_iff {z : ℂ × ℂ} : 0 < chNrm z ↔ z ≠ 0 := by
  rw [chNrm, Real.sqrt_pos]
  constructor
  · rintro h rfl
    simp at h
  · intro h
    by_cases h1 : z.1 = 0
    · have h2 : z.2 ≠ 0 := fun h2 => h (Prod.ext h1 h2)
      have := norm_pos_iff.mpr h2
      positivity
    · have := norm_pos_iff.mpr h1
      positivity

theorem chNrm_smul {t : ℝ} (ht : 0 ≤ t) (z : ℂ × ℂ) : chNrm (t • z) = t * chNrm z := by
  have h : ‖(t • z).1‖ ^ 2 + ‖(t • z).2‖ ^ 2 = t ^ 2 * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) := by
    rw [Prod.smul_fst, Prod.smul_snd, norm_smul, norm_smul, Real.norm_of_nonneg ht]
    ring
  rw [chNrm, h, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht, chNrm]

theorem chNrm_dir {z : ℂ × ℂ} (hz : z ≠ 0) : chNrm (chDir z) = 1 := by
  have h := chNrm_pos_iff.mpr hz
  rw [chDir, chNrm_smul (inv_pos.mpr h).le, inv_mul_cancel₀ h.ne']

theorem chDir_ne {z : ℂ × ℂ} (hz : z ≠ 0) : chDir z ≠ 0 :=
  chNrm_pos_iff.mp (by rw [chNrm_dir hz]; exact one_pos)

theorem chNrm_smul_dir (z : ℂ × ℂ) (hz : z ≠ 0) : chNrm z • chDir z = z := by
  rw [chDir, smul_smul, mul_inv_cancel₀ (chNrm_pos_iff.mpr hz).ne', one_smul]

theorem chDir_smul {t : ℝ} (ht : 0 < t) (z : ℂ × ℂ) : chDir (t • z) = chDir z := by
  rw [chDir, chNrm_smul ht.le, smul_smul, chDir, mul_inv, mul_comm t⁻¹, mul_assoc,
    inv_mul_cancel₀ ht.ne', mul_one]

theorem chDir_dir {z : ℂ × ℂ} (hz : z ≠ 0) : chDir (chDir z) = chDir z :=
  chDir_smul (inv_pos.mpr (chNrm_pos_iff.mpr hz)) z

theorem chNrm_conj (z : ℂ × ℂ) : chNrm (chConj z) = chNrm z := by
  simp [chNrm, chConj]

theorem chConj_conj (z : ℂ × ℂ) : chConj (chConj z) = z := by
  simp [chConj]

theorem chAct_eq (A : Matrix (Fin 2) (Fin 2) ℂ) (b : ℂ × ℂ) :
    chAct A b = (A.mulVec ![b.1, b.2] 0, A.mulVec ![b.1, b.2] 1) := by
  simp [chAct, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem chAct_act (A B : Matrix (Fin 2) (Fin 2) ℂ) (b : ℂ × ℂ) :
    chAct A (chAct B b) = chAct (A * B) b := by
  ext <;> simp [chAct, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem chAct_one (b : ℂ × ℂ) : chAct 1 b = b := by
  simp [chAct]

theorem chNrm_act {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (b : ℂ × ℂ) : chNrm (chAct A b) = chNrm b := by
  have h := norm_sq_mulVec_of_mem_unitary hA ![b.1, b.2]
  rw [chAct_eq, chNrm, chNrm]
  exact congrArg Real.sqrt h

theorem chU_mem {z : ℂ × ℂ} (hz : z ≠ 0) : chU z ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
  (Matrix.mem_specialUnitaryGroup_iff.mp (clutch_mem (chDir_ne hz))).1

theorem isOpen_chW : IsOpen chW :=
  (isOpen_ne.preimage continuous_fst).inter (isOpen_ne.preimage continuous_snd)

/-- A smooth bijection of `chW` with smooth inverse which preserves both lengths. -/
structure ChGood (f g : ChPair → ChPair) : Prop where
  left_inv : ∀ x ∈ chW, g (f x) = x
  right_inv : ∀ x ∈ chW, f (g x) = x
  norm_fst : ∀ x ∈ chW, chNrm (f x).1 = chNrm x.1
  norm_snd : ∀ x ∈ chW, chNrm (f x).2 = chNrm x.2
  norm_fst' : ∀ x ∈ chW, chNrm (g x).1 = chNrm x.1
  norm_snd' : ∀ x ∈ chW, chNrm (g x).2 = chNrm x.2
  smooth : ContDiffOn ℝ ∞ f chW
  smooth' : ContDiffOn ℝ ∞ g chW

theorem ChGood.symm {f g : ChPair → ChPair} (h : ChGood f g) : ChGood g f :=
  ⟨h.right_inv, h.left_inv, h.norm_fst', h.norm_snd', h.norm_fst, h.norm_snd, h.smooth', h.smooth⟩

theorem ChGood.mapsTo {f g : ChPair → ChPair} (h : ChGood f g) : Set.MapsTo f chW chW := by
  intro x hx
  refine ⟨chNrm_pos_iff.mp ?_, chNrm_pos_iff.mp ?_⟩
  · rw [h.norm_fst x hx]
    exact chNrm_pos_iff.mpr hx.1
  · rw [h.norm_snd x hx]
    exact chNrm_pos_iff.mpr hx.2

theorem ChGood.bijOn {f g : ChPair → ChPair} (h : ChGood f g) : Set.BijOn f chW chW :=
  Set.InvOn.bijOn ⟨h.left_inv, h.right_inv⟩ h.mapsTo h.symm.mapsTo

theorem ChGood.comp {f g f' g' : ChPair → ChPair} (h : ChGood f g) (h' : ChGood f' g') :
    ChGood (fun x => f (f' x)) (fun x => g' (g x)) where
  left_inv x hx := by
    show g' (g (f (f' x))) = x
    rw [h.left_inv _ (h'.mapsTo hx), h'.left_inv x hx]
  right_inv x hx := by
    show f (f' (g' (g x))) = x
    rw [h'.right_inv _ (h.symm.mapsTo hx), h.right_inv x hx]
  norm_fst x hx := (h.norm_fst _ (h'.mapsTo hx)).trans (h'.norm_fst x hx)
  norm_snd x hx := (h.norm_snd _ (h'.mapsTo hx)).trans (h'.norm_snd x hx)
  norm_fst' x hx := (h'.norm_fst' _ (h.symm.mapsTo hx)).trans (h.norm_fst' x hx)
  norm_snd' x hx := (h'.norm_snd' _ (h.symm.mapsTo hx)).trans (h.norm_snd' x hx)
  smooth := h.smooth.comp h'.smooth h'.mapsTo
  smooth' := h'.smooth'.comp h.smooth' h.symm.mapsTo

theorem contDiffAt_chNrm {z : ℂ × ℂ} (hz : z ≠ 0) : ContDiffAt ℝ ∞ chNrm z := by
  have h : ContDiff ℝ ∞ (fun z : ℂ × ℂ => ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) :=
    (contDiff_fst.norm_sq ℝ).add (contDiff_snd.norm_sq ℝ)
  exact h.contDiffAt.sqrt (Real.sqrt_pos.mp (chNrm_pos_iff.mpr hz)).ne'

theorem contDiffAt_chDir {z : ℂ × ℂ} (hz : z ≠ 0) : ContDiffAt ℝ ∞ chDir z :=
  ((contDiffAt_chNrm hz).inv (chNrm_pos_iff.mpr hz).ne').smul contDiffAt_id

theorem contDiffAt_chU {z : ℂ × ℂ} (hz : z ≠ 0) (i j : Fin 2) :
    ContDiffAt ℝ ∞ (fun z => chU z i j) z :=
  (contDiffAt_clutch (chDir_ne hz) i j).comp z (contDiffAt_chDir hz)

theorem contDiffAt_chAct {A : ChPair → Matrix (Fin 2) (Fin 2) ℂ} {x : ChPair}
    (hA : ∀ i j, ContDiffAt ℝ ∞ (fun x => A x i j) x) :
    ContDiffAt ℝ ∞ (fun x : ChPair => ((x.1, chAct (A x) x.2) : ChPair)) x := by
  have h1 : ContDiffAt ℝ ∞ (fun x : ChPair => x.2.1) x :=
    (contDiff_fst.comp contDiff_snd).contDiffAt
  have h2 : ContDiffAt ℝ ∞ (fun x : ChPair => x.2.2) x :=
    (contDiff_snd.comp contDiff_snd).contDiffAt
  exact contDiffAt_fst.prodMk
    ((((hA 0 0).mul h1).add ((hA 0 1).mul h2)).prodMk (((hA 1 0).mul h1).add ((hA 1 1).mul h2)))

theorem chU_star_mul {z : ℂ × ℂ} (hz : z ≠ 0) : star (chU z) * chU z = 1 :=
  Matrix.mem_unitaryGroup_iff'.mp (chU_mem hz)

theorem chU_mul_star {z : ℂ × ℂ} (hz : z ≠ 0) : chU z * star (chU z) = 1 :=
  Matrix.mem_unitaryGroup_iff.mp (chU_mem hz)

theorem chGood_F : ChGood chF chG where
  left_inv x hx := by
    show (x.1, chAct (star (chU x.1)) (chAct (chU x.1) x.2)) = x
    rw [chAct_act, chU_star_mul hx.1, chAct_one]
  right_inv x hx := by
    show (x.1, chAct (chU x.1) (chAct (star (chU x.1)) x.2)) = x
    rw [chAct_act, chU_mul_star hx.1, chAct_one]
  norm_fst _ _ := rfl
  norm_snd x hx := chNrm_act (chU_mem hx.1) x.2
  norm_fst' _ _ := rfl
  norm_snd' x hx := chNrm_act (Unitary.star_mem (chU_mem hx.1)) x.2
  smooth x hx := (contDiffAt_chAct (A := fun x => chU x.1)
    (fun i j => (contDiffAt_chU hx.1 i j).comp x contDiffAt_fst)).contDiffWithinAt
  smooth' x hx := (contDiffAt_chAct (A := fun x => star (chU x.1))
    (fun i j => Complex.conjCLE.contDiff.contDiffAt.comp x
      ((contDiffAt_chU hx.1 j i).comp x contDiffAt_fst))).contDiffWithinAt

theorem chSwap_swap {x : ChPair} (hx : x ∈ chW) : chSwap (chSwap x) = x := by
  have h1 := chNrm_pos_iff.mpr hx.1
  have h2 := chNrm_pos_iff.mpr hx.2
  have e1 : chNrm (chSwap x).1 = chNrm x.1 := by
    show chNrm (chNrm x.1 • chDir x.2) = _
    rw [chNrm_smul h1.le, chNrm_dir hx.2, mul_one]
  have e2 : chNrm (chSwap x).2 = chNrm x.2 := by
    show chNrm (chNrm x.2 • chDir x.1) = _
    rw [chNrm_smul h2.le, chNrm_dir hx.1, mul_one]
  have e3 : chDir (chSwap x).1 = chDir x.2 := by
    show chDir (chNrm x.1 • chDir x.2) = _
    rw [chDir_smul h1, chDir_dir hx.2]
  have e4 : chDir (chSwap x).2 = chDir x.1 := by
    show chDir (chNrm x.2 • chDir x.1) = _
    rw [chDir_smul h2, chDir_dir hx.1]
  rw [chSwap, e1, e2, e3, e4, chNrm_smul_dir _ hx.1, chNrm_smul_dir _ hx.2]

theorem chNrm_swap_fst {x : ChPair} (hx : x ∈ chW) : chNrm (chSwap x).1 = chNrm x.1 := by
  show chNrm (chNrm x.1 • chDir x.2) = _
  rw [chNrm_smul (chNrm_pos_iff.mpr hx.1).le, chNrm_dir hx.2, mul_one]

theorem chNrm_swap_snd {x : ChPair} (hx : x ∈ chW) : chNrm (chSwap x).2 = chNrm x.2 := by
  show chNrm (chNrm x.2 • chDir x.1) = _
  rw [chNrm_smul (chNrm_pos_iff.mpr hx.2).le, chNrm_dir hx.1, mul_one]

theorem contDiffOn_chSwap : ContDiffOn ℝ ∞ chSwap chW := fun x hx =>
  ((((contDiffAt_chNrm hx.1).comp x contDiffAt_fst).smul
      ((contDiffAt_chDir hx.2).comp x contDiffAt_snd)).prodMk
    (((contDiffAt_chNrm hx.2).comp x contDiffAt_snd).smul
      ((contDiffAt_chDir hx.1).comp x contDiffAt_fst))).contDiffWithinAt

theorem chGood_swap : ChGood chSwap chSwap where
  left_inv _ hx := chSwap_swap hx
  right_inv _ hx := chSwap_swap hx
  norm_fst _ hx := chNrm_swap_fst hx
  norm_snd _ hx := chNrm_swap_snd hx
  norm_fst' _ hx := chNrm_swap_fst hx
  norm_snd' _ hx := chNrm_swap_snd hx
  smooth := contDiffOn_chSwap
  smooth' := contDiffOn_chSwap

theorem contDiff_chFlip : ContDiff ℝ ∞ chFlip :=
  ((contDiff_fst.comp contDiff_fst).prodMk
    (Complex.conjCLE.contDiff.comp (contDiff_snd.comp contDiff_fst))).prodMk contDiff_snd

theorem chFlip_flip (x : ChPair) : chFlip (chFlip x) = x := by
  simp [chFlip, chConj_conj]

theorem chGood_flip : ChGood chFlip chFlip where
  left_inv x _ := chFlip_flip x
  right_inv x _ := chFlip_flip x
  norm_fst x _ := chNrm_conj x.1
  norm_snd _ _ := rfl
  norm_fst' x _ := chNrm_conj x.1
  norm_snd' _ _ := rfl
  smooth := contDiff_chFlip.contDiffOn
  smooth' := contDiff_chFlip.contDiffOn

theorem chGood_J : ChGood chJ chJinv := chGood_flip.comp chGood_swap

/-- The explicit form of `J`. -/
theorem chJ_apply (z b : ℂ × ℂ) :
    chJ (z, b) = (chNrm z • (chNrm b)⁻¹ • (b.1, conj b.2), chNrm b • (chNrm z)⁻¹ • z) := by
  simp [chJ, chFlip, chSwap, chConj, chDir]

theorem chGood_psi (m : ℕ) : ChGood (chPsi m) (chPsiInv m) := by
  induction m with
  | zero => exact chGood_F.symm.comp chGood_swap
  | succ m ih => exact chGood_F.symm.comp (chGood_J.comp ih)

/-- The diagonal linear map of the pair with the given factors. -/
def chRot (a b c d : ℂ) (x : ChPair) : ChPair := ((a * x.1.1, b * x.1.2), (c * x.2.1, d * x.2.2))

theorem chNrm_rot {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (z : ℂ × ℂ) :
    chNrm (a * z.1, b * z.2) = chNrm z := by
  simp [chNrm, ha, hb]

theorem chDir_rot {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (z : ℂ × ℂ) :
    chDir (a * z.1, b * z.2) = (a * (chDir z).1, b * (chDir z).2) := by
  rw [chDir, chNrm_rot ha hb, chDir]
  ext <;> simp <;> ring

theorem chRot_mem {a b c d : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hd : ‖d‖ = 1)
    {x : ChPair} (hx : x ∈ chW) : chRot a b c d x ∈ chW := by
  refine ⟨chNrm_pos_iff.mp ?_, chNrm_pos_iff.mp ?_⟩
  · show 0 < chNrm (a * x.1.1, b * x.1.2)
    rw [chNrm_rot ha hb]
    exact chNrm_pos_iff.mpr hx.1
  · show 0 < chNrm (c * x.2.1, d * x.2.2)
    rw [chNrm_rot hc hd]
    exact chNrm_pos_iff.mpr hx.2

theorem chSwap_rot {a b c d : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hd : ‖d‖ = 1)
    (x : ChPair) : chSwap (chRot a b c d x) = chRot c d a b (chSwap x) := by
  show (chNrm (a * x.1.1, b * x.1.2) • chDir (c * x.2.1, d * x.2.2),
    chNrm (c * x.2.1, d * x.2.2) • chDir (a * x.1.1, b * x.1.2)) = _
  rw [chNrm_rot ha hb, chNrm_rot hc hd, chDir_rot ha hb, chDir_rot hc hd]
  ext <;> simp [chRot, chSwap] <;> ring

theorem chJ_rot {a b c d : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hd : ‖d‖ = 1)
    (x : ChPair) : chJ (chRot a b c d x) = chRot c (conj d) a b (chJ x) := by
  rw [chJ, chSwap_rot ha hb hc hd, chJ]
  simp [chFlip, chRot, chConj]

theorem chF_rot {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (x : ChPair) :
    chF (chRot a b (a * b) (conj b) x) = chRot a b (a * conj b) b (chF x) := by
  have h := clutch_mulVec_equivariant ha hb (chDir x.1).1 (chDir x.1).2 x.2.1 x.2.2
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  show ((a * x.1.1, b * x.1.2), chAct (chU (a * x.1.1, b * x.1.2))
    (a * b * x.2.1, conj b * x.2.2)) = _
  rw [chU, chDir_rot ha hb, chAct_eq]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · refine h0.trans ?_
    show _ = a * conj b * (chAct (chU x.1) x.2).1
    rw [chAct_eq]
    rfl
  · refine h1.trans ?_
    show _ = b * (chAct (chU x.1) x.2).2
    rw [chAct_eq]
    rfl

theorem chG_rot {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) {x : ChPair} (hx : x ∈ chW) :
    chG (chRot a b (a * conj b) b x) = chRot a b (a * b) (conj b) (chG x) := by
  have hx' : chG x ∈ chW := chGood_F.symm.mapsTo hx
  have hb' : ‖conj b‖ = 1 := by rw [Complex.norm_conj, hb]
  have hab : ‖a * b‖ = 1 := by rw [norm_mul, ha, hb, one_mul]
  have h := chF_rot ha hb (chG x)
  rw [chGood_F.right_inv x hx] at h
  rw [← h, chGood_F.left_inv _ (chRot_mem ha hb hab hb' hx')]

/-- Equivariance of the chain: the linear rotation with weights `(0, 1; 1, 1)` becomes the one with
weights `(m + 1, 1; m + 2, -1)`. -/
theorem chPsi_rot {c : ℂ} (hc : ‖c‖ = 1) (m : ℕ) {x : ChPair} (hx : x ∈ chW) :
    chPsi m (chRot 1 c c c x) = chRot (c ^ (m + 1)) c (c ^ (m + 2)) (conj c) (chPsi m x) := by
  have hc' : c * conj c = 1 := by rw [Complex.mul_conj', hc]; norm_num
  have hcc : ‖conj c‖ = 1 := by rw [Complex.norm_conj, hc]
  have hp : ∀ k : ℕ, ‖c ^ k‖ = 1 := fun k => by rw [norm_pow, hc, one_pow]
  have key : ∀ k : ℕ, c ^ (k + 1) * conj c = c ^ k := fun k => by
    rw [pow_succ, mul_assoc, hc', mul_one]
  have step : ∀ (k : ℕ) (y : ChPair), y ∈ chW → chG (chRot (c ^ (k + 1)) c (c ^ k) c y) =
      chRot (c ^ (k + 1)) c (c ^ (k + 2)) (conj c) (chG y) := by
    intro k y hy
    have h := chG_rot (hp (k + 1)) hc hy
    rw [key k, ← pow_succ] at h
    exact h
  induction m with
  | zero =>
    show chG (chSwap (chRot 1 c c c x)) = _
    rw [chSwap_rot norm_one hc hc hc]
    have h := step 0 _ (chGood_swap.mapsTo hx)
    rw [pow_zero, zero_add, pow_one] at h
    rw [h, zero_add, pow_one]
    rfl
  | succ m ih =>
    show chG (chJ (chPsi m (chRot 1 c c c x))) = _
    rw [ih, chJ_rot (hp _) hc (hp _) hcc, Complex.conj_conj]
    exact step (m + 1) _ (chGood_J.mapsTo ((chGood_psi m).mapsTo hx))

/-- The chain conjugates the linear rotation by angle `θ` to an explicit rotation. -/
theorem chPsi_rot_exp (θ : ℝ) (m : ℕ) {x : ChPair} (hx : x ∈ chW) :
    chPsi m (chRot 1 (Complex.exp (θ * Complex.I)) (Complex.exp (θ * Complex.I))
      (Complex.exp (θ * Complex.I)) x) =
    chRot (Complex.exp ((((m : ℝ) + 1) * θ : ℝ) * Complex.I)) (Complex.exp (θ * Complex.I))
      (Complex.exp ((((m : ℝ) + 2) * θ : ℝ) * Complex.I)) (Complex.exp (-(θ * Complex.I)))
      (chPsi m x) := by
  have e1 : Complex.exp ((((m : ℝ) + 1) * θ : ℝ) * Complex.I) =
      Complex.exp (θ * Complex.I) ^ (m + 1) := by
    rw [← Complex.exp_nat_mul]
    push_cast
    rw [mul_assoc]
  have e2 : Complex.exp ((((m : ℝ) + 2) * θ : ℝ) * Complex.I) =
      Complex.exp (θ * Complex.I) ^ (m + 2) := by
    rw [← Complex.exp_nat_mul]
    push_cast
    rw [mul_assoc]
  have e3 : Complex.exp (-(θ * Complex.I)) = conj (Complex.exp (θ * Complex.I)) := by
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
  rw [e1, e2, e3]
  exact chPsi_rot (Complex.norm_exp_ofReal_mul_I θ) m hx

/-- Gluing at the start of the chain. -/
theorem chF_psi_zero {x : ChPair} (hx : x ∈ chW) : chF (chPsi 0 x) = chSwap x :=
  chGood_F.right_inv _ (chGood_swap.mapsTo hx)

/-- Gluing of consecutive links of the chain. -/
theorem chF_psi_succ (m : ℕ) {x : ChPair} (hx : x ∈ chW) :
    chF (chPsi (m + 1) x) = chJ (chPsi m x) :=
  chGood_F.right_inv _ (chGood_J.mapsTo ((chGood_psi m).mapsTo hx))

/-! ### Homogeneity of the chain -/

/-- Scaling of both factors. -/
noncomputable def chScale (s t : ℝ) (x : ChPair) : ChPair := (s • x.1, t • x.2)

theorem chAct_smul (A : Matrix (Fin 2) (Fin 2) ℂ) (t : ℝ) (b : ℂ × ℂ) :
    chAct A (t • b) = t • chAct A b := by
  ext <;> simp [chAct] <;> ring

theorem chG_scale {s t : ℝ} (hs : 0 < s) (x : ChPair) :
    chG (chScale s t x) = chScale s t (chG x) := by
  show (s • x.1, chAct (star (chU (s • x.1))) (t • x.2)) = _
  rw [chU, chDir_smul hs, chAct_smul]
  rfl

theorem chF_scale {s t : ℝ} (hs : 0 < s) (x : ChPair) :
    chF (chScale s t x) = chScale s t (chF x) := by
  show (s • x.1, chAct (chU (s • x.1)) (t • x.2)) = _
  rw [chU, chDir_smul hs, chAct_smul]
  rfl

theorem chSwap_scale {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x : ChPair) :
    chSwap (chScale s t x) = chScale s t (chSwap x) := by
  show (chNrm (s • x.1) • chDir (t • x.2), chNrm (t • x.2) • chDir (s • x.1)) =
    (s • (chNrm x.1 • chDir x.2), t • (chNrm x.2 • chDir x.1))
  rw [chNrm_smul hs.le, chNrm_smul ht.le, chDir_smul hs, chDir_smul ht, mul_smul, mul_smul]

theorem chFlip_scale (s t : ℝ) (x : ChPair) :
    chFlip (chScale s t x) = chScale s t (chFlip x) := by
  simp [chFlip, chScale, chConj]

/-- The chain commutes with independent scalings of the two factors. -/
theorem chPsi_scale {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (m : ℕ) (x : ChPair) :
    chPsi m (chScale s t x) = chScale s t (chPsi m x) := by
  induction m with
  | zero =>
    show chG (chSwap (chScale s t x)) = _
    rw [chSwap_scale hs ht, chG_scale hs]
    rfl
  | succ m ih =>
    show chG (chFlip (chSwap (chPsi m (chScale s t x)))) = _
    rw [ih, chSwap_scale hs ht, chFlip_scale, chG_scale hs]
    rfl

/-! ### Maurer-Cartan form of the clutching map -/

/-- Entries of the clutching map as functions on the plane. -/
noncomputable def chEnt (i j : Fin 2) (w : ℂ × ℂ) : ℂ := clutch w.1 w.2 i j

/-- The Maurer-Cartan form `u⁻¹ du` of the clutching map. -/
noncomputable def chA (w v : ℂ × ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => ∑ k, conj (chEnt k i w) * fderiv ℝ (chEnt k j) w v

theorem contDiffAt_chEnt {w : ℂ × ℂ} (hw : w ≠ 0) (i j : Fin 2) : ContDiffAt ℝ ∞ (chEnt i j) w :=
  contDiffAt_clutch hw i j

theorem hasFDerivAt_chEnt {w : ℂ × ℂ} (hw : w ≠ 0) (i j : Fin 2) :
    HasFDerivAt (chEnt i j) (fderiv ℝ (chEnt i j) w) w :=
  ((contDiffAt_chEnt hw i j).differentiableAt (by simp)).hasFDerivAt

theorem chEnt_unitary {w : ℂ × ℂ} (hw : w ≠ 0) (i j : Fin 2) :
    ∑ k, conj (chEnt k i w) * chEnt k j w = if i = j then 1 else 0 := by
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp
    (Matrix.mem_specialUnitaryGroup_iff.mp (clutch_mem (w1 := w.1) (w2 := w.2) hw)).1) i) j
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  exact h

theorem chEnt_one_one (w : ℂ × ℂ) : chEnt 1 1 w = conj (chEnt 0 0 w) := by
  simp [chEnt, clutch, clutchMatrix]

theorem chEnt_one_zero (w : ℂ × ℂ) : chEnt 1 0 w = -conj (chEnt 0 1 w) := by
  simp [chEnt, clutch, clutchMatrix]

/-- The Maurer-Cartan form is skew-Hermitian. -/
theorem chA_skew {w : ℂ × ℂ} (hw : w ≠ 0) (v : ℂ × ℂ) (i j : Fin 2) :
    conj (chA w v j i) + chA w v i j = 0 := by
  have hs : ∀ a b : Fin 2, HasFDerivAt (fun w => conj (chEnt a b w))
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ (chEnt a b) w)) w := fun a b =>
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp w (hasFDerivAt_chEnt hw a b)
  have h1 := HasFDerivAt.fun_sum (u := Finset.univ) fun k _ =>
    (hs k i).mul (hasFDerivAt_chEnt hw k j)
  have h2 : HasFDerivAt (fun w => ∑ k, conj (chEnt k i w) * chEnt k j w)
      (0 : ℂ × ℂ →L[ℝ] ℂ) w := by
    refine (hasFDerivAt_const (if i = j then (1 : ℂ) else 0) w).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hw] with y hy
    exact chEnt_unitary hy i j
  have h3 := congrArg (fun L : ℂ × ℂ →L[ℝ] ℂ => L v) (h1.unique h2)
  simp [Fin.sum_univ_two] at h3
  simp [chA, Fin.sum_univ_two]
  linear_combination h3

/-- The Maurer-Cartan form is trace-free. -/
theorem chA_trace {w : ℂ × ℂ} (hw : w ≠ 0) (v : ℂ × ℂ) : chA w v 0 0 + chA w v 1 1 = 0 := by
  have h1 := chA_skew hw v 0 0
  have e : ∀ a b a' b' : Fin 2, ∀ s : ℂ, (∀ y, chEnt a b y = s * conj (chEnt a' b' y)) →
      fderiv ℝ (chEnt a b) w v = s * conj (fderiv ℝ (chEnt a' b') w v) := by
    intro a b a' b' s h
    have h2 : HasFDerivAt (chEnt a b)
        (s • (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ (chEnt a' b') w)) w := by
      rw [funext h]
      exact ((Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp w
        (hasFDerivAt_chEnt hw a' b')).const_mul s
    rw [h2.fderiv]
    simp
  have e1 := e 1 1 0 0 1 fun y => by rw [chEnt_one_one, one_mul]
  have e2 := e 1 0 0 1 (-1) fun y => by rw [chEnt_one_zero, neg_one_mul]
  simp [chA, Fin.sum_univ_two, e1, e2, chEnt_one_one, chEnt_one_zero] at h1 ⊢
  linear_combination h1

theorem isCompact_chSphere : IsCompact {w : ℂ × ℂ | chNrm w = 1} := by
  have hc : Continuous chNrm :=
    Real.continuous_sqrt.comp (((continuous_norm.comp continuous_fst).pow 2).add
      ((continuous_norm.comp continuous_snd).pow 2))
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_eq hc continuous_const) ?_
  refine (Metric.isBounded_closedBall (x := (0 : ℂ × ℂ)) (r := 1)).subset ?_
  intro w hw
  have h : ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 = 1 := Real.sqrt_eq_one.mp hw
  rw [mem_closedBall_zero_iff, Prod.norm_def]
  refine max_le ?_ ?_
  · nlinarith [norm_nonneg w.1, sq_nonneg ‖w.2‖]
  · nlinarith [norm_nonneg w.2, sq_nonneg ‖w.1‖]

/-- The Maurer-Cartan form is bounded on the unit sphere. -/
theorem chA_bound : ∃ C : ℝ, 0 < C ∧ ∀ w : ℂ × ℂ, chNrm w = 1 → ∀ (v : ℂ × ℂ) (i j : Fin 2),
    ‖chA w v i j‖ ≤ C * ‖v‖ := by
  have hne : ∀ w : ℂ × ℂ, chNrm w = 1 → w ≠ 0 := fun w hw =>
    chNrm_pos_iff.mp (by rw [hw]; exact one_pos)
  have hcont : ContinuousOn (fun w : ℂ × ℂ => ∑ i, ∑ j, ∑ k,
      ‖chEnt k i w‖ * ‖fderiv ℝ (chEnt k j) w‖) {w | chNrm w = 1} := by
    refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
      continuousOn_finsetSum _ fun k _ => fun w hw => ?_
    refine ContinuousAt.continuousWithinAt ?_
    exact (contDiffAt_chEnt (hne w hw) k i).continuousAt.norm.mul
      ((contDiffAt_chEnt (hne w hw) k j).continuousAt_fderiv (by simp)).norm
  obtain ⟨C, hC⟩ := isCompact_chSphere.exists_bound_of_continuousOn hcont
  refine ⟨max C 1, lt_max_of_lt_right one_pos, fun w hw v i j => ?_⟩
  have h1 : ‖chA w v i j‖ ≤ (∑ k, ‖chEnt k i w‖ * ‖fderiv ℝ (chEnt k j) w‖) * ‖v‖ := by
    rw [Finset.sum_mul]
    refine (norm_sum_le Finset.univ
      (fun k => conj (chEnt k i w) * fderiv ℝ (chEnt k j) w v)).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_mul, Complex.norm_conj, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((fderiv ℝ (chEnt k j) w).le_opNorm v) (norm_nonneg _)
  have hn : ∀ i j : Fin 2, 0 ≤ ∑ k, ‖chEnt k i w‖ * ‖fderiv ℝ (chEnt k j) w‖ := fun i j =>
    Finset.sum_nonneg fun k _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have h2 : (∑ k, ‖chEnt k i w‖ * ‖fderiv ℝ (chEnt k j) w‖) ≤
      ∑ i, ∑ j, ∑ k, ‖chEnt k i w‖ * ‖fderiv ℝ (chEnt k j) w‖ :=
    (Finset.single_le_sum (f := fun j => ∑ k, ‖chEnt k i w‖ * ‖fderiv ℝ (chEnt k j) w‖)
      (fun j _ => hn i j) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun i => ∑ j, ∑ k, ‖chEnt k i w‖ * ‖fderiv ℝ (chEnt k j) w‖)
      (fun i _ => Finset.sum_nonneg fun j _ => hn i j) (Finset.mem_univ i))
  exact h1.trans (mul_le_mul_of_nonneg_right
    (h2.trans ((le_abs_self _).trans ((hC w hw).trans (le_max_left _ _)))) (norm_nonneg _))

theorem chEnt_unitary' {w : ℂ × ℂ} (hw : w ≠ 0) (i j : Fin 2) :
    ∑ k, chEnt i k w * conj (chEnt j k w) = if i = j then 1 else 0 := by
  have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp
    (Matrix.mem_specialUnitaryGroup_iff.mp (clutch_mem (w1 := w.1) (w2 := w.2) hw)).1) i) j
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  exact h

/-- The defining equation `du = u A`. -/
theorem chEnt_mul_chA {w : ℂ × ℂ} (hw : w ≠ 0) (v : ℂ × ℂ) (i j : Fin 2) :
    ∑ k, chEnt i k w * chA w v k j = fderiv ℝ (chEnt i j) w v := by
  have h0 := chEnt_unitary' hw i 0
  have h1 := chEnt_unitary' hw i 1
  simp only [Fin.sum_univ_two] at h0 h1
  simp only [chA, Matrix.of_apply, Fin.sum_univ_two]
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, if_true, zero_ne_one, if_false] at h0 h1 ⊢
    linear_combination (fderiv ℝ (chEnt 0 j) w v) * h0 + (fderiv ℝ (chEnt 1 j) w v) * h1
  · simp only [Fin.mk_one, Fin.isValue, if_true, one_ne_zero, if_false] at h0 h1 ⊢
    linear_combination (fderiv ℝ (chEnt 0 j) w v) * h0 + (fderiv ℝ (chEnt 1 j) w v) * h1

/-- The derivative of `(w, q) ↦ u(w) q` is `u(w) (dq + A q)`. -/
theorem hasFDerivAt_clutch_act {x : ChPair} (hx : x.1 ≠ 0) (y : ChPair) :
    DifferentiableAt ℝ (fun x : ChPair => chAct (clutch x.1.1 x.1.2) x.2) x ∧
    fderiv ℝ (fun x : ChPair => chAct (clutch x.1.1 x.1.2) x.2) x y =
      chAct (clutch x.1.1 x.1.2) (y.2 + chAct (chA x.1 y.1) x.2) := by
  have hq1 : HasFDerivAt (fun x : ChPair => x.2.1)
      ((ContinuousLinearMap.fst ℝ ℂ ℂ).comp (ContinuousLinearMap.snd ℝ (ℂ × ℂ) (ℂ × ℂ))) x :=
    ((ContinuousLinearMap.fst ℝ ℂ ℂ).comp
      (ContinuousLinearMap.snd ℝ (ℂ × ℂ) (ℂ × ℂ))).hasFDerivAt
  have hq2 : HasFDerivAt (fun x : ChPair => x.2.2)
      ((ContinuousLinearMap.snd ℝ ℂ ℂ).comp (ContinuousLinearMap.snd ℝ (ℂ × ℂ) (ℂ × ℂ))) x :=
    ((ContinuousLinearMap.snd ℝ ℂ ℂ).comp
      (ContinuousLinearMap.snd ℝ (ℂ × ℂ) (ℂ × ℂ))).hasFDerivAt
  have he : ∀ i j : Fin 2, HasFDerivAt (fun x : ChPair => chEnt i j x.1)
      ((fderiv ℝ (chEnt i j) x.1).comp (ContinuousLinearMap.fst ℝ (ℂ × ℂ) (ℂ × ℂ))) x :=
    fun i j => (hasFDerivAt_chEnt hx i j).comp x hasFDerivAt_fst
  have h := (((he 0 0).mul hq1).add ((he 0 1).mul hq2)).prodMk
    (((he 1 0).mul hq1).add ((he 1 1).mul hq2))
  have h' : HasFDerivAt (fun x : ChPair => chAct (clutch x.1.1 x.1.2) x.2) _ x := h
  refine ⟨h'.differentiableAt, ?_⟩
  have m00 := chEnt_mul_chA hx y.1 0 0
  have m01 := chEnt_mul_chA hx y.1 0 1
  have m10 := chEnt_mul_chA hx y.1 1 0
  have m11 := chEnt_mul_chA hx y.1 1 1
  simp only [Fin.sum_univ_two] at m00 m01 m10 m11
  rw [h'.fderiv]
  refine Prod.ext ?_ ?_
  · simp [chAct, ← m00, ← m01]
    simp only [chEnt]
    ring
  · simp [chAct, ← m10, ← m11]
    simp only [chEnt]
    ring

/-- The Maurer-Cartan form depends smoothly on the point and the vector. -/
theorem contDiffAt_chA {x : ChPair} (hx : x.1 ≠ 0) (i j : Fin 2) :
    ContDiffAt ℝ ∞ (fun x : ChPair => chA x.1 x.2 i j) x := by
  have h : ∀ k, ContDiffAt ℝ ∞
      (fun x : ChPair => conj (chEnt k i x.1) * fderiv ℝ (chEnt k j) x.1 x.2) x := by
    intro k
    have h1 : ContDiffAt ℝ ∞ (fderiv ℝ (chEnt k j)) x.1 :=
      (contDiffAt_chEnt hx k j).fderiv_right (by simp)
    exact (Complex.conjCLE.contDiff.contDiffAt.comp x
      ((contDiffAt_chEnt hx k i).comp x contDiffAt_fst)).mul
      ((h1.comp x contDiffAt_fst).clm_apply contDiffAt_snd)
  show ContDiffAt ℝ ∞
    (fun x : ChPair => ∑ k, conj (chEnt k i x.1) * fderiv ℝ (chEnt k j) x.1 x.2) x
  exact ContDiffAt.sum fun k _ => h k

/-- Equivariance of the Maurer-Cartan form under diagonal rotations. -/
theorem chA_rot {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) {w : ℂ × ℂ} (hw : w ≠ 0) (v : ℂ × ℂ)
    (i j : Fin 2) : chA (a * w.1, b * w.2) (a * v.1, b * v.2) i j =
      ![a * b, conj b] i * ![conj a * conj b, b] j * chA w v i j := by
  have ha' : a * conj a = 1 := by rw [Complex.mul_conj', ha]; norm_num
  have hb' : b * conj b = 1 := by rw [Complex.mul_conj', hb]; norm_num
  have hw' : ((a * w.1, b * w.2) : ℂ × ℂ) ≠ 0 := by
    intro h
    have ha0 : a ≠ 0 := fun h => by simp [h] at ha
    have hb0 : b ≠ 0 := fun h => by simp [h] at hb
    have h1 : a * w.1 = 0 := congrArg Prod.fst h
    have h2 : b * w.2 = 0 := congrArg Prod.snd h
    exact hw (Prod.ext ((mul_eq_zero.mp h1).resolve_left ha0)
      ((mul_eq_zero.mp h2).resolve_left hb0))
  have e : ∀ k l : Fin 2, ∀ w : ℂ × ℂ, chEnt k l (a * w.1, b * w.2) =
      ![a * conj b, b] k * ![conj a * conj b, b] l * chEnt k l w := by
    intro k l w
    show clutch (a * w.1) (b * w.2) k l = _
    rw [clutch_equivariant ha hb, Matrix.mul_diagonal, Matrix.diagonal_mul, chEnt]
    ring
  have hR : HasFDerivAt (fun w : ℂ × ℂ => ((a * w.1, b * w.2) : ℂ × ℂ))
      ((a • ContinuousLinearMap.fst ℝ ℂ ℂ).prod (b • ContinuousLinearMap.snd ℝ ℂ ℂ)) w :=
    ((a • ContinuousLinearMap.fst ℝ ℂ ℂ).prod (b • ContinuousLinearMap.snd ℝ ℂ ℂ)).hasFDerivAt
  have d : ∀ k l : Fin 2, fderiv ℝ (chEnt k l) (a * w.1, b * w.2) (a * v.1, b * v.2) =
      ![a * conj b, b] k * ![conj a * conj b, b] l * fderiv ℝ (chEnt k l) w v := by
    intro k l
    have h1 := (hasFDerivAt_chEnt hw' k l).comp w hR
    have h2 := (hasFDerivAt_chEnt hw k l).const_mul (![a * conj b, b] k * ![conj a * conj b, b] l)
    have h3 := congrArg (fun L : ℂ × ℂ →L[ℝ] ℂ => L v)
      (h1.unique (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall (e k l))))
    exact h3
  have hl : ∀ k : Fin 2, conj (![a * conj b, b] k) * ![a * conj b, b] k = 1 := by
    intro k
    fin_cases k
    · simp
      linear_combination (b * conj b) * ha' + hb'
    · simp
      linear_combination hb'
  have hr : conj (![conj a * conj b, b] i) = ![a * b, conj b] i := by
    fin_cases i <;> simp
  simp only [chA, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [e, d, map_mul, map_mul, hr]
  linear_combination (![a * b, conj b] i * ![conj a * conj b, b] j * conj (chEnt k i w) *
    fderiv ℝ (chEnt k j) w v) * hl k

/-! ### The Maurer-Cartan form of the degree-zero extension -/

/-- The Maurer-Cartan form of `chU`, the clutching map read on directions. -/
noncomputable def chB (z v : ℂ × ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  chA (chDir z) (fderiv ℝ chDir z v)

theorem hasFDerivAt_chDir {z : ℂ × ℂ} (hz : z ≠ 0) :
    HasFDerivAt chDir (fderiv ℝ chDir z) z :=
  ((contDiffAt_chDir hz).differentiableAt (by simp)).hasFDerivAt

/-- The derivative of `F` is `(dz, U(z) (db + B b))`. -/
theorem fderiv_chF {x : ChPair} (hx : x.1 ≠ 0) (y : ChPair) :
    fderiv ℝ chF x y = (y.1, chAct (chU x.1) (y.2 + chAct (chB x.1 y.1) x.2)) := by
  have h1 : HasFDerivAt (fun x : ChPair => ((chDir x.1, x.2) : ChPair))
      (((fderiv ℝ chDir x.1).comp (ContinuousLinearMap.fst ℝ (ℂ × ℂ) (ℂ × ℂ))).prod
        (ContinuousLinearMap.snd ℝ (ℂ × ℂ) (ℂ × ℂ))) x :=
    ((hasFDerivAt_chDir hx).comp x hasFDerivAt_fst).prodMk hasFDerivAt_snd
  have h2 := fun y => hasFDerivAt_clutch_act (x := (chDir x.1, x.2)) (chDir_ne hx) y
  have h3 := (h2 0).1.hasFDerivAt.comp x h1
  have h4 : HasFDerivAt chF _ x := hasFDerivAt_fst.prodMk h3
  rw [h4.fderiv]
  exact Prod.ext rfl (h2 _).2

/-- The degree-zero extension has no radial derivative. -/
theorem fderiv_chDir_self {z : ℂ × ℂ} (hz : z ≠ 0) : fderiv ℝ chDir z z = 0 := by
  have h1 : HasDerivAt (fun t : ℝ => t • z) z 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const z
  have h0 : HasFDerivAt chDir (fderiv ℝ chDir z) ((1 : ℝ) • z) := by
    rw [one_smul]
    exact hasFDerivAt_chDir hz
  have h2 := h0.comp_hasDerivAt (1 : ℝ) h1
  have h3 : HasDerivAt (fun t : ℝ => chDir (t • z)) 0 1 := by
    refine (hasDerivAt_const (1 : ℝ) (chDir z)).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds (one_pos : (0 : ℝ) < 1)] with t ht
    exact chDir_smul ht z
  exact h2.unique h3

theorem chB_self {z : ℂ × ℂ} (hz : z ≠ 0) : chB z z = 0 := by
  rw [chB, fderiv_chDir_self hz]
  ext i j
  simp [chA]

/-- `F` acts on the fibre part of a tangent vector by an isometry of the shifted vector. -/
theorem chNrm_fderiv_chF {x : ChPair} (hx : x.1 ≠ 0) (y : ChPair) :
    chNrm (fderiv ℝ chF x y).2 = chNrm (y.2 + chAct (chB x.1 y.1) x.2) := by
  rw [fderiv_chF hx]
  exact chNrm_act (chU_mem hx) _

theorem contDiffAt_chB {x : ChPair} (hx : x.1 ≠ 0) (i j : Fin 2) :
    ContDiffAt ℝ ∞ (fun x : ChPair => chB x.1 x.2 i j) x := by
  have h1 : ContDiffAt ℝ ∞ (fderiv ℝ chDir) x.1 := (contDiffAt_chDir hx).fderiv_right (by simp)
  have h2 : ContDiffAt ℝ ∞ (fun x : ChPair => ((chDir x.1, fderiv ℝ chDir x.1 x.2) : ChPair)) x :=
    ((contDiffAt_chDir hx).comp x contDiffAt_fst).prodMk
      ((h1.comp x contDiffAt_fst).clm_apply contDiffAt_snd)
  exact (contDiffAt_chA (x := (chDir x.1, fderiv ℝ chDir x.1 x.2)) (chDir_ne hx) i j).comp x h2

/-! ### Reading in Euclidean space of dimension eight -/

/-- Real coordinates on the pairs. -/
noncomputable def chE : EuclideanSpace ℝ (Fin 8) ≃L[ℝ] ChPair :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => ((⟨x 0, x 1⟩, ⟨x 2, x 3⟩), (⟨x 4, x 5⟩, ⟨x 6, x 7⟩))
      invFun := fun y => !₂[y.1.1.re, y.1.1.im, y.1.2.re, y.1.2.im,
        y.2.1.re, y.2.1.im, y.2.2.re, y.2.2.im]
      map_add' := fun x y => rfl
      map_smul' := fun t x => by
        refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> apply Complex.ext <;> simp
      left_inv := fun x => by
        ext i
        fin_cases i <;> rfl
      right_inv := fun y => rfl }

theorem chE_apply (x : EuclideanSpace ℝ (Fin 8)) :
    chE x = ((⟨x 0, x 1⟩, ⟨x 2, x 3⟩), (⟨x 4, x 5⟩, ⟨x 6, x 7⟩)) := rfl

theorem chNrm_sq (z : ℂ × ℂ) : chNrm z ^ 2 = ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem norm_sq_chE (x : EuclideanSpace ℝ (Fin 8)) :
    ‖x‖ ^ 2 = chNrm (chE x).1 ^ 2 + chNrm (chE x).2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_eight, chNrm_sq, chNrm_sq, chE_apply]
  simp only [Complex.sq_norm, Complex.normSq_apply, Real.norm_eq_abs, sq_abs]
  ring

/-- The part of Euclidean space where both factors are nonzero. -/
noncomputable def chWE : Set (EuclideanSpace ℝ (Fin 8)) := chE ⁻¹' chW

theorem isOpen_chWE : IsOpen chWE := isOpen_chW.preimage chE.continuous

/-- The chain in real coordinates. -/
noncomputable def chPsiE (m : ℕ) (x : EuclideanSpace ℝ (Fin 8)) : EuclideanSpace ℝ (Fin 8) :=
  chE.symm (chPsi m (chE x))

/-- The inverse chain in real coordinates. -/
noncomputable def chPsiInvE (m : ℕ) (x : EuclideanSpace ℝ (Fin 8)) : EuclideanSpace ℝ (Fin 8) :=
  chE.symm (chPsiInv m (chE x))

theorem contDiffOn_chPsiE (m : ℕ) : ContDiffOn ℝ ∞ (chPsiE m) chWE :=
  chE.symm.contDiff.comp_contDiffOn
    ((chGood_psi m).smooth.comp chE.contDiff.contDiffOn fun _ hx => hx)

theorem contDiffOn_chPsiInvE (m : ℕ) : ContDiffOn ℝ ∞ (chPsiInvE m) chWE :=
  chE.symm.contDiff.comp_contDiffOn
    ((chGood_psi m).smooth'.comp chE.contDiff.contDiffOn fun _ hx => hx)

theorem bijOn_chPsiE (m : ℕ) : Set.BijOn (chPsiE m) chWE chWE := by
  refine Set.InvOn.bijOn (f' := chPsiInvE m) ⟨fun x hx => ?_, fun x hx => ?_⟩
    (fun x hx => ?_) (fun x hx => ?_)
  · show chE.symm (chPsiInv m (chE (chE.symm (chPsi m (chE x))))) = x
    rw [chE.apply_symm_apply, (chGood_psi m).left_inv _ hx, chE.symm_apply_apply]
  · show chE.symm (chPsi m (chE (chE.symm (chPsiInv m (chE x))))) = x
    rw [chE.apply_symm_apply, (chGood_psi m).right_inv _ hx, chE.symm_apply_apply]
  · show chE (chE.symm (chPsi m (chE x))) ∈ chW
    rw [chE.apply_symm_apply]
    exact (chGood_psi m).mapsTo hx
  · show chE (chE.symm (chPsiInv m (chE x))) ∈ chW
    rw [chE.apply_symm_apply]
    exact (chGood_psi m).symm.mapsTo hx

theorem chRot_rot {a b c d a' b' c' d' : ℂ} (ha : a' * a = 1) (hb : b' * b = 1) (hc : c' * c = 1)
    (hd : d' * d = 1) (x : ChPair) : chRot a' b' c' d' (chRot a b c d x) = x := by
  simp [chRot, ← mul_assoc, ha, hb, hc, hd]

/-- The diagonal rotation as a linear isometry of Euclidean space. -/
noncomputable def chRotE (a b c d : ℂ) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (hd : ‖d‖ = 1) : EuclideanSpace ℝ (Fin 8) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 8) where
  toFun x := chE.symm (chRot a b c d (chE x))
  invFun x := chE.symm (chRot (conj a) (conj b) (conj c) (conj d) (chE x))
  map_add' x y := by
    rw [← map_add, map_add chE]
    congr 1
    simp only [chRot, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk, mul_add]
  map_smul' t x := by
    rw [RingHom.id_apply, ← map_smul, map_smul chE]
    congr 1
    simp only [chRot, Prod.smul_fst, Prod.smul_snd, Prod.smul_mk, mul_smul_comm]
  left_inv x := by
    have h : ∀ a : ℂ, ‖a‖ = 1 → conj a * a = 1 := fun a ha => by
      rw [Complex.conj_mul', ha]; norm_num
    show chE.symm (chRot _ _ _ _ (chE (chE.symm (chRot a b c d (chE x))))) = x
    rw [chE.apply_symm_apply, chRot_rot (h a ha) (h b hb) (h c hc) (h d hd), chE.symm_apply_apply]
  right_inv x := by
    have h : ∀ a : ℂ, ‖a‖ = 1 → a * conj a = 1 := fun a ha => by
      rw [Complex.mul_conj', ha]; norm_num
    show chE.symm (chRot a b c d (chE (chE.symm (chRot _ _ _ _ (chE x))))) = x
    rw [chE.apply_symm_apply, chRot_rot (h a ha) (h b hb) (h c hc) (h d hd), chE.symm_apply_apply]
  norm_map' x := by
    show ‖chE.symm (chRot a b c d (chE x))‖ = ‖x‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_chE, norm_sq_chE,
      chE.apply_symm_apply]
    show chNrm (a * _, b * _) ^ 2 + chNrm (c * _, d * _) ^ 2 = _
    rw [chNrm_rot ha hb, chNrm_rot hc hd]

/-! ### The link metrics and their gluing along the chain -/

/-- The link metric with shear parameter `s`, as a quadratic form in the tangent vector `y` at `x`,
read on the unit directions of the two factors. -/
noncomputable def chQ (s : ℝ) (x y : ChPair) : ℝ :=
  chNrm (fderiv ℝ chDir x.1 y.1) ^ 2 +
    chNrm (fderiv ℝ chDir x.2 y.2 + s • chAct (chB x.1 y.1) (chDir x.2)) ^ 2

theorem ChGood.hasFDerivAt {f g : ChPair → ChPair} (h : ChGood f g) {x : ChPair} (hx : x ∈ chW) :
    HasFDerivAt f (fderiv ℝ f x) x :=
  ((h.smooth.contDiffAt (isOpen_chW.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt

theorem chDir_act {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A ∈ Matrix.unitaryGroup (Fin 2) ℂ)
    (b : ℂ × ℂ) : chDir (chAct A b) = chAct A (chDir b) := by
  rw [chDir, chNrm_act hA, chDir, chAct_smul]

/-- The sheared link metric with parameter one is the pullback of the product by `F`. -/
theorem chQ_one_eq {x : ChPair} (hx : x ∈ chW) (y : ChPair) :
    chQ 1 x y = chQ 0 (chF x) (fderiv ℝ chF x y) := by
  have e1 : (fderiv ℝ chF x y).1 = y.1 := by rw [fderiv_chF hx.1]
  have e2 : fderiv ℝ chDir (chF x).2 (fderiv ℝ chF x y).2 =
      chAct (chU x.1) (fderiv ℝ chDir x.2 y.2 + chAct (chB x.1 y.1) (chDir x.2)) := by
    have hk : HasFDerivAt (fun x : ChPair => ((x.1, chDir x.2) : ChPair))
        ((ContinuousLinearMap.fst ℝ (ℂ × ℂ) (ℂ × ℂ)).prod
          ((fderiv ℝ chDir x.2).comp (ContinuousLinearMap.snd ℝ (ℂ × ℂ) (ℂ × ℂ)))) x :=
      hasFDerivAt_fst.prodMk ((hasFDerivAt_chDir hx.2).comp x hasFDerivAt_snd)
    have hkx : ((x.1, chDir x.2) : ChPair) ∈ chW := ⟨hx.1, chDir_ne hx.2⟩
    have h0 := HasFDerivAt.comp (g := chF) x (chGood_F.hasFDerivAt hkx) hk
    have h1 := h0.snd
    have h2 := (hasFDerivAt_chDir (chGood_F.mapsTo hx).2).comp x (chGood_F.hasFDerivAt hx).snd
    have ev : (fun x : ChPair => chDir (chF x).2) =ᶠ[nhds x]
        (fun x : ChPair => (chF (x.1, chDir x.2)).2) := by
      filter_upwards [isOpen_chW.mem_nhds hx] with z hz
      exact chDir_act (chU_mem hz.1) z.2
    have h3 := congrArg (fun L : ChPair →L[ℝ] ℂ × ℂ => L y)
      (h2.unique (h1.congr_of_eventuallyEq ev))
    refine h3.trans ?_
    show (fderiv ℝ chF (x.1, chDir x.2) (y.1, fderiv ℝ chDir x.2 y.2)).2 = _
    rw [fderiv_chF hkx.1]
  rw [chQ, chQ, e2, e1, zero_smul, add_zero, one_smul, chNrm_act (chU_mem hx.1)]
  rfl

theorem chQ_zero (x y : ChPair) :
    chQ 0 x y = chNrm (fderiv ℝ chDir x.1 y.1) ^ 2 + chNrm (fderiv ℝ chDir x.2 y.2) ^ 2 := by
  rw [chQ, zero_smul, add_zero]

/-- A map which exchanges the unit directions up to linear maps preserving the length is an
isometry of the product link metric. -/
theorem chQ_zero_of_dir {f g : ChPair → ChPair} (h : ChGood f g) (L : ℂ × ℂ →L[ℝ] ℂ × ℂ)
    (hL : ∀ v, chNrm (L v) = chNrm v) (h1 : ∀ x ∈ chW, chDir (f x).1 = L (chDir x.2))
    (h2 : ∀ x ∈ chW, chDir (f x).2 = chDir x.1) {x : ChPair} (hx : x ∈ chW) (y : ChPair) :
    chQ 0 (f x) (fderiv ℝ f x y) = chQ 0 x y := by
  have hfx := h.mapsTo hx
  have a1 := (hasFDerivAt_chDir hfx.1).comp x (h.hasFDerivAt hx).fst
  have a2 := (hasFDerivAt_chDir hfx.2).comp x (h.hasFDerivAt hx).snd
  have b1 := L.hasFDerivAt.comp x ((hasFDerivAt_chDir hx.2).comp x (hasFDerivAt_id x).snd)
  have b2 := (hasFDerivAt_chDir hx.1).comp x (hasFDerivAt_id x).fst
  have ev1 : (fun x : ChPair => chDir (f x).1) =ᶠ[nhds x] (fun x : ChPair => L (chDir x.2)) := by
    filter_upwards [isOpen_chW.mem_nhds hx] with z hz
    exact h1 z hz
  have ev2 : (fun x : ChPair => chDir (f x).2) =ᶠ[nhds x] (fun x : ChPair => chDir x.1) := by
    filter_upwards [isOpen_chW.mem_nhds hx] with z hz
    exact h2 z hz
  have c1 : fderiv ℝ chDir (f x).1 (fderiv ℝ f x y).1 = L (fderiv ℝ chDir x.2 y.2) :=
    congrArg (fun M : ChPair →L[ℝ] ℂ × ℂ => M y) (a1.unique (b1.congr_of_eventuallyEq ev1))
  have c2 : fderiv ℝ chDir (f x).2 (fderiv ℝ f x y).2 = fderiv ℝ chDir x.1 y.1 :=
    congrArg (fun M : ChPair →L[ℝ] ℂ × ℂ => M y) (a2.unique (b2.congr_of_eventuallyEq ev2))
  rw [chQ_zero, chQ_zero, c1, c2, hL, add_comm]

theorem chDir_swap_fst {x : ChPair} (hx : x ∈ chW) : chDir (chSwap x).1 = chDir x.2 := by
  show chDir (chNrm x.1 • chDir x.2) = _
  rw [chDir_smul (chNrm_pos_iff.mpr hx.1), chDir_dir hx.2]

theorem chDir_swap_snd {x : ChPair} (hx : x ∈ chW) : chDir (chSwap x).2 = chDir x.1 := by
  show chDir (chNrm x.2 • chDir x.1) = _
  rw [chDir_smul (chNrm_pos_iff.mpr hx.2), chDir_dir hx.1]

theorem chQ_zero_swap {x : ChPair} (hx : x ∈ chW) (y : ChPair) :
    chQ 0 (chSwap x) (fderiv ℝ chSwap x y) = chQ 0 x y :=
  chQ_zero_of_dir chGood_swap (ContinuousLinearMap.id ℝ (ℂ × ℂ)) (fun _ => rfl)
    (fun _ hz => chDir_swap_fst hz) (fun _ hz => chDir_swap_snd hz) hx y

theorem chDir_conj (z : ℂ × ℂ) : chDir (chConj z) = chConj (chDir z) := by
  rw [chDir, chNrm_conj, chDir]
  simp [chConj]

/-- `J` is an isometry of the product link metric. -/
theorem chQ_zero_J {x : ChPair} (hx : x ∈ chW) (y : ChPair) :
    chQ 0 (chJ x) (fderiv ℝ chJ x y) = chQ 0 x y :=
  chQ_zero_of_dir chGood_J ((ContinuousLinearMap.fst ℝ ℂ ℂ).prod
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (ContinuousLinearMap.snd ℝ ℂ ℂ)))
    (fun v => chNrm_conj v)
    (fun z hz => by
      show chDir (chConj (chSwap z).1) = chConj (chDir z.2)
      rw [chDir_conj, chDir_swap_fst hz])
    (fun z hz => chDir_swap_snd hz) hx y

/-- Gluing at the start: the first link starts at the product metric. -/
theorem chQ_glue_zero {x : ChPair} (hx : x ∈ chW) (y : ChPair) :
    chQ 1 (chPsi 0 x) (fderiv ℝ (chPsi 0) x y) = chQ 0 x y := by
  have hp := (chGood_psi 0).mapsTo hx
  have h1 := (chGood_F.hasFDerivAt hp).comp x ((chGood_psi 0).hasFDerivAt hx)
  have ev : chSwap =ᶠ[nhds x] (chF ∘ chPsi 0) := by
    filter_upwards [isOpen_chW.mem_nhds hx] with z hz
    exact (chF_psi_zero hz).symm
  have h2 : fderiv ℝ chF (chPsi 0 x) (fderiv ℝ (chPsi 0) x y) = fderiv ℝ chSwap x y :=
    congrArg (fun M : ChPair →L[ℝ] ChPair => M y)
      ((h1.congr_of_eventuallyEq ev).unique (chGood_swap.hasFDerivAt hx))
  rw [chQ_one_eq hp, h2, chF_psi_zero hx, chQ_zero_swap hx]

/-- Gluing of consecutive links: `Ψ (m+1) ^* g_1 = Ψ m ^* g_0`. -/
theorem chQ_glue_succ (m : ℕ) {x : ChPair} (hx : x ∈ chW) (y : ChPair) :
    chQ 1 (chPsi (m + 1) x) (fderiv ℝ (chPsi (m + 1)) x y) =
      chQ 0 (chPsi m x) (fderiv ℝ (chPsi m) x y) := by
  have hp := (chGood_psi (m + 1)).mapsTo hx
  have hm := (chGood_psi m).mapsTo hx
  have h1 := (chGood_F.hasFDerivAt hp).comp x ((chGood_psi (m + 1)).hasFDerivAt hx)
  have h3 := (chGood_J.hasFDerivAt hm).comp x ((chGood_psi m).hasFDerivAt hx)
  have ev : (chJ ∘ chPsi m) =ᶠ[nhds x] (chF ∘ chPsi (m + 1)) := by
    filter_upwards [isOpen_chW.mem_nhds hx] with z hz
    exact (chF_psi_succ m hz).symm
  have h2 : fderiv ℝ chF (chPsi (m + 1) x) (fderiv ℝ (chPsi (m + 1)) x y) =
      fderiv ℝ chJ (chPsi m x) (fderiv ℝ (chPsi m) x y) :=
    congrArg (fun M : ChPair →L[ℝ] ChPair => M y)
      ((h1.congr_of_eventuallyEq ev).unique h3)
  rw [chQ_one_eq hp, h2, chF_psi_succ m hx, chQ_zero_J hm]

/-! ### Further facts on the form on directions -/

theorem chB_skew {z : ℂ × ℂ} (hz : z ≠ 0) (v : ℂ × ℂ) (i j : Fin 2) :
    conj (chB z v j i) + chB z v i j = 0 :=
  chA_skew (chDir_ne hz) _ i j

theorem chB_trace {z : ℂ × ℂ} (hz : z ≠ 0) (v : ℂ × ℂ) : chB z v 0 0 + chB z v 1 1 = 0 :=
  chA_trace (chDir_ne hz) _

theorem chB_bound : ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ × ℂ, z ≠ 0 → ∀ (v : ℂ × ℂ) (i j : Fin 2),
    ‖chB z v i j‖ ≤ C * ‖fderiv ℝ chDir z v‖ := by
  obtain ⟨C, hC, h⟩ := chA_bound
  exact ⟨C, hC, fun z hz v i j => h _ (chNrm_dir hz) _ i j⟩

/-- The derivative of the direction map commutes with diagonal rotations. -/
theorem fderiv_chDir_rot {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) {z : ℂ × ℂ} (hz : z ≠ 0)
    (v : ℂ × ℂ) : fderiv ℝ chDir (a * z.1, b * z.2) (a * v.1, b * v.2) =
      (a * (fderiv ℝ chDir z v).1, b * (fderiv ℝ chDir z v).2) := by
  have hz' : ((a * z.1, b * z.2) : ℂ × ℂ) ≠ 0 :=
    chNrm_pos_iff.mp (by rw [chNrm_rot ha hb]; exact chNrm_pos_iff.mpr hz)
  have hR : ∀ w : ℂ × ℂ, HasFDerivAt (fun w : ℂ × ℂ => ((a * w.1, b * w.2) : ℂ × ℂ))
      ((a • ContinuousLinearMap.fst ℝ ℂ ℂ).prod (b • ContinuousLinearMap.snd ℝ ℂ ℂ)) w := fun w =>
    ((a • ContinuousLinearMap.fst ℝ ℂ ℂ).prod (b • ContinuousLinearMap.snd ℝ ℂ ℂ)).hasFDerivAt
  have h1 := HasFDerivAt.comp (g := chDir) z (hasFDerivAt_chDir hz') (hR z)
  have h2 := (hR (chDir z)).comp z (hasFDerivAt_chDir hz)
  exact congrArg (fun L : ℂ × ℂ →L[ℝ] ℂ × ℂ => L v)
    (h1.unique (h2.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w => chDir_rot ha hb w)))

theorem chB_rot {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) {z : ℂ × ℂ} (hz : z ≠ 0) (v : ℂ × ℂ)
    (i j : Fin 2) : chB (a * z.1, b * z.2) (a * v.1, b * v.2) i j =
      ![a * b, conj b] i * ![conj a * conj b, b] j * chB z v i j := by
  rw [chB, fderiv_chDir_rot ha hb hz, chDir_rot ha hb, chA_rot ha hb (chDir_ne hz)]
  rfl

/-- Every link metric is invariant under the rotations with weights `(a, b; a b, b⁻¹)`. -/
theorem chQ_rot {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (s : ℝ) {x : ChPair} (hx : x ∈ chW)
    (y : ChPair) :
    chQ s (chRot a b (a * b) (conj b) x) (chRot a b (a * b) (conj b) y) = chQ s x y := by
  have ha' : a * conj a = 1 := by rw [Complex.mul_conj', ha]; norm_num
  have hb' : b * conj b = 1 := by rw [Complex.mul_conj', hb]; norm_num
  have hbc : ‖conj b‖ = 1 := by rw [Complex.norm_conj, hb]
  have hab : ‖a * b‖ = 1 := by rw [norm_mul, ha, hb, one_mul]
  have e : ∀ q : ℂ × ℂ, chAct (chB (a * x.1.1, b * x.1.2) (a * y.1.1, b * y.1.2))
      (a * b * q.1, conj b * q.2) =
      (a * b * (chAct (chB x.1 y.1) q).1, conj b * (chAct (chB x.1 y.1) q).2) := by
    intro q
    simp only [chAct, chB_rot ha hb hx.1]
    refine Prod.ext ?_ ?_
    · simp
      linear_combination (a * b * chB x.1 y.1 0 0 * q.1 * (b * conj b)) * ha' +
        (a * b * chB x.1 y.1 0 0 * q.1 + a * b * chB x.1 y.1 0 1 * q.2) * hb'
    · simp
      linear_combination (conj b * chB x.1 y.1 1 0 * q.1 * (b * conj b)) * ha' +
        (conj b * chB x.1 y.1 1 0 * q.1 + conj b * chB x.1 y.1 1 1 * q.2) * hb'
  show chNrm (fderiv ℝ chDir (a * x.1.1, b * x.1.2) (a * y.1.1, b * y.1.2)) ^ 2 +
    chNrm (fderiv ℝ chDir (a * b * x.2.1, conj b * x.2.2) (a * b * y.2.1, conj b * y.2.2) +
      s • chAct (chB (a * x.1.1, b * x.1.2) (a * y.1.1, b * y.1.2))
        (chDir (a * b * x.2.1, conj b * x.2.2))) ^ 2 = _
  rw [fderiv_chDir_rot ha hb hx.1, fderiv_chDir_rot hab hbc hx.2, chDir_rot hab hbc, e,
    chNrm_rot ha hb]
  have e2 : ∀ p q : ℂ × ℂ, ((a * b * p.1, conj b * p.2) : ℂ × ℂ) + s • (a * b * q.1, conj b * q.2) =
      (a * b * (p + s • q).1, conj b * (p + s • q).2) := by
    intro p q
    ext <;> simp <;> ring
  rw [e2, chNrm_rot hab hbc]
  rfl

/-! ### The invariant path of link metrics on the fixed space -/

/-- The link metrics pulled back by the chain. -/
noncomputable def chP (m : ℕ) (s : ℝ) (x y : ChPair) : ℝ :=
  chQ s (chPsi m x) (fderiv ℝ (chPsi m) x y)

/-- The first piece of the path starts at the product metric. -/
theorem chP_zero_one {x : ChPair} (hx : x ∈ chW) (y : ChPair) : chP 0 1 x y = chQ 0 x y :=
  chQ_glue_zero hx y

/-- Consecutive pieces of the path fit together. -/
theorem chP_succ_one (m : ℕ) {x : ChPair} (hx : x ∈ chW) (y : ChPair) :
    chP (m + 1) 1 x y = chP m 0 x y :=
  chQ_glue_succ m hx y

theorem hasFDerivAt_chRot (a b c d : ℂ) (x : ChPair) :
    ∃ L : ChPair →L[ℝ] ChPair, (∀ y, L y = chRot a b c d y) ∧
      HasFDerivAt (chRot a b c d) L x := by
  let L : ChPair →L[ℝ] ChPair :=
    ((a • ContinuousLinearMap.fst ℝ ℂ ℂ).prod (b • ContinuousLinearMap.snd ℝ ℂ ℂ)).prodMap
      ((c • ContinuousLinearMap.fst ℝ ℂ ℂ).prod (d • ContinuousLinearMap.snd ℝ ℂ ℂ))
  exact ⟨L, fun y => rfl, L.hasFDerivAt⟩

/-- The derivative of the chain commutes with the rotations. -/
theorem fderiv_chPsi_rot {c : ℂ} (hc : ‖c‖ = 1) (m : ℕ) {x : ChPair} (hx : x ∈ chW)
    (y : ChPair) : fderiv ℝ (chPsi m) (chRot 1 c c c x) (chRot 1 c c c y) =
      chRot (c ^ (m + 1)) c (c ^ (m + 2)) (conj c) (fderiv ℝ (chPsi m) x y) := by
  obtain ⟨L, hL, hL'⟩ := hasFDerivAt_chRot 1 c c c x
  obtain ⟨K, hK, hK'⟩ := hasFDerivAt_chRot (c ^ (m + 1)) c (c ^ (m + 2)) (conj c) (chPsi m x)
  have h1 := HasFDerivAt.comp (g := chPsi m) x
    ((chGood_psi m).hasFDerivAt (chRot_mem norm_one hc hc hc hx)) hL'
  have h2 := hK'.comp x ((chGood_psi m).hasFDerivAt hx)
  have ev : (chPsi m ∘ chRot 1 c c c) =ᶠ[nhds x]
      (chRot (c ^ (m + 1)) c (c ^ (m + 2)) (conj c) ∘ chPsi m) := by
    filter_upwards [isOpen_chW.mem_nhds hx] with z hz
    exact chPsi_rot hc m hz
  have h3 := congrArg (fun M : ChPair →L[ℝ] ChPair => M y)
    (h1.unique (h2.congr_of_eventuallyEq ev))
  rw [← hL y, ← hK]
  exact h3

/-- All metrics of the path are invariant under the same linear rotation. -/
theorem chP_rot {c : ℂ} (hc : ‖c‖ = 1) (m : ℕ) (s : ℝ) {x : ChPair} (hx : x ∈ chW)
    (y : ChPair) : chP m s (chRot 1 c c c x) (chRot 1 c c c y) = chP m s x y := by
  have hp : ‖c ^ (m + 1)‖ = 1 := by rw [norm_pow, hc, one_pow]
  have h := chQ_rot hp hc s ((chGood_psi m).mapsTo hx) (fderiv ℝ (chPsi m) x y)
  rw [← pow_succ] at h
  rw [chP, chPsi_rot hc m hx, fderiv_chPsi_rot hc m hx]
  exact h

/-! ### Smoothness and kernel of the link metrics -/

theorem contDiff_chNrm_sq : ContDiff ℝ ∞ (fun z : ℂ × ℂ => chNrm z ^ 2) := by
  have h : (fun z : ℂ × ℂ => chNrm z ^ 2) = fun z => ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 :=
    funext fun z => Real.sq_sqrt (by positivity)
  rw [h]
  exact (contDiff_fst.norm_sq ℝ).add (contDiff_snd.norm_sq ℝ)

/-- The link metrics depend smoothly on the parameter, the point and the vector. -/
theorem contDiffAt_chQ {p : ℝ × ChPair × ChPair} (hp : p.2.1 ∈ chW) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ChPair × ChPair => chQ p.1 p.2.1 p.2.2) p := by
  have hz : ContDiffAt ℝ ∞ (fun p : ℝ × ChPair × ChPair => p.2.1.1) p :=
    (contDiff_fst.comp (contDiff_fst.comp contDiff_snd)).contDiffAt
  have hb : ContDiffAt ℝ ∞ (fun p : ℝ × ChPair × ChPair => p.2.1.2) p :=
    (contDiff_snd.comp (contDiff_fst.comp contDiff_snd)).contDiffAt
  have hv : ContDiffAt ℝ ∞ (fun p : ℝ × ChPair × ChPair => p.2.2.1) p :=
    (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)).contDiffAt
  have hw : ContDiffAt ℝ ∞ (fun p : ℝ × ChPair × ChPair => p.2.2.2) p :=
    (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).contDiffAt
  have d1 : ContDiffAt ℝ ∞ (fderiv ℝ chDir) p.2.1.1 :=
    (contDiffAt_chDir hp.1).fderiv_right (by simp)
  have d2 : ContDiffAt ℝ ∞ (fderiv ℝ chDir) p.2.1.2 :=
    (contDiffAt_chDir hp.2).fderiv_right (by simp)
  have h1 := ContDiffAt.clm_apply (ContDiffAt.comp (g := fderiv ℝ chDir) p d1 hz) hv
  have h2 := ContDiffAt.clm_apply (ContDiffAt.comp (g := fderiv ℝ chDir) p d2 hb) hw
  have h3 := ContDiffAt.comp (g := chDir) p (contDiffAt_chDir hp.2) hb
  have hB : ∀ i j : Fin 2, ContDiffAt ℝ ∞
      (fun p : ℝ × ChPair × ChPair => chB p.2.1.1 p.2.2.1 i j) p := fun i j =>
    ContDiffAt.comp (g := fun x : ChPair => chB x.1 x.2 i j) p
      (contDiffAt_chB (x := (p.2.1.1, p.2.2.1)) hp.1 i j) (hz.prodMk hv)
  have h4 : ContDiffAt ℝ ∞ (fun p : ℝ × ChPair × ChPair =>
      chAct (chB p.2.1.1 p.2.2.1) (chDir p.2.1.2)) p :=
    (((hB 0 0).mul h3.fst).add ((hB 0 1).mul h3.snd)).prodMk
      (((hB 1 0).mul h3.fst).add ((hB 1 1).mul h3.snd))
  have h5 := contDiff_chNrm_sq.contDiffAt.comp p h1
  have h6 := contDiff_chNrm_sq.contDiffAt.comp p (h2.add (contDiffAt_fst.smul h4))
  exact h5.add h6

theorem chNrm_eq_zero_iff {z : ℂ × ℂ} : chNrm z = 0 ↔ z = 0 := by
  constructor
  · intro h
    by_contra hz
    exact (chNrm_pos_iff.mpr hz).ne' h
  · rintro rfl
    simp [chNrm]

/-- The kernel of each link metric consists of the radial directions. -/
theorem chQ_eq_zero_iff (s : ℝ) (x y : ChPair) :
    chQ s x y = 0 ↔ fderiv ℝ chDir x.1 y.1 = 0 ∧ fderiv ℝ chDir x.2 y.2 = 0 := by
  have hA : fderiv ℝ chDir x.1 y.1 = 0 → chAct (chB x.1 y.1) (chDir x.2) = 0 := by
    intro h
    rw [chB, h]
    simp [chAct, chA]
  rw [chQ, add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _), sq_eq_zero_iff, sq_eq_zero_iff,
    chNrm_eq_zero_iff, chNrm_eq_zero_iff]
  constructor
  · rintro ⟨h1, h2⟩
    rw [hA h1, smul_zero, add_zero] at h2
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by rw [hA h1, h2, smul_zero, add_zero]⟩

/-! ### Radial decomposition of the flat metric -/

theorem hasFDerivAt_chNrm {z : ℂ × ℂ} (hz : z ≠ 0) :
    HasFDerivAt chNrm (fderiv ℝ chNrm z) z :=
  ((contDiffAt_chNrm hz).differentiableAt (by simp)).hasFDerivAt

/-- A tangent vector is the sum of its radial and spherical parts. -/
theorem ch_decomp {z : ℂ × ℂ} (hz : z ≠ 0) (v : ℂ × ℂ) :
    v = chNrm z • fderiv ℝ chDir z v + fderiv ℝ chNrm z v • chDir z := by
  have h1 := (hasFDerivAt_chNrm hz).smul (hasFDerivAt_chDir hz)
  have ev : (fun z : ℂ × ℂ => z) =ᶠ[nhds z] fun z => chNrm z • chDir z := by
    filter_upwards [isOpen_ne.mem_nhds hz] with y hy
    exact (chNrm_smul_dir y hy).symm
  exact congrArg (fun L : ℂ × ℂ →L[ℝ] ℂ × ℂ => L v)
    ((hasFDerivAt_id z).unique (h1.congr_of_eventuallyEq ev))

/-- The spherical part is orthogonal to the direction. -/
theorem ch_orth {z : ℂ × ℂ} (hz : z ≠ 0) (v : ℂ × ℂ) :
    inner ℝ (chDir z).1 (fderiv ℝ chDir z v).1 + inner ℝ (chDir z).2 (fderiv ℝ chDir z v).2 = 0 := by
  have h1 := (hasFDerivAt_chDir hz).fst.norm_sq.add (hasFDerivAt_chDir hz).snd.norm_sq
  have ev : (fun _ : ℂ × ℂ => (1 : ℝ)) =ᶠ[nhds z]
      fun z => ‖(chDir z).1‖ ^ 2 + ‖(chDir z).2‖ ^ 2 := by
    filter_upwards [isOpen_ne.mem_nhds hz] with y hy
    have h := chNrm_dir hy
    exact (Real.sqrt_eq_one.mp h).symm
  have h2 := congrArg (fun L : ℂ × ℂ →L[ℝ] ℝ => L v)
    ((hasFDerivAt_const (1 : ℝ) z).unique (h1.congr_of_eventuallyEq ev))
  simp at h2
  simp only [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  linarith

/-- The flat metric in polar form. -/
theorem chNrm_sq_polar {z : ℂ × ℂ} (hz : z ≠ 0) (v : ℂ × ℂ) :
    chNrm v ^ 2 = fderiv ℝ chNrm z v ^ 2 + chNrm z ^ 2 * chNrm (fderiv ℝ chDir z v) ^ 2 := by
  have hsq : ∀ z : ℂ × ℂ, chNrm z ^ 2 = ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 := fun z =>
    Real.sq_sqrt (by positivity)
  have ho := ch_orth hz v
  have hd : ‖(chDir z).1‖ ^ 2 + ‖(chDir z).2‖ ^ 2 = 1 := Real.sqrt_eq_one.mp (chNrm_dir hz)
  have e1 : v.1 = chNrm z • (fderiv ℝ chDir z v).1 + fderiv ℝ chNrm z v • (chDir z).1 :=
    congrArg Prod.fst (ch_decomp hz v)
  have e2 : v.2 = chNrm z • (fderiv ℝ chDir z v).2 + fderiv ℝ chNrm z v • (chDir z).2 :=
    congrArg Prod.snd (ch_decomp hz v)
  have f1 : ‖v.1‖ ^ 2 = chNrm z ^ 2 * ‖(fderiv ℝ chDir z v).1‖ ^ 2 +
      2 * (chNrm z * fderiv ℝ chNrm z v * inner ℝ (chDir z).1 (fderiv ℝ chDir z v).1) +
      fderiv ℝ chNrm z v ^ 2 * ‖(chDir z).1‖ ^ 2 := by
    conv_lhs => rw [e1]
    rw [norm_add_sq_real, norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm]
    ring
  have f2 : ‖v.2‖ ^ 2 = chNrm z ^ 2 * ‖(fderiv ℝ chDir z v).2‖ ^ 2 +
      2 * (chNrm z * fderiv ℝ chNrm z v * inner ℝ (chDir z).2 (fderiv ℝ chDir z v).2) +
      fderiv ℝ chNrm z v ^ 2 * ‖(chDir z).2‖ ^ 2 := by
    conv_lhs => rw [e2]
    rw [norm_add_sq_real, norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm]
    ring
  rw [hsq v, hsq (fderiv ℝ chDir z v), f1, f2]
  linear_combination 2 * chNrm z * fderiv ℝ chNrm z v * ho + fderiv ℝ chNrm z v ^ 2 * hd

/-- Equivariance of the chain in real coordinates. -/
theorem chPsiE_rot {c : ℂ} (hc : ‖c‖ = 1) (m : ℕ) (h1 : ‖c ^ (m + 1)‖ = 1)
    (h2 : ‖c ^ (m + 2)‖ = 1) (h3 : ‖conj c‖ = 1) {x : EuclideanSpace ℝ (Fin 8)} (hx : x ∈ chWE) :
    chPsiE m (chRotE 1 c c c norm_one hc hc hc x) =
      chRotE (c ^ (m + 1)) c (c ^ (m + 2)) (conj c) h1 hc h2 h3 (chPsiE m x) := by
  show chE.symm (chPsi m (chE (chE.symm (chRot 1 c c c (chE x))))) =
    chE.symm (chRot _ _ _ _ (chE (chE.symm (chPsi m (chE x)))))
  rw [chE.apply_symm_apply, chE.apply_symm_apply, chPsi_rot hc m hx]

/-! ### Flatness of the Maurer-Cartan form -/

theorem chA_star_mul {w : ℂ × ℂ} (hw : w ≠ 0) (p q : ℂ × ℂ) (i j : Fin 2) :
    ∑ k, conj (fderiv ℝ (chEnt k i) w p) * fderiv ℝ (chEnt k j) w q =
      -(chA w p * chA w q) i j := by
  have s0 := chA_skew hw p i 0
  have s1 := chA_skew hw p i 1
  have m0 := chEnt_mul_chA hw p 0 i
  have m1 := chEnt_mul_chA hw p 1 i
  have n0 : chA w q 0 j = ∑ k, conj (chEnt k 0 w) * fderiv ℝ (chEnt k j) w q := rfl
  have n1 : chA w q 1 j = ∑ k, conj (chEnt k 1 w) * fderiv ℝ (chEnt k j) w q := rfl
  simp only [Fin.sum_univ_two] at m0 m1 n0 n1
  rw [Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two, ← m0, ← m1]
  simp only [map_add, map_mul]
  linear_combination chA w q 0 j * s0 + chA w q 1 j * s1 - conj (chA w p 0 i) * n0 -
    conj (chA w p 1 i) * n1

theorem fderiv_chA {w : ℂ × ℂ} (hw : w ≠ 0) (p q : ℂ × ℂ) (i j : Fin 2) :
    fderiv ℝ (fun w => chA w q i j) w p =
      ∑ k, conj (chEnt k i w) * fderiv ℝ (fderiv ℝ (chEnt k j)) w p q -
        (chA w p * chA w q) i j := by
  have hk : ∀ k : Fin 2, HasFDerivAt (fderiv ℝ (chEnt k j))
      (fderiv ℝ (fderiv ℝ (chEnt k j)) w) w := fun k =>
    (((contDiffAt_chEnt hw k j).fderiv_right (m := ∞) (by simp)).differentiableAt
      (by simp)).hasFDerivAt
  have hs : ∀ k : Fin 2, HasFDerivAt (fun w => conj (chEnt k i w))
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ (chEnt k i) w)) w := fun k =>
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp w (hasFDerivAt_chEnt hw k i)
  have h1 := HasFDerivAt.fun_sum (u := Finset.univ) fun k _ =>
    (hs k).mul ((hk k).clm_apply (hasFDerivAt_const q w))
  have h2 : HasFDerivAt (fun w => chA w q i j) _ w := h1
  rw [h2.fderiv, sub_eq_add_neg, ← chA_star_mul hw p q i j]
  simp [Fin.sum_univ_two]
  ring

/-- The Maurer-Cartan equation. -/
theorem chA_flat {w : ℂ × ℂ} (hw : w ≠ 0) (p q : ℂ × ℂ) (i j : Fin 2) :
    fderiv ℝ (fun w => chA w q i j) w p - fderiv ℝ (fun w => chA w p i j) w q =
      -(chA w p * chA w q - chA w q * chA w p) i j := by
  have hsym : ∀ k : Fin 2, fderiv ℝ (fderiv ℝ (chEnt k j)) w p q =
      fderiv ℝ (fderiv ℝ (chEnt k j)) w q p := fun k =>
    ((contDiffAt_chEnt hw k j).isSymmSndFDerivAt (by
      rw [minSmoothness_of_isRCLikeNormedField]
      exact WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))).eq p q
  rw [fderiv_chA hw p q, fderiv_chA hw q p, Matrix.sub_apply]
  simp only [hsym]
  ring

end

section
open OMA.S_arxiv_1808_02329

namespace FrameRicci

theorem quad_two {a u M v : ℝ} (ha : 0 ≤ a) (hv : 0 ≤ v) (h : M ^ 2 ≤ a * v) :
    0 ≤ a * u ^ 2 + 2 * u * M + v := by
  rcases ha.eq_or_lt with h0 | h0
  · have hM : M = 0 := by
      have : M ^ 2 ≤ 0 := by simpa [← h0] using h
      exact pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm this (sq_nonneg M))
    rw [← h0, hM]; linarith
  · have h1 : 0 ≤ a * (a * u ^ 2 + 2 * u * M + v) := by nlinarith [sq_nonneg (a * u + M)]
    exact nonneg_of_mul_nonneg_right h1 h0

theorem lin_sq {m y : Fin 3 → ℝ} {mu : ℝ} (hm : ∀ b, |m b| ≤ mu) :
    (∑ b, m b * y b) ^ 2 ≤ 3 * mu ^ 2 * ∑ b, y b ^ 2 := by
  refine (Finset.sum_mul_sq_le_sq_mul_sq _ m y).trans ?_
  have h1 : ∑ b, m b ^ 2 ≤ ∑ _b : Fin 3, mu ^ 2 :=
    Finset.sum_le_sum fun b _ => sq_le_sq' (abs_le.mp (hm b)).1 (abs_le.mp (hm b)).2
  have h2 : ∑ _b : Fin 3, mu ^ 2 = 3 * mu ^ 2 := by simp
  exact mul_le_mul_of_nonneg_right (h1.trans h2.le) (Finset.sum_nonneg fun b _ => sq_nonneg _)

theorem bil_sq {N : Fin 3 → Fin 3 → ℝ} {x y : Fin 3 → ℝ} {nu : ℝ} (hN : ∀ i b, |N i b| ≤ nu) :
    (∑ i, ∑ b, N i b * x i * y b) ^ 2 ≤ 9 * nu ^ 2 * (∑ i, x i ^ 2) * ∑ b, y b ^ 2 := by
  have h1 : ∑ i, ∑ b, N i b * x i * y b = ∑ i, x i * ∑ b, N i b * y b := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [h1]
  refine (Finset.sum_mul_sq_le_sq_mul_sq _ x _).trans ?_
  have h2 : ∑ i, (∑ b, N i b * y b) ^ 2 ≤ ∑ _i : Fin 3, 3 * nu ^ 2 * ∑ b, y b ^ 2 :=
    Finset.sum_le_sum fun i _ => lin_sq (hN i)
  have h3 : ∑ _i : Fin 3, 3 * nu ^ 2 * ∑ b, y b ^ 2 = 9 * nu ^ 2 * ∑ b, y b ^ 2 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  calc _ ≤ (∑ i, x i ^ 2) * (9 * nu ^ 2 * ∑ b, y b ^ 2) :=
        mul_le_mul_of_nonneg_left (h2.trans h3.le) (Finset.sum_nonneg fun b _ => sq_nonneg _)
    _ = _ := by ring

/-- Block criterion for a form on R x R^3 x R^3 without a mixed term between the first two. -/
theorem block_nonneg {a0 aX aY mu nu x0 QX QY : ℝ} {m : Fin 3 → ℝ} {N : Fin 3 → Fin 3 → ℝ}
    {x y : Fin 3 → ℝ} (h0 : 0 ≤ a0) (hX : 0 ≤ aX) (hY : 0 ≤ aY)
    (hQX : aX * ∑ i, x i ^ 2 ≤ QX) (hQY : aY * ∑ b, y b ^ 2 ≤ QY)
    (hm : ∀ b, |m b| ≤ mu) (hN : ∀ i b, |N i b| ≤ nu)
    (h1 : 6 * mu ^ 2 ≤ a0 * aY) (h2 : 18 * nu ^ 2 ≤ aX * aY) :
    0 ≤ a0 * x0 ^ 2 + QX + QY + 2 * x0 * ∑ b, m b * y b
      + 2 * ∑ i, ∑ b, N i b * x i * y b := by
  have hx : 0 ≤ ∑ i, x i ^ 2 := Finset.sum_nonneg fun b _ => sq_nonneg _
  have hy : 0 ≤ ∑ i, y i ^ 2 := Finset.sum_nonneg fun b _ => sq_nonneg _
  have e1 := lin_sq (y := y) hm
  have e2 := bil_sq (x := x) (y := y) hN
  have g1 := mul_le_mul_of_nonneg_right h1 hy
  have g2 := mul_le_mul_of_nonneg_right h2 (mul_nonneg hx hy)
  have f1 : 0 ≤ a0 * x0 ^ 2 + 2 * x0 * (∑ b, m b * y b) + aY / 2 * ∑ b, y b ^ 2 :=
    quad_two h0 (by positivity) (by nlinarith)
  have f2 : 0 ≤ (aX * ∑ i, x i ^ 2) * 1 + 2 * 1 * (∑ i, ∑ b, N i b * x i * y b)
      + aY / 2 * ∑ b, y b ^ 2 := by
    have := quad_two (a := 1) (u := ∑ i, ∑ b, N i b * x i * y b)
      (M := 0) (v := 0) (by norm_num) le_rfl (by norm_num)
    have hs : 0 ≤ aX * ∑ i, x i ^ 2 := by positivity
    have ht : 0 ≤ aY / 2 * ∑ b, y b ^ 2 := by positivity
    have := quad_two (a := aX * ∑ i, x i ^ 2) (u := 1) (M := ∑ i, ∑ b, N i b * x i * y b) hs ht
      (by nlinarith)
    simpa using this
  linarith

noncomputable def r00 (q a h2 k2 s1 : ℝ) (A : Fin 3 → Fin 3 → ℝ) : ℝ :=
  -3 * h2 - 3 * k2 - s1 ^ 2 * q ^ 2 * a ^ 2 / 2 * ∑ i, ∑ b, A i b ^ 2

noncomputable def rXX (q a h1 k1 h2 s1 : ℝ) (A : Fin 3 → Fin 3 → ℝ)
    (F : Fin 3 → Fin 3 → Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  (if i = j then 2 * a ^ 2 - h2 - 2 * h1 ^ 2 - 3 * h1 * k1 else 0)
    - q ^ 2 * a ^ 4 / 2 * ∑ k, ∑ b, F i k b * F j k b
    - s1 ^ 2 * q ^ 2 * a ^ 2 / 2 * ∑ b, A i b * A j b

noncomputable def rYY (q a j h1 k1 k2 s1 : ℝ) (A : Fin 3 → Fin 3 → ℝ)
    (F : Fin 3 → Fin 3 → Fin 3 → ℝ) (b d : Fin 3) : ℝ :=
  (if b = d then 2 * j ^ 2 - k2 - 2 * k1 ^ 2 - 3 * h1 * k1 else 0)
    + q ^ 2 * a ^ 4 / 4 * ∑ i, ∑ k, F i k b * F i k d
    + s1 ^ 2 * q ^ 2 * a ^ 2 / 2 * ∑ i, A i b * A i d

noncomputable def rXY (q a h1 k1 s1 s2 : ℝ) (A T : Fin 3 → Fin 3 → ℝ) (i b : Fin 3) : ℝ :=
  -(q * a / 2) * (s2 + 5 * s1 * k1 + s1 * h1) * A i b + q * a ^ 3 / 2 * T i b

noncomputable def r0Y (q a s1 : ℝ) (v : Fin 3 → ℝ) (b : Fin 3) : ℝ := s1 * q * a ^ 2 / 2 * v b

theorem lin_sq' {m y : Fin 3 → ℝ} {mu : ℝ} (hm : ∀ b, |m b| ≤ mu) :
    (∑ b, m b * y b) ^ 2 ≤ 3 * mu ^ 2 * ∑ b, y b ^ 2 := by
  refine (Finset.sum_mul_sq_le_sq_mul_sq _ m y).trans ?_
  have h1 : ∑ b, m b ^ 2 ≤ ∑ _b : Fin 3, mu ^ 2 :=
    Finset.sum_le_sum fun b _ => sq_le_sq' (abs_le.mp (hm b)).1 (abs_le.mp (hm b)).2
  have h2 : ∑ _b : Fin 3, mu ^ 2 = 3 * mu ^ 2 := by simp
  exact mul_le_mul_of_nonneg_right (h1.trans h2.le) (Finset.sum_nonneg fun b _ => sq_nonneg _)

theorem gram_le {A : Fin 3 → Fin 3 → ℝ} {B : ℝ} (hA : ∀ i b, |A i b| ≤ B) (x : Fin 3 → ℝ) :
    ∑ i, ∑ j, (∑ b, A i b * A j b) * x i * x j ≤ 9 * B ^ 2 * ∑ i, x i ^ 2 := by
  have h1 : ∑ i, ∑ j, (∑ b, A i b * A j b) * x i * x j = ∑ b, (∑ i, A i b * x i) ^ 2 := by
    simp only [Fin.sum_univ_three]; ring
  have h2 : ∑ b, (∑ i, A i b * x i) ^ 2 ≤ ∑ _b : Fin 3, 3 * B ^ 2 * ∑ i, x i ^ 2 :=
    Finset.sum_le_sum fun b _ => lin_sq' fun i => hA i b
  rw [h1]
  refine h2.trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

theorem gram_nonneg (A : Fin 3 → Fin 3 → ℝ) (y : Fin 3 → ℝ) :
    0 ≤ ∑ b, ∑ d, (∑ i, A i b * A i d) * y b * y d := by
  have h1 : ∑ b, ∑ d, (∑ i, A i b * A i d) * y b * y d = ∑ i, (∑ b, A i b * y b) ^ 2 := by
    simp only [Fin.sum_univ_three]; ring
  rw [h1]; exact Finset.sum_nonneg fun i _ => sq_nonneg _

theorem rXX_lower {q a h1 k1 h2 s1 B : ℝ} {A : Fin 3 → Fin 3 → ℝ}
    {F : Fin 3 → Fin 3 → Fin 3 → ℝ} (hA : ∀ i b, |A i b| ≤ B) (hF : ∀ i k b, |F i k b| ≤ B)
    (x : Fin 3 → ℝ) :
    (2 * a ^ 2 - h2 - 2 * h1 ^ 2 - 3 * h1 * k1 - 27 / 2 * B ^ 2 * q ^ 2 * a ^ 4
      - 9 / 2 * B ^ 2 * s1 ^ 2 * q ^ 2 * a ^ 2) * ∑ i, x i ^ 2
      ≤ ∑ i, ∑ j, rXX q a h1 k1 h2 s1 A F i j * x i * x j := by
  have e1 : ∑ i, ∑ j, rXX q a h1 k1 h2 s1 A F i j * x i * x j
      = (2 * a ^ 2 - h2 - 2 * h1 ^ 2 - 3 * h1 * k1) * ∑ i, x i ^ 2
        - q ^ 2 * a ^ 4 / 2 * ∑ k, ∑ i, ∑ j, (∑ b, F i k b * F j k b) * x i * x j
        - s1 ^ 2 * q ^ 2 * a ^ 2 / 2 * ∑ i, ∑ j, (∑ b, A i b * A j b) * x i * x j := by
    simp only [Fin.sum_univ_three, rXX]; simp; ring
  have e2 : ∑ k, ∑ i, ∑ j, (∑ b, F i k b * F j k b) * x i * x j
      ≤ ∑ _k : Fin 3, 9 * B ^ 2 * ∑ i, x i ^ 2 :=
    Finset.sum_le_sum fun k _ => gram_le (A := fun i b => F i k b) (fun i b => hF i k b) x
  have e3 : ∑ _k : Fin 3, 9 * B ^ 2 * ∑ i, x i ^ 2 = 27 * B ^ 2 * ∑ i, x i ^ 2 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  have e4 := mul_le_mul_of_nonneg_left (e2.trans e3.le)
    (show 0 ≤ q ^ 2 * a ^ 4 / 2 by positivity)
  have e5 := mul_le_mul_of_nonneg_left (gram_le hA x)
    (show 0 ≤ s1 ^ 2 * q ^ 2 * a ^ 2 / 2 by positivity)
  rw [e1]; linarith

theorem rYY_lower {q a j h1 k1 k2 s1 : ℝ} {A : Fin 3 → Fin 3 → ℝ}
    {F : Fin 3 → Fin 3 → Fin 3 → ℝ} (y : Fin 3 → ℝ) :
    (2 * j ^ 2 - k2 - 2 * k1 ^ 2 - 3 * h1 * k1) * ∑ i, y i ^ 2
      ≤ ∑ b, ∑ d, rYY q a j h1 k1 k2 s1 A F b d * y b * y d := by
  have e1 : ∑ b, ∑ d, rYY q a j h1 k1 k2 s1 A F b d * y b * y d
      = (2 * j ^ 2 - k2 - 2 * k1 ^ 2 - 3 * h1 * k1) * ∑ i, y i ^ 2
        + q ^ 2 * a ^ 4 / 4 * ∑ k, ∑ b, ∑ d, (∑ i, F i k b * F i k d) * y b * y d
        + s1 ^ 2 * q ^ 2 * a ^ 2 / 2 * ∑ b, ∑ d, (∑ i, A i b * A i d) * y b * y d := by
    simp only [Fin.sum_univ_three, rYY]; simp; ring
  have e2 : 0 ≤ ∑ k, ∑ b, ∑ d, (∑ i, F i k b * F i k d) * y b * y d :=
    Finset.sum_nonneg fun k _ => gram_nonneg (fun i b => F i k b) y
  have e4 := mul_nonneg (show 0 ≤ q ^ 2 * a ^ 4 / 4 by positivity) e2
  have e5 := mul_nonneg (show 0 ≤ s1 ^ 2 * q ^ 2 * a ^ 2 / 2 by positivity) (gram_nonneg A y)
  rw [e1]; linarith

theorem r00_lower {q a h2 k2 s1 B : ℝ} {A : Fin 3 → Fin 3 → ℝ} (hA : ∀ i b, |A i b| ≤ B) :
    -3 * h2 - 3 * k2 - 9 / 2 * B ^ 2 * s1 ^ 2 * q ^ 2 * a ^ 2 ≤ r00 q a h2 k2 s1 A := by
  have h1 : ∑ i, ∑ b, A i b ^ 2 ≤ ∑ _i : Fin 3, ∑ _b : Fin 3, B ^ 2 :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun b _ =>
      sq_le_sq' (abs_le.mp (hA i b)).1 (abs_le.mp (hA i b)).2
  have h2 : ∑ _i : Fin 3, ∑ _b : Fin 3, B ^ 2 = 9 * B ^ 2 := by simp; ring
  have e5 := mul_le_mul_of_nonneg_left (h1.trans h2.le)
    (show 0 ≤ s1 ^ 2 * q ^ 2 * a ^ 2 / 2 by positivity)
  unfold r00; linarith

/-- The Ricci form from its blocks. -/
noncomputable def blk (r0 : ℝ) (m : Fin 3 → ℝ) (X N Y : Fin 3 → Fin 3 → ℝ) (x0 : ℝ)
    (x y : Fin 3 → ℝ) : ℝ :=
  r0 * x0 ^ 2 + ∑ i, ∑ j, X i j * x i * x j + ∑ i, ∑ j, Y i j * y i * y j
    + 2 * x0 * ∑ b, m b * y b + 2 * ∑ i, ∑ b, N i b * x i * y b

def cr (u v : Fin 3 → ℝ) (b : Fin 3) : ℝ := u (b + 1) * v (b + 2) - u (b + 2) * v (b + 1)

/-- F_ij = 2 (s - s^2) alpha_i x alpha_j. -/
def FF (s : ℝ) (A : Fin 3 → Fin 3 → ℝ) (i j b : Fin 3) : ℝ := 2 * (s - s ^ 2) * cr (A i) (A j) b

/-- T_j = sum_i (D_i F_ij + 2 s alpha_i x F_ij) - sum eps_ijk F_ik. -/
def TT (s : ℝ) (A : Fin 3 → Fin 3 → ℝ) (dA : Fin 3 → Fin 3 → Fin 3 → ℝ) (j b : Fin 3) : ℝ :=
  ∑ i, (2 * (s - s ^ 2) * (cr (dA i i) (A j) b + cr (A i) (dA i j) b)
    + 2 * s * cr (A i) (FF s A i j) b) + 2 * FF s A (j + 1) (j + 2) b

theorem cr_le {u v : Fin 3 → ℝ} {C K : ℝ} (hu : ∀ b, |u b| ≤ C) (hv : ∀ b, |v b| ≤ K) (b : Fin 3) :
    |cr u v b| ≤ 2 * (C * K) := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hu 0)
  have h : ∀ i j, |u i * v j| ≤ C * K := fun i j => by
    rw [abs_mul]; exact mul_le_mul (hu i) (hv j) (abs_nonneg _) hC
  have := (abs_sub (u (b + 1) * v (b + 2)) (u (b + 2) * v (b + 1))).trans
    (add_le_add (h (b + 1) (b + 2)) (h (b + 2) (b + 1)))
  unfold cr; linarith

/-- Explicit bounds for F, T and the divergence from a bound C on alpha and its derivatives. -/
theorem data_bounds {s C : ℝ} {A : Fin 3 → Fin 3 → ℝ} {dA : Fin 3 → Fin 3 → Fin 3 → ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hC : 1 ≤ C) (hA : ∀ i b, |A i b| ≤ C)
    (hdA : ∀ k i b, |dA k i b| ≤ C) :
    (∀ i b, |A i b| ≤ 20 * C ^ 3) ∧ (∀ i k b, |FF s A i k b| ≤ 20 * C ^ 3) ∧
    (∀ j b, |TT s A dA j b| ≤ 20 * C ^ 3) ∧ (∀ b, |∑ i, dA i i b| ≤ 20 * C ^ 3) := by
  have c2 : C ≤ C ^ 2 := by nlinarith
  have c3 : C ^ 2 ≤ C ^ 3 := by nlinarith [sq_nonneg C]
  have hss : |2 * (s - s ^ 2)| ≤ 1 / 2 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (s - 1 / 2)]
  have hF : ∀ i k b, |FF s A i k b| ≤ C ^ 2 := fun i k b => by
    have := mul_le_mul hss (cr_le (hA i) (hA k) b) (abs_nonneg _) (by norm_num)
    unfold FF; rw [abs_mul]; linarith
  refine ⟨fun i b => (hA i b).trans (by linarith), fun i k b => (hF i k b).trans (by linarith),
    fun j b => ?_, fun b => ?_⟩
  · have h1 : ∀ i, |2 * (s - s ^ 2) * (cr (dA i i) (A j) b + cr (A i) (dA i j) b)
        + 2 * s * cr (A i) (FF s A i j) b| ≤ 2 * C ^ 2 + 4 * C ^ 3 := by
      intro i
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]
        have h2 := (abs_add_le (cr (dA i i) (A j) b) (cr (A i) (dA i j) b)).trans
          (add_le_add (cr_le (hdA i i) (hA j) b) (cr_le (hA i) (hdA i j) b))
        have := mul_le_mul hss h2 (abs_nonneg _) (by norm_num)
        linarith
      · rw [abs_mul]
        have h3 : |2 * s| ≤ 2 := by rw [abs_of_nonneg (by linarith)]; linarith
        have := mul_le_mul h3 (cr_le (hA i) (hF i j) b) (abs_nonneg _) (by norm_num)
        linarith
    have h4 : |2 * FF s A (j + 1) (j + 2) b| ≤ 2 * C ^ 2 := by
      rw [abs_mul, abs_two]; linarith [hF (j + 1) (j + 2) b]
    have h5 := (Finset.abs_sum_le_sum_abs (fun i : Fin 3 => 2 * (s - s ^ 2)
      * (cr (dA i i) (A j) b + cr (A i) (dA i j) b) + 2 * s * cr (A i) (FF s A i j) b)
      Finset.univ).trans (Finset.sum_le_sum fun i _ => h1 i)
    have h6 : ∑ _i : Fin 3, (2 * C ^ 2 + 4 * C ^ 3) = 6 * C ^ 2 + 12 * C ^ 3 := by simp; ring
    unfold TT
    refine (abs_add_le _ _).trans ?_
    linarith
  · have h5 := (Finset.abs_sum_le_sum_abs (fun i : Fin 3 => dA i i b) Finset.univ).trans
      (Finset.sum_le_sum fun i _ => hdA i i b)
    have h6 : ∑ _i : Fin 3, C = 3 * C := by simp
    linarith

/-- Constant s stage (s' = s'' = 0, F = 0): the doubly warped formula. -/
theorem warped_nonneg {a q j h1 k1 h2 k2 : ℝ} {A : Fin 3 → Fin 3 → ℝ} {v : Fin 3 → ℝ}
    (h0 : h2 + k2 ≤ 0) (hX : 0 ≤ 2 * a ^ 2 - h2 - 2 * h1 ^ 2 - 3 * h1 * k1)
    (hY : 0 ≤ 2 * j ^ 2 - k2 - 2 * k1 ^ 2 - 3 * h1 * k1) (x0 : ℝ) (x y : Fin 3 → ℝ) :
    0 ≤ blk (r00 q a h2 k2 0 A) (r0Y q a 0 v)
      (rXX q a h1 k1 h2 0 A (fun _ _ _ => 0)) (rXY q a h1 k1 0 0 A (fun _ _ => 0))
      (rYY q a j h1 k1 k2 0 A (fun _ _ _ => 0)) x0 x y := by
  rw [blk]
  have e0 : r00 q a h2 k2 0 A = -3 * h2 - 3 * k2 := by simp [r00]
  refine block_nonneg (aX := 2 * a ^ 2 - h2 - 2 * h1 ^ 2 - 3 * h1 * k1)
    (aY := 2 * j ^ 2 - k2 - 2 * k1 ^ 2 - 3 * h1 * k1) (mu := 0) (nu := 0)
    (by rw [e0]; linarith) hX hY ?_ (rYY_lower _) (fun b => by simp [r0Y])
    (fun i b => by simp [rXY]) ?_ ?_
  · refine le_of_eq ?_
    simp only [Fin.sum_univ_three, rXX]; simp; ring
  · have := mul_nonneg (show 0 ≤ r00 q a h2 k2 0 A by rw [e0]; linarith) hY
    simpa using this
  · simpa using mul_nonneg hX hY

/-- Shear stage in the regime rho2 = ep * rho1. Here a = 1/rho1, q = rho2, j = 1/rho2,
h1 = rho1'/rho1, h2 = rho1''/rho1, s1 = s', s2 = s''. -/
theorem shear_nonneg {a q j ep h1 h2 s1 s2 B : ℝ} {A T : Fin 3 → Fin 3 → ℝ}
    {F : Fin 3 → Fin 3 → Fin 3 → ℝ} {v : Fin 3 → ℝ}
    (ha : 0 < a) (hep : 0 < ep) (hep1 : ep ≤ 1) (hq : q * a = ep) (hj : j * ep = a)
    (hA : ∀ i b, |A i b| ≤ B) (hF : ∀ i k b, |F i k b| ≤ B) (hT : ∀ i b, |T i b| ≤ B)
    (hv : ∀ b, |v b| ≤ B) (hB : 72 * B ^ 2 * ep ^ 2 ≤ 1)
    (hh1 : 5 * |h1| ≤ a) (hs1 : |s1| ≤ a) (hs2 : |s2| ≤ a ^ 2)
    (hh2 : 3 * B ^ 2 * ep ^ 2 * s1 ^ 2 ≤ -h2) (x0 : ℝ) (x y : Fin 3 → ℝ) :
    0 ≤ blk (r00 q a h2 h2 s1 A) (r0Y q a s1 v) (rXX q a h1 h1 h2 s1 A F)
      (rXY q a h1 h1 s1 s2 A T) (rYY q a j h1 h1 h2 s1 A F) x0 x y := by
  rw [blk]
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hv 0)
  have hj0 : 0 < j := by
    by_contra h
    have := mul_nonneg (neg_nonneg.mpr (not_lt.mp h)) hep.le
    nlinarith
  have hja : a ≤ j := by nlinarith
  have hja2 : a ^ 2 ≤ j ^ 2 := pow_le_pow_left₀ ha.le hja 2
  have g1 : 25 * h1 ^ 2 ≤ a ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hh1 2
    rw [mul_pow, sq_abs] at this; linarith
  have g2 : s1 ^ 2 ≤ a ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg _) hs1 2
    rwa [sq_abs] at this
  have g3 : 0 ≤ B ^ 2 * ep ^ 2 * s1 ^ 2 := by positivity
  have g4 : 72 * (B ^ 2 * ep ^ 2 * s1 ^ 2) ≤ a ^ 2 := by
    have := mul_le_mul hB g2 (sq_nonneg _) zero_le_one
    linarith
  have g5 : 72 * (B ^ 2 * ep ^ 2 * a ^ 2) ≤ a ^ 2 := by
    have := mul_le_mul_of_nonneg_right hB (sq_nonneg a)
    linarith
  have q2 : q ^ 2 * a ^ 2 = ep ^ 2 := by rw [← mul_pow, hq]
  have r0 : 27 / 2 * (B ^ 2 * ep ^ 2 * s1 ^ 2) ≤ r00 q a h2 h2 s1 A := by
    have h := r00_lower (q := q) (a := a) (h2 := h2) (k2 := h2) (s1 := s1) hA
    have e : 9 / 2 * B ^ 2 * s1 ^ 2 * q ^ 2 * a ^ 2 = 9 / 2 * (B ^ 2 * ep ^ 2 * s1 ^ 2) := by
      rw [← q2]; ring
    rw [e] at h; linarith
  have hsum : ∀ x : Fin 3 → ℝ, 0 ≤ ∑ i, x i ^ 2 := fun x =>
    Finset.sum_nonneg fun b _ => sq_nonneg _
  refine block_nonneg (aX := a ^ 2) (aY := j ^ 2) (mu := |s1| * ep * a / 2 * B)
    (nu := 2 * B * ep * a ^ 2) (le_trans (by positivity) r0) (sq_nonneg _) (sq_nonneg _)
    (le_trans (mul_le_mul_of_nonneg_right ?_ (hsum _)) (rXX_lower hA hF _))
    (le_trans (mul_le_mul_of_nonneg_right ?_ (hsum _)) (rYY_lower _)) ?_ ?_ ?_ ?_
  · have e1 : 27 / 2 * B ^ 2 * q ^ 2 * a ^ 4 = 27 / 2 * (B ^ 2 * ep ^ 2 * a ^ 2) := by
      rw [← q2]; ring
    have e2 : 9 / 2 * B ^ 2 * s1 ^ 2 * q ^ 2 * a ^ 2 = 9 / 2 * (B ^ 2 * ep ^ 2 * s1 ^ 2) := by
      rw [← q2]; ring
    rw [e1, e2]; nlinarith
  · nlinarith
  · intro b
    have e : r0Y q a s1 v b = s1 * ep * a / 2 * v b := by rw [← hq, r0Y]; ring
    rw [e, abs_mul, abs_div, abs_mul, abs_mul, abs_of_pos hep, abs_of_pos ha, abs_two]
    exact mul_le_mul_of_nonneg_left (hv b) (by positivity)
  · intro i b
    have e : rXY q a h1 h1 s1 s2 A T i b
        = ep / 2 * (-(s2 + 6 * (s1 * h1)) * A i b + a ^ 2 * T i b) := by
      rw [← hq, rXY]; ring
    have f1 : |s1 * h1| ≤ a ^ 2 / 5 := by
      rw [abs_mul]
      have := mul_le_mul hs1 hh1 (by positivity) ha.le
      nlinarith
    have f2 : |-(s2 + 6 * (s1 * h1))| ≤ 11 / 5 * a ^ 2 := by
      rw [abs_neg]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]; linarith
    have f3 : |-(s2 + 6 * (s1 * h1)) * A i b| ≤ 11 / 5 * a ^ 2 * B := by
      rw [abs_mul]; exact mul_le_mul f2 (hA i b) (abs_nonneg _) (by positivity)
    have f4 : |a ^ 2 * T i b| ≤ a ^ 2 * B := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg a)]
      exact mul_le_mul_of_nonneg_left (hT i b) (sq_nonneg a)
    rw [e, abs_mul, abs_of_pos (by positivity : 0 < ep / 2)]
    have f5 : |-(s2 + 6 * (s1 * h1)) * A i b + a ^ 2 * T i b| ≤ 4 * (a ^ 2 * B) :=
      (abs_add_le _ _).trans (by nlinarith [mul_nonneg (sq_nonneg a) hB0])
    calc _ ≤ ep / 2 * (4 * (a ^ 2 * B)) := mul_le_mul_of_nonneg_left f5 (by positivity)
      _ = _ := by ring
  · have e : 6 * (|s1| * ep * a / 2 * B) ^ 2 = 3 / 2 * (B ^ 2 * ep ^ 2 * s1 ^ 2) * a ^ 2 := by
      rw [show (|s1| * ep * a / 2 * B) ^ 2 = |s1| ^ 2 * (ep * a / 2 * B) ^ 2 by ring, sq_abs]; ring
    rw [e]
    exact mul_le_mul (by linarith) hja2 (sq_nonneg _) (le_trans (by positivity) r0)
  · have e : 18 * (2 * B * ep * a ^ 2) ^ 2 = 72 * B ^ 2 * ep ^ 2 * (a ^ 2 * a ^ 2) := by ring
    rw [e]
    have h1 := mul_le_mul_of_nonneg_right hB (show 0 ≤ a ^ 2 * a ^ 2 by positivity)
    have h2 := mul_le_mul_of_nonneg_left hja2 (sq_nonneg a)
    linarith


end FrameRicci

namespace Frame8
open FrameRicci

/-- The quadratic part of the frame Ricci formula. -/
noncomputable def Qn (p p' q q' s s' : ℝ) (A : Fin 3 → Fin 3 → ℝ) (b e : Fin 8) : ℝ :=
  ∑ a, ∑ d, (gT p p' q q' s s' A (knd a) (knd e) (knd d) (idx a) (idx e) (idx d)
      * gT p p' q q' s s' A (knd b) (knd d) (knd a) (idx b) (idx d) (idx a)
    + cT p p' q q' s s' A (knd a) (knd b) (knd d) (idx a) (idx b) (idx d)
      * gT p p' q q' s s' A (knd d) (knd e) (knd a) (idx d) (idx e) (idx a))

theorem cr_eps (u v : Fin 3 → ℝ) (a : Fin 3) :
    ∑ b, ∑ d, eps a b d * u b * v d = cr u v a := by
  fin_cases a <;> simp [Fin.sum_univ_three, eps, epsz, cr] <;> ring

theorem FT_FF (p q s : ℝ) (A : Fin 3 → Fin 3 → ℝ) (i j a : Fin 3) :
    FT p q s A i j a = q * p⁻¹ ^ 2 * FF s A i j a := by
  rw [FT, cr_eps, FF]; ring

theorem FF_val (s : ℝ) (A : Fin 3 → Fin 3 → ℝ) :
    (∀ i b, FF s A i i b = 0) ∧ (∀ b, FF s A 1 0 b = -FF s A 0 1 b)
    ∧ (∀ b, FF s A 2 0 b = -FF s A 0 2 b) ∧ (∀ b, FF s A 2 1 b = -FF s A 1 2 b) := by
  refine ⟨fun i b => ?_, fun b => ?_, fun b => ?_, fun b => ?_⟩ <;> simp only [FF, cr] <;> ring

variable (p p' p'' q q' q'' s s' s'' : ℝ) (A : Fin 3 → Fin 3 → ℝ) (β : Fin 3 → Fin 3 → Fin 3 → ℝ)

theorem FF_dot (s : ℝ) (A : Fin 3 → Fin 3 → ℝ) (i k : Fin 3) : ∑ b, FF s A i k b * A k b = 0 := by
  simp only [Fin.sum_univ_three, FF, cr, Fin.isValue, Fin.reduceAdd]; ring

theorem alg_ov (i : Fin 3) : Qn p p' q q' s s' A 0 (iv i) = 0
    ∧ Qn p p' q q' s s' A (iv i) 0 = 0 := by
  constructor <;>
  · simp only [Qn, sum8, knd_0, knd_7, knd_iv, knd_iw, idx_iv, idx_iw, gT, cT, ← FT.eq_1, FT_FF,
      mul_zero, zero_mul, add_zero, zero_add, Finset.sum_const_zero]
    have g := FF_dot s A
    obtain ⟨f0, f1, f2, f3⟩ := FF_val s A
    generalize FF s A = F at *
    have g01 := g 0 1
    have g02 := g 0 2
    have g10 := g 1 0
    have g12 := g 1 2
    have g20 := g 2 0
    have g21 := g 2 1
    simp only [Fin.sum_univ_three, f1, f2, f3] at g01 g02 g10 g12 g20 g21
    fin_cases i <;> simp [Fin.sum_univ_three, eps, epsz, f0, f1, f2, f3]
    all_goals first
      | linear_combination (-(q ^ 2 * p⁻¹ ^ 3 * s') / 2) * (g01 + g02)
      | linear_combination (-(q ^ 2 * p⁻¹ ^ 3 * s') / 2) * (g10 + g12)
      | linear_combination (-(q ^ 2 * p⁻¹ ^ 3 * s') / 2) * (g20 + g21)
      | linear_combination ((q ^ 2 * p⁻¹ ^ 3 * s') / 2) * (g01 + g02)
      | linear_combination ((q ^ 2 * p⁻¹ ^ 3 * s') / 2) * (g10 + g12)
      | linear_combination ((q ^ 2 * p⁻¹ ^ 3 * s') / 2) * (g20 + g21)
      | ring

theorem alg_ow (b : Fin 3) : Qn p p' q q' s s' A 0 (iw b) = 0
    ∧ Qn p p' q q' s s' A (iw b) 0 = 0 := by
  constructor <;>
  · simp only [Qn, sum8, knd_0, knd_7, knd_iv, knd_iw, idx_iv, idx_iw, gT, cT, ← FT.eq_1, FT_FF,
      mul_zero, zero_mul, add_zero, zero_add, Finset.sum_const_zero]
    obtain ⟨f0, f1, f2, f3⟩ := FF_val s A
    generalize FF s A = F at *
    fin_cases b <;> simp [Fin.sum_univ_three, eps, epsz, f0, f1, f2, f3] <;> ring

theorem alg_vv (i j : Fin 3) :
    (if i = j then -(p'' / p - (p' / p) ^ 2) else 0)
      + (if i = j then -(p' / p) else 0) * (3 * (p' / p + q' / q)) - Qn p p' q q' s s' A (iv i) (iv j)
      = rXX q p⁻¹ (p' / p) (q' / q) (p'' / p) s' A (FF s A) i j := by
  simp only [Qn, sum8, knd_0, knd_7, knd_iv, knd_iw, idx_iv, idx_iw, gT, cT, ← FT.eq_1, FT_FF,
    mul_zero, zero_mul, add_zero, zero_add, Finset.sum_const_zero]
  obtain ⟨f0, f1, f2, f3⟩ := FF_val s A
  generalize FF s A = F at *
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_three, eps, epsz, f0, f1, f2, f3, rXX] <;> ring

theorem alg_ww (b d : Fin 3) :
    (if b = d then -(q'' / q - (q' / q) ^ 2) else 0)
      + (if b = d then -(q' / q) else 0) * (3 * (p' / p + q' / q)) - Qn p p' q q' s s' A (iw b) (iw d)
      = rYY q p⁻¹ q⁻¹ (p' / p) (q' / q) (q'' / q) s' A (FF s A) b d := by
  simp only [Qn, sum8, knd_0, knd_7, knd_iv, knd_iw, idx_iv, idx_iw, gT, cT, ← FT.eq_1, FT_FF,
    mul_zero, zero_mul, add_zero, zero_add, Finset.sum_const_zero]
  obtain ⟨f0, f1, f2, f3⟩ := FF_val s A
  generalize FF s A = F at *
  fin_cases b <;> fin_cases d <;>
    simp [Fin.sum_univ_three, eps, epsz, f0, f1, f2, f3, rYY] <;> ring

/-- Derivative part of the mixed block. -/
noncomputable def Dm (i b : Fin 3) : ℝ :=
  -((s'' * q + s' * (q' / q * q)) / (2 * p) - s' * q * p' / (2 * p ^ 2)) * A i b
    - q * p⁻¹ ^ 3 * (s - s ^ 2) * ∑ j, (cr (β j i) (A j) b + cr (A i) (β j j) b)

set_option maxHeartbeats 1000000 in
theorem alg_vw (i b : Fin 3) :
    Dm p p' q q' s s' s'' A β i b
      + -(s' * q / (2 * p)) * A i b * (3 * (p' / p + q' / q)) - Qn p p' q q' s s' A (iv i) (iw b)
      = rXY q p⁻¹ (p' / p) (q' / q) s' s'' A (TT s A β) i b := by
  simp only [Qn, sum8, knd_0, knd_7, knd_iv, knd_iw, idx_iv, idx_iw, gT, cT, ← FT.eq_1, FT_FF,
    mul_zero, zero_mul, add_zero, zero_add, Finset.sum_const_zero, TT, rXY, Dm]
  obtain ⟨f0, f1, f2, f3⟩ := FF_val s A
  generalize FF s A = F at *
  fin_cases i <;> fin_cases b <;>
    simp [Fin.sum_univ_three, eps, epsz, f0, f1, f2, f3, cr] <;> ring

set_option maxHeartbeats 1000000 in
theorem alg_wv (i b : Fin 3) :
    Dm p p' q q' s s' s'' A β i b
      + -(s' * q / (2 * p)) * A i b * (3 * (p' / p + q' / q)) - Qn p p' q q' s s' A (iw b) (iv i)
      = rXY q p⁻¹ (p' / p) (q' / q) s' s'' A (TT s A β) i b := by
  simp only [Qn, sum8, knd_0, knd_7, knd_iv, knd_iw, idx_iv, idx_iw, gT, cT, ← FT.eq_1, FT_FF,
    mul_zero, zero_mul, add_zero, zero_add, Finset.sum_const_zero, TT, rXY, Dm]
  obtain ⟨f0, f1, f2, f3⟩ := FF_val s A
  generalize FF s A = F at *
  fin_cases i <;> fin_cases b <;>
    simp [Fin.sum_univ_three, eps, epsz, f0, f1, f2, f3, cr] <;> ring

end Frame8

namespace Frame8
open FrameRicci

section
variable {ρ1 ρ2 s : ℝ → ℝ} {h : ℝ} {α : Fin 3 → Fin 3 → Coordinates 8 → ℝ} {x : Coordinates 8}

/-- Derivative of a radial function times a function. -/
theorem dprod (hx : 0 < nz x) {f : ℝ → ℝ} {f' : ℝ} (hf : HasDerivAt f f' (rz x))
    {u : Coordinates 8 → ℝ} (hu : DifferentiableAt ℝ u x) (m : Fin 8) :
    fderiv ℝ (fun y => f (rz y) * u y) x (E ρ1 ρ2 s h α m x)
      = (if m = 0 then f' else 0) * u x + f (rz x) * fderiv ℝ u x (E ρ1 ρ2 s h α m x) := by
  have h1 := ((fderiv_radial hx hf).1.hasFDerivAt.fun_mul hu.hasFDerivAt).fderiv
  rw [h1, ← fderiv_E_radial (ρ1 := ρ1) (ρ2 := ρ2) (s := s) (h := h) (α := α) hx hf m]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

/-- Derivative of a cross product of the connection. -/
theorem dcr (hα : ∀ i b, DifferentiableAt ℝ (α i b) x) (i j b : Fin 3) (v : Coordinates 8) :
    DifferentiableAt ℝ (fun y => cr (fun a => α i a y) (fun a => α j a y) b) x ∧
    fderiv ℝ (fun y => cr (fun a => α i a y) (fun a => α j a y) b) x v
      = cr (fun a => fderiv ℝ (α i a) x v) (fun a => α j a x) b
        + cr (fun a => α i a x) (fun a => fderiv ℝ (α j a) x v) b := by
  have h1 := ((hα i (b + 1)).hasFDerivAt.fun_mul (hα j (b + 2)).hasFDerivAt).fun_sub
    ((hα i (b + 2)).hasFDerivAt.fun_mul (hα j (b + 1)).hasFDerivAt)
  refine ⟨h1.differentiableAt, ?_⟩
  have h2 : fderiv ℝ (fun y => cr (fun a => α i a y) (fun a => α j a y) b) x = _ := h1.fderiv
  rw [h2]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, cr]
  ring

end

end Frame8

namespace Frame8
open FrameRicci

section
variable {ρ1 ρ2 s : ℝ → ℝ} {h : ℝ} {α : Fin 3 → Fin 3 → Coordinates 8 → ℝ} {x : Coordinates 8}

/-- The regularity facts at one point. -/
structure Reg (ρ1 ρ2 s : ℝ → ℝ) (h : ℝ) (α : Fin 3 → Fin 3 → Coordinates 8 → ℝ)
    (x : Coordinates 8) : Prop where
  hx : 0 < nz x
  p1 : ρ1 (rz x) ≠ 0
  p2 : ρ2 (rz x) ≠ 0
  d1 : DifferentiableAt ℝ ρ1 (rz x)
  d2 : DifferentiableAt ℝ ρ2 (rz x)
  d3 : DifferentiableAt ℝ s (rz x)
  e1 : DifferentiableAt ℝ (deriv ρ1) (rz x)
  e2 : DifferentiableAt ℝ (deriv ρ2) (rz x)
  e3 : DifferentiableAt ℝ (deriv s) (rz x)
  hα : ∀ i b, DifferentiableAt ℝ (α i b) x
  a0 : ∀ i b, fderiv ℝ (α i b) x (E ρ1 ρ2 s h α 0 x) = 0
  av : ∀ l i b, fderiv ℝ (α i b) x (E ρ1 ρ2 s h α (iv l) x)
    = (ρ1 (rz x))⁻¹ * fderiv ℝ (α i b) x (B (iv l) x)
  aw : ∀ c i b, fderiv ℝ (α i b) x (E ρ1 ρ2 s h α (iw c) x) = 0

theorem Data.reg (D : Data ρ1 ρ2 s h α) (hx : 0 < nz x) (hb : 0 < nb x) :
    Reg ρ1 ρ2 s h α x := by
  have hr := rz_pos hx
  have c1 : ContDiffAt ℝ 2 ρ1 (rz x) := by exact_mod_cast contDiffAt_infty.mp (D.smooth1 _ hr) 2
  have c2 : ContDiffAt ℝ 2 ρ2 (rz x) := by exact_mod_cast contDiffAt_infty.mp (D.smooth2 _ hr) 2
  have c3 : ContDiffAt ℝ 2 s (rz x) := by exact_mod_cast contDiffAt_infty.mp (D.smooths _ hr) 2
  have hc := fun i b => fderiv_E_conn (ρ1 := ρ1) (ρ2 := ρ2) (s := s) (h := h) (α := α)
    (D.radial x hx hb) (D.vert x hx hb) (D.vertl x hx hb) i b
  exact ⟨hx, (D.pos1 _ hr).ne', (D.pos2 _ hr).ne', c1.differentiableAt (by simp),
    c2.differentiableAt (by simp), c3.differentiableAt (by simp), diff_deriv c1, diff_deriv c2,
    diff_deriv c3, fun i b => (D.smoothα x hx hb i b).differentiableAt (by simp),
    fun i b => (hc i b).1, fun l i b => (hc i b).2.1 l, fun c i b => (hc i b).2.2.1 c⟩

theorem iv_ne (i : Fin 3) : iv i ≠ 0 := by revert i; decide
theorem iw_ne (i : Fin 3) : iw i ≠ 0 := by revert i; decide

theorem Reg.rad0 (R : Reg ρ1 ρ2 s h α x) {f : ℝ → ℝ} (hf : DifferentiableAt ℝ f (rz x))
    {m : Fin 8} (hm : m ≠ 0) : fderiv ℝ (fun y => f (rz y)) x (E ρ1 ρ2 s h α m x) = 0 := by
  rw [fderiv_E_radial R.hx hf.hasDerivAt, if_neg hm]

theorem Reg.prod0 (R : Reg ρ1 ρ2 s h α x) {f : ℝ → ℝ} (hf : DifferentiableAt ℝ f (rz x))
    {u : Coordinates 8 → ℝ} (hu : DifferentiableAt ℝ u x) {m : Fin 8} (hm : m ≠ 0) :
    fderiv ℝ (fun y => f (rz y) * u y) x (E ρ1 ρ2 s h α m x)
      = f (rz x) * fderiv ℝ u x (E ρ1 ρ2 s h α m x) := by
  rw [dprod R.hx hf.hasDerivAt hu, if_neg hm, zero_mul, zero_add]

/-- The radial factor of the mixed coefficients. -/
noncomputable def f1 (ρ1 ρ2 s : ℝ → ℝ) (r : ℝ) : ℝ := deriv s r * ρ2 r / (2 * ρ1 r)

/-- The radial factor of the curvature coefficients. -/
noncomputable def f2 (ρ1 ρ2 s : ℝ → ℝ) (r : ℝ) : ℝ :=
  ρ2 r * (ρ1 r)⁻¹ ^ 2 * (s r - s r ^ 2)

theorem Reg.df1 (R : Reg ρ1 ρ2 s h α x) : HasDerivAt (f1 ρ1 ρ2 s)
    ((deriv (deriv s) (rz x) * ρ2 (rz x) + deriv s (rz x) * (deriv ρ2 (rz x) / ρ2 (rz x) * ρ2 (rz x)))
      / (2 * ρ1 (rz x)) - deriv s (rz x) * ρ2 (rz x) * deriv ρ1 (rz x) / (2 * ρ1 (rz x) ^ 2))
    (rz x) := by
  have p1 := R.p1
  have p2 := R.p2
  have h1 := (R.e3.hasDerivAt.fun_mul R.d2.hasDerivAt).fun_div (R.d1.hasDerivAt.const_mul 2)
    (mul_ne_zero two_ne_zero R.p1)
  refine h1.congr_deriv ?_
  field_simp

theorem Reg.df2 (R : Reg ρ1 ρ2 s h α x) : DifferentiableAt ℝ (f2 ρ1 ρ2 s) (rz x) :=
  (R.d2.fun_mul ((R.d1.fun_inv R.p1).fun_pow 2)).fun_mul (R.d3.fun_sub (R.d3.fun_pow 2))

theorem Reg.r1 (R : Reg ρ1 ρ2 s h α x) : HasDerivAt (fun r => -(deriv ρ1 r / ρ1 r))
    (-(deriv (deriv ρ1) (rz x) / ρ1 (rz x) - (deriv ρ1 (rz x) / ρ1 (rz x)) ^ 2)) (rz x) := by
  have p1 := R.p1
  refine (R.e1.hasDerivAt.fun_div R.d1.hasDerivAt R.p1).fun_neg.congr_deriv ?_
  field_simp

theorem Reg.r2 (R : Reg ρ1 ρ2 s h α x) : HasDerivAt (fun r => -(deriv ρ2 r / ρ2 r))
    (-(deriv (deriv ρ2) (rz x) / ρ2 (rz x) - (deriv ρ2 (rz x) / ρ2 (rz x)) ^ 2)) (rz x) := by
  have p2 := R.p2
  refine (R.e2.hasDerivAt.fun_div R.d2.hasDerivAt R.p2).fun_neg.congr_deriv ?_
  field_simp

theorem ite_rad {f : ℝ → ℝ} {f' r : ℝ} (hf : HasDerivAt f f' r) (P : Prop) [Decidable P] :
    HasDerivAt (fun r => if P then f r else 0) (if P then f' else 0) r := by
  split_ifs
  · exact hf
  · exact hasDerivAt_const _ _

/-- Curvature coefficients along the z-sphere. -/
theorem Reg.dcurv (R : Reg ρ1 ρ2 s h α x) (i j b : Fin 3) :
    fderiv ℝ (fun y => -(FT (ρ1 (rz y)) (ρ2 (rz y)) (s (rz y)) (fun i a => α i a y) i j b / 2)) x
      (E ρ1 ρ2 s h α (iv j) x)
      = -(ρ2 (rz x) * (ρ1 (rz x))⁻¹ ^ 3 * (s (rz x) - s (rz x) ^ 2)
        * (cr (fun a => fderiv ℝ (α i a) x (B (iv j) x)) (fun a => α j a x) b
          + cr (fun a => α i a x) (fun a => fderiv ℝ (α j a) x (B (iv j) x)) b)) := by
  have e : (fun y => -(FT (ρ1 (rz y)) (ρ2 (rz y)) (s (rz y)) (fun i a => α i a y) i j b / 2))
      = fun y => f2 ρ1 ρ2 s (rz y) * -(cr (fun a => α i a y) (fun a => α j a y) b) := by
    funext y; rw [FT_FF, FF, f2]; ring
  have h1 := dcr R.hα i j b (E ρ1 ρ2 s h α (iv j) x)
  rw [e, R.prod0 R.df2 h1.1.fun_neg (iv_ne j), fderiv_fun_neg, ContinuousLinearMap.neg_apply, h1.2]
  simp only [R.av, f2, cr]
  ring

/-- Curvature coefficients along the b-sphere. -/
theorem Reg.dcurv0 (R : Reg ρ1 ρ2 s h α x) (i j b c : Fin 3) :
    fderiv ℝ (fun y => FT (ρ1 (rz y)) (ρ2 (rz y)) (s (rz y)) (fun i a => α i a y) i j b / 2) x
      (E ρ1 ρ2 s h α (iw c) x) = 0 := by
  have e : (fun y => FT (ρ1 (rz y)) (ρ2 (rz y)) (s (rz y)) (fun i a => α i a y) i j b / 2)
      = fun y => f2 ρ1 ρ2 s (rz y) * cr (fun a => α i a y) (fun a => α j a y) b := by
    funext y; rw [FT_FF, FF, f2]; ring
  have h1 := dcr R.hα i j b (E ρ1 ρ2 s h α (iw c) x)
  rw [e, R.prod0 R.df2 h1.1 (iw_ne c), h1.2]
  simp [R.aw, cr]

theorem Reg.dtw (R : Reg ρ1 ρ2 s h α x) (i b d : Fin 3) :
    fderiv ℝ (fun y => 2 * s (rz y) / ρ1 (rz y) * ∑ c, α i c y * eps c b d) x
      (E ρ1 ρ2 s h α (iw d) x) = 0 := by
  have h1 : HasFDerivAt (fun y => ∑ c, α i c y * eps c b d)
      (∑ c, eps c b d • fderiv ℝ (α i c) x) x :=
    HasFDerivAt.fun_sum fun c _ => (R.hα i c).hasFDerivAt.mul_const (eps c b d)
  rw [R.prod0 (f := fun r => 2 * s r / ρ1 r) ((R.d3.const_mul 2).fun_div R.d1 R.p1)
    h1.differentiableAt (iw_ne d), h1.fderiv]
  simp [R.aw]

theorem Reg.dmix (R : Reg ρ1 ρ2 s h α x) (i b : Fin 3) (m : Fin 8) (hm : m ≠ 0) :
    fderiv ℝ (fun y => f1 ρ1 ρ2 s (rz y) * α i b y) x (E ρ1 ρ2 s h α m x)
      = f1 ρ1 ρ2 s (rz x) * fderiv ℝ (α i b) x (E ρ1 ρ2 s h α m x) :=
  R.prod0 R.df1.differentiableAt (R.hα i b) hm

/-- Frame Ricci from the derivative part. -/
theorem Data.ric_split (D : Data ρ1 ρ2 s h α) (hx : 0 < nz x) (hb : 0 < nb x) (b e : Fin 8)
    (hbe : b ≠ 0 ∨ e ≠ 0) :
    frameRic (cc ρ1 ρ2 s α) (E ρ1 ρ2 s h α) b e x
      = ∑ a, fderiv ℝ (gam (cc ρ1 ρ2 s α) b e a) x (E ρ1 ρ2 s h α a x)
        + gam (cc ρ1 ρ2 s α) b e 0 x
          * (3 * (deriv ρ1 (rz x) / ρ1 (rz x) + deriv ρ2 (rz x) / ρ2 (rz x)))
        - Qn (ρ1 (rz x)) (deriv ρ1 (rz x)) (ρ2 (rz x)) (deriv ρ2 (rz x)) (s (rz x))
          (deriv s (rz x)) (fun i a => α i a x) b e := by
  have R := D.reg hx hb
  have hH : fderiv ℝ (fun y => if e = 0 then HH ρ1 ρ2 y else 0) x (E ρ1 ρ2 s h α b x) = 0 := by
    by_cases he : e = 0
    · simp only [if_pos he]
      exact R.rad0 (f := fun r => 3 * (deriv ρ1 r / ρ1 r + deriv ρ2 r / ρ2 r))
        (((R.e1.fun_div R.d1 R.p1).fun_add (R.e2.fun_div R.d2 R.p2)).const_mul 3)
        (hbe.resolve_right (not_not.mpr he))
    · simp [if_neg he]
  rw [D.frameRic_eq hx hb, hH, sub_zero, HH]
  congr 1
  simp only [Qn, gam_eq, cc]

/-- Function form of the connection coefficients. -/
theorem gam_fun (b e a : Fin 8) : gam (cc ρ1 ρ2 s α) b e a = fun y =>
    gT (ρ1 (rz y)) (deriv ρ1 (rz y)) (ρ2 (rz y)) (deriv ρ2 (rz y)) (s (rz y)) (deriv s (rz y))
      (fun i a => α i a y) (knd b) (knd e) (knd a) (idx b) (idx e) (idx a) :=
  funext fun y => gam_eq ρ1 ρ2 s α b e a y

theorem fd_zero (v : Coordinates 8) : fderiv ℝ (fun _ : Coordinates 8 => (0 : ℝ)) x v = 0 := by simp

section blocks
variable (D : Data ρ1 ρ2 s h α) (hx : 0 < nz x) (hb : 0 < nb x)
include D hx hb

theorem Data.ric_ov (i : Fin 3) :
    frameRic (cc ρ1 ρ2 s α) (E ρ1 ρ2 s h α) 0 (iv i) x = 0
    ∧ frameRic (cc ρ1 ρ2 s α) (E ρ1 ρ2 s h α) (iv i) 0 x = 0 := by
  have R := D.reg hx hb
  constructor
  · rw [D.ric_split hx hb _ _ (Or.inr (iv_ne i)), (alg_ov _ _ _ _ _ _ _ i).1]
    simp only [sum8, gam_fun, knd_0, knd_7, knd_iv, knd_iw, idx_iv, idx_iw, gT, fd_zero]
    have e : ∀ c, fderiv ℝ (fun y => -(deriv s (rz y) * ρ2 (rz y) / (2 * ρ1 (rz y))) * α i c y) x
        (E ρ1 ρ2 s h α (iw c) x) = 0 := fun c => by
      rw [show (fun y => -(deriv s (rz y) * ρ2 (rz y) / (2 * ρ1 (rz y))) * α i c y)
        = fun y => -(f1 ρ1 ρ2 s (rz y) * α i c y) from funext fun y => by rw [f1]; ring,
        fderiv_fun_neg, ContinuousLinearMap.neg_apply, R.dmix i c _ (iw_ne c), R.aw]
      ring
    simp only [e]; simp
  · rw [D.ric_split hx hb _ _ (Or.inl (iv_ne i)), (alg_ov _ _ _ _ _ _ _ i).2]
    simp only [sum8, gam_fun, knd_0, knd_7, knd_iv, knd_iw, idx_iv, idx_iw, gT, fd_zero]
    have e : ∀ c, fderiv ℝ (fun y => deriv s (rz y) * ρ2 (rz y) / (2 * ρ1 (rz y)) * α i c y) x
        (E ρ1 ρ2 s h α (iw c) x) = 0 := fun c => by
      have := R.dmix i c _ (iw_ne c)
      rw [R.aw, mul_zero] at this
      exact this
    have e' : ∀ k, fderiv ℝ (fun y => if i = k then deriv ρ1 (rz y) / ρ1 (rz y) else 0) x
        (E ρ1 ρ2 s h α (iv k) x) = 0 := fun k =>
      R.rad0 (f := fun r => if i = k then deriv ρ1 r / ρ1 r else 0)
        (ite_rad (R.e1.fun_div R.d1 R.p1).hasDerivAt _).differentiableAt (iv_ne k)
    simp only [e, e']; simp

theorem Data.ric_ow (b : Fin 3) :
    frameRic (cc ρ1 ρ2 s α) (E ρ1 ρ2 s h α) 0 (iw b) x
      = r0Y (ρ2 (rz x)) (ρ1 (rz x))⁻¹ (deriv s (rz x))
        (fun b => ∑ i, fderiv ℝ (α i b) x (B (iv i) x)) b
    ∧ frameRic (cc ρ1 ρ2 s α) (E ρ1 ρ2 s h α) (iw b) 0 x
      = r0Y (ρ2 (rz x)) (ρ1 (rz x))⁻¹ (deriv s (rz x))
        (fun b => ∑ i, fderiv ℝ (α i b) x (B (iv i) x)) b := by
  have R := D.reg hx hb
  have e : ∀ j, fderiv ℝ (fun y => deriv s (rz y) * ρ2 (rz y) / (2 * ρ1 (rz y)) * α j b y) x
      (E ρ1 ρ2 s h α (iv j) x)
      = f1 ρ1 ρ2 s (rz x) * ((ρ1 (rz x))⁻¹ * fderiv ℝ (α j b) x (B (iv j) x)) := fun j => by
    have := R.dmix j b _ (iv_ne j)
    rw [R.av] at this
    exact this
  constructor
  · rw [D.ric_split hx hb _ _ (Or.inr (iw_ne b)), (alg_ow _ _ _ _ _ _ _ b).1]
    simp only [sum8, gam_fun, knd_0, knd_7, knd_iv, knd_iw, idx_iv, idx_iw, gT, fd_zero, e]
    simp only [Fin.sum_univ_three, r0Y, f1]; ring
  · rw [D.ric_split hx hb _ _ (Or.inl (iw_ne b)), (alg_ow _ _ _ _ _ _ _ b).2]
    have e' : ∀ k, fderiv ℝ (fun y => if b = k then deriv ρ2 (rz y) / ρ2 (rz y) else 0) x
        (E ρ1 ρ2 s h α (iw k) x) = 0 := fun k =>
      R.rad0 (f := fun r => if b = k then deriv ρ2 r / ρ2 r else 0)
        (ite_rad (R.e2.fun_div R.d2 R.p2).hasDerivAt _).differentiableAt (iw_ne k)
    simp only [sum8, gam_fun, knd_0, knd_7, knd_iv, knd_iw, idx_iv, idx_iw, gT, fd_zero, e, e']
    simp only [Fin.sum_univ_three, r0Y, f1]; ring

theorem Data.ric_vv (i j : Fin 3) :
    frameRic (cc ρ1 ρ2 s α) (E ρ1 ρ2 s h α) (iv i) (iv j) x
      = rXX (ρ2 (rz x)) (ρ1 (rz x))⁻¹ (deriv ρ1 (rz x) / ρ1 (rz x)) (deriv ρ2 (rz x) / ρ2 (rz x))
        (deriv (deriv ρ1) (rz x) / ρ1 (rz x)) (deriv s (rz x)) (fun i a => α i a x)
        (FF (s (rz x)) (fun i a => α i a x)) i j := by
  have R := D.reg hx hb
  rw [← alg_vv, D.ric_split hx hb _ _ (Or.inl (iv_ne i))]
  have e0 := fderiv_E_radial (ρ1 := ρ1) (ρ2 := ρ2) (s := s) (h := h) (α := α) hx
    (ite_rad R.r1 (i = j)) 0
  have e1 : ∀ k, fderiv ℝ (fun y => eps i j k / ρ1 (rz y)) x (E ρ1 ρ2 s h α (iv k) x) = 0 :=
    fun k => R.rad0 (f := fun r => eps i j k / ρ1 r)
      ((differentiableAt_const _).fun_div R.d1 R.p1) (iv_ne k)
  simp only [sum8, gam_fun, knd_0, knd_7, knd_iv, knd_iw, idx_iv, idx_iw, gT, fd_zero, e1,
    R.dcurv0, Finset.sum_const_zero, add_zero]
  rw [e0, if_pos rfl]

theorem Data.ric_ww (b d : Fin 3) :
    frameRic (cc ρ1 ρ2 s α) (E ρ1 ρ2 s h α) (iw b) (iw d) x
      = rYY (ρ2 (rz x)) (ρ1 (rz x))⁻¹ (ρ2 (rz x))⁻¹ (deriv ρ1 (rz x) / ρ1 (rz x))
        (deriv ρ2 (rz x) / ρ2 (rz x))
        (deriv (deriv ρ2) (rz x) / ρ2 (rz x)) (deriv s (rz x)) (fun i a => α i a x)
        (FF (s (rz x)) (fun i a => α i a x)) b d := by
  have R := D.reg hx hb
  rw [← alg_ww, D.ric_split hx hb _ _ (Or.inl (iw_ne b))]
  have e0 := fderiv_E_radial (ρ1 := ρ1) (ρ2 := ρ2) (s := s) (h := h) (α := α) hx
    (ite_rad R.r2 (b = d)) 0
  have e1 : ∀ k, fderiv ℝ (fun y => -(eps b d k / ρ2 (rz y))) x (E ρ1 ρ2 s h α (iw k) x) = 0 :=
    fun k => R.rad0 (f := fun r => -(eps b d k / ρ2 r))
      ((differentiableAt_const _).fun_div R.d2 R.p2).fun_neg (iw_ne k)
  simp only [sum8, gam_fun, knd_0, knd_7, knd_iv, knd_iw, idx_iv, idx_iw, gT, fd_zero, e1,
    Finset.sum_const_zero, add_zero]
  rw [e0, if_pos rfl]

theorem Data.ric_vw (i b : Fin 3) :
    frameRic (cc ρ1 ρ2 s α) (E ρ1 ρ2 s h α) (iv i) (iw b) x
      = rXY (ρ2 (rz x)) (ρ1 (rz x))⁻¹ (deriv ρ1 (rz x) / ρ1 (rz x)) (deriv ρ2 (rz x) / ρ2 (rz x))
        (deriv s (rz x)) (deriv (deriv s) (rz x)) (fun i a => α i a x)
        (TT (s (rz x)) (fun i a => α i a x) (fun l i a => fderiv ℝ (α i a) x (B (iv l) x))) i b
    ∧ frameRic (cc ρ1 ρ2 s α) (E ρ1 ρ2 s h α) (iw b) (iv i) x
      = rXY (ρ2 (rz x)) (ρ1 (rz x))⁻¹ (deriv ρ1 (rz x) / ρ1 (rz x)) (deriv ρ2 (rz x) / ρ2 (rz x))
        (deriv s (rz x)) (deriv (deriv s) (rz x)) (fun i a => α i a x)
        (TT (s (rz x)) (fun i a => α i a x) (fun l i a => fderiv ℝ (α i a) x (B (iv l) x))) i b := by
  have R := D.reg hx hb
  have e0 : fderiv ℝ (fun y => -(deriv s (rz y) * ρ2 (rz y) / (2 * ρ1 (rz y))) * α i b y) x
      (E ρ1 ρ2 s h α 0 x) = _ :=
    dprod (f := fun r => -(f1 ρ1 ρ2 s r)) hx R.df1.fun_neg (R.hα i b) 0
  rw [if_pos rfl, R.a0, mul_zero, add_zero] at e0
  constructor
  · rw [← alg_vw (β := fun l i a => fderiv ℝ (α i a) x (B (iv l) x)),
      D.ric_split hx hb _ _ (Or.inl (iv_ne i))]
    simp only [sum8, gam_fun, knd_0, knd_7, knd_iv, knd_iw, idx_iv, idx_iw, gT, fd_zero, e0,
      R.dcurv, R.dtw, Finset.sum_const_zero, add_zero, Dm]
    simp only [Fin.sum_univ_three]; ring
  · rw [← alg_wv (β := fun l i a => fderiv ℝ (α i a) x (B (iv l) x)),
      D.ric_split hx hb _ _ (Or.inl (iw_ne b))]
    simp only [sum8, gam_fun, knd_0, knd_7, knd_iv, knd_iw, idx_iv, idx_iw, gT, fd_zero, e0,
      R.dcurv, Finset.sum_const_zero, add_zero, Dm]
    simp only [Fin.sum_univ_three]; ring

/-- The Ricci form of the frame, in blocks. -/
theorem Data.ric_quad (t : Fin 8 → ℝ) :
    ∑ b, ∑ e, frameRic (cc ρ1 ρ2 s α) (E ρ1 ρ2 s h α) b e x * t b * t e
      = blk (r00 (ρ2 (rz x)) (ρ1 (rz x))⁻¹ (deriv (deriv ρ1) (rz x) / ρ1 (rz x))
          (deriv (deriv ρ2) (rz x) / ρ2 (rz x)) (deriv s (rz x)) (fun i a => α i a x))
        (r0Y (ρ2 (rz x)) (ρ1 (rz x))⁻¹ (deriv s (rz x))
          (fun b => ∑ i, fderiv ℝ (α i b) x (B (iv i) x)))
        (rXX (ρ2 (rz x)) (ρ1 (rz x))⁻¹ (deriv ρ1 (rz x) / ρ1 (rz x))
          (deriv ρ2 (rz x) / ρ2 (rz x)) (deriv (deriv ρ1) (rz x) / ρ1 (rz x)) (deriv s (rz x))
          (fun i a => α i a x) (FF (s (rz x)) (fun i a => α i a x)))
        (rXY (ρ2 (rz x)) (ρ1 (rz x))⁻¹ (deriv ρ1 (rz x) / ρ1 (rz x))
          (deriv ρ2 (rz x) / ρ2 (rz x)) (deriv s (rz x)) (deriv (deriv s) (rz x))
          (fun i a => α i a x)
          (TT (s (rz x)) (fun i a => α i a x) (fun l i a => fderiv ℝ (α i a) x (B (iv l) x))))
        (rYY (ρ2 (rz x)) (ρ1 (rz x))⁻¹ (ρ2 (rz x))⁻¹ (deriv ρ1 (rz x) / ρ1 (rz x))
          (deriv ρ2 (rz x) / ρ2 (rz x)) (deriv (deriv ρ2) (rz x) / ρ2 (rz x)) (deriv s (rz x))
          (fun i a => α i a x) (FF (s (rz x)) (fun i a => α i a x)))
        (t 0) (fun i => t (iv i)) (fun b => t (iw b)) := by
  have h00 : frameRic (cc ρ1 ρ2 s α) (E ρ1 ρ2 s h α) 0 0 x
      = r00 (ρ2 (rz x)) (ρ1 (rz x))⁻¹ (deriv (deriv ρ1) (rz x) / ρ1 (rz x))
          (deriv (deriv ρ2) (rz x) / ρ2 (rz x)) (deriv s (rz x)) (fun i a => α i a x) := by
    rw [D.frameRic_00 hx hb, r00]; ring
  simp only [sum8, h00, (D.ric_ov hx hb _).1, (D.ric_ov hx hb _).2, (D.ric_ow hx hb _).1,
    (D.ric_ow hx hb _).2, D.ric_vv hx hb, D.ric_ww hx hb, (D.ric_vw hx hb _ _).1,
    (D.ric_vw hx hb _ _).2, (D.frameRic_7 hx hb _).1, (D.frameRic_7 hx hb _).2, blk]
  simp only [Fin.sum_univ_three]
  ring

end blocks

end

end Frame8

end

/-! ### Interface of the final assembly -/
section
open OMA.S_arxiv_1808_02329
open Bundle Manifold MeasureTheory Topology Set Filter
open scoped ContDiff ComplexConjugate
universe u

namespace Fam
open Frame8 FrameRicci

/-- Quadratic form of a matrix. -/
noncomputable def qf (M : Matrix (Fin 8) (Fin 8) ℝ) (v : Coordinates 8) : ℝ :=
  ∑ i, ∑ j, M i j * v i * v j

/-- Points with z and b nonzero. -/
def VV : Set (Coordinates 8) := {x | 0 < nz x ∧ 0 < nb x}

/-- The core metric dz^2 + h^2 db^2/b^2. -/
noncomputable def coreM (h : ℝ) (x : Coordinates 8) : Matrix (Fin 8) (Fin 8) ℝ :=
  fun i j => if i = j then (if i.val < 4 then 1 else h ^ 2 / nb x) else 0

/-- Real coordinates against pairs. The second b-component is conjugated, so that su(2) matrices act on b
as left quaternion multiplication, as in the frame. -/
noncomputable def io : Coordinates 8 ≃L[ℝ] ChPair :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => ((⟨x 0, x 1⟩, ⟨x 2, x 3⟩), (⟨x 4, x 5⟩, ⟨x 6, -x 7⟩))
      invFun := fun y => !₂[y.1.1.re, y.1.1.im, y.1.2.re, y.1.2.im,
        y.2.1.re, y.2.1.im, y.2.2.re, -y.2.2.im]
      map_add' := fun x y => by
        refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> apply Complex.ext <;> simp [add_comm]
      map_smul' := fun t x => by
        refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> apply Complex.ext <;> simp
      left_inv := fun x => by
        ext i
        fin_cases i <;> simp
      right_inv := fun y => by
        refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> apply Complex.ext <;> simp }

noncomputable def psi (m : ℕ) (x : Coordinates 8) : Coordinates 8 := io.symm (chPsi m (io x))

/-- The isometry f: z2, b1, b2 are rotated by c. -/
noncomputable def rot (c : ℂ) (x : Coordinates 8) : Coordinates 8 := io.symm (chRot 1 c c c (io x))

structure DiffOK (F : Coordinates 8 → Coordinates 8) : Prop where
  smooth : ∀ x ∈ VV, ContDiffAt ℝ ∞ F x
  nz_eq : ∀ x ∈ VV, nz (F x) = nz x
  nb_eq : ∀ x ∈ VV, nb (F x) = nb x
  inv : ∀ x ∈ VV, (fderiv ℝ F x).IsInvertible
  radial : ∀ x ∈ VV, fderiv ℝ F x (B 0 x) = B 0 (F x)

/-- Smooth positive profiles. -/
structure Prof (p q s : ℝ → ℝ) : Prop where
  pos1 : ∀ r, 0 < r → 0 < p r
  pos2 : ∀ r, 0 < r → 0 < q r
  smooth1 : ∀ r, 0 < r → ContDiffAt ℝ ∞ p r
  smooth2 : ∀ r, 0 < r → ContDiffAt ℝ ∞ q r
  smooths : ∀ r, 0 < r → ContDiffAt ℝ ∞ s r

/-- Ricci condition where s is 0 or 1. -/
def WarpOK (p q s : ℝ → ℝ) (r : ℝ) : Prop :=
  s r - s r ^ 2 = 0 ∧ deriv s r = 0 ∧ deriv (deriv s) r = 0 ∧
  deriv (deriv p) r / p r + deriv (deriv q) r / q r ≤ 0 ∧
  0 ≤ 2 * (p r)⁻¹ ^ 2 - deriv (deriv p) r / p r - 2 * (deriv p r / p r) ^ 2
      - 3 * (deriv p r / p r) * (deriv q r / q r) ∧
  0 ≤ 2 * (q r)⁻¹ ^ 2 - deriv (deriv q) r / q r - 2 * (deriv q r / q r) ^ 2
      - 3 * (deriv p r / p r) * (deriv q r / q r)

/-- Ricci condition on a shear stage. -/
def ShearOK (C ep : ℝ) (p q s : ℝ → ℝ) (r : ℝ) : Prop :=
  0 < ep ∧ ep ≤ 1 ∧ 1 ≤ C ∧ 72 * (20 * C ^ 3) ^ 2 * ep ^ 2 ≤ 1 ∧
  q r = ep * p r ∧ deriv q r = ep * deriv p r ∧ deriv (deriv q) r = ep * deriv (deriv p) r ∧
  0 ≤ s r ∧ s r ≤ 1 ∧ 5 * |deriv p r| ≤ 1 ∧ p r * |deriv s r| ≤ 1 ∧
  p r ^ 2 * |deriv (deriv s) r| ≤ 1 ∧
  3 * (20 * C ^ 3) ^ 2 * ep ^ 2 * (p r * deriv s r ^ 2) ≤ -deriv (deriv p) r

/-- The numbers of a shear stage. -/
theorem shear_num {p p' p'' q q' q'' s' s'' ep B : ℝ} (hp : 0 < p) (hep : 0 < ep)
    (h1 : q = ep * p) (h2 : q' = ep * p') (h3 : q'' = ep * p'') (h4 : 5 * |p'| ≤ 1)
    (h5 : p * |s'| ≤ 1) (h6 : p ^ 2 * |s''| ≤ 1) (h7 : 3 * B ^ 2 * ep ^ 2 * (p * s' ^ 2) ≤ -p'') :
    q' / q = p' / p ∧ q'' / q = p'' / p ∧ q * p⁻¹ = ep ∧ q⁻¹ * ep = p⁻¹
    ∧ 5 * |p' / p| ≤ p⁻¹ ∧ |s'| ≤ p⁻¹ ∧ |s''| ≤ p⁻¹ ^ 2
    ∧ 3 * B ^ 2 * ep ^ 2 * s' ^ 2 ≤ -(p'' / p) := by
  subst h1 h2 h3
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · field_simp
  · field_simp
  · field_simp
  · field_simp
  · rw [abs_div, abs_of_pos hp, ← mul_div_assoc, ← one_div]; gcongr
  · rw [← one_div, le_div_iff₀ hp]; linarith
  · rw [inv_pow, ← one_div, le_div_iff₀ (by positivity)]; linarith
  · rw [← neg_div, le_div_iff₀ hp]; linarith

theorem ricci_ok {p q s : ℝ → ℝ} {h C ep : ℝ} {al : Fin 3 → Fin 3 → Coordinates 8 → ℝ}
    (D : Frame8.Data p q s h al) {x : Coordinates 8} (hx : x ∈ VV)
    (hA : ∀ i b, |al i b x| ≤ C) (hdA : ∀ k i b, |fderiv ℝ (al i b) x (B (iv k) x)| ≤ C)
    (hr : WarpOK p q s (rz x) ∨ ShearOK C ep p q s (rz x)) (t : Fin 8 → ℝ) :
    0 ≤ ∑ b, ∑ e, frameRic (cc p q s al) (E p q s h al) b e x * t b * t e := by
  have hr0 := rz_pos hx.1
  have p1 := D.pos1 _ hr0
  rw [D.ric_quad hx.1 hx.2]
  rcases hr with ⟨a1, a2, a3, a4, a5, a6⟩ | ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13⟩
  · have hF : FF (s (rz x)) (fun i b => al i b x) = fun _ _ _ => 0 := by
      funext i k b; simp [FF, a1]
    have hT : TT (s (rz x)) (fun i b => al i b x)
        (fun l i a => fderiv ℝ (al i a) x (B (iv l) x)) = fun _ _ => 0 := by
      funext i b; simp [TT, hF, a1, cr]
    rw [hF, hT, a2, a3]
    exact warped_nonneg a4 a5 a6 _ _ _
  · obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := shear_num p1 b1 b5 b6 b7 b10 b11 b12 b13
    obtain ⟨k1, k2, k3, k4⟩ := data_bounds b8 b9 b3 hA hdA
    rw [g1, g2]
    exact shear_nonneg (inv_pos.mpr p1) b1 b2 g3 g4 k1 k2 k3 k4 b4 g5 g6 g7 g8 _ _ _


theorem ricci_pull {F : Coordinates 8 → Coordinates 8} (hF : DiffOK F)
    {p q s : ℝ → ℝ} {h C ep : ℝ} {al : Fin 3 → Fin 3 → Coordinates 8 → ℝ}
    (D : Frame8.Data p q s h al)
    (hA : ∀ x ∈ VV, ∀ i b, |al i b x| ≤ C ∧ ∀ k, |fderiv ℝ (al i b) x (B (iv k) x)| ≤ C)
    {x : Coordinates 8} (hx : x ∈ VV)
    (hr : WarpOK p q s (rz x) ∨ ShearOK C ep p q s (rz x)) (v : Coordinates 8) :
    0 ≤ ∑ i, ∑ j, ricF (pullG F (GG p q s h al)) x i j * v i * v j := by
  have hz : F x ∈ VV := ⟨by rw [hF.nz_eq x hx]; exact hx.1, by rw [hF.nb_eq x hx]; exact hx.2⟩
  have hr' : rz (F x) = rz x := by unfold rz; rw [hF.nz_eq x hx]
  have h3 : ContDiffAt ℝ 3 F x := by exact_mod_cast contDiffAt_infty.mp (hF.smooth x hx) 3
  have := D.ricci_pullback hz.1 hz.2 h3 (hF.inv x hx) (K := 0) (fun t => by
    rw [zero_mul]
    exact ricci_ok D hz (fun i b => (hA _ hz i b).1) (fun k i b => (hA _ hz i b).2 k)
      (hr'.symm ▸ hr) t) v
  rwa [zero_mul] at this



/-- What every metric of the construction satisfies on {b ≠ 0}. -/
structure Good (h : ℝ) (M : Coordinates 8 → Matrix (Fin 8) (Fin 8) ℝ) : Prop where
  smooth : ∀ x, 0 < nb x → ∀ i j, ContDiffAt ℝ ∞ (fun y => M y i j) x
  symm : ∀ x, 0 < nb x → ∀ i j, M x i j = M x j i
  pos : ∀ x, 0 < nb x → ∀ v, v ≠ 0 → 0 < qf (M x) v
  core : ∀ x, 0 < nb x → rz x < 1 → M x = coreM h x
  ricci : ∀ x, 0 < nb x → ∀ v : Coordinates 8, 0 ≤ ∑ i, ∑ j, ricF M x i j * v i * v j
  /-- |dr|, h |d log b| ≤ |v|; here nz' v = 2 (z,v_z), nb' v = 2 (b,v_b). -/
  lower : ∀ x ∈ VV, ∀ v, (fderiv ℝ rz x v) ^ 2 + h ^ 2 * (fderiv ℝ nb x v / (2 * nb x)) ^ 2
    ≤ qf (M x) v
  radial : ∀ x ∈ VV, qf (M x) (B 0 x) = nz x
  rot : ∀ c : ℂ, ‖c‖ = 1 → ∀ x, 0 < nb x → ∀ v, qf (M (rot c x)) (rot c v) = qf (M x) v

/-- Beyond radius R the metric is a cone with sizes ep * rho and rho, rho = lam * (r + c), read by psi m. -/
def EndAt (m : ℕ) (h ep lam c R : ℝ) (al : Fin 3 → Fin 3 → Coordinates 8 → ℝ)
    (M : Coordinates 8 → Matrix (Fin 8) (Fin 8) ℝ) : Prop :=
  ∀ x ∈ VV, R < rz x → M x = pullG (psi m)
    (GG (fun r => ep * (lam * (r + c))) (fun r => lam * (r + c)) (fun _ => 0) h al) x

/-- The connection form of the clutching map in the frame. -/
noncomputable def al : Fin 3 → Fin 3 → Coordinates 8 → ℝ := fun i a x =>
  let w := chB (io x).1 (io (B (iv i) x)).1
  ![(w 0 0).im, -(w 0 1).re, -(w 0 1).im] a


/-! ### Coordinates and the quadratic form -/

theorem io_apply (x : Coordinates 8) :
    io x = ((⟨x 0, x 1⟩, ⟨x 2, x 3⟩), (⟨x 4, x 5⟩, ⟨x 6, -x 7⟩)) := rfl

theorem nrm1 (x : Coordinates 8) : chNrm (io x).1 ^ 2 = nz x := by
  rw [chNrm_sq, io_apply, Complex.sq_norm, Complex.sq_norm, Complex.normSq_mk, Complex.normSq_mk,
    nz]
  ring

theorem nrm2 (x : Coordinates 8) : chNrm (io x).2 ^ 2 = nb x := by
  rw [chNrm_sq, io_apply, Complex.sq_norm, Complex.sq_norm, Complex.normSq_mk, Complex.normSq_mk,
    nb]
  ring

theorem chNrm_nonneg (z : ℂ × ℂ) : 0 ≤ chNrm z := Real.sqrt_nonneg _

theorem rz_eq (x : Coordinates 8) : rz x = chNrm (io x).1 := by
  rw [rz, ← nrm1, Real.sqrt_sq (chNrm_nonneg _)]

theorem rb_eq (x : Coordinates 8) : √(nb x) = chNrm (io x).2 := by
  rw [← nrm2, Real.sqrt_sq (chNrm_nonneg _)]

theorem io_mem {x : Coordinates 8} (hx : x ∈ VV) : io x ∈ chW := by
  refine ⟨chNrm_pos_iff.mp ?_, chNrm_pos_iff.mp ?_⟩
  · rw [← rz_eq]; exact Real.sqrt_pos.mpr hx.1
  · rw [← rb_eq]; exact Real.sqrt_pos.mpr hx.2

theorem mem_VV {x : Coordinates 8} (hx : io x ∈ chW) : x ∈ VV := by
  refine ⟨?_, ?_⟩
  · rw [← nrm1]; exact pow_pos (chNrm_pos_iff.mpr hx.1) 2
  · rw [← nrm2]; exact pow_pos (chNrm_pos_iff.mpr hx.2) 2

theorem isOpen_VV : IsOpen VV := isOpen_V

theorem B_val (x : Coordinates 8) (i : Fin 8) :
    B 0 x i = ![x 0, x 1, x 2, x 3, 0, 0, 0, 0] i ∧
    B 1 x i = ![-x 1, x 0, x 3, -x 2, 0, 0, 0, 0] i ∧
    B 2 x i = ![-x 2, -x 3, x 0, x 1, 0, 0, 0, 0] i ∧
    B 3 x i = ![-x 3, x 2, -x 1, x 0, 0, 0, 0, 0] i ∧
    B 4 x i = ![0, 0, 0, 0, -x 5, x 4, -x 7, x 6] i ∧
    B 5 x i = ![0, 0, 0, 0, -x 6, x 7, x 4, -x 5] i ∧
    B 6 x i = ![0, 0, 0, 0, -x 7, -x 6, x 5, x 4] i ∧
    B 7 x i = ![0, 0, 0, 0, x 4, x 5, x 6, x 7] i := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [B_apply] <;> fin_cases i <;>
    simp [Fin.sum_univ_eight, Mz]

/-- Pairing with the linear fields. -/
noncomputable def uu (d : Fin 8) (x v : Coordinates 8) : ℝ := ∑ i, B d x i * v i

theorem uu_val (x v : Coordinates 8) :
    uu 0 x v = x 0 * v 0 + x 1 * v 1 + x 2 * v 2 + x 3 * v 3 ∧
    uu 1 x v = -x 1 * v 0 + x 0 * v 1 + x 3 * v 2 - x 2 * v 3 ∧
    uu 2 x v = -x 2 * v 0 - x 3 * v 1 + x 0 * v 2 + x 1 * v 3 ∧
    uu 3 x v = -x 3 * v 0 + x 2 * v 1 - x 1 * v 2 + x 0 * v 3 ∧
    uu 4 x v = -x 5 * v 4 + x 4 * v 5 - x 7 * v 6 + x 6 * v 7 ∧
    uu 5 x v = -x 6 * v 4 + x 7 * v 5 + x 4 * v 6 - x 5 * v 7 ∧
    uu 6 x v = -x 7 * v 4 - x 6 * v 5 + x 5 * v 6 + x 4 * v 7 ∧
    uu 7 x v = x 4 * v 4 + x 5 * v 5 + x 6 * v 6 + x 7 * v 7 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [uu, B_val, Fin.sum_univ_eight] <;>
    simp <;> try ring

theorem hasFDerivAt_nb (x : Coordinates 8) :
    ∃ L : Coordinates 8 →L[ℝ] ℝ, HasFDerivAt nb L x ∧ ∀ v, L v = 2 * uu 7 x v := by
  have h : ∀ i : Fin 8, HasFDerivAt (fun y : Coordinates 8 => y i ^ 2) _ x := fun i =>
    ((PiLp.proj 2 (fun _ : Fin 8 => ℝ) i : Coordinates 8 →L[ℝ] ℝ).hasFDerivAt (x := x)).pow 2
  refine ⟨_, (((h 4).add (h 5)).add (h 6)).add (h 7), fun v => ?_⟩
  rw [(uu_val x v).2.2.2.2.2.2.2]
  simp
  ring

theorem fderiv_nb (x v : Coordinates 8) : fderiv ℝ nb x v = 2 * uu 7 x v := by
  obtain ⟨L, h, e⟩ := hasFDerivAt_nb x
  rw [h.fderiv, e]

theorem fderiv_rz {x : Coordinates 8} (hx : 0 < nz x) (v : Coordinates 8) :
    fderiv ℝ rz x v = uu 0 x v / rz x ∧ DifferentiableAt ℝ rz x := by
  obtain ⟨L, h, e⟩ := hasFDerivAt_nz x
  have h1 : HasFDerivAt rz _ x := h.sqrt hx.ne'
  refine ⟨?_, h1.differentiableAt⟩
  rw [h1.fderiv]
  simp only [smul_apply, e, smul_eq_mul]
  have := rz_pos hx
  change 1 / (2 * rz x) * (2 * uu 0 x v) = _
  field_simp

theorem hasFDerivAt_io1 (x : Coordinates 8) : HasFDerivAt (fun y => (io y).1)
    ((ContinuousLinearMap.fst ℝ (ℂ × ℂ) (ℂ × ℂ)).comp (io : Coordinates 8 →L[ℝ] ChPair)) x :=
  ((ContinuousLinearMap.fst ℝ (ℂ × ℂ) (ℂ × ℂ)).comp (io : Coordinates 8 →L[ℝ] ChPair)).hasFDerivAt

theorem hasFDerivAt_io2 (x : Coordinates 8) : HasFDerivAt (fun y => (io y).2)
    ((ContinuousLinearMap.snd ℝ (ℂ × ℂ) (ℂ × ℂ)).comp (io : Coordinates 8 →L[ℝ] ChPair)) x :=
  ((ContinuousLinearMap.snd ℝ (ℂ × ℂ) (ℂ × ℂ)).comp (io : Coordinates 8 →L[ℝ] ChPair)).hasFDerivAt

theorem fderiv_nrm1 {x : Coordinates 8} (hx : x ∈ VV) (v : Coordinates 8) :
    fderiv ℝ chNrm (io x).1 (io v).1 = uu 0 x v / rz x := by
  have h := (hasFDerivAt_chNrm (io_mem hx).1).comp x (hasFDerivAt_io1 x)
  have e : chNrm ∘ (fun y : Coordinates 8 => (io y).1) = rz := funext fun y => (rz_eq y).symm
  rw [e] at h
  rw [← (fderiv_rz hx.1 v).1, h.fderiv]
  rfl

theorem fderiv_nrm2 {x : Coordinates 8} (hx : x ∈ VV) (v : Coordinates 8) :
    fderiv ℝ chNrm (io x).2 (io v).2 = uu 7 x v / √(nb x) := by
  have h := (hasFDerivAt_chNrm (io_mem hx).2).comp x (hasFDerivAt_io2 x)
  have e : chNrm ∘ (fun y : Coordinates 8 => (io y).2) = fun y => √(nb y) :=
    funext fun y => (rb_eq y).symm
  rw [e] at h
  obtain ⟨L, h1, e1⟩ := hasFDerivAt_nb x
  have h2 := h.unique (h1.sqrt hx.2.ne')
  have h3 := congrArg (fun M : Coordinates 8 →L[ℝ] ℝ => M v) h2
  have h4 : fderiv ℝ chNrm (io x).2 (io v).2 = 1 / (2 * √(nb x)) * (2 * uu 7 x v) := by
    rw [← e1]; exact h3
  have h5 : 0 < √(nb x) := Real.sqrt_pos.mpr hx.2
  rw [h4]
  field_simp

/-- The combination of the vertical fields with coefficients t. -/
noncomputable def ee (x : Coordinates 8) (t : Fin 3 → ℝ) : ℂ × ℂ :=
  t 0 • (io (B 4 x)).2 + t 1 • (io (B 5 x)).2 + t 2 • (io (B 6 x)).2

theorem nrm_ee (x : Coordinates 8) (t : Fin 3 → ℝ) :
    chNrm (ee x t) ^ 2 = nb x * (t 0 ^ 2 + t 1 ^ 2 + t 2 ^ 2) := by
  rw [chNrm_sq, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [ee, io_apply, B_val]
  simp [nb]
  ring

theorem act_ee (x : Coordinates 8) {w : Matrix (Fin 2) (Fin 2) ℂ}
    (h : ∀ i j, conj (w j i) + w i j = 0) (ht : w 0 0 + w 1 1 = 0) :
    chAct w (io x).2 = ee x ![(w 0 0).im, -(w 0 1).re, -(w 0 1).im] := by
  have h0 := congrArg Complex.re (h 0 0)
  have h1 := congrArg Complex.re (h 0 1)
  have h2 := congrArg Complex.im (h 0 1)
  have h3 := congrArg Complex.re ht
  have h4 := congrArg Complex.im ht
  simp at h0 h1 h2 h3 h4
  have g0 : (w 0 0).re = 0 := by linarith
  have g1 : (w 1 0).re = -(w 0 1).re := by linarith
  have g2 : (w 1 0).im = (w 0 1).im := by linarith
  have g3 : (w 1 1).re = 0 := by linarith
  have g4 : (w 1 1).im = -(w 0 0).im := by linarith
  simp only [ee, io_apply, B_val, chAct]
  refine Prod.ext ?_ ?_ <;> apply Complex.ext <;> simp [g0, g1, g2, g3, g4] <;> ring

theorem dec2 (x v : Coordinates 8) :
    nb x • (io v).2 = uu 7 x v • (io x).2 + ee x ![uu 4 x v, uu 5 x v, uu 6 x v] := by
  simp only [ee, io_apply, B_val, uu_val, nb]
  refine Prod.ext ?_ ?_ <;> apply Complex.ext <;> simp [-Complex.real_smul, Complex.smul_re, Complex.smul_im] <;> ring

theorem dec1 (x v : Coordinates 8) :
    nz x • (io v).1 = uu 0 x v • (io x).1 + uu 1 x v • (io (B 1 x)).1 + uu 2 x v • (io (B 2 x)).1
      + uu 3 x v • (io (B 3 x)).1 := by
  simp only [io_apply, B_val, uu_val, nz]
  refine Prod.ext ?_ ?_ <;> apply Complex.ext <;> simp [-Complex.real_smul, Complex.smul_re, Complex.smul_im] <;> ring

theorem ee_smul (x : Coordinates 8) (c : ℝ) (t : Fin 3 → ℝ) : ee x (fun a => c * t a) = c • ee x t := by
  simp only [ee, smul_add, smul_smul]

theorem ee_add (x : Coordinates 8) (t t' : Fin 3 → ℝ) :
    ee x (fun a => t a + t' a) = ee x t + ee x t' := by
  simp only [ee, add_smul]
  abel


theorem fderiv_dir2 {x : Coordinates 8} (hx : x ∈ VV) (v : Coordinates 8) :
    chNrm (io x).2 • fderiv ℝ chDir (io x).2 (io v).2
      = ee x (fun a => (nb x)⁻¹ * ![uu 4 x v, uu 5 x v, uu 6 x v] a) := by
  have hb : 0 < nb x := hx.2
  have hs : 0 < √(nb x) := Real.sqrt_pos.mpr hb
  have hq : √(nb x) * √(nb x) = nb x := Real.mul_self_sqrt hb.le
  have h1 := ch_decomp (io_mem hx).2 (io v).2
  have h2 := dec2 x v
  rw [fderiv_nrm2 hx] at h1
  have h3 : (uu 7 x v / √(nb x)) • chDir (io x).2 = ((nb x)⁻¹ * uu 7 x v) • (io x).2 := by
    rw [chDir, ← rb_eq, smul_smul]
    congr 1
    have h6 : (nb x)⁻¹ = (√(nb x))⁻¹ * (√(nb x))⁻¹ := by rw [← mul_inv, hq]
    rw [h6, div_eq_mul_inv]
    ring
  rw [h3] at h1
  have h4 : (io v).2 = (nb x)⁻¹ • (uu 7 x v • (io x).2 + ee x ![uu 4 x v, uu 5 x v, uu 6 x v]) := by
    rw [← h2, smul_smul, inv_mul_cancel₀ hb.ne', one_smul]
  rw [ee_smul]
  rw [smul_add, smul_smul] at h4
  have h5 := h1.symm.trans h4
  rw [add_comm] at h5
  exact add_left_cancel h5

theorem chB_add (z v w : ℂ × ℂ) (i j : Fin 2) :
    chB z (v + w) i j = chB z v i j + chB z w i j := by
  simp only [chB, chA, Matrix.of_apply, map_add, mul_add, Finset.sum_add_distrib]

theorem chB_smul (z : ℂ × ℂ) (t : ℝ) (v : ℂ × ℂ) (i j : Fin 2) :
    chB z (t • v) i j = t • chB z v i j := by
  simp only [chB, chA, Matrix.of_apply, map_smul, mul_smul_comm, Finset.smul_sum]

/-- The connection form on a vector. -/
theorem conn_val {x : Coordinates 8} (hx : x ∈ VV) (v : Coordinates 8) :
    ![(chB (io x).1 (io v).1 0 0).im, -(chB (io x).1 (io v).1 0 1).re,
      -(chB (io x).1 (io v).1 0 1).im]
      = fun a => (nz x)⁻¹ * (al 0 a x * uu 1 x v + al 1 a x * uu 2 x v + al 2 a x * uu 3 x v) := by
  have hz : 0 < nz x := hx.1
  have h4 : (io v).1 = (nz x)⁻¹ • (uu 0 x v • (io x).1 + uu 1 x v • (io (B 1 x)).1
      + uu 2 x v • (io (B 2 x)).1 + uu 3 x v • (io (B 3 x)).1) := by
    rw [← dec1, smul_smul, inv_mul_cancel₀ hz.ne', one_smul]
  have h5 : ∀ i j, chB (io x).1 (io v).1 i j = (nz x)⁻¹ • (uu 1 x v • chB (io x).1 (io (B 1 x)).1 i j
      + uu 2 x v • chB (io x).1 (io (B 2 x)).1 i j + uu 3 x v • chB (io x).1 (io (B 3 x)).1 i j) := by
    intro i j
    rw [h4]
    simp only [chB_smul, chB_add, chB_self (io_mem hx).1, Matrix.zero_apply, smul_zero, zero_add]
  funext a
  rw [h5, h5]
  fin_cases a <;> simp [al, iv] <;> ring

theorem fderiv_dir1 {x : Coordinates 8} (hx : x ∈ VV) (v : Coordinates 8) :
    chNrm (fderiv ℝ chDir (io x).1 (io v).1) ^ 2
      = (uu 1 x v / nz x) ^ 2 + (uu 2 x v / nz x) ^ 2 + (uu 3 x v / nz x) ^ 2 := by
  have hz : 0 < nz x := hx.1
  have h := chNrm_sq_polar (io_mem hx).1 (io v).1
  have hr := rz_pos hz
  have hq : rz x ^ 2 = nz x := Real.sq_sqrt hz.le
  rw [fderiv_nrm1 hx, nrm1, nrm1, div_pow, hq] at h
  have h2 : nz x * nz v = uu 0 x v ^ 2 + uu 1 x v ^ 2 + uu 2 x v ^ 2 + uu 3 x v ^ 2 := by
    simp only [uu_val, nz]; ring
  have h3 : chNrm (fderiv ℝ chDir (io x).1 (io v).1) ^ 2 = (nz v - uu 0 x v ^ 2 / nz x) / nz x := by
    rw [h]; field_simp; ring
  rw [h3]
  field_simp
  linarith

theorem fderiv_dir2' {x : Coordinates 8} (hx : x ∈ VV) (v : Coordinates 8) (s : ℝ) :
    chNrm (fderiv ℝ chDir (io x).2 (io v).2
        + s • chAct (chB (io x).1 (io v).1) (chDir (io x).2)) ^ 2
      = ∑ a, (s * ((nz x)⁻¹ * (al 0 a x * uu 1 x v + al 1 a x * uu 2 x v + al 2 a x * uu 3 x v))
        + (nb x)⁻¹ * ![uu 4 x v, uu 5 x v, uu 6 x v] a) ^ 2 := by
  have hb : 0 < nb x := hx.2
  have hn : 0 < chNrm (io x).2 := chNrm_pos_iff.mpr (io_mem hx).2
  have h1 : chNrm (io x).2 • (fderiv ℝ chDir (io x).2 (io v).2
      + s • chAct (chB (io x).1 (io v).1) (chDir (io x).2))
      = ee x (fun a => (nb x)⁻¹ * ![uu 4 x v, uu 5 x v, uu 6 x v] a + s * ((nz x)⁻¹ *
        (al 0 a x * uu 1 x v + al 1 a x * uu 2 x v + al 2 a x * uu 3 x v))) := by
    rw [ee_add, ee_smul x s, ← conn_val hx, smul_add, fderiv_dir2 hx,
      ← act_ee x (fun i j => chB_skew (io_mem hx).1 _ i j) (chB_trace (io_mem hx).1 _),
      smul_comm _ s, ← chAct_smul, chNrm_smul_dir _ (io_mem hx).2]
  have h2 := congrArg (fun z => chNrm z ^ 2) h1
  simp only [nrm_ee, chNrm_smul hn.le, mul_pow, nrm2] at h2
  rw [mul_left_cancel₀ hb.ne' h2, Fin.sum_univ_three]
  ring

/-- MAIN LEMMA: the metric in the coordinates of the chain. -/
theorem qf_GG (p q s : ℝ → ℝ) (h : ℝ) {x : Coordinates 8} (hx : x ∈ VV) (v : Coordinates 8) :
    qf (GG p q s h al x) v = (fderiv ℝ rz x v) ^ 2
      + p (rz x) ^ 2 * chNrm (fderiv ℝ chDir (io x).1 (io v).1) ^ 2
      + q (rz x) ^ 2 * chNrm (fderiv ℝ chDir (io x).2 (io v).2
        + s (rz x) • chAct (chB (io x).1 (io v).1) (chDir (io x).2)) ^ 2
      + h ^ 2 * (fderiv ℝ nb x v / (2 * nb x)) ^ 2 := by
  have hz : 0 < nz x := hx.1
  have hb : 0 < nb x := hx.2
  have hr := rz_pos hz
  have hq : rz x * rz x = nz x := Real.mul_self_sqrt hz.le
  have l0 : len 0 x = nz x := rfl
  have l7 : len 7 x = nb x := rfl
  have lv : ∀ a, len (iv a) x = nz x := fun a => by fin_cases a <;> rfl
  have lw : ∀ a, len (iw a) x = nb x := fun a => by fin_cases a <;> rfl
  have e : ∀ a, ∑ i, θ p q s h al a x i * v i = ∑ d, ww p q s h al a d x * (uu d x v / len d x) := by
    intro a
    simp only [θ, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [uu, Finset.sum_div, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [qf, GG_quad, fderiv_dir1 hx, fderiv_dir2' hx, fderiv_nb, (fderiv_rz hz v).1]
  simp only [e]
  simp only [ww, sum8, knd_0, knd_7, knd_iv, knd_iw, idx_iv, idx_iw, wT, l0,
      l7, lv, lw, zero_mul, Finset.sum_const_zero, add_zero, zero_add, ite_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have e1 : rz x * (uu 0 x v / nz x) = uu 0 x v / rz x := by
    rw [← hq]; field_simp
  have e2 : 2 * uu 7 x v / (2 * nb x) = uu 7 x v / nb x := by field_simp
  rw [e1, e2]
  simp only [Fin.sum_univ_three]
  simp [iv, iw]
  ring

/-! ### Pull-backs -/

theorem qf_pull {F : Coordinates 8 → Coordinates 8} {x : Coordinates 8}
    (hF : DifferentiableAt ℝ F x) (H : Coordinates 8 → Matrix (Fin 8) (Fin 8) ℝ)
    (v : Coordinates 8) : qf (pullG F H x) v = qf (H (F x)) (fderiv ℝ F x v) := by
  have h : ∀ k, ∑ i, v i * coordinateDeriv i (fun z => F z k) x = fderiv ℝ F x v k := by
    intro k
    have h1 : HasFDerivAt (fun z => F z k)
        ((EuclideanSpace.proj k : Coordinates 8 →L[ℝ] ℝ).comp (fderiv ℝ F x)) x :=
      (EuclideanSpace.proj k : Coordinates 8 →L[ℝ] ℝ).hasFDerivAt.comp x hF.hasFDerivAt
    have hv : v = ∑ i, v i • (EuclideanSpace.single i (1 : ℝ) : Coordinates 8) := by
      have h2 := (EuclideanSpace.basisFun (Fin 8) ℝ).sum_repr v
      simpa using h2.symm
    have h2 := congrArg (fun w => ((EuclideanSpace.proj k : Coordinates 8 →L[ℝ] ℝ).comp
      (fderiv ℝ F x)) w) hv
    simp only [map_sum, map_smul, smul_eq_mul] at h2
    simp only [coordinateDeriv, h1.fderiv]
    exact h2.symm
  refine (pull_alg (fun k l => H (F x) k l) (fun i k => coordinateDeriv i (fun z => F z k) x)
    (fun i => v i) (fun i => v i)).trans ?_
  simp only [h]
  rfl

theorem eq_of_qf {M N : Matrix (Fin 8) (Fin 8) ℝ} (hM : ∀ i j, M i j = M j i)
    (hN : ∀ i j, N i j = N j i) (h : ∀ v, qf M v = qf N v) : M = N := by
  have key : ∀ (K : Matrix (Fin 8) (Fin 8) ℝ) i j, (∀ i j, K i j = K j i) →
      qf K (EuclideanSpace.single i 1 + EuclideanSpace.single j 1)
        = K i i + K j j + 2 * K i j := by
    intro K i j hK
    simp only [qf, PiLp.add_apply, EuclideanSpace.single_apply, mul_add, add_mul,
      Finset.sum_add_distrib, mul_ite, ite_mul, mul_one, mul_zero, zero_mul,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [hK j i]
    ring
  have diag : ∀ i, M i i = N i i := by
    intro i
    have h1 := h (EuclideanSpace.single i 1 + EuclideanSpace.single i 1)
    rw [key M i i hM, key N i i hN] at h1
    linarith
  ext i j
  have h1 := h (EuclideanSpace.single i 1 + EuclideanSpace.single j 1)
  rw [key M i j hM, key N i j hN, diag i, diag j] at h1
  linarith


/-! ### Links with two sizes -/

/-- The link part of the metric, sizes P and Q. -/
noncomputable def lk (P Q S : ℝ) (x y : ChPair) : ℝ :=
  P ^ 2 * chNrm (fderiv ℝ chDir x.1 y.1) ^ 2 +
    Q ^ 2 * chNrm (fderiv ℝ chDir x.2 y.2 + S • chAct (chB x.1 y.1) (chDir x.2)) ^ 2

theorem lk_one {P Q : ℝ} {x : ChPair} (hx : x ∈ chW) (y : ChPair) :
    lk P Q 1 x y = lk P Q 0 (chF x) (fderiv ℝ chF x y) := by
  have h := chQ_one_eq hx y
  have e1 : (fderiv ℝ chF x y).1 = y.1 := by rw [fderiv_chF hx.1]
  have e2 : (chF x).1 = x.1 := rfl
  unfold chQ at h
  unfold lk
  rw [e1, e2] at h ⊢
  have h2 := add_left_cancel h
  rw [h2]

theorem lk_rot {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (P Q s : ℝ) {x : ChPair} (hx : x ∈ chW)
    (y : ChPair) :
    lk P Q s (chRot a b (a * b) (conj b) x) (chRot a b (a * b) (conj b) y) = lk P Q s x y := by
  have h := chQ_rot ha hb s hx y
  have e : chNrm (fderiv ℝ chDir (chRot a b (a * b) (conj b) x).1
      (chRot a b (a * b) (conj b) y).1) = chNrm (fderiv ℝ chDir x.1 y.1) := by
    change chNrm (fderiv ℝ chDir (a * x.1.1, b * x.1.2) (a * y.1.1, b * y.1.2)) = _
    rw [fderiv_chDir_rot ha hb hx.1, chNrm_rot ha hb]
  unfold chQ at h
  unfold lk
  rw [e] at h ⊢
  have h2 := add_left_cancel h
  rw [h2]

theorem lk_rot_zero {a b c d : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1) (hd : ‖d‖ = 1)
    (P Q : ℝ) {x : ChPair} (hx : x ∈ chW) (y : ChPair) :
    lk P Q 0 (chRot a b c d x) (chRot a b c d y) = lk P Q 0 x y := by
  have e : chNrm (fderiv ℝ chDir (chRot a b c d x).1 (chRot a b c d y).1)
      = chNrm (fderiv ℝ chDir x.1 y.1) := by
    change chNrm (fderiv ℝ chDir (a * x.1.1, b * x.1.2) (a * y.1.1, b * y.1.2)) = _
    rw [fderiv_chDir_rot ha hb hx.1, chNrm_rot ha hb]
  have e' : chNrm (fderiv ℝ chDir (chRot a b c d x).2 (chRot a b c d y).2)
      = chNrm (fderiv ℝ chDir x.2 y.2) := by
    change chNrm (fderiv ℝ chDir (c * x.2.1, d * x.2.2) (c * y.2.1, d * y.2.2)) = _
    rw [fderiv_chDir_rot hc hd hx.2, chNrm_rot hc hd]
  simp only [lk, zero_smul, add_zero, e, e']

theorem lk_of_dir {f g : ChPair → ChPair} (h : ChGood f g) (L : ℂ × ℂ →L[ℝ] ℂ × ℂ)
    (hL : ∀ v, chNrm (L v) = chNrm v) (h1 : ∀ x ∈ chW, chDir (f x).1 = L (chDir x.2))
    (h2 : ∀ x ∈ chW, chDir (f x).2 = chDir x.1) (P Q : ℝ) {x : ChPair} (hx : x ∈ chW)
    (y : ChPair) : lk Q P 0 (f x) (fderiv ℝ f x y) = lk P Q 0 x y := by
  have hfx := h.mapsTo hx
  have a1 := (hasFDerivAt_chDir hfx.1).comp x (h.hasFDerivAt hx).fst
  have a2 := (hasFDerivAt_chDir hfx.2).comp x (h.hasFDerivAt hx).snd
  have b1 := L.hasFDerivAt.comp x ((hasFDerivAt_chDir hx.2).comp x (hasFDerivAt_id x).snd)
  have b2 := (hasFDerivAt_chDir hx.1).comp x (hasFDerivAt_id x).fst
  have ev1 : (fun x : ChPair => chDir (f x).1) =ᶠ[nhds x] (fun x : ChPair => L (chDir x.2)) := by
    filter_upwards [isOpen_chW.mem_nhds hx] with z hz
    exact h1 z hz
  have ev2 : (fun x : ChPair => chDir (f x).2) =ᶠ[nhds x] (fun x : ChPair => chDir x.1) := by
    filter_upwards [isOpen_chW.mem_nhds hx] with z hz
    exact h2 z hz
  have c1 : fderiv ℝ chDir (f x).1 (fderiv ℝ f x y).1 = L (fderiv ℝ chDir x.2 y.2) :=
    congrArg (fun M : ChPair →L[ℝ] ℂ × ℂ => M y) (a1.unique (b1.congr_of_eventuallyEq ev1))
  have c2 : fderiv ℝ chDir (f x).2 (fderiv ℝ f x y).2 = fderiv ℝ chDir x.1 y.1 :=
    congrArg (fun M : ChPair →L[ℝ] ℂ × ℂ => M y) (a2.unique (b2.congr_of_eventuallyEq ev2))
  simp only [lk, zero_smul, add_zero]
  rw [c1, c2, hL, add_comm]

theorem lk_swap (P Q : ℝ) {x : ChPair} (hx : x ∈ chW) (y : ChPair) :
    lk Q P 0 (chSwap x) (fderiv ℝ chSwap x y) = lk P Q 0 x y :=
  lk_of_dir chGood_swap (ContinuousLinearMap.id ℝ (ℂ × ℂ)) (fun _ => rfl)
    (fun _ hz => chDir_swap_fst hz) (fun _ hz => chDir_swap_snd hz) P Q hx y

theorem lk_J (P Q : ℝ) {x : ChPair} (hx : x ∈ chW) (y : ChPair) :
    lk Q P 0 (chJ x) (fderiv ℝ chJ x y) = lk P Q 0 x y :=
  lk_of_dir chGood_J ((ContinuousLinearMap.fst ℝ ℂ ℂ).prod
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (ContinuousLinearMap.snd ℝ ℂ ℂ)))
    (fun v => chNrm_conj v)
    (fun z hz => by
      show chDir (chConj (chSwap z).1) = chConj (chDir z.2)
      rw [chDir_conj, chDir_swap_fst hz])
    (fun z hz => chDir_swap_snd hz) P Q hx y

theorem lk_glue_zero (P Q : ℝ) {x : ChPair} (hx : x ∈ chW) (y : ChPair) :
    lk Q P 1 (chPsi 0 x) (fderiv ℝ (chPsi 0) x y) = lk P Q 0 x y := by
  have hp := (chGood_psi 0).mapsTo hx
  have h1 := (chGood_F.hasFDerivAt hp).comp x ((chGood_psi 0).hasFDerivAt hx)
  have ev : chSwap =ᶠ[nhds x] (chF ∘ chPsi 0) := by
    filter_upwards [isOpen_chW.mem_nhds hx] with z hz
    exact (chF_psi_zero hz).symm
  have h2 : fderiv ℝ chF (chPsi 0 x) (fderiv ℝ (chPsi 0) x y) = fderiv ℝ chSwap x y :=
    congrArg (fun M : ChPair →L[ℝ] ChPair => M y)
      ((h1.congr_of_eventuallyEq ev).unique (chGood_swap.hasFDerivAt hx))
  rw [lk_one hp, h2, chF_psi_zero hx, lk_swap P Q hx]

theorem lk_glue_succ (m : ℕ) (P Q : ℝ) {x : ChPair} (hx : x ∈ chW) (y : ChPair) :
    lk Q P 1 (chPsi (m + 1) x) (fderiv ℝ (chPsi (m + 1)) x y) =
      lk P Q 0 (chPsi m x) (fderiv ℝ (chPsi m) x y) := by
  have hp := (chGood_psi (m + 1)).mapsTo hx
  have hm := (chGood_psi m).mapsTo hx
  have h1 := (chGood_F.hasFDerivAt hp).comp x ((chGood_psi (m + 1)).hasFDerivAt hx)
  have h3 := (chGood_J.hasFDerivAt hm).comp x ((chGood_psi m).hasFDerivAt hx)
  have ev : (chJ ∘ chPsi m) =ᶠ[nhds x] (chF ∘ chPsi (m + 1)) := by
    filter_upwards [isOpen_chW.mem_nhds hx] with z hz
    exact (chF_psi_succ m hz).symm
  have h2 : fderiv ℝ chF (chPsi (m + 1) x) (fderiv ℝ (chPsi (m + 1)) x y) =
      fderiv ℝ chJ (chPsi m x) (fderiv ℝ (chPsi m) x y) :=
    congrArg (fun M : ChPair →L[ℝ] ChPair => M y)
      ((h1.congr_of_eventuallyEq ev).unique h3)
  rw [lk_one hp, h2, chF_psi_succ m hx, lk_J P Q hm]

/-! ### The chain in real coordinates -/

theorem io_psi (m : ℕ) (x : Coordinates 8) : io (psi m x) = chPsi m (io x) :=
  io.apply_symm_apply _

theorem io_rot (c : ℂ) (x : Coordinates 8) : io (rot c x) = chRot 1 c c c (io x) :=
  io.apply_symm_apply _

theorem psi_VV (m : ℕ) {x : Coordinates 8} (hx : x ∈ VV) : psi m x ∈ VV :=
  mem_VV (by rw [io_psi]; exact (chGood_psi m).mapsTo (io_mem hx))

theorem rot_VV {c : ℂ} (hc : ‖c‖ = 1) {x : Coordinates 8} (hx : x ∈ VV) : rot c x ∈ VV :=
  mem_VV (by rw [io_rot]; exact chRot_mem norm_one hc hc hc (io_mem hx))

theorem nz_psi (m : ℕ) {x : Coordinates 8} (hx : x ∈ VV) : nz (psi m x) = nz x := by
  rw [← nrm1, ← nrm1, io_psi, (chGood_psi m).norm_fst _ (io_mem hx)]

theorem nb_psi (m : ℕ) {x : Coordinates 8} (hx : x ∈ VV) : nb (psi m x) = nb x := by
  rw [← nrm2, ← nrm2, io_psi, (chGood_psi m).norm_snd _ (io_mem hx)]

theorem nz_rot {c : ℂ} (hc : ‖c‖ = 1) (x : Coordinates 8) : nz (rot c x) = nz x := by
  rw [← nrm1, ← nrm1, io_rot]
  exact congrArg (· ^ 2) (chNrm_rot norm_one hc _)

theorem nb_rot {c : ℂ} (hc : ‖c‖ = 1) (x : Coordinates 8) : nb (rot c x) = nb x := by
  rw [← nrm2, ← nrm2, io_rot]
  exact congrArg (· ^ 2) (chNrm_rot hc hc _)

theorem hasFDerivAt_psi (m : ℕ) {x : Coordinates 8} (hx : x ∈ VV) : HasFDerivAt (psi m)
    ((io.symm : ChPair →L[ℝ] Coordinates 8).comp ((fderiv ℝ (chPsi m) (io x)).comp
      (io : Coordinates 8 →L[ℝ] ChPair))) x :=
  (io.symm : ChPair →L[ℝ] Coordinates 8).hasFDerivAt.comp x
    (((chGood_psi m).hasFDerivAt (io_mem hx)).comp x
      (io : Coordinates 8 →L[ℝ] ChPair).hasFDerivAt)

theorem io_dpsi (m : ℕ) {x : Coordinates 8} (hx : x ∈ VV) (v : Coordinates 8) :
    io (fderiv ℝ (psi m) x v) = fderiv ℝ (chPsi m) (io x) (io v) := by
  rw [(hasFDerivAt_psi m hx).fderiv]
  exact io.apply_symm_apply _

theorem hasFDerivAt_rot (c : ℂ) (x : Coordinates 8) :
    ∃ L : Coordinates 8 →L[ℝ] Coordinates 8, (∀ y, L y = rot c y) ∧ HasFDerivAt (rot c) L x := by
  obtain ⟨L, h1, h2⟩ := hasFDerivAt_chRot 1 c c c (io x)
  refine ⟨(io.symm : ChPair →L[ℝ] Coordinates 8).comp (L.comp
    (io : Coordinates 8 →L[ℝ] ChPair)), fun y => ?_, ?_⟩
  · change io.symm (L (io y)) = _
    rw [h1]
    rfl
  · exact (io.symm : ChPair →L[ℝ] Coordinates 8).hasFDerivAt.comp x
      (h2.comp x (io : Coordinates 8 →L[ℝ] ChPair).hasFDerivAt)

theorem inv_fd {F : Coordinates 8 → Coordinates 8} {L : Coordinates 8 →L[ℝ] Coordinates 8}
    {x : Coordinates 8} (hF : HasFDerivAt F L x) {f : Coordinates 8 → ℝ}
    (h : ∀ᶠ y in 𝓝 x, f (F y) = f y) (hd : DifferentiableAt ℝ f (F x)) (v : Coordinates 8) :
    fderiv ℝ f (F x) (L v) = fderiv ℝ f x v := by
  have h1 : HasFDerivAt (f ∘ F) ((fderiv ℝ f (F x)).comp L) x := hd.hasFDerivAt.comp x hF
  have h2 : HasFDerivAt f ((fderiv ℝ f (F x)).comp L) x :=
    h1.congr_of_eventuallyEq (h.mono fun y hy => hy.symm)
  rw [h2.fderiv]
  rfl

theorem rz_congr {x y : Coordinates 8} (h : nz x = nz y) : rz x = rz y := by rw [rz, rz, h]

theorem diff_nb (x : Coordinates 8) : DifferentiableAt ℝ nb x :=
  (hasFDerivAt_nb x).choose_spec.1.differentiableAt

theorem qf_GG' (p q s : ℝ → ℝ) (h : ℝ) {x : Coordinates 8} (hx : x ∈ VV) (v : Coordinates 8) :
    qf (GG p q s h al x) v = (fderiv ℝ rz x v) ^ 2
      + lk (p (rz x)) (q (rz x)) (s (rz x)) (io x) (io v)
      + h ^ 2 * (fderiv ℝ nb x v / (2 * nb x)) ^ 2 := by
  rw [qf_GG p q s h hx, lk]
  ring

/-- The pull-back by the chain. -/
theorem qf_psi (m : ℕ) (p q s : ℝ → ℝ) (h : ℝ) {x : Coordinates 8} (hx : x ∈ VV)
    (v : Coordinates 8) :
    qf (pullG (psi m) (GG p q s h al) x) v = (fderiv ℝ rz x v) ^ 2
      + lk (p (rz x)) (q (rz x)) (s (rz x)) (chPsi m (io x)) (fderiv ℝ (chPsi m) (io x) (io v))
      + h ^ 2 * (fderiv ℝ nb x v / (2 * nb x)) ^ 2 := by
  have hd := (hasFDerivAt_psi m hx).differentiableAt
  have hy := psi_VV m hx
  rw [qf_pull hd, qf_GG' p q s h hy, io_dpsi m hx, io_psi, rz_congr (nz_psi m hx), nb_psi m hx,
    inv_fd hd.hasFDerivAt (f := rz) _ (fderiv_rz hy.1 0).2,
    inv_fd hd.hasFDerivAt (f := nb) _ (diff_nb _)]
  · filter_upwards [isOpen_VV.mem_nhds hx] with y hy using nb_psi m hy
  · filter_upwards [isOpen_VV.mem_nhds hx] with y hy using rz_congr (nz_psi m hy)

theorem pullG_symm (F : Coordinates 8 → Coordinates 8) (p q s : ℝ → ℝ) (h : ℝ)
    (x : Coordinates 8) (i j : Fin 8) :
    pullG F (GG p q s h al) x i j = pullG F (GG p q s h al) x j i := by
  simp only [pullG]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [GG_symm]
  ring

theorem glue_zero {p q s p' q' s' : ℝ → ℝ} {h : ℝ} {x : Coordinates 8} (hx : x ∈ VV)
    (h1 : p' (rz x) = q (rz x)) (h2 : q' (rz x) = p (rz x)) (h3 : s (rz x) = 0)
    (h4 : s' (rz x) = 1) :
    pullG (psi 0) (GG p' q' s' h al) x = GG p q s h al x := by
  refine eq_of_qf (pullG_symm _ _ _ _ _ _) (GG_symm _ _ _ _ _ _) fun v => ?_
  rw [qf_psi 0 _ _ _ _ hx, qf_GG' _ _ _ _ hx, h1, h2, h3, h4, lk_glue_zero _ _ (io_mem hx)]

theorem glue_succ (m : ℕ) {p q s p' q' s' : ℝ → ℝ} {h : ℝ} {x : Coordinates 8} (hx : x ∈ VV)
    (h1 : p' (rz x) = q (rz x)) (h2 : q' (rz x) = p (rz x)) (h3 : s (rz x) = 0)
    (h4 : s' (rz x) = 1) :
    pullG (psi (m + 1)) (GG p' q' s' h al) x = pullG (psi m) (GG p q s h al) x := by
  refine eq_of_qf (pullG_symm _ _ _ _ _ _) (pullG_symm _ _ _ _ _ _) fun v => ?_
  rw [qf_psi (m + 1) _ _ _ _ hx, qf_psi m _ _ _ _ hx, h1, h2, h3, h4,
    lk_glue_succ m _ _ (io_mem hx)]

theorem rot_rad {c : ℂ} (hc : ‖c‖ = 1) {x : Coordinates 8} (hx : x ∈ VV) (v : Coordinates 8) :
    fderiv ℝ rz (rot c x) (rot c v) = fderiv ℝ rz x v ∧
    fderiv ℝ nb (rot c x) (rot c v) = fderiv ℝ nb x v := by
  obtain ⟨L, h1, h2⟩ := hasFDerivAt_rot c x
  rw [← h1 v]
  exact ⟨inv_fd h2 (f := rz) (Eventually.of_forall fun y => rz_congr (nz_rot hc y))
      (fderiv_rz (rot_VV hc hx).1 0).2 v,
    inv_fd h2 (f := nb) (Eventually.of_forall fun y => nb_rot hc y) (diff_nb _) v⟩

theorem rot_inv (m : ℕ) {p q s : ℝ → ℝ} {h : ℝ} {c : ℂ} (hc : ‖c‖ = 1) {x : Coordinates 8}
    (hx : x ∈ VV) (v : Coordinates 8) :
    qf (pullG (psi m) (GG p q s h al) (rot c x)) (rot c v)
      = qf (pullG (psi m) (GG p q s h al) x) v := by
  have ha : ‖c ^ (m + 1)‖ = 1 := by rw [norm_pow, hc, one_pow]
  have e : c ^ (m + 2) = c ^ (m + 1) * c := pow_succ c (m + 1)
  rw [qf_psi m _ _ _ _ (rot_VV hc hx), qf_psi m _ _ _ _ hx, (rot_rad hc hx v).1,
    (rot_rad hc hx v).2, rz_congr (nz_rot hc x), nb_rot hc x, io_rot, io_rot,
    chPsi_rot hc m (io_mem hx), fderiv_chPsi_rot hc m (io_mem hx), e,
    lk_rot ha hc _ _ _ ((chGood_psi m).mapsTo (io_mem hx))]

theorem rot_inv_id {p q s : ℝ → ℝ} {h : ℝ} {c : ℂ} (hc : ‖c‖ = 1) {x : Coordinates 8}
    (hx : x ∈ VV) (hs : s (rz x) = 0) (v : Coordinates 8) :
    qf (GG p q s h al (rot c x)) (rot c v) = qf (GG p q s h al x) v := by
  rw [qf_GG' _ _ _ _ (rot_VV hc hx), qf_GG' _ _ _ _ hx, (rot_rad hc hx v).1,
    (rot_rad hc hx v).2, rz_congr (nz_rot hc x), nb_rot hc x, io_rot, io_rot, hs,
    lk_rot_zero norm_one hc hc hc _ _ (io_mem hx)]

/-- The end metric in the coordinates of the chain. -/
theorem end_quad (m : ℕ) {p q s : ℝ → ℝ} {h : ℝ} {x : Coordinates 8} (hx : x ∈ VV)
    (hs : s (rz x) = 0) (v : Coordinates 8) :
    qf (pullG (psi m) (GG p q s h al) x) v = (fderiv ℝ rz x v) ^ 2
      + p (rz x) ^ 2 * chNrm (fderiv ℝ (fun y => chDir (chPsi m (io y)).1) x v) ^ 2
      + q (rz x) ^ 2 * chNrm (fderiv ℝ (fun y => chDir (chPsi m (io y)).2) x v) ^ 2
      + h ^ 2 * (fderiv ℝ nb x v / (2 * nb x)) ^ 2 := by
  have hp := (chGood_psi m).mapsTo (io_mem hx)
  have h0 : HasFDerivAt (fun y : Coordinates 8 => chPsi m (io y))
      ((fderiv ℝ (chPsi m) (io x)).comp (io : Coordinates 8 →L[ℝ] ChPair)) x :=
    ((chGood_psi m).hasFDerivAt (io_mem hx)).comp x (io : Coordinates 8 →L[ℝ] ChPair).hasFDerivAt
  have h1 : fderiv ℝ (fun y => chDir (chPsi m (io y)).1) x v
      = fderiv ℝ chDir (chPsi m (io x)).1 (fderiv ℝ (chPsi m) (io x) (io v)).1 := by
    have k1 : HasFDerivAt (fun y : Coordinates 8 => chDir (chPsi m (io y)).1)
        ((fderiv ℝ chDir (chPsi m (io x)).1).comp
          ((ContinuousLinearMap.fst ℝ (ℂ × ℂ) (ℂ × ℂ)).comp
            ((fderiv ℝ (chPsi m) (io x)).comp (io : Coordinates 8 →L[ℝ] ChPair)))) x :=
      HasFDerivAt.comp (g := chDir) (f := fun y : Coordinates 8 => (chPsi m (io y)).1) x
        (hasFDerivAt_chDir hp.1) h0.fst
    rw [k1.fderiv]
    rfl
  have h2 : fderiv ℝ (fun y => chDir (chPsi m (io y)).2) x v
      = fderiv ℝ chDir (chPsi m (io x)).2 (fderiv ℝ (chPsi m) (io x) (io v)).2 := by
    have k1 : HasFDerivAt (fun y : Coordinates 8 => chDir (chPsi m (io y)).2)
        ((fderiv ℝ chDir (chPsi m (io x)).2).comp
          ((ContinuousLinearMap.snd ℝ (ℂ × ℂ) (ℂ × ℂ)).comp
            ((fderiv ℝ (chPsi m) (io x)).comp (io : Coordinates 8 →L[ℝ] ChPair)))) x :=
      HasFDerivAt.comp (g := chDir) (f := fun y : Coordinates 8 => (chPsi m (io y)).2) x
        (hasFDerivAt_chDir hp.2) h0.snd
    rw [k1.fderiv]
    rfl
  rw [qf_psi m _ _ _ _ hx, h1, h2, hs, lk, zero_smul, add_zero]
  ring

theorem id_ok : DiffOK (fun x => x) where
  smooth := fun _ _ => contDiffAt_id
  nz_eq := fun _ _ => rfl
  nb_eq := fun _ _ => rfl
  inv := fun x _ => by
    rw [fderiv_id']
    exact ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩
  radial := fun x _ => by
    rw [fderiv_id']
    rfl

theorem io_B0 (x : Coordinates 8) : io (B 0 x) = ((io x).1, 0) := by
  simp only [io_apply, B_val]
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_) <;> apply Complex.ext <;> simp

theorem psi_ok (m : ℕ) : DiffOK (psi m) where
  smooth := fun x hx => by
    have h1 : ContDiffAt ℝ ∞ (chPsi m) (io x) :=
      (chGood_psi m).smooth.contDiffAt (isOpen_chW.mem_nhds (io_mem hx))
    exact io.symm.contDiff.contDiffAt.comp x (h1.comp x io.contDiff.contDiffAt)
  nz_eq := fun x hx => nz_psi m hx
  nb_eq := fun x hx => nb_psi m hx
  inv := fun x hx => by
    have hX := io_mem hx
    have hY := (chGood_psi m).mapsTo hX
    have d1 := (chGood_psi m).hasFDerivAt hX
    have d2 := (chGood_psi m).symm.hasFDerivAt hY
    have d3 : HasFDerivAt (chPsi m) (fderiv ℝ (chPsi m) (io x)) (chPsiInv m (chPsi m (io x))) := by
      rw [(chGood_psi m).left_inv _ hX]; exact d1
    have e1 : ∀ v, fderiv ℝ (chPsiInv m) (chPsi m (io x)) (fderiv ℝ (chPsi m) (io x) v) = v := by
      intro v
      have ev : (id : ChPair → ChPair) =ᶠ[𝓝 (io x)] (chPsiInv m ∘ chPsi m) := by
        filter_upwards [isOpen_chW.mem_nhds hX] with z hz
        exact ((chGood_psi m).left_inv z hz).symm
      exact congrArg (fun M : ChPair →L[ℝ] ChPair => M v)
        (((d2.comp (io x) d1).congr_of_eventuallyEq ev).unique (hasFDerivAt_id (io x)))
    have e2 : ∀ v, fderiv ℝ (chPsi m) (io x) (fderiv ℝ (chPsiInv m) (chPsi m (io x)) v) = v := by
      intro v
      have ev : (id : ChPair → ChPair) =ᶠ[𝓝 (chPsi m (io x))] (chPsi m ∘ chPsiInv m) := by
        filter_upwards [isOpen_chW.mem_nhds hY] with z hz
        exact ((chGood_psi m).right_inv z hz).symm
      exact congrArg (fun M : ChPair →L[ℝ] ChPair => M v)
        (((d3.comp (chPsi m (io x)) d2).congr_of_eventuallyEq ev).unique
          (hasFDerivAt_id (chPsi m (io x))))
    rw [(hasFDerivAt_psi m hx).fderiv]
    refine ContinuousLinearMap.IsInvertible.of_inverse
      (g := (io.symm : ChPair →L[ℝ] Coordinates 8).comp
        ((fderiv ℝ (chPsiInv m) (chPsi m (io x))).comp (io : Coordinates 8 →L[ℝ] ChPair))) ?_ ?_
    · refine ContinuousLinearMap.ext fun v => ?_
      change io.symm (fderiv ℝ (chPsi m) (io x) (io (io.symm (fderiv ℝ (chPsiInv m)
        (chPsi m (io x)) (io v))))) = v
      rw [io.apply_symm_apply, e2, io.symm_apply_apply]
    · refine ContinuousLinearMap.ext fun v => ?_
      change io.symm (fderiv ℝ (chPsiInv m) (chPsi m (io x)) (io (io.symm (fderiv ℝ (chPsi m)
        (io x) (io v))))) = v
      rw [io.apply_symm_apply, e1, io.symm_apply_apply]
  radial := fun x hx => by
    apply io.injective
    rw [io_dpsi m hx, io_B0, io_B0, io_psi]
    have hX := io_mem hx
    have k : ∀ X : ChPair, HasDerivAt (fun t : ℝ => chScale t 1 X) (X.1, 0) 1 := by
      intro X
      rw [show ((X.1, 0) : ChPair) = ((1 : ℝ) • X.1, 0) by rw [one_smul]]
      exact ((hasDerivAt_id (1 : ℝ)).smul_const X.1).prodMk
        (hasDerivAt_const (1 : ℝ) ((1 : ℝ) • X.2))
    have k0 : ∀ X : ChPair, chScale 1 1 X = X := fun X => by simp [chScale]
    have k2 : HasFDerivAt (chPsi m) (fderiv ℝ (chPsi m) (io x)) (chScale 1 1 (io x)) := by
      rw [k0]; exact (chGood_psi m).hasFDerivAt hX
    have k3 := k2.comp_hasDerivAt (1 : ℝ) (k (io x))
    have ev : (fun t : ℝ => chScale t 1 (chPsi m (io x))) =ᶠ[𝓝 1]
        (chPsi m ∘ fun t : ℝ => chScale t 1 (io x)) := by
      filter_upwards [lt_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with t ht
      exact (chPsi_scale ht one_pos m (io x)).symm
    exact (k3.congr_of_eventuallyEq ev).unique (k (chPsi m (io x)))


/-! ### The connection form -/

/-- Entries of the connection matrix along the fields. -/
noncomputable def tt (j : Fin 3) (r s : Fin 2) (y : Coordinates 8) : ℂ :=
  chB (io y).1 (io (B (iv j) y)).1 r s

theorem al_eq (j a : Fin 3) (y : Coordinates 8) :
    al j a y = ![(tt j 0 0 y).im, -(tt j 0 1 y).re, -(tt j 0 1 y).im] a := rfl

theorem io1_ne {x : Coordinates 8} (hx : 0 < nz x) : (io x).1 ≠ 0 := by
  apply chNrm_pos_iff.mp
  rw [← rz_eq]
  exact rz_pos hx

theorem smooth_tt (j : Fin 3) (r s : Fin 2) {x : Coordinates 8} (hx : 0 < nz x) :
    ContDiffAt ℝ ∞ (tt j r s) x := by
  have h : ContDiffAt ℝ ∞ (fun y : Coordinates 8 => (((io y).1, (io (B (iv j) y)).1) : ChPair)) x :=
    ((contDiff_fst.comp io.contDiff).prodMk
      (contDiff_fst.comp (io.contDiff.comp (B (iv j)).contDiff))).contDiffAt
  exact ContDiffAt.comp (g := fun X : ChPair => chB X.1 X.2 r s) x
    (contDiffAt_chB (x := ((io x).1, (io (B (iv j) x)).1)) (io1_ne hx) r s) h

theorem smooth_al (j a : Fin 3) {x : Coordinates 8} (hx : 0 < nz x) :
    ContDiffAt ℝ ∞ (al j a) x := by
  have h0 := Complex.imCLM.contDiff.contDiffAt.comp x (smooth_tt j 0 0 hx)
  have h1 := Complex.reCLM.contDiff.contDiffAt.comp x (smooth_tt j 0 1 hx)
  have h2 := Complex.imCLM.contDiff.contDiffAt.comp x (smooth_tt j 0 1 hx)
  fin_cases a
  · exact h0
  · exact h1.neg
  · exact h2.neg

theorem fderiv_al (j a : Fin 3) {x : Coordinates 8} (hx : 0 < nz x) (u : Coordinates 8) :
    fderiv ℝ (al j a) x u = ![(fderiv ℝ (tt j 0 0) x u).im, -(fderiv ℝ (tt j 0 1) x u).re,
      -(fderiv ℝ (tt j 0 1) x u).im] a := by
  have d0 := ((smooth_tt j 0 0 hx).differentiableAt (by simp)).hasFDerivAt
  have d1 := ((smooth_tt j 0 1 hx).differentiableAt (by simp)).hasFDerivAt
  have h0 := Complex.imCLM.hasFDerivAt.comp x d0
  have h1 := (Complex.reCLM.hasFDerivAt.comp x d1).neg
  have h2 := (Complex.imCLM.hasFDerivAt.comp x d1).neg
  fin_cases a
  · exact congrArg (fun M : Coordinates 8 →L[ℝ] ℝ => M u) h0.fderiv
  · exact congrArg (fun M : Coordinates 8 →L[ℝ] ℝ => M u) h1.fderiv
  · exact congrArg (fun M : Coordinates 8 →L[ℝ] ℝ => M u) h2.fderiv

theorem chDir_fd_smul {t : ℝ} (ht : 0 < t) {z : ℂ × ℂ} (hz : z ≠ 0) (v : ℂ × ℂ) :
    fderiv ℝ chDir (t • z) (t • v) = fderiv ℝ chDir z v := by
  have hz' : t • z ≠ 0 := smul_ne_zero ht.ne' hz
  have h1 := HasFDerivAt.comp (g := chDir) (f := fun y : ℂ × ℂ => t • y) z
    (hasFDerivAt_chDir hz') ((hasFDerivAt_id z).const_smul t)
  have e : (chDir ∘ fun y : ℂ × ℂ => t • y) = chDir := funext fun y => chDir_smul ht y
  rw [e] at h1
  exact (congrArg (fun M : ℂ × ℂ →L[ℝ] ℂ × ℂ => M v) h1.fderiv).symm

theorem al_hom {t : ℝ} (ht : 0 < t) {x y : Coordinates 8} (hx : 0 < nz x)
    (h : ∀ i : Fin 8, i.val < 4 → y i = t * x i) (j a : Fin 3) : al j a y = al j a x := by
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  have e1 : (io y).1 = t • (io x).1 := by
    simp only [io_apply, h0, h1, h2, h3]
    refine Prod.ext ?_ ?_ <;> apply Complex.ext <;> simp [-Complex.real_smul, Complex.smul_re, Complex.smul_im]
  have e2 : (io (B (iv j) y)).1 = t • (io (B (iv j) x)).1 := by
    fin_cases j <;> simp only [iv, io_apply] <;>
      refine Prod.ext ?_ ?_ <;> apply Complex.ext <;>
      simp [-Complex.real_smul, Complex.smul_re, Complex.smul_im, B_val, h0, h1, h2, h3]
  have e3 : ∀ r s, tt j r s y = tt j r s x := by
    intro r s
    rw [tt, tt, chB, chB, e1, e2, chDir_smul ht, chDir_fd_smul ht (io1_ne hx)]
  rw [al_eq, al_eq, e3, e3]

theorem fd_zero {f : Coordinates 8 → ℝ} {x w : Coordinates 8} (hd : DifferentiableAt ℝ f x)
    (h : ∀ᶠ t in 𝓝 (0 : ℝ), f (x + t • w) = f x) : fderiv ℝ f x w = 0 := by
  have k1 : HasDerivAt (fun t : ℝ => x + t • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x
  have k2 : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • w) := by
    rw [zero_smul, add_zero]; exact hd.hasFDerivAt
  have h1 : HasDerivAt (fun t : ℝ => f (x + t • w)) (fderiv ℝ f x w) 0 :=
    HasFDerivAt.comp_hasDerivAt (0 : ℝ) k2 k1
  exact h1.unique ((hasDerivAt_const (0 : ℝ) (f x)).congr_of_eventuallyEq h)

theorem al_diff (j a : Fin 3) {x : Coordinates 8} (hx : 0 < nz x) :
    DifferentiableAt ℝ (al j a) x := (smooth_al j a hx).differentiableAt (by simp)

theorem al_radial (j a : Fin 3) {x : Coordinates 8} (hx : 0 < nz x) :
    fderiv ℝ (al j a) x (B 0 x) = 0 := by
  refine fd_zero (al_diff j a hx) ?_
  filter_upwards [lt_mem_nhds (by norm_num : (-1 : ℝ) < 0)] with t ht
  refine al_hom (t := 1 + t) (by linarith) hx (fun i hi => ?_) j a
  simp only [PiLp.add_apply, PiLp.smul_apply, B_zero_apply, hi, if_true, smul_eq_mul]
  ring

theorem al_vert (j a : Fin 3) {x w : Coordinates 8} (hx : 0 < nz x)
    (hw : ∀ i : Fin 8, i.val < 4 → w i = 0) :
    fderiv ℝ (al j a) x w = 0 := by
  refine fd_zero (al_diff j a hx) (Eventually.of_forall fun t => ?_)
  refine al_hom one_pos hx (fun i hi => ?_) j a
  simp only [PiLp.add_apply, PiLp.smul_apply, hw i hi, smul_eq_mul]
  ring

theorem B_vert (d : Fin 8) (hd : 4 ≤ d.val) (x : Coordinates 8) (i : Fin 8) (hi : i.val < 4) :
    B d x i = 0 := by
  rw [B_apply]
  have h : ∀ d i j : Fin 8, 4 ≤ d.val → i.val < 4 → Mz d i j = 0 := by decide +kernel
  simp [h d i _ hd hi]


/-- Derivative of the form in both arguments. -/
theorem dchA {w : ℂ × ℂ} (hw : w ≠ 0) (p a b : ℂ × ℂ) (r s : Fin 2) :
    fderiv ℝ (fun X : ChPair => chA X.1 X.2 r s) (w, p) (a, b)
      = fderiv ℝ (fun w => chA w p r s) w a + chA w b r s := by
  have hd : HasFDerivAt (fun X : ChPair => chA X.1 X.2 r s) _ (w, p) :=
    ((contDiffAt_chA (x := (w, p)) hw r s).differentiableAt (by simp)).hasFDerivAt
  have h1 := HasFDerivAt.comp (g := fun X : ChPair => chA X.1 X.2 r s)
    (f := fun w : ℂ × ℂ => ((w, p) : ChPair)) w hd
    ((hasFDerivAt_id w).prodMk (hasFDerivAt_const p w))
  have e1 : fderiv ℝ (fun w => chA w p r s) w a
      = fderiv ℝ (fun X : ChPair => chA X.1 X.2 r s) (w, p) (a, 0) :=
    congrArg (fun M : ℂ × ℂ →L[ℝ] ℂ => M a) h1.fderiv
  have h2 : HasDerivAt (fun t : ℝ => chA (w + t • (0 : ℂ × ℂ)) (p + t • b) r s)
      (fderiv ℝ (fun X : ChPair => chA X.1 X.2 r s) (w, p) (0, b)) 0 := by
    have k1 := ((hasDerivAt_id (0 : ℝ)).smul_const ((0, b) : ChPair)).const_add ((w, p) : ChPair)
    rw [one_smul] at k1
    have k2 : HasFDerivAt (fun X : ChPair => chA X.1 X.2 r s)
        (fderiv ℝ (fun X : ChPair => chA X.1 X.2 r s) (w, p))
        (((w, p) : ChPair) + (0 : ℝ) • ((0, b) : ChPair)) := by
      rw [zero_smul, add_zero]
      exact hd
    exact HasFDerivAt.comp_hasDerivAt (0 : ℝ) k2 k1
  have e2 : (fun t : ℝ => chA (w + t • (0 : ℂ × ℂ)) (p + t • b) r s)
      = fun t : ℝ => chA w p r s + t • chA w b r s := by
    funext t
    rw [smul_zero, add_zero]
    simp only [chA, Matrix.of_apply, map_add, map_smul, mul_add, mul_smul_comm,
      Finset.sum_add_distrib, Finset.smul_sum]
  rw [e2] at h2
  have h3 : HasDerivAt (fun t : ℝ => chA w p r s + t • chA w b r s) ((1 : ℝ) • chA w b r s) 0 :=
    ((hasDerivAt_id (0 : ℝ)).smul_const (chA w b r s)).const_add _
  have e3 := h2.unique h3
  rw [one_smul] at e3
  have e4 : ((a, b) : ChPair) = (a, 0) + (0, b) := by simp
  rw [e4, map_add, e1, e3]

theorem B_comm_v (i j : Fin 3) (x : Coordinates 8) :
    B (iv j) (B (iv i) x) - B (iv i) (B (iv j) x) = ∑ k, (2 * eps i j k) • B (iv k) x := by
  rw [B_comm, sum8]
  simp [qz, knd_iv, knd_iw, knd_0, knd_7, idx_iv, qT, eps_cast]

/-- The direction of z. -/
noncomputable def dd (y : Coordinates 8) : ℂ × ℂ := chDir (io y).1

theorem dd_fd {x : Coordinates 8} (hx : 0 < nz x) (u : Coordinates 8) :
    fderiv ℝ dd x u = fderiv ℝ chDir (io x).1 (io u).1 :=
  congrArg (fun M : Coordinates 8 →L[ℝ] ℂ × ℂ => M u)
    ((hasFDerivAt_chDir (io1_ne hx)).comp x (hasFDerivAt_io1 x)).fderiv

theorem dd_smooth {x : Coordinates 8} (hx : 0 < nz x) : ContDiffAt ℝ ∞ dd x :=
  (contDiffAt_chDir (io1_ne hx)).comp x (contDiff_fst.comp io.contDiff).contDiffAt

theorem nz_pos_ev {x : Coordinates 8} (hx : 0 < nz x) : ∀ᶠ y in 𝓝 x, 0 < nz y := by
  obtain ⟨L, h, -⟩ := hasFDerivAt_nz x
  exact h.continuousAt.eventually (lt_mem_nhds hx)

theorem tt_eq {x : Coordinates 8} (hx : 0 < nz x) (j : Fin 3) (r s : Fin 2) :
    tt j r s x = chA (dd x) (fderiv ℝ dd x (B (iv j) x)) r s := by
  rw [dd_fd hx]
  rfl

/-- Derivative of the entries. -/
theorem fderiv_tt {x : Coordinates 8} (hx : 0 < nz x) (j : Fin 3) (r s : Fin 2)
    (u : Coordinates 8) : fderiv ℝ (tt j r s) x u
      = fderiv ℝ (fun w => chA w (fderiv ℝ dd x (B (iv j) x)) r s) (dd x) (fderiv ℝ dd x u)
        + chA (dd x) (fderiv ℝ (fderiv ℝ dd) x u (B (iv j) x) + fderiv ℝ dd x (B (iv j) u)) r s := by
  have hw : dd x ≠ 0 := chDir_ne (io1_ne hx)
  have h1 : HasFDerivAt dd (fderiv ℝ dd x) x :=
    ((dd_smooth hx).differentiableAt (by simp)).hasFDerivAt
  have h2 : HasFDerivAt (fderiv ℝ dd) (fderiv ℝ (fderiv ℝ dd) x) x :=
    (((dd_smooth hx).fderiv_right (m := 1) (by norm_cast)).differentiableAt (by simp)).hasFDerivAt
  have h3 := h2.clm_apply (B (iv j)).hasFDerivAt
  have hd : HasFDerivAt (fun X : ChPair => chA X.1 X.2 r s) _
      (dd x, fderiv ℝ dd x (B (iv j) x)) :=
    ((contDiffAt_chA (x := (dd x, fderiv ℝ dd x (B (iv j) x))) hw r s).differentiableAt
      (by simp)).hasFDerivAt
  have h4 := HasFDerivAt.comp (g := fun X : ChPair => chA X.1 X.2 r s) x hd (h1.prodMk h3)
  have ev : tt j r s =ᶠ[𝓝 x] ((fun X : ChPair => chA X.1 X.2 r s) ∘
      fun y => (dd y, fderiv ℝ dd y (B (iv j) y))) := by
    filter_upwards [nz_pos_ev hx] with y hy
    exact tt_eq hy j r s
  have h5 := congrArg (fun M : Coordinates 8 →L[ℝ] ℂ => M u) (h4.congr_of_eventuallyEq ev).fderiv
  refine h5.trans ?_
  rw [← dchA hw]
  change fderiv ℝ (fun X : ChPair => chA X.1 X.2 r s) (dd x, fderiv ℝ dd x (B (iv j) x)) _ = _
  congr 1
  refine Prod.ext rfl ?_
  simp [add_comm]

theorem chA_add (z v w : ℂ × ℂ) (i j : Fin 2) :
    chA z (v + w) i j = chA z v i j + chA z w i j := by
  simp only [chA, Matrix.of_apply, map_add, mul_add, Finset.sum_add_distrib]

theorem chA_smul (z : ℂ × ℂ) (t : ℝ) (v : ℂ × ℂ) (i j : Fin 2) :
    chA z (t • v) i j = t • chA z v i j := by
  simp only [chA, Matrix.of_apply, map_smul, mul_smul_comm, Finset.smul_sum]

/-- The Maurer-Cartan equation along the fields. -/
theorem tt_flat {x : Coordinates 8} (hx : 0 < nz x) (i j : Fin 3) (r s : Fin 2) :
    fderiv ℝ (tt j r s) x (B (iv i) x) - fderiv ℝ (tt i r s) x (B (iv j) x)
      = ∑ k, (2 * eps i j k) • tt k r s x
        - ∑ l, (tt i r l x * tt j l s x - tt j r l x * tt i l s x) := by
  have hw : dd x ≠ 0 := chDir_ne (io1_ne hx)
  have hsym : fderiv ℝ (fderiv ℝ dd) x (B (iv i) x) (B (iv j) x)
      = fderiv ℝ (fderiv ℝ dd) x (B (iv j) x) (B (iv i) x) :=
    ((dd_smooth hx).isSymmSndFDerivAt (by
      rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr le_top)).eq _ _
  have hf := chA_flat hw (fderiv ℝ dd x (B (iv i) x)) (fderiv ℝ dd x (B (iv j) x)) r s
  have hc : fderiv ℝ dd x (B (iv j) (B (iv i) x)) = fderiv ℝ dd x (B (iv i) (B (iv j) x))
      + ((2 * eps i j 0) • fderiv ℝ dd x (B (iv 0) x) + (2 * eps i j 1) • fderiv ℝ dd x (B (iv 1) x)
        + (2 * eps i j 2) • fderiv ℝ dd x (B (iv 2) x)) := by
    have h := congrArg (fderiv ℝ dd x) (B_comm_v i j x)
    rw [map_sub, Fin.sum_univ_three, map_add, map_add, map_smul, map_smul, map_smul] at h
    rw [← h]
    abel
  rw [fderiv_tt hx, fderiv_tt hx, hsym, hc]
  simp only [chA_add, chA_smul, ← tt_eq hx, Fin.sum_univ_three]
  simp only [Matrix.neg_apply, Matrix.sub_apply, Matrix.mul_apply, ← tt_eq hx] at hf
  rw [Finset.sum_sub_distrib]
  linear_combination hf

theorem al_maurer {x : Coordinates 8} (hx : 0 < nz x) (i j a : Fin 3) :
    fderiv ℝ (al j a) x (B (iv i) x) - fderiv ℝ (al i a) x (B (iv j) x)
      = ∑ k, 2 * eps i j k * al k a x - ∑ b, ∑ d, 2 * eps a b d * al i b x * al j d x := by
  have h0 := tt_flat hx i j 0 0
  have h1 := tt_flat hx i j 0 1
  have k0 := congrArg Complex.im h0
  have k1 := congrArg Complex.re h1
  have k2 := congrArg Complex.im h1
  have sk : ∀ j, (tt j 0 0 x).re = 0 ∧ (tt j 1 0 x).re = -(tt j 0 1 x).re
      ∧ (tt j 1 0 x).im = (tt j 0 1 x).im ∧ (tt j 1 1 x).re = 0
      ∧ (tt j 1 1 x).im = -(tt j 0 0 x).im := by
    intro j
    have h : ∀ r s, conj (tt j s r x) + tt j r s x = 0 := fun r s => chB_skew (io1_ne hx) _ r s
    have ht : tt j 0 0 x + tt j 1 1 x = 0 := chB_trace (io1_ne hx) _
    have h0 := congrArg Complex.re (h 0 0)
    have h1 := congrArg Complex.re (h 0 1)
    have h2 := congrArg Complex.im (h 0 1)
    have h3 := congrArg Complex.re ht
    have h4 := congrArg Complex.im ht
    simp at h0 h1 h2 h3 h4
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  obtain ⟨i1, i2, i3, i4, i5⟩ := sk i
  obtain ⟨j1, j2, j3, j4, j5⟩ := sk j
  rw [fderiv_al j a hx, fderiv_al i a hx]
  simp only [Fin.sum_univ_three, Fin.sum_univ_two, Complex.sub_im, Complex.sub_re, Complex.add_im,
    Complex.add_re, Complex.smul_im, Complex.smul_re, smul_eq_mul, Complex.mul_im, Complex.mul_re,
    i1, i2, i3, i4, i5, j1, j2, j3, j4, j5] at k0 k1 k2
  simp only [al_eq, Fin.sum_univ_three]
  generalize eps i j 0 = e0 at k0 k1 k2 ⊢
  generalize eps i j 1 = e1 at k0 k1 k2 ⊢
  generalize eps i j 2 = e2 at k0 k1 k2 ⊢
  fin_cases a
  · simp [eps, epsz]
    linear_combination k0
  · simp [eps, epsz]
    linear_combination -k1
  · simp [eps, epsz]
    linear_combination -k2

theorem al_data {p q s : ℝ → ℝ} {h : ℝ} (hh : 0 < h) (P : Prof p q s) :
    Frame8.Data p q s h al where
  h_pos := hh
  pos1 := P.pos1
  pos2 := P.pos2
  smooth1 := P.smooth1
  smooth2 := P.smooth2
  smooths := P.smooths
  smoothα := fun _ hx _ i a => smooth_al i a hx
  radial := fun _ hx _ i a => al_radial i a hx
  vert := fun x hx _ i a b => al_vert i a hx fun k hk =>
    B_vert (iw b) (by fin_cases b <;> decide) x k hk
  vertl := fun x hx _ i a => al_vert i a hx fun k hk => B_vert 7 (by decide) x k hk
  maurer := fun _ hx _ i j a => al_maurer hx i j a


/-- The normalising map of the z-part. -/
theorem B0_comm (k : Fin 3) (x : Coordinates 8) : B (iv k) (B 0 x) = B 0 (B (iv k) x) := by
  have h := B_comm 0 (iv k) x
  rw [sum8] at h
  simp [qz, knd_iv, knd_iw, knd_0, knd_7, idx_iv, qT] at h
  exact sub_eq_zero.mp h

theorem al_scale {t : ℝ} (ht : 0 < t) {x : Coordinates 8} (hx : 0 < nz x) (j a : Fin 3) :
    al j a (t • B 0 x) = al j a x :=
  al_hom ht hx (fun i hi => by simp [B_zero_apply, hi]) j a

theorem nz_scale (t : ℝ) (x : Coordinates 8) : nz (t • B 0 x) = t ^ 2 * nz x := by
  simp [nz, B_val]
  ring

theorem nb_scale (t : ℝ) (x : Coordinates 8) : nb (t • B 0 x) = 0 := by
  simp [nb, B_val]

theorem al_scale_fd {t : ℝ} (ht : 0 < t) {x : Coordinates 8} (hx : 0 < nz x) (j a k : Fin 3) :
    fderiv ℝ (al j a) (t • B 0 x) (B (iv k) (t • B 0 x)) = fderiv ℝ (al j a) x (B (iv k) x) := by
  have h1 : HasFDerivAt (fun y => t • B 0 y) (t • B 0) x := (B 0).hasFDerivAt.const_smul t
  have hy : 0 < nz (t • B 0 x) := by rw [nz_scale]; positivity
  have h2 := inv_fd h1 (f := al j a) ((nz_pos_ev hx).mono fun y hy => al_scale ht hy j a)
    (al_diff j a hy) (B (iv k) x)
  rw [← h2, map_smul, B0_comm]
  rfl

theorem isCompact_KK : IsCompact {x : Coordinates 8 | nz x = 1 ∧ nb x = 0} := by
  have c1 : Continuous nz := by unfold nz; fun_prop
  have c2 : Continuous nb := by unfold nb; fun_prop
  refine Metric.isCompact_of_isClosed_isBounded
    ((isClosed_eq c1 continuous_const).inter (isClosed_eq c2 continuous_const)) ?_
  refine (Metric.isBounded_closedBall (x := (0 : Coordinates 8)) (r := 1)).subset fun x hx => ?_
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.mpr ⟨zero_le_one, ?_⟩
  have h1 : nz x = 1 := hx.1
  have h2 : nb x = 0 := hx.2
  simp only [Fin.sum_univ_eight, Real.norm_eq_abs, sq_abs]
  unfold nz at h1
  unfold nb at h2
  linarith

theorem al_bound : ∃ C : ℝ, 1 ≤ C ∧ ∀ x ∈ VV, ∀ i b, |al i b x| ≤ C ∧
    ∀ k, |fderiv ℝ (al i b) x (B (iv k) x)| ≤ C := by
  have p1 : ∀ x ∈ {x : Coordinates 8 | nz x = 1 ∧ nb x = 0}, 0 < nz x := fun x hx => by
    rw [hx.1]; exact one_pos
  have c1 : ContinuousOn (fun x (i b : Fin 3) => al i b x)
      {x : Coordinates 8 | nz x = 1 ∧ nb x = 0} :=
    continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun b => fun x hx =>
      (smooth_al i b (p1 x hx)).continuousAt.continuousWithinAt
  have c2 : ContinuousOn (fun x (i b k : Fin 3) => fderiv ℝ (al i b) x (B (iv k) x))
      {x : Coordinates 8 | nz x = 1 ∧ nb x = 0} :=
    continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun b => continuousOn_pi.mpr fun k =>
      fun x hx => (((smooth_al i b (p1 x hx)).continuousAt_fderiv (by simp)).clm_apply
        (B (iv k)).continuous.continuousAt).continuousWithinAt
  obtain ⟨C1, h1⟩ := isCompact_KK.exists_bound_of_continuousOn c1
  obtain ⟨C2, h2⟩ := isCompact_KK.exists_bound_of_continuousOn c2
  refine ⟨max 1 (max C1 C2), le_max_left _ _, fun x hx i b => ?_⟩
  have hr := rz_pos hx.1
  have ht : 0 < (rz x)⁻¹ := inv_pos.mpr hr
  have hq : rz x ^ 2 = nz x := Real.sq_sqrt hx.1.le
  have hK : (rz x)⁻¹ • B 0 x ∈ {x : Coordinates 8 | nz x = 1 ∧ nb x = 0} := by
    refine ⟨?_, nb_scale _ _⟩
    rw [nz_scale, ← hq, inv_pow, inv_mul_cancel₀ (pow_pos hr 2).ne']
  refine ⟨?_, fun k => ?_⟩
  · rw [← al_scale ht hx.1 i b]
    refine le_trans ?_ ((le_max_left C1 C2).trans (le_max_right _ _))
    exact ((norm_le_pi_norm (fun b => al i b ((rz x)⁻¹ • B 0 x)) b).trans
      (norm_le_pi_norm (fun i b => al i b ((rz x)⁻¹ • B 0 x)) i)).trans (h1 _ hK)
  · rw [← al_scale_fd ht hx.1 i b k]
    refine le_trans ?_ ((le_max_right C1 C2).trans (le_max_right _ _))
    exact (((norm_le_pi_norm (fun k => fderiv ℝ (al i b) ((rz x)⁻¹ • B 0 x)
      (B (iv k) ((rz x)⁻¹ • B 0 x))) k).trans
      (norm_le_pi_norm (fun b k => fderiv ℝ (al i b) ((rz x)⁻¹ • B 0 x)
        (B (iv k) ((rz x)⁻¹ • B 0 x))) b)).trans
      (norm_le_pi_norm (fun i b k => fderiv ℝ (al i b) ((rz x)⁻¹ • B 0 x)
        (B (iv k) ((rz x)⁻¹ • B 0 x))) i)).trans (h2 _ hK)


/-! ### Extension of a metric beyond a radius -/

theorem cont_nz : Continuous nz := by unfold nz; fun_prop
theorem cont_nb : Continuous nb := by unfold nb; fun_prop
theorem cont_rz : Continuous rz := Real.continuous_sqrt.comp cont_nz

theorem nz_of_rz {x : Coordinates 8} (h : 0 < rz x) : 0 < nz x := Real.sqrt_pos.mp h

/-- The quadratic form of the explicit metric is definite. -/
theorem GG_pos {p q s : ℝ → ℝ} {h : ℝ} (hh : 0 < h) (P : Prof p q s) {x : Coordinates 8}
    (hx : x ∈ VV) {w : Coordinates 8} (hw : w ≠ 0) : 0 < qf (GG p q s h al x) w := by
  have hr := rz_pos hx.1
  have e : qf (GG p q s h al x) w = ∑ a, (∑ i, θ p q s h al a x i * w i) ^ 2 :=
    GG_quad p q s h al x fun i => w i
  rw [e]
  refine lt_of_le_of_ne (Finset.sum_nonneg fun a _ => sq_nonneg _) fun h0 => hw ?_
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => sq_nonneg _).mp h0.symm
  let A : Matrix (Fin 8) (Fin 8) ℝ := fun a i => θ p q s h al a x i
  let C : Matrix (Fin 8) (Fin 8) ℝ := fun i b => E p q s h al b x i
  have hAC : A * C = 1 := by
    ext a b
    rw [Matrix.mul_apply, Matrix.one_apply]
    exact θ_E hx.1 hx.2 (P.pos1 _ hr).ne' (P.pos2 _ hr).ne' hh.ne' a b
  have hCA : C * A = 1 := mul_eq_one_comm.mp hAC
  have hA : A.mulVec (fun i => w i) = 0 := by
    funext a
    exact pow_eq_zero_iff two_ne_zero |>.mp (h1 a (Finset.mem_univ a))
  have h2 : (fun i => w i) = (0 : Fin 8 → ℝ) := by
    rw [← Matrix.one_mulVec (fun i => w i), ← hCA, ← Matrix.mulVec_mulVec, hA, Matrix.mulVec_zero]
  ext i
  exact congrFun h2 i

/-- The explicit metric on the radial field. -/
theorem GG_radial (p q s : ℝ → ℝ) (h : ℝ) {x : Coordinates 8} (hx : x ∈ VV) :
    qf (GG p q s h al x) (B 0 x) = nz x := by
  have hr := rz_pos hx.1
  have hq : rz x * rz x = nz x := Real.mul_self_sqrt hx.1.le
  have u : ∀ d, uu d x (B 0 x) = if d = 0 then len d x else 0 := fun d => orth d 0 x
  have u0 : uu 0 x (B 0 x) = nz x := u 0
  have u1 : uu 1 x (B 0 x) = 0 := u 1
  have u2 : uu 2 x (B 0 x) = 0 := u 2
  have u3 : uu 3 x (B 0 x) = 0 := u 3
  have u4 : uu 4 x (B 0 x) = 0 := u 4
  have u5 : uu 5 x (B 0 x) = 0 := u 5
  have u6 : uu 6 x (B 0 x) = 0 := u 6
  have u7 : uu 7 x (B 0 x) = 0 := u 7
  rw [qf_GG p q s h hx, fderiv_dir1 hx, fderiv_dir2' hx, fderiv_nb, (fderiv_rz hx.1 _).1, u0, u1,
    u2, u3, u4, u5, u6, u7, ← hq]
  simp [Fin.sum_univ_three]
  field_simp

section pull
variable {F : Coordinates 8 → Coordinates 8} (hF : DiffOK F) {x : Coordinates 8} (hx : x ∈ VV)
include hF hx

theorem F_VV : F x ∈ VV := ⟨by rw [hF.nz_eq x hx]; exact hx.1, by rw [hF.nb_eq x hx]; exact hx.2⟩

theorem F_diff : DifferentiableAt ℝ F x := (hF.smooth x hx).differentiableAt (by simp)

theorem qf_F (p q s : ℝ → ℝ) (h : ℝ) (v : Coordinates 8) :
    qf (pullG F (GG p q s h al) x) v = (fderiv ℝ rz x v) ^ 2
      + lk (p (rz x)) (q (rz x)) (s (rz x)) (io (F x)) (io (fderiv ℝ F x v))
      + h ^ 2 * (fderiv ℝ nb x v / (2 * nb x)) ^ 2 := by
  have hd := F_diff hF hx
  have hy := F_VV hF hx
  rw [qf_pull hd, qf_GG' p q s h hy, rz_congr (hF.nz_eq x hx), hF.nb_eq x hx,
    inv_fd hd.hasFDerivAt (f := rz) _ (fderiv_rz hy.1 0).2,
    inv_fd hd.hasFDerivAt (f := nb) _ (diff_nb _)]
  · filter_upwards [isOpen_VV.mem_nhds hx] with y hy using hF.nb_eq y hy
  · filter_upwards [isOpen_VV.mem_nhds hx] with y hy using rz_congr (hF.nz_eq y hy)

theorem pull_smooth {p q s : ℝ → ℝ} {h : ℝ} (D : Frame8.Data p q s h al) (i j : Fin 8) :
    ContDiffAt ℝ ∞ (fun y => pullG F (GG p q s h al) y i j) x := by
  have hy := F_VV hF hx
  have h1 : ∀ k l, ContDiffAt ℝ ∞ (fun y => GG p q s h al (F y) k l) x := fun k l =>
    ContDiffAt.comp (g := fun y => GG p q s h al y k l) x ((D.facts hy.1 hy.2).1 k l)
      (hF.smooth x hx)
  have h2 : ∀ i k, ContDiffAt ℝ ∞ (coordinateDeriv i (fun z => F z k)) x := by
    intro i k
    have h3 : ContDiffAt ℝ ∞ (fun z => F z k) x :=
      (EuclideanSpace.proj k : Coordinates 8 →L[ℝ] ℝ).contDiff.contDiffAt.comp x (hF.smooth x hx)
    exact (h3.fderiv_right (m := ∞) (by norm_cast)).clm_apply contDiffAt_const
  exact ContDiffAt.sum fun k _ => ContDiffAt.sum fun l _ => ((h1 k l).mul (h2 i k)).mul (h2 j l)

theorem pull_pos {p q s : ℝ → ℝ} {h : ℝ} (hh : 0 < h) (P : Prof p q s) {v : Coordinates 8}
    (hv : v ≠ 0) : 0 < qf (pullG F (GG p q s h al) x) v := by
  rw [qf_pull (F_diff hF hx)]
  refine GG_pos hh P (F_VV hF hx) fun h0 => hv ?_
  obtain ⟨L, hL⟩ := hF.inv x hx
  rw [← hL] at h0
  exact L.map_eq_zero_iff.mp h0

theorem pull_lower (p q s : ℝ → ℝ) (h : ℝ) (v : Coordinates 8) :
    (fderiv ℝ rz x v) ^ 2 + h ^ 2 * (fderiv ℝ nb x v / (2 * nb x)) ^ 2
      ≤ qf (pullG F (GG p q s h al) x) v := by
  have h1 : 0 ≤ lk (p (rz x)) (q (rz x)) (s (rz x)) (io (F x)) (io (fderiv ℝ F x v)) :=
    add_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  rw [qf_F hF hx]
  linarith

theorem pull_radial (p q s : ℝ → ℝ) (h : ℝ) :
    qf (pullG F (GG p q s h al) x) (B 0 x) = nz x := by
  rw [qf_pull (F_diff hF hx), hF.radial x hx, GG_radial p q s h (F_VV hF hx), hF.nz_eq x hx]

end pull

open Classical in
theorem extend {h C ep R R' : ℝ} (hh : 0 < h) (hR : 0 ≤ R) (hRR : R < R')
    {M : Coordinates 8 → Matrix (Fin 8) (Fin 8) ℝ}
    (G : Good h M)
    {F : Coordinates 8 → Coordinates 8} (hF : DiffOK F) {p q s : ℝ → ℝ} (P : Prof p q s)
    (hC : ∀ x ∈ VV, ∀ i b, |al i b x| ≤ C ∧ ∀ k, |fderiv ℝ (al i b) x (B (iv k) x)| ≤ C)
    (hag : ∀ x ∈ VV, R < rz x → rz x < R' → M x = pullG F (GG p q s h al) x)
    (hcore : ∀ x ∈ VV, R < rz x → rz x < 1 → pullG F (GG p q s h al) x = coreM h x)
    (hrot : ∀ c : ℂ, ‖c‖ = 1 → ∀ x ∈ VV, R < rz x → ∀ v,
      qf (pullG F (GG p q s h al) (rot c x)) (rot c v) = qf (pullG F (GG p q s h al) x) v)
    (hr : ∀ r, R < r → WarpOK p q s r ∨ ShearOK C ep p q s r) :
    ∃ M', Good h M' ∧ ∀ x ∈ VV, R < rz x → M' x = pullG F (GG p q s h al) x := by
  obtain ⟨T, hT, hT'⟩ := exists_between hRR
  obtain ⟨M', hM'⟩ : ∃ M' : Coordinates 8 → Matrix (Fin 8) (Fin 8) ℝ,
      ∀ x, M' x = if T < rz x then pullG F (GG p q s h al) x else M x := ⟨_, fun _ => rfl⟩
  have D := al_data hh P
  have mem : ∀ x, 0 < nb x → R < rz x → x ∈ VV := fun x hb hx => ⟨nz_of_rz (hR.trans_lt hx), hb⟩
  have out : ∀ x ∈ VV, R < rz x → M' x = pullG F (GG p q s h al) x := by
    intro x hx hxR
    rw [hM']
    split_ifs with h1
    · rfl
    · exact hag x hx hxR ((not_lt.mp h1).trans_lt hT')
  have inn : ∀ x, 0 < nb x → rz x < R' → M' x = M x := by
    intro x hb hxR
    rw [hM']
    split_ifs with h1
    · exact (hag x (mem x hb (hT.trans h1)) (hT.trans h1) hxR).symm
    · rfl
  have evb : ∀ x, 0 < nb x → ∀ᶠ y in 𝓝 x, 0 < nb y := fun x hb =>
    cont_nb.continuousAt.eventually (lt_mem_nhds hb)
  have evi : ∀ x, 0 < nb x → rz x < R' → M' =ᶠ[𝓝 x] M := by
    intro x hb hxR
    filter_upwards [evb x hb, cont_rz.continuousAt.eventually (gt_mem_nhds hxR)] with y h1 h2
    exact inn y h1 h2
  have evo : ∀ x, 0 < nb x → R < rz x → M' =ᶠ[𝓝 x] pullG F (GG p q s h al) := by
    intro x hb hxR
    filter_upwards [evb x hb, cont_rz.continuousAt.eventually (lt_mem_nhds hxR)] with y h1 h2
    exact out y (mem y h1 h2) h2
  have two : ∀ x, rz x < R' ∨ R < rz x := fun x =>
    (lt_or_ge (rz x) R').imp_right fun h1 => hRR.trans_le h1
  refine ⟨M', ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, out⟩
  · intro x hb i j
    rcases two x with h1 | h1
    · exact (G.smooth x hb i j).congr_of_eventuallyEq
        ((evi x hb h1).mono fun y hy => congrFun (congrFun hy i) j)
    · exact (pull_smooth hF (mem x hb h1) D i j).congr_of_eventuallyEq
        ((evo x hb h1).mono fun y hy => congrFun (congrFun hy i) j)
  · intro x hb i j
    rcases two x with h1 | h1
    · rw [inn x hb h1]; exact G.symm x hb i j
    · rw [out x (mem x hb h1) h1]; exact pullG_symm _ _ _ _ _ _ _ _
  · intro x hb v hv
    rcases two x with h1 | h1
    · rw [inn x hb h1]; exact G.pos x hb v hv
    · rw [out x (mem x hb h1) h1]; exact pull_pos hF (mem x hb h1) hh P hv
  · intro x hb hx1
    rcases two x with h1 | h1
    · rw [inn x hb h1]; exact G.core x hb hx1
    · rw [out x (mem x hb h1) h1]; exact hcore x (mem x hb h1) h1 hx1
  · intro x hb v
    rcases two x with h1 | h1
    · rw [ricF_congr (evi x hb h1)]; exact G.ricci x hb v
    · rw [ricF_congr (evo x hb h1)]; exact ricci_pull hF D hC (mem x hb h1) (hr _ h1) v
  · intro x hx v
    rcases two x with h1 | h1
    · rw [inn x hx.2 h1]; exact G.lower x hx v
    · rw [out x hx h1]; exact pull_lower hF hx p q s h v
  · intro x hx
    rcases two x with h1 | h1
    · rw [inn x hx.2 h1]; exact G.radial x hx
    · rw [out x hx h1]; exact pull_radial hF hx p q s h
  · intro c hc x hb v
    have hz : rz (rot c x) = rz x := rz_congr (nz_rot hc x)
    have hb' : 0 < nb (rot c x) := by rw [nb_rot hc x]; exact hb
    rcases two x with h1 | h1
    · rw [inn x hb h1, inn _ hb' (hz.trans_lt h1)]; exact G.rot c hc x hb v
    · have h2 : R < rz (rot c x) := by rw [hz]; exact h1
      rw [out x (mem x hb h1) h1, out _ (mem _ hb' h2) h2]
      exact hrot c hc x (mem x hb h1) h1 v


/-! ### The core metric -/

theorem qf_core (h : ℝ) (x v : Coordinates 8) :
    qf (coreM h x) v = nz v + h ^ 2 / nb x * nb v := by
  have e : qf (coreM h x) v = ∑ i : Fin 8, (if i.val < 4 then 1 else h ^ 2 / nb x) * v i * v i := by
    simp only [qf, coreM, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [e, Fin.sum_univ_eight]
  simp only [nz, nb]
  norm_num [Fin.val_ofNat]
  ring

/-- On VV the core metric is an explicit metric. -/
theorem core_GG (h : ℝ) {x : Coordinates 8} (hx : x ∈ VV) :
    coreM h x = GG (fun r => r) (fun _ => h) (fun _ => 0) h al x := by
  ext i j
  exact (GG_core (ρ1 := fun r => r) (ρ2 := fun _ => h) (s := fun _ => 0) (α := al) hx.1 hx.2
    rfl rfl rfl i j).symm

theorem pullG_id (H : Coordinates 8 → Matrix (Fin 8) (Fin 8) ℝ) : pullG (fun x => x) H = H := by
  funext x
  ext i j
  have h1 : ∀ i k : Fin 8, coordinateDeriv i (fun z : Coordinates 8 => z k) x
      = if k = i then 1 else 0 := by
    intro i k
    have h2 := (EuclideanSpace.proj k : Coordinates 8 →L[ℝ] ℝ).hasFDerivAt (x := x)
    have h3 : coordinateDeriv i (fun z : Coordinates 8 => z k) x
        = (EuclideanSpace.single i (1 : ℝ) : Coordinates 8) k :=
      congrArg (fun M : Coordinates 8 →L[ℝ] ℝ => M (EuclideanSpace.single i 1)) h2.fderiv
    rw [h3, EuclideanSpace.single_apply]
  simp only [pullG, h1, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem core_prof {h : ℝ} (hh : 0 < h) : Prof (fun r => r) (fun _ => h) (fun _ => 0) where
  pos1 := fun _ hr => hr
  pos2 := fun _ _ => hh
  smooth1 := fun _ _ => contDiffAt_id
  smooth2 := fun _ _ => contDiffAt_const
  smooths := fun _ _ => contDiffAt_const

theorem core_warp (h : ℝ) {r : ℝ} (hr : 0 < r) :
    WarpOK (fun r => r) (fun _ => h) (fun _ => 0) r := by
  have d1 : deriv (fun r : ℝ => r) = fun _ => 1 := funext fun r => deriv_id r
  have d2 : ∀ c : ℝ, deriv (fun _ : ℝ => c) = fun _ => 0 := fun c => funext fun r => deriv_const r c
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [d1, d2]
  · norm_num
  · norm_num
  · rw [one_div]; simp
  · simp; positivity

theorem cd_shift {n : ℕ} (f : Coordinates n → ℝ) (u x : Coordinates n) (i : Fin n) :
    coordinateDeriv i (fun y => f (y + u)) x = coordinateDeriv i f (x + u) :=
  congrArg (fun M : Coordinates n →L[ℝ] ℝ => M (EuclideanSpace.single i 1))
    (fderiv_comp_add_right (𝕜 := ℝ) (f := f) (x := x) u)

theorem chrF_shift {n : ℕ} (G : Coordinates n → Matrix (Fin n) (Fin n) ℝ) (u x : Coordinates n)
    (k i j : Fin n) : chrF (fun y => G (y + u)) x k i j = chrF G (x + u) k i j := by
  have h : ∀ a b c, coordinateDeriv a (fun y => G (y + u) b c) x
      = coordinateDeriv a (fun y => G y b c) (x + u) := fun a b c =>
    cd_shift (fun y => G y b c) u x a
  simp only [chrF, h]

theorem ricF_shift {n : ℕ} (G : Coordinates n → Matrix (Fin n) (Fin n) ℝ) (u x : Coordinates n)
    (i j : Fin n) : ricF (fun y => G (y + u)) x i j = ricF G (x + u) i j := by
  have h : ∀ a k i j, coordinateDeriv a (fun y => chrF G (y + u) k i j) x
      = coordinateDeriv a (fun y => chrF G y k i j) (x + u) := fun a k i j =>
    cd_shift (fun y => chrF G y k i j) u x a
  simp only [ricF, chrF_shift, h]

theorem core_ricci {h : ℝ} (hh : 0 < h) {x : Coordinates 8} (hx : x ∈ VV) (v : Coordinates 8) :
    0 ≤ ∑ i, ∑ j, ricF (coreM h) x i j * v i * v j := by
  obtain ⟨C, -, hC⟩ := al_bound
  have ev : coreM h =ᶠ[𝓝 x]
      pullG (fun x => x) (GG (fun r => r) (fun _ => h) (fun _ => 0) h al) := by
    rw [pullG_id]
    filter_upwards [isOpen_VV.mem_nhds hx] with y hy using core_GG h hy
  rw [ricF_congr ev]
  exact ricci_pull (ep := 1) id_ok (al_data hh (core_prof hh)) hC hx
    (Or.inl (core_warp h (rz_pos hx.1))) v

theorem good_core {h : ℝ} (hh : 0 < h) : Good h (coreM h) := by
  refine ⟨?_, ?_, ?_, fun _ _ _ => rfl, ?_, ?_, ?_, ?_⟩
  · intro x hb i j
    by_cases hij : i = j
    · by_cases hi : i.val < 4
      · simp only [coreM, if_pos hij, if_pos hi]
        exact contDiffAt_const
      · simp only [coreM, if_pos hij, if_neg hi]
        have h1 : ContDiffAt ℝ ∞ nb x := contDiffAt_len 7 x
        exact contDiffAt_const.div h1 hb.ne'
    · simp only [coreM, if_neg hij]
      exact contDiffAt_const
  · intro x _ i j
    by_cases hij : i = j
    · rw [hij]
    · simp only [coreM, if_neg hij, if_neg (Ne.symm hij)]
  · intro x hb v hv
    rw [qf_core]
    have h1 : 0 ≤ nz v := by unfold nz; positivity
    have h2 : 0 ≤ nb v := by unfold nb; positivity
    have h3 : 0 < h ^ 2 / nb x := by positivity
    have h4 : 0 < nz v + nb v := by
      refine lt_of_le_of_ne (add_nonneg h1 h2) fun h0 => hv ?_
      unfold nz nb at h0
      ext i
      have s0 := sq_nonneg (v 0)
      have s1 := sq_nonneg (v 1)
      have s2 := sq_nonneg (v 2)
      have s3 := sq_nonneg (v 3)
      have s4 := sq_nonneg (v 4)
      have s5 := sq_nonneg (v 5)
      have s6 := sq_nonneg (v 6)
      have s7 := sq_nonneg (v 7)
      have z : ∀ t : ℝ, t ^ 2 ≤ 0 → t = 0 := fun t ht =>
        pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm ht (sq_nonneg t))
      fin_cases i
      · exact z (v 0) (by linarith)
      · exact z (v 1) (by linarith)
      · exact z (v 2) (by linarith)
      · exact z (v 3) (by linarith)
      · exact z (v 4) (by linarith)
      · exact z (v 5) (by linarith)
      · exact z (v 6) (by linarith)
      · exact z (v 7) (by linarith)
    rcases h1.eq_or_lt with h5 | h5
    · rw [← h5, zero_add] at h4 ⊢
      exact mul_pos h3 h4
    · exact add_pos_of_pos_of_nonneg h5 (mul_nonneg h3.le h2)
  · intro x hb v
    by_cases hz : 0 < nz x
    · exact core_ricci hh ⟨hz, hb⟩ v
    · have hz0 : nz x = 0 := le_antisymm (not_lt.mp hz) (by unfold nz; positivity)
      let u : Coordinates 8 := EuclideanSpace.single 0 1
      have hnb : ∀ y : Coordinates 8, nb (y + u) = nb y := fun y => by
        simp [nb, u, EuclideanSpace.single_apply]
      have hG : (fun y => coreM h (y + u)) = coreM h := by
        funext y
        exact congrArg (fun t : ℝ => (fun i j => if i = j then (if i.val < 4 then 1 else h ^ 2 / t)
          else 0 : Matrix (Fin 8) (Fin 8) ℝ)) (hnb y)
      have hx0 : x 0 = 0 := by
        unfold nz at hz0
        have : x 0 ^ 2 = 0 := by
          nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]
        exact pow_eq_zero_iff two_ne_zero |>.mp this
      have hy : x + u ∈ VV := by
        refine ⟨?_, by rw [hnb]; exact hb⟩
        have h1 : (x + u) 0 = 1 := by simp [u, hx0]
        have h2 : 0 < (x + u) 0 ^ 2 := by rw [h1]; norm_num
        unfold nz
        positivity
      have h1 := core_ricci hh hy v
      have h2 : ∀ i j, ricF (coreM h) (x + u) i j = ricF (coreM h) x i j := fun i j => by
        rw [← ricF_shift, hG]
      simpa only [h2] using h1
  · intro x hx v
    have h1 : 0 ≤ lk (rz x) h 0 (io x) (io v) :=
      add_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    rw [core_GG h hx, qf_GG' _ _ _ _ hx]
    linarith
  · intro x hx
    rw [core_GG h hx]
    exact GG_radial _ _ _ _ hx
  · intro c hc x _ v
    rw [qf_core, qf_core, nz_rot hc, nb_rot hc, nb_rot hc]

namespace Endg
open OneChart OneChart.ChartData
/-! ### helper-13, part 1: the space, Ricci, completeness, the isometry -/

theorem nz_io (x : Coordinates 8) : nz x = chNrm (io x).1 ^ 2 := by
  rw [chNrm_sq, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  show _ = x 0 * x 0 + x 1 * x 1 + (x 2 * x 2 + x 3 * x 3)
  unfold nz
  ring

theorem nb_io (x : Coordinates 8) : nb x = chNrm (io x).2 ^ 2 := by
  rw [chNrm_sq, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  show _ = x 4 * x 4 + x 5 * x 5 + (x 6 * x 6 + -x 7 * -x 7)
  unfold nb
  ring

theorem nz_nonneg' (x : Coordinates 8) : 0 ≤ nz x := by rw [nz_io]; positivity
theorem nb_nonneg' (x : Coordinates 8) : 0 ≤ nb x := by rw [nb_io]; positivity

theorem chNrm_nonneg' (z : ℂ × ℂ) : 0 ≤ chNrm z := Real.sqrt_nonneg _

theorem rz_io (x : Coordinates 8) : rz x = chNrm (io x).1 := by
  unfold rz
  rw [nz_io, Real.sqrt_sq (chNrm_nonneg' _)]

theorem nb_pos_iff (x : Coordinates 8) : 0 < nb x ↔ (io x).2 ≠ 0 := by
  rw [nb_io, ← chNrm_pos_iff]
  have := chNrm_nonneg' (io x).2
  constructor
  · intro h
    rcases this.lt_or_eq with h1 | h1
    · exact h1
    · rw [← h1] at h; norm_num at h
  · intro h; positivity

theorem nz_pos_iff (x : Coordinates 8) : 0 < nz x ↔ (io x).1 ≠ 0 := by
  rw [nz_io, ← chNrm_pos_iff]
  have := chNrm_nonneg' (io x).1
  constructor
  · intro h
    rcases this.lt_or_eq with h1 | h1
    · exact h1
    · rw [← h1] at h; norm_num at h
  · intro h; positivity

theorem contDiff_nz : ContDiff ℝ ∞ nz := by
  have h : ∀ i, ContDiff ℝ ∞ (fun y : Coordinates 8 => y i) := fun i =>
    (EuclideanSpace.proj i : Coordinates 8 →L[ℝ] ℝ).contDiff
  exact ((((h 0).pow 2).add ((h 1).pow 2)).add ((h 2).pow 2)).add ((h 3).pow 2)

theorem contDiff_nb : ContDiff ℝ ∞ nb := by
  have h : ∀ i, ContDiff ℝ ∞ (fun y : Coordinates 8 => y i) := fun i =>
    (EuclideanSpace.proj i : Coordinates 8 →L[ℝ] ℝ).contDiff
  exact ((((h 4).pow 2).add ((h 5).pow 2)).add ((h 6).pow 2)).add ((h 7).pow 2)

theorem hasFD_nz (x : Coordinates 8) : HasFDerivAt nz (fderiv ℝ nz x) x :=
  (contDiff_nz.differentiable (by simp) x).hasFDerivAt

theorem hasFD_nb (x : Coordinates 8) : HasFDerivAt nb (fderiv ℝ nb x) x :=
  (contDiff_nb.differentiable (by simp) x).hasFDerivAt

theorem fderiv_nz (x v : Coordinates 8) :
    fderiv ℝ nz x v = 2 * (x 0 * v 0 + x 1 * v 1 + x 2 * v 2 + x 3 * v 3) := by
  have h : ∀ i, HasFDerivAt (fun y : Coordinates 8 => y i)
    (EuclideanSpace.proj i : Coordinates 8 →L[ℝ] ℝ) x := fun i =>
    (EuclideanSpace.proj i : Coordinates 8 →L[ℝ] ℝ).hasFDerivAt
  have H := ((((h 0).pow 2).add ((h 1).pow 2)).add ((h 2).pow 2)).add ((h 3).pow 2)
  have e : fderiv ℝ nz x = _ := H.fderiv
  rw [e]
  simp
  ring

theorem fderiv_nb (x v : Coordinates 8) :
    fderiv ℝ nb x v = 2 * (x 4 * v 4 + x 5 * v 5 + x 6 * v 6 + x 7 * v 7) := by
  have h : ∀ i, HasFDerivAt (fun y : Coordinates 8 => y i)
    (EuclideanSpace.proj i : Coordinates 8 →L[ℝ] ℝ) x := fun i =>
    (EuclideanSpace.proj i : Coordinates 8 →L[ℝ] ℝ).hasFDerivAt
  have H := ((((h 4).pow 2).add ((h 5).pow 2)).add ((h 6).pow 2)).add ((h 7).pow 2)
  have e : fderiv ℝ nb x = _ := H.fderiv
  rw [e]
  simp
  ring

theorem qf_core (h : ℝ) (x v : Coordinates 8) : qf (coreM h x) v =
    v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2
      + h ^ 2 / nb x * (v 4 ^ 2 + v 5 ^ 2 + v 6 ^ 2 + v 7 ^ 2) := by
  unfold qf coreM
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [Fin.sum_univ_eight]
  norm_num
  ring

def UU : Set (Coordinates 8) := {x | 0 < nb x}

theorem isOpen_UU : IsOpen UU := isOpen_lt continuous_const contDiff_nb.continuous

theorem isConnected_UU : IsConnected UU := by
  have h1 : IsConnected ({0}ᶜ : Set (ℂ × ℂ)) := by
    refine isConnected_compl_singleton_of_one_lt_rank ?_ 0
    rw [← Module.finrank_eq_rank]
    simp only [Module.finrank_prod, Complex.finrank_real_complex]
    norm_num
  have h2 := (isConnected_univ (α := ℂ × ℂ)).prod h1
  have h3 := h2.image io.symm io.symm.continuous.continuousOn
  have e : UU = io.symm '' (univ ×ˢ ({0}ᶜ : Set (ℂ × ℂ))) := by
    ext x
    constructor
    · intro hx
      exact ⟨io x, ⟨mem_univ _, (nb_pos_iff x).1 hx⟩, io.symm_apply_apply x⟩
    · rintro ⟨y, ⟨-, hy⟩, rfl⟩
      refine (nb_pos_iff _).2 ?_
      rw [io.apply_symm_apply]
      exact hy
  rw [e]
  exact h3

noncomputable def toG (M : Coordinates 8 → Matrix (Fin 8) (Fin 8) ℝ) (x : Coordinates 8) :
    Coordinates 8 →L[ℝ] Coordinates 8 →L[ℝ] ℝ :=
  ∑ i, ∑ j, M x i j • (EuclideanSpace.proj i : Coordinates 8 →L[ℝ] ℝ).smulRight
    (EuclideanSpace.proj j : Coordinates 8 →L[ℝ] ℝ)

theorem toG_apply (M : Coordinates 8 → Matrix (Fin 8) (Fin 8) ℝ) (x v w : Coordinates 8) :
    toG M x v w = ∑ i, ∑ j, M x i j * v i * w j := by
  simp only [toG, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul, mul_assoc]
  rfl

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1000000 in
noncomputable def DD {h : ℝ} {M : Coordinates 8 → Matrix (Fin 8) (Fin 8) ℝ} (G : Good h M) :
    ChartData 8 where
  U := UU
  isOpen := isOpen_UU
  conn := isConnected_UU
  G := toG M
  smooth := by
    refine contDiffOn_clm_apply.2 fun v => contDiffOn_clm_apply.2 fun w => ?_
    refine ContDiffOn.congr (f := fun x => ∑ i, ∑ j, M x i j * v i * w j) ?_
      (fun x _ => toG_apply M x v w)
    intro x hx
    refine ContDiffAt.contDiffWithinAt ?_
    refine ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => ?_
    exact ((G.smooth x hx i j).mul contDiffAt_const).mul contDiffAt_const
  symm := fun x hx v w => by
    rw [toG_apply, toG_apply, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [G.symm x hx j i]
    ring
  pos := fun x hx v hv => by
    rw [toG_apply]
    exact G.pos x hx v hv

/-- The metric divided by L^2. -/
noncomputable def DL {h : ℝ} {M : Coordinates 8 → Matrix (Fin 8) (Fin 8) ℝ} (G : Good h M)
    (L : ℝ) (hL : 0 < L) : ChartData 8 := (DD G).scale (L⁻¹ ^ 2) (by positivity)

section Sp
variable {h : ℝ} {M : Coordinates 8 → Matrix (Fin 8) (Fin 8) ℝ} (G : Good h M) (L : ℝ) (hL : 0 < L)

theorem DL_G (x v : Coordinates 8) : (DL G L hL).G x v v = L⁻¹ ^ 2 * qf (M x) v := by
  have h1 := scale_G (DD G) (L⁻¹ ^ 2) (by positivity) x v v
  refine h1.trans ?_
  exact congrArg (fun t => L⁻¹ ^ 2 * t) (toG_apply M x v v)

theorem DL_sq (x v : Coordinates 8) (C : ℝ) :
    (C * L) ^ 2 * (DL G L hL).G x v v = C ^ 2 * qf (M x) v := by
  rw [DL_G]
  field_simp

theorem coe_pos (x : Space.{u} (DL G L hL)) : 0 < nb ((DL G L hL).coe x) :=
  (DL G L hL).coe_mem x

theorem matrixOf_toG : matrixOf (toG M) = M := by
  funext x i j
  unfold matrixOf
  rw [toG_apply]
  simp [EuclideanSpace.single_apply]

theorem ricci_DL : HasRicciLowerBound (metric.{u} (DL G L hL)) (1 - ((8 : ℕ) : ℝ)) := by
  refine hasRicciLowerBound_scale (DD G) (by norm_num) (L⁻¹ ^ 2) (by positivity) ?_
  intro x hx v
  have e : matrixOf (DD G).G = M := matrixOf_toG
  rw [e]
  exact G.ricci x hx v

end Sp
/-! ### helper-13, part 2: the functions fa, fT and completeness -/

noncomputable def fa (x : Coordinates 8) : ℝ := √(1 + nz x)
noncomputable def fT (h : ℝ) (x : Coordinates 8) : ℝ := h / 2 * Real.log (nb x)

theorem contDiffAt_fa (x : Coordinates 8) : ContDiffAt ℝ ∞ fa x := by
  have := nz_nonneg' x
  exact (contDiffAt_const.add contDiff_nz.contDiffAt).sqrt (by positivity)

theorem contDiffAt_fT (h : ℝ) {x : Coordinates 8} (hx : 0 < nb x) : ContDiffAt ℝ ∞ (fT h) x :=
  contDiffAt_const.mul (contDiff_nb.contDiffAt.log hx.ne')

theorem fderiv_fa (x v : Coordinates 8) : fderiv ℝ fa x v = fderiv ℝ nz x v / (2 * √(1 + nz x)) := by
  have := nz_nonneg' x
  have H := ((hasFD_nz x).const_add 1).sqrt (by positivity)
  have e : fderiv ℝ fa x = _ := H.fderiv
  rw [e, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

theorem fderiv_fT (h : ℝ) {x : Coordinates 8} (hx : 0 < nb x) (v : Coordinates 8) :
    fderiv ℝ (fT h) x v = h * (fderiv ℝ nb x v / (2 * nb x)) := by
  have H := ((hasFD_nb x).log hx.ne').const_mul (h / 2)
  have e : fderiv ℝ (fT h) x = _ := H.fderiv
  rw [e, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
  field_simp

theorem fderiv_rz {x : Coordinates 8} (hx : 0 < nz x) (v : Coordinates 8) :
    fderiv ℝ rz x v = fderiv ℝ nz x v / (2 * √(nz x)) := by
  have H := (hasFD_nz x).sqrt hx.ne'
  have e : fderiv ℝ rz x = _ := H.fderiv
  rw [e, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

theorem cs4 (a b c d p q r s : ℝ) : (a * p + b * q + c * r + d * s) ^ 2 ≤
    (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) * (p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2) := by
  nlinarith [sq_nonneg (a * q - b * p), sq_nonneg (a * r - c * p), sq_nonneg (a * s - d * p),
    sq_nonneg (b * r - c * q), sq_nonneg (b * s - d * q), sq_nonneg (c * s - d * r)]

theorem low_both {h : ℝ} {M : Coordinates 8 → Matrix (Fin 8) (Fin 8) ℝ} (G : Good h M)
    {x : Coordinates 8} (hx : 0 < nb x) (v : Coordinates 8) :
    (fderiv ℝ fa x v) ^ 2 ≤ qf (M x) v ∧ (fderiv ℝ (fT h) x v) ^ 2 ≤ qf (M x) v := by
  rw [fderiv_fT h hx]
  rcases (nz_nonneg' x).lt_or_eq with h0 | h0
  · have H := G.lower x ⟨h0, hx⟩ v
    have e : (fderiv ℝ fa x v) ^ 2 ≤ (fderiv ℝ rz x v) ^ 2 := by
      rw [fderiv_fa, fderiv_rz h0, div_pow, div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
        Real.sq_sqrt h0.le]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
    rw [mul_pow]
    constructor
    · have : 0 ≤ h ^ 2 * (fderiv ℝ nb x v / (2 * nb x)) ^ 2 := by positivity
      linarith
    · have := sq_nonneg (fderiv ℝ rz x v)
      linarith
  · have hr : rz x < 1 := by unfold rz; rw [← h0]; simp
    rw [G.core x hx hr, qf_core]
    have h1 : fderiv ℝ nz x v = 0 := by
      rw [fderiv_nz]
      have h2 : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 = 0 := h0.symm
      have := cs4 (x 0) (x 1) (x 2) (x 3) (v 0) (v 1) (v 2) (v 3)
      rw [h2, zero_mul] at this
      have h3 := pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm this (sq_nonneg _))
      rw [h3, mul_zero]
    rw [fderiv_fa, h1]
    constructor
    · rw [zero_div]
      have : 0 ≤ h ^ 2 / nb x * (v 4 ^ 2 + v 5 ^ 2 + v 6 ^ 2 + v 7 ^ 2) := by positivity
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
    · have h2 := cs4 (x 4) (x 5) (x 6) (x 7) (v 4) (v 5) (v 6) (v 7)
      have h3 : x 4 ^ 2 + x 5 ^ 2 + x 6 ^ 2 + x 7 ^ 2 = nb x := rfl
      rw [h3] at h2
      rw [fderiv_nb]
      set S := x 4 * v 4 + x 5 * v 5 + x 6 * v 6 + x 7 * v 7
      set V := v 4 ^ 2 + v 5 ^ 2 + v 6 ^ 2 + v 7 ^ 2
      have h4 : (h * (2 * S / (2 * nb x))) ^ 2 = h ^ 2 / nb x * (S ^ 2 / nb x) := by
        field_simp
      have h5 : S ^ 2 / nb x ≤ V := by rw [div_le_iff₀ hx]; linarith
      have h6 : h ^ 2 / nb x * (S ^ 2 / nb x) ≤ h ^ 2 / nb x * V :=
        mul_le_mul_of_nonneg_left h5 (by positivity)
      rw [h4]
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]

theorem normsq8 (x : Coordinates 8) : ‖x‖ ^ 2 = nz x + nb x := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_eight]
  simp only [Real.norm_eq_abs, sq_abs]
  unfold nz nb
  ring

theorem compact_sub {h : ℝ} (hh : 0 < h) (r : ℝ) :
    IsCompact {x : Coordinates 8 | x ∈ UU ∧ |fa x| ≤ r ∧ |fT h x| ≤ r} := by
  have e : {x : Coordinates 8 | x ∈ UU ∧ |fa x| ≤ r ∧ |fT h x| ≤ r} =
      {x | |fa x| ≤ r} ∩ ({x | Real.exp (-(2 * r / h)) ≤ nb x} ∩ {x | nb x ≤ Real.exp (2 * r / h)}) := by
    have key : ∀ x : Coordinates 8, 0 < nb x → (|fT h x| ≤ r ↔
        (-(2 * r / h) ≤ Real.log (nb x) ∧ Real.log (nb x) ≤ 2 * r / h)) := by
      intro x hx
      unfold fT
      rw [abs_le, le_div_iff₀ hh, ← neg_div, div_le_iff₀ hh]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    ext x
    constructor
    · rintro ⟨h1, h2, h3⟩
      have h4 := (key x h1).1 h3
      exact ⟨h2, (Real.le_log_iff_exp_le h1).1 h4.1, (Real.log_le_iff_le_exp h1).1 h4.2⟩
    · rintro ⟨h2, h3, h4⟩
      have h1 : 0 < nb x := lt_of_lt_of_le (Real.exp_pos _) h3
      exact ⟨h1, h2, (key x h1).2 ⟨(Real.le_log_iff_exp_le h1).2 h3,
        (Real.log_le_iff_le_exp h1).2 h4⟩⟩
  rw [e]
  have c1 : Continuous fa := continuous_iff_continuousAt.2 fun x => (contDiffAt_fa x).continuousAt
  have c2 := contDiff_nb.continuous
  refine Metric.isCompact_of_isClosed_isBounded ((isClosed_le c1.abs continuous_const).inter
    ((isClosed_le continuous_const c2).inter (isClosed_le c2 continuous_const))) ?_
  refine (Metric.isBounded_closedBall (x := (0 : Coordinates 8))
    (r := r ^ 2 + Real.exp (2 * r / h) + 1)).subset ?_
  rintro x ⟨h1, -, h3⟩
  rw [mem_closedBall_zero_iff]
  have h1' : |fa x| ≤ r := h1
  have h3' : nb x ≤ Real.exp (2 * r / h) := h3
  have h5 := normsq8 x
  have h6 : 1 + nz x ≤ r ^ 2 := by
    have := nz_nonneg' x
    have h7 : fa x ^ 2 = 1 + nz x := Real.sq_sqrt (by positivity)
    rw [← h7, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h1' 2
  nlinarith [sq_nonneg (‖x‖ - 1), norm_nonneg x]

section Sp
variable {h : ℝ} {M : Coordinates 8 → Matrix (Fin 8) (Fin 8) ℝ} (G : Good h M) (L : ℝ) (hL : 0 < L)

theorem fa_bd : ∀ x ∈ (DL G L hL).U, ∀ v, (fderiv ℝ fa x v) ^ 2 ≤ L ^ 2 * (DL G L hL).G x v v := by
  intro x hx v
  have h1 := DL_sq G L hL x v 1
  rw [one_mul, one_pow, one_mul] at h1
  rw [h1]
  exact (low_both G hx v).1

theorem fT_bd : ∀ x ∈ (DL G L hL).U, ∀ v,
    (fderiv ℝ (fT h) x v) ^ 2 ≤ L ^ 2 * (DL G L hL).G x v v := by
  intro x hx v
  have h1 := DL_sq G L hL x v 1
  rw [one_mul, one_pow, one_mul] at h1
  rw [h1]
  exact (low_both G hx v).2

theorem fa_C1 : ContDiffOn ℝ 1 fa (DL G L hL).U := fun x _ =>
  ((contDiffAt_fa x).of_le (by exact_mod_cast le_top)).contDiffWithinAt

theorem fT_C1 : ContDiffOn ℝ 1 (fT h) (DL G L hL).U := fun x hx =>
  ((contDiffAt_fT h hx).of_le (by exact_mod_cast le_top)).contDiffWithinAt

theorem proper_DL (hh : 0 < h) : ProperSpace (Space.{u} (DL G L hL)) :=
  properSpace_of_two (DL G L hL) hL.le (fa_C1 G L hL) (fT_C1 G L hL) (fa_bd G L hL) (fT_bd G L hL)
    (compact_sub hh)

/-- |fa x - fa y| and |fT x - fT y| are at most L * dist x y. -/
theorem fa_lip (x y : Space.{u} (DL G L hL)) :
    |fa ((DL G L hL).coe x) - fa ((DL G L hL).coe y)| ≤ L * dist x y := by
  have := dist_comp_coe_le (DL G L hL) hL.le (fa_C1 G L hL)
    (fun x hx v => by rw [Real.norm_eq_abs, sq_abs]; exact fa_bd G L hL x hx v) x y
  rwa [Real.dist_eq] at this

theorem fT_lip (x y : Space.{u} (DL G L hL)) :
    |fT h ((DL G L hL).coe x) - fT h ((DL G L hL).coe y)| ≤ L * dist x y := by
  have := dist_comp_coe_le (DL G L hL) hL.le (fT_C1 G L hL)
    (fun x hx v => by rw [Real.norm_eq_abs, sq_abs]; exact fT_bd G L hL x hx v) x y
  rwa [Real.dist_eq] at this

end Sp
/-! ### helper-13, part 3: the isometry and the small displacement -/

theorem conj_mul_one {c : ℂ} (hc : ‖c‖ = 1) : conj c * c = 1 := by
  rw [Complex.conj_mul', hc]; norm_num

theorem rot_rot {c d : ℂ} (h : d * c = 1) (x : Coordinates 8) : rot d (rot c x) = x := by
  unfold rot
  rw [io.apply_symm_apply, chRot_rot (one_mul 1) h h h, io.symm_apply_apply]

/-- rot c as a linear equivalence. -/
noncomputable def rotL (c : ℂ) (hc : ‖c‖ = 1) : Coordinates 8 ≃L[ℝ] Coordinates 8 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := rot c
      invFun := rot (conj c)
      map_add' := fun x y => by
        unfold rot
        rw [← map_add, map_add io]
        congr 1
        simp only [chRot, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk, mul_add]
      map_smul' := fun t x => by
        unfold rot
        rw [RingHom.id_apply, ← map_smul, map_smul io]
        congr 1
        simp only [chRot, Prod.smul_fst, Prod.smul_snd, Prod.smul_mk, mul_smul_comm]
      left_inv := fun x => rot_rot (conj_mul_one hc) x
      right_inv := fun x => rot_rot (by rw [mul_comm]; exact conj_mul_one hc) x }

theorem nb_rot {c : ℂ} (hc : ‖c‖ = 1) (x : Coordinates 8) : nb (rot c x) = nb x := by
  rw [nb_io, nb_io]
  unfold rot
  rw [io.apply_symm_apply]
  exact congrArg (· ^ 2) (chNrm_rot hc hc _)

theorem nz_rot {c : ℂ} (hc : ‖c‖ = 1) (x : Coordinates 8) : nz (rot c x) = nz x := by
  rw [nz_io, nz_io]
  unfold rot
  rw [io.apply_symm_apply]
  exact congrArg (· ^ 2) (chNrm_rot norm_one hc _)

theorem norm_expI (t : ℝ) : ‖Complex.exp (t * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I t

/-- The base point. -/
noncomputable def P0 : Coordinates 8 := EuclideanSpace.single 4 1

theorem nz_P0 : nz P0 = 0 := by unfold nz P0; simp
theorem nb_P0 : nb P0 = 1 := by unfold nb P0; simp

/-- The orbit curve. -/
noncomputable def orb (θ : ℝ) (x : Coordinates 8) (t : ℝ) : Coordinates 8 :=
  rot (Complex.exp ((t * θ : ℝ) * Complex.I)) x

theorem orb_deriv (θ : ℝ) (x : Coordinates 8) (t : ℝ) :
    HasDerivAt (orb θ x) (io.symm ((0, (θ * Complex.I) * (io (orb θ x t)).1.2),
      ((θ * Complex.I) * (io (orb θ x t)).2.1, (θ * Complex.I) * (io (orb θ x t)).2.2))) t := by
  have h1 : HasDerivAt (fun t : ℝ => Complex.exp ((t * θ : ℝ) * Complex.I))
      (Complex.exp ((t * θ : ℝ) * Complex.I) * (θ * Complex.I)) t := by
    have h2 : HasDerivAt (fun t : ℝ => ((t * θ : ℝ) : ℂ) * Complex.I) (θ * Complex.I) t := by
      have h3 : HasDerivAt (fun t : ℝ => t * θ) (1 * θ) t := (hasDerivAt_id t).mul_const θ
      rw [one_mul] at h3
      exact h3.ofReal_comp.mul_const _
    exact h2.cexp
  have h4 : ∀ a : ℂ, HasDerivAt (fun t : ℝ => Complex.exp ((t * θ : ℝ) * Complex.I) * a)
      ((θ * Complex.I) * (Complex.exp ((t * θ : ℝ) * Complex.I) * a)) t := by
    intro a
    have h7 := h1.mul_const a
    have e : (θ * Complex.I) * (Complex.exp ((t * θ : ℝ) * Complex.I) * a) =
      Complex.exp ((t * θ : ℝ) * Complex.I) * (θ * Complex.I) * a := by ring
    rw [e]
    exact h7
  have h51 := HasDerivAt.prodMk (hasDerivAt_const t ((1 : ℂ) * (io x).1.1)) (h4 (io x).1.2)
  have h52 := HasDerivAt.prodMk (h4 (io x).2.1) (h4 (io x).2.2)
  have h6 := io.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (HasDerivAt.prodMk h51 h52)
  have e : io (orb θ x t) = chRot 1 (Complex.exp ((t * θ : ℝ) * Complex.I))
    (Complex.exp ((t * θ : ℝ) * Complex.I)) (Complex.exp ((t * θ : ℝ) * Complex.I)) (io x) :=
    io.apply_symm_apply _
  rw [e]
  exact h6

theorem norm_thI (θ : ℝ) (a : ℂ) : ‖(θ * Complex.I) * a‖ ^ 2 = θ ^ 2 * ‖a‖ ^ 2 := by
  rw [norm_mul, norm_mul, Complex.norm_I, mul_one, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    sq_abs]

/-- Quadratic form of the core metric in complex coordinates. -/
theorem qf_core_io (h : ℝ) (x v : Coordinates 8) : qf (coreM h x) v =
    nz v + h ^ 2 / nb x * nb v := by
  rw [qf_core]; rfl

theorem orb_speed (h θ : ℝ) (x : Coordinates 8) (hb : 0 < nb x) (hz : nz x ≤ 1) (t : ℝ) :
    qf (coreM h (orb θ x t)) (deriv (orb θ x) t) ≤ θ ^ 2 * (1 + h ^ 2) := by
  rw [(orb_deriv θ x t).deriv, qf_core_io]
  have e1 : nb (orb θ x t) = nb x := nb_rot (norm_expI _) x
  have e2 : nz (orb θ x t) = nz x := nz_rot (norm_expI _) x
  set y := orb θ x t
  have h1 : nz (io.symm ((0, (θ * Complex.I) * (io y).1.2),
      ((θ * Complex.I) * (io y).2.1, (θ * Complex.I) * (io y).2.2))) = θ ^ 2 * ‖(io y).1.2‖ ^ 2 := by
    rw [nz_io, io.apply_symm_apply, chNrm_sq, norm_thI]
    simp
  have h2 : nb (io.symm ((0, (θ * Complex.I) * (io y).1.2),
      ((θ * Complex.I) * (io y).2.1, (θ * Complex.I) * (io y).2.2))) = θ ^ 2 * nb y := by
    rw [nb_io, nb_io, io.apply_symm_apply, chNrm_sq, chNrm_sq, norm_thI, norm_thI]
    ring
  rw [h1, h2, e1]
  have h3 : ‖(io y).1.2‖ ^ 2 ≤ 1 := by
    have h4 : nz y = ‖(io y).1.1‖ ^ 2 + ‖(io y).1.2‖ ^ 2 := by rw [nz_io, chNrm_sq]
    nlinarith [sq_nonneg ‖(io y).1.1‖]
  have h5 : h ^ 2 / nb x * (θ ^ 2 * nb x) = h ^ 2 * θ ^ 2 := by field_simp
  rw [h5]
  nlinarith [sq_nonneg θ]

section Sp
variable {h : ℝ} {M : Coordinates 8 → Matrix (Fin 8) (Fin 8) ℝ} (G : Good h M) (L : ℝ) (hL : 0 < L)

/-- The isometry given by rot c. -/
noncomputable def rotI (c : ℂ) (hc : ‖c‖ = 1) : Space.{u} (DL G L hL) ≃ᵢ Space.{u} (DL G L hL) :=
  linearIsometry (DL G L hL) (rotL c hc)
    (fun x => by
      show 0 < nb (rot c x) ↔ 0 < nb x
      rw [nb_rot hc])
    (fun x hx v => by
      refine (DL_G G L hL _ _).trans (Eq.trans ?_ (DL_G G L hL x v).symm)
      exact congrArg (fun t => L⁻¹ ^ 2 * t) (G.rot c hc x hx v))

theorem coe_rotI (c : ℂ) (hc : ‖c‖ = 1) (x : Space.{u} (DL G L hL)) :
    (DL G L hL).coe (rotI G L hL c hc x) = rot c ((DL G L hL).coe x) :=
  coe_linearIsometry (DL G L hL) (rotL c hc) _ _ x

theorem small_disp (hh : 0 < h) (θ : ℝ) (hθ : 0 < θ) {e : ℝ} (he : 4 * ((1 + h) * θ) < e)
    (p : Space.{u} (DL G L hL)) (hp : (DL G L hL).coe p = P0) :
    displacement (rotI G L hL (Complex.exp (θ * Complex.I)) (norm_expI θ)) p (1 / (4 * L))
      / (1 / (4 * L)) < e := by
  have hC : 0 ≤ (1 + h) * θ * L⁻¹ := by positivity
  refine displacement_div_lt (DL G L hL) _ (by positivity) zero_le_one hC (T := 1) ?_ ?_
  · intro q hq
    have hq' := (Metric.mem_ball.1 hq)
    have h1 := fa_lip G L hL q p
    have h2 : fa ((DL G L hL).coe p) = 1 := by rw [hp]; unfold fa; rw [nz_P0]; simp
    rw [h2] at h1
    have h3 : L * dist q p < 1 / 4 := by
      calc L * dist q p < L * (1 / (4 * L)) := mul_lt_mul_of_pos_left hq' hL
        _ = 1 / 4 := by field_simp
    set x := (DL G L hL).coe q with hx
    have hb : 0 < nb x := coe_pos G L hL q
    have h4 : nz x < 1 := by
      have h5 := (abs_le.1 h1).2
      have h6 : fa x ^ 2 = 1 + nz x := Real.sq_sqrt (by have := nz_nonneg' x; positivity)
      have h7 : 0 ≤ fa x := Real.sqrt_nonneg _
      nlinarith
    refine ⟨orb θ x, ?_, ?_, ?_, ?_⟩
    · rw [contDiff_one_iff_deriv]
      refine ⟨fun t => (orb_deriv θ x t).differentiableAt, ?_⟩
      have h8 : deriv (orb θ x) = fun t => io.symm ((0, (θ * Complex.I) * (io (orb θ x t)).1.2),
        ((θ * Complex.I) * (io (orb θ x t)).2.1, (θ * Complex.I) * (io (orb θ x t)).2.2)) :=
        funext fun t => (orb_deriv θ x t).deriv
      have h9 : Continuous (orb θ x) := continuous_iff_continuousAt.2 fun t =>
        (orb_deriv θ x t).continuousAt
      rw [h8]
      have key : Continuous (fun y : ChPair => io.symm ((0, (θ * Complex.I) * y.1.2),
          ((θ * Complex.I) * y.2.1, (θ * Complex.I) * y.2.2))) :=
        io.symm.continuous.comp (by fun_prop)
      exact key.comp (io.continuous.comp h9)
    · unfold orb rot chRot
      simp
    · refine Eq.trans ?_ (coe_rotI G L hL _ _ q).symm
      show orb θ x 1 = rot _ x
      unfold orb
      rw [one_mul]
    · intro t _
      have e1 : nb (orb θ x t) = nb x := nb_rot (norm_expI _) x
      have e2 : nz (orb θ x t) = nz x := nz_rot (norm_expI _) x
      have h8 : 0 < nb (orb θ x t) := by rw [e1]; exact hb
      refine ⟨h8, ?_⟩
      refine (DL_G G L hL _ _).trans_le ?_
      have hr : rz (orb θ x t) < 1 := by
        unfold rz
        rw [e2, Real.sqrt_lt' one_pos]
        linarith
      rw [G.core _ h8 hr]
      have h9 := orb_speed h θ x hb h4.le t
      rw [mul_pow, mul_comm]
      refine mul_le_mul_of_nonneg_right (h9.trans ?_) (by positivity)
      nlinarith [sq_nonneg θ, mul_nonneg hh.le (sq_nonneg θ)]
  · rw [mul_one]
    calc (1 + h) * θ * L⁻¹ = 4 * ((1 + h) * θ) * (1 / (4 * L)) := by field_simp
      _ < e * (1 / (4 * L)) := mul_lt_mul_of_pos_right he (by positivity)

end Sp
/-! ### helper-13, part 4: distances from above -/

theorem qf_smul (A : Matrix (Fin 8) (Fin 8) ℝ) (t : ℝ) (v : Coordinates 8) :
    qf A (t • v) = t ^ 2 * qf A v := by
  unfold qf
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [PiLp.smul_apply, smul_eq_mul]
  ring

theorem qf_zero (A : Matrix (Fin 8) (Fin 8) ℝ) : qf A 0 = 0 := by
  unfold qf; simp

theorem B0_eq (y : Coordinates 8) : B 0 y = io.symm ((io y).1, 0) := by
  ext i
  fin_cases i <;> simp [B, Mz, io, Fin.sum_univ_eight]

theorem nz_symm (y : ChPair) : nz (io.symm y) = chNrm y.1 ^ 2 := by
  rw [nz_io, io.apply_symm_apply]

theorem nb_symm (y : ChPair) : nb (io.symm y) = chNrm y.2 ^ 2 := by
  rw [nb_io, io.apply_symm_apply]

theorem chNrm_zero' : chNrm 0 = 0 := chNrm_eq_zero_iff.2 rfl

/-- The curve in the z-direction. -/
noncomputable def cA (y : ChPair) (t : ℝ) : Coordinates 8 := io.symm (t • y.1, y.2)

theorem cA_deriv (y : ChPair) (t : ℝ) : HasDerivAt (cA y) (io.symm (y.1, 0)) t := by
  have h1 : HasDerivAt (fun t : ℝ => t • y.1) ((1 : ℝ) • y.1) t := (hasDerivAt_id t).smul_const _
  rw [one_smul] at h1
  exact io.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
    (h1.prodMk (hasDerivAt_const t y.2))

/-- The curve in the b-space from the base point. -/
noncomputable def cB (τ α β φ : ℝ) (t : ℝ) : Coordinates 8 :=
  io.symm (0, (Complex.exp (t * (⟨τ, α⟩ : ℂ)) * (Real.cos (t * φ) : ℝ),
    Complex.exp (t * (⟨τ, β⟩ : ℂ)) * (Real.sin (t * φ) : ℝ)))

noncomputable def cB' (τ α β φ : ℝ) (t : ℝ) : Coordinates 8 :=
  io.symm (0, (Complex.exp (t * (⟨τ, α⟩ : ℂ)) *
      ((⟨τ, α⟩ : ℂ) * (Real.cos (t * φ) : ℝ) + ((-(φ * Real.sin (t * φ)) : ℝ) : ℂ)),
    Complex.exp (t * (⟨τ, β⟩ : ℂ)) *
      ((⟨τ, β⟩ : ℂ) * (Real.sin (t * φ) : ℝ) + ((φ * Real.cos (t * φ) : ℝ) : ℂ))))

theorem exp_line (A : ℂ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => Complex.exp (t * A)) (Complex.exp (t * A) * A) t := by
  have h : HasDerivAt (fun t : ℝ => (t : ℂ) * A) ((1 : ℝ) * A) t :=
    (hasDerivAt_id t).ofReal_comp.mul_const A
  rw [Complex.ofReal_one, one_mul] at h
  exact h.cexp

theorem cB_deriv (τ α β φ t : ℝ) : HasDerivAt (cB τ α β φ) (cB' τ α β φ t) t := by
  have h0 : HasDerivAt (fun t : ℝ => t * φ) (1 * φ) t := (hasDerivAt_id t).mul_const φ
  rw [one_mul] at h0
  have hc := h0.cos.ofReal_comp
  have hs := h0.sin.ofReal_comp
  have h1 := (exp_line ⟨τ, α⟩ t).mul hc
  have h2 := (exp_line ⟨τ, β⟩ t).mul hs
  have h3 := io.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_const t (0 : ℂ × ℂ)).prodMk (h1.prodMk h2))
  refine HasDerivAt.congr_deriv (f := cB τ α β φ) h3 (Eq.symm ?_)
  unfold cB'
  refine congrArg io.symm (Prod.ext rfl (Prod.ext ?_ ?_))
  · simp only [Complex.ofReal_neg, Complex.ofReal_mul]
    ring
  · simp only [Complex.ofReal_mul]
    ring

theorem norm_exp_line (τ α t : ℝ) : ‖Complex.exp (t * (⟨τ, α⟩ : ℂ))‖ = Real.exp (t * τ) := by
  rw [Complex.norm_exp]
  simp

theorem nb_cB (τ α β φ t : ℝ) : nb (cB τ α β φ t) = Real.exp (t * τ) ^ 2 := by
  unfold cB
  rw [nb_symm, chNrm_sq]
  simp only [norm_mul, norm_exp_line, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [← mul_add, Real.cos_sq_add_sin_sq, mul_one]

theorem nz_cB (τ α β φ t : ℝ) : nz (cB τ α β φ t) = 0 := by
  unfold cB
  rw [nz_symm]
  show chNrm 0 ^ 2 = 0
  rw [chNrm_zero']; norm_num

theorem nz_cB' (τ α β φ t : ℝ) : nz (cB' τ α β φ t) = 0 := by
  unfold cB'
  rw [nz_symm]
  show chNrm 0 ^ 2 = 0
  rw [chNrm_zero']; norm_num

theorem nb_cB' (τ α β φ t : ℝ) : nb (cB' τ α β φ t) ≤
    Real.exp (t * τ) ^ 2 * (τ ^ 2 + φ ^ 2 + α ^ 2 + β ^ 2) := by
  unfold cB'
  rw [nb_symm, chNrm_sq]
  simp only [norm_mul, norm_exp_line, mul_pow]
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im]
  have h1 := Real.sin_sq_add_cos_sq (t * φ)
  set s := Real.sin (t * φ)
  set c := Real.cos (t * φ)
  have h2 : (τ * c - α * 0 + -(φ * s)) * (τ * c - α * 0 + -(φ * s)) +
      (τ * 0 + α * c + 0) * (τ * 0 + α * c + 0) +
      ((τ * s - β * 0 + φ * c) * (τ * s - β * 0 + φ * c) +
        (τ * 0 + β * s + 0) * (τ * 0 + β * s + 0)) =
      (τ ^ 2 + φ ^ 2) * (s ^ 2 + c ^ 2) + α ^ 2 * c ^ 2 + β ^ 2 * s ^ 2 := by ring
  rw [h2, h1]
  nlinarith [mul_nonneg (sq_nonneg α) (sq_nonneg s), mul_nonneg (sq_nonneg β) (sq_nonneg c)]

theorem cB_zero (τ α β φ : ℝ) : cB τ α β φ 0 = P0 := by
  apply io.injective
  unfold cB
  rw [io.apply_symm_apply]
  simp [io, P0]
  exact ⟨rfl, rfl, rfl⟩

theorem cB_one {b : ℂ × ℂ} (hb : b ≠ 0) : ∃ α β φ : ℝ, |α| ≤ Real.pi ∧ |β| ≤ Real.pi ∧
    |φ| ≤ Real.pi ∧ cB (Real.log (chNrm b)) α β φ 1 = io.symm (0, b) := by
  have hp := chNrm_pos_iff.2 hb
  refine ⟨Complex.arg b.1, Complex.arg b.2, Complex.arg ⟨‖b.1‖, ‖b.2‖⟩, Complex.abs_arg_le_pi _,
    Complex.abs_arg_le_pi _, Complex.abs_arg_le_pi _, ?_⟩
  set w : ℂ := ⟨‖b.1‖, ‖b.2‖⟩ with hw
  have hn : ‖w‖ = chNrm b := by
    rw [Complex.norm_def, Complex.normSq_apply]
    unfold chNrm
    congr 1
    simp only [hw]; ring
  have key : ∀ a : ℂ, Complex.exp ((1 : ℝ) * (⟨Real.log (chNrm b), a.arg⟩ : ℂ))
      = (chNrm b : ℂ) * Complex.exp (a.arg * Complex.I) := by
    intro a
    have e : ((1 : ℝ) : ℂ) * (⟨Real.log (chNrm b), a.arg⟩ : ℂ)
        = (Real.log (chNrm b) : ℂ) + a.arg * Complex.I := by
      apply Complex.ext <;> simp
    rw [e, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hp]
  have hc : chNrm b * Real.cos w.arg = ‖b.1‖ := by
    rw [← hn, Complex.norm_mul_cos_arg]
  have hs : chNrm b * Real.sin w.arg = ‖b.2‖ := by
    rw [← hn, Complex.norm_mul_sin_arg]
  unfold cB
  refine congrArg io.symm (Prod.ext rfl (Prod.ext ?_ ?_))
  · show _ * _ = b.1
    rw [key, one_mul, mul_right_comm, ← Complex.ofReal_mul, hc]
    exact Complex.norm_mul_exp_arg_mul_I b.1
  · show _ * _ = b.2
    rw [key, one_mul, mul_right_comm, ← Complex.ofReal_mul, hs]
    exact Complex.norm_mul_exp_arg_mul_I b.2

section Sp
variable {h : ℝ} {M : Coordinates 8 → Matrix (Fin 8) (Fin 8) ℝ} (G : Good h M) (L : ℝ) (hL : 0 < L)

theorem dist_radial (x y : Space.{u} (DL G L hL))
    (hy : (DL G L hL).coe y = io.symm (0, (io ((DL G L hL).coe x)).2)) :
    dist y x ≤ rz ((DL G L hL).coe x) * L⁻¹ := by
  set q := (DL G L hL).coe x with hq
  have hb : 0 < nb q := coe_pos G L hL x
  have hr0 : 0 ≤ rz q := Real.sqrt_nonneg _
  have hnb : ∀ t, nb (cA (io q) t) = nb q := fun t => by
    unfold cA; rw [nb_symm, ← nb_io]
  have hnz : ∀ t, nz (cA (io q) t) = t ^ 2 * nz q := fun t => by
    unfold cA
    rw [nz_symm, chNrm_sq, nz_io, chNrm_sq]
    simp only [Prod.smul_fst, Prod.smul_snd, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  have h1 : dist y x ≤ rz q * L⁻¹ * (1 - 0) := by
    refine dist_le_of_curve (DL G L hL) (c := cA (io q)) zero_le_one (by positivity) ?_ ?_ ?_ ?_ ?_
    · rw [contDiff_one_iff_deriv]
      refine ⟨fun t => (cA_deriv _ t).differentiableAt, ?_⟩
      have : deriv (cA (io q)) = fun _ => io.symm ((io q).1, 0) :=
        funext fun t => (cA_deriv _ t).deriv
      rw [this]
      exact continuous_const
    · rw [hy]; unfold cA; rw [zero_smul]
    · rw [← hq]; unfold cA; rw [one_smul]; exact io.symm_apply_apply q
    · intro t _
      show 0 < nb _
      rw [hnb]; exact hb
    · intro t ht
      refine (DL_G G L hL _ _).trans_le ?_
      rw [mul_pow, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have e0 : rz q ^ 2 = nz q := Real.sq_sqrt (nz_nonneg' q)
      rw [(cA_deriv _ t).deriv, e0]
      have hb' : 0 < nb (cA (io q) t) := by rw [hnb]; exact hb
      have e1 : nz (io.symm ((io q).1, 0)) = nz q := by rw [nz_symm, ← nz_io]
      have e2 : nb (io.symm ((io q).1, 0)) = 0 := by
        rw [nb_symm]
        show chNrm 0 ^ 2 = 0
        rw [chNrm_zero']; norm_num
      rcases (nz_nonneg' (cA (io q) t)).lt_or_eq with h2 | h2
      · have h3 := G.radial _ ⟨h2, hb'⟩
        have e3 : B 0 (cA (io q) t) = t • io.symm ((io q).1, 0) := by
          rw [B0_eq, ← map_smul]
          unfold cA
          rw [io.apply_symm_apply]
          simp only [Prod.smul_mk, smul_zero]
        rw [e3, qf_smul, hnz] at h3
        have ht0 : t ≠ 0 := by
          rintro rfl
          rw [hnz] at h2
          norm_num at h2
        exact (mul_left_cancel₀ (pow_ne_zero 2 ht0) h3).le
      · have hr : rz (cA (io q) t) < 1 := by unfold rz; rw [← h2]; simp
        rw [G.core _ hb' hr, qf_core_io, e1, e2]
        simp
  linarith

theorem dist_flat (hh : 0 < h) (p y : Space.{u} (DL G L hL)) (hp : (DL G L hL).coe p = P0)
    {b : ℂ × ℂ} (hb : b ≠ 0) (hy : (DL G L hL).coe y = io.symm (0, b)) :
    dist p y ≤ h * (|Real.log (chNrm b)| + 6) * L⁻¹ := by
  obtain ⟨α, β, φ, h1, h2, h3, h4⟩ := cB_one hb
  set τ := Real.log (chNrm b)
  have H : dist p y ≤ h * (|τ| + 6) * L⁻¹ * (1 - 0) := by
    refine dist_le_of_curve (DL G L hL) (c := cB τ α β φ) zero_le_one (by positivity) ?_ ?_ ?_ ?_ ?_
    · rw [contDiff_one_iff_deriv]
      refine ⟨fun t => (cB_deriv _ _ _ _ t).differentiableAt, ?_⟩
      have : deriv (cB τ α β φ) = cB' τ α β φ := funext fun t => (cB_deriv _ _ _ _ t).deriv
      rw [this]
      unfold cB'
      exact io.symm.continuous.comp (by fun_prop)
    · rw [hp]; exact cB_zero _ _ _ _
    · rw [hy]; exact h4
    · intro t _
      show 0 < nb _
      rw [nb_cB]; positivity
    · intro t _
      refine (DL_G G L hL _ _).trans_le ?_
      rw [mul_pow, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have hb' : 0 < nb (cB τ α β φ t) := by rw [nb_cB]; positivity
      have hr : rz (cB τ α β φ t) < 1 := by unfold rz; rw [nz_cB]; simp
      rw [G.core _ hb' hr, qf_core_io, (cB_deriv _ _ _ _ t).deriv, nz_cB', nb_cB, zero_add]
      have h5 := nb_cB' τ α β φ t
      set e := Real.exp (t * τ)
      have he : 0 < e := Real.exp_pos _
      have hpi := Real.pi_lt_d2
      have hpi0 := Real.pi_pos
      have sq : ∀ a : ℝ, |a| ≤ Real.pi → a ^ 2 ≤ 12 := fun a ha => by
        rw [← sq_abs]; nlinarith [abs_nonneg a]
      have h6 : τ ^ 2 + φ ^ 2 + α ^ 2 + β ^ 2 ≤ (|τ| + 6) ^ 2 := by
        nlinarith [sq α h1, sq β h2, sq φ h3, abs_nonneg τ, sq_abs τ]
      calc h ^ 2 / e ^ 2 * nb (cB' τ α β φ t)
          ≤ h ^ 2 / e ^ 2 * (e ^ 2 * (τ ^ 2 + φ ^ 2 + α ^ 2 + β ^ 2)) :=
            mul_le_mul_of_nonneg_left h5 (by positivity)
        _ = h ^ 2 * (τ ^ 2 + φ ^ 2 + α ^ 2 + β ^ 2) := by field_simp
        _ ≤ (h * (|τ| + 6)) ^ 2 := by
            rw [mul_pow]; exact mul_le_mul_of_nonneg_left h6 (by positivity)
  linarith

/-- Distance from the base point. -/
theorem dist_upper (hh : 0 < h) (p x : Space.{u} (DL G L hL)) (hp : (DL G L hL).coe p = P0) :
    dist p x ≤ (rz ((DL G L hL).coe x) + |fT h ((DL G L hL).coe x)| + 6 * h) / L := by
  set q := (DL G L hL).coe x with hq
  have hb : 0 < nb q := coe_pos G L hL x
  have hb2 := (nb_pos_iff q).1 hb
  have hU : io.symm (0, (io q).2) ∈ (DL G L hL).U := by
    show 0 < nb _
    rw [nb_symm, ← nb_io]; exact hb
  have h1 := dist_radial G L hL x ((DL G L hL).ofCoord _ hU) (coe_ofCoord (DL G L hL) _ hU)
  have h2 := dist_flat G L hL hh p ((DL G L hL).ofCoord _ hU) hp hb2 (coe_ofCoord (DL G L hL) _ hU)
  have h3 := dist_triangle p ((DL G L hL).ofCoord _ hU) x
  have h4 : |fT h q| = h * |Real.log (chNrm (io q).2)| := by
    unfold fT
    rw [nb_io, Real.log_pow, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < h / 2)]
    norm_num
    ring
  rw [h4, div_eq_mul_inv]
  rw [← hq] at h1
  nlinarith

end Sp
/-! ### helper-13, part 5: cutoff in the radius and the large displacement -/

noncomputable def SS (t : ℝ) : ℝ := t * expNegInvGlue t

theorem SS_C1 : ContDiff ℝ 1 SS := contDiff_id.mul expNegInvGlue.contDiff

theorem SS_nonpos {t : ℝ} (ht : t ≤ 0) : SS t = 0 := by
  unfold SS; rw [expNegInvGlue.zero_of_nonpos ht, mul_zero]

theorem SS_pos {t : ℝ} (ht : 0 < t) : SS t = t * Real.exp (-t⁻¹) := by
  unfold SS expNegInvGlue; rw [if_neg (not_le.2 ht)]

theorem SS_nonneg (t : ℝ) : 0 ≤ SS t := by
  rcases le_or_gt t 0 with h | h
  · rw [SS_nonpos h]
  · rw [SS_pos h]; positivity

theorem SS_le {t : ℝ} (ht : 0 ≤ t) : SS t ≤ t := by
  rcases ht.lt_or_eq with h | h
  · rw [SS_pos h]
    have : Real.exp (-t⁻¹) ≤ 1 := Real.exp_le_one_iff.2 (by
      have := inv_pos.2 h; linarith)
    nlinarith
  · rw [SS_nonpos h.symm.le]; exact ht

theorem SS_ge (t : ℝ) : t - 1 ≤ SS t := by
  rcases le_or_gt t 0 with h | h
  · rw [SS_nonpos h]; linarith
  · rw [SS_pos h]
    have h1 := Real.add_one_le_exp (-t⁻¹)
    have h2 : t * (-t⁻¹ + 1) = t - 1 := by field_simp; ring
    nlinarith

theorem SS_deriv (t : ℝ) : ∃ d, |d| ≤ 1 ∧ HasDerivAt SS d t := by
  rcases lt_trichotomy t 0 with h | h | h
  · refine ⟨0, by simp, (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_⟩
    filter_upwards [Iio_mem_nhds h] with y hy
    exact SS_nonpos (le_of_lt hy)
  · subst h
    have h1 : HasDerivAt expNegInvGlue (deriv expNegInvGlue 0) 0 :=
      ((expNegInvGlue.contDiff (n := 1)).differentiable (by simp) 0).hasDerivAt
    have h2 := (hasDerivAt_id (0 : ℝ)).mul h1
    refine ⟨_, ?_, h2⟩
    simp [expNegInvGlue.zero_of_nonpos le_rfl]
  · have h1 : HasDerivAt (fun t : ℝ => t * Real.exp (-t⁻¹))
        (1 * Real.exp (-t⁻¹) + t * (Real.exp (-t⁻¹) * -(-(t ^ 2)⁻¹))) t :=
      (hasDerivAt_id t).mul ((hasDerivAt_inv h.ne').neg.exp)
    refine ⟨_, ?_, h1.congr_of_eventuallyEq ?_⟩
    · have e : 1 * Real.exp (-t⁻¹) + t * (Real.exp (-t⁻¹) * -(-(t ^ 2)⁻¹))
          = Real.exp (-t⁻¹) * (t⁻¹ + 1) := by
        field_simp
        ring
      rw [e, abs_of_nonneg (by positivity)]
      calc Real.exp (-t⁻¹) * (t⁻¹ + 1) ≤ Real.exp (-t⁻¹) * Real.exp t⁻¹ :=
            mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add]; simp
    · filter_upwards [Ioi_mem_nhds h] with y hy
      exact SS_pos hy

section Cut
variable {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N]

/-- A function cut off at radius a. -/
noncomputable def cut (a : ℝ) (g : Coordinates 8 → N) (x : Coordinates 8) : N :=
  SS (rz x - a) • g x

theorem continuous_rz : Continuous rz := contDiff_nz.continuous.sqrt

theorem nz_of_rz {x : Coordinates 8} (h : 0 < rz x) : 0 < nz x := Real.sqrt_pos.1 h

theorem cut_zero {a : ℝ} {g : Coordinates 8 → N} {x : Coordinates 8} (h : rz x < a) :
    cut a g =ᶠ[𝓝 x] fun _ => 0 := by
  filter_upwards [(isOpen_lt continuous_rz continuous_const).mem_nhds h] with y hy
  have hy' : rz y < a := hy
  unfold cut
  rw [SS_nonpos (by linarith), zero_smul]

theorem cut_C1 {R : ℝ} (hR : 0 ≤ R) {g : Coordinates 8 → N}
    (hg : ∀ x ∈ VV, R < rz x → ContDiffAt ℝ 1 g x) {x : Coordinates 8} (hx : 0 < nb x) :
    ContDiffAt ℝ 1 (cut (R + 1) g) x := by
  rcases lt_or_ge (rz x) (R + 1) with h | h
  · exact contDiffAt_const.congr_of_eventuallyEq (cut_zero h)
  · have hz : 0 < nz x := nz_of_rz (by linarith)
    exact (SS_C1.contDiffAt.comp x ((contDiffAt_rz hz).sub contDiffAt_const)).smul
      (hg x ⟨hz, hx⟩ (by linarith))

theorem cut_fderiv {a : ℝ} {g : Coordinates 8 → N} {x : Coordinates 8} (hz : 0 < nz x)
    (hg : DifferentiableAt ℝ g x) : ∃ d, |d| ≤ 1 ∧ ∀ v, fderiv ℝ (cut a g) x v =
      (d * fderiv ℝ rz x v) • g x + SS (rz x - a) • fderiv ℝ g x v := by
  obtain ⟨d, hd, h1⟩ := SS_deriv (rz x - a)
  have h2 : HasFDerivAt rz (fderiv ℝ rz x) x :=
    ((contDiffAt_rz (k := 1) hz).differentiableAt (by simp)).hasFDerivAt
  have h3 : HasFDerivAt (fun y => SS (rz y - a)) (d • fderiv ℝ rz x) x :=
    HasDerivAt.comp_hasFDerivAt (h₂ := SS) (f := fun y => rz y - a) x h1 (h2.sub_const a)
  have H : HasFDerivAt (cut a g) _ x := h3.smul hg.hasFDerivAt
  refine ⟨d, hd, fun v => ?_⟩
  rw [H.fderiv]
  simp [add_comm]

theorem norm_add_sq2 (a b : N) : ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h := norm_add_le a b
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), norm_nonneg (a + b), norm_nonneg a, norm_nonneg b]

/-- Bound of the derivative of a cut function. -/
theorem cut_bound {R C Q : ℝ} (hR : 0 ≤ R) {g : Coordinates 8 → N} {x v : Coordinates 8}
    (hb : 0 < nb x) (hQ : 0 ≤ Q) (hg : ∀ x ∈ VV, R < rz x → ContDiffAt ℝ 1 g x)
    (h : 0 < nz x → R + 1 ≤ rz x → 2 * ((fderiv ℝ rz x v) ^ 2 * ‖g x‖ ^ 2) +
      2 * (SS (rz x - (R + 1)) ^ 2 * ‖fderiv ℝ g x v‖ ^ 2) ≤ C ^ 2 * Q) :
    ‖fderiv ℝ (cut (R + 1) g) x v‖ ^ 2 ≤ C ^ 2 * Q := by
  rcases lt_or_ge (rz x) (R + 1) with h1 | h1
  · have e : fderiv ℝ (cut (R + 1) g) x = 0 := by
      rw [(cut_zero h1).fderiv_eq]
      exact fderiv_const_apply 0
    rw [e]
    rw [ContinuousLinearMap.zero_apply, norm_zero, zero_pow two_ne_zero]
    positivity
  · have hz : 0 < nz x := nz_of_rz (by linarith)
    obtain ⟨d, hd, H⟩ := cut_fderiv (a := R + 1) hz
      ((hg x ⟨hz, hb⟩ (by linarith)).differentiableAt (by simp))
    rw [H v]
    refine (norm_add_sq2 _ _).trans (le_trans ?_ (h hz h1))
    rw [norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
      mul_pow]
    have hd2 : d ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg d]
    have : d ^ 2 * (fderiv ℝ rz x v) ^ 2 * ‖g x‖ ^ 2 ≤ (fderiv ℝ rz x v) ^ 2 * ‖g x‖ ^ 2 := by
      have h0 : 0 ≤ (fderiv ℝ rz x v) ^ 2 * ‖g x‖ ^ 2 := by positivity
      nlinarith
    linarith

end Cut

/-- The two directions of the end coordinates. -/
noncomputable def du (m : ℕ) (x : Coordinates 8) : ℂ × ℂ := chDir (chPsi m (io x)).1
noncomputable def dw (m : ℕ) (x : Coordinates 8) : ℂ × ℂ := chDir (chPsi m (io x)).2

theorem io_mem {x : Coordinates 8} (hx : x ∈ VV) : io x ∈ chW :=
  ⟨(nz_pos_iff x).1 hx.1, (nb_pos_iff x).1 hx.2⟩

theorem psi_mem (m : ℕ) {x : Coordinates 8} (hx : x ∈ VV) : chPsi m (io x) ∈ chW :=
  (chGood_psi m).mapsTo (io_mem hx)

theorem psi_smooth (m : ℕ) {x : Coordinates 8} (hx : x ∈ VV) :
    ContDiffAt ℝ ∞ (fun y => chPsi m (io y)) x :=
  ContDiffAt.comp x ((chGood_psi m).smooth.contDiffAt (isOpen_chW.mem_nhds (io_mem hx)))
    io.contDiff.contDiffAt

theorem du_smooth (m : ℕ) {x : Coordinates 8} (hx : x ∈ VV) : ContDiffAt ℝ 1 (du m) x :=
  (ContDiffAt.comp x (contDiffAt_chDir (psi_mem m hx).1) (psi_smooth m hx).fst).of_le
    (by exact_mod_cast le_top)

theorem dw_smooth (m : ℕ) {x : Coordinates 8} (hx : x ∈ VV) : ContDiffAt ℝ 1 (dw m) x :=
  (ContDiffAt.comp x (contDiffAt_chDir (psi_mem m hx).2) (psi_smooth m hx).snd).of_le
    (by exact_mod_cast le_top)

theorem du_norm (m : ℕ) {x : Coordinates 8} (hx : x ∈ VV) : chNrm (du m x) = 1 :=
  chNrm_dir (psi_mem m hx).1
theorem dw_norm (m : ℕ) {x : Coordinates 8} (hx : x ∈ VV) : chNrm (dw m x) = 1 :=
  chNrm_dir (psi_mem m hx).2

theorem fst_le_chNrm (z : ℂ × ℂ) : ‖z.1‖ ^ 2 ≤ chNrm z ^ 2 := by
  rw [chNrm_sq]; nlinarith [sq_nonneg ‖z.2‖]

/-- The end metric with the two directions. -/
theorem end_form {M : Coordinates 8 → Matrix (Fin 8) (Fin 8) ℝ} {m : ℕ} {h ep lam c R : ℝ}
    (HE : EndAt m h ep lam c R al M) {x : Coordinates 8} (hx : x ∈ VV) (hr : R < rz x)
    (v : Coordinates 8) : qf (M x) v = (fderiv ℝ rz x v) ^ 2
      + (ep * (lam * (rz x + c))) ^ 2 * chNrm (fderiv ℝ (du m) x v) ^ 2
      + (lam * (rz x + c)) ^ 2 * chNrm (fderiv ℝ (dw m) x v) ^ 2
      + (fderiv ℝ (fT h) x v) ^ 2 := by
  rw [HE x hx hr, end_quad m hx rfl v, fderiv_fT h hx.2, mul_pow h]
  rfl

theorem exp_one_dist : (1 : ℝ) / 2 ≤ ‖Complex.exp Complex.I - 1‖ := by
  have h1 := Complex.abs_im_le_norm (Complex.exp Complex.I - 1)
  have h2 : (Complex.exp Complex.I - 1).im = Real.sin 1 := by
    have := Complex.exp_ofReal_mul_I_im 1
    rw [Complex.ofReal_one, one_mul] at this
    rw [Complex.sub_im, this]; simp
  rw [h2] at h1
  have h3 := Real.sin_gt_sub_cube one_pos
  have h4 := le_abs_self (Real.sin 1)
  norm_num at h3
  linarith

theorem disp_alg {s P ep lam0 lam D N X a b : ℝ} {dr : ℝ} (hs0 : 0 ≤ s) (hsP : s ≤ P)
    (hep : 0 < ep) (hl0 : 0 < lam0) (hl : lam0 ≤ lam) (hD : 0 ≤ D) (h3 : N ≤ 1)
    (h5 : X ≤ (ep * lam0) ^ 2 * D) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    2 * (dr ^ 2 * N) + 2 * (s ^ 2 * X) ≤
      2 ^ 2 * (dr ^ 2 + (ep * (lam * P)) ^ 2 * D + (lam * P) ^ 2 * a + b) := by
  have h6 : s * (ep * lam0) ≤ ep * (lam * P) := by
    have h1 : s * lam0 ≤ P * lam := mul_le_mul hsP hl hl0.le (hs0.trans hsP)
    have h2 := mul_le_mul_of_nonneg_left h1 hep.le
    linarith
  have h7 : (s * (ep * lam0)) ^ 2 * D ≤ (ep * (lam * P)) ^ 2 * D :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h6 2) hD
  have h8 : s ^ 2 * X ≤ (s * (ep * lam0)) ^ 2 * D := by
    calc s ^ 2 * X ≤ s ^ 2 * ((ep * lam0) ^ 2 * D) := mul_le_mul_of_nonneg_left h5 (by positivity)
      _ = _ := by ring
  have h9 : dr ^ 2 * N ≤ dr ^ 2 * 1 := mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
  have h10 : 0 ≤ (lam * P) ^ 2 * a := by positivity
  have h11 : 0 ≤ (ep * (lam * P)) ^ 2 * D := by positivity
  have h12 := sq_nonneg dr
  linarith

theorem du_rot_one {m : ℕ} {θ : ℝ} (hθ : (m + 1) * θ = 1) {x : Coordinates 8} (hxV : x ∈ VV)
    (hu : du m x = (1, 0)) :
    (du m (rot (Complex.exp (θ * Complex.I)) x)).1 = Complex.exp Complex.I := by
  have hc1 : ‖Complex.exp (θ * Complex.I)‖ = 1 := norm_expI θ
  unfold du rot
  rw [io.apply_symm_apply, chPsi_rot hc1 m (io_mem hxV)]
  have hp1 : ∀ k : ℕ, ‖Complex.exp (θ * Complex.I) ^ k‖ = 1 := fun k => by
    rw [norm_pow, hc1, one_pow]
  have e5 := chDir_rot (hp1 (m + 1)) hc1 (chPsi m (io x)).1
  have e6 : chDir (chPsi m (io x)).1 = (1, 0) := hu
  rw [e6] at e5
  refine (congrArg Prod.fst e5).trans ?_
  show Complex.exp (θ * Complex.I) ^ (m + 1) * 1 = _
  rw [mul_one, ← Complex.exp_nat_mul]
  congr 1
  have : ((m + 1 : ℕ) : ℂ) * (θ * Complex.I) = (((m + 1) * θ : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, hθ]; simp

theorem disp_end {S L R k E : ℝ} (h1 : L / 2 - (R + 1) - 1 ≤ S) (hLb : 4 * (R + 2) ≤ L)
    (hk0 : 0 < k) (h2 : 1 / 2 ≤ E) (hL : 0 < L) : k / 16 * 1 * (2 * L) ≤ S * (k * E) := by
  have h3 : L / 4 ≤ S := by linarith
  have h4 : L / 4 * (k * (1 / 2)) ≤ S * (k * E) :=
    mul_le_mul h3 (mul_le_mul_of_nonneg_left h2 hk0.le) (by positivity) (by linarith)
  linarith

theorem large_disp {h : ℝ} {M : Coordinates 8 → Matrix (Fin 8) (Fin 8) ℝ} (G : Good h M) (L : ℝ)
    (hL : 0 < L) (hh : 0 < h) {ep lam0 lam c R : ℝ} {m : ℕ} (hep : 0 < ep) (hep1 : ep ≤ 1)
    (hl0 : 0 < lam0) (hl : lam0 ≤ lam) (hl1 : lam ≤ 1) (hc : 0 ≤ c) (hR : 1 ≤ R)
    (HE : EndAt m h ep lam c R al M) (hLb : 4 * (R + 2 + 6 * h) < L)
    (p : Space.{u} (DL G L hL)) (hp : (DL G L hL).coe p = P0) (θ : ℝ) (hθ : (m + 1) * θ = 1) :
    ep * lam0 / 16 ≤ displacement
      (rotI G L hL (Complex.exp (θ * Complex.I)) (norm_expI θ)) p 1 / 1 := by
  have hR0 : 0 ≤ R := by linarith
  have hk0 : 0 < ep * lam0 := by positivity
  have hk1 : ep * lam0 ≤ 1 := by nlinarith
  -- the point q
  let y : ChPair := (((L / 2 : ℝ), 0), (1, 0))
  have hy1 : chNrm y.1 = L / 2 := by
    show chNrm (((L / 2 : ℝ) : ℂ), (0 : ℂ)) = _
    unfold chNrm
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, norm_zero]
    rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq (by positivity)]
  have hy2 : chNrm y.2 = 1 := by
    show chNrm ((1 : ℂ), (0 : ℂ)) = _
    unfold chNrm; simp
  have hy : y ∈ chW := ⟨chNrm_pos_iff.1 (by rw [hy1]; positivity),
    chNrm_pos_iff.1 (by rw [hy2]; exact one_pos)⟩
  have hW : chPsiInv m y ∈ chW := (chGood_psi m).symm.mapsTo hy
  set x : Coordinates 8 := io.symm (chPsiInv m y) with hx
  have hiox : io x = chPsiInv m y := io.apply_symm_apply _
  have hrz : rz x = L / 2 := by rw [rz_io, hiox, (chGood_psi m).norm_fst' y hy, hy1]
  have hnb : nb x = 1 := by rw [nb_io, hiox, (chGood_psi m).norm_snd' y hy, hy2]; norm_num
  have hxV : x ∈ VV := ⟨nz_of_rz (by rw [hrz]; positivity), by rw [hnb]; exact one_pos⟩
  have hpsi : chPsi m (io x) = y := by rw [hiox, (chGood_psi m).right_inv y hy]
  have hu : du m x = (1, 0) := by
    unfold du
    rw [hpsi]
    unfold chDir
    rw [hy1]
    refine Prod.ext ?_ ?_
    · show (L / 2)⁻¹ • ((L / 2 : ℝ) : ℂ) = 1
      rw [Complex.real_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ (by positivity)]
      simp
    · show (L / 2)⁻¹ • (0 : ℂ) = 0
      rw [smul_zero]
  have hxU : x ∈ (DL G L hL).U := hxV.2
  set q : Space.{u} (DL G L hL) := (DL G L hL).ofCoord x hxU with hq
  have hcq : (DL G L hL).coe q = x := coe_ofCoord (DL G L hL) x hxU
  -- the function
  let g : Coordinates 8 → ℂ := fun x => (ep * lam0) • (du m x).1
  have hg : ∀ x ∈ VV, R < rz x → ContDiffAt ℝ 1 g x := fun x hx _ =>
    ContDiffAt.const_smul (ep * lam0) (du_smooth m hx).fst
  have hqd : dist p q < 1 := by
    refine (dist_upper G L hL hh p q hp).trans_lt ?_
    rw [hcq, hrz, div_lt_one hL]
    have : fT h x = 0 := by unfold fT; rw [hnb]; simp
    rw [this]
    simp only [abs_zero]
    nlinarith
  refine le_displacement_div (DL G L hL) _ (q := q) (L := 2 * L) (R := ep * lam0 / 16)
    (F := cut (R + 1) g) one_pos (by positivity) ?_ ?_ ?_ (by linarith) ?_
  · rw [Metric.mem_ball, dist_comm]; exact hqd
  · exact fun x hx => (cut_C1 hR0 hg hx).contDiffWithinAt
  · intro z _ v
    rw [DL_sq]
    have hb : 0 < nb ((DL G L hL).coe z) := coe_pos G L hL z
    set w := (DL G L hL).coe z
    have hQ : 0 ≤ qf (M w) v := by
      rcases eq_or_ne v 0 with rfl | hv
      · unfold qf; simp
      · exact (G.pos w hb v hv).le
    refine cut_bound hR0 hb hQ hg ?_
    intro hz hr
    have hwV : w ∈ VV := ⟨hz, hb⟩
    rw [end_form HE hwV (by linarith) v]
    have hd : fderiv ℝ g w v = (ep * lam0) • (fderiv ℝ (du m) w v).1 := by
      have h1 := ((du_smooth m hwV).differentiableAt (by simp)).hasFDerivAt
      have h2 : HasFDerivAt g _ w := (h1.fst).const_smul (ep * lam0)
      rw [h2.fderiv]
      rfl
    have h3 : ‖g w‖ ^ 2 ≤ 1 := by
      show ‖(ep * lam0) • (du m w).1‖ ^ 2 ≤ 1
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      have h4 := fst_le_chNrm (du m w)
      rw [du_norm m hwV] at h4
      nlinarith [sq_nonneg ‖(du m w).1‖]
    have h5 : ‖fderiv ℝ g w v‖ ^ 2 ≤ (ep * lam0) ^ 2 * chNrm (fderiv ℝ (du m) w v) ^ 2 := by
      rw [hd, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      exact mul_le_mul_of_nonneg_left (fst_le_chNrm _) (by positivity)
    have hs0 := SS_nonneg (rz w - (R + 1))
    have hs1 := SS_le (t := rz w - (R + 1)) (by linarith)
    set s := SS (rz w - (R + 1))
    set D := chNrm (fderiv ℝ (du m) w v) ^ 2
    have hD : 0 ≤ D := by positivity
    exact disp_alg hs0 (by linarith) hep hl0 hl hD h3 h5 (sq_nonneg _) (sq_nonneg _)
  · have hc1 : ‖Complex.exp (θ * Complex.I)‖ = 1 := norm_expI θ
    rw [coe_rotI, hcq]
    have e1 : cut (R + 1) g x = SS (L / 2 - (R + 1)) • ((ep * lam0) • (1 : ℂ)) := by
      show SS (rz x - (R + 1)) • ((ep * lam0) • (du m x).1) = _
      rw [hrz, hu]
    have e2 : cut (R + 1) g (rot (Complex.exp (θ * Complex.I)) x) =
        SS (L / 2 - (R + 1)) • ((ep * lam0) • Complex.exp Complex.I) := by
      show SS (rz _ - (R + 1)) • ((ep * lam0) • (du m _).1) = _
      have e3 : rz (rot (Complex.exp (θ * Complex.I)) x) = L / 2 := by
        rw [← hrz]; unfold rz; rw [nz_rot hc1]
      rw [e3, du_rot_one hθ hxV hu]
    rw [e1, e2, dist_comm, dist_eq_norm, ← smul_sub, ← smul_sub, norm_smul, norm_smul,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (SS_nonneg _), abs_of_pos hk0]
    exact disp_end (SS_ge _) (by linarith) hk0 exp_one_dist hL
/-! ### helper-13, part 6: volume from below -/

theorem norm_symm_sq (y : ChPair) : ‖io.symm y‖ ^ 2 = chNrm y.1 ^ 2 + chNrm y.2 ^ 2 := by
  rw [normsq8, nz_symm, nb_symm]

theorem chNrm_smul_sq (t : ℝ) (z : ℂ × ℂ) : chNrm (t • z) ^ 2 = t ^ 2 * chNrm z ^ 2 := by
  rw [chNrm_sq, chNrm_sq]
  simp only [Prod.smul_fst, Prod.smul_snd, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

theorem chNrm_eq_norm (z : ℂ × ℂ) : chNrm z = ‖io.symm (z, 0)‖ := by
  rw [← sq_eq_sq₀ (chNrm_nonneg' _) (norm_nonneg _), norm_symm_sq]
  show _ = chNrm z ^ 2 + chNrm 0 ^ 2
  rw [chNrm_zero']; norm_num

theorem chNrm_add_le (z w : ℂ × ℂ) : chNrm (z + w) ≤ chNrm z + chNrm w := by
  rw [chNrm_eq_norm, chNrm_eq_norm z, chNrm_eq_norm w]
  have e : io.symm (z + w, 0) = io.symm (z, 0) + io.symm (w, 0) := by
    rw [← map_add]
    exact congrArg io.symm (Prod.ext rfl (add_zero (0 : ℂ × ℂ)).symm)
  rw [e]
  exact norm_add_le _ _

theorem chNrm_add_sq2 (z w : ℂ × ℂ) :
    chNrm (z + w) ^ 2 ≤ 2 * chNrm z ^ 2 + 2 * chNrm w ^ 2 := by
  have h := chNrm_add_le z w
  nlinarith [sq_nonneg (chNrm z - chNrm w), chNrm_nonneg' (z + w), chNrm_nonneg' z,
    chNrm_nonneg' w]

/-- A piece of a pair is close when the pair is. -/
theorem chNrm_close {y c : Coordinates 8} {ρ : ℝ} (h : ‖y - c‖ < ρ) :
    |chNrm (io y).1 - chNrm (io c).1| < ρ ∧ |chNrm (io y).2 - chNrm (io c).2| < ρ := by
  have h1 : ‖y - c‖ ^ 2 = chNrm ((io y).1 - (io c).1) ^ 2 + chNrm ((io y).2 - (io c).2) ^ 2 := by
    have := norm_symm_sq (io (y - c))
    rw [io.symm_apply_apply, map_sub] at this
    exact this
  have key : ∀ a b : ℂ × ℂ, chNrm (a - b) ≤ ‖y - c‖ → |chNrm a - chNrm b| < ρ := by
    intro a b hab
    have h2 := chNrm_add_le (a - b) b
    have h3 := chNrm_add_le (b - a) a
    rw [sub_add_cancel] at h2 h3
    have h4 : chNrm (b - a) = chNrm (a - b) := by
      have h5 := chNrm_smul_sq (-1) (a - b)
      have h6 : (-1 : ℝ) • (a - b) = b - a := by rw [neg_one_smul, neg_sub]
      rw [h6] at h5
      rw [← sq_eq_sq₀ (chNrm_nonneg' _) (chNrm_nonneg' _), h5]
      ring
    rw [abs_lt]
    constructor <;> linarith
  have n1 := chNrm_nonneg' ((io y).1 - (io c).1)
  have n2 := chNrm_nonneg' ((io y).2 - (io c).2)
  constructor
  · exact key _ _ (abs_le_of_sq_le_sq' (by nlinarith) (norm_nonneg _)).2
  · exact key _ _ (abs_le_of_sq_le_sq' (by nlinarith) (norm_nonneg _)).2

noncomputable def gV (m : ℕ) (h k L : ℝ) (x : Coordinates 8) : Coordinates 8 :=
  io.symm (k • du m x, (k * (1 + L⁻¹ * fT h x)) • dw m x)

theorem gV_C1 (m : ℕ) (h k L : ℝ) {x : Coordinates 8} (hx : x ∈ VV) :
    ContDiffAt ℝ 1 (gV m h k L) x := by
  have h3 : ContDiffAt ℝ 1 (fT h) x := (contDiffAt_fT h hx.2).of_le (by exact_mod_cast le_top)
  have a1 : ContDiffAt ℝ 1 (fun x => k • du m x) x := (du_smooth m hx).const_smul k
  have a2 : ContDiffAt ℝ 1 (fun x => k * (1 + L⁻¹ * fT h x)) x :=
    (contDiffAt_const (c := k)).mul ((contDiffAt_const (c := (1 : ℝ))).add
      ((contDiffAt_const (c := L⁻¹)).mul h3))
  have a3 : ContDiffAt ℝ 1 (fun x => (k * (1 + L⁻¹ * fT h x)) • dw m x) x :=
    a2.smul (dw_smooth m hx)
  exact ContDiffAt.comp x io.symm.contDiff.contDiffAt (a1.prodMk a3)

theorem gV_fderiv (m : ℕ) (h k L : ℝ) {x : Coordinates 8} (hx : x ∈ VV) (v : Coordinates 8) :
    fderiv ℝ (gV m h k L) x v = io.symm (k • fderiv ℝ (du m) x v,
      (k * (1 + L⁻¹ * fT h x)) • fderiv ℝ (dw m) x v
        + (k * (L⁻¹ * fderiv ℝ (fT h) x v)) • dw m x) := by
  have h1 := ((du_smooth m hx).differentiableAt (by simp)).hasFDerivAt
  have h2 := ((dw_smooth m hx).differentiableAt (by simp)).hasFDerivAt
  have h3 : HasFDerivAt (fT h) (fderiv ℝ (fT h) x) x :=
    ((contDiffAt_fT h hx.2).differentiableAt (by simp)).hasFDerivAt
  have h4 := ((h3.const_mul L⁻¹).const_add 1).const_mul k
  have h5 := HasFDerivAt.smul h4 h2
  have H : HasFDerivAt (gV m h k L) _ x :=
    io.symm.toContinuousLinearMap.hasFDerivAt.comp x (HasFDerivAt.prodMk (h1.const_smul k) h5)
  rw [H.fderiv]
  rfl

theorem vol_alg {s k σ Du Dw dT dr P ep lam0 N X L : ℝ} (hL : 0 < L) (hs0 : 0 ≤ s) (hs3 : s ≤ 3 * L)
    (hk0 : 0 < k) (hk1 : k ≤ 1) (hkl : k ≤ lam0) (hep : 0 < ep) (hk : k = ep * lam0)
    (hsl : s * lam0 ≤ P) (hσ2 : σ ^ 2 ≤ 16) (g1 : N ≤ 17)
    (g2 : X ≤ k ^ 2 * Du ^ 2 + 2 * ((k * σ) ^ 2 * Dw ^ 2) + 2 * (k * (L⁻¹ * dT)) ^ 2) :
    2 * (dr ^ 2 * N) + 2 * (s ^ 2 * X) ≤
      8 ^ 2 * (dr ^ 2 + (ep * P) ^ 2 * Du ^ 2 + P ^ 2 * Dw ^ 2 + dT ^ 2) := by
  have b1 : s ^ 2 * (k ^ 2 * Du ^ 2) ≤ (ep * P) ^ 2 * Du ^ 2 := by
    have h6 : s * k ≤ ep * P := by
      have := mul_le_mul_of_nonneg_left hsl hep.le
      rw [hk]; linarith
    calc s ^ 2 * (k ^ 2 * Du ^ 2) = (s * k) ^ 2 * Du ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h6 2) (sq_nonneg _)
  have b2 : s ^ 2 * ((k * σ) ^ 2 * Dw ^ 2) ≤ 16 * (P ^ 2 * Dw ^ 2) := by
    have h6 : s * k ≤ P := (mul_le_mul_of_nonneg_left hkl hs0).trans hsl
    have h7 : (s * k) ^ 2 * Dw ^ 2 ≤ P ^ 2 * Dw ^ 2 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h6 2) (sq_nonneg _)
    calc s ^ 2 * ((k * σ) ^ 2 * Dw ^ 2) = σ ^ 2 * ((s * k) ^ 2 * Dw ^ 2) := by ring
      _ ≤ 16 * ((s * k) ^ 2 * Dw ^ 2) := mul_le_mul_of_nonneg_right hσ2 (by positivity)
      _ ≤ _ := by linarith
  have b3 : s ^ 2 * (k * (L⁻¹ * dT)) ^ 2 ≤ 9 * dT ^ 2 := by
    have h6 : s * k * L⁻¹ ≤ 3 := by
      rw [mul_inv_le_iff₀ hL]
      nlinarith
    have h7 : (s * k * L⁻¹) ^ 2 ≤ 9 := by
      have : 0 ≤ s * k * L⁻¹ := by positivity
      nlinarith
    calc s ^ 2 * (k * (L⁻¹ * dT)) ^ 2 = (s * k * L⁻¹) ^ 2 * dT ^ 2 := by ring
      _ ≤ 9 * dT ^ 2 := mul_le_mul_of_nonneg_right h7 (sq_nonneg _)
  have b4 : dr ^ 2 * N ≤ dr ^ 2 * 17 := mul_le_mul_of_nonneg_left g1 (sq_nonneg _)
  have b5 := mul_le_mul_of_nonneg_left g2 (sq_nonneg s)
  have p1 : 0 ≤ (ep * P) ^ 2 * Du ^ 2 := by positivity
  have p2 : 0 ≤ P ^ 2 * Dw ^ 2 := by positivity
  have p3 := sq_nonneg dT
  have p4 := sq_nonneg dr
  have b6 : s ^ 2 * X ≤ s ^ 2 * (k ^ 2 * Du ^ 2) + 2 * (s ^ 2 * ((k * σ) ^ 2 * Dw ^ 2))
      + 2 * (s ^ 2 * (k * (L⁻¹ * dT)) ^ 2) := by linarith
  linarith

noncomputable def cV (k L : ℝ) : Coordinates 8 :=
  io.symm ((((k * L / 4 : ℝ) : ℂ), 0), (((k * L / 4 : ℝ) : ℂ), 0))

theorem vol_surj {h : ℝ} {M : Coordinates 8 → Matrix (Fin 8) (Fin 8) ℝ} (G : Good h M) (L : ℝ)
    (hL : 0 < L) (hh : 0 < h) {k R : ℝ} {m : ℕ} (hk0 : 0 < k) (hR0 : 0 ≤ R)
    (hLb : 4 * (R + 2 + 6 * h) < L)
    (p : Space.{u} (DL G L hL)) (hp : (DL G L hL).coe p = P0) :
    ∀ y ∈ Metric.ball (cV k L) (k * L / 32), ∃ q ∈ Metric.ball p 1,
      cut (R + 1) (gV m h k L) ((DL G L hL).coe q) = y := by
  intro y hy
  rw [Metric.mem_ball, dist_eq_norm] at hy
  obtain ⟨c1, c2⟩ := chNrm_close hy
  have hcc : chNrm (((k * L / 4 : ℝ) : ℂ), (0 : ℂ)) = k * L / 4 := by
    unfold chNrm
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, norm_zero, zero_pow two_ne_zero, add_zero,
      Real.sqrt_sq (by positivity)]
  have hc1 : io (cV k L) = ((((k * L / 4 : ℝ) : ℂ), 0), (((k * L / 4 : ℝ) : ℂ), 0)) :=
    io.apply_symm_apply _
  rw [hc1] at c1 c2
  simp only [hcc] at c1 c2
  rw [abs_lt] at c1 c2
  set A1 := chNrm (io y).1 with hA1
  set A2 := chNrm (io y).2 with hA2
  have hkL : 0 < k * L := by positivity
  have a1 : 0 < A1 := by linarith
  have a2 : 0 < A2 := by linarith
  have y1 := chNrm_pos_iff.1 a1
  have y2 := chNrm_pos_iff.1 a2
  have hs0 : 0 < A1 / k := by positivity
  have hs1 : A1 / k < 9 * L / 32 := by rw [div_lt_iff₀ hk0]; linarith
  obtain ⟨t, ht, hts⟩ : A1 / k ∈ SS '' Icc 0 (A1 / k + 1) := by
    refine intermediate_value_Icc (by positivity) SS_C1.continuous.continuousOn ⟨?_, ?_⟩
    · rw [SS_nonpos le_rfl]; exact hs0.le
    · have := SS_ge (A1 / k + 1); linarith
  set r := t + (R + 1) with hr
  have hr0 : 0 < r := by linarith [ht.1]
  set T := L * (A2 / A1 - 1) with hT
  have hT1 : |T| ≤ 2 * L / 7 := by
    have q1 : A2 / A1 ≤ 9 / 7 := by rw [div_le_iff₀ a1]; linarith
    have q2 : 7 / 9 ≤ A2 / A1 := by rw [le_div_iff₀ a1]; linarith
    rw [abs_le, hT]
    constructor <;> nlinarith
  let Z : ChPair := (r • chDir (io y).1, Real.exp (T / h) • chDir (io y).2)
  have z1 : chNrm Z.1 = r := by
    show chNrm (r • _) = r
    rw [chNrm_smul hr0.le, chNrm_dir y1, mul_one]
  have z2 : chNrm Z.2 = Real.exp (T / h) := by
    show chNrm (Real.exp (T / h) • _) = _
    rw [chNrm_smul (Real.exp_pos _).le, chNrm_dir y2, mul_one]
  have hZ : Z ∈ chW := ⟨chNrm_pos_iff.1 (by rw [z1]; exact hr0),
    chNrm_pos_iff.1 (by rw [z2]; exact Real.exp_pos _)⟩
  set x : Coordinates 8 := io.symm (chPsiInv m Z) with hx
  have hiox : io x = chPsiInv m Z := io.apply_symm_apply _
  have hrz : rz x = r := by rw [rz_io, hiox, (chGood_psi m).norm_fst' Z hZ, z1]
  have hnb : nb x = Real.exp (T / h) ^ 2 := by
    rw [nb_io, hiox, (chGood_psi m).norm_snd' Z hZ, z2]
  have hpsi : chPsi m (io x) = Z := by rw [hiox, (chGood_psi m).right_inv Z hZ]
  have hu : du m x = chDir (io y).1 := by
    unfold du
    rw [hpsi]
    exact (chDir_smul hr0 _).trans (chDir_dir y1)
  have hw : dw m x = chDir (io y).2 := by
    unfold dw
    rw [hpsi]
    exact (chDir_smul (Real.exp_pos _) _).trans (chDir_dir y2)
  have hfT : fT h x = T := by
    unfold fT
    rw [hnb, Real.log_pow, Real.log_exp]
    push_cast
    field_simp
  have hxU : x ∈ (DL G L hL).U := by
    show 0 < nb x
    rw [hnb]; positivity
  refine ⟨(DL G L hL).ofCoord x hxU, ?_, ?_⟩
  · rw [Metric.mem_ball, dist_comm]
    refine (dist_upper G L hL hh p _ hp).trans_lt ?_
    rw [coe_ofCoord, hrz, hfT, div_lt_one hL]
    have := ht.2
    linarith
  · rw [coe_ofCoord]
    show SS (rz x - (R + 1)) • io.symm (k • du m x, (k * (1 + L⁻¹ * fT h x)) • dw m x) = y
    have e1 : rz x - (R + 1) = t := by rw [hrz, hr]; ring
    rw [e1, hts, hu, hw, hfT, ← map_smul]
    have e2 : A1 / k * k = A1 := by field_simp
    have e3 : A1 / k * (k * (1 + L⁻¹ * T)) = A2 := by rw [hT]; field_simp; ring
    have e4 : (A1 / k) • ((k • chDir (io y).1, (k * (1 + L⁻¹ * T)) • chDir (io y).2) : ChPair)
        = io y := by
      refine Prod.ext ?_ ?_
      · show (A1 / k) • (k • chDir (io y).1) = _
        rw [smul_smul, e2]; exact chNrm_smul_dir _ y1
      · show (A1 / k) • ((k * (1 + L⁻¹ * T)) • chDir (io y).2) = _
        rw [smul_smul, e3]; exact chNrm_smul_dir _ y2
    rw [e4, io.symm_apply_apply]

theorem volume_low {h : ℝ} {M : Coordinates 8 → Matrix (Fin 8) (Fin 8) ℝ} (G : Good h M) (L : ℝ)
    (hL : 0 < L) (hh : 0 < h) {ep lam0 lam c R : ℝ} {m : ℕ} (hep : 0 < ep) (hep1 : ep ≤ 1)
    (hl0 : 0 < lam0) (hl : lam0 ≤ lam) (hl1 : lam ≤ 1) (hc : 0 ≤ c) (hR : 1 ≤ R)
    (HE : EndAt m h ep lam c R al M) (hLb : 4 * (R + 2 + 6 * h) < L)
    (p : Space.{u} (DL G L hL)) (hp : (DL G L hL).coe p = P0) :
    (ep * lam0 / 256) ^ 8 * (volume (Metric.ball (0 : Coordinates 8) 1)).toReal
      ≤ unitBallVolume 8 p := by
  haveI := proper_DL.{u} G L hL hh
  have hR0 : 0 ≤ R := by linarith
  have hk0 : 0 < ep * lam0 := by positivity
  have hk1 : ep * lam0 ≤ 1 := by nlinarith
  have hkl : ep * lam0 ≤ lam0 := by nlinarith
  set k := ep * lam0 with hk
  have hg : ∀ x ∈ VV, R < rz x → ContDiffAt ℝ 1 (gV m h k L) x := fun x hx _ => gV_C1 m h k L hx
  have H := unitBallVolume_ge (DL G L hL) p (F := cut (R + 1) (gV m h k L)) (L := 8 * L)
    (by positivity) (fun x hx => (cut_C1 hR0 hg hx).contDiffWithinAt) ?_ (c := cV k L)
    (ρ := k * L / 32) (by positivity) ?_
  · have e : k * L / 32 / (8 * L) = k / 256 := by field_simp; norm_num
    rw [e] at H
    exact H
  · intro z hz v
    rw [DL_sq]
    have hb : 0 < nb ((DL G L hL).coe z) := coe_pos G L hL z
    have hz' := Metric.mem_ball.1 hz
    have t1 := fT_lip G L hL z p
    have t2 := fa_lip G L hL z p
    rw [hp] at t1 t2
    set w := (DL G L hL).coe z
    have e1 : fT h P0 = 0 := by unfold fT; rw [nb_P0]; simp
    have e2 : fa P0 = 1 := by unfold fa; rw [nz_P0]; simp
    rw [e1, sub_zero] at t1
    rw [e2] at t2
    have t3 : L * dist z p ≤ 3 * L := by nlinarith
    have hrf : rz w ≤ fa w := Real.sqrt_le_sqrt (by linarith)
    have t4 := (abs_le.1 t2).2
    have hQ : 0 ≤ qf (M w) v := by
      rcases eq_or_ne v 0 with rfl | hv
      · unfold qf; simp
      · exact (G.pos w hb v hv).le
    refine cut_bound hR0 hb hQ hg ?_
    intro hzz hr
    have hwV : w ∈ VV := ⟨hzz, hb⟩
    rw [end_form HE hwV (by linarith) v, gV_fderiv m h k L hwV v, norm_symm_sq]
    have hs0 := SS_nonneg (rz w - (R + 1))
    have hs1 := SS_le (t := rz w - (R + 1)) (by linarith)
    set s := SS (rz w - (R + 1))
    have hs3 : s ≤ 3 * L := by linarith
    set σ := 1 + L⁻¹ * fT h w with hσ
    have hσ1 : |L⁻¹ * fT h w| ≤ 3 := by
      rw [abs_mul, abs_of_pos (inv_pos.2 hL), inv_mul_le_iff₀ hL]
      linarith
    have hσ2 : σ ^ 2 ≤ 16 := by
      have := abs_le.1 hσ1
      nlinarith
    set Du := chNrm (fderiv ℝ (du m) w v)
    set Dw := chNrm (fderiv ℝ (dw m) w v)
    set dT := fderiv ℝ (fT h) w v
    set dr := fderiv ℝ rz w v
    have g1 : ‖gV m h k L w‖ ^ 2 ≤ 17 := by
      unfold gV
      rw [norm_symm_sq]
      show chNrm (k • du m w) ^ 2 + chNrm ((k * σ) • dw m w) ^ 2 ≤ 17
      rw [chNrm_smul_sq, chNrm_smul_sq, du_norm m hwV, dw_norm m hwV, mul_pow]
      have : k ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg σ, sq_nonneg k]
    have g2 : chNrm (k • fderiv ℝ (du m) w v) ^ 2 + chNrm ((k * σ) • fderiv ℝ (dw m) w v
        + (k * (L⁻¹ * dT)) • dw m w) ^ 2 ≤
        k ^ 2 * Du ^ 2 + 2 * ((k * σ) ^ 2 * Dw ^ 2) + 2 * (k * (L⁻¹ * dT)) ^ 2 := by
      have := chNrm_add_sq2 ((k * σ) • fderiv ℝ (dw m) w v) ((k * (L⁻¹ * dT)) • dw m w)
      rw [chNrm_smul_sq, chNrm_smul_sq, dw_norm m hwV] at this
      rw [chNrm_smul_sq]
      linarith
    have hsl : s * lam0 ≤ lam * (rz w + c) := by
      have : s ≤ rz w + c := by linarith
      nlinarith
    exact vol_alg hL hs0 hs3 hk0 hk1 hkl hep hk hsl hσ2 g1 g2
  · exact vol_surj G L hL hh hk0 hR0 hLb p hp
/-! ### helper-13, part 7: assembly -/

theorem endgame {h ep lam0 : ℝ} (hh : 0 < h) (hep : 0 < ep) (hep1 : ep ≤ 1) (hl : 0 < lam0)
    (H : ∀ m : ℕ, ∃ M R c lam, Good h M ∧ lam0 ≤ lam ∧ lam ≤ 1 ∧ 0 ≤ c ∧ 1 ≤ R ∧
      EndAt m h ep lam c R al M) :
    ∃ v δ : ℝ, 0 < v ∧ 0 < δ ∧ CollapsingFamily.{u} 8 v δ := by
  refine ⟨(ep * lam0 / 256) ^ 8 * (volume (Metric.ball (0 : Coordinates 8) 1)).toReal,
    ep * lam0 / 16, ?_, by positivity, ?_⟩
  · refine mul_pos (by positivity) (ENNReal.toReal_pos ?_ ?_)
    · exact (Metric.measure_ball_pos volume _ one_pos).ne'
    · exact measure_ball_lt_top.ne
  intro e he
  obtain ⟨m, hm⟩ := exists_nat_gt (4 * (1 + h) / e)
  obtain ⟨M, R, c, lam, G, h1, h2, h3, h4, HE⟩ := H m
  have hm0 : (0 : ℝ) < m + 1 := by positivity
  have hL : 0 < 4 * (R + 2 + 6 * h) + 1 := by positivity
  set L := 4 * (R + 2 + 6 * h) + 1 with hLdef
  have hP : P0 ∈ (DL G L hL).U := by
    show 0 < nb P0
    rw [nb_P0]; exact one_pos
  haveI := proper_DL.{u} G L hL hh
  have hp := coe_ofCoord.{u} (DL G L hL) P0 hP
  set p : Space.{u} (DL G L hL) := (DL G L hL).ofCoord P0 hP
  have hθ : ((m : ℝ) + 1) * (1 / (m + 1)) = 1 := by field_simp
  refine ⟨Space.{u} (DL G L hL), inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, metric (DL G L hL), p,
    rotI G L hL (Complex.exp (((1 / (m + 1) : ℝ) : ℂ) * Complex.I)) (norm_expI _), 1, 1 / (4 * L),
    hasRiemannianDistance (DL G L hL), ricci_DL G L hL, ?_, one_pos, le_rfl, by positivity, ?_,
    ?_, ?_⟩
  · exact volume_low G L hL hh hep hep1 hl h1 h2 h3 h4 HE (by rw [hLdef]; linarith) p hp
  · rw [div_le_one (by positivity)]
    nlinarith
  · exact large_disp G L hL hh hep hep1 hl h1 h2 h3 h4 HE (by rw [hLdef]; linarith) p hp _ hθ
  · refine small_disp G L hL hh (1 / (m + 1)) (by positivity) ?_ p hp
    rw [div_lt_iff₀ he] at hm
    have : 4 * ((1 + h) * (1 / ((m : ℝ) + 1))) = 4 * (1 + h) / (m + 1) := by ring
    rw [this, div_lt_iff₀ hm0]
    nlinarith

end Endg

theorem endgame {h ep lam0 : ℝ} (hh : 0 < h) (hep : 0 < ep) (hep1 : ep ≤ 1) (hl : 0 < lam0)
    (H : ∀ m : ℕ, ∃ M R c lam, Good h M ∧ lam0 ≤ lam ∧ lam ≤ 1 ∧ 0 ≤ c ∧ 1 ≤ R ∧
      EndAt m h ep lam c R al M) :
    ∃ v δ : ℝ, 0 < v ∧ 0 < δ ∧ CollapsingFamily.{u} 8 v δ :=
  Endg.endgame.{u} hh hep hep1 hl H

/-! ## D. Profiles -/

/-! ### Cut-off functions -/

/-- The cut-off. -/
noncomputable def sg (t : ℝ) : ℝ := Real.smoothTransition t

/-- Its first derivative. -/
noncomputable def sg1 (t : ℝ) : ℝ := deriv sg t

/-- Its second derivative. -/
noncomputable def sg2 (t : ℝ) : ℝ := deriv sg1 t

theorem sg_smooth : ContDiff ℝ ∞ sg := Real.smoothTransition.contDiff

theorem sg1_smooth : ContDiff ℝ ∞ sg1 := (contDiff_infty_iff_deriv.mp sg_smooth).2

theorem sg2_smooth : ContDiff ℝ ∞ sg2 := (contDiff_infty_iff_deriv.mp sg1_smooth).2

theorem sg_deriv (t : ℝ) : HasDerivAt sg (sg1 t) t :=
  (sg_smooth.differentiable (by simp) t).hasDerivAt

theorem sg1_deriv (t : ℝ) : HasDerivAt sg1 (sg2 t) t :=
  (sg1_smooth.differentiable (by simp) t).hasDerivAt

theorem deriv_out {f : ℝ → ℝ} (hf : Continuous (deriv f)) {a b : ℝ} (h0 : ∀ t < 0, f t = a)
    (h1 : ∀ t, 1 < t → f t = b) : ∀ t, t ≤ 0 ∨ 1 ≤ t → deriv f t = 0 := by
  have e0 : ∀ t < 0, deriv f t = 0 := fun t ht => by
    have : f =ᶠ[𝓝 t] fun _ => a := by
      filter_upwards [Iio_mem_nhds ht] with z hz using h0 z hz
    rw [this.deriv_eq]; simp
  have e1 : ∀ t, 1 < t → deriv f t = 0 := fun t ht => by
    have : f =ᶠ[𝓝 t] fun _ => b := by
      filter_upwards [Ioi_mem_nhds ht] with z hz using h1 z hz
    rw [this.deriv_eq]; simp
  have hc : IsClosed {t | deriv f t = 0} := isClosed_eq hf continuous_const
  rintro t (ht | ht)
  · have h2 : closure (Iio (0 : ℝ)) ⊆ {t | deriv f t = 0} := closure_minimal e0 hc
    rw [closure_Iio] at h2; exact h2 ht
  · have h2 : closure (Ioi (1 : ℝ)) ⊆ {t | deriv f t = 0} := closure_minimal e1 hc
    rw [closure_Ioi] at h2; exact h2 ht

theorem sg1_out : ∀ t, t ≤ 0 ∨ 1 ≤ t → sg1 t = 0 :=
  deriv_out (f := sg) sg1_smooth.continuous
    (fun t ht => Real.smoothTransition.zero_of_nonpos ht.le)
    (fun t ht => Real.smoothTransition.one_of_one_le ht.le)

theorem sg2_out : ∀ t, t ≤ 0 ∨ 1 ≤ t → sg2 t = 0 :=
  deriv_out (f := sg1) sg2_smooth.continuous (fun t ht => sg1_out t (Or.inl ht.le))
    (fun t ht => sg1_out t (Or.inr ht.le))

theorem sg1_nonneg (t : ℝ) : 0 ≤ sg1 t := Real.smoothTransition.monotone.deriv_nonneg

theorem sg_bound : ∃ D : ℝ, 1 ≤ D ∧ (∀ t, sg1 t ≤ D) ∧ ∀ t, |sg2 t| ≤ D := by
  obtain ⟨C1, h1⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    sg1_smooth.continuous.continuousOn
  obtain ⟨C2, h2⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    sg2_smooth.continuous.continuousOn
  have h0 : 0 ≤ C1 := (norm_nonneg _).trans (h1 0 (by simp))
  have h0' : 0 ≤ C2 := (norm_nonneg _).trans (h2 0 (by simp))
  refine ⟨1 + C1 + C2, by linarith, fun t => ?_, fun t => ?_⟩
  · by_cases ht : t ∈ Icc (0 : ℝ) 1
    · have := (le_abs_self _).trans (h1 t ht); linarith
    · rw [sg1_out t (by rw [mem_Icc, not_and_or, not_le, not_le] at ht; exact ht.imp le_of_lt le_of_lt)]
      linarith
  · by_cases ht : t ∈ Icc (0 : ℝ) 1
    · have : |sg2 t| ≤ C2 := h2 t ht
      linarith
    · rw [sg2_out t (by rw [mem_Icc, not_and_or, not_le, not_le] at ht; exact ht.imp le_of_lt le_of_lt)]
      simp; linarith

/-- First and second derivative on the positive half line. -/
theorem two_deriv {f f1 : ℝ → ℝ} {f2 r : ℝ} (h1 : ∀ z, 0 < z → HasDerivAt f (f1 z) z)
    (hr : 0 < r) (h2 : HasDerivAt f1 f2 r) : deriv f r = f1 r ∧ deriv (deriv f) r = f2 := by
  refine ⟨(h1 r hr).deriv, ?_⟩
  have : deriv f =ᶠ[𝓝 r] f1 := by
    filter_upwards [Ioi_mem_nhds hr] with z hz using (h1 z hz).deriv
  rw [this.deriv_eq]; exact h2.deriv

/-- The integral of the cut-off. -/
theorem sg_int : ∃ S : ℝ → ℝ, ∃ I : ℝ, 0 ≤ I ∧ I ≤ 1 ∧ (∀ t, HasDerivAt S (sg t) t)
    ∧ (∀ t, t ≤ 0 → S t = 0) ∧ (∀ t, 1 ≤ t → S t = t - 1 + I) ∧ (∀ t, 0 ≤ S t)
    ∧ (∀ t, t - 1 ≤ S t) ∧ ∀ t, 0 ≤ t → S t ≤ t := by
  have hc : Continuous sg := sg_smooth.continuous
  have hd : ∀ t, HasDerivAt (fun t => ∫ x in (0 : ℝ)..t, sg x) (sg t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter volume (𝓝 t)) hc.continuousAt
  have h0 : ∀ t, t ≤ 0 → ∫ x in (0 : ℝ)..t, sg x = 0 := fun t ht => by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
    · simp
    · intro x hx
      rw [uIcc_of_ge ht] at hx
      exact Real.smoothTransition.zero_of_nonpos hx.2
  have h1 : ∀ t, 0 ≤ t → 0 ≤ ∫ x in (0 : ℝ)..t, sg x := fun t ht =>
    intervalIntegral.integral_nonneg ht fun x _ => Real.smoothTransition.nonneg x
  have h2 : ∀ t, 0 ≤ t → ∫ x in (0 : ℝ)..t, sg x ≤ t := fun t ht => by
    have := intervalIntegral.integral_mono_on ht (hc.intervalIntegrable 0 t)
      (continuous_const.intervalIntegrable (μ := volume) 0 t)
      (fun x _ => Real.smoothTransition.le_one x)
    simpa using this
  have h3 : ∀ t, 1 ≤ t → ∫ x in (0 : ℝ)..t, sg x = t - 1 + ∫ x in (0 : ℝ)..1, sg x := fun t ht => by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 1)
      (hc.intervalIntegrable 1 t), intervalIntegral.integral_congr (a := 1) (b := t)
      (g := fun _ => (1 : ℝ))]
    · simp; ring
    · intro x hx
      rw [uIcc_of_le ht] at hx
      exact Real.smoothTransition.one_of_one_le hx.1
  have h4 : ∀ t, 0 ≤ ∫ x in (0 : ℝ)..t, sg x := fun t =>
    (le_total 0 t).elim (h1 t) fun h => (h0 t h).ge
  refine ⟨_, ∫ x in (0 : ℝ)..1, sg x, h1 1 zero_le_one, h2 1 zero_le_one, hd, h0, h3, h4,
    fun t => ?_, h2⟩
  rcases le_total 1 t with h | h
  · rw [h3 t h]; linarith [h1 1 zero_le_one]
  · linarith [h4 t]

theorem base_num1 {S v w η I ep p : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 10) (hep : 0 < ep) (hI : I ≤ 1)
    (hS : 0 ≤ S) (hw : 0 ≤ w) (hv : 0 ≤ v) (hv1 : v ≤ 1) (hp : 0 < p) (hp2 : p ≤ 2 + η * S) :
    -((1 - η) * w) / p + η / ep * w / ((2 - I) / ep + η / ep * S) ≤ 0
    ∧ 0 ≤ 2 * p⁻¹ ^ 2 - -((1 - η) * w) / p - 2 * ((1 - (1 - η) * v) / p) ^ 2
      - 3 * ((1 - (1 - η) * v) / p) * (η / ep * v / ((2 - I) / ep + η / ep * S)) := by
  have hηS : 0 ≤ η * S := by positivity
  have hQ : 0 < 2 - I + η * S := by linarith
  have e1 : η / ep * w / ((2 - I) / ep + η / ep * S) = η * w / (2 - I + η * S) := by field_simp
  have e2 : η / ep * v / ((2 - I) / ep + η / ep * S) = η * v / (2 - I + η * S) := by field_simp
  rw [e1, e2]
  have hpQ : p ≤ 2 * (2 - I + η * S) := by linarith
  have h1 : η * w / (2 - I + η * S) ≤ (1 - η) * w / p := by
    rw [div_le_div_iff₀ hQ hp]
    have h2 : η * p ≤ η * (2 * (2 - I + η * S)) := by gcongr
    have h3 : η * (2 * (2 - I + η * S)) ≤ (1 - η) * (2 - I + η * S) := by nlinarith
    have := mul_le_mul_of_nonneg_left (h2.trans h3) hw
    linarith
  have h4 : η * v / (2 - I + η * S) ≤ 2 * (η * v) / p := by
    rw [div_le_div_iff₀ hQ hp]
    have := mul_le_mul_of_nonneg_left hpQ (show 0 ≤ η * v by positivity)
    linarith
  refine ⟨by rw [neg_div]; linarith, ?_⟩
  have hu : 0 ≤ 1 - (1 - η) * v := by nlinarith
  have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 3 * ((1 - (1 - η) * v) / p) by positivity)
  have h6 : 0 ≤ (1 - η) * w / p := div_nonneg (mul_nonneg (by linarith) hw) hp.le
  have h7 : 0 ≤ (2 - 2 * (1 - (1 - η) * v) ^ 2 - 6 * (1 - (1 - η) * v) * (η * v)) / p ^ 2 := by
    refine div_nonneg ?_ (by positivity)
    have h8 : 2 - 2 * (1 - (1 - η) * v) ^ 2 - 6 * (1 - (1 - η) * v) * (η * v)
        = v * (2 * (1 - η) * (1 + (1 - (1 - η) * v)) - 6 * η * (1 - (1 - η) * v)) := by ring
    rw [h8]
    refine mul_nonneg hv ?_
    nlinarith
  have h9 : (2 - 2 * (1 - (1 - η) * v) ^ 2 - 6 * (1 - (1 - η) * v) * (η * v)) / p ^ 2
      = 2 * p⁻¹ ^ 2 - 2 * ((1 - (1 - η) * v) / p) ^ 2
        - 3 * ((1 - (1 - η) * v) / p) * (2 * (η * v) / p) := by field_simp; ring
  rw [neg_div]
  linarith

theorem base_num2 {S v w η I ep p D : ℝ} (hD : 1 ≤ D) (hep : 0 < ep) (hep1 : ep ≤ 1)
    (hη : 0 < η) (hη1 : 100 * D * η ≤ ep ^ 2) (hI0 : 0 ≤ I) (hI : I ≤ 1)
    (hS : 0 ≤ S) (hw : 0 ≤ w) (hwD : w ≤ D) (hwS : w * S ≤ D) (hv : 0 ≤ v) (hv1 : v ≤ 1)
    (hp : 0 < p) (hp2 : v ≠ 0 → 1 + η * S ≤ p) :
    0 ≤ 2 * ((2 - I) / ep + η / ep * S)⁻¹ ^ 2 - η / ep * w / ((2 - I) / ep + η / ep * S)
      - 2 * (η / ep * v / ((2 - I) / ep + η / ep * S)) ^ 2
      - 3 * ((1 - (1 - η) * v) / p) * (η / ep * v / ((2 - I) / ep + η / ep * S)) := by
  have hηS : 0 ≤ η * S := by positivity
  have hQ : 0 < 2 - I + η * S := by linarith
  have e0 : (2 - I) / ep + η / ep * S = (2 - I + η * S) / ep := by ring
  have hη2 : η ≤ 1 / 100 := by nlinarith
  have hηD : η * D ≤ ep ^ 2 / 100 := by linarith
  have hη3 : η ≤ ep ^ 2 / 100 := by nlinarith
  have hηq : η ^ 2 ≤ ep ^ 2 / 100 := by nlinarith
  have hu : 0 ≤ 1 - (1 - η) * v := by nlinarith
  have hu1 : 1 - (1 - η) * v ≤ 1 := by nlinarith
  have k1 : η * w * (2 - I + η * S) ≤ 3 * ep ^ 2 / 100 := by
    have h1 : η * w * (2 - I + η * S) = (2 - I) * (η * w) + η * (η * (w * S)) := by ring
    have h2 : η * w ≤ η * D := by gcongr
    have h3 : η * (η * (w * S)) ≤ 1 * (η * D) := by gcongr; linarith
    have h4 : (2 - I) * (η * w) ≤ 2 * (η * D) := by gcongr; linarith
    linarith
  have k2 : (η * v) ^ 2 ≤ ep ^ 2 / 100 := by
    have : (η * v) ^ 2 ≤ (η * 1) ^ 2 := by gcongr
    linarith
  have k3 : (1 - (1 - η) * v) / p * (η * v * (2 - I + η * S)) ≤ 2 * ep ^ 2 / 100 := by
    by_cases hv0 : v = 0
    · rw [hv0]; simp; positivity
    · have h1 := hp2 hv0
      have h2 : (2 - I + η * S) / p ≤ 2 := by rw [div_le_iff₀ hp]; linarith
      have h3 : (1 - (1 - η) * v) / p * (η * v * (2 - I + η * S))
          = (1 - (1 - η) * v) * (η * v) * ((2 - I + η * S) / p) := by ring
      rw [h3]
      have h4 : (1 - (1 - η) * v) * (η * v) ≤ 1 * (η * 1) := by gcongr
      have h5 : (1 - (1 - η) * v) * (η * v) * ((2 - I + η * S) / p) ≤ (1 * (η * 1)) * 2 := by
        gcongr
      linarith
  have e : 2 * ((2 - I) / ep + η / ep * S)⁻¹ ^ 2 - η / ep * w / ((2 - I) / ep + η / ep * S)
      - 2 * (η / ep * v / ((2 - I) / ep + η / ep * S)) ^ 2
      - 3 * ((1 - (1 - η) * v) / p) * (η / ep * v / ((2 - I) / ep + η / ep * S))
      = (2 * ep ^ 2 - η * w * (2 - I + η * S) - 2 * (η * v) ^ 2
        - 3 * ((1 - (1 - η) * v) / p * (η * v * (2 - I + η * S)))) / (2 - I + η * S) ^ 2 := by
    rw [e0]; field_simp
  rw [e]
  refine div_nonneg ?_ (by positivity)
  linarith [sq_nonneg ep]

theorem prof_base {ep : ℝ} (hep : 0 < ep) (hep1 : ep ≤ 1) : ∃ h lam c R : ℝ, ∃ p q : ℝ → ℝ,
    0 < h ∧ 0 < lam ∧ lam ≤ 1 / 100 ∧ 0 ≤ c ∧ 1 ≤ R ∧ Prof p q (fun _ => 0) ∧
    (∀ r, 0 < r → r < 1 → p r = r ∧ q r = h) ∧
    (∀ r, R < r → p r = ep * (lam * (r + c)) ∧ q r = lam * (r + c)) ∧
    ∀ r, 0 < r → WarpOK p q (fun _ => 0) r := by
  obtain ⟨D, hD, hD1, -⟩ := sg_bound
  obtain ⟨S, I, hI0, hI, hS, S0, S1, Sn, Sl, Su⟩ := sg_int
  have hD0 : 0 < D := by linarith
  obtain ⟨η, rfl⟩ : ∃ η, η = ep ^ 2 / (100 * D) := ⟨_, rfl⟩
  set η := ep ^ 2 / (100 * D) with hηdef
  have hη : 0 < η := by positivity
  have hη1 : 100 * D * η ≤ ep ^ 2 := by rw [hηdef]; field_simp; exact le_rfl
  have hη3 : η ≤ ep / 100 := by nlinarith
  have hη2 : η ≤ 1 / 10 := by linarith
  have hSs : ContDiff ℝ ∞ S := contDiff_infty_iff_deriv.mpr
    ⟨fun t => (hS t).differentiableAt, by
      rw [show deriv S = sg from funext fun t => (hS t).deriv]; exact sg_smooth⟩
  have ps : ContDiff ℝ ∞ fun r => r - (1 - η) * S (r - 1) :=
    contDiff_id.sub (contDiff_const.mul (hSs.comp (contDiff_id.sub contDiff_const)))
  have qs : ContDiff ℝ ∞ fun r => (2 - I) / ep + η / ep * S (r - 1) :=
    contDiff_const.add (contDiff_const.mul (hSs.comp (contDiff_id.sub contDiff_const)))
  have hS' : ∀ r : ℝ, HasDerivAt (fun r => S (r - 1)) (sg (r - 1)) r := fun r => by
    simpa using (hS (r - 1)).comp_sub_const r 1
  have hs' : ∀ r : ℝ, HasDerivAt (fun r => sg (r - 1)) (sg1 (r - 1)) r := fun r => by
    simpa using (sg_deriv (r - 1)).comp_sub_const r 1
  have p1 : ∀ r : ℝ, HasDerivAt (fun r => r - (1 - η) * S (r - 1)) (1 - (1 - η) * sg (r - 1)) r :=
    fun r => (hasDerivAt_id' r).fun_sub ((hS' r).const_mul _)
  have p2 : ∀ r : ℝ, HasDerivAt (fun r => 1 - (1 - η) * sg (r - 1)) (-((1 - η) * sg1 (r - 1))) r :=
    fun r => ((hs' r).const_mul _).const_sub 1
  have q1 : ∀ r : ℝ, HasDerivAt (fun r => (2 - I) / ep + η / ep * S (r - 1))
      (η / ep * sg (r - 1)) r := fun r => ((hS' r).const_mul _).const_add _
  have q2 : ∀ r : ℝ, HasDerivAt (fun r => η / ep * sg (r - 1)) (η / ep * sg1 (r - 1)) r :=
    fun r => (hs' r).const_mul _
  have ppos : ∀ r : ℝ, 0 < r → 0 < r - (1 - η) * S (r - 1) := fun r hr => by
    rcases le_total r 1 with h | h
    · rw [S0 _ (by linarith)]; linarith
    · have h1 := Su (r - 1) (by linarith)
      have h2 := Sn (r - 1)
      nlinarith
  have qpos : ∀ r : ℝ, 0 < (2 - I) / ep + η / ep * S (r - 1) := fun r => by
    have h1 := Sn (r - 1)
    have h2 : 0 < (2 - I) / ep := div_pos (by linarith) hep
    positivity
  refine ⟨(2 - I) / ep, η / ep, (1 - η) * (2 - I) / η, 2, _, _, div_pos (by linarith) hep,
    by positivity, ?_, ?_, by norm_num,
    ⟨ppos, fun r _ => qpos r, fun r _ => ps.contDiffAt, fun r _ => qs.contDiffAt,
      fun r _ => contDiffAt_const⟩, ?_, ?_, ?_⟩
  · rw [div_le_iff₀ hep]; linarith
  · exact div_nonneg (mul_nonneg (by linarith) (by linarith)) hη.le
  · intro r _ hr
    rw [S0 _ (by linarith)]; simp
  · intro r hr
    rw [S1 _ (by linarith)]
    constructor <;> field_simp <;> ring
  · intro r hr
    obtain ⟨a1, a2⟩ := two_deriv (fun z _ => p1 z) hr (p2 r)
    obtain ⟨b1, b2⟩ := two_deriv (fun z _ => q1 z) hr (q2 r)
    have hv := Real.smoothTransition.nonneg (r - 1)
    have hv1 := Real.smoothTransition.le_one (r - 1)
    have hw := sg1_nonneg (r - 1)
    have hwS : sg1 (r - 1) * S (r - 1) ≤ D := by
      rcases le_total (r - 1) 1 with h | h
      · have h1 : S (r - 1) ≤ 1 := by
          rcases le_total 0 (r - 1) with h0 | h0
          · exact (Su _ h0).trans h
          · rw [S0 _ h0]; exact zero_le_one
        have := mul_le_mul (hD1 (r - 1)) h1 (Sn _) hD0.le
        linarith
      · rw [sg1_out _ (Or.inr h)]; linarith
    have hn1 := base_num1 (S := S (r - 1)) (v := sg (r - 1)) (w := sg1 (r - 1)) (η := η) (I := I)
      (ep := ep) hη hη2 hep hI (Sn _) hw hv hv1 (ppos r hr) (by linarith [Sl (r - 1)])
    have hn2 := base_num2 (S := S (r - 1)) (v := sg (r - 1)) (w := sg1 (r - 1)) (η := η) (I := I)
      (ep := ep) hD hep hep1 hη hη1 hI0 hI (Sn _) hw (hD1 _) hwS hv hv1 (ppos r hr) (fun h => by
        have h0 : 0 ≤ r - 1 := by
          by_contra h0
          exact h (Real.smoothTransition.zero_of_nonpos (by linarith))
        have := mul_le_mul_of_nonneg_left (Su _ h0) (show 0 ≤ 1 - η by linarith)
        have := mul_le_mul_of_nonneg_left (Su _ h0) hη.le
        linarith)
    refine ⟨by simp, by simp, by simp, ?_, ?_, ?_⟩
    · rw [a2, b2]; exact hn1.1
    · rw [a2, a1, b1]; exact hn1.2
    · rw [b2, a1, b1]; exact hn2


theorem smooth_of_deriv {f f1 : ℝ → ℝ} (h : ∀ x, 0 < x → HasDerivAt f (f1 x) x)
    (h1 : ∀ x, 0 < x → ContDiffAt ℝ ∞ f1 x) : ∀ x, 0 < x → ContDiffAt ℝ ∞ f x := by
  intro x hx
  have h2 : ContDiffOn ℝ ∞ f (Ioi 0) := by
    rw [contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi]
    exact ⟨fun z hz => (h z hz).differentiableAt.differentiableWithinAt,
      ContDiffOn.congr (fun z hz => (h1 z hz).contDiffWithinAt) fun z hz => (h z hz).deriv⟩
  exact h2.contDiffAt (Ioi_mem_nhds hx)

/-- The integral of the squared derivative of the cut-off. -/
theorem sg1sq_int : ∃ J : ℝ → ℝ, ∃ J1 : ℝ, 0 < J1 ∧ (∀ t, HasDerivAt J (sg1 t ^ 2) t) ∧
    (∀ t, t ≤ 0 → J t = 0) ∧ (∀ t, 1 ≤ t → J t = J1) ∧ Monotone J ∧ (∀ t, 0 ≤ J t) ∧
    ∀ t, J t ≤ J1 := by
  have hc : Continuous fun t => sg1 t ^ 2 := sg1_smooth.continuous.pow 2
  have hd : ∀ t, HasDerivAt (fun t => ∫ x in (0 : ℝ)..t, sg1 x ^ 2) (sg1 t ^ 2) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter volume (𝓝 t)) hc.continuousAt
  set J : ℝ → ℝ := fun t => ∫ x in (0 : ℝ)..t, sg1 x ^ 2 with hJ
  have hm : Monotone J := monotone_of_hasDerivAt_nonneg hd fun t => sq_nonneg _
  have h0 : ∀ t, t ≤ 0 → J t = 0 := fun t ht => by
    simp only [hJ]
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
    · simp
    · intro x hx
      rw [uIcc_of_ge ht] at hx
      simp only [sg1_out x (Or.inl hx.2)]; norm_num
  have h1 : ∀ t, 1 ≤ t → J t = J 1 := fun t ht => by
    simp only [hJ]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 1)
      (hc.intervalIntegrable 1 t), intervalIntegral.integral_congr (a := 1) (b := t)
      (g := fun _ => (0 : ℝ))]
    · simp
    · intro x hx
      rw [uIcc_of_le ht] at hx
      simp only [sg1_out x (Or.inr hx.1)]; norm_num
  have hn : ∀ t, 0 ≤ J t := fun t => by
    rcases le_total 0 t with h | h
    · rw [← h0 0 le_rfl]; exact hm h
    · exact (h0 t h).ge
  have hb : ∀ t, J t ≤ J 1 := fun t => by
    rcases le_total 1 t with h | h
    · exact (h1 t h).le
    · exact hm h
  refine ⟨J, J 1, ?_, hd, h0, h1, hm, hn, hb⟩
  have hw : Monotone fun t => J t - 2 * sg t + t :=
    monotone_of_hasDerivAt_nonneg (f' := fun t => sg1 t ^ 2 - 2 * sg1 t + 1)
      (fun t => ((hd t).fun_sub ((sg_deriv t).const_mul 2)).fun_add (hasDerivAt_id' t))
      fun t => by
        show 0 ≤ sg1 t ^ 2 - 2 * sg1 t + 1
        nlinarith [sq_nonneg (sg1 t - 1)]
  have := hw (zero_le_one (α := ℝ))
  simp only [h0 0 le_rfl] at this
  have a0 : sg 0 = 0 := Real.smoothTransition.zero_of_nonpos le_rfl
  have a1 : sg 1 = 1 := Real.smoothTransition.one_of_one_le le_rfl
  rw [a0, a1] at this
  linarith

/-- Logarithmic variable. -/
noncomputable def lgv (η a x : ℝ) : ℝ := η * Real.log (x / a)

/-- First derivative of the slow cut-off. -/
noncomputable def G1 (η a x : ℝ) : ℝ := η * sg1 (lgv η a x) / x

/-- Second derivative of the slow cut-off. -/
noncomputable def G2 (η a x : ℝ) : ℝ := (η ^ 2 * sg2 (lgv η a x) - η * sg1 (lgv η a x)) / x ^ 2

theorem lgv_deriv {η a x : ℝ} (ha : 0 < a) (hx : 0 < x) : HasDerivAt (lgv η a) (η / x) x := by
  have h := (((hasDerivAt_id' x).div_const a).log (by positivity)).const_mul η
  refine h.congr_deriv ?_
  field_simp

theorem lgv_smooth {η a x : ℝ} (ha : 0 < a) (hx : 0 < x) : ContDiffAt ℝ ∞ (lgv η a) x :=
  contDiffAt_const.mul ((contDiffAt_id.div_const a).log (by simp only [id]; positivity))

theorem G_deriv {η a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    HasDerivAt (fun x => sg (lgv η a x)) (G1 η a x) x := by
  refine ((sg_deriv _).comp x (lgv_deriv ha hx)).congr_deriv ?_
  unfold G1; ring

theorem G1_deriv {η a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    HasDerivAt (G1 η a) (G2 η a x) x := by
  have h := (((sg1_deriv _).comp x (lgv_deriv (η := η) ha hx)).const_mul η).fun_div
    (hasDerivAt_id' x) hx.ne'
  refine h.congr_deriv ?_
  unfold G2; simp only [Function.comp]; field_simp

theorem G_smooth {η a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    ContDiffAt ℝ ∞ (fun x => sg (lgv η a x)) x :=
  sg_smooth.contDiffAt.comp x (lgv_smooth ha hx)

theorem G1_bound {η a x D : ℝ} (hη : 0 < η) (hx : 0 < x) (hD : ∀ t, sg1 t ≤ D) :
    0 ≤ G1 η a x ∧ G1 η a x * x ≤ η * D := by
  unfold G1
  refine ⟨div_nonneg (mul_nonneg hη.le (sg1_nonneg _)) hx.le, ?_⟩
  rw [div_mul_cancel₀ _ hx.ne']
  exact mul_le_mul_of_nonneg_left (hD _) hη.le

theorem G2_bound {η a x D : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) (hx : 0 < x) (hD : ∀ t, sg1 t ≤ D)
    (hD2 : ∀ t, |sg2 t| ≤ D) : |G2 η a x| * x ^ 2 ≤ 2 * (η * D) := by
  have hx2 : 0 < x ^ 2 := by positivity
  unfold G2
  rw [abs_div, abs_of_pos hx2, div_mul_cancel₀ _ hx2.ne']
  have h1 := hD (lgv η a x)
  have h2 := abs_le.mp (hD2 (lgv η a x))
  have h3 := sg1_nonneg (lgv η a x)
  have hD0 : 0 ≤ D := h3.trans h1
  have h4 : η ^ 2 * D ≤ η * D := by nlinarith [mul_nonneg hη.le hD0]
  have h5 : 0 < η ^ 2 := by positivity
  rw [abs_le]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left h2.1 h5.le,
    mul_le_mul_of_nonneg_left h2.2 h5.le, mul_le_mul_of_nonneg_left h1 hη.le,
    mul_nonneg hη.le h3, mul_nonneg hη.le hD0]

/-- A slowly bending profile: slope 1 before a, slope 1 - mu beyond X. -/
structure QPack (a mu η K e X : ℝ) (Q Q1 : ℝ → ℝ) : Prop where
  he : 0 ≤ e
  hX : a ≤ X
  d1 : ∀ x, 0 < x → HasDerivAt Q (Q1 x) x
  d2 : ∀ x, 0 < x → HasDerivAt Q1 (-(K * G1 η a x ^ 2 * x)) x
  smooth : ∀ x, 0 < x → ContDiffAt ℝ ∞ Q x
  lo : ∀ x, 0 < x → 0 ≤ Q1 x
  hi : ∀ x, 0 < x → Q1 x ≤ 1
  pos : ∀ x, 0 < x → 0 < Q x
  le : ∀ x, 0 < x → Q x ≤ x
  conc : ∀ x, 0 < x → Q1 x * x ≤ Q x
  first : ∀ x, 0 < x → x < a → Q x = x ∧ sg (lgv η a x) = 0
  last : ∀ x, X < x → Q x = (1 - mu) * (x + e) ∧ sg (lgv η a x) = 1

theorem prof_Q {a mu K0 η0 : ℝ} (ha : 0 < a) (hm : 0 < mu) (hm1 : mu < 1) (hK : 0 < K0)
    (hη0 : 0 < η0) : ∃ η K e X : ℝ, ∃ Q Q1 : ℝ → ℝ, 0 < η ∧ η ≤ η0 ∧ K0 ≤ K ∧
    QPack a mu η K e X Q Q1 := by
  obtain ⟨J, J1, hJ1, Jd, J0, Jc, Jm, Jn, Jb⟩ := sg1sq_int
  obtain ⟨η, hη, hη1, hη2⟩ : ∃ η, 0 < η ∧ η ≤ η0 ∧ η ≤ mu / (J1 * K0) :=
    ⟨min η0 (mu / (J1 * K0)), lt_min hη0 (by positivity), min_le_left _ _, min_le_right _ _⟩
  obtain ⟨k, hk, hk0⟩ : ∃ k, k * J1 = mu ∧ 0 < k :=
    ⟨mu / J1, div_mul_cancel₀ _ hJ1.ne', by positivity⟩
  have hkK : K0 ≤ k / η := by
    rw [le_div_iff₀ hη]
    rw [le_div_iff₀ (by positivity)] at hη2
    have : J1 * (K0 * η) ≤ J1 * k := by linarith
    exact le_of_mul_le_mul_left this hJ1
  have Js : ContDiff ℝ ∞ J := contDiff_infty_iff_deriv.mpr
    ⟨fun t => (Jd t).differentiableAt, by
      rw [show deriv J = fun t => sg1 t ^ 2 from funext fun t => (Jd t).deriv]
      exact sg1_smooth.pow 2⟩
  set g : ℝ → ℝ := fun x => J (η * Real.log (max x a / a)) with hg
  have hgc : Continuous g := by
    refine Js.continuous.comp (continuous_const.mul (Continuous.log (by fun_prop) fun x => ?_))
    have : 0 < max x a := lt_max_of_lt_right ha
    positivity
  have ga : ∀ x, x ≤ a → g x = 0 := fun x hx => by
    simp only [hg, max_eq_right hx, div_self ha.ne', Real.log_one, mul_zero, J0 0 le_rfl]
  have gu : ∀ x, 0 < x → g x = J (lgv η a x) := fun x hx => by
    rcases le_total x a with h | h
    · rw [ga x h, J0]
      exact mul_nonpos_of_nonneg_of_nonpos hη.le
        (Real.log_nonpos (by positivity) ((div_le_one ha).mpr h))
    · simp only [hg, max_eq_left h, lgv]
  have gm : Monotone g := fun x y hxy => by
    refine Jm (mul_le_mul_of_nonneg_left (Real.log_le_log ?_ ?_) hη.le)
    · have : 0 < max x a := lt_max_of_lt_right ha
      positivity
    · gcongr
  have gn : ∀ x, 0 ≤ g x := fun x => Jn _
  have gb : ∀ x, g x ≤ J1 := fun x => Jb _
  set X := a * Real.exp (1 / η) with hX
  have hX0 : 0 < X := by positivity
  have haX : a ≤ X := by
    have : 1 ≤ Real.exp (1 / η) := Real.one_le_exp (by positivity)
    nlinarith
  have uX : ∀ x, X ≤ x → 1 ≤ lgv η a x := fun x hx => by
    have h1 : Real.exp (1 / η) ≤ x / a := by rw [le_div_iff₀ ha]; linarith
    have h2 : 1 / η ≤ Real.log (x / a) :=
      (Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos _) h1)).mpr h1
    have h3 := mul_le_mul_of_nonneg_left h2 hη.le
    rw [mul_one_div_cancel hη.ne'] at h3
    exact h3
  have hi : ∀ x y, IntervalIntegrable g volume x y := fun x y => hgc.intervalIntegrable x y
  have hd : ∀ x, HasDerivAt (fun x => ∫ t in a..x, g t) (g x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (hi _ _)
      (hgc.stronglyMeasurableAtFilter volume (𝓝 x)) hgc.continuousAt
  have I0 : ∀ x, x ≤ a → ∫ t in a..x, g t = 0 := fun x hx => by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
    · simp
    · intro t ht
      rw [uIcc_of_ge hx] at ht
      exact ga t ht.2
  have In : ∀ x, a ≤ x → 0 ≤ ∫ t in a..x, g t := fun x hx =>
    intervalIntegral.integral_nonneg hx fun t _ => gn t
  have Iu : ∀ x, a ≤ x → ∫ t in a..x, g t ≤ (x - a) * g x := fun x hx => by
    have := intervalIntegral.integral_mono_on hx (hi a x)
      (continuous_const.intervalIntegrable (μ := volume) a x) (fun t ht => gm ht.2)
    simpa using this
  have Ic : ∀ x, 0 < x → ∫ t in a..x, g t ≤ x * g x := fun x hx => by
    rcases le_total x a with h | h
    · rw [I0 x h]; exact mul_nonneg hx.le (gn x)
    · nlinarith [Iu x h, gn x]
  have Ip : ∀ x, 0 ≤ ∫ t in a..x, g t := fun x => by
    rcases le_total x a with h | h
    · exact (I0 x h).ge
    · exact In x h
  have kg : ∀ x, k * g x ≤ mu := fun x => by
    rw [← hk]; exact mul_le_mul_of_nonneg_left (gb x) hk0.le
  have D1 : ∀ x, 0 < x → HasDerivAt (fun x => x - k * ∫ t in a..x, g t)
      (1 - k * J (lgv η a x)) x := fun x hx => by
    rw [← gu x hx]; exact (hasDerivAt_id' x).fun_sub ((hd x).const_mul k)
  have hconc : ∀ x, 0 < x → (1 - k * J (lgv η a x)) * x ≤ x - k * ∫ t in a..x, g t := fun x hx => by
    rw [← gu x hx]
    have := mul_le_mul_of_nonneg_left (Ic x hx) hk0.le
    linarith
  refine ⟨η, k / η, (mu * X - k * ∫ t in a..X, g t) / (1 - mu), X,
    fun x => x - k * ∫ t in a..x, g t, fun x => 1 - k * J (lgv η a x), hη, hη1, hkK, ?_⟩
  refine ⟨?_, haX, D1, ?_, ?_, ?_, ?_, ?_, ?_, hconc, ?_, ?_⟩
  · refine div_nonneg ?_ (by linarith)
    have h1 := mul_le_mul_of_nonneg_left (Ic X hX0) hk0.le
    have h2 := mul_le_mul_of_nonneg_left (kg X) hX0.le
    linarith
  · intro x hx
    refine ((((Jd _).comp x (lgv_deriv ha hx)).const_mul k).const_sub 1).congr_deriv ?_
    unfold G1; field_simp
  · refine smooth_of_deriv D1 fun x hx => ?_
    exact contDiffAt_const.sub (contDiffAt_const.mul (Js.contDiffAt.comp x (lgv_smooth ha hx)))
  · intro x hx
    have := kg x
    rw [gu x hx] at this
    linarith
  · intro x hx
    linarith [mul_nonneg hk0.le (Jn (lgv η a x))]
  · intro x hx
    have := kg x
    rw [gu x hx] at this
    have h2 : 0 < (1 - k * J (lgv η a x)) * x := mul_pos (by linarith) hx
    exact h2.trans_le (hconc x hx)
  · intro x hx
    linarith [mul_nonneg hk0.le (Ip x)]
  · intro x hx hxa
    refine ⟨by rw [I0 x hxa.le]; ring, Real.smoothTransition.zero_of_nonpos ?_⟩
    exact mul_nonpos_of_nonneg_of_nonpos hη.le
      (Real.log_nonpos (by positivity) ((div_le_one ha).mpr hxa.le))
  · intro x hx
    refine ⟨?_, Real.smoothTransition.one_of_one_le (uX x hx.le)⟩
    have h1 : ∫ t in X..x, g t = (x - X) * J1 := by
      rw [intervalIntegral.integral_congr (g := fun _ => J1)]
      · simp
      · intro t ht
        rw [uIcc_of_le hx.le] at ht
        change g t = J1
        rw [gu t (hX0.trans_le ht.1), Jc _ (uX t ht.1)]
    have h2 : (1 - mu) ≠ 0 := by linarith
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi a X) (hi X x), h1, mul_add (1 - mu),
      mul_div_cancel₀ _ h2, ← hk]
    ring

theorem shearX {C ep lam a mu : ℝ} (hC : 1 ≤ C) (hep : 0 < ep) (hep1 : ep ≤ 1)
    (hs : 72 * (20 * C ^ 3) ^ 2 * ep ^ 2 ≤ 1) (hl : 0 < lam) (hl1 : lam ≤ 1 / 100) (ha : 0 < a)
    (hm : 0 < mu) (hm1 : mu < 1) : ∃ e X : ℝ, ∃ p s : ℝ → ℝ, 0 ≤ e ∧ a ≤ X ∧
    (∀ x, 0 < x → 0 < p x) ∧ (∀ x, 0 < x → ContDiffAt ℝ ∞ p x) ∧
    (∀ x, 0 < x → ContDiffAt ℝ ∞ s x) ∧
    (∀ x, 0 < x → x < a → p x = lam * x ∧ s x = 1) ∧
    (∀ x, X < x → p x = lam * (1 - mu) * (x + e) ∧ s x = 0) ∧
    ∀ x, 0 < x → ShearOK C ep p (fun r => ep * p r) s x := by
  obtain ⟨D, hD, hD1, hD2⟩ := sg_bound
  have hD0 : 0 < D := by linarith
  obtain ⟨η, K, e, X, Q, Q1, hη, hη1, hK, P⟩ := prof_Q ha hm hm1 one_pos
    (show 0 < 1 / (2 * D) by positivity)
  have hηD : η * D ≤ 1 / 2 := by
    rw [le_div_iff₀ (by positivity)] at hη1; linarith
  have hη2 : η ≤ 1 := by nlinarith
  refine ⟨e, X, fun x => lam * Q x, fun x => 1 - sg (lgv η a x), P.he, P.hX,
    fun x hx => mul_pos hl (P.pos x hx), fun x hx => contDiffAt_const.mul (P.smooth x hx),
    fun x hx => contDiffAt_const.sub (G_smooth ha hx), fun x hx hxa => ?_, fun x hx => ?_,
    fun x hx => ?_⟩
  · simp only [(P.first x hx hxa).1, (P.first x hx hxa).2]; simp
  · simp only [(P.last x hx).1, (P.last x hx).2]; constructor <;> ring
  · obtain ⟨a1, a2⟩ := two_deriv (fun z hz => (P.d1 z hz).const_mul lam) hx
      ((P.d2 x hx).const_mul lam)
    obtain ⟨b1, b2⟩ := two_deriv (fun z hz => ((P.d1 z hz).const_mul lam).const_mul ep) hx
      (((P.d2 x hx).const_mul lam).const_mul ep)
    obtain ⟨c1, c2⟩ := two_deriv (fun z hz => (G_deriv (η := η) ha hz).const_sub 1) hx
      (G1_deriv (η := η) ha hx).fun_neg
    obtain ⟨d0, d1⟩ := G1_bound (a := a) hη hx hD1
    have d2 := G2_bound (a := a) hη hη2 hx hD1 hD2
    have q0 := P.pos x hx
    have q1 := P.le x hx
    have q2 := P.lo x hx
    have q3 := P.hi x hx
    have hp : lam * Q x ≤ 1 / 100 * x := mul_le_mul hl1 q1 q0.le (by norm_num)
    have hp0 : 0 < lam * Q x := mul_pos hl q0
    refine ⟨hep, hep1, hC, hs, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [a1, b1]
    · rw [a2, b2]
    · linarith [Real.smoothTransition.le_one (lgv η a x), show sg (lgv η a x) =
        Real.smoothTransition (lgv η a x) from rfl]
    · linarith [Real.smoothTransition.nonneg (lgv η a x), show sg (lgv η a x) =
        Real.smoothTransition (lgv η a x) from rfl]
    · rw [a1, abs_of_nonneg (mul_nonneg hl.le q2)]
      nlinarith
    · rw [c1, abs_neg, abs_of_nonneg d0]
      nlinarith [mul_le_mul_of_nonneg_right hp d0]
    · rw [c2, abs_neg]
      have h1 : (lam * Q x) ^ 2 ≤ x ^ 2 := by
        apply pow_le_pow_left₀ hp0.le; linarith
      nlinarith [mul_le_mul_of_nonneg_right h1 (abs_nonneg (G2 η a x))]
    · rw [c1, a2]
      have h1 : 3 * (20 * C ^ 3) ^ 2 * ep ^ 2 ≤ 1 := by linarith [sq_nonneg (20 * C ^ 3 * ep)]
      have h2 : 0 ≤ lam * (G1 η a x ^ 2 * x) := by positivity
      have h3 : lam * Q x * (-G1 η a x) ^ 2 ≤ lam * (G1 η a x ^ 2 * x) := by
        have := mul_le_mul_of_nonneg_left q1 (show 0 ≤ lam * G1 η a x ^ 2 by positivity)
        linarith
      have h4 : 0 ≤ lam * Q x * (-G1 η a x) ^ 2 := by positivity
      have h5 := mul_le_mul_of_nonneg_right h1 h4
      have h6 := mul_le_mul_of_nonneg_right hK h2
      have h7 : -(lam * -(K * G1 η a x ^ 2 * x)) = K * (lam * (G1 η a x ^ 2 * x)) := by ring
      rw [h7]
      linarith

theorem exch_num {y α b d2 γ P : ℝ} (hP : 0 < P) (hPy : P * y ≤ 1 / 100) (hα : 0 ≤ α)
    (hα1 : α ≤ y) (hb : |b| ≤ y) (hd : |d2| ≤ y ^ 2) (hγ : 0 ≤ γ) :
    0 ≤ 2 * P⁻¹ ^ 2 - (-γ + 2 * b * α + d2 + b ^ 2) - 2 * (α + b) ^ 2
      - 3 * ((α + b) * (α - b)) := by
  have hy : 0 ≤ y := hα.trans hα1
  have h1 : 100 * y ≤ P⁻¹ := by
    rw [← one_div, le_div_iff₀ hP]; linarith
  have h2 : (100 * y) ^ 2 ≤ P⁻¹ ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
  have h3 : b ^ 2 ≤ y ^ 2 := sq_le_sq' (by linarith [(abs_le.mp hb).1]) (abs_le.mp hb).2
  have h4 : α ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ hα hα1 2
  have h5 := (abs_le.mp hd).2
  nlinarith [sq_nonneg (α - b), sq_nonneg (α + b), sq_nonneg y]

/-- Derivatives of A Q exp(σ G). -/
theorem exch_deriv {a mu η K e X A σ x : ℝ} {Q Q1 : ℝ → ℝ} (P : QPack a mu η K e X Q Q1)
    (ha : 0 < a) (hA : 0 < A) (hx : 0 < x) :
    deriv (fun x => A * (Q x * Real.exp (σ * sg (lgv η a x)))) x
        / (A * (Q x * Real.exp (σ * sg (lgv η a x)))) = Q1 x / Q x + σ * G1 η a x ∧
    deriv (deriv fun x => A * (Q x * Real.exp (σ * sg (lgv η a x)))) x
        / (A * (Q x * Real.exp (σ * sg (lgv η a x))))
      = -(K * G1 η a x ^ 2 * x / Q x) + 2 * (σ * G1 η a x) * (Q1 x / Q x) + σ * G2 η a x
        + (σ * G1 η a x) ^ 2 := by
  have hE : ∀ z, 0 < z → HasDerivAt (fun x => Real.exp (σ * sg (lgv η a x)))
      (Real.exp (σ * sg (lgv η a z)) * (σ * G1 η a z)) z := fun z hz =>
    ((G_deriv ha hz).const_mul σ).exp
  have h1 : ∀ z, 0 < z → HasDerivAt (fun x => A * (Q x * Real.exp (σ * sg (lgv η a x))))
      (A * (Q1 z * Real.exp (σ * sg (lgv η a z))
        + Q z * (Real.exp (σ * sg (lgv η a z)) * (σ * G1 η a z)))) z := fun z hz =>
    ((P.d1 z hz).fun_mul (hE z hz)).const_mul A
  have h2 := (((P.d2 x hx).fun_mul (hE x hx)).fun_add ((P.d1 x hx).fun_mul
    ((hE x hx).fun_mul ((G1_deriv (η := η) ha hx).const_mul σ)))).const_mul A
  obtain ⟨a1, a2⟩ := two_deriv h1 hx h2
  have hQ := (P.pos x hx).ne'
  have hE0 := (Real.exp_pos (σ * sg (lgv η a x))).ne'
  rw [a1, a2]
  constructor
  · field_simp
  · field_simp; ring

theorem exchX {ep lam a mu : ℝ} (hep : 0 < ep) (hep1 : ep ≤ 1)
    (hl : 0 < lam) (hl1 : lam ≤ 1 / 100) (ha : 0 < a)
    (hm : 0 < mu) (hm1 : mu < 1) : ∃ e X : ℝ, ∃ p q : ℝ → ℝ, 0 ≤ e ∧ a ≤ X ∧
    (∀ x, 0 < x → 0 < p x) ∧ (∀ x, 0 < x → 0 < q x) ∧ (∀ x, 0 < x → ContDiffAt ℝ ∞ p x) ∧
    (∀ x, 0 < x → ContDiffAt ℝ ∞ q x) ∧
    (∀ x, 0 < x → x < a → p x = lam * x ∧ q x = ep * (lam * x)) ∧
    (∀ x, X < x → p x = ep * (lam * (1 - mu) * (x + e)) ∧ q x = lam * (1 - mu) * (x + e)) ∧
    ∀ x, 0 < x → WarpOK p q (fun _ => 0) x := by
  obtain ⟨D, hD, hD1, hD2⟩ := sg_bound
  have hD0 : 0 < D := by linarith
  obtain ⟨L, hL, hLe⟩ : ∃ L, 0 ≤ L ∧ Real.exp L = ep⁻¹ :=
    ⟨Real.log ep⁻¹, Real.log_nonneg ((one_le_inv₀ hep).mpr hep1), Real.exp_log (inv_pos.mpr hep)⟩
  have hLe' : Real.exp (-L) = ep := by rw [Real.exp_neg, hLe, inv_inv]
  obtain ⟨η, K, e, X, Q, Q1, hη, hη1, hK, P⟩ := prof_Q ha hm hm1
    (show 0 < 1 + L ^ 2 by positivity) (show 0 < 1 / (2 * D * (1 + L)) by positivity)
  have hηD : η * D * (1 + L) ≤ 1 / 2 := by
    rw [le_div_iff₀ (by positivity)] at hη1; linarith
  have hηD0 : 0 < η * D := by positivity
  have hη2 : η ≤ 1 := by nlinarith [mul_nonneg hηD0.le hL]
  have hG0 : ∀ x, 0 ≤ sg x := Real.smoothTransition.nonneg
  have hG1 : ∀ x, sg x ≤ 1 := Real.smoothTransition.le_one
  have hsm : ∀ A σ x : ℝ, 0 < x →
      ContDiffAt ℝ ∞ (fun x => A * (Q x * Real.exp (σ * sg (lgv η a x)))) x := fun A σ x hx =>
    contDiffAt_const.mul ((P.smooth x hx).mul (contDiffAt_const.mul (G_smooth ha hx)).exp)
  have hel : 0 < ep * lam := mul_pos hep hl
  refine ⟨e, X, fun x => lam * (Q x * Real.exp (-L * sg (lgv η a x))),
    fun x => ep * lam * (Q x * Real.exp (L * sg (lgv η a x))), P.he, P.hX,
    fun x hx => mul_pos hl (mul_pos (P.pos x hx) (Real.exp_pos _)),
    fun x hx => mul_pos hel (mul_pos (P.pos x hx) (Real.exp_pos _)),
    fun x hx => hsm _ _ x hx, fun x hx => hsm _ _ x hx, fun x hx hxa => ?_, fun x hx => ?_,
    fun x hx => ?_⟩
  · simp only [(P.first x hx hxa).1, (P.first x hx hxa).2]
    simp [mul_assoc]
  · simp only [(P.last x hx).1, (P.last x hx).2, mul_one, hLe, hLe']
    constructor
    · ring
    · field_simp
  · obtain ⟨a1, a2⟩ := exch_deriv (A := lam) (σ := -L) P ha hl hx
    obtain ⟨b1, b2⟩ := exch_deriv (A := ep * lam) (σ := L) P ha hel hx
    obtain ⟨d0, d1⟩ := G1_bound (a := a) hη hx hD1
    have d2 := G2_bound (a := a) hη hη2 hx hD1 hD2
    have q0 := P.pos x hx
    have q1 := P.le x hx
    have q2 := P.lo x hx
    have q3 := P.conc x hx
    have hx2 : 0 < x ^ 2 := by positivity
    have n1 : 0 ≤ Q1 x / Q x := div_nonneg q2 q0.le
    have n2 : Q1 x / Q x ≤ x⁻¹ := by
      rw [div_le_iff₀ q0, inv_mul_eq_div, le_div_iff₀ hx]; exact q3
    have n3 : |L * G1 η a x| ≤ x⁻¹ := by
      rw [abs_of_nonneg (mul_nonneg hL d0), ← one_div, le_div_iff₀ hx]
      nlinarith [mul_le_mul_of_nonneg_left d1 hL]
    have n3' : |-(L * G1 η a x)| ≤ x⁻¹ := by rwa [abs_neg]
    have n4 : |L * G2 η a x| ≤ x⁻¹ ^ 2 := by
      rw [abs_mul, abs_of_nonneg hL, inv_pow, ← one_div, le_div_iff₀ hx2]
      nlinarith [mul_le_mul_of_nonneg_left d2 hL]
    have n4' : |-(L * G2 η a x)| ≤ x⁻¹ ^ 2 := by rwa [abs_neg]
    have n5 : (L * G1 η a x) ^ 2 ≤ K * G1 η a x ^ 2 * x / Q x := by
      rw [le_div_iff₀ q0]
      have h1 := mul_le_mul_of_nonneg_left q1 (sq_nonneg (L * G1 η a x))
      have h2 := mul_le_mul_of_nonneg_right hK (show 0 ≤ G1 η a x ^ 2 * x by positivity)
      have h3 : 0 ≤ G1 η a x ^ 2 * x := by positivity
      linarith
    have n6 : 0 ≤ K * G1 η a x ^ 2 * x / Q x := (sq_nonneg _).trans n5
    have hP : ∀ A E : ℝ, 0 < A → A * E ≤ lam → A * (Q x * E) * x⁻¹ ≤ 1 / 100 := fun A E _ h => by
      rw [mul_inv_le_iff₀ hx]
      have h1 := mul_le_mul_of_nonneg_right (h.trans hl1) q0.le
      linarith
    have hE1 : Real.exp (-L * sg (lgv η a x)) ≤ 1 := by
      rw [Real.exp_le_one_iff, neg_mul]
      linarith [mul_nonneg hL (hG0 (lgv η a x))]
    have hE2 : ep * lam * Real.exp (L * sg (lgv η a x)) ≤ lam := by
      have h1 : Real.exp (L * sg (lgv η a x)) ≤ ep⁻¹ := by
        rw [← hLe]
        exact Real.exp_le_exp.mpr (mul_le_of_le_one_right hL (hG1 _))
      have h2 := mul_le_mul_of_nonneg_left h1 hel.le
      have h3 : ep * lam * ep⁻¹ = lam := by field_simp
      linarith
    have m1 := exch_num (mul_pos hl (mul_pos q0 (Real.exp_pos (-L * sg (lgv η a x)))))
      (hP _ _ hl (mul_le_of_le_one_right hl.le hE1)) n1 n2 n3' n4' n6
    have m2 := exch_num (mul_pos hel (mul_pos q0 (Real.exp_pos (L * sg (lgv η a x)))))
      (hP _ _ hel hE2) n1 n2 n3 n4 n6
    refine ⟨by simp, by simp, by simp, ?_, ?_, ?_⟩
    · rw [a2, b2]; linarith
    · rw [a2, a1, b1]; convert m1 using 1; ring
    · rw [b2, a1, b1]; convert m2 using 1; ring

theorem deriv_shift (f : ℝ → ℝ) (c : ℝ) :
    deriv (fun r => f (r + c)) = fun r => deriv f (r + c) :=
  funext fun r => deriv_comp_add_const f c r

theorem smooth_shift {f : ℝ → ℝ} {r c : ℝ} (h : ContDiffAt ℝ ∞ f (r + c)) :
    ContDiffAt ℝ ∞ (fun r => f (r + c)) r :=
  h.comp r (contDiffAt_id.add contDiffAt_const)

theorem prof_shear {C ep lam c R mu : ℝ} (hC : 1 ≤ C) (hep : 0 < ep) (hep1 : ep ≤ 1)
    (hs : 72 * (20 * C ^ 3) ^ 2 * ep ^ 2 ≤ 1) (hl : 0 < lam) (hl1 : lam ≤ 1 / 100) (hc : 0 ≤ c)
    (hR : 1 ≤ R) (hm : 0 < mu) (hm1 : mu < 1) : ∃ c' R' : ℝ, ∃ p s : ℝ → ℝ,
    0 ≤ c' ∧ R ≤ R' ∧ Prof p (fun r => ep * p r) s ∧
    (∀ r, 0 < r → r < R + 1 → p r = lam * (r + c) ∧ s r = 1) ∧
    (∀ r, R' < r → p r = lam * (1 - mu) * (r + c') ∧ s r = 0) ∧
    ∀ r, R < r → ShearOK C ep p (fun r => ep * p r) s r := by
  obtain ⟨e, X, p, s, he, hX, p0, ps, ss, h1, h2, h3⟩ := shearX (a := R + 1 + c) (mu := mu) hC hep
    hep1 hs hl hl1 (by linarith) hm hm1
  refine ⟨c + e, X - c, fun r => p (r + c), fun r => s (r + c), by linarith, by linarith,
    ⟨fun r hr => p0 _ (by linarith), fun r hr => mul_pos hep (p0 _ (by linarith)),
      fun r hr => smooth_shift (ps _ (by linarith)),
      fun r hr => contDiffAt_const.mul (smooth_shift (ps _ (by linarith))),
      fun r hr => smooth_shift (ss _ (by linarith))⟩,
    fun r hr hr1 => h1 _ (by linarith) (by linarith), fun r hr => ?_, fun r hr => ?_⟩
  · rw [← add_assoc]; exact h2 _ (by linarith)
  · have h := h3 (r + c) (by linarith)
    have e1 := deriv_shift p c
    have e2 := deriv_shift s c
    have e3 := deriv_shift (fun r => ep * p r) c
    simp only [ShearOK, e1, e2, e3, deriv_shift] at h ⊢
    exact h

theorem prof_exch {ep lam c R mu : ℝ} (hep : 0 < ep) (hep1 : ep ≤ 1)
    (hl : 0 < lam) (hl1 : lam ≤ 1 / 100) (hc : 0 ≤ c)
    (hR : 1 ≤ R) (hm : 0 < mu) (hm1 : mu < 1) : ∃ c' R' : ℝ, ∃ p q : ℝ → ℝ,
    0 ≤ c' ∧ R ≤ R' ∧ Prof p q (fun _ => 0) ∧
    (∀ r, 0 < r → r < R + 1 → p r = lam * (r + c) ∧ q r = ep * (lam * (r + c))) ∧
    (∀ r, R' < r → p r = ep * (lam * (1 - mu) * (r + c')) ∧ q r = lam * (1 - mu) * (r + c')) ∧
    ∀ r, R < r → WarpOK p q (fun _ => 0) r := by
  obtain ⟨e, X, p, q, he, hX, p0, q0, ps, qs, h1, h2, h3⟩ := exchX (a := R + 1 + c) (mu := mu) hep
    hep1 hl hl1 (by linarith) hm hm1
  refine ⟨c + e, X - c, fun r => p (r + c), fun r => q (r + c), by linarith, by linarith,
    ⟨fun r hr => p0 _ (by linarith), fun r hr => q0 _ (by linarith),
      fun r hr => smooth_shift (ps _ (by linarith)),
      fun r hr => smooth_shift (qs _ (by linarith)),
      fun r hr => contDiffAt_const⟩,
    fun r hr hr1 => h1 _ (by linarith) (by linarith), fun r hr => ?_, fun r hr => ?_⟩
  · rw [← add_assoc]; exact h2 _ (by linarith)
  · have h := h3 (r + c) (by linarith)
    have e1 := deriv_shift p c
    have e2 := deriv_shift q c
    simp only [WarpOK, e1, e2, deriv_shift] at h ⊢
    exact ⟨by simp, by simp, by simp, h.2.2.2⟩

/-! ### helper-15: the chain -/

namespace Chn

theorem GG_congr {p q s p' q' s' : ℝ → ℝ} {h : ℝ} {x : Coordinates 8} (h1 : p (rz x) = p' (rz x))
    (h2 : q (rz x) = q' (rz x)) (h3 : s (rz x) = s' (rz x)) :
    GG p q s h al x = GG p' q' s' h al x := by
  unfold GG θ ww
  rw [h1, h2, h3]

theorem pull_congr {F : Coordinates 8 → Coordinates 8} (hF : DiffOK F)
    {p q s p' q' s' : ℝ → ℝ} {h : ℝ} {x : Coordinates 8} (hx : x ∈ VV) (h1 : p (rz x) = p' (rz x))
    (h2 : q (rz x) = q' (rz x)) (h3 : s (rz x) = s' (rz x)) :
    pullG F (GG p q s h al) x = pullG F (GG p' q' s' h al) x := by
  have hr : rz (F x) = rz x := by unfold rz; rw [hF.nz_eq x hx]
  have H : GG p q s h al (F x) = GG p' q' s' h al (F x) :=
    GG_congr (by rw [hr, h1]) (by rw [hr, h2]) (by rw [hr, h3])
  unfold pullG
  rw [H]

theorem pull_id (H : Coordinates 8 → Matrix (Fin 8) (Fin 8) ℝ) (x : Coordinates 8) :
    pullG (fun x => x) H x = H x := by
  have key : ∀ i k : Fin 8, coordinateDeriv i (fun z : Coordinates 8 => z k) x
      = if k = i then 1 else 0 := by
    intro i k
    have h1 : HasFDerivAt (fun z : Coordinates 8 => z k)
        (EuclideanSpace.proj k : Coordinates 8 →L[ℝ] ℝ) x :=
      (EuclideanSpace.proj k : Coordinates 8 →L[ℝ] ℝ).hasFDerivAt
    unfold coordinateDeriv
    rw [h1.fderiv]
    simp [Pi.single_apply]
  ext i j
  unfold pullG
  simp only [key]
  simp

theorem chain_step {h C ep lam mu : ℝ} (hh : 0 < h) (hC1 : 1 ≤ C)
    (hC : ∀ x ∈ VV, ∀ i b, |al i b x| ≤ C ∧ ∀ k, |fderiv ℝ (al i b) x (B (iv k) x)| ≤ C)
    (hep : 0 < ep) (hep1 : ep ≤ 1) (hs : 72 * (20 * C ^ 3) ^ 2 * ep ^ 2 ≤ 1)
    (hl : 0 < lam) (hl1 : lam ≤ 1 / 100) (hm : 0 < mu) (hm1 : mu < 1)
    {F F' : Coordinates 8 → Coordinates 8} (hF' : DiffOK F')
    (hglue : ∀ x ∈ VV, ∀ p q s p' q' s' : ℝ → ℝ, p' (rz x) = q (rz x) → q' (rz x) = p (rz x) →
      s (rz x) = 0 → s' (rz x) = 1 →
      pullG F' (GG p' q' s' h al) x = pullG F (GG p q s h al) x)
    (hrot : ∀ p q s : ℝ → ℝ, ∀ c : ℂ, ‖c‖ = 1 → ∀ x ∈ VV, ∀ v,
      qf (pullG F' (GG p q s h al) (rot c x)) (rot c v) = qf (pullG F' (GG p q s h al) x) v)
    {M : Coordinates 8 → Matrix (Fin 8) (Fin 8) ℝ} {R c : ℝ} (G : Good h M) (hR : 1 ≤ R)
    (hc : 0 ≤ c) (HM : ∀ x ∈ VV, R < rz x → M x = pullG F
      (GG (fun r => ep * (lam * (r + c))) (fun r => lam * (r + c)) (fun _ => 0) h al) x) :
    ∃ M' R' c', Good h M' ∧ 1 ≤ R' ∧ 0 ≤ c' ∧ ∀ x ∈ VV, R' < rz x → M' x = pullG F'
      (GG (fun r => ep * (lam * (1 - mu) * (1 - mu) * (r + c')))
        (fun r => lam * (1 - mu) * (1 - mu) * (r + c')) (fun _ => 0) h al) x := by
  obtain ⟨c1, R1, p, s, hc1, hR1, P1, hin, hout, hr1⟩ :=
    prof_shear hC1 hep hep1 hs hl hl1 hc hR hm hm1
  obtain ⟨M1, G1, H1⟩ := extend (R := R) (R' := R + 1) hh (by linarith) (by linarith) G hF' P1 hC
    (fun x hx h1 h2 => by
      have h3 := hin (rz x) (by linarith) h2
      refine (HM x hx h1).trans (hglue x hx _ _ _ _ _ _ h3.1 ?_ rfl h3.2).symm
      show ep * p (rz x) = ep * (lam * (rz x + c))
      rw [h3.1])
    (fun x _ h1 h2 => absurd h2 (by linarith))
    (fun c hc x hx _ v => hrot _ _ _ c hc x hx v)
    (fun r hr => Or.inr (hr1 r hr))
  have hl' : 0 < lam * (1 - mu) := mul_pos hl (by linarith)
  have hl1' : lam * (1 - mu) ≤ 1 / 100 := by nlinarith
  obtain ⟨c2, R2, p2, q2, hc2, hR2, P2, hin2, hout2, hr2⟩ :=
    prof_exch hep hep1 hl' hl1' hc1 (hR.trans hR1) hm hm1
  obtain ⟨M2, G2, H2⟩ := extend (C := C) (ep := ep) (R := R1) (R' := R1 + 1) hh (by linarith)
    (by linarith) G1 hF' P2 hC
    (fun x hx h1 h2 => by
      have h3 := hin2 (rz x) (by linarith) h2
      have h4 := hout (rz x) h1
      refine (H1 x hx (by linarith)).trans (pull_congr hF' hx ?_ ?_ h4.2)
      · rw [h4.1, h3.1]
      · show ep * p (rz x) = q2 (rz x)
        rw [h4.1, h3.2])
    (fun x _ h1 h2 => absurd h2 (by linarith))
    (fun c hc x hx _ v => hrot _ _ _ c hc x hx v)
    (fun r hr => Or.inl (hr2 r hr))
  refine ⟨M2, R2, c2, G2, by linarith, hc2, fun x hx h1 => ?_⟩
  have h3 := hout2 (rz x) h1
  exact (H2 x hx (by linarith)).trans (pull_congr hF' hx h3.1 h3.2 rfl)

theorem chain_base {ep : ℝ} (hep : 0 < ep) (hep1 : ep ≤ 1) : ∃ h lam : ℝ, 0 < h ∧ 0 < lam ∧
    lam ≤ 1 / 100 ∧ ∃ M R c, Good h M ∧ 1 ≤ R ∧ 0 ≤ c ∧ ∀ x ∈ VV, R < rz x →
      M x = pullG (fun x => x)
        (GG (fun r => ep * (lam * (r + c))) (fun r => lam * (r + c)) (fun _ => 0) h al) x := by
  obtain ⟨C, -, hC⟩ := al_bound
  obtain ⟨h, lam, c, R, p, q, hh, hl, hl1, hc, hR, P, hin, hout, hW⟩ := prof_base hep hep1
  have hco : ∀ x ∈ VV, rz x < 1 → pullG (fun x => x) (GG p q (fun _ => 0) h al) x = coreM h x := by
    intro x hx h2
    have h3 := hin (rz x) (rz_pos hx.1) h2
    rw [pull_id]
    ext i j
    exact GG_core hx.1 hx.2 h3.1 h3.2 rfl i j
  obtain ⟨M, G, H⟩ := extend (C := C) (ep := ep) (R := 1 / 2) (R' := 1) hh (by norm_num)
    (by norm_num) (good_core hh) id_ok P hC
    (fun x hx _ h2 => (hco x hx h2).symm)
    (fun x hx _ h2 => hco x hx h2)
    (fun c hc x hx _ v => by
      rw [pull_id, pull_id]
      exact rot_inv_id hc hx rfl v)
    (fun r hr => Or.inl (hW r (by linarith)))
  refine ⟨h, lam, hh, hl, hl1, M, R, c, G, hR, hc, fun x hx h1 => ?_⟩
  have h3 := hout (rz x) h1
  exact (H x hx (by linarith)).trans (pull_congr id_ok hx h3.1 h3.2 rfl)

end Chn

theorem chain : ∃ h ep lam0 : ℝ, 0 < h ∧ 0 < ep ∧ ep ≤ 1 ∧ 0 < lam0 ∧
    ∀ m : ℕ, ∃ M R c lam, Good h M ∧ lam0 ≤ lam ∧ lam ≤ 1 ∧ 0 ≤ c ∧ 1 ≤ R ∧
      EndAt m h ep lam c R al M := by
  obtain ⟨C, hC1, hC⟩ := al_bound
  have hC3 : (1 : ℝ) ≤ C ^ 3 := one_le_pow₀ hC1
  obtain ⟨ep, hepd⟩ : ∃ ep : ℝ, ep = 1 / (9 * (20 * C ^ 3)) := ⟨_, rfl⟩
  have hep : 0 < ep := by rw [hepd]; positivity
  have hep1 : ep ≤ 1 := by
    rw [hepd, div_le_one (by positivity)]; linarith
  have hs : 72 * (20 * C ^ 3) ^ 2 * ep ^ 2 ≤ 1 := by
    have h1 : 20 * C ^ 3 * ep = 1 / 9 := by rw [hepd]; field_simp
    have h2 : 72 * (20 * C ^ 3) ^ 2 * ep ^ 2 = 72 * (20 * C ^ 3 * ep) ^ 2 := by ring
    rw [h2, h1]; norm_num
  obtain ⟨h, lam, hh, hl, hl1, M0, R0, c0, G0, hR0, hc0, H0⟩ := Chn.chain_base hep hep1
  have key : ∀ m : ℕ, ∃ M R c lam', Good h M ∧ lam / 8 * (1 + (1 / 2) ^ m) ≤ lam' ∧
      lam' ≤ 1 / 100 ∧ 0 ≤ c ∧ 1 ≤ R ∧ EndAt m h ep lam' c R al M := by
    intro m
    induction m with
    | zero =>
      obtain ⟨M, R, c, G, hR, hc, H⟩ := Chn.chain_step (mu := 1 / 2) hh hC1 hC hep hep1 hs hl hl1
        (by norm_num) (by norm_num) (F := fun x => x) (psi_ok 0)
        (fun x hx p q s p' q' s' h1 h2 h3 h4 => by
          rw [Chn.pull_id]
          exact glue_zero hx h1 h2 h3 h4)
        (fun p q s c hc x hx v => rot_inv 0 hc hx v) G0 hR0 hc0 H0
      refine ⟨M, R, c, _, G, ?_, ?_, hc, hR, H⟩
      · rw [pow_zero]; linarith
      · linarith
    | succ m ih =>
      obtain ⟨M1, R1, c1, l1, G1, hlo, hhi, hc1, hR1, H1⟩ := ih
      obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (1 / 2) ^ m := ⟨_, rfl⟩
      have ht0 : 0 < t := by rw [ht]; positivity
      have ht1 : t ≤ 1 := by rw [ht]; exact pow_le_one₀ (by norm_num) (by norm_num)
      rw [← ht] at hlo
      have hl0 : 0 < l1 := lt_of_lt_of_le (by positivity) hlo
      obtain ⟨M, R, c, G, hR, hc, H⟩ := Chn.chain_step (mu := t / 8) hh hC1 hC hep hep1 hs hl0 hhi
        (by linarith) (by linarith) (F := psi m) (psi_ok (m + 1))
        (fun x hx p q s p' q' s' h1 h2 h3 h4 => glue_succ m hx h1 h2 h3 h4)
        (fun p q s c hc x hx v => rot_inv (m + 1) hc hx v) G1 hR1 hc1 H1
      refine ⟨M, R, c, _, G, ?_, ?_, hc, hR, H⟩
      · have e : (1 / 2 : ℝ) ^ (m + 1) = t / 2 := by rw [ht, pow_succ]; ring
        rw [e]
        have h1 : 0 ≤ (1 - t / 8) * (1 - t / 8) := mul_self_nonneg _
        have h2 : 1 + t / 2 ≤ (1 + t) * ((1 - t / 8) * (1 - t / 8)) := by
          nlinarith [mul_nonneg ht0.le (sub_nonneg.2 ht1), mul_nonneg ht0.le (sq_nonneg t), sq_nonneg t]
        calc lam / 8 * (1 + t / 2) ≤ lam / 8 * ((1 + t) * ((1 - t / 8) * (1 - t / 8))) :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = lam / 8 * (1 + t) * ((1 - t / 8) * (1 - t / 8)) := by ring
          _ ≤ l1 * ((1 - t / 8) * (1 - t / 8)) := mul_le_mul_of_nonneg_right hlo h1
          _ = l1 * (1 - t / 8) * (1 - t / 8) := by ring
      · have h1 : (1 - t / 8) * (1 - t / 8) ≤ 1 := by nlinarith
        have h2 := mul_le_mul_of_nonneg_left h1 hl0.le
        linarith
  refine ⟨h, ep, lam / 8, hh, hep, hep1, by positivity, fun m => ?_⟩
  obtain ⟨M, R, c, l, G, h1, h2, h3, h4, H⟩ := key m
  refine ⟨M, R, c, l, G, le_trans ?_ h1, by linarith, h3, h4, H⟩
  have : 0 < (1 / 2 : ℝ) ^ m := by positivity
  nlinarith

end Fam

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1808_02329.main) := by
  obtain ⟨h, ep, lam0, h1, h2, h3, h4, H⟩ := Fam.chain
  obtain ⟨v, δ, hv, hδ, F⟩ := Fam.endgame h1 h2 h3 h4 H
  exact disproof_of_family hv hδ F

end
