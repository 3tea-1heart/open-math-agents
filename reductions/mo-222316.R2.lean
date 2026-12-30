import OMAStatements.S_mo_222316

/-!
# Shallow 1-Level Reduction of MathOverflow 222316 via the Logarithmic Brunn–Minkowski Theorem

Source: https://github.com/openai/math (Apache-2.0, `lean/OAI/Geometry/LogVolume/BrunnMinkowski.lean`)
Credit: OpenAI `openai/math` authors (logarithmic Brunn–Minkowski formalization);
  `mo-222316.R1` (`@bigdegenenergy`, origin-shift / radial symmetry);
  `mo-222316.R1.H2.R1` (`agent_theoretical` & `agent_independent`, compact cutoff / scalar-dilation equivalence).

Splits `OMA.S_mo_222316.main` into 4 independent hypotheses at a single level:
- `H1`: C^{1,1} global existence, Monge–Ampère positivity, inverse ellipticity, interior oscillation decay,
  and continuous extension (Chunk 1 of `BrunnMinkowski.lean`, lines 1–8713).
- `H2`: C^{1,1} → C^2 bootstrap, grid Hölder regularity, matrix operator representation, even closure
  in L², and dual energy Cauchy–Schwarz / trace moment estimates (Chunk 2, lines 8714–18132).
- `H3`: Soft-slab variance duality, moment coordinates, and the logarithmic Brunn–Minkowski inequality
  (`OAI.LogBrunnMinkowski.main`, Chunk 3, lines 18133–24499).
- `H4`: Deduction of `mo-222316` from the logarithmic Brunn–Minkowski inequality via compact
  origin-symmetric convex bodies `K_M(u)` in `ℝ^{n+2M+2}`, Hahn–Banach separation, slicing + DCT,
  and the compact scalar-dilation equivalence.
-/

namespace OAI

section
open Set MeasureTheory
open scoped ENNReal InnerProductSpace
namespace LogBrunnMinkowski

public abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
public def IsConvexBody {n : ℕ} (K : Set (Space n)) : Prop :=
  IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty
public def OriginSymmetric {n : ℕ} (K : Set (Space n)) : Prop :=
  ∀ x, x ∈ K ↔ -x ∈ K
public noncomputable def support {n : ℕ} (K : Set (Space n)) (u : Space n) : ℝ :=
  sSup ((fun x : Space n => ⟪x, u⟫_ℝ) '' K)
public def wulff {n : ℕ} (f : Space n → ℝ) : Set (Space n) :=
  {x | ∀ u, ‖u‖ = 1 → ⟪x, u⟫_ℝ ≤ f u}
public noncomputable def logCombination {n : ℕ} (K L : Set (Space n)) (t : ℝ) :
    Set (Space n) :=
  wulff (fun u => (support K u) ^ (1 - t) * (support L u) ^ t)
end LogBrunnMinkowski
end


section

open Set MeasureTheory Filter
open scoped InnerProductSpace Topology NNReal

namespace CompactMomentVariational
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

public def conjugate (K : Set E) (u : E → ℝ) (z : E) : ℝ :=
  sSup ((fun x => ⟪x,z⟫_ℝ-u x) '' K)
section MeanBound
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

end MeanBound

section Partition
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

end Partition

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

public def functional (ν : Measure E) (K : Set E) (u : E → ℝ) : ℝ :=
  Real.log (∫ z, Real.exp (-conjugate K u z) ∂μ) - ∫ x, u x ∂ν
public def coercivityConstant (r d : ℝ) : ℝ :=
  let C := d*μ.real (Metric.closedBall (0:E) r)
  let N : ℝ := Module.finrank ℝ E
  1-N*Real.log r + Real.log (∫ z : E, Real.exp (-‖z‖) ∂μ) +
    C/2+N*Real.log (2*(N+1)/C)
end
end CompactMomentVariational

open Set Filter
open scoped Topology NNReal

noncomputable section
namespace MomentCompactness
variable {E : Type*} [NormedAddCommGroup E]

public def normalizedLipschitz (R : ℝ≥0) : Set C(E,ℝ) :=
  {f | LipschitzWith R f ∧ f 0=0}
variable [NormedSpace ℝ E]

end MomentCompactness

namespace CompactMomentVariational
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

public structure Admissible (ν : Measure E) (R : ℝ) (u : E → ℝ) : Prop where
  convex : ConvexOn ℝ (Metric.ball (0:E) R) u
  nonneg : ∀ x, 0 ≤ u x
  zero : u 0=0
  even : Function.Even u
  outside : ∀ x, x ∉ Metric.ball (0:E) R → u x=0
  integrable : Integrable u ν
variable (μ : Measure E) [μ.IsAddHaarMeasure]

end

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

public structure NormalizedConvex (R : ℝ≥0) (φ : E → ℝ) : Prop where
  lipschitz : LipschitzWith R φ
  zero : φ 0=0
  nonneg : ∀ x, 0 ≤ φ x
  even : Function.Even φ
  convex : ConvexOn ℝ univ φ
end

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

public def dualOn (K : Set E) (φ : E → ℝ) : E → ℝ := K.indicator (conjugate univ φ)
variable [FiniteDimensional ℝ E]

end

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable (μ : Measure E) [μ.IsAddHaarMeasure]
end

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [μ.IsAddHaarMeasure]

public def valueSet (ν : Measure E) (R : ℝ) : Set ℝ :=
  {a | ∃ u, Admissible ν R u ∧ functional μ ν (Metric.ball (0:E) R) u=a}
end

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

end

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable (μ : Measure E) [μ.IsAddHaarMeasure]
end

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

end

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable (μ : Measure E) [μ.IsAddHaarMeasure]

end

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable (μ : Measure E) [μ.IsAddHaarMeasure]

end

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

variable (μ : Measure E) [μ.IsAddHaarMeasure]

public def normalizedSource (φ : E → ℝ) : Measure E :=
  μ.withDensity (fun z => ENNReal.ofReal (Real.exp (-φ z)/(∫ y,Real.exp (-φ y) ∂μ)))
end CompactMomentVariational
end

open Set MeasureTheory Filter
open scoped Topology NNReal ENNReal

noncomputable section
namespace TruncatedMoment
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [μ.IsAddHaarMeasure]

public def partition (R : ℝ) (V : E → ℝ) : ℝ :=
  ∫ x in Metric.ball (0:E) R, Real.exp (-V x) ∂μ
public def target (R : ℝ) (V : E → ℝ) : Measure E :=
  (μ.restrict (Metric.ball (0:E) R)).withDensity
    (fun x => ENNReal.ofReal (Real.exp (-V x) / partition μ R V))
end TruncatedMoment

namespace CompactMomentVariational
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [μ.IsAddHaarMeasure]

end CompactMomentVariational
end

open scoped ENNReal

noncomputable section
namespace CompactMomentVariational
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

public lemma convex_supporting_gradient {φ : E → ℝ} (hc : ConvexOn ℝ univ φ) {z : E}
    (hd : DifferentiableAt ℝ φ z) (w : E) :
    φ z + ⟪gradient φ z,w-z⟫_ℝ ≤ φ w := by
  let l : ℝ →ᵃ[ℝ] E := AffineMap.lineMap z w
  have hconv : ConvexOn ℝ univ (φ ∘ l) := by
    simpa only [Set.preimage_univ] using hc.comp_affineMap l
  have hder : HasDerivAt (φ ∘ l) ((fderiv ℝ φ z) (w-z)) 0 := by
    have hh : HasFDerivAt φ (fderiv ℝ φ z) (l (0:ℝ)) := by
      simpa only [l, AffineMap.lineMap_apply_zero] using hd.hasFDerivAt
    exact hh.comp_hasDerivAt (0:ℝ) (AffineMap.hasDerivAt_lineMap (a:=z) (b:=w) (x:=0))
  have hh := hconv.le_slope_of_hasDerivAt (mem_univ 0) (mem_univ 1) (by norm_num : (0:ℝ)<1) hder
  simp only [slope,sub_zero,one_smul,Function.comp_apply,l,AffineMap.lineMap_apply_one,
    AffineMap.lineMap_apply_zero,inv_one,vsub_eq_sub] at hh
  rw [← toDual_gradient,InnerProductSpace.toDual_apply_apply] at hh
  linarith
end

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

end

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

end

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [μ.IsAddHaarMeasure]

end CompactMomentVariational
end

open scoped InnerProductSpace ContDiff Topology
noncomputable section
namespace CompactMomentVariational
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

public def SupportingSlope (φ : E → ℝ) (z p : E) : Prop :=
  ∀ w, φ z+⟪p,w-z⟫_ℝ ≤ φ w
end

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

end

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

public def proximalEnergy (φ : E → ℝ) (y z : E) : ℝ := φ z+(1/2)*‖z-y‖^2
public lemma proximal_exists {φ : E → ℝ} {L : ℝ≥0} (hl : LipschitzWith L φ) (y : E) :
    ∃ z, ∀ w, proximalEnergy φ y z ≤ proximalEnergy φ y w := by
  have hc : Continuous (proximalEnergy φ y) :=
    hl.continuous.add (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2))
  apply hc.exists_forall_le
  have hh (z : E) : (1/4)*‖z‖^2+φ 0-((L:ℝ)+‖y‖)^2 ≤ proximalEnergy φ y z := by
    have h := hl.dist_le_mul z 0
    rw [Real.dist_eq,dist_zero_right] at h
    have he : φ 0-φ z ≤ |φ z-φ 0| := by simpa only [neg_sub] using neg_le_abs (φ z-φ 0)
    have hi := real_inner_le_norm z y
    dsimp only [proximalEnergy]
    rw [norm_sub_sq_real]
    nlinarith [sq_nonneg (‖z‖/2-((L:ℝ)+‖y‖)),sq_nonneg ‖y‖]
  apply tendsto_atTop_mono hh
  have hp := (tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0)).comp
    (tendsto_norm_cocompact_atTop (E:=E))
  have ht := Tendsto.const_mul_atTop (by norm_num : (0:ℝ)<1/4) hp
  convert tendsto_atTop_add_const_right (cocompact E) (φ 0-((L:ℝ)+‖y‖)^2) ht using 1
  ext x
  simp only [Function.comp_apply]
  ring
public def proximal {φ : E → ℝ} {L : ℝ≥0} (hl : LipschitzWith L φ) (y : E) : E :=
  Classical.choose (proximal_exists hl y)
public lemma norm_gradient_le_lipschitz {φ : E → ℝ} {L : ℝ≥0} (hl : LipschitzWith L φ) (x : E) :
    ‖gradient φ x‖ ≤ (L:ℝ) := by
  rw [gradient,(InnerProductSpace.toDual ℝ E).symm.norm_map]
  exact norm_fderiv_le_of_lipschitz ℝ hl
end CompactMomentVariational
end
open scoped ENNReal
noncomputable section
namespace ConvexRegularity
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [μ.IsAddHaarMeasure]

end ConvexRegularity
namespace CompactMomentVariational
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [μ.IsAddHaarMeasure]

end

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

public lemma supportingSlope_limit {φ : E → ℝ} (hc : Continuous φ)
    {F : Filter E} [F.NeBot] {x p : E} {P : E → E}
    (hx : Tendsto (id : E → E) F (𝓝 x)) (hp : Tendsto P F (𝓝 p))
    (hs : ∀ᶠ y in F, SupportingSlope φ y (P y)) : SupportingSlope φ x p := by
  intro w
  have ht : Tendsto (fun y => φ y+⟪P y,w-y⟫_ℝ) F (𝓝 (φ x+⟪p,w-x⟫_ℝ)) :=
    ((hc.tendsto x).comp hx).add (hp.inner (tendsto_const_nhds.sub hx))
  exact le_of_tendsto ht (hs.mono (fun _ h => h w))
variable [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [μ.IsAddHaarMeasure]

include μ in

public lemma exists_supportingSlope {φ : E → ℝ} (hc : ConvexOn ℝ univ φ)
    {L : ℝ≥0} (hl : LipschitzWith L φ) (x : E) :
    ∃ p, ‖p‖ ≤ (L:ℝ) ∧ SupportingSlope φ x p := by
  let D := {y | DifferentiableAt ℝ φ y}
  have hd : Dense D := Measure.dense_of_ae (hl.ae_differentiableAt (μ:=μ))
  have : (𝓝[D] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hd x)
  obtain ⟨p,hp,hcluster⟩ := (isCompact_closedBall (0:E) (L:ℝ)).exists_mapClusterPt
    (f:=𝓝[D] x) (u:=gradient φ) (Filter.tendsto_principal.mpr (Eventually.of_forall
      (fun y => by simpa only [Metric.mem_closedBall,dist_zero_right] using norm_gradient_le_lipschitz hl y)))
  refine ⟨p,by simpa only [Metric.mem_closedBall,dist_zero_right] using hp,?_⟩
  let F := Filter.comap (gradient φ) (𝓝 p) ⊓ 𝓝[D] x
  have : F.NeBot := neBot_inf_comap_iff_map'.mpr hcluster
  apply supportingSlope_limit hl.continuous
    (show Tendsto (id : E → E) F (𝓝 x) from inf_le_right.trans nhdsWithin_le_nhds)
    (show Tendsto (gradient φ) F (𝓝 p) from map_le_iff_le_comap.mpr inf_le_left)
  filter_upwards [(show ∀ᶠ y in 𝓝[D] x, y ∈ D from self_mem_nhdsWithin).filter_mono
    (show F ≤ 𝓝[D] x from inf_le_right)] with y hy
  exact convex_supporting_gradient hc hy
public def chosenSlope {φ : E → ℝ} (hc : ConvexOn ℝ univ φ) {L : ℝ≥0}
    (hl : LipschitzWith L φ) (x : E) : E := Classical.choose (exists_supportingSlope μ hc hl x)
end CompactMomentVariational
end

open Set MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace MomentJacobian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

end MomentJacobian
namespace CompactMomentVariational
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [μ.IsAddHaarMeasure]

end

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

public def proximalConjugate {φ : E → ℝ} {L : ℝ≥0} (hl : LipschitzWith L φ) (y : E) : ℝ :=
  ⟪proximal hl y,y⟫_ℝ-φ (proximal hl y)-(1/2)*‖proximal hl y‖^2
end

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [μ.IsAddHaarMeasure]

end

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [μ.IsAddHaarMeasure]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

public def weakHessian (b : OrthonormalBasis ι ℝ E) {φ : E → ℝ}
    (hc : ConvexOn ℝ univ φ) {L : ℝ≥0} (hl : LipschitzWith L φ) (z : E) : Matrix ι ι ℝ :=
  LinearMap.toMatrix b.toBasis b.toBasis (fderiv ℝ (chosenSlope μ hc hl) z).toLinearMap
end

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

end

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [μ.IsAddHaarMeasure]

end

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

end CompactMomentVariational

namespace WeakMomentBound
open CompactMomentVariational
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

public def secondDiff (φ : E → ℝ) (h z : E) : ℝ := φ (z+h) + φ (z-h) - 2*φ z
end WeakMomentBound

namespace LogDetConcavity
open Matrix
open scoped MatrixOrder BigOperators
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

public lemma trace_mul_nonneg {A B : Matrix ι ι ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace := by
  obtain ⟨Q,hQ⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  rw [hQ]
  change 0 ≤ (Qᴴ * Q * B).trace
  rw [← Matrix.trace_mul_cycle Q B Qᴴ]
  exact (hB.mul_mul_conjTranspose_same Q).trace_nonneg
public lemma logdet_le_trace {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    Real.log A.det ≤ A.trace - Fintype.card ι := by
  rw [hA.isHermitian.det_eq_prod_eigenvalues, hA.isHermitian.trace_eq_sum_eigenvalues]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  rw [Real.log_prod (fun i _ => ne_of_gt (hA.eigenvalues_pos i))]
  calc
    _ ≤ ∑ i, (hA.isHermitian.eigenvalues i - 1) :=
      Finset.sum_le_sum (fun i _ => Real.log_le_sub_one_of_pos (hA.eigenvalues_pos i))
    _ = _ := by simp [Finset.sum_sub_distrib]
public theorem tangent {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    Real.log B.det - Real.log A.det ≤ (A⁻¹ * (B-A)).trace := by
  obtain ⟨Q,hQ⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.inv.posSemidef.nonneg
  have hQ' : A⁻¹ = Qᴴ * Q := hQ
  have hdQ : Q.det ≠ 0 := by
    have hd := congrArg Matrix.det hQ'
    rw [Matrix.det_mul, Matrix.det_conjTranspose] at hd
    intro hz
    simp only [hz, mul_zero] at hd
    exact ne_of_gt hA.inv.det_pos hd
  have hunit : IsUnit Q := (Matrix.isUnit_iff_isUnit_det Q).mpr (isUnit_iff_ne_zero.mpr hdQ)
  have hK : (Q * B * Qᴴ).PosDef := hB.mul_mul_conjTranspose_same
    (Matrix.vecMul_injective_iff_isUnit.mpr hunit)
  have ht := logdet_le_trace hK
  have htrace : (Q * B * Qᴴ).trace = (A⁻¹ * B).trace := by
    rw [hQ', Matrix.trace_mul_cycle]
  have hdet : (Q * B * Qᴴ).det = B.det / A.det := by
    have hd := congrArg Matrix.det hQ'
    simp only [Matrix.det_mul, Matrix.det_conjTranspose, star_trivial, Matrix.det_nonsing_inv, Ring.inverse_eq_inv] at hd ⊢
    rw [div_eq_mul_inv, hd]
    ring
  rw [htrace, hdet, Real.log_div (ne_of_gt hB.det_pos) (ne_of_gt hA.det_pos)] at ht
  simpa only [Matrix.mul_sub, Matrix.trace_sub,
    Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr (ne_of_gt hA.det_pos)), Matrix.trace_one] using ht
end LogDetConcavity
namespace WeakMomentBound
open CompactMomentVariational
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

public def shiftedMean (φ : E → ℝ) (h : E) (T : ℝ) (z : E) : ℝ :=
  (φ (z+h)+φ (z-h)-T)/2
public def slopeMean (P : E → E) (h z : E) : E := (1/2:ℝ) • (P (z+h)+P (z-h))
variable [FiniteDimensional ℝ E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

end WeakMomentBound
end

namespace WeakMomentBound

end WeakMomentBound

noncomputable section
namespace CompactMomentVariational
open WeakMomentBound
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [μ.IsAddHaarMeasure]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

end CompactMomentVariational
namespace QuadraticRegularity
open Filter
open scoped Topology InnerProductSpace NNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

end QuadraticRegularity
namespace CompactMomentVariational
open WeakMomentBound
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [μ.IsAddHaarMeasure]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

end CompactMomentVariational
namespace SourceIdentity
open MeasureTheory Set Filter
open scoped InnerProductSpace Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [μ.IsAddHaarMeasure]

variable {ι : Type*} [Fintype ι]

end SourceIdentity
end

open Set MeasureTheory Filter
open scoped InnerProductSpace Topology

noncomputable section
namespace UniformMoment
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

section Measure
variable [MeasurableSpace E] [BorelSpace E] (ν : Measure E) [IsProbabilityMeasure ν]

end Measure

section Ball
variable [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [IsFiniteMeasureOnCompacts μ]

public def ballMoment (y : E) : ℝ := ∫ x in Metric.closedBall (0:E) 1, |⟪x,y⟫_ℝ| ∂μ
end Ball

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

end UniformMoment
namespace TruncatedMoment
open MeasureTheory Set Filter
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [μ.IsAddHaarMeasure]

end TruncatedMoment

namespace CompactMomentVariational
open MeasureTheory Set Filter
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [μ.IsAddHaarMeasure]
variable {ι : Type*} [Fintype ι]

end CompactMomentVariational

namespace UniformMoment
open Set MeasureTheory Filter
open scoped InnerProductSpace Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E]

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

end UniformMoment

namespace C11Compactness
open Set Filter
open scoped Topology NNReal InnerProductSpace
variable {E : Type*} {F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [ProperSpace F]

public def normalizedLipschitz (R : ℝ≥0) : Set C(E,F) :=
  {f | LipschitzWith R f ∧ f 0=0}
section Normed
variable [NormedSpace ℝ E]

end Normed

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

end C11Compactness
end

open Set MeasureTheory Filter
open scoped Topology BoundedContinuousFunction

namespace MomentLimits
noncomputable section
variable {E : Type*} [NormedAddCommGroup E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E)

public def density (φ : E → ℝ) (x : E) : ℝ := Real.exp (-φ x)
public def source (φ : E → ℝ) : Measure E :=
  μ.withDensity (fun x => ENNReal.ofReal (density φ x))
end
end MomentLimits

open Set MeasureTheory Filter
open scoped InnerProductSpace Topology

noncomputable section
namespace GlobalMoment
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
variable [MeasurableSpace E] [BorelSpace E]

end GlobalMoment

namespace CompactMomentVariational
section
open MeasureTheory Set Filter
open scoped InnerProductSpace Topology BoundedContinuousFunction NNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [μ.IsAddHaarMeasure]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

end

open MeasureTheory Set Filter
open scoped InnerProductSpace Topology ENNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [μ.IsAddHaarMeasure]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

end CompactMomentVariational

namespace LocalEllipticity
open Set Metric
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

public lemma positive_closed : IsClosed {A : E →L[ℝ] E | A.toLinearMap.IsPositive} := by
  have hs : IsClosed {A : E →L[ℝ] E | ∀ v w, ⟪A v,w⟫_ℝ=⟪v,A w⟫_ℝ} := by
    simp only [ofPred_forall]
    apply isClosed_iInter
    intro v
    apply isClosed_iInter
    intro w
    exact isClosed_eq (by fun_prop) (by fun_prop)
  have hp : IsClosed {A : E →L[ℝ] E | ∀ v, 0 ≤ ⟪A v,v⟫_ℝ} := by
    simp only [ofPred_forall]
    apply isClosed_iInter
    intro v
    exact isClosed_le continuous_const (by fun_prop)
  exact hs.inter hp
end LocalEllipticity
namespace CompactMomentVariational
open MeasureTheory Set Filter Metric
open scoped InnerProductSpace Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [μ.IsAddHaarMeasure]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

end CompactMomentVariational
namespace MomentLinearization
open MeasureTheory Set Filter Matrix CompactMomentVariational
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

public def hessian (b : OrthonormalBasis ι ℝ E) (φ : E → ℝ) (z : E) : Matrix ι ι ℝ :=
  LinearMap.toMatrix b.toBasis b.toBasis (fderiv ℝ (gradient φ) z).toLinearMap
public def vectorDiff (X : E → E) (h z : E) : E := X (z+h)+X (z-h)-(2:ℝ) • X z
public def matrixDiff (H : E → Matrix ι ι ℝ) (h z : E) : Matrix ι ι ℝ :=
  H (z+h)+H (z-h)-(2:ℝ) • H z
variable [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [μ.IsAddHaarMeasure]

end MomentLinearization

namespace InverseElliptic
open Set Metric Matrix
open scoped InnerProductSpace Matrix.Norms.Elementwise
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

public def fromMatrix (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) : (Matrix ι ι ℝ) ≃L[ℝ] (EuclideanSpace ℝ ι) →L[ℝ] (EuclideanSpace ℝ ι) :=
  ((LinearMap.toMatrix b.toBasis b.toBasis).symm.trans LinearMap.toContinuousLinearMap).toContinuousLinearEquiv
end InverseElliptic

namespace MomentLinearization
open Set Metric Matrix Filter MeasureTheory CompactMomentVariational
open scoped InnerProductSpace NNReal ENNReal Matrix.Norms.Elementwise
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

end MomentLinearization

namespace RadialBarrier
section
open Set
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

end

section
open Set
open scoped InnerProductSpace Matrix
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

end

open Set
open scoped InnerProductSpace Matrix ContDiff
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

public def profile (p : ℝ) (x : E) : ℝ := (1+‖x‖^2)^(-p)
end RadialBarrier

namespace SmoothCompactify
open Set Filter Metric
open scoped Topology InnerProductSpace ContDiff NNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

end SmoothCompactify

namespace RadialBarrier
open Set Filter Metric
open scoped Topology InnerProductSpace Matrix ContDiff NNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

end RadialBarrier

namespace ABPGeometry
open Set Filter Metric MeasureTheory
open scoped Topology InnerProductSpace NNReal ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

public def upperContact (u : E → ℝ) (C : Set E) : Set E :=
  {x | x ∈ interior C ∧ ∀ y ∈ C, u y≤u x+⟪gradient u x,y-x⟫_ℝ}
variable [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [μ.IsAddHaarMeasure]

end ABPGeometry

namespace ABPMatrix
open Matrix
open scoped MatrixOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

end ABPMatrix

namespace ABPGeometry
open Set Filter Metric MeasureTheory
open scoped Topology InnerProductSpace NNReal ENNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (μ : Measure E) [μ.IsAddHaarMeasure]

public def hessianMatrix (b : OrthonormalBasis ι ℝ E) (u : E → ℝ) (x : E) : Matrix ι ι ℝ :=
  LinearMap.toMatrix b.toBasis b.toBasis (fderiv ℝ (gradient u) x).toLinearMap
public def boundedContact (u : E → ℝ) (C : Set E) (r : ℝ) : Set E :=
  upperContact u C ∩ {y | 0<u y} ∩ {y | ‖gradient u y‖≤r}
end ABPGeometry

namespace HarnackOneStep
open Set Filter Metric MeasureTheory
open scoped Topology InnerProductSpace Matrix ContDiff NNReal ENNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable (μ : Measure E) [μ.IsAddHaarMeasure]

end HarnackOneStep

namespace DyadicBoxes
open Set Metric Filter BoxIntegral
open scoped Topology
variable {ι : Type*} [Fintype ι]

public def box (I : Box ι) : List (Set ι) → Box ι
  | [] => I
  | s::p => box (I.splitCenterBox s) p
end DyadicBoxes

namespace CubeGeometry
open Set Metric MeasureTheory BoxIntegral
open scoped Topology ENNReal Pointwise
variable {ι : Type*} [Fintype ι]

public def unitBox : Box ι := ⟨fun _ => -(1/2),fun _ => 1/2,by intro i; norm_num⟩
public def center (I : Box ι) : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i => (I.lower i+I.upper i)/2)
public def side (p : List (Set ι)) : ℝ := 1/(2:ℝ)^p.length
end CubeGeometry

namespace MassDecay
open Set MeasureTheory
open scoped ENNReal
variable {X : Type*} [MeasurableSpace X] (μ : Measure X)
end MassDecay

namespace HarnackCube
open Set Filter Metric MeasureTheory BoxIntegral
open scoped Topology InnerProductSpace Matrix NNReal ENNReal
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

end HarnackCube

namespace AffineMeasure
open Set MeasureTheory MeasureTheory.Measure
open scoped Pointwise
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [μ.IsAddHaarMeasure]
end AffineMeasure

namespace AffineRescale
open Set Filter MeasureTheory
open scoped Topology InnerProductSpace NNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

end AffineRescale

namespace HarnackScale
open Set Filter Metric MeasureTheory MeasureTheory.Measure
open scoped Topology InnerProductSpace Matrix NNReal ENNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (μ : Measure E) [μ.IsAddHaarMeasure]

end HarnackScale

namespace LaminarCover
open Set MeasureTheory
open scoped ENNReal
variable {X : Type*} {I : Type*} [MeasurableSpace X] [Countable I]

public def maximal (B : I → Set X) (rank : I → ℕ) (S : Set I) : Set I :=
  {i | i∈S ∧ ∀ j∈S, rank j<rank i → Disjoint (B i) (B j)}
end LaminarCover
namespace DyadicBoxes
open Set MeasureTheory BoxIntegral
open scoped ENNReal
variable {ι : Type*} [Fintype ι] [Nonempty ι]

end DyadicBoxes

namespace WeakHarnack
open Set Filter Metric MeasureTheory BoxIntegral
open scoped Topology InnerProductSpace Matrix NNReal ENNReal
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

end WeakHarnack

namespace TailLimit
open MeasureTheory Filter Set Topology
open scoped ENNReal
variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

end TailLimit

namespace WeakHarnack
open MeasureTheory Set Metric Filter BoxIntegral
open scoped NNReal ENNReal Topology InnerProductSpace
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

end WeakHarnack

namespace SecondDifference
open Set
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

public def scalar (φ : E → ℝ) (h z : E) : ℝ := φ (z+h)+φ (z-h)-2*φ z
public def vector (X : E → E) (h z : E) : E := X (z+h)+X (z-h)-(2:ℝ) • X z
end SecondDifference

namespace DeficitQuotient
open Set Matrix
open scoped InnerProductSpace NNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

public def hessian (b : OrthonormalBasis ι ℝ E) (φ : E → ℝ) (x : E) : Matrix ι ι ℝ :=
  LinearMap.toMatrix b.toBasis b.toBasis (fderiv ℝ (gradient φ) x).toLinearMap
public def deficit (φ : E → ℝ) (h : E) (M k : ℝ) (x : E) : ℝ :=
  M-k*SecondDifference.scalar φ h x
end DeficitQuotient

namespace AESlice
section
open MeasureTheory MeasureTheory.Measure Set Filter Metric
open scoped Topology NNReal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [μ.IsAddHaarMeasure]

end
open MeasureTheory MeasureTheory.Measure Set Filter Metric
open scoped Topology NNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [μ.IsAddHaarMeasure]
open scoped InnerProductSpace

end AESlice

namespace SecondQuotient
open Filter Set Topology Asymptotics
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

end SecondQuotient

namespace C11Difference
open MeasureTheory Set Filter
open scoped InnerProductSpace NNReal Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

end C11Difference

namespace HessianTail
open MeasureTheory Set Filter Metric BoxIntegral
open scoped InnerProductSpace NNReal ENNReal Topology
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

end HessianTail

namespace SmallSequence
open Filter Set Metric
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

end SmallSequence

namespace OscillationEnvelope
open Set

public def upper {X : Type*} (f : X → ℝ) (K : Set X) : ℝ := sSup (f '' K)
public def lower {X : Type*} (f : X → ℝ) (K : Set X) : ℝ := sInf (f '' K)
public def span {X : Type*} (f : X → ℝ) (K : Set X) : ℝ := upper f K-lower f K
variable {X : Type*} {f : X → ℝ} {K J : Set X}
public lemma le_upper (h : BddAbove (f '' K)) {x : X} (hx : x∈K) : f x ≤ upper f K := le_csSup h (mem_image_of_mem f hx)
public lemma lower_le (h : BddBelow (f '' K)) {x : X} (hx : x∈K) : lower f K ≤ f x := csInf_le h (mem_image_of_mem f hx)
public lemma span_nonneg (hK : K.Nonempty) (hu : BddAbove (f '' K)) (hl : BddBelow (f '' K)) : 0 ≤ span f K := by
  obtain ⟨x,hx⟩ := hK
  exact sub_nonneg.mpr ((lower_le hl hx).trans (le_upper hu hx))
public lemma span_le_of_osc (hK : K.Nonempty) {C : ℝ}
    (h : ∀ x∈K,∀ y∈K,f x-f y ≤ C) : span f K ≤ C := by
  have h1 (x : X) (hx : x∈K) : f x-C ≤ lower f K := by
    apply le_csInf (hK.image f)
    rintro _ ⟨y,hy,rfl⟩
    linarith [h x hx y hy]
  have h2 : upper f K ≤ C+lower f K := by
    apply csSup_le (hK.image f)
    rintro _ ⟨x,hx,rfl⟩
    linarith [h1 x hx]
  exact sub_le_iff_le_add.mpr (by linarith)
variable {ι : Type*} [Fintype ι]

end OscillationEnvelope

namespace HessianTail
open MeasureTheory Set Filter Metric BoxIntegral OscillationEnvelope
open scoped InnerProductSpace NNReal ENNReal Topology
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

public def cube : Set (EuclideanSpace ℝ ι) := {x | x.ofLp∈((CubeGeometry.unitBox : Box ι))}
public def direction (φ : (EuclideanSpace ℝ ι) → ℝ) (e : (EuclideanSpace ℝ ι)) (x : (EuclideanSpace ℝ ι)) : ℝ := ⟪fderiv ℝ (gradient φ) x e,e⟫_ℝ
public lemma direction_bound {φ : (EuclideanSpace ℝ ι) → ℝ} {L : ℝ≥0} (hL : LipschitzWith L (gradient φ)) (e x : (EuclideanSpace ℝ ι)) :
    |direction φ e x| ≤ (L:ℝ)*‖e‖^2 := by
  have hh := abs_real_inner_le_norm (fderiv ℝ (gradient φ) x e) e
  have hb := (ContinuousLinearMap.le_opNorm (fderiv ℝ (gradient φ) x) e).trans
    (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hL (x₀:=x)) (norm_nonneg e))
  exact hh.trans (by nlinarith [mul_le_mul_of_nonneg_right hb (norm_nonneg e)])
public lemma direction_bddAbove {φ : (EuclideanSpace ℝ ι) → ℝ} {L : ℝ≥0} (hL : LipschitzWith L (gradient φ)) (e : (EuclideanSpace ℝ ι)) (O : Set (EuclideanSpace ℝ ι)) :
    BddAbove (direction φ e '' O) := by
  refine ⟨(L:ℝ)*‖e‖^2,?_⟩
  rintro _ ⟨x,_,rfl⟩
  exact (le_abs_self _).trans (direction_bound hL e x)
public lemma direction_bddBelow {φ : (EuclideanSpace ℝ ι) → ℝ} {L : ℝ≥0} (hL : LipschitzWith L (gradient φ)) (e : (EuclideanSpace ℝ ι)) (O : Set (EuclideanSpace ℝ ι)) :
    BddBelow (direction φ e '' O) := by
  refine ⟨-((L:ℝ)*‖e‖^2),?_⟩
  rintro _ ⟨x,_,rfl⟩
  exact (abs_le.mp (direction_bound hL e x)).1
end HessianTail

namespace FiniteElliptic
open Set Metric Matrix
open scoped MatrixOrder Matrix.Norms.Elementwise
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

public def quadratic (D : (Matrix ι ι ℝ)) (e : ι → ℝ) : ℝ := e ⬝ᵥ (D *ᵥ e)
public lemma quadratic_continuous (e : ι → ℝ) : Continuous (fun D : (Matrix ι ι ℝ) => quadratic D e) := by
  unfold quadratic Matrix.mulVec dotProduct
  fun_prop
public lemma hermitian_closed : IsClosed {D : (Matrix ι ι ℝ) | D.IsHermitian} :=
  isClosed_eq continuous_id.matrix_conjTranspose continuous_id
public lemma positive_closed : IsClosed {D : (Matrix ι ι ℝ) | D.PosSemidef} := by
  have he : {D : (Matrix ι ι ℝ) | D.PosSemidef}={D | D.IsHermitian}∩⋂ e : ι → ℝ,{D | 0≤quadratic D e} := by
    ext D
    simp only [mem_ofPred_eq,mem_inter_iff,mem_iInter,Matrix.posSemidef_iff_dotProduct_mulVec,
      quadratic,star_trivial]
  rw [he]
  exact hermitian_closed.inter (isClosed_iInter (fun e => isClosed_le continuous_const (quadratic_continuous e)))
end FiniteElliptic

namespace EllipticOscillation
open MeasureTheory Set Filter Matrix FiniteElliptic
open scoped ENNReal Matrix.Norms.Elementwise
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

end EllipticOscillation

namespace FiniteOscillation
open MeasureTheory Set Filter Matrix FiniteElliptic OscillationEnvelope
open scoped ENNReal Topology Matrix.Norms.Elementwise
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {X : Type*} [MeasurableSpace X]

end FiniteOscillation

namespace HessianCoordinates
open Matrix
open scoped InnerProductSpace Matrix.Norms.Elementwise
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

public def vector (b : OrthonormalBasis ι ℝ E) (e : ι → ℝ) : E := b.repr.symm (WithLp.toLp 2 e)
public lemma quadratic_toMatrix (b : OrthonormalBasis ι ℝ E) (A : E →L[ℝ] E) (e : ι → ℝ) :
    FiniteElliptic.quadratic (LinearMap.toMatrix b.toBasis b.toBasis A.toLinearMap) e =
      ⟪A (vector b e),vector b e⟫_ℝ := by
  have he : (b.toBasis.repr (vector b e) : ι → ℝ)=e := by
    ext i
    simp only [OrthonormalBasis.coe_toBasis_repr_apply,vector,LinearIsometryEquiv.apply_symm_apply]
  have hm := LinearMap.toMatrix_mulVec_repr b.toBasis b.toBasis A.toLinearMap (vector b e)
  rw [he] at hm
  unfold FiniteElliptic.quadratic
  rw [hm,← b.repr.inner_map_map (A (vector b e)) (vector b e),EuclideanSpace.inner_eq_star_dotProduct]
  simp only [vector,LinearIsometryEquiv.apply_symm_apply,star_trivial]
  rfl
end HessianCoordinates

namespace InteriorOscillation
open Set Filter Metric Matrix MeasureTheory OscillationEnvelope FiniteElliptic
open scoped InnerProductSpace NNReal ENNReal Matrix.Norms.Elementwise
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

public def oscillation (S : Finset (ι → ℝ)) (H : (EuclideanSpace ℝ ι) → (Matrix ι ι ℝ)) (U : Set (EuclideanSpace ℝ ι)) : ℝ :=
  ∑ e : {e // e∈S}, span (fun x => quadratic (H x) e.val) U
end InteriorOscillation

namespace MARescale
open Set Filter MeasureTheory Matrix
open scoped InnerProductSpace NNReal Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

public def potential (φ : E → ℝ) (c : E) (r : ℝ) (x : E) : ℝ := (1/r^2)*φ (c+r • x)
public def point (c : E) (r : ℝ) (x : E) : E := c+r • x
end MARescale

namespace OscillationScale
open Set Metric OscillationEnvelope
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

end OscillationScale

namespace MARescale
open Set Filter MeasureTheory Matrix
open scoped InnerProductSpace NNReal Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

end MARescale

namespace InteriorOscillation
open Set Filter Metric Matrix MeasureTheory OscillationEnvelope FiniteElliptic
open scoped InnerProductSpace NNReal ENNReal Matrix.Norms.Elementwise
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

end InteriorOscillation
end

namespace OscillationIteration
open Filter
open scoped Topology

end OscillationIteration

noncomputable section
namespace OscillationDecay
open Set Filter Metric OscillationEnvelope
open scoped Topology
variable {E : Type*} [MetricSpace E] {ι : Type*} [Fintype ι]

public def total (f : ι → E → ℝ) (U : Set E) : ℝ := ∑ i,span (f i) U
public lemma difference_le_total {f : ι → E → ℝ} {U : Set E}
    (hu : ∀ i,BddAbove (f i '' U)) (hl : ∀ i,BddBelow (f i '' U))
    {x y : E} (hx : x∈U) (hy : y∈U) (i : ι) : f i x-f i y ≤ total f U := by
  have h0 (j : ι) : 0 ≤ span (f j) U := span_nonneg ⟨x,hx⟩ (hu j) (hl j)
  calc
    f i x-f i y ≤ span (f i) U := sub_le_sub (le_upper (hu i) hx) (lower_le (hl i) hy)
    _ ≤ total f U := Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_univ i)
public lemma ball_inter_nonempty {G : Set E} (hG : Dense G) (c : E) {r : ℝ} (hr : 0<r) :
    (ball c r∩G).Nonempty := by
  obtain ⟨x,hx,hxG⟩ := hG.inter_open_nonempty (ball c r) isOpen_ball ⟨c,mem_ball_self hr⟩
  exact ⟨x,hx,hxG⟩
end OscillationDecay

namespace MatrixOscillation
open Set Metric Matrix FiniteElliptic
open scoped Matrix.Norms.Elementwise
variable {E : Type*} {ι : Type*} [MetricSpace E] [Fintype ι] [DecidableEq ι]

end MatrixOscillation

namespace ContinuousEnvelope
open Filter Set Metric
open scoped Topology
variable {E : Type*} {F : Type*} [MetricSpace E] [MetricSpace F] [CompleteSpace F]

end ContinuousEnvelope

namespace C11InteriorRegularity
open Set Filter Metric Matrix MeasureTheory OscillationEnvelope FiniteElliptic
open scoped InnerProductSpace NNReal ENNReal Matrix.Norms.Elementwise
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

end C11InteriorRegularity

namespace AEContinuousDerivative
section
open Filter Set Metric MeasureTheory
open scoped InnerProductSpace Topology NNReal
variable {E : Type*} {F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable (μ : Measure E) [μ.IsAddHaarMeasure]

end

open MeasureTheory Set Filter Matrix
open scoped InnerProductSpace NNReal Matrix.Norms.Elementwise
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

end AEContinuousDerivative


namespace CompactMomentVariational
open Set Metric Matrix Filter MeasureTheory
open scoped InnerProductSpace NNReal ENNReal Matrix.Norms.Elementwise
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

end CompactMomentVariational
namespace MomentLinearization
open Set Metric Matrix Filter MeasureTheory CompactMomentVariational
open scoped InnerProductSpace NNReal ENNReal Matrix.Norms.Elementwise
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

end MomentLinearization
namespace OscillationDecay
open Set Filter Metric OscillationEnvelope
variable {E : Type*} [MetricSpace E] {ι : Type*} [Fintype ι]

end OscillationDecay
end

namespace GridHolder
open Metric

public lemma pow_rpow {q k a : ℝ} (hq : 0≤q) (he : q^a=k) (N : ℕ) :
    (q^N)^a=k^N := by
  rw [← Real.rpow_natCast_mul hq,mul_comm,Real.rpow_mul_natCast hq,he]
end GridHolder
noncomputable section
namespace C11InteriorRegularity
open Set Filter Metric Matrix MeasureTheory OscillationEnvelope FiniteElliptic
open scoped InnerProductSpace NNReal ENNReal Matrix.Norms.Elementwise
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

end C11InteriorRegularity
namespace CompactMomentVariational
open Set Metric Matrix Filter MeasureTheory
open scoped InnerProductSpace NNReal ENNReal Matrix.Norms.Elementwise
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

end CompactMomentVariational
end

end

section

open scoped Real
namespace LocalPeetre
noncomputable section

variable {E : Type*} [SeminormedAddCommGroup E]

public def weight (s : ℝ) (x : E) : ℝ := (1+‖x‖^2)^(s/2)
end
end LocalPeetre

open MeasureTheory
open scoped Topology

namespace LocalConvolution
noncomputable section

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

end
end LocalConvolution

open MeasureTheory FourierTransform Convolution
open scoped SchwartzMap
namespace LocalFourier
noncomputable section
variable {E : Type*} {F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

end
end LocalFourier

open MeasureTheory FourierTransform TemperedDistribution
open scoped SchwartzMap Topology

noncomputable section
namespace SobolevModel
variable {E : Type*} {F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

public abbrev Model (E : Type*) (F : Type*) [NormedAddCommGroup F]
    [MeasureSpace E] : Type _ := Lp F 2 (volume : Measure E)
variable (E F) in
public def embedding (s : ℝ) : Model E F →L[ℂ] 𝓢'(E,F) :=
  besselPotential E F (-s) ∘L Lp.toTemperedDistributionCLM F volume 2
variable (E F) in
public def schwartzBessel (s : ℝ) : 𝓢(E,F) →L[ℂ] 𝓢(E,F) :=
  SchwartzMap.fourierMultiplierCLM F
    (fun x => Complex.ofReal ((1+‖x‖^2)^(s/2)))
variable (E F) in
public def coordinate (s : ℝ) : 𝓢(E,F) →L[ℂ] Model E F :=
  SchwartzMap.toLpCLM ℂ F 2 volume ∘L schwartzBessel E F s
end SobolevModel

namespace LocalSobolev
section
open MeasureTheory FourierTransform
open scoped SchwartzMap
open LocalPeetre
variable {E : Type*} {F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

public def weighted (s : ℝ) : 𝓢(E,F) →L[ℂ] 𝓢(E,F) :=
  SchwartzMap.smulLeftCLM F (fun x => Complex.ofReal (weight s x))
end

open MeasureTheory FourierTransform LocalPeetre
open scoped SchwartzMap
variable {E : Type*} {F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

end LocalSobolev

namespace SobolevModel
variable {E : Type*} {F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

end SobolevModel

namespace LocalParametrix
open MeasureTheory FourierTransform TemperedDistribution LocalPeetre LocalSobolev
open scoped SchwartzMap BigOperators
variable {E : Type*} {F : Type*} {ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] [Fintype ι]

public def coefficientGauge (s : ℝ) (a : 𝓢(E,ℂ)) : ℝ :=
  2^(|s|/2) * ‖(weighted |s| (𝓕 a)).toLp 1‖
public def perturbation (q : E → ℂ) (p : ι → E → ℂ) (a : ι → 𝓢(E,ℂ)) :
    𝓢'(E,F) →L[ℂ] 𝓢'(E,F) :=
  (TemperedDistribution.fourierMultiplierCLM F q).comp
    (∑ i, (TemperedDistribution.smulLeftCLM F (a i)).comp
      (TemperedDistribution.fourierMultiplierCLM F (p i)))
end LocalParametrix
end

open MeasureTheory TemperedDistribution FourierTransform LineDeriv
open scoped SchwartzMap ContDiff
noncomputable section
namespace LocalDifferential
variable {E : Type*} {F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

public def product (a b : 𝓢(E,ℂ)) : 𝓢(E,ℂ) := SchwartzMap.smulLeftCLM ℂ a b
public def derivative : List E → 𝓢'(E,F) →L[ℂ] 𝓢'(E,F)
  | [] => ContinuousLinearMap.id ℂ _
  | v::vs => (lineDerivOpCLM ℂ 𝓢'(E,F) v).comp (derivative vs)
variable [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [CompleteSpace F]

end LocalDifferential

namespace LocalBootstrap
open MeasureTheory TemperedDistribution FourierTransform LineDeriv LocalSobolev LocalDifferential
open scoped SchwartzMap BigOperators
variable {E : Type*} {F : Type*} {ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

end LocalBootstrap

namespace LocalDifferential
open MeasureTheory FourierTransform TemperedDistribution LineDeriv
open scoped SchwartzMap Real
variable {E : Type*} {F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

public def symbol : List E → E → ℂ
  | [] => fun _ => 1
  | v::vs => fun x => symbol vs x * ((2 * Real.pi * Complex.I) * Complex.ofReal (inner ℝ x v))
public def symbolConstant : List E → ℝ
  | [] => 1
  | v::vs => symbolConstant vs * (‖(2 * Real.pi * Complex.I : ℂ)‖ * ‖v‖)
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

end LocalDifferential

namespace LocalSupport
open MeasureTheory TemperedDistribution LineDeriv Filter
open scoped SchwartzMap Topology
variable {E : Type*} {F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

public def SupportedIn (u : 𝓢'(E,F)) (K : Set E) : Prop :=
  ∀ φ : 𝓢(E,ℂ), (∀ x ∈ K, (φ : E → ℂ) =ᶠ[𝓝 x] 0) → u φ = 0
end LocalSupport

namespace LocalOperator
open MeasureTheory TemperedDistribution FourierTransform LocalDifferential LocalBootstrap LocalSupport
open scoped SchwartzMap BigOperators
variable {E : Type*} {F : Type*} {ι : Type*} {κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [Fintype ι]

public def operator (a : ι → 𝓢(E,ℂ)) (vs : ι → List E) : 𝓢'(E,F) →L[ℂ] 𝓢'(E,F) :=
  ∑ i, (smulLeftCLM F (a i)).comp (derivative (vs i))
public def perturbCoefficient (c : ι → ℂ) (η : 𝓢(E,ℂ)) (a : ι → 𝓢(E,ℂ)) (i : ι) : 𝓢(E,ℂ) :=
  c i • η - a i
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

public def frozenSymbol (c : ι → ℂ) (vs : ι → List E) : E → ℂ :=
  (fun _ => 1) + (fun x => ∑ i, (c i • symbol (vs i)) x)
variable [CompleteSpace F] [Fintype κ]

end LocalOperator
end

open Filter Function
open scoped SchwartzMap Topology ContDiff
noncomputable section
namespace LocalSchwartz

variable {E : Type*} {F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

variable [NormedSpace ℂ F]

public def frozenDifference (χ : 𝓢(E,ℂ)) (hχ : HasCompactSupport χ)
    (v : E → ℂ) (hv : ContDiff ℝ ∞ v) (x₀ : E) (r : ℝ) : 𝓢(E,ℂ) :=
  (hχ.mul_right (f':=fun x => v (x₀+r • x)-v x₀)).toSchwartzMap
    (χ.smooth'.mul ((hv.comp (contDiff_const.add (contDiff_id.const_smul r))).sub contDiff_const))
end LocalSchwartz

namespace LocalOperator
open MeasureTheory TemperedDistribution Filter LocalDifferential LocalSchwartz
open scoped SchwartzMap Topology ContDiff
variable {E : Type*} {F : Type*} {ι : Type*} {κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [Fintype ι] [Fintype κ]

public def frozenCoefficient (η : 𝓢(E,ℂ)) (hη : HasCompactSupport η)
    (a : E → ℂ) (ha : ContDiff ℝ ∞ a) (x₀ : E) (r : ℝ) : 𝓢(E,ℂ) :=
  a x₀ • η + frozenDifference η hη a ha x₀ r
end LocalOperator

namespace AffineDistribution
section
open MeasureTheory FourierTransform TemperedDistribution LineDeriv
open scoped SchwartzMap Real Topology ENNReal
variable {E : Type*} {F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

public def homothety (r : ℝ) (hr : r ≠ 0) : E ≃L[ℝ] E :=
  ContinuousLinearEquiv.smulLeft (Units.mk0 r hr)
public def translate (a : E) : 𝓢'(E,F) →L[ℂ] 𝓢'(E,F) :=
  PointwiseConvergenceCLM.precomp F (SchwartzMap.compSubConstCLM ℂ a)
public def jac (r : ℝ) : ℝ := |(r ^ Module.finrank ℝ E)⁻¹|
public def dilate (r : ℝ) (hr : r ≠ 0) : 𝓢'(E,F) →L[ℂ] 𝓢'(E,F) :=
  (Complex.ofReal (jac (E:=E) r)) •
    PointwiseConvergenceCLM.precomp F
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (homothety (E:=E) r hr).symm)
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [CompleteSpace F]

public def scaleWeight (s r : ℝ) (x : E) : ℂ :=
  Complex.ofReal ((1+‖r • x‖^2)^(s/2) * (1+‖x‖^2)^(-s/2))
end

open MeasureTheory TemperedDistribution LineDeriv LocalDifferential
open scoped SchwartzMap
variable {E : Type*} {F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

end AffineDistribution

namespace TranslationSobolev
open MeasureTheory FourierTransform TemperedDistribution
open scoped SchwartzMap Real
variable {E : Type*} {F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

public def translate (a : E) : 𝓢'(E,F) →L[ℂ] 𝓢'(E,F) :=
  PointwiseConvergenceCLM.precomp F (SchwartzMap.compSubConstCLM ℂ a)
public def weighted (s : ℝ) : 𝓢(E,F) →L[ℂ] 𝓢(E,F) :=
  SchwartzMap.smulLeftCLM F (fun x => Complex.ofReal ((1+‖x‖^2)^(s/2)))
end TranslationSobolev

namespace AffineDistribution
section
open MeasureTheory TemperedDistribution LineDeriv LocalDifferential
open scoped SchwartzMap
variable {E : Type*} {F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

public def transform (x₀ : E) (r : ℝ) (hr : r ≠ 0) : 𝓢'(E,F) →L[ℂ] 𝓢'(E,F) :=
  (dilate r hr).comp (translate x₀)
public def physicalCutoff (x₀ : E) (r : ℝ) (hr : r ≠ 0) (χ : 𝓢(E,ℂ)) : 𝓢(E,ℂ) :=
  SchwartzMap.compSubConstCLM ℂ x₀
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (homothety r hr).symm χ)
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [CompleteSpace F]

end

open MeasureTheory TemperedDistribution LocalDifferential LocalOperator
open scoped SchwartzMap
variable {E : Type*} {F : Type*} {ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [Fintype ι]

variable {κ : Type*} [Fintype κ]
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [CompleteSpace F]


end AffineDistribution

namespace LocalSupport
open MeasureTheory TemperedDistribution Filter
open scoped SchwartzMap Topology
variable {E : Type*} {F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
end LocalSupport

namespace SobolevGerms
open MeasureTheory TemperedDistribution LocalDifferential LocalBootstrap
open scoped SchwartzMap Topology
variable {E : Type*} {F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

public def At (s : ℝ) (u : 𝓢'(E,F)) (x : E) : Prop :=
  ∃ χ : 𝓢(E,ℂ), (χ : E → ℂ) =ᶠ[𝓝 x] 1 ∧ MemSobolev s 2 (smulLeftCLM F χ u)
public def aggregate : List (𝓢(E,ℂ)) → 𝓢(E,ℂ)
  | [] => 0
  | a::as => a + aggregate as - product a (aggregate as)
end SobolevGerms

namespace LocalBumps
open MeasureTheory Filter Metric
open scoped SchwartzMap Topology ContDiff
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

public def complexBump (f : ContDiffBump (0:E)) : 𝓢(E,ℂ) :=
  (f.hasCompactSupport.comp_left (by simp : Complex.ofReal (0:ℝ) = 0)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp f.contDiff)
public def innerBump : ContDiffBump (0:E) := ⟨1/2, 1, by norm_num, by norm_num⟩
public def outerBump : ContDiffBump (0:E) := ⟨2, 3, by norm_num, by norm_num⟩
public def inner : 𝓢(E,ℂ) := complexBump innerBump
public def outer : 𝓢(E,ℂ) := complexBump outerBump
end LocalBumps

namespace AffineDistribution
open MeasureTheory TemperedDistribution Filter Metric
open scoped SchwartzMap Topology
variable {E : Type*} {F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]

end AffineDistribution

namespace LocalSupport
open MeasureTheory TemperedDistribution LocalDifferential LocalOperator
open scoped SchwartzMap Topology
variable {E : Type*} {F : Type*} {ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [Fintype ι]

end LocalSupport

namespace LocalElliptic
open MeasureTheory TemperedDistribution LocalDifferential LocalOperator AffineDistribution
open LocalSupport Filter Metric
open scoped SchwartzMap Topology
variable {E : Type*} {F : Type*} {ι : Type*} {κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [Fintype ι] [Fintype κ]

end LocalElliptic

namespace SobolevGerms
open MeasureTheory TemperedDistribution LocalDifferential LocalBootstrap
open scoped SchwartzMap Topology
variable {E : Type*} {F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
end SobolevGerms
end

open MeasureTheory FourierTransform TemperedDistribution
open scoped SchwartzMap Topology ContDiff
noncomputable section
namespace SobolevSmooth
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

end SobolevSmooth

namespace LocalElliptic
open MeasureTheory TemperedDistribution LocalDifferential LocalOperator AffineDistribution
open LocalSupport Filter Metric
open scoped SchwartzMap Topology
variable {E : Type*} {F : Type*} {ι : Type*} {κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [Fintype ι] [Fintype κ]

end LocalElliptic

namespace SmoothPatching
open MeasureTheory TemperedDistribution Filter
open scoped SchwartzMap Topology ContDiff
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

end SmoothPatching

namespace LocalElliptic
open MeasureTheory TemperedDistribution LocalDifferential LocalOperator
open scoped SchwartzMap Topology
variable {E : Type*} {ι : Type*} {κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [Fintype ι] [Fintype κ]

end LocalElliptic

namespace DistributionExpansion
section
open MeasureTheory TemperedDistribution LocalDifferential LineDeriv
open scoped SchwartzMap
variable {E : Type*} {F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

public abbrev Term (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] := 𝓢(E,ℂ) × List E
public def evalTerm (t : Term E) (u : 𝓢'(E,F)) : 𝓢'(E,F) :=
  smulLeftCLM F t.1 (derivative t.2 u)
public def eval (ts : List (Term E)) (u : 𝓢'(E,F)) : 𝓢'(E,F) :=
  (ts.map (fun t => evalTerm t u)).sum
public def differentiate (v : E) (ts : List (Term E)) : List (Term E) :=
  ts.flatMap (fun t => [(∂_{v} t.1,t.2),(t.1,v::t.2)])
public def lower : List E → 𝓢(E,ℂ) → List (Term E)
  | [], _ => []
  | v::vs, a => (∂_{v} a,vs) :: differentiate v (lower vs a)
end

section
open TemperedDistribution LocalDifferential LineDeriv
open scoped SchwartzMap
variable {E : Type*} {F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

public def divergence {N : ℕ} (a : Fin N → 𝓢(E,ℂ)) (vs : Fin N → List E)
    (u : 𝓢'(E,F)) : 𝓢'(E,F) := ∑ i, derivative (vs i) (smulLeftCLM F (a i) u)
public def lowerTerms {N M : ℕ} (a : Fin N → 𝓢(E,ℂ)) (vs : Fin N → List E)
    (b : Fin M → 𝓢(E,ℂ)) (ws : Fin M → List E) : List (Term E) :=
  (List.ofFn (fun i => lower (vs i) (a i))).flatten ++
  (List.ofFn (fun i => (b i,ws i) :: lower (ws i) (b i))).flatten
end

section
open MeasureTheory TemperedDistribution LocalDifferential LocalOperator
open scoped SchwartzMap Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

end

open MeasureTheory TemperedDistribution LocalDifferential LineDeriv
open scoped SchwartzMap
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

public def testDerivative : List E → 𝓢(E,ℂ) →L[ℂ] 𝓢(E,ℂ)
  | [] => ContinuousLinearMap.id ℂ _
  | v::vs => (testDerivative vs).comp (lineDerivOpCLM ℂ 𝓢(E,ℂ) v)
public def testOperator {N : ℕ} (a : Fin N → 𝓢(E,ℂ)) (vs : Fin N → List E)
    (φ : 𝓢(E,ℂ)) : 𝓢(E,ℂ) :=
  ∑ i, (-1:ℂ)^(vs i).length • product (a i) (testDerivative (vs i) φ)
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

end DistributionExpansion

namespace SchwartzOperator
section
open LocalDifferential LineDeriv
open scoped SchwartzMap
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

public abbrev Term (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] := 𝓢(E,ℂ) × List E
public def derivative : List E → 𝓢(E,ℂ) →L[ℂ] 𝓢(E,ℂ)
  | [] => ContinuousLinearMap.id ℂ _
  | v::vs => (lineDerivOpCLM ℂ 𝓢(E,ℂ) v).comp (derivative vs)
public def term (t : Term E) : 𝓢(E,ℂ) →L[ℂ] 𝓢(E,ℂ) :=
  (SchwartzMap.smulLeftCLM ℂ t.1).comp (derivative t.2)
public def operator (ts : List (Term E)) : 𝓢(E,ℂ) →L[ℂ] 𝓢(E,ℂ) := (ts.map term).sum
public def differentiate (v : E) (ts : List (Term E)) : List (Term E) :=
  ts.flatMap (fun t => [(∂_{v} t.1,t.2),(t.1,v::t.2)])
public def lower : List E → 𝓢(E,ℂ) → List (Term E)
  | [], _ => []
  | v::vs, a => (∂_{v} a,vs) :: differentiate v (lower vs a)
public def composeLower (t s : Term E) : List (Term E) :=
  (lower t.2 s.1).map (fun r => (product t.1 r.1,r.2++s.2))
public def composeTerm (t s : Term E) : List (Term E) :=
  (product t.1 s.1,t.2++s.2)::composeLower t s
public def compose (ts ss : List (Term E)) : List (Term E) :=
  ts.flatMap (fun t => ss.flatMap (composeTerm t))
public def principalCompose (ts ss : List (Term E)) : List (Term E) :=
  ts.flatMap (fun t => ss.map (fun s => (product t.1 s.1,t.2++s.2)))
public def lowerCompose (ts ss : List (Term E)) : List (Term E) :=
  ts.flatMap (fun t => ss.flatMap (composeLower t))
public def negTerms (ts : List (Term E)) : List (Term E) := ts.map (fun t => (-t.1,t.2))
public def secondOrderRemainder (ts us : List (Term E)) : List (Term E) :=
  lowerCompose ts ts ++ compose ts us ++ compose us ts ++ compose us us ++ negTerms (ts++us)
end

open MeasureTheory TemperedDistribution LocalDifferential LineDeriv
open scoped SchwartzMap
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

public def adjointTerm (t : Term E) (u : 𝓢'(E,ℂ)) : 𝓢'(E,ℂ) :=
  LocalDifferential.derivative t.2.reverse
    (smulLeftCLM ℂ ((-1:ℂ)^t.2.length • t.1 : 𝓢(E,ℂ)) u)
public def adjoint (ts : List (Term E)) (u : 𝓢'(E,ℂ)) : 𝓢'(E,ℂ) :=
  (ts.map (fun t => adjointTerm t u)).sum
end SchwartzOperator

namespace LocalSymbol
section
open Function
open scoped Real ContDiff Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-
Copyright (c) 2025 Moritz Doll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Doll, Anatole Dedecker, Sébastien Gouëzel

The following temperate growth theorem is adapted from Mathlib.Analysis.Distribution.TemperateGrowth.
Source: https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/Analysis/Distribution/TemperateGrowth.lean

This code has been modified.
-/

public def quadratic (A : E →L[ℝ] E) (x : E) : ℝ := inner ℝ x (A x)
public def principal (A : E →L[ℝ] E) (x : E) : ℂ := Complex.ofReal (quadratic A x)^2
public def regularized (A : E →L[ℝ] E) (x : E) : ℂ := 1+principal A x
public def inverseSymbol (A : E →L[ℝ] E) (x : E) : ℂ :=
  Complex.ofReal (1+quadratic A x ^ 2)⁻¹
end

open Metric
open scoped Real
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

end LocalSymbol

namespace FourthOrderSymbol
open LocalDifferential LocalSymbol
open scoped BigOperators Real
variable {E : Type*} {ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]

end FourthOrderSymbol

namespace SchwartzOperator
section
open LocalDifferential FourthOrderSymbol
open scoped SchwartzMap
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

public def testSymbol (ts : List (Term E)) (x ξ : E) : ℂ :=
  (ts.map (fun t => t.1 x * LocalDifferential.symbol t.2 ξ)).sum
end

open MeasureTheory TemperedDistribution LocalDifferential LocalOperator
open scoped SchwartzMap Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

end SchwartzOperator

namespace SmoothOperator
section
open LocalDifferential Filter
open scoped SchwartzMap Topology ContDiff
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

public structure Coefficient (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  fn : E → ℂ
  smooth : ContDiff ℝ ∞ fn
public instance : CoeFun (Coefficient E) (fun _ => E → ℂ) := ⟨Coefficient.fn⟩
public abbrev Term (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] := Coefficient E × List E
public def derivative : List E → (E → ℂ) → E → ℂ
  | [], f => f
  | v::vs, f => fun x => fderiv ℝ (derivative vs f) x v
public def operator (ts : List (Term E)) (f : E → ℂ) : E → ℂ :=
  (ts.map (fun t => fun x => t.1 x * derivative t.2 f x)).sum
public def localizeTerm (χ : 𝓢(E,ℂ)) (hχ : HasCompactSupport χ) (t : Term E) : SchwartzOperator.Term E :=
  ((hχ.mul_right (f':=(t.1 : E → ℂ))).toSchwartzMap (χ.smooth'.mul t.1.smooth),t.2)
public def localize (χ : 𝓢(E,ℂ)) (hχ : HasCompactSupport χ) (ts : List (Term E)) : List (SchwartzOperator.Term E) :=
  ts.map (localizeTerm χ hχ)
end

open MeasureTheory LocalDifferential Filter Metric TemperedDistribution
open scoped SchwartzMap Topology ContDiff
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

public def testSymbol (ts : List (Term E)) (x ξ : E) : ℂ :=
  (ts.map (fun t => t.1 x * LocalDifferential.symbol t.2 ξ)).sum
end SmoothOperator

namespace RealSmoothOperator
section
open MeasureTheory
open scoped ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

public structure Coefficient (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  fn : E → ℝ
  smooth : ContDiff ℝ ∞ fn
public instance : CoeFun (Coefficient E) (fun _ => E → ℝ) := ⟨Coefficient.fn⟩
public abbrev Term (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := Coefficient E × List E
public def derivative : List E → (E → ℝ) → E → ℝ
  | [], f => f
  | v::vs, f => fun x => fderiv ℝ (derivative vs f) x v
public lemma derivative_smooth (vs : List E) {f : E → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (derivative vs f) := by
  induction vs with
  | nil => exact hf
  | cons v vs ih => exact (ih.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const
public lemma derivative_compact (vs : List E) {f : E → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (derivative vs f) := by
  induction vs with
  | nil => exact hf
  | cons v vs ih => exact ih.fderiv_apply ℝ v
public def operator (ts : List (Term E)) (f : E → ℝ) : E → ℝ :=
  (ts.map (fun t => fun x => t.1 x * derivative t.2 f x)).sum
public lemma operator_smooth (ts : List (Term E)) {f : E → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (operator ts f) := by
  induction ts with
  | nil => exact contDiff_const
  | cons t ts ih => exact (t.1.smooth.mul (derivative_smooth t.2 hf)).add ih
public lemma operator_compact (ts : List (Term E)) {f : E → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (operator ts f) := by
  induction ts with
  | nil => simpa only [operator,List.map_nil,List.sum_nil] using (HasCompactSupport.zero : HasCompactSupport (0 : E → ℝ))
  | cons t ts ih => exact ((derivative_compact t.2 hf).mul_left).add ih
end
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

public def complexifyTerm (t : Term E) : SmoothOperator.Term E :=
  (⟨fun x => (t.1 x : ℂ), Complex.ofRealCLM.contDiff.comp t.1.smooth⟩, t.2)
public def complexify (ts : List (Term E)) : List (SmoothOperator.Term E) := ts.map complexifyTerm
variable [MeasurableSpace E] (μ : Measure E) [IsFiniteMeasureOnCompacts μ] [BorelSpace E]

end

section
open MeasureTheory
open scoped ContDiff
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

end

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

public def pushTerm (e : E ≃L[ℝ] F) (t : Term E) : Term F :=
  (⟨t.1.fn ∘ e.symm, t.1.smooth.comp e.symm.contDiff⟩,t.2.map e)
public def push (e : E ≃L[ℝ] F) (ts : List (Term E)) : List (Term F) := ts.map (pushTerm e)
end

variable {E : Type*} {F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
end RealSmoothOperator
namespace MatrixOperator
section
open MeasureTheory RealSmoothOperator Matrix
open scoped ContDiff
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
public abbrev Space (ι : Type*) := ι → ℝ
public abbrev Euclid (ι : Type*) := EuclideanSpace ℝ ι
public def e (i : ι) : Space ι := Pi.single i 1
public def A (τ : Space ι → Matrix ι ι ℝ) (f : Space ι → ℝ) (x : Space ι) : ℝ :=
  (∑ i, x i * fderiv ℝ f x (e i)) -
    ∑ i, ∑ j, τ x i j * fderiv ℝ (fun y => fderiv ℝ f y (e j)) x (e i)
public def principal (τ : Space ι → Matrix ι ι ℝ)
    (hτ : ∀ i j, ContDiff ℝ ∞ (fun x => τ x i j)) : List (Term (Space ι)) :=
  (Finset.univ : Finset (ι×ι)).toList.map (fun p =>
    (⟨fun x => -τ x p.1 p.2,(hτ p.1 p.2).neg⟩,[e p.1,e p.2]))
public def drift : List (Term (Space ι)) :=
  (Finset.univ : Finset ι).toList.map (fun i => (⟨fun x => x i,(ContinuousLinearMap.proj i : Space ι →L[ℝ] ℝ).contDiff⟩,[e i]))
public def coordinates : Space ι ≃L[ℝ] Euclid ι :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)).symm
public def frozen (τ : Matrix ι ι ℝ) : Euclid ι →L[ℝ] Euclid ι :=
  (4*Real.pi^2) • (Matrix.toLpLin 2 2 τ).toContinuousLinearMap
end

open MeasureTheory RealSmoothOperator
open scoped ContDiff
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

end MatrixOperator

namespace WeightedRegularity
open MeasureTheory
open scoped ContDiff
variable {E : Type*} [MeasurableSpace E]

public def densityMeasure (μ : Measure E) (ρ : E → ℝ) : Measure E :=
  μ.withDensity (fun x => ENNReal.ofReal (ρ x))
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [BorelSpace E]

end WeightedRegularity

namespace MatrixOperator
open MeasureTheory WeightedRegularity
open scoped ContDiff
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

end MatrixOperator
end

open MeasureTheory
open scoped Topology ContDiff

noncomputable section
namespace WeightedCalculus


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

public def D (v : E) (f : E → ℝ) : E → ℝ := fun x => fderiv ℝ f x v
public def adjoint (V : E → ℝ) (v : E) (f : E → ℝ) : E → ℝ :=
  fun x => D v V x * f x - D v f x
public def weight (V : E → ℝ) : E → ℝ := fun x => Real.exp (-V x)
public lemma smooth_D {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (v : E) :
    ContDiff ℝ ∞ (D v f) := by
  exact (hf.fderiv_right (by simp)).clm_apply contDiff_const
public lemma D_add {f g : E → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (v : E) :
    D v (fun x => f x + g x) = fun x => D v f x + D v g x := by
  funext x
  simp only [D, fderiv_fun_add (hf x) (hg x), add_apply]
public lemma smooth_weight {V : E → ℝ} (hV : ContDiff ℝ ∞ V) :
    ContDiff ℝ ∞ (weight V) := hV.neg.exp
section FiniteDirections

variable {ι : Type*} [Fintype ι]

public lemma D_sum (f : ι → E → ℝ) (hf : ∀ i, Differentiable ℝ (f i)) (v : E) :
    D v (fun x => ∑ i, f i x) = fun x => ∑ i, D v (f i) x := by
  funext x
  simp only [D, fderiv_fun_sum (fun i _ => hf i x), sum_apply]
public def divergence (V : E → ℝ) (e : ι → E) (W : ι → E → ℝ) : E → ℝ :=
  fun x => ∑ i, adjoint V (e i) (W i) x
end FiniteDirections


variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [Measure.IsAddHaarMeasure μ]

public def expectation (V f : E → ℝ) : ℝ := ∫ x, f x * weight V x ∂μ
variable {ι : Type*} [Fintype ι]

end WeightedCalculus

namespace MomentCoordinates

open WeightedCalculus Matrix
open scoped ContDiff

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

public abbrev Space (ι : Type*) := ι → ℝ
public def basis (i : ι) : Space ι := Pi.single i 1
public def pd (i : ι) (f : Space ι → ℝ) : Space ι → ℝ := D (basis i) f
public def grad (f : Space ι → ℝ) (x : Space ι) : Space ι := fun i => pd i f x
public def hess (f : Space ι → ℝ) (x : Space ι) : Matrix ι ι ℝ :=
  fun i j => pd j (pd i f) x
public lemma smooth_pd {f : Space ι → ℝ} (hf : ContDiff ℝ ∞ f) (i : ι) :
    ContDiff ℝ ∞ (pd i f) := smooth_D hf (basis i)
public lemma smooth_grad {f : Space ι → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (grad f) := contDiff_pi.mpr (fun i => smooth_pd hf i)
public def pullA (φ f : Space ι → ℝ) : Space ι → ℝ := fun z =>
  (∑ i, grad φ z i * pd i f (grad φ z)) -
  ∑ i, ∑ j, hess φ z i j * hess f (grad φ z) i j
public def P (φ f : Space ι → ℝ) (a k : ι) : Space ι → ℝ := fun z =>
  ∑ i, hess φ z a i * hess f (grad φ z) i k
public def W (φ f : Space ι → ℝ) (a : ι) : Space ι → ℝ :=
  divergence φ basis (P φ f a)
public def B (φ f : Space ι → ℝ) (a l : ι) : Space ι → ℝ := fun z =>
  ∑ k, P φ f a k z * hess φ z k l
public def R (φ f : Space ι → ℝ) (a l : ι) : Space ι → ℝ :=
  divergence φ basis (fun k => pd l (P φ f a k))
end MomentCoordinates
end

open Matrix
open scoped ContDiff Matrix.Norms.Elementwise

noncomputable section
namespace MomentDifferential
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

public def detMultilinear : ContinuousMultilinearMap ℝ (fun _ : ι => ι → ℝ) ℝ :=
  { (Matrix.detRowAlternating : (ι → ℝ) [⋀^ι]→ₗ[ℝ] ℝ).toMultilinearMap with
    cont := continuous_id.matrix_det }
public lemma smooth_det : ContDiff ℝ ∞ (fun A : Matrix ι ι ℝ => A.det) :=
  (detMultilinear (ι := ι)).contDiff
public lemma det_updateRow_eq (A : Matrix ι ι ℝ) (i : ι) (v : ι → ℝ) :
    (A.updateRow i v).det = ∑ j, A.adjugate j i * v j := by
  have h := congrFun (Matrix.cramer_eq_adjugate_mulVec Aᵀ v) i
  simpa only [Matrix.cramer_apply, Matrix.updateCol_transpose,
    Matrix.det_transpose, ← Matrix.adjugate_transpose, Matrix.mulVec,
    dotProduct, Matrix.transpose_apply] using h
public lemma det_linearDeriv (A B : Matrix ι ι ℝ) :
    detMultilinear.linearDeriv A B = (A.adjugate * B).trace := by
  change detMultilinear.linearDeriv (fun i j => A i j) (fun i j => B i j) = _
  rw [ContinuousMultilinearMap.linearDeriv_apply]
  change (∑ i, (A.updateRow i (B i)).det) = _
  simp_rw [det_updateRow_eq]
  rw [Finset.sum_comm]
  rfl
public def md (v : E) (A : E → Matrix ι ι ℝ) (z : E) : Matrix ι ι ℝ :=
  fun i j => fderiv ℝ (fun z => A z i j) z v
end MomentDifferential

namespace MomentEquation
open WeightedCalculus MomentCoordinates MomentDifferential
open scoped ContDiff Matrix.Norms.Elementwise
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

public lemma smooth_hess {φ : Space ι → ℝ} (hφ : ContDiff ℝ ∞ φ) (i j : ι) :
    ContDiff ℝ ∞ (fun z => hess φ z i j) := smooth_pd (smooth_pd hφ i) j
public def C (φ : Space ι → ℝ) (i : ι) : Space ι → Matrix ι ι ℝ :=
  md (basis i) (hess φ)
end MomentEquation

namespace TargetCoordinates
open WeightedCalculus MomentCoordinates MomentDifferential MomentEquation
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

public def target (Φ : Space ι ≃ₜ Space ι) (g : Space ι → ℝ) : Space ι → ℝ := g ∘ Φ.symm
public def sourceMeasure (μ : Measure (Space ι)) (φ : Space ι → ℝ) : Measure (Space ι) :=
  μ.withDensity (fun z => ENNReal.ofReal (weight φ z))
public def targetMeasure (μ : Measure (Space ι)) (V : Space ι → ℝ) (Z : ℝ) : Measure (Space ι) :=
  μ.withDensity (fun x => ENNReal.ofReal (weight V x / Z))
public def normalizedE (μ : Measure (Space ι)) (V : Space ι → ℝ) (Z : ℝ) (F : Space ι → ℝ) : ℝ :=
  expectation μ V F / Z
variable (μ : Measure (Space ι))

public lemma target_integral {V : Space ι → ℝ} (hV : ContDiff ℝ ∞ V) {Z : ℝ} (hZ : 0 < Z)
    (F : Space ι → ℝ) : (∫ x, F x ∂targetMeasure μ V Z) = normalizedE μ V Z F := by
  rw [targetMeasure, integral_withDensity_eq_integral_toReal_smul
    (((smooth_weight hV).continuous.div_const Z).measurable.ennreal_ofReal)
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  change (∫ x, (ENNReal.ofReal (weight V x / Z)).toReal • F x ∂μ) = _
  have hw (x : Space ι) : 0 ≤ weight V x / Z := div_nonneg (le_of_lt (Real.exp_pos _)) hZ.le
  simp only [ENNReal.toReal_ofReal (hw _), smul_eq_mul]
  have he : (fun x => weight V x / Z * F x) = fun x => (F x * weight V x) / Z := by
    funext x
    ring
  rw [he, integral_div]
  rfl
end TargetCoordinates

namespace MomentOperator
open WeightedCalculus MomentCoordinates MomentDifferential MomentEquation TargetCoordinates
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

public def tau (Φ : Space ι ≃ₜ Space ι) (φ : Space ι → ℝ) (x : Space ι) : Matrix ι ι ℝ :=
  hess φ (Φ.symm x)
public def A (Φ : Space ι ≃ₜ Space ι) (φ f : Space ι → ℝ) : Space ι → ℝ := fun x =>
  (∑ i, x i * pd i f x) - ∑ i, ∑ j, tau Φ φ x i j * hess f x i j
public def flux (Φ : Space ι ≃ₜ Space ι) (φ f : Space ι → ℝ) (i : ι) : Space ι → ℝ := fun x =>
  ∑ j, tau Φ φ x i j * pd j f x
variable (μ : Measure (Space ι)) [Measure.IsAddHaarMeasure μ]

end MomentOperator

namespace MomentMatrix

open Matrix
open scoped MatrixOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open MeasureTheory
variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

end MomentMatrix

namespace DensityEnergy
open MeasureTheory Matrix WeightedCalculus
open scoped ContDiff
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
public abbrev Space (ι : Type*) := ι → ℝ
public def e (i : ι) : Space ι := Pi.single i 1
public def grad (f : Space ι → ℝ) (x : Space ι) : ι → ℝ := fun i => D (e i) f x
public def gamma (τ : Space ι → Matrix ι ι ℝ) (f g : Space ι → ℝ) (x : Space ι) : ℝ :=
  grad f x ⬝ᵥ (τ x *ᵥ grad g x)
public def A (τ : Space ι → Matrix ι ι ℝ) (f : Space ι → ℝ) (x : Space ι) : ℝ :=
  (∑ i, x i * D (e i) f x) - ∑ i, ∑ j, τ x i j * D (e i) (D (e j) f) x
end DensityEnergy
end

open scoped ContDiff Topology
noncomputable section
namespace SmoothCutoff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

local instance dualNorm : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance
local instance dualSpace : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance
public def base : ContDiffBump (0:E) := ⟨1,2,by norm_num,by norm_num⟩
public def cutoff (r : ℝ) (x : E) : ℝ := (base (E:=E) : E → ℝ) (r⁻¹ • x)
end SmoothCutoff

namespace DensityEnergy
open MeasureTheory Matrix WeightedCalculus Filter
open scoped ContDiff Topology
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

end DensityEnergy

namespace SmoothCutoff
open Filter MeasureTheory
open scoped ContDiff Topology
section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

public def seq (k : ℕ) : E → ℝ := cutoff ((k:ℝ)+1)
end

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

end SmoothCutoff

namespace DensityEnergy
open MeasureTheory Matrix WeightedCalculus Filter
open scoped ContDiff Topology
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

end DensityEnergy

namespace MomentMatrix
open Matrix
open scoped MatrixOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

end MomentMatrix
end

namespace DensityLimit
open Filter MeasureTheory
open scoped Topology

end DensityLimit

noncomputable section
namespace DensityEnergy
open MeasureTheory Matrix WeightedCalculus Filter
open scoped ContDiff Topology
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

public def henergy (τ : Space ι → Matrix ι ι ℝ) (f : Space ι → ℝ) (x : Space ι) : ℝ :=
  (τ x*MomentCoordinates.hess f x*τ x*MomentCoordinates.hess f x).trace
end DensityEnergy

namespace MomentKernel

section
open MeasureTheory Matrix WeightedCalculus MomentCoordinates TargetCoordinates
open scoped ContDiff
section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

public lemma smooth_tau {φ : Space ι → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (Φ : Space ι ≃ₜ Space ι) (hInv : ContDiff ℝ ∞ (Φ.symm : Space ι → Space ι)) (i j : ι) :
    ContDiff ℝ ∞ (fun x => MomentOperator.tau Φ φ x i j) := (MomentEquation.smooth_hess hφ i j).comp hInv
variable (μ : Measure (Space ι)) [Measure.IsAddHaarMeasure μ]

end

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (μ : Measure (Space ι)) [Measure.IsAddHaarMeasure μ]

end

open MeasureTheory Matrix WeightedCalculus MomentCoordinates TargetCoordinates
open scoped ContDiff
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

public lemma matrix_A_eq (τ : Space ι → Matrix ι ι ℝ) (f : Space ι → ℝ) :
    MatrixOperator.A τ f = DensityEnergy.A τ f := rfl
end MomentKernel

namespace RealSmoothOperator
open MeasureTheory
open scoped ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

public lemma derivative_add (vs : List E) {f g : E → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    derivative vs (f+g) = derivative vs f+derivative vs g := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    change (fun x => fderiv ℝ (derivative vs (f+g)) x v) = _
    rw [ih]
    ext x
    simp only [Pi.add_apply,derivative,
      fderiv_add ((derivative_smooth vs hf).differentiable (by simp) x)
        ((derivative_smooth vs hg).differentiable (by simp) x),_root_.add_apply]
public lemma derivative_smul (vs : List E) (a : ℝ) {f : E → ℝ}
    (hf : ContDiff ℝ ∞ f) : derivative vs (a • f) = a • derivative vs f := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    change (fun x => fderiv ℝ (derivative vs (a • f)) x v) = _
    rw [ih]
    ext x
    have hh := (((derivative_smooth vs hf).differentiable (by simp) x).hasFDerivAt.const_smul a).fderiv
    change fderiv ℝ (a • derivative vs f) x v = a * fderiv ℝ (derivative vs f) x v
    rw [show fderiv ℝ (a • derivative vs f) x = a • fderiv ℝ (derivative vs f) x from hh]
    rfl
public lemma operator_add (ts : List (Term E)) {f g : E → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    operator ts (f+g) = operator ts f+operator ts g := by
  induction ts with
  | nil => ext x; simp [operator]
  | cons t ts ih =>
    ext x
    change t.1 x*derivative t.2 (f+g) x+operator ts (f+g) x = _
    rw [derivative_add t.2 hf hg,ih]
    change t.1 x*(derivative t.2 f x+derivative t.2 g x)+
      (operator ts f x+operator ts g x) =
      (t.1 x*derivative t.2 f x+operator ts f x)+(t.1 x*derivative t.2 g x+operator ts g x)
    ring
public lemma operator_smul (ts : List (Term E)) (a : ℝ) {f : E → ℝ}
    (hf : ContDiff ℝ ∞ f) : operator ts (a • f) = a • operator ts f := by
  induction ts with
  | nil => ext x; simp [operator]
  | cons t ts ih =>
    ext x
    change t.1 x*derivative t.2 (a • f) x+operator ts (a • f) x = _
    rw [derivative_smul t.2 a hf,ih]
    change t.1 x*(a*derivative t.2 f x)+a*operator ts f x =
      a*(t.1 x*derivative t.2 f x+operator ts f x)
    ring
public def tests : Submodule ℝ (E → ℝ) where
  carrier := {f | ContDiff ℝ ∞ f ∧ HasCompactSupport f}
  zero_mem' := ⟨contDiff_const,HasCompactSupport.zero⟩
  add_mem' hf hg := ⟨hf.1.add hg.1,hf.2.add hg.2⟩
  smul_mem' a _f hf := ⟨hf.1.const_smul a,hf.2.smul_left⟩
public lemma tests_smooth (f : tests (E:=E)) : ContDiff ℝ ∞ (f : E → ℝ) := f.property.1
public lemma tests_compact (f : tests (E:=E)) : HasCompactSupport (f : E → ℝ) := f.property.2
public def operatorLinear (ts : List (Term E)) : tests (E:=E) →ₗ[ℝ] tests (E:=E) where
  toFun f := ⟨operator ts f,operator_smooth ts (tests_smooth f),operator_compact ts (tests_compact f)⟩
  map_add' f g := Subtype.ext (operator_add ts (tests_smooth f) (tests_smooth g))
  map_smul' a f := Subtype.ext (operator_smul ts a (tests_smooth f))
public def squareLinear (ts : List (Term E)) : tests (E:=E) →ₗ[ℝ] tests (E:=E) :=
  (operatorLinear ts).comp (operatorLinear ts-LinearMap.id)
variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsFiniteMeasureOnCompacts μ]

public def testsLp (f : tests (E:=E)) : Lp ℝ 2 μ :=
  ((tests_smooth f).continuous.memLp_of_hasCompactSupport (tests_compact f) (p:=2)).toLp f
public lemma testsLp_coe (f : tests (E:=E)) : (testsLp μ f : E → ℝ) =ᵐ[μ] (f : E → ℝ) :=
  MemLp.coeFn_toLp _
public def testsLpLinear : tests (E:=E) →ₗ[ℝ] Lp ℝ 2 μ where
  toFun := testsLp μ
  map_add' f g := by
    apply Lp.ext
    filter_upwards [testsLp_coe μ (f+g),testsLp_coe μ f,testsLp_coe μ g,Lp.coeFn_add (testsLp μ f) (testsLp μ g)] with x ha hf hg hh
    rw [ha,hh]
    change (f : E → ℝ) x+(g : E → ℝ) x=(testsLp μ f : E → ℝ) x+(testsLp μ g : E → ℝ) x
    rw [hf,hg]
  map_smul' a f := by
    apply Lp.ext
    filter_upwards [testsLp_coe μ (a • f),testsLp_coe μ f,Lp.coeFn_smul a (testsLp μ f)] with x ha hf hh
    change (testsLp μ (a • f) : E → ℝ) x=(a • testsLp μ f : Lp ℝ 2 μ) x
    rw [ha,hh]
    change a*(f : E → ℝ) x=a*(testsLp μ f : E → ℝ) x
    rw [hf]
public def squareLp (ts : List (Term E)) : tests (E:=E) →ₗ[ℝ] Lp ℝ 2 μ :=
  (testsLpLinear μ).comp (squareLinear ts)
public def squareRange (ts : List (Term E)) : Submodule ℝ (Lp ℝ 2 μ) := (squareLp μ ts).range
public lemma squareLp_coe (ts : List (Term E)) (f : tests (E:=E)) :
    (squareLp μ ts f : E → ℝ) =ᵐ[μ] operator ts (operator ts f-f) := testsLp_coe μ _
end RealSmoothOperator

namespace EvenClosure
open MeasureTheory
open scoped InnerProductSpace
variable {ι : Type*} [Fintype ι]
public abbrev Space (ι : Type*) := ι → ℝ
variable (μ : Measure (Space ι)) [IsFiniteMeasure μ]

end EvenClosure

namespace MomentKernel
open MeasureTheory Matrix WeightedCalculus MomentCoordinates TargetCoordinates
open scoped ContDiff
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

end MomentKernel

namespace SteinExtension
open MeasureTheory Filter
open scoped ContDiff Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

end SteinExtension
end

open Matrix
open scoped BigOperators Kronecker
noncomputable section
namespace MetricTensor
variable {ι : Type*} [Fintype ι]
public abbrev Idx (ι : Type*) := ι × ι × ι
public abbrev Tensor (ι : Type*) := Idx ι → ℝ
public def kernel (T : Matrix ι ι ℝ) : Matrix (Idx ι) (Idx ι) ℝ := T ⊗ₖ (T ⊗ₖ T)
public def pair (T : Matrix ι ι ℝ) (A B : Tensor ι) : ℝ := A ⬝ᵥ (kernel T *ᵥ B)
public def sq (T : Matrix ι ι ℝ) (A : Tensor ι) : ℝ := pair T A A
public def sw : Idx ι ≃ Idx ι where
  toFun p := (p.2.1, p.1, p.2.2)
  invFun p := (p.2.1, p.1, p.2.2)
  left_inv := by rintro ⟨i,j,k⟩; rfl
  right_inv := by rintro ⟨i,j,k⟩; rfl
public def cy : Idx ι ≃ Idx ι where
  toFun p := (p.2.2, p.1, p.2.1)
  invFun p := (p.2.1, p.2.2, p.1)
  left_inv := by rintro ⟨i,j,k⟩; rfl
  right_inv := by rintro ⟨i,j,k⟩; rfl
public def swap (A : Tensor ι) : Tensor ι := A ∘ sw
public def cycle (A : Tensor ι) : Tensor ι := A ∘ cy
public def sym (A : Tensor ι) : Tensor ι := (1/3 : ℝ) • (A + swap A + cycle A)
public def act (A B C : Matrix ι ι ℝ) (X : Tensor ι) : Tensor ι :=
  (A ⊗ₖ (B ⊗ₖ C)) *ᵥ X
variable [DecidableEq ι]
end MetricTensor

namespace TensorEstimate
open WeightedCalculus MomentCoordinates MomentDifferential MomentEquation Matrix MetricTensor
open scoped ContDiff
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

public def cube (f : Space ι → ℝ) (z : Space ι) : Tensor ι :=
  fun p => C f p.2.2 z p.1 p.2.1
public def pulledH (φ f : Space ι → ℝ) : Space ι → Matrix ι ι ℝ := hess f ∘ grad φ
public def Q (φ f : Space ι → ℝ) (z : Space ι) : Matrix ι ι ℝ :=
  pulledH φ f z * hess φ z * pulledH φ f z
public def slice (X : Tensor ι) (i : ι) : Matrix ι ι ℝ := fun a b => X (i,a,b)
public def cross (φ f : Space ι → ℝ) (z : Space ι) : ℝ :=
  ∑ a, ∑ l, ∑ k, pd k (fun y => pulledH φ f y a l) z * pd l (P φ f a k) z
public def qder (φ f : Space ι → ℝ) (z : Space ι) : ℝ :=
  ∑ i, ∑ j, ∑ d, pd d (fun y => Q φ f y i j) z *
    ∑ k, (hess φ z)⁻¹ d k * C φ i z j k
public def cubic (φ f : Space ι → ℝ) (z : Space ι) : ℝ :=
  ∑ i, ∑ j, Q φ f z i j * ((hess φ z)⁻¹ * C φ i z * (hess φ z)⁻¹ * C φ j z).trace
end TensorEstimate

namespace MomentTrace
open Matrix
variable {ι : Type*} [Fintype ι]

variable [DecidableEq ι]

end MomentTrace

namespace IntegratedTensor
open WeightedCalculus MomentCoordinates MomentDifferential MomentEquation TensorEstimate Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

public def rmat (φ f : Space ι → ℝ) (z : Space ι) : Matrix ι ι ℝ := fun a l => R φ f a l z
public def bmat (φ f : Space ι → ℝ) (z : Space ι) : Matrix ι ι ℝ :=
  hess φ z * pulledH φ f z * hess φ z
public def base (φ f : Space ι → ℝ) (z : Space ι) : ℝ :=
  ((hess φ z)⁻¹ * bmat φ f z * (hess φ z)⁻¹ * bmat φ f z).trace
public def rterm (φ f : Space ι → ℝ) (z : Space ι) : ℝ :=
  ((hess φ z)⁻¹ * rmat φ f z * (hess φ z)⁻¹ * rmat φ f z).trace
public def mixed (φ f : Space ι → ℝ) (z : Space ι) : ℝ :=
  (pulledH φ f z * rmat φ f z).trace
variable (μ : Measure (Space ι)) [Measure.IsAddHaarMeasure μ]

public def L (φ : Space ι → ℝ) (i j d : ι) (z : Space ι) : ℝ :=
  ∑ k, (hess φ z)⁻¹ d k * C φ i z j k
public def divterm (φ f : Space ι → ℝ) (z : Space ι) : ℝ :=
  ∑ i, ∑ j, Q φ f z i j * divergence φ basis (L φ i j) z
public def jacW (φ f : Space ι → ℝ) (z : Space ι) : Matrix ι ι ℝ :=
  fun a l => pd l (W φ f a) z
public def traceL (φ f : Space ι → ℝ) (z : Space ι) : ℝ :=
  (jacW φ f z * (hess φ z)⁻¹ * (jacW φ f z * (hess φ z)⁻¹)).trace
public def traceH (φ V f : Space ι → ℝ) (z : Space ι) : ℝ :=
  ((hess φ z)⁻¹ * bmat φ f z * hess V (grad φ z) * bmat φ f z).trace
end IntegratedTensor

namespace FullTensor
open WeightedCalculus MomentCoordinates MomentDifferential MomentEquation IntegratedTensor TargetCoordinates Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

public def wField (Φ : Space ι ≃ₜ Space ι) (φ f : Space ι → ℝ) (a : ι) : Space ι → ℝ :=
  target Φ (W φ f a)
public def bField (Φ : Space ι ≃ₜ Space ι) (φ f : Space ι → ℝ) (x : Space ι) : Matrix ι ι ℝ :=
  bmat φ f (Φ.symm x)
public def mField (Φ : Space ι ≃ₜ Space ι) (φ : Space ι → ℝ) (x : Space ι) : Matrix ι ι ℝ :=
  (hess φ (Φ.symm x))⁻¹
public def jacobian (Y : ι → Space ι → ℝ) (x : Space ι) : Matrix ι ι ℝ := fun a l => pd l (Y a) x
public def squareTrace (Y : ι → Space ι → ℝ) (x : Space ι) : ℝ :=
  (jacobian Y x * jacobian Y x).trace
public def hEnergy (Φ : Space ι ≃ₜ Space ι) (φ V f : Space ι → ℝ) (x : Space ι) : ℝ :=
  (mField Φ φ x * bField Φ φ f x * hess V x * bField Φ φ f x).trace
public def wEnergy (V : Space ι → ℝ) (Y : ι → Space ι → ℝ) (x : Space ι) : ℝ :=
  ∑ j, ∑ i, hess V x i j * Y i x * Y j x
variable (μ : Measure (Space ι)) [Measure.IsAddHaarMeasure μ]

end FullTensor

namespace DualEnergy
open MeasureTheory WeightedCalculus MomentCoordinates MomentDifferential MomentEquation
  IntegratedTensor TargetCoordinates FullTensor MomentMatrix TensorEstimate
section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (μ : Measure (Space ι)) [Measure.IsAddHaarMeasure μ]

end

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (μ : Measure (Space ι)) [Measure.IsAddHaarMeasure μ]

public def tau (Φ : Space ι ≃ₜ Space ι) (φ : Space ι → ℝ) (x : Space ι) : Matrix ι ι ℝ := hess φ (Φ.symm x)
end

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (μ : Measure (Space ι)) [Measure.IsAddHaarMeasure μ]

public lemma smooth_tau {φ : Space ι → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (Φ : Space ι ≃ₜ Space ι) (hInv : ContDiff ℝ ∞ (Φ.symm : Space ι → Space ι)) (i j : ι) :
    ContDiff ℝ ∞ (fun x => tau Φ φ x i j) := (smooth_hess hφ i j).comp hInv
end

variable {ι : Type*} {κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
variable (μ : Measure (Space ι)) [Measure.IsAddHaarMeasure μ]

end DualEnergy
end
end

section R2Specs
open Set Metric Matrix Filter MeasureTheory
open scoped InnerProductSpace NNReal ENNReal Matrix.Norms.Elementwise ContDiff Topology

public abbrev LogBMProp : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (K L : Set (LogBrunnMinkowski.Space n)),
    LogBrunnMinkowski.IsConvexBody K → LogBrunnMinkowski.IsConvexBody L →
    LogBrunnMinkowski.OriginSymmetric K → LogBrunnMinkowski.OriginSymmetric L →
    ∀ (t : ℝ), 0 ≤ t → t ≤ 1 →
      (volume K) ^ (1 - t) * (volume L) ^ t ≤ volume (LogBrunnMinkowski.logCombination K L t)

public def H1_exists_C11_global : Prop :=
  ∀ {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Fintype ι] [Nontrivial E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (b : OrthonormalBasis ι ℝ E)
    {V : E → ℝ}, Continuous V → Function.Even V →
    Integrable (fun x => Real.exp (-V x)) μ →
    ∀ {ε : ℝ}, 0 < ε →
    (∀ x y, ε / 8 * ‖x - y‖ ^ 2 ≤ (V x + V y) / 2 - V ((1 / 2 : ℝ) • (x + y))) →
    ∃ φ : E → ℝ, ConvexOn ℝ univ φ ∧ Function.Even φ ∧ ContDiff ℝ 1 φ ∧
      LipschitzWith (Real.toNNReal (16 / ε)) (gradient φ) ∧
      (∀ h z, WeakMomentBound.secondDiff φ h z ≤ 4 / ε * ‖h‖ ^ 2) ∧
      (∃ c > 0, ∃ d : ℝ, ∀ z, c * ‖z‖ - d ≤ φ z) ∧
      IsProbabilityMeasure (μ.withDensity (fun z => ENNReal.ofReal (Real.exp (-φ z)))) ∧
      Measure.map (gradient φ) (μ.withDensity (fun z => ENNReal.ofReal (Real.exp (-φ z)))) =
        CompactMomentVariational.normalizedSource μ V ∧ Function.Surjective (gradient φ)

public def H1_convex_grad_pos : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {φ : E → ℝ}, ConvexOn ℝ univ φ → Differentiable ℝ φ →
    ∀ {z : E}, DifferentiableAt ℝ (gradient φ) z →
    (fderiv ℝ (gradient φ) z).toLinearMap.IsPositive

public def H1_C11_ae_positive_MA : Prop :=
  ∀ {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Fintype ι] [DecidableEq ι]
    (μ : Measure E) [μ.IsAddHaarMeasure] (b : OrthonormalBasis ι ℝ E) {φ V : E → ℝ},
    ConvexOn ℝ univ φ → Differentiable ℝ φ →
    ∀ {L : ℝ≥0}, LipschitzWith L (gradient φ) →
    Function.Surjective (gradient φ) → Continuous V →
    Integrable (fun x => Real.exp (-V x)) μ →
    Measure.map (gradient φ) (μ.withDensity (fun z => ENNReal.ofReal (Real.exp (-φ z)))) =
      CompactMomentVariational.normalizedSource μ V →
    ∀ᵐ z ∂μ, DifferentiableAt ℝ (gradient φ) z ∧
      (LinearMap.toMatrix b.toBasis b.toBasis (fderiv ℝ (gradient φ) z).toLinearMap).PosDef ∧
      Real.log (fderiv ℝ (gradient φ) z).det =
        V (gradient φ z) + Real.log (∫ x, Real.exp (-V x) ∂μ) - φ z

public def H1_C11_ae_subsolution : Prop :=
  ∀ {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Fintype ι] [DecidableEq ι]
    (μ : Measure E) [μ.IsAddHaarMeasure] (b : OrthonormalBasis ι ℝ E) {φ V : E → ℝ},
    ConvexOn ℝ univ φ → Differentiable ℝ φ →
    ∀ {L : ℝ≥0}, LipschitzWith L (gradient φ) →
    Function.Surjective (gradient φ) → ConvexOn ℝ univ V →
    Differentiable ℝ V → Integrable (fun x => Real.exp (-V x)) μ →
    Measure.map (gradient φ) (μ.withDensity (fun z => ENNReal.ofReal (Real.exp (-φ z)))) =
      CompactMomentVariational.normalizedSource μ V →
    ∀ (h : E),
    ∀ᵐ z ∂μ, ⟪gradient V (gradient φ z), MomentLinearization.vectorDiff (gradient φ) h z⟫_ℝ ≤
      ((MomentLinearization.hessian b φ z)⁻¹ * MomentLinearization.matrixDiff (MomentLinearization.hessian b φ) h z).trace +
        WeakMomentBound.secondDiff φ h z

public def H1_compact_inverse_bounds : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) {K : Set (Matrix ι ι ℝ)},
    IsCompact K → (∀ M ∈ K, M.PosDef) →
    ∃ ell T Tm : ℝ, 0 < ell ∧ 0 ≤ T ∧ ∀ M ∈ K,
      (M⁻¹ - ell • (1 : Matrix ι ι ℝ)).PosSemidef ∧ (M⁻¹).trace ≤ T ∧ ‖M⁻¹‖ ≤ Tm

public def H1_C11_local_coefficients : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) {φ V : EuclideanSpace ℝ ι → ℝ},
    ConvexOn ℝ univ φ → ContDiff ℝ 1 φ →
    ∀ {L : ℝ≥0}, LipschitzWith L (gradient φ) →
    ContDiff ℝ 1 V → Integrable (fun x => Real.exp (-V x)) volume →
    ∀ {G : Set (EuclideanSpace ℝ ι)},
    (∀ x ∈ G, DifferentiableAt ℝ (gradient φ) x ∧
      (MomentLinearization.hessian b φ x).PosDef ∧ Real.log (MomentLinearization.hessian b φ x).det =
        V (gradient φ x) + Real.log (∫ x, Real.exp (-V x)) - φ x) →
    ∀ c : EuclideanSpace ℝ ι, ∃ ell T Tm B K R : ℝ, 0 < ell ∧ 0 ≤ T ∧ 0 ≤ B ∧ 0 ≤ K ∧ 0 < R ∧
      (∀ x ∈ G, x ∈ ball c R →
        ((MomentLinearization.hessian b φ x)⁻¹ - ell • (1 : Matrix ι ι ℝ)).PosSemidef ∧
          ((MomentLinearization.hessian b φ x)⁻¹).trace ≤ T ∧ ‖(MomentLinearization.hessian b φ x)⁻¹‖ ≤ Tm ∧
          ‖gradient V (gradient φ x)‖ ≤ B) ∧
      (∀ x ∈ G, x ∈ ball c R → ∀ y ∈ G, y ∈ ball c R →
        ((MomentLinearization.hessian b φ y)⁻¹ * (MomentLinearization.hessian b φ y - MomentLinearization.hessian b φ x)).trace ≤
          K * (dist x c + dist y c))

public def H1_difference_le_ae : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {g : E → ℝ} {L : ℝ≥0}, LipschitzWith L g →
    ∀ {Ω : Set E}, IsOpen Ω → Convex ℝ Ω → ∀ {e : E} {M : ℝ},
    (∀ᵐ x ∂μ, x ∈ Ω → DifferentiableAt ℝ g x ∧ fderiv ℝ g x e ≤ M) →
    ∀ {x : E} {a : ℝ}, 0 ≤ a → x ∈ Ω → x + a • e ∈ Ω →
    g (x + a • e) - g x ≤ M * a

public def H1_gradient_limit : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {φ : E → ℝ}, Differentiable ℝ φ → ∀ {x e : E},
    DifferentiableAt ℝ (gradient φ) x →
    Tendsto (fun t : ℝ => (φ (x + t • e) + φ (x - t • e) - 2 * φ x) / t ^ 2)
      (𝓝[≠] 0) (𝓝 (⟪(fderiv ℝ (gradient φ) x) e, e⟫_ℝ))

public def H1_exists_scaled_constants : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) {ell T Tm B : ℝ},
    0 < ell → 0 ≤ T → 0 ≤ B →
    ∃ (S : Finset (ι → ℝ)) (C rho : ℝ), 0 < C ∧ 0 < rho ∧ rho < 1 ∧
    (∀ (A H : Matrix ι ι ℝ) (d r : ℝ), (A - ell • (1 : Matrix ι ι ℝ)).PosSemidef → ‖A‖ ≤ Tm →
      H.IsHermitian → 0 ≤ d → 0 ≤ r → (A * H).trace ≤ r →
      (∀ e ∈ S, -d ≤ FiniteElliptic.quadratic H e) → ‖H‖ ≤ C * (d + r)) ∧
    ∀ (φ : EuclideanSpace ℝ ι → ℝ) (L : ℝ≥0) (A : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
      (β : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
      (G : Set (EuclideanSpace ℝ ι)) (c : EuclideanSpace ℝ ι) (s F r : ℝ),
      Differentiable ℝ φ → LipschitzWith L (gradient φ) →
      (∀ᵐ x ∂volume, x ∈ G) → (∀ x ∈ G, DifferentiableAt ℝ (gradient φ) x) →
      0 < s → s ≤ 1 → 0 ≤ F → 0 ≤ r →
      (∀ e ∈ S, s ^ 2 * ((L : ℝ) * ‖HessianCoordinates.vector b e‖ ^ 2) ≤ F) →
      (∀ x ∈ G, x ∈ closedBall c (s * ((Fintype.card ι : ℝ) / 2 + (2 * (Fintype.card ι : ℝ) + 1))) →
        (A x - ell • (1 : Matrix ι ι ℝ)).PosSemidef ∧ (A x).trace ≤ T ∧ ‖A x‖ ≤ Tm ∧ ‖β x‖ ≤ B) →
      (∀ x ∈ G, (DeficitQuotient.hessian b φ x).IsHermitian) →
      (∀ x ∈ G, x ∈ closedBall c (s * ((Fintype.card ι : ℝ) / 2 + (2 * (Fintype.card ι : ℝ) + 1))) →
        ∀ y ∈ G, y ∈ closedBall c (s * ((Fintype.card ι : ℝ) / 2 + (2 * (Fintype.card ι : ℝ) + 1))) →
        (A y * (DeficitQuotient.hessian b φ y - DeficitQuotient.hessian b φ x)).trace ≤ r) →
      (∀ h : EuclideanSpace ℝ ι, ∀ᵐ x ∂volume,
        ⟪β x, SecondDifference.vector (gradient φ) h x⟫_ℝ ≤
          (A x * (DeficitQuotient.hessian b φ (x + h) + DeficitQuotient.hessian b φ (x - h) -
            (2 : ℝ) • DeficitQuotient.hessian b φ x)).trace + SecondDifference.scalar φ h x) →
      InteriorOscillation.oscillation S (DeficitQuotient.hessian b φ) (ball c (s / 2) ∩ G) ≤
        rho * InteriorOscillation.oscillation S (DeficitQuotient.hessian b φ)
          (ball c (s * (((Fintype.card ι : ℝ) / 2 + (2 * (Fintype.card ι : ℝ) + 1)) + 1)) ∩ G) + rho * (F + r)

public def H1_osc_exists_bound : Prop :=
  ∀ {rho q U C : ℝ}, 0 ≤ rho → rho < 1 → 0 ≤ q → q < 1 → 0 ≤ U → 0 ≤ C →
    ∃ M theta : ℝ, 0 ≤ M ∧ 0 < theta ∧ theta < 1 ∧
      ∀ u : ℕ → ℝ, u 0 ≤ U → (∀ n, u (n + 1) ≤ rho * u n + C * q ^ n) →
        ∀ n, u n ≤ M * theta ^ n

public def H1_exists_continuous_extension : Prop :=
  ∀ {E F : Type} [MetricSpace E] [MetricSpace F] [CompleteSpace F]
    {G : Set E}, Dense G → ∀ (H : E → F),
    (∀ c : E, ∀ ε > 0, ∃ δ > 0, ∀ x ∈ G, dist x c < δ →
      ∀ y ∈ G, dist y c < δ → dist (H x) (H y) < ε) →
    ∃ A : E → F, Continuous A ∧ ∀ x ∈ G, A x = H x

public def H1_continuous_hessian_rep : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) {φ : EuclideanSpace ℝ ι → ℝ} {L : ℝ≥0},
    Differentiable ℝ φ → LipschitzWith L (gradient φ) →
    ∀ {A : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {β : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
      {G : Set (EuclideanSpace ℝ ι)},
    (∀ᵐ x ∂volume, x ∈ G) → (∀ x ∈ G, DifferentiableAt ℝ (gradient φ) x) →
    (∀ x ∈ G, (DeficitQuotient.hessian b φ x).IsHermitian) →
    (∀ c : EuclideanSpace ℝ ι, ∃ ell T Tm B K R : ℝ, 0 < ell ∧ 0 ≤ T ∧ 0 ≤ B ∧ 0 ≤ K ∧ 0 < R ∧
      (∀ x ∈ G, x ∈ ball c R →
        (A x - ell • (1 : Matrix ι ι ℝ)).PosSemidef ∧ (A x).trace ≤ T ∧ ‖A x‖ ≤ Tm ∧ ‖β x‖ ≤ B) ∧
      (∀ x ∈ G, x ∈ ball c R → ∀ y ∈ G, y ∈ ball c R →
        (A y * (DeficitQuotient.hessian b φ y - DeficitQuotient.hessian b φ x)).trace ≤
          K * (dist x c + dist y c))) →
    (∀ h : EuclideanSpace ℝ ι, ∀ᵐ x ∂volume,
      ⟪β x, SecondDifference.vector (gradient φ) h x⟫_ℝ ≤
        (A x * (DeficitQuotient.hessian b φ (x + h) + DeficitQuotient.hessian b φ (x - h) -
          (2 : ℝ) • DeficitQuotient.hessian b φ x)).trace + SecondDifference.scalar φ h x) →
    ∃ M : EuclideanSpace ℝ ι → Matrix ι ι ℝ, Continuous M ∧ ∀ x ∈ G, M x = DeficitQuotient.hessian b φ x

public def H1_contDiff_one_of_matrix_rep : Prop :=
  ∀ {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℝ E) {g : E → E} {L : ℝ≥0},
    LipschitzWith L g → ∀ {M : E → Matrix ι ι ℝ}, Continuous M →
    (∀ᵐ x ∂volume, DifferentiableAt ℝ g x ∧
      M x = LinearMap.toMatrix b.toBasis b.toBasis (fderiv ℝ g x).toLinearMap) →
    ContDiff ℝ 1 g

public def H1_contDiff_two_of_gradient : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {φ : E → ℝ}, Differentiable ℝ φ → ContDiff ℝ 1 (gradient φ) → ContDiff ℝ 2 φ

public def H1Spec : Prop :=
  H1_exists_C11_global ∧ H1_convex_grad_pos ∧ H1_C11_ae_positive_MA ∧
  H1_C11_ae_subsolution ∧ H1_compact_inverse_bounds ∧ H1_C11_local_coefficients ∧
  H1_difference_le_ae ∧ H1_gradient_limit ∧ H1_exists_scaled_constants ∧
  H1_osc_exists_bound ∧ H1_exists_continuous_extension ∧ H1_continuous_hessian_rep ∧
  H1_contDiff_one_of_matrix_rep ∧ H1_contDiff_two_of_gradient

public def H2_C2_positive_MA : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) {φ V : EuclideanSpace ℝ ι → ℝ},
    ConvexOn ℝ univ φ → ContDiff ℝ 2 φ →
    ∀ {L : ℝ≥0}, LipschitzWith L (gradient φ) →
    Function.Surjective (gradient φ) → Continuous V →
    Integrable (fun x => Real.exp (-V x)) volume →
    Measure.map (gradient φ) (volume.withDensity (fun z => ENNReal.ofReal (Real.exp (-φ z)))) =
      CompactMomentVariational.normalizedSource volume V →
    ∀ x, (MomentLinearization.hessian b φ x).PosDef ∧
      Real.log (fderiv ℝ (gradient φ) x).det =
        V (gradient φ x) + Real.log (∫ x, Real.exp (-V x)) - φ x

public def H2_grid_of_grid : Prop :=
  ∀ {E F : Type} [MetricSpace E] [MetricSpace F]
    {f : E → F} {q k a M R : ℝ}, 0 < q → q < 1 → 0 < k →
    0 < a → q ^ a = k → 0 ≤ M → 0 < R →
    (∀ N x y, dist x y ≤ R * q ^ N → dist (f x) (f y) ≤ M * k ^ N) →
    ∀ x y, dist x y ≤ R → dist (f x) (f y) ≤ (M / k) * (dist x y / R) ^ a

public def H2_operator_actual : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
    (τ : MatrixOperator.Space ι → Matrix ι ι ℝ)
    (hτ : ∀ i j, ContDiff ℝ ∞ (fun x => τ x i j)) (f : MatrixOperator.Space ι → ℝ),
    RealSmoothOperator.operator (MatrixOperator.principal τ hτ ++ MatrixOperator.drift) f =
      MatrixOperator.A τ f

public def H2_centered_even_mem_closure : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
    {φ V : MomentCoordinates.Space ι → ℝ} (hφ : ContDiff ℝ ∞ φ),
    ContDiff ℝ ∞ V → (∀ x, V (-x) = V x) →
    (∀ z, (MomentCoordinates.hess φ z).PosDef) →
    ∀ {c Z Λ m : ℝ} (hZ : 0 < Z)
    [IsFiniteMeasure (TargetCoordinates.targetMeasure volume V Z)]
    [Measure.IsOpenPosMeasure (TargetCoordinates.targetMeasure volume V Z)],
    (∀ x, m ≤ V x) → 0 ≤ Λ →
    (∀ z, (Λ • (1 : Matrix ι ι ℝ) - MomentCoordinates.hess φ z).PosSemidef) →
    (∀ z, Real.log (MomentCoordinates.hess φ z).det = V (MomentCoordinates.grad φ z) + c - φ z) →
    ∀ (Φ : MomentCoordinates.Space ι ≃ₜ MomentCoordinates.Space ι),
    (Φ : MomentCoordinates.Space ι → MomentCoordinates.Space ι) = MomentCoordinates.grad φ →
    ∀ (hInv : ContDiff ℝ ∞ (Φ.symm : MomentCoordinates.Space ι → MomentCoordinates.Space ι)),
    Measure.map (MomentCoordinates.grad φ) (TargetCoordinates.sourceMeasure volume φ) =
      TargetCoordinates.targetMeasure volume V Z →
    ∀ {F : MomentCoordinates.Space ι → ℝ} (hF : MemLp F 2 (TargetCoordinates.targetMeasure volume V Z)),
    (∀ x, F (-x) = F x) →
    (∫ x, F x ∂TargetCoordinates.targetMeasure volume V Z) = 0 →
    hF.toLp F ∈ closure ((RealSmoothOperator.squareRange (E := MomentCoordinates.Space ι)
      (TargetCoordinates.targetMeasure volume V Z)
      (MatrixOperator.principal (MomentOperator.tau Φ φ) (MomentKernel.smooth_tau hφ Φ hInv) ++
        MatrixOperator.drift)) : Set (Lp ℝ 2 (TargetCoordinates.targetMeasure volume V Z)))

public def H2_first_cs : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
    (μ : Measure (MomentCoordinates.Space ι)) [Measure.IsAddHaarMeasure μ]
    {φ V f ψ : MomentCoordinates.Space ι → ℝ},
    ContDiff ℝ ∞ φ → ContDiff ℝ ∞ V → ContDiff ℝ ∞ f → HasCompactSupport f →
    ContDiff ℝ ∞ ψ → (∀ z, (MomentCoordinates.hess φ z).PosDef) →
    (∀ x, (MomentCoordinates.hess ψ x).PosSemidef) →
    ∀ {c Z : ℝ}, 0 < Z → [IsFiniteMeasure (TargetCoordinates.targetMeasure μ V Z)] →
    (∀ z, Real.log (MomentCoordinates.hess φ z).det = V (MomentCoordinates.grad φ z) + c - φ z) →
    ∀ (Φ : MomentCoordinates.Space ι ≃ₜ MomentCoordinates.Space ι),
    (Φ : MomentCoordinates.Space ι → MomentCoordinates.Space ι) = MomentCoordinates.grad φ →
    ContDiff ℝ ∞ (Φ.symm : MomentCoordinates.Space ι → MomentCoordinates.Space ι) →
    Integrable (fun x => (MomentOperator.tau Φ φ x * MomentCoordinates.hess ψ x).trace)
      (TargetCoordinates.targetMeasure μ V Z) →
    (∫ x, ψ x * WeightedCalculus.divergence V MomentCoordinates.basis
      (FullTensor.wField Φ φ f) x ∂TargetCoordinates.targetMeasure μ V Z) ^ 2 ≤
      (∫ x, (MomentOperator.tau Φ φ x * MomentCoordinates.hess ψ x).trace
        ∂TargetCoordinates.targetMeasure μ V Z) *
      (∫ x, FullTensor.hEnergy Φ φ ψ f x ∂TargetCoordinates.targetMeasure μ V Z)

public def H2_second_cs : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
    (μ : Measure (MomentCoordinates.Space ι)) [Measure.IsAddHaarMeasure μ]
    {φ V f ψ : MomentCoordinates.Space ι → ℝ},
    ContDiff ℝ ∞ φ → ContDiff ℝ ∞ V → ContDiff ℝ ∞ f → HasCompactSupport f →
    ContDiff ℝ ∞ ψ → (∀ z, (MomentCoordinates.hess φ z).PosDef) →
    (∀ x, (MomentCoordinates.hess ψ x).PosSemidef) →
    ∀ {c Z q : ℝ}, 0 < Z → [IsFiniteMeasure (TargetCoordinates.targetMeasure μ V Z)] →
    (∀ z, Real.log (MomentCoordinates.hess φ z).det = V (MomentCoordinates.grad φ z) + c - φ z) →
    ∀ (Φ : MomentCoordinates.Space ι ≃ₜ MomentCoordinates.Space ι),
    (Φ : MomentCoordinates.Space ι → MomentCoordinates.Space ι) = MomentCoordinates.grad φ →
    ContDiff ℝ ∞ (Φ.symm : MomentCoordinates.Space ι → MomentCoordinates.Space ι) →
    Integrable ψ (TargetCoordinates.targetMeasure μ V Z) →
    (∀ x, (∑ i, x i * MomentCoordinates.pd i ψ x) = q * ψ x) →
    (∀ x i, (∑ j, MomentCoordinates.hess ψ x i j * x j) = (q - 1) * MomentCoordinates.pd i ψ x) →
    (q - 1) ^ 2 * (∫ x, ψ x * WeightedCalculus.divergence V MomentCoordinates.basis
      (FullTensor.wField Φ φ f) x ∂TargetCoordinates.targetMeasure μ V Z) ^ 2 ≤
      ((q - 1) * q * (∫ x, ψ x ∂TargetCoordinates.targetMeasure μ V Z)) *
      (∫ x, FullTensor.wEnergy ψ (FullTensor.wField Φ φ f) x
        ∂TargetCoordinates.targetMeasure μ V Z)

public def H2_homogeneous_trace_moment : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
    (μ : Measure (MomentCoordinates.Space ι)) [Measure.IsAddHaarMeasure μ]
    {φ V ψ : MomentCoordinates.Space ι → ℝ},
    ContDiff ℝ ∞ φ → ContDiff ℝ ∞ V → ContDiff ℝ ∞ ψ →
    (∀ z, (MomentCoordinates.hess φ z).PosDef) →
    ∀ {c Z q Λ : ℝ}, 0 < Z → 0 ≤ Λ →
    (∀ z, (Λ • (1 : Matrix ι ι ℝ) - MomentCoordinates.hess φ z).PosSemidef) →
    (∀ z, Real.log (MomentCoordinates.hess φ z).det = V (MomentCoordinates.grad φ z) + c - φ z) →
    ∀ (Φ : MomentCoordinates.Space ι ≃ₜ MomentCoordinates.Space ι),
    (Φ : MomentCoordinates.Space ι → MomentCoordinates.Space ι) = MomentCoordinates.grad φ →
    ContDiff ℝ ∞ (Φ.symm : MomentCoordinates.Space ι → MomentCoordinates.Space ι) →
    (∀ i, Integrable (MomentCoordinates.pd i ψ) (TargetCoordinates.targetMeasure μ V Z)) →
    (∀ i, Integrable (fun x => x i * MomentCoordinates.pd i ψ x) (TargetCoordinates.targetMeasure μ V Z)) →
    (∀ i j, Integrable (fun x => MomentCoordinates.hess ψ x i j) (TargetCoordinates.targetMeasure μ V Z)) →
    (∀ x, (∑ i, x i * MomentCoordinates.pd i ψ x) = q * ψ x) →
    Integrable (fun x => (MomentOperator.tau Φ φ x * MomentCoordinates.hess ψ x).trace)
      (TargetCoordinates.targetMeasure μ V Z) ∧
    (∫ x, (MomentOperator.tau Φ φ x * MomentCoordinates.hess ψ x).trace
      ∂TargetCoordinates.targetMeasure μ V Z) = q * (∫ x, ψ x ∂TargetCoordinates.targetMeasure μ V Z)

public def H2_discard_energy : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (μ : Measure (MomentCoordinates.Space ι)) [Measure.IsAddHaarMeasure μ]
    {φ V f : MomentCoordinates.Space ι → ℝ} (ψ : κ → MomentCoordinates.Space ι → ℝ),
    ContDiff ℝ ∞ φ → ContDiff ℝ ∞ V → ContDiff ℝ ∞ f → HasCompactSupport f →
    (∀ i, ContDiff ℝ ∞ (ψ i)) → (∀ z, (MomentCoordinates.hess φ z).PosDef) →
    (∀ x, (MomentCoordinates.hess V x - ∑ i, MomentCoordinates.hess (ψ i) x).PosSemidef) →
    ∀ {c Z : ℝ}, 0 < Z → [IsFiniteMeasure (TargetCoordinates.targetMeasure μ V Z)] →
    (∀ z, Real.log (MomentCoordinates.hess φ z).det = V (MomentCoordinates.grad φ z) + c - φ z) →
    ∀ (Φ : MomentCoordinates.Space ι ≃ₜ MomentCoordinates.Space ι),
    (Φ : MomentCoordinates.Space ι → MomentCoordinates.Space ι) = MomentCoordinates.grad φ →
    ContDiff ℝ ∞ (Φ.symm : MomentCoordinates.Space ι → MomentCoordinates.Space ι) →
    Measure.map (MomentCoordinates.grad φ) (TargetCoordinates.sourceMeasure μ φ) =
      TargetCoordinates.targetMeasure μ V Z →
    (∑ i, ((∫ x, FullTensor.hEnergy Φ φ (ψ i) f x ∂TargetCoordinates.targetMeasure μ V Z) +
      (∫ x, FullTensor.wEnergy (ψ i) (FullTensor.wField Φ φ f) x
        ∂TargetCoordinates.targetMeasure μ V Z))) ≤
      ∫ x, (WeightedCalculus.divergence V MomentCoordinates.basis
        (FullTensor.wField Φ φ f) x) ^ 2 ∂TargetCoordinates.targetMeasure μ V Z

public def H2_C2_local_holder : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) {φ V : EuclideanSpace ℝ ι → ℝ},
    ConvexOn ℝ univ φ → ContDiff ℝ 2 φ →
    ∀ {L : ℝ≥0}, LipschitzWith L (gradient φ) →
    Function.Surjective (gradient φ) → ConvexOn ℝ univ V →
    ContDiff ℝ 1 V → Integrable (fun x => Real.exp (-V x)) volume →
    Measure.map (gradient φ) (volume.withDensity (fun z => ENNReal.ofReal (Real.exp (-φ z)))) =
      CompactMomentVariational.normalizedSource volume V →
    ∀ c : EuclideanSpace ℝ ι, ∃ a C r : ℝ, 0 < a ∧ a < 1 ∧ 0 ≤ C ∧ 0 < r ∧
      ∀ x ∈ ball c r, ∀ y ∈ ball c r,
        dist (MomentLinearization.hessian b φ x) (MomentLinearization.hessian b φ y) ≤ C * dist x y ^ a

public def H2_C11_to_C2 : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι)) {φ V : EuclideanSpace ℝ ι → ℝ},
    ConvexOn ℝ univ φ → ContDiff ℝ 1 φ →
    ∀ {L : ℝ≥0}, LipschitzWith L (gradient φ) →
    Function.Surjective (gradient φ) → ConvexOn ℝ univ V →
    ContDiff ℝ 1 V → Integrable (fun x => Real.exp (-V x)) volume →
    Measure.map (gradient φ) (volume.withDensity (fun z => ENNReal.ofReal (Real.exp (-φ z)))) =
      CompactMomentVariational.normalizedSource volume V →
    ContDiff ℝ 2 φ

public def H2_square_double_divergence : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
    {φ V f : MomentCoordinates.Space ι → ℝ} (hφ : ContDiff ℝ ∞ φ),
    ContDiff ℝ ∞ V → ContDiff ℝ ∞ f →
    (∀ z, (MomentCoordinates.hess φ z).det ≠ 0) →
    ∀ {c : ℝ}, (∀ z, Real.log (MomentCoordinates.hess φ z).det = V (MomentCoordinates.grad φ z) + c - φ z) →
    ∀ (Φ : MomentCoordinates.Space ι ≃ₜ MomentCoordinates.Space ι),
    (Φ : MomentCoordinates.Space ι → MomentCoordinates.Space ι) = MomentCoordinates.grad φ →
    ∀ (hInv : ContDiff ℝ ∞ (Φ.symm : MomentCoordinates.Space ι → MomentCoordinates.Space ι)),
    RealSmoothOperator.operator (MatrixOperator.principal (MomentOperator.tau Φ φ)
      (MomentKernel.smooth_tau hφ Φ hInv) ++ MatrixOperator.drift)
      (RealSmoothOperator.operator (MatrixOperator.principal (MomentOperator.tau Φ φ)
        (MomentKernel.smooth_tau hφ Φ hInv) ++ MatrixOperator.drift) f - f) =
      WeightedCalculus.divergence V MomentCoordinates.basis (FullTensor.wField Φ φ f)

public def H2Spec : Prop :=
  H2_C2_positive_MA ∧ H2_grid_of_grid ∧ H2_operator_actual ∧ H2_centered_even_mem_closure ∧
  H2_first_cs ∧ H2_second_cs ∧ H2_homogeneous_trace_moment ∧ H2_discard_energy ∧
  H2_C2_local_holder ∧ H2_C11_to_C2 ∧ H2_square_double_divergence

end R2Specs

end OAI

namespace OMA.R_mo_222316_R2

/-- Hypothesis 1: C^{1,1} existence, Monge–Ampère positivity, ellipticity, and oscillation decay. -/
def H1 : Prop := OAI.H1Spec

/-- Hypothesis 2: C^{1,1} → C^2 bootstrap, grid Hölder, matrix operators, even closure, and dual energy. -/
def H2 : Prop := OAI.H1Spec → OAI.H2Spec

/-- Hypothesis 3: Soft-slab variance duality and the logarithmic Brunn–Minkowski theorem. -/
def H3 : Prop := OAI.H1Spec → OAI.H2Spec → OAI.LogBMProp

/-- Hypothesis 4: Deduction of the even log-concave radial-derivative correlation inequality
from the logarithmic Brunn–Minkowski theorem. -/
def H4 : Prop :=
  OAI.LogBMProp →
    ∀ (n : ℕ) (F G : EuclideanSpace ℝ (Fin n) → ℝ),
      ConvexOn ℝ Set.univ F → ConvexOn ℝ Set.univ G →
      (∀ x, F (-x) = F x) → (∀ x, G (-x) = G x) →
      ContDiff ℝ (⊤ : ℕ∞) F → ContDiff ℝ (⊤ : ℕ∞) G →
      MeasureTheory.Integrable (fun x => Real.exp (-F x) * Real.exp (-G x)) →
      MeasureTheory.Integrable (fun x => inner ℝ (gradient (fun y => Real.exp (-F y)) x) x * Real.exp (-G x)) →
      MeasureTheory.Integrable (fun x => inner ℝ (gradient (fun y => Real.exp (-G y)) x) x * Real.exp (-F x)) →
      MeasureTheory.Integrable (fun x => inner ℝ (gradient (fun y => Real.exp (-F y)) x) x * inner ℝ (gradient (fun y => Real.exp (-G y)) x) x) →
      (∫ x, inner ℝ (gradient (fun y => Real.exp (-F y)) x) x * Real.exp (-G x)) *
          (∫ x, inner ℝ (gradient (fun y => Real.exp (-G y)) x) x * Real.exp (-F x)) ≤
        (∫ x, inner ℝ (gradient (fun y => Real.exp (-F y)) x) x * inner ℝ (gradient (fun y => Real.exp (-G y)) x) x) *
          ∫ x, Real.exp (-F x) * Real.exp (-G x)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_222316.main :=
  fun h1 h2 h3 h4 => h4 (h3 h1 (h2 h1))

end OMA.R_mo_222316_R2
