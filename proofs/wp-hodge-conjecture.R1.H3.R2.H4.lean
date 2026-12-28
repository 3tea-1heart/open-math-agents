import OMAReductions.R_wp_hodge_conjecture_R1_H3_R2
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Normed.Module.Alternating.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Normed.Module.ContinuousInverse
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Convex.Measure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Off-diagonal periods on the graph of a conjugate linear system

-- Credit: @William7743
-- Statement: @Hennyrick. R1: @AnilAlapati. R1.H3.R2: @William7743.
-- The Stokes and chart arguments below keep their earlier credits.

Here H4 of R1.H3.R2 is proved directly in the period model. The
geometric splitting H2 and the affine detection H1 remain separate
inputs to the parent reduction. In particular no algebraic support for
an arbitrary primitive middle class is produced here.

The proof first pulls the test along the Segre map. On the second
factor, average by the unitary group. Each translate has the same
integral on the cycle. The scalar shifts used in the chord argument
avoid every real zero, so the homotopies are defined at every time.

For invariant alternating tensors we construct a single extension to
a larger vertical space, in the linear span of vertical pullbacks.
The key positivity test averages a contraction against its adjoint
extension. Reflection through the current line and through the center
of a projective chart kills the first vertical derivative of the
pulled-back invariant form at the center. This allows extension to a
larger projective factor while retaining the two tangential tests.

The two blocks in the larger factor join the first graph to the graph
of full conjugation. On the latter graph, the unit scalar on the second
block may be changed independently, recovering the desired bidegree.
Every comparison takes place on a compact carrier of one chain. The
output test is fixed before choosing the chain or that carrier.

The use of parametric integration and Stokes here is within Lean.
The linear algebra, the extension, and the homotopy calculations do
not require a formal Hodge decomposition or a Kunneth theorem.
-/

section

/-!
# Extending invariant alternating tensors by complex linear pullbacks
William7743, 22 December 2026

This lemma is motivated by H4 of the conjugate graph reduction R1.H3.R2.
It gives a single extension operator in every degree. It makes no
algebraicity assumption and does not prove the Hodge conjecture.
An invariant input can be recovered exactly by restriction.
-/

open scoped InnerProductSpace
open ContinuousLinearMap Set
noncomputable section
namespace GraphTransfer
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V]

abbrev GroupOf (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] := unitary (V →L[ℂ] V)

lemma same_norm {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f g : E →ₗ[ℂ] V) (h : ∀ x, ‖f x‖ = ‖g x‖) :
    ∃ U : GroupOf V, ∀ x, U.val (f x) = g x := by
  obtain ⟨s,hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  have back (y : LinearMap.range f) : f (s y) = y.val :=
    congrArg Subtype.val (LinearMap.congr_fun hs y)
  let L : f.range →ₗᵢ[ℂ] V :=
    { toLinearMap := g.comp s
      norm_map' := fun y => by
        change ‖g (s y)‖ = ‖y.val‖
        rw [← h,back] }
  let e := LinearIsometryEquiv.ofSurjective L.extend
    (LinearMap.surjective_of_injective (f := L.extend.toLinearMap) L.extend.injective)
  refine ⟨Unitary.linearIsometryEquiv.symm e,fun x => ?_⟩
  change L.extend (f.rangeRestrict x).val = g x
  rw [L.extend_apply]
  change g (s (f.rangeRestrict x)) = g x
  apply sub_eq_zero.mp
  rw [← map_sub,← norm_eq_zero,← h,map_sub,back]
  simp

lemma polar (C : V →L[ℂ] V) :
    ∃ (U : GroupOf V) (B : V →L[ℂ] V), (∀ x, C x = U.val (B (B x))) ∧
      ∀ x y, ⟪B x,y⟫_ℂ = ⟪x,B y⟫_ℂ := by
  let D := CFC.sqrt (star C * C)
  let B := CFC.sqrt D
  have dd : D * D = star C * C := CFC.sqrt_mul_sqrt_self _ (star_mul_self_nonneg C)
  have bb : B * B = D := CFC.sqrt_mul_sqrt_self _ (CFC.sqrt_nonneg _)
  have ds : D.adjoint = D := (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg _)).star_eq
  have bs : B.adjoint = B := (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg _)).star_eq
  have norm (x : V) : ‖D x‖ = ‖C x‖ := by
    have ip : ⟪D x,D x⟫_ℂ = ⟪C x,C x⟫_ℂ := by
      rw [← adjoint_inner_right,ds,← mul_apply_eq_comp D D x, dd, star_eq_adjoint,mul_apply_eq_comp,adjoint_inner_right]
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ),ip,← norm_eq_sqrt_re_inner]
  obtain ⟨U,hU⟩ := same_norm D.toLinearMap C.toLinearMap norm
  refine ⟨U,B,fun x => ?_,fun x y => ?_⟩
  · rw [← mul_apply_eq_comp B B x,bb]
    exact (hU x).symm
  · rw [← adjoint_inner_right,bs]

instance compact_group : CompactSpace (GroupOf V) := by
  apply isCompact_iff_compactSpace.mp
  apply (isCompact_closedBall (0 : V →L[ℂ] V) 1).of_isClosed_subset isClosed_unitary
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right]
  apply x.opNorm_le_bound zero_le_one
  intro y
  rw [x.norm_map_of_mem_unitary hx,one_mul]

end GraphTransfer
end

open scoped InnerProductSpace BigOperators
noncomputable section
namespace GraphTransfer
open ContinuousAlternatingMap

abbrev Alt (q : ℕ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E [⋀^Fin q]→L[ℝ] ℂ

variable {q : ℕ} {E J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype J]

structure Frame (J E : Type) [Fintype J] [NormedAddCommGroup E] [NormedSpace ℝ E] where
  v : J → E
  c : E → J → ℝ
  sum : ∀ x, ∑ i, c x i • v i = x

namespace Frame

variable (b : Frame J E)

lemma expand (A : Alt q E) (z : Fin q → E) :
    A z = ∑ r : Fin q → J, (∏ i, b.c (z i) (r i)) • A (b.v ∘ r) := by
  classical
  let M := A.toContinuousMultilinearMap.toMultilinearMap
  have eq : z = fun i => ∑ j, b.c (z i) j • b.v j := funext fun _ => (b.sum _).symm
  change M z = _
  conv_lhs => rw [eq]
  rw [M.map_sum (fun i j => b.c (z i) j • b.v j)]
  apply Finset.sum_congr rfl
  intro r _
  exact M.map_smul_univ (fun i => b.c (z i) (r i)) (b.v ∘ r)

def vals (q : ℕ) : Alt q E →ₗ[ℝ] ((Fin q → J) → ℂ) :=
  LinearMap.pi fun r => (ContinuousAlternatingMap.apply ℝ E ℂ (b.v ∘ r)).toLinearMap

lemma separate (q : ℕ) : Function.Injective (b.vals q) := by
  intro A B h
  apply ContinuousAlternatingMap.ext
  intro z
  rw [b.expand A z,b.expand B z]
  exact Finset.sum_congr rfl fun r _ => congrArg (_ • ·) (congrFun h r)

def dot (A : Alt q E) : Alt q E →ₗ[ℝ] ℝ :=
  ∑ r : Fin q → J, (innerₗ ℂ (A (b.v ∘ r))).comp
    (ContinuousAlternatingMap.apply ℝ E ℂ (b.v ∘ r)).toLinearMap

lemma dot_apply (A B : Alt q E) :
    b.dot A B = ∑ r : Fin q → J, ⟪A (b.v ∘ r), B (b.v ∘ r)⟫_ℝ := by
  rw [dot,LinearMap.sum_apply]
  rfl

lemma dot_nonneg (A : Alt q E) : 0 ≤ b.dot A A := by
  rw [dot_apply]
  exact Finset.sum_nonneg fun _ _ => real_inner_self_nonneg

lemma dot_pos {A : Alt q E} (h : A ≠ 0) : 0 < b.dot A A := by
  rw [dot_apply]
  have nz : b.vals q A ≠ b.vals q 0 := fun hh => h (b.separate q hh)
  obtain ⟨r,hr⟩ := Function.ne_iff.mp nz
  have ne : A (b.v ∘ r) ≠ 0 := hr
  exact Finset.sum_pos' (fun _ _ => real_inner_self_nonneg)
    ⟨r,Finset.mem_univ _,real_inner_self_pos.mpr ne⟩

lemma move (A B : Alt q E) (f : E →L[ℝ] E)
    (sym : ∀ i j, b.c (f (b.v i)) j = b.c (f (b.v j)) i) :
    b.dot A (B.compContinuousLinearMap f) = b.dot (A.compContinuousLinearMap f) B := by
  simp only [dot_apply,compContinuousLinearMap_apply]
  simp_rw [show ∀ r : Fin q → J, B (f ∘ b.v ∘ r) =
      ∑ t : Fin q → J, (∏ i, b.c (f (b.v (r i))) (t i)) • B (b.v ∘ t) from
    fun _ => b.expand B _,inner_sum,real_inner_smul_right]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [b.expand A (f ∘ b.v ∘ r),sum_inner]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [real_inner_smul_left]
  congr 1
  exact Finset.prod_congr rfl fun i _ => sym _ _

end Frame

def basisFrame (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : Frame (Fin (Module.finrank ℝ E)) E :=
  let b := Module.finBasis ℝ E
  ⟨b,fun x i => b.repr x i,b.sum_repr⟩

theorem alt_finite [FiniteDimensional ℝ E] (q : ℕ) : FiniteDimensional ℝ (Alt q E) :=
  FiniteDimensional.of_injective _ ((basisFrame E).separate q)

end GraphTransfer
end

open scoped InnerProductSpace
open ContinuousAlternatingMap
noncomputable section
namespace GraphTransfer

variable {H V W U : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] {q : ℕ}

def side (H : Type) [NormedAddCommGroup H] [NormedSpace ℝ H] (L : W →L[ℂ] V) :
    H × W →L[ℝ] H × V :=
  (ContinuousLinearMap.id ℝ H).prodMap (L.restrictScalars ℝ)

def along (L : W →L[ℂ] V) : Alt q (H × V) →L[ℝ] Alt q (H × W) :=
  compContinuousLinearMapCLM (side H L)

lemma along_apply (L : W →L[ℂ] V) (A : Alt q (H × V)) (v : Fin q → H × W) :
    along L A v = A (fun i => ((v i).1,L (v i).2)) := rfl

lemma along_comp (L : W →L[ℂ] V) (G : U →L[ℂ] W) (A : Alt q (H × V)) :
    along G (along L A) = along (L ∘L G) A := by
  apply ContinuousAlternatingMap.ext
  intro v
  rfl

@[simp]
lemma along_id (A : Alt q (H × V)) : along (ContinuousLinearMap.id ℂ V) A = A := by
  apply ContinuousAlternatingMap.ext
  intro v
  rfl

@[simp]
lemma along_one (A : Alt q (H × V)) : along (1 : V →L[ℂ] V) A = A := along_id A

variable [FiniteDimensional ℝ H] [FiniteDimensional ℂ V]

def cvFrame (H V : Type) [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℝ H] [FiniteDimensional ℂ V] :
    Frame (Fin (Module.finrank ℝ H) ⊕ Fin (Module.finrank ℝ V)) (H × V) := by
  let _ : InnerProductSpace ℝ V := InnerProductSpace.rclikeToReal ℂ V
  let B := Module.finBasis ℝ H
  let D := stdOrthonormalBasis ℝ V
  refine ⟨Sum.elim (fun i => (B i,0)) (fun i => (0,D i)),
    fun x => Sum.elim (fun i => B.repr x.1 i) (fun i => D.repr x.2 i),?_⟩
  intro x
  rw [Fintype.sum_sum_type]
  apply Prod.ext <;>
    simp [Prod.fst_sum,Prod.snd_sum, B.sum_repr,D.sum_repr]

lemma side_sym (B : V →L[ℂ] V) (hb : ∀ x y, ⟪B x,y⟫_ℂ = ⟪x,B y⟫_ℂ) :
    let b := cvFrame H V
    ∀ i j, b.c (side H B (b.v i)) j = b.c (side H B (b.v j)) i := by
  let _ : InnerProductSpace ℝ V := InnerProductSpace.rclikeToReal ℂ V
  intro b i j
  cases i <;> cases j <;>
    simp [b,cvFrame,side,Module.Basis.repr_self,Finsupp.single_apply,eq_comm]
  rw [OrthonormalBasis.repr_apply_apply,OrthonormalBasis.repr_apply_apply,
    real_inner_comm,real_inner_eq_re_inner ℂ,real_inner_eq_re_inner ℂ,hb]

def invariant (A : Alt q (H × V)) : Prop :=
  ∀ T : GroupOf V, along T.val A = A

theorem dot_nonneg_of_invariant {A : Alt q (H × V)} (ha : invariant A) (L : V →L[ℂ] V) :
    0 ≤ (cvFrame H V).dot A (along L A) := by
  obtain ⟨T,B,hb,sym⟩ := polar L
  have eq : along L A = along B (along B A) := by
    calc
      _ = along B (along B (along T.val A)) := by
        apply ContinuousAlternatingMap.ext
        intro v
        simp only [along_apply,hb]
      _ = _ := by rw [ha]
  rw [eq]
  change 0 ≤ (cvFrame H V).dot A ((along B A).compContinuousLinearMap (side H B))
  rw [Frame.move _ _ _ _ (side_sym B sym)]
  exact Frame.dot_nonneg _ _

end GraphTransfer
end

open MeasureTheory Set TopologicalSpace
noncomputable section
namespace GraphTransfer
variable (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

scoped instance gms : MeasurableSpace (GroupOf V) := borel _
scoped instance gborel : BorelSpace (GroupOf V) := ⟨rfl⟩

def whole : PositiveCompacts (GroupOf V) := ⟨⟨univ,isCompact_univ⟩,by simp⟩

def prob : Measure (GroupOf V) := Measure.haarMeasure (whole V)

instance ghaar : (prob V).IsHaarMeasure := by unfold prob; infer_instance

instance gprob : IsProbabilityMeasure (prob V) := ⟨Measure.haarMeasure_self (K₀ := whole V)⟩

lemma integrable_compact {K E : Type} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [OpensMeasurableSpace K] {μ : Measure K} [IsFiniteMeasure μ]
    [NormedAddCommGroup E] {f : K → E} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

end GraphTransfer
end

open MeasureTheory Set
noncomputable section
namespace GraphTransfer

variable {H V W U : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] {q : ℕ}

def pulls (q : ℕ) (H V W : Type) [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] :
    Submodule ℝ (Alt q (H × V) →L[ℝ] Alt q (H × W)) :=
  Submodule.span ℝ (range along)

lemma in_pulls (L : W →L[ℂ] V) : along L ∈ pulls q H V W :=
  Submodule.subset_span (mem_range_self L)

lemma pulls_comp {F : Alt q (H × V) →L[ℝ] Alt q (H × W)}
    {G : Alt q (H × W) →L[ℝ] Alt q (H × U)} (hG : G ∈ pulls q H W U)
    (hF : F ∈ pulls q H V W) : G.comp F ∈ pulls q H V U := by
  unfold pulls at hF hG
  induction hG using Submodule.span_induction with
  | mem G h =>
    obtain ⟨L,rfl⟩ := h
    induction hF using Submodule.span_induction with
    | mem F h =>
      obtain ⟨M,rfl⟩ := h
      have e : (along (H:=H) (q:=q) L).comp (along M) = along (M ∘L L) :=
        ContinuousLinearMap.ext fun _ => along_comp _ _ _
      rw [e]
      exact in_pulls _
    | zero => simp
    | add _ _ _ _ h k =>
      rw [ContinuousLinearMap.comp_add]
      exact Submodule.add_mem _ h k
    | smul a _ _ h =>
      rw [ContinuousLinearMap.comp_smul]
      exact Submodule.smul_mem _ a h
  | zero => simp
  | add _ _ _ _ h k =>
    rw [ContinuousLinearMap.add_comp]
    exact Submodule.add_mem _ h k
  | smul a _ _ h =>
    rw [ContinuousLinearMap.smul_comp]
    exact Submodule.smul_mem _ a h

variable [FiniteDimensional ℝ H] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

omit [FiniteDimensional ℝ H] in
lemma continuous_side : Continuous (side H : (W →L[ℂ] V) → _) := by
  let F : (W →L[ℂ] V) →ₗ[ℝ] (H × W →L[ℝ] H × V) :=
    { toFun := fun L => (0 : H →L[ℝ] H).prodMap (L.restrictScalars ℝ)
      map_add' := by intros; ext <;> simp
      map_smul' := by intros; ext <;> simp }
  have e : (side H : (W →L[ℂ] V) → _) = fun L => side H (0 : W →L[ℂ] V) + F L := by
    funext L
    ext <;> simp [side,F]
  rw [e]
  exact continuous_const.add F.continuous_of_finiteDimensional

omit [FiniteDimensional ℝ H] in
lemma continuous_along :
    Continuous (along (q:=q) (H:=H) : (W →L[ℂ] V) → _) :=
  ContinuousAlternatingMap.continuous_compContinuousLinearMapCLM.comp continuous_side

end GraphTransfer
end

open MeasureTheory Set
noncomputable section
namespace GraphTransfer

variable {E F K : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [OpensMeasurableSpace K]
  (μ : Measure K) [IsProbabilityMeasure μ] {f : K → E →L[ℝ] F}

lemma op_integral (P : Submodule ℝ (E →L[ℝ] F)) (cf : Continuous f) (h : ∀ t, f t ∈ P) :
    ∃ L ∈ P, ∀ x, L x = ∫ t, f t x ∂μ := by
  let J := Fin (Module.finrank ℝ E)
  let b : Module.Basis J ℝ E := Module.finBasis ℝ E
  let C : (E →L[ℝ] F) →ₗ[ℝ] (J → F) :=
    LinearMap.pi fun i => (ContinuousLinearMap.apply ℝ F (b i)).toLinearMap
  let g : K → J → F := fun t i => f t (b i)
  have cg : Continuous g := continuous_pi fun _ => cf.clm_apply continuous_const
  have hi : Integrable g μ := integrable_compact cg
  have hg : ∀ t, g t ∈ P.map C := fun t => ⟨f t,h t,rfl⟩
  have hc := (P.map C).closed_of_finiteDimensional
  obtain ⟨L,hL,hl⟩ := Convex.integral_mem (P.map C).convex hc
    (Filter.Eventually.of_forall hg) hi
  refine ⟨L,hL,fun x => ?_⟩
  let A : (J → F) →ₗ[ℝ] F := ∑ i, b.repr x i • LinearMap.proj i
  have eq (T : E →L[ℝ] F) : A (C T) = T x := by
    dsimp [A]
    rw [LinearMap.sum_apply]
    simp only [LinearMap.smul_apply,LinearMap.proj_apply]
    change (∑ i, b.repr x i • T (b i)) = _
    simp_rw [← map_smul,← _root_.map_sum,b.sum_repr]
  refine (eq L).symm.trans ?_
  change A.toContinuousLinearMap (C L) = _
  rw [hl, ← A.toContinuousLinearMap.integral_comp_comm hi]
  exact integral_congr_ae (Filter.Eventually.of_forall fun t => eq (f t))

end GraphTransfer
end

open MeasureTheory Set
noncomputable section
namespace GraphTransfer

variable {H V W U : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] {q : ℕ}

variable [FiniteDimensional ℝ H] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

local instance altFD {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (j : ℕ) : FiniteDimensional ℝ (Alt j E) := alt_finite j

def spin (R : W →L[ℂ] V) (T : GroupOf W) :
    Alt q (H × V) →L[ℝ] Alt q (H × W) := along (R ∘L (T⁻¹).val)

omit [FiniteDimensional ℝ H] in
lemma continuous_spin (R : W →L[ℂ] V) :
    Continuous (spin (H:=H) (q:=q) R) := by
  apply continuous_along.comp
  exact (ContinuousLinearMap.compL ℂ _ _ _ R).continuous.comp
    (continuous_subtype_val.comp continuous_inv)

lemma average_exists (R : W →L[ℂ] V) :
    ∃ L ∈ pulls q H V W, ∀ A, L A = ∫ T : GroupOf W, spin R T A ∂prob W := by
  refine op_integral (prob W) (pulls q H V W) (f:=spin (q:=q) (H:=H) R)
    (continuous_spin R) (fun T => ?_)
  exact in_pulls (H:=H) (q:=q) (R ∘L (T⁻¹).val)

def average (R : W →L[ℂ] V) : Alt q (H × V) →L[ℝ] Alt q (H × W) :=
  Classical.choose (average_exists (q:=q) (H:=H) R)

lemma average_pulls (R : W →L[ℂ] V) :
    average R ∈ pulls q H V W := (Classical.choose_spec (average_exists (q:=q) (H:=H) R)).1

lemma average_apply (R : W →L[ℂ] V) (A : Alt q (H × V)) :
    average R A = ∫ T : GroupOf W, spin R T A ∂prob W :=
  (Classical.choose_spec (average_exists (q:=q) (H:=H) R)).2 A

lemma invariant_average (R : W →L[ℂ] V) (A : Alt q (H × V)) :
    invariant (average R A) := by
  intro G
  have c : Continuous (fun T => spin R T A) := (continuous_spin R).clm_apply continuous_const
  have i : Integrable (fun T => spin R T A) (prob W) := integrable_compact c
  rw [average_apply,← ContinuousLinearMap.integral_comp_comm (along G.val) i]
  refine Eq.trans ?_ (integral_mul_left_eq_self (μ:=prob W)
    (fun T : GroupOf W => spin R T A) G⁻¹)
  apply integral_congr_ae
  refine Filter.Eventually.of_forall (fun T => ?_)
  dsimp only [spin]
  rw [mul_inv_rev,inv_inv]
  apply ContinuousAlternatingMap.ext
  intro v
  rfl

lemma average_fixed {A : Alt q (H × V)} (h : invariant A) :
    average (1 : V →L[ℂ] V) A = A := by
  rw [average_apply]
  have e (T : GroupOf V) : spin 1 T A = A := h T⁻¹
  simp_rw [e]
  simp

end GraphTransfer
end

open MeasureTheory Set
noncomputable section
namespace GraphTransfer

variable {H V W U : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] {q : ℕ}

variable [FiniteDimensional ℝ H] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

local instance transferFD1 {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [FiniteDimensional ℝ A] (r : ℕ) : FiniteDimensional ℝ (Alt r A) := altFD r

omit [FiniteDimensional ℝ H] in
lemma along_iso_invariant (D : V →ₗᵢ[ℂ] W) {B : Alt q (H × W)} (h : invariant B) :
    invariant (along D.toContinuousLinearMap B) := by
  intro T
  obtain ⟨R,hR⟩ := same_norm D.toLinearMap (D.toLinearMap.comp T.val.toLinearMap)
    (fun x => by
      change ‖D x‖ = ‖D (T.val x)‖
      rw [D.norm_map,D.norm_map,T.val.norm_map_of_mem_unitary T.property])
  calc
    _ = along D.toContinuousLinearMap (along R.val B) := by
      apply ContinuousAlternatingMap.ext
      intro v
      simp only [along_apply]
      congr 1
      exact funext fun i => Prod.ext rfl (hR _).symm
    _ = _ := by rw [h R]

def up (D : V →ₗᵢ[ℂ] W) : Alt q (H × V) →L[ℝ] Alt q (H × W) :=
  average D.toContinuousLinearMap.adjoint

def downUp (D : V →ₗᵢ[ℂ] W) : Alt q (H × V) →L[ℝ] Alt q (H × V) :=
  (along D.toContinuousLinearMap).comp (up D)

lemma downUp_pos (D : V →ₗᵢ[ℂ] W) {A : Alt q (H × V)} (h : invariant A) (ne : A ≠ 0) :
    0 < (cvFrame H V).dot A (downUp D A) := by
  let m := (cvFrame H V).dot A
  let R := D.toContinuousLinearMap.adjoint
  let L := m.toContinuousLinearMap.comp (along D.toContinuousLinearMap)
  let f := fun T : GroupOf W => spin R T A
  have cf : Continuous f := (continuous_spin R).clm_apply continuous_const
  have cg : Continuous (fun T => L (f T)) := L.continuous.comp cf
  have nonneg (T : GroupOf W) : 0 ≤ L (f T) := by
    change 0 ≤ m (along D.toContinuousLinearMap (along (R ∘L (T⁻¹).val) A))
    rw [along_comp]
    exact dot_nonneg_of_invariant h _
  have atOne : L (f 1) ≠ 0 := by
    change m (along D.toContinuousLinearMap
      (along (R ∘L ((1 : GroupOf W)⁻¹).val) A)) ≠ 0
    rw [inv_one]
    change m (along D.toContinuousLinearMap (along R A)) ≠ 0
    rw [along_comp,D.adjoint_comp_self,along_one]
    exact (Frame.dot_pos _ ne).ne'
  have s := integral_pos_of_integrable_nonneg_nonzero (μ:=prob W) cg
    (integrable_compact cg) nonneg atOne
  rw [L.integral_comp_comm (integrable_compact cf)] at s
  change 0 < L (average R A)
  rw [average_apply]
  exact s

lemma downUp_ne (D : V →ₗᵢ[ℂ] W) {A : Alt q (H × V)} (h : invariant A)
    (e : downUp D A = 0) : A = 0 := by
  by_contra ne
  have positive := downUp_pos D h ne
  rw [e,_root_.map_zero] at positive
  exact lt_irrefl _ positive

end GraphTransfer
end

open MeasureTheory Set
noncomputable section
namespace GraphTransfer

variable {H V W U : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [NormedAddCommGroup U] [InnerProductSpace ℂ U] {q : ℕ}

variable [FiniteDimensional ℝ H] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

local instance transferFD2 {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [FiniteDimensional ℝ A] (r : ℕ) : FiniteDimensional ℝ (Alt r A) := altFD r

def fixedOps (q : ℕ) (H V : Type) [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] :
    Submodule ℝ (Alt q (H × V) →L[ℝ] Alt q (H × V)) where
  carrier := {F | F ∈ pulls q H V V ∧ ∀ A, invariant (F A)}
  zero_mem' := ⟨Submodule.zero_mem _,fun _ _ => _root_.map_zero _⟩
  add_mem' := by
    rintro F G ⟨p,h⟩ ⟨r,g⟩
    refine ⟨Submodule.add_mem _ p r,fun A T => ?_⟩
    rw [_root_.add_apply,_root_.map_add,h A T,g A T]
  smul_mem' := by
    rintro a F ⟨p,h⟩
    refine ⟨Submodule.smul_mem _ a p,fun A T => ?_⟩
    rw [_root_.smul_apply,_root_.map_smul,h A T]

lemma solveCLM {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (P : Submodule ℝ (E →L[ℝ] E)) (T : E →L[ℝ] E)
    (stable : ∀ f ∈ P, T.comp f ∈ P)
    (ker : ∀ f ∈ P, ∀ a, T (f a) = 0 → f a = 0)
    {A : E →L[ℝ] E} (ha : A ∈ P) :
    ∃ f ∈ P, ∀ a, T (f a) = A a := by
  let M : P →ₗ[ℝ] P := (ContinuousLinearMap.compL ℝ E E E T).toLinearMap.restrict stable
  have inj : Function.Injective M := by
    apply (injective_iff_map_eq_zero _).mpr
    intro f e
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro a
    change f.val a = 0
    apply ker _ f.property
    exact congrArg (fun g : P => g.val a) e
  obtain ⟨f,hf⟩ := LinearMap.surjective_of_injective inj ⟨A,ha⟩
  exact ⟨f,f.property,fun a => congrArg (fun g : P => g.val a) hf⟩

lemma fixedOps_stable (D : V →ₗᵢ[ℂ] W) :
    ∀ f ∈ fixedOps q H V, (downUp D).comp f ∈ fixedOps q H V := by
  intro f hf
  have e : downUp D ∈ pulls q H V V := pulls_comp
    (in_pulls D.toContinuousLinearMap) (average_pulls D.toContinuousLinearMap.adjoint)
  refine ⟨pulls_comp e hf.1,fun A => ?_⟩
  exact along_iso_invariant D (invariant_average D.toContinuousLinearMap.adjoint (f A))

lemma fixedOps_solution (D : V →ₗᵢ[ℂ] W) :
    ∃ f ∈ fixedOps q H V, ∀ A, downUp D (f A) = average (1 : V →L[ℂ] V) A := by
  apply solveCLM (fixedOps q H V) (downUp D) (fixedOps_stable D)
  · intro f hf A
    exact downUp_ne D (hf.2 A)
  · exact ⟨average_pulls (1 : V →L[ℂ] V),invariant_average 1⟩

theorem lift_invariant (q : ℕ) (H : Type) [NormedAddCommGroup H] [NormedSpace ℝ H]
    [FiniteDimensional ℝ H] (D : V →ₗᵢ[ℂ] W) :
    ∃ L : Alt q (H × V) →L[ℝ] Alt q (H × W),
      L ∈ pulls q H V W ∧ (∀ A, invariant (L A)) ∧
      ∀ A, invariant A → along D.toContinuousLinearMap (L A) = A := by
  obtain ⟨F,hF,e⟩ := fixedOps_solution (q:=q) (H:=H) D
  have p : up D ∈ pulls q H V W := average_pulls D.toContinuousLinearMap.adjoint
  refine ⟨(up D).comp F,pulls_comp p hF.1,fun A => ?_,fun A h => ?_⟩
  · exact invariant_average D.toContinuousLinearMap.adjoint (F A)
  · exact (e A).trans (average_fixed h)

end GraphTransfer
end

end

section

open MeasureTheory Set Filter Metric
open scoped Topology ContDiff
noncomputable section
namespace GraphTransfer
variable {E F G K : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [OpensMeasurableSpace K]
  {μ : Measure K} [IsFiniteMeasure μ] {f : E × G → F} {p : K → G}

def firstD (f : E × G → F) (x : E × G) :=
  fderiv ℝ (fun y => f (y,x.2)) x.1

omit [FiniteDimensional ℝ E] [CompleteSpace F] in
lemma smooth_firstD (df : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (firstD f) := by
  have h : ContDiff ℝ ∞ (Function.uncurry (fun (x : E × G) (y : E) => f (y,x.2))) := by
    exact df.comp (contDiff_snd.prodMk contDiff_fst.snd)
  exact h.fderiv contDiff_fst (by simp)

lemma param_d (df : ContDiff ℝ ∞ f) (cp : Continuous p) (μ : Measure K)
    [IsFiniteMeasure μ] (x : E) :
    HasFDerivAt (fun y => ∫ t, f (y,p t) ∂μ) (∫ t, firstD f (x,p t) ∂μ) x := by
  let A := fun y t => f (y,p t)
  let B := fun y t => firstD f (y,p t)
  have d := smooth_firstD df
  have cc (y : E) : Continuous (A y) := df.continuous.comp (continuous_const.prodMk cp)
  have cb (y : E) : Continuous (B y) := d.continuous.comp (continuous_const.prodMk cp)
  have cpct := (isCompact_closedBall x 1).prod (isCompact_univ (X:=K))
  have bnd : Continuous (fun r : E × K => B r.1 r.2) :=
    d.continuous.comp (continuous_fst.prodMk (cp.comp continuous_snd))
  obtain ⟨M,hM⟩ := cpct.exists_bound_of_continuousOn bnd.continuousOn
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F:=A) (F':=B) (bound:=fun _ => M)
    (closedBall_mem_nhds _ zero_lt_one)
    (Eventually.of_forall fun y => (integrable_compact (cc y)).aestronglyMeasurable)
    (integrable_compact (cc x)) (integrable_compact (cb x)).aestronglyMeasurable
    (Eventually.of_forall fun t y hy => hM (y,t) ⟨hy,mem_univ _⟩)
    (integrable_const _) ?_
  refine Eventually.of_forall fun t y _ => ?_
  have h : ContDiff ℝ ∞ (fun z : E => f (z,p t)) := df.comp (contDiff_id.prodMk contDiff_const)
  exact (h.differentiable (by simp) y).hasFDerivAt

lemma param_smooth (df : ContDiff ℝ ∞ f) (cp : Continuous p) (μ : Measure K)
    [IsFiniteMeasure μ] : ContDiff ℝ ∞ (fun y => ∫ t, f (y,p t) ∂μ) := by
  apply contDiff_infty.mpr
  intro n
  induction n generalizing F with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun x => (param_d df cp μ x).continuousAt
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
    refine ⟨fun x => (param_d df cp μ x).differentiableAt,by simp,?_⟩
    have e : fderiv ℝ (fun y => ∫ t, f (y,p t) ∂μ) =
        fun x => ∫ t, firstD f (x,p t) ∂μ := funext fun x => (param_d df cp μ x).fderiv
    rw [e]
    exact ih (smooth_firstD df)

end GraphTransfer
end

open OMA.S_wp_hodge_conjecture MeasureTheory Set Filter
open scoped Topology ContDiff
noncomputable section
namespace GraphTransfer

variable {q : ℕ}
variable {E D B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup B] [NormedSpace ℝ B]

-- Evaluation induction reused from the earlier simplex Stokes verification.
lemma eval_smooth {n : ℕ} {U E : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {r : WithTop ℕ∞}
    {η : U → E [⋀^Fin n]→L[ℝ] ℂ} {v : U → Fin n → E}
    (hη : ContDiff ℝ r η) (hv : ∀ i, ContDiff ℝ r (fun x => v x i)) :
    ContDiff ℝ r (fun x => η x (v x)) := by
  induction n with
  | zero =>
    have eq : (fun x => η x (v x)) = fun x => η x 0 := by
      funext x
      rw [Subsingleton.elim (v x) 0]
    rw [eq]
    exact (ContinuousAlternatingMap.apply ℝ E ℂ (0 : Fin 0 → E)).contDiff.comp hη
  | succ n ih =>
    let l := (ContinuousAlternatingMap.curryLeftLI
      (𝕜 := ℝ) (E := E) (F := ℂ) (n := n)).toContinuousLinearMap
    have h := ih (v := fun x => Fin.tail (v x))
      ((l.contDiff.comp hη).clm_apply (hv 0)) (fun i => hv i.succ)
    have eq : (fun x => η x (v x)) =
        fun x => (l (η x) (v x 0)) (Fin.tail (v x)) := by
      funext x
      change η x (v x) = η x (Fin.cons (v x 0) (Fin.tail (v x)))
      rw [Fin.cons_self_tail]
    rw [eq]
    exact h

theorem from_evaluations [FiniteDimensional ℝ E] {r : ℕ∞ω} {a : D → E [⋀^Fin q]→L[ℝ] ℂ}
    (s : ∀ v, ContDiff ℝ r (fun x => a x v)) : ContDiff ℝ r a := by
  let I := Fin (Module.finrank ℝ E)
  let b : Module.Basis I ℝ E := Module.finBasis ℝ E
  let L : (E [⋀^Fin q]→L[ℝ] ℂ) →ₗ[ℝ] ((Fin q → I) → ℂ) :=
    LinearMap.pi (fun v => (ContinuousAlternatingMap.apply ℝ E ℂ (fun i => b (v i))).toLinearMap)
  have inj : Function.Injective L := by
    intro u v he
    apply ContinuousAlternatingMap.toAlternatingMap_injective
    apply b.ext_alternating
    intro w _
    exact congrFun he w
  obtain ⟨G,hG⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  have cd : ContDiff ℝ r (fun x => L (a x)) :=
    contDiff_pi.mpr (fun w => s (fun i => b (w i)))
  have eq : a = G.toContinuousLinearMap ∘ (fun x => L (a x)) := by
    funext x
    exact (DFunLike.congr_fun hG (a x)).symm
  rw [eq]
  exact G.toContinuousLinearMap.contDiff.comp cd

def back (f : E → D) (a : AmbientForm D q) : AmbientForm E q :=
  fun x => (a (f x)).compContinuousLinearMap (fderiv ℝ f x)

lemma back_apply (f : E → D) (a : AmbientForm D q) (x : E) (v : Fin q → E) :
    back f a x v = a (f x) (fun i => fderiv ℝ f x (v i)) := rfl

theorem back_smooth [FiniteDimensional ℝ E] {f : E → D} (df : ContDiff ℝ ∞ f)
    {a : AmbientForm D q} (h : ContDiff ℝ ∞ a) : ContDiff ℝ ∞ (back f a) := by
  apply from_evaluations
  intro v
  have d : ContDiff ℝ ∞ (fderiv ℝ f) := df.fderiv_right (by simp)
  exact eval_smooth (v := fun x i => fderiv ℝ f x (v i)) (h.comp df)
    (fun i => d.clm_apply contDiff_const)

theorem back_comp {f : E → D} {g : D → B} (a : AmbientForm B q) {x : E}
    (df : DifferentiableAt ℝ f x) (dg : DifferentiableAt ℝ g (f x)) :
    back (g ∘ f) a x = back f (back g a) x := by
  unfold back
  rw [fderiv_comp x dg df]
  rfl

theorem back_eq {f g : E → D} (a : AmbientForm D q) {x : E} (h : f =ᶠ[𝓝 x] g) :
    back f a x = back g a x := by
  simp only [back,h.self_of_nhds,h.fderiv_eq]

theorem param_back [FiniteDimensional ℝ E] {F : E × B → D} (df : ContDiff ℝ ∞ F)
    {a : AmbientForm D q} (h : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ (fun x : E × B => back (fun y => F (y,x.2)) a x.1) := by
  apply from_evaluations
  intro v
  exact eval_smooth (v := fun x i => firstD F x (v i)) (h.comp df)
    (fun i => (smooth_firstD df).clm_apply contDiff_const)

end GraphTransfer
end

end

section

open OMA.S_wp_hodge_conjecture Set MeasureTheory Filter ContinuousAlternatingMap
open scoped ContDiff
noncomputable section
namespace GraphTransfer

local instance transferFD3 {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [FiniteDimensional ℝ A] (r : ℕ) : FiniteDimensional ℝ (Alt r A) := alt_finite r

variable {q : ℕ} {E G K : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [OpensMeasurableSpace K]
  (μ : Measure K) [IsFiniteMeasure μ] {f : E × G → Alt q E} {p : K → G}

def mean (p : K → G) (f : E × G → Alt q E) : AmbientForm E q :=
  fun x => ∫ t, f (x,p t) ∂μ

lemma mean_apply (df : ContDiff ℝ ∞ f) (cp : Continuous p)
    (x : E) (v : Fin q → E) :
    mean μ p f x v = ∫ t, f (x,p t) v ∂μ := by
  have c : Continuous (fun t => f (x,p t)) := df.continuous.comp (continuous_const.prodMk cp)
  exact ((ContinuousAlternatingMap.apply ℝ E ℂ v).integral_comp_comm
    (μ:=μ) (integrable_compact c)).symm

lemma dmean_apply (df : ContDiff ℝ ∞ f) (cp : Continuous p)
    (x : E) (v : Fin (q+1) → E) :
    extDeriv (mean μ p f) x v = ∫ t, extDeriv (fun y => f (y,p t)) x v ∂μ := by
  have c : Continuous (fun t => firstD f (x,p t)) :=
    (smooth_firstD df).continuous.comp (continuous_const.prodMk cp)
  let L : (E →L[ℝ] Alt q E) →L[ℝ] ℂ :=
    (ContinuousAlternatingMap.apply ℝ E ℂ v).comp (alternatizeUncurryFinCLM ℝ E ℂ)
  have d : fderiv ℝ (mean μ p f) x = ∫ t, firstD f (x,p t) ∂μ := (param_d df cp μ x).fderiv
  change L (fderiv ℝ (mean μ p f) x) = ∫ t, L (firstD f (x,p t)) ∂μ
  rw [d, L.integral_comp_comm (integrable_compact c)]

lemma mean_character (df : ContDiff ℝ ∞ f) (cp : Continuous p)
    (x : E) (v w : Fin q → E) (a : ℂ)
    (h : ∀ t, f (x,p t) v = a * f (x,p t) w) :
    mean μ p f x v = a * mean μ p f x w := by
  rw [mean_apply μ df cp,mean_apply μ df cp,← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall h)

lemma dmean_zero (df : ContDiff ℝ ∞ f) (cp : Continuous p)
    (x : E) (v : Fin (q+1) → E)
    (h : ∀ t, extDeriv (fun y => f (y,p t)) x v = 0) :
    extDeriv (mean μ p f) x v = 0 := by
  rw [dmean_apply μ df cp]
  simp_rw [h]
  simp

end GraphTransfer
end

open Set Filter
open scoped ContDiff Manifold Topology
noncomputable section
namespace GraphTransfer

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem extend_glued {s : Set E} (cs : IsClosed s) (f : E → F)
    (H : ∀ x ∈ s, ∃ U ∈ 𝓝 x, ∃ g : E → F,
      ContDiffOn ℝ ∞ g U ∧ ∀ y ∈ U, y ∈ s → g y = f y) :
    ∃ g : E → F, ContDiff ℝ ∞ g ∧ Set.EqOn g f s := by
  let t := fun y : E => {z : F | y ∈ s → z = f y}
  have ct : ∀ y, Convex ℝ (t y) := by
    intro y
    by_cases h : y ∈ s
    · simpa [t,h] using (convex_singleton (𝕜:=ℝ) (f y))
    · simpa [t,h] using (convex_univ : Convex ℝ (univ : Set F))
  have loc : ∀ x : E, ∃ U ∈ 𝓝 x, ∃ g : E → F,
      ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ g U ∧ ∀ y ∈ U, g y ∈ t y := by
    intro x
    by_cases h : x ∈ s
    · obtain ⟨U,a,g,b,c⟩ := H x h
      exact ⟨U,a,g,b.contMDiffOn,c⟩
    · exact ⟨sᶜ,cs.isOpen_compl.mem_nhds h,fun _ => 0,contMDiffOn_const,
        fun y hy m => False.elim (hy m)⟩
  obtain ⟨g,eg⟩ := exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ,E) ct loc
  exact ⟨g,g.contMDiff.contDiff,fun y hy => eg y hy⟩

end GraphTransfer
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter
open scoped Topology ContDiff
noncomputable section
namespace GraphTransfer

variable {q a b : ℕ} {E F P Q : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup P] [NormedSpace ℂ P] [NormedAddCommGroup Q] [NormedSpace ℂ Q]
  {x : E} {R : P → E} {S : Q → F}

structure Jet (a b : ℕ) (form : AmbientForm E q) (x : E) (R : P → E) : Prop where
  closed : ∀ v : Fin (q+1) → P, extDeriv form x (fun i => R (v i)) = 0
  pure : ∀ z : ℂ, ‖z‖ = 1 → ∀ v : Fin q → P,
    form x (fun i => R (z • v i)) = (z ^ a * (star z) ^ b) * form x (fun i => R (v i))

lemma Jet.total {form : AmbientForm E q} {D : Q → E} (j : Jet a b form x D)
    (h : ∀ v : P, ∃ w : Q, ∀ z : ℂ, ‖z‖ = 1 → R (z • v) = D (z • w)) :
    Jet a b form x R := by
  choose w hw using h
  have eq (v : P) : R v = D (w v) := by simpa using hw v 1 norm_one
  constructor
  · intro v
    simp_rw [eq]
    exact j.closed _
  · intro z hz v
    simp_rw [fun i => hw (v i) z hz,eq]
    exact j.pure z hz _

lemma Jet.pull {form : AmbientForm F q} {f : E → F} (j : Jet a b form (f x) S)
    (df : ContDiffAt ℝ ∞ f x) (dform : DifferentiableAt ℝ form (f x))
    (lift : ∀ v : P, ∃ w : Q, ∀ z : ℂ, ‖z‖ = 1 →
      fderiv ℝ f x (R (z • v)) = S (z • w)) :
    Jet a b (back f form) x R := by
  have t : Jet a b form (f x) (fun v => fderiv ℝ f x (R v)) := j.total lift
  constructor
  · intro v
    unfold back
    rw [extDeriv_pullback dform df (by simp; decide)]
    exact t.closed v
  · exact t.pure

lemma Jet.smul {form : AmbientForm E q} (j : Jet a b form x R) (c : ℝ) :
    Jet a b (c • form) x R := by
  constructor
  · intro v
    rw [extDeriv_smul,ContinuousAlternatingMap.smul_apply,j.closed,smul_zero]
  · intro z hz v
    rw [Pi.smul_apply,ContinuousAlternatingMap.smul_apply,
      ContinuousAlternatingMap.smul_apply,j.pure z hz, mul_smul_comm]

lemma Jet.add {form η : AmbientForm E q} (j : Jet a b form x R) (k : Jet a b η x R)
    (h : DifferentiableAt ℝ form x) (g : DifferentiableAt ℝ η x) :
    Jet a b (form + η) x R := by
  constructor
  · intro v
    rw [extDeriv_add h g,ContinuousAlternatingMap.add_apply,j.closed,k.closed,add_zero]
  · intro z hz v
    rw [Pi.add_apply,ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.add_apply,j.pure z hz,k.pure z hz,mul_add]

lemma Jet.zero : Jet a b (0 : AmbientForm E q) x R := by
  constructor
  · intro v
    have z : extDeriv (0 : AmbientForm E q) x = 0 := by
      simpa only [zero_smul] using (extDeriv_smul (x:=x) (0:ℝ) (0 : AmbientForm E q))
    rw [z]
    rfl
  · intros; simp

theorem jet_from_test {n d k : ℕ} {X : Set (HSpace n)} {form : AmbientForm (HSpace n) (2*k)}
    (t : OffDiagonalTest X d k form) :
    ∃ a b : ℕ, a+b=2*k ∧ a≠b ∧
      ∀ {U : Set (HChartSpace d)} {g : HChartSpace d → (Fin (n+1) → ℂ)},
        HolLiftInto X U g → ∀ u ∈ U,
          Jet a b form (projPt (g u)) (fderiv ℝ (fun y => projPt (g y)) u) := by
  obtain ⟨_,a,b,h,ne,t'⟩ := t
  exact ⟨a,b,h,ne,fun {_} {_} l u hu => ⟨(t' _ _ l u hu).1,(t' _ _ l u hu).2⟩⟩

end GraphTransfer
end

open OMA.S_wp_hodge_conjecture Set Filter
open scoped Topology ContDiff
noncomputable section
namespace GraphTransfer

variable {q a b : ℕ} {E F P Q : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup P] [NormedSpace ℂ P] [NormedAddCommGroup Q] [NormedSpace ℂ Q]
  {x : E} {R : P → E} {S : Q → F}

variable {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]

def flat (A : E → Alt q (E × V)) : AmbientForm (E × V) q := fun z => A z.1

def mixed (R : P → E) : (P × V) → E × V := fun v => (R v.1,v.2)

lemma flat_along {A : E → Alt q (E × V)} (s : ContDiff ℝ ∞ A)
    (j : Jet a b (flat A) (x,0) (mixed R)) (L : W →L[ℂ] V) :
    Jet a b (flat (fun y => along L (A y))) (x,0) (mixed R) := by
  let f := side E L
  have e : flat (fun y => along L (A y)) = back f (flat A) := by
    funext z
    rw [back, f.fderiv]
    rfl
  rw [e]
  have p : f (x,0) = (x,0) := by simp [f,side]
  have j' : Jet a b (flat A) (f (x,0)) (mixed R) := p.symm ▸ j
  apply Jet.pull (f:=f) (S:=mixed R) j' f.contDiff.contDiffAt
  · exact ((s.comp contDiff_fst).differentiable (by simp)) _
  · intro v
    refine ⟨(v.1,L v.2),fun z _ => ?_⟩
    rw [f.fderiv]
    exact Prod.ext rfl (map_smul L z v.2)

lemma flat_extend {A : E → Alt q (E × V)} (s : ContDiff ℝ ∞ A)
    (j : Jet a b (flat A) (x,0) (mixed R))
    {L : Alt q (E × V) →L[ℝ] Alt q (E × W)} (h : L ∈ pulls q E V W) :
    Jet a b (flat (fun y => L (A y))) (x,0) (mixed R) := by
  unfold pulls at h
  induction h using Submodule.span_induction with
  | mem F h =>
    obtain ⟨D,rfl⟩ := h
    exact flat_along s j D
  | zero => exact Jet.zero
  | add F G _ _ ih jh =>
    exact ih.add jh (((F.contDiff.comp s).comp contDiff_fst).differentiable (by simp) _)
      (((G.contDiff.comp s).comp contDiff_fst).differentiable (by simp) _)
  | smul c F _ ih => exact ih.smul c

/-- Eliminate dependence on the vertical point when the pulled form is even in that point.
    Only the jet at the zero section is asserted. -/
lemma der_even {f : E × V → F} (h : DifferentiableAt ℝ f (x,0))
    (sym : ∀ t : E × V, f (t.1,-t.2) = f t) :
    fderiv ℝ (fun t : E × V => f (t.1,0)) (x,0) = fderiv ℝ f (x,0) := by
  let r := (ContinuousLinearMap.id ℝ E).prodMap (-ContinuousLinearMap.id ℝ V)
  let s := (ContinuousLinearMap.id ℝ E).prodMap (0 : V →L[ℝ] V)
  have hr : r (x,0) = (x,0) := by simp [r]
  have hs : s (x,0) = (x,0) := by simp [s]
  have comp (L : E × V →L[ℝ] E × V) (e : L (x,0) = (x,0)) :
      fderiv ℝ (f ∘ L) (x,0) = (fderiv ℝ f (x,0)).comp L := by
    rw [fderiv_comp _ (by rwa [e]) (L.differentiableAt),e,L.fderiv]
  have hr' := comp r hr
  rw [show f ∘ r = f from funext sym] at hr'
  change fderiv ℝ (f ∘ s) (x,0) = _
  rw [comp s hs]
  let D := fderiv ℝ f (x,0)
  apply ContinuousLinearMap.ext
  intro v
  have eq : D v = D (r v) := DFunLike.congr_fun hr' v
  have e : s v + s v = v + r v := by ext <;> simp [s,r]
  have b : D (s v) + D (s v) = D v + D v := by rw [← map_add,e,map_add,← eq]
  change D (s v) = D v
  exact (smul_right_injective F (two_ne_zero (α:=ℝ))) (by simpa only [two_smul] using b)

lemma jet_flat_iff {form : AmbientForm (E × V) q} (h : DifferentiableAt ℝ form (x,0))
    (sym : ∀ t : E × V, form (t.1,-t.2) = form t) (R : P → E × V) :
    Jet a b (flat (fun y => form (y,0))) (x,0) R ↔ Jet a b form (x,0) R := by
  have d : extDeriv (flat (fun y => form (y,0))) (x,0) = extDeriv form (x,0) := by
    unfold extDeriv flat
    rw [der_even h sym]
  exact ⟨fun j => ⟨fun v => d ▸ j.closed v,j.pure⟩,
    fun j => ⟨fun v => d.symm ▸ j.closed v,j.pure⟩⟩

end GraphTransfer
end

end

section

open Set Filter
open scoped InnerProductSpace Topology ContDiff ComplexConjugate
noncomputable section
namespace GraphTransfer
variable {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]

abbrev Ops (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] := V →L[ℂ] V

/-- Orthogonal projector onto a line, written with the convention that the
    inner product is complex linear in its second argument. -/
def ray (u : V) : Ops V :=
  (⟪u,u⟫_ℂ)⁻¹ • (innerSL ℂ u).smulRight u

lemma ray_apply (u x : V) : ray u x = ((⟪u,u⟫_ℂ)⁻¹ * ⟪u,x⟫_ℂ) • u := by
  simp [ray,smul_smul]

@[simp]
lemma ray_self (u : V) : ray u u = u := by
  by_cases h : u = 0
  · simp [h]
  rw [ray_apply,inv_mul_cancel₀ (inner_self_ne_zero.mpr h),one_smul]

lemma ray_scale {a : ℂ} (ha : a ≠ 0) (u : V) : ray (a • u) = ray u := by
  by_cases hu : u = 0
  · simp [hu]
  have e : ⟪u,u⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr hu
  have c : conj a ≠ 0 := by simpa using ha
  apply ContinuousLinearMap.ext
  intro x
  simp only [ray_apply,inner_smul_left,inner_smul_right,smul_smul]
  congr 1
  field_simp

lemma ray_mem (u v : V) : ray u v ∈ ℂ ∙ u := by
  rw [ray_apply]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

lemma ray_perp (u v : V) : v - ray u v ∈ (ℂ ∙ u)ᗮ := by
  by_cases hu : u = 0
  · simp [hu]
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right,inner_sub_right,ray_apply,inner_smul_right]
  have e : ⟪u,u⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr hu
  field_simp
  ring

variable [FiniteDimensional ℂ V]

lemma opsAt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
    {F : E → Ops V} (h : ∀ v : V, ContDiffAt ℝ ∞ (fun y => F y v) x) :
    ContDiffAt ℝ ∞ F x := by
  let b := Module.finBasis ℂ V
  let L : Ops V →ₗ[ℝ] (Fin (Module.finrank ℂ V) → V) :=
    LinearMap.pi fun i => ((ContinuousLinearMap.apply ℂ V (b i)).restrictScalars ℝ).toLinearMap
  have inj : Function.Injective L := by
    intro A B e
    apply ContinuousLinearMap.ext
    have h' : A.toLinearMap = B.toLinearMap := b.ext (fun i => congrFun e i)
    exact fun v => DFunLike.congr_fun h' v
  obtain ⟨G,hG⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  have cd : ContDiffAt ℝ ∞ (fun y => L (F y)) x :=
    contDiffAt_pi.mpr fun i => h (b i)
  have eq : F = G.toContinuousLinearMap ∘ (fun y => L (F y)) := by
    funext y
    exact (DFunLike.congr_fun hG (F y)).symm
  rw [eq]
  exact G.toContinuousLinearMap.contDiff.contDiffAt.comp x cd

lemma ray_smooth {u : V} (hu : u ≠ 0) : ContDiffAt ℝ ∞ ray u := by
  apply opsAt
  intro v
  simp only [ray_apply]
  exact (((contDiffAt_id.inner ℂ contDiffAt_id).inv (inner_self_ne_zero.mpr hu)).mul
    (contDiffAt_id.inner ℂ contDiffAt_const)).smul contDiffAt_id

lemma ray_d {u : V} (hu : u ≠ 0) : DifferentiableAt ℝ ray u :=
  (ray_smooth hu).differentiableAt (by simp)

lemma ray_d_self {u : V} (hu : u ≠ 0) (v : V) :
    (fderiv ℝ ray u v) u = v - ray u v := by
  let L := ContinuousLinearMap.restrictScalarsL ℂ V V ℝ ℝ
  have c := (L.hasFDerivAt.comp u (ray_d hu).hasFDerivAt).clm_apply
    (hasFDerivAt_id (𝕜:=ℝ) u)
  rw [show (fun y : V => (L ∘ ray) y (id y)) = id from funext ray_self] at c
  have e := DFunLike.congr_fun c.fderiv v
  rw [fderiv_id] at e
  change v = ray u v + (fderiv ℝ ray u v) u at e
  exact eq_sub_of_add_eq (by rw [add_comm]; exact e.symm)

end GraphTransfer
end

open Set Filter
open scoped InnerProductSpace Topology ContDiff ComplexConjugate
noncomputable section
namespace GraphTransfer
variable {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]

variable [FiniteDimensional ℂ V]

lemma avoid_real_ratio (T : Module.End ℂ V) :
    ∃ a : ℂ, a ≠ 0 ∧ ∀ s : ℝ, s ≠ 0 → ¬ T.HasEigenvalue ((s:ℂ)*a) := by
  let r := fun z : ℂ => z.im / z.re
  obtain ⟨t,ht⟩ := (T.finite_hasEigenvalue.image r).exists_notMem
  let a : ℂ := ⟨1,t⟩
  refine ⟨a,?_,fun s hs h => ht ?_⟩
  · exact fun e => one_ne_zero (α:=ℝ) (congrArg Complex.re e)
  · refine ⟨(s:ℂ)*a,h,?_⟩
    simp [r,a,Complex.mul_re,Complex.mul_im,hs]

def chord (a : ℂ) (T : V →L[ℂ] V) (s : ℝ) (u : V) :=
  (((1 - s : ℝ) : ℂ) * a) • u + (s:ℂ) • T u

theorem chord_exists (T : GroupOf V) :
    ∃ a : ℂ, a ≠ 0 ∧ ∀ s : ℝ, ∀ u : V, u ≠ 0 → chord a T.val s u ≠ 0 := by
  obtain ⟨a,ha,h⟩ := avoid_real_ratio T.val.toLinearMap
  refine ⟨a,ha,fun s u hu e => ?_⟩
  by_cases hz : s = 0
  · simp [chord,hz,ha,hu] at e
  by_cases ho : s = 1
  · have e' : T.val u = 0 := by simpa [ho,chord] using e
    have ne := T.val.norm_map_of_mem_unitary T.property u
    rw [e', norm_zero] at ne
    exact hu (norm_eq_zero.mp ne.symm)
  let p := -(1 - s)/s
  have pn : p ≠ 0 := div_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr (Ne.symm ho))) hz
  apply h p pn
  apply Module.End.hasEigenvalue_of_hasEigenvector (x:=u)
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_,hu⟩
  change T.val u = ((p:ℂ) * a) • u
  apply smul_right_injective V (show (s:ℂ) ≠ 0 by exact_mod_cast hz)
  have eq : (s:ℂ) * ((p:ℂ) * a) = -(((1-s:ℝ):ℂ)*a) := by
    dsimp [p]
    push_cast
    have hzC : (s:ℂ) ≠ 0 := by exact_mod_cast hz
    field_simp
  change (s:ℂ) • T.val u = (s:ℂ) • (((p:ℂ)*a) • u)
  rw [smul_smul,eq,neg_smul]
  exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact e)

end GraphTransfer
end

open Set Filter
open scoped InnerProductSpace Topology ContDiff ComplexConjugate
noncomputable section
namespace GraphTransfer
variable {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

lemma ray_radial {u : V} (hu : u ≠ 0) (c : ℂ) :
    fderiv ℝ ray u (c • u) = 0 := by
  let L := ((ContinuousLinearMap.id ℂ ℂ).smulRight u).restrictScalars ℝ
  let f := fun z : ℂ => u + L z
  have hf : HasFDerivAt f L 0 := L.hasFDerivAt.const_add u
  have eq : f 0 = u := by simp [f]
  have ev : ray ∘ f =ᶠ[𝓝 0] fun _ => ray u := by
    have ne : ∀ᶠ z : ℂ in 𝓝 0, 1 + z ≠ 0 :=
      (continuous_const.add continuous_id).continuousAt.eventually_ne (by simp)
    filter_upwards [ne] with z hz
    change ray (u + z • u) = ray u
    rw [show u + z • u = (1+z) • u by rw [add_smul,one_smul],ray_scale hz]
  have e := ev.fderiv_eq (𝕜:=ℝ)
  have d : DifferentiableAt ℝ ray (f 0) := eq.symm ▸ ray_d hu
  rw [fderiv_comp _ d hf.differentiableAt,eq,hf.fderiv,fderiv_const_apply] at e
  exact DFunLike.congr_fun e c

lemma ray_d_proj {u : V} (hu : u ≠ 0) (v : V) :
    fderiv ℝ ray u (v - ray u v) = fderiv ℝ ray u v := by
  rw [map_sub,ray_apply,ray_radial hu,sub_zero]

lemma ray_d_scale {u : V} (hu : u ≠ 0) {a : ℂ} (ha : a ≠ 0) (v : V) :
    fderiv ℝ ray (a • u) (a • v) = fderiv ℝ ray u v := by
  let L := (a • ContinuousLinearMap.id ℂ V).restrictScalars ℝ
  have e : ray ∘ L = ray := funext fun _ => ray_scale ha _
  have d : DifferentiableAt ℝ ray (L u) := ray_d (smul_ne_zero ha hu)
  have h := fderiv_comp u d L.differentiableAt
  rw [e,L.fderiv] at h
  exact DFunLike.congr_fun h.symm v

def sandwich (J : V →L[ℂ] W) (K : W →L[ℂ] V) : Ops V →L[ℝ] Ops W :=
  (((ContinuousLinearMap.compL ℂ W V W).flip K).comp
    (ContinuousLinearMap.compL ℂ V V W J)).restrictScalars ℝ

def turn (J : V →L[ℂ] W) : Ops V →L[ℝ] Ops W := sandwich J J.adjoint

lemma turn_apply (J : V →L[ℂ] W) (p : Ops V) (w : W) : turn J p w = J (p (J.adjoint w)) := rfl

lemma turn_iso (J : V →ₗᵢ[ℂ] W) (u : V) :
    turn J.toContinuousLinearMap (ray u) = ray (J u) := by
  apply ContinuousLinearMap.ext
  intro w
  rw [turn_apply,ray_apply,ray_apply,map_smul,J.inner_map_map]
  change _ • J u = _
  rw [ContinuousLinearMap.adjoint_inner_right]
  rfl

lemma iso_ne_zero (J : V →ₗᵢ[ℂ] W) {u : V} (h : u ≠ 0) : J u ≠ 0 :=
  fun e => h (J.injective (e.trans (map_zero J).symm))

lemma turn_ray_d (J : V →ₗᵢ[ℂ] W) {u : V} (h : u ≠ 0) (v : V) :
    turn J.toContinuousLinearMap (fderiv ℝ ray u v) = fderiv ℝ ray (J u) (J v) := by
  let L := J.toContinuousLinearMap.restrictScalars ℝ
  let G := turn J.toContinuousLinearMap
  have e : G ∘ ray = ray ∘ L := funext (turn_iso J)
  have d : DifferentiableAt ℝ ray (L u) := ray_d (iso_ne_zero J h)
  have b := congrArg (fun f => fderiv ℝ f u) e
  rw [fderiv_comp u G.differentiableAt (ray_d h), fderiv_comp u d L.differentiableAt,
    G.fderiv,L.fderiv] at b
  exact DFunLike.congr_fun b v

end GraphTransfer
end

open Set Filter
open scoped InnerProductSpace Topology ContDiff ComplexConjugate
noncomputable section
namespace GraphTransfer
variable {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

def asIso (T : GroupOf V) : V →ₗᵢ[ℂ] V := (Unitary.linearIsometryEquiv T).toLinearIsometry

lemma asIso_apply (T : GroupOf V) (u : V) : asIso T u = T.val u := rfl

lemma turn_ray (T : GroupOf V) (u : V) : turn T.val (ray u) = ray (T.val u) :=
  turn_iso (asIso T) u

def mirror (u : V) : GroupOf V :=
  Unitary.linearIsometryEquiv.symm (ℂ ∙ u).reflection

lemma mirror_perp {v u : V} (h : v ∈ (ℂ ∙ u)ᗮ) : (mirror u).val v = -v :=
  Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg h

lemma mirror_fix (u : V) : (mirror u).val u = u :=
  Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self u)

lemma mirror_tangent {u : V} (h : u ≠ 0) (v : V) :
    turn (mirror u).val (fderiv ℝ ray u v) = -fderiv ℝ ray u v := by
  rw [← ray_d_proj h v]
  have e := turn_ray_d (asIso (mirror u)) h (v - ray u v)
  change turn (mirror u).val _ = fderiv ℝ ray ((mirror u).val u)
    ((mirror u).val (v - ray u v)) at e
  rw [mirror_fix,mirror_perp (ray_perp u v),map_neg] at e
  exact e

lemma unitary_trans {u v : V} (h : ‖u‖ = ‖v‖) :
    ∃ T : GroupOf V, T.val u = v := by
  let f := (LinearMap.id (R:=ℂ) (M:=ℂ)).smulRight u
  let g := (LinearMap.id (R:=ℂ) (M:=ℂ)).smulRight v
  obtain ⟨T,w⟩ := same_norm f g (fun z => by
    change ‖z • u‖ = ‖z • v‖
    rw [norm_smul,norm_smul,h])
  refine ⟨T,?_⟩
  simpa [f,g] using w 1

lemma unitary_of_perp (u : V) {ι : Type} [NormedAddCommGroup ι] [InnerProductSpace ℂ ι]
    (J : ι →ₗᵢ[ℂ] V) (K : ι →ₗᵢ[ℂ] V)
    (hJ : ∀ v, J v ∈ (ℂ ∙ u)ᗮ) (hK : ∀ v, K v ∈ (ℂ ∙ u)ᗮ) :
    ∃ T : GroupOf V, T.val u = u ∧ ∀ v : ι, T.val (J v) = K v := by
  let F := fun I : ι →ₗᵢ[ℂ] V =>
    ((LinearMap.id (R:=ℂ) (M:=ℂ)).smulRight u).coprod I.toLinearMap
  have eq (I : ι →ₗᵢ[ℂ] V) (h : ∀ v, I v ∈ (ℂ ∙ u)ᗮ) (w : ℂ × ι) :
      ‖F I w‖^2 = ‖w.1 • u‖^2 + ‖w.2‖^2 := by
    change ‖w.1 • u + I w.2‖^2 = _
    have e : ⟪w.1 • u, I w.2⟫_ℂ = 0 := by
      rw [inner_smul_left,Submodule.mem_orthogonal_singleton_iff_inner_right.mp (h w.2),mul_zero]
    simp only [sq]
    rw [norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ e, I.norm_map]
  obtain ⟨T,w⟩ := same_norm (F J) (F K) (fun z =>
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ((eq J hJ z).trans (eq K hK z).symm))
  exact ⟨T,by simpa [F] using w (1,0),fun v => by simpa [F] using w (0,v)⟩

end GraphTransfer
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter
open scoped InnerProductSpace Topology ContDiff
noncomputable section
namespace GraphTransfer

variable {V W H : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [NormedAddCommGroup H] [NormedSpace ℝ H]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] {q : ℕ}

def plane (u : V) (L : W →L[ℂ] V) (z : H × W) : H × Ops V :=
  (z.1,ray (u + L z.2))

omit [FiniteDimensional ℂ V] in
lemma cross_ne {u : V} (hu : u ≠ 0) {v : V} (h : v ∈ (ℂ ∙ u)ᗮ) : u + v ≠ 0 := by
  intro e
  have p := congrArg (inner ℂ u) e
  rw [inner_add_right,Submodule.mem_orthogonal_singleton_iff_inner_right.mp h,add_zero,inner_zero_right] at p
  exact inner_self_ne_zero.mpr hu p

omit [FiniteDimensional ℂ W] in
lemma plane_smooth {u : V} (hu : u ≠ 0) {L : W →L[ℂ] V} (h : ∀ w, L w ∈ (ℂ ∙ u)ᗮ) :
    ContDiff ℝ ∞ (plane (H:=H) u L) := by
  apply ContDiff.prodMk contDiff_fst
  apply contDiff_iff_contDiffAt.mpr
  intro t
  exact (ray_smooth (cross_ne hu (h t.2))).comp t
    (contDiff_const.add ((L.restrictScalars ℝ).contDiff.comp contDiff_snd)).contDiffAt

omit [FiniteDimensional ℂ W] in
lemma plane_d {u : V} (hu : u ≠ 0) {L : W →L[ℂ] V} (h : ∀ w, L w ∈ (ℂ ∙ u)ᗮ)
    (z v : H × W) :
    fderiv ℝ (plane u L) z v = (v.1,fderiv ℝ ray (u + L z.2) (L v.2)) := by
  have d1 := (ContinuousLinearMap.fst ℝ H W).hasFDerivAt (x:=z)
  have d2 := ((L.restrictScalars ℝ).hasFDerivAt.comp z
    (ContinuousLinearMap.snd ℝ H W).hasFDerivAt).const_add u
  have d3 := (ray_d (cross_ne hu (h z.2))).hasFDerivAt.comp z d2
  have eq := (d1.prodMk d3).fderiv
  exact DFunLike.congr_fun eq v

omit [FiniteDimensional ℂ W] in
lemma plane_d_zero {u : V} (hu : u ≠ 0) {L : W →L[ℂ] V} (h : ∀ w, L w ∈ (ℂ ∙ u)ᗮ)
    (x : H) (v : H × W) :
    fderiv ℝ (plane u L) (x,0) v = (v.1,fderiv ℝ ray u (L v.2)) := by
  rw [plane_d hu h]
  simp

def rotation (J : V →L[ℂ] V) : (H × Ops V) →L[ℝ] H × Ops V :=
  (ContinuousLinearMap.id ℝ H).prodMap (turn J)

def symmetric (form : AmbientForm (H × Ops V) q) : Prop :=
  ∀ (x : H) (u : V), u ≠ 0 → ∀ (T : GroupOf V) (v : Fin q → H × V),
    form (x,ray (T.val u)) (fun i => ((v i).1,fderiv ℝ ray (T.val u) (T.val (v i).2))) =
      form (x,ray u) (fun i => ((v i).1,fderiv ℝ ray u (v i).2))

omit [FiniteDimensional ℂ W] in
lemma double_symm {u : V} (hu : u ≠ 0) {L : W →L[ℂ] V} (h : ∀ w, L w ∈ (ℂ ∙ u)ᗮ)
    {form : AmbientForm (H × Ops V) q} (sym : symmetric form) (z : H × W) :
    back (plane u L) form (z.1,-z.2) = back (plane u L) form z := by
  let w := u + L z.2
  let T := (mirror u) * (mirror w)
  have hw : w ≠ 0 := cross_ne hu (h z.2)
  have tw : T.val w = u + L (-z.2) := by
    change (mirror u).val ((mirror w).val w) = _
    rw [mirror_fix]
    dsimp [w]
    rw [map_add,mirror_fix,mirror_perp (h z.2),map_neg]
  apply ContinuousAlternatingMap.ext
  intro v
  have e := sym z.1 w hw T (fun i => ((v i).1, L (v i).2))
  have ev (y : W) : fderiv ℝ ray (T.val w) (T.val (L y)) =
      fderiv ℝ ray (T.val w) (L y) := by
    have m (G : GroupOf V) (x : V) :
        turn G.val (fderiv ℝ ray w x) = fderiv ℝ ray (G.val w) (G.val x) :=
      turn_ray_d (asIso G) hw x
    have p := m (mirror u) ((mirror w).val (L y))
    have d := mirror_tangent hw (L y)
    rw [m,mirror_fix] at d
    rw [d,map_neg,m,mirror_perp (h y),map_neg,neg_neg] at p
    have st : T.val w = (mirror u).val w :=
      congrArg (mirror u).val (mirror_fix w)
    rw [st]
    exact p.symm
  simp only [ev] at e
  rw [tw] at e
  simp only [back_apply,plane_d hu h]
  exact e

end GraphTransfer
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter
open scoped InnerProductSpace Topology ContDiff
noncomputable section
namespace GraphTransfer

variable {V W H : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [NormedAddCommGroup H] [NormedSpace ℝ H]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] {q : ℕ}

def atUnit (u : V) : H × Ops V →L[ℝ] H × V :=
  (ContinuousLinearMap.id ℝ H).prodMap ((ContinuousLinearMap.apply ℂ V u).restrictScalars ℝ)

def realize (B : H → Alt q (H × V)) (form : AmbientForm (H × Ops V) q) : Prop :=
  ∀ x : H, ∀ u : V, ‖u‖ = 1 →
    form (x,ray u) = (B x).compContinuousLinearMap (atUnit u)

lemma phase {B : Alt q (H × V)} (h : invariant B)
    {c : ℂ} (hc : ‖c‖ = 1) (v : Fin q → H × V) :
    B (fun i => ((v i).1,c • (v i).2)) = B v := by
  obtain ⟨T,t⟩ := same_norm (LinearMap.id (R:=ℂ) (M:=V)) (c • LinearMap.id)
    (fun y => by change ‖y‖ = ‖c • y‖; rw [norm_smul,hc,one_mul])
  have e (y : V) : c • y = T.val y := (t y).symm
  simp_rw [e]
  exact DFunLike.congr_fun (h T) v

lemma recipe_eq {B : Alt q (H × V)} (h : invariant B)
    {u w : V} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) (e : ray u = ray w) :
    B.compContinuousLinearMap (atUnit u) = B.compContinuousLinearMap (atUnit w) := by
  have per : u ∈ ℂ ∙ w := by
    have he := ray_mem w u
    rwa [← e,ray_self] at he
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp per
  have n := congrArg norm ha
  rw [norm_smul,hu,hw,mul_one] at n
  apply ContinuousAlternatingMap.ext
  intro v
  rw [← ha]
  change B (fun i => ((v i).1,(v i).2 (a • w))) = B (fun i => ((v i).1,(v i).2 w))
  simp_rw [map_smul]
  exact phase h n (fun i => ((v i).1,(v i).2 w))

def unitOf (u : V) := (‖u‖⁻¹ : ℝ) • u

omit [FiniteDimensional ℂ V] in
lemma unitOf_norm {u : V} (hu : u ≠ 0) : ‖unitOf u‖ = 1 := by
  rw [unitOf,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]

omit [FiniteDimensional ℂ V] in
lemma ray_unitOf {u : V} (hu : u ≠ 0) : ray (unitOf u) = ray u := by
  unfold unitOf
  rw [← Complex.coe_smul]
  exact ray_scale (by exact_mod_cast inv_ne_zero (norm_ne_zero_iff.mpr hu)) u

omit [FiniteDimensional ℂ V] in
lemma unitOf_smooth {u : V} (hu : u ≠ 0) : ContDiffAt ℝ ∞ unitOf u :=
  ((contDiffAt_id.norm ℂ hu).inv (norm_ne_zero_iff.mpr hu)).smul contDiffAt_id

omit [FiniteDimensional ℂ V] in
lemma unitOf_proj {u v : V} (n : ray u v ≠ 0) : ray (unitOf (ray u v)) = ray u := by
  rw [ray_unitOf n,ray_apply]
  exact ray_scale (left_ne_zero_of_smul (by rwa [← ray_apply])) u

def lines (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] : Set (Ops V) :=
  {p | ∃ u, ‖u‖ = 1 ∧ ray u = p}

lemma lines_closed : IsClosed (lines V) := by
  have e : lines V = ray '' Metric.sphere (0:V) 1 := by
    ext p
    simp [lines]
  rw [e]
  apply IsCompact.isClosed
  apply (isCompact_sphere _ _).image_of_continuousOn
  intro u hu
  have h : ‖u‖ = 1 := by simpa using hu
  exact (ray_smooth (norm_ne_zero_iff.mp (by rw [h]; exact one_ne_zero))).continuousAt.continuousWithinAt

end GraphTransfer
end

open OMA.S_wp_hodge_conjecture Set Filter
open scoped InnerProductSpace Topology ContDiff
noncomputable section
namespace GraphTransfer

variable {V W H : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [NormedAddCommGroup H] [NormedSpace ℝ H]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] {q : ℕ}

variable [FiniteDimensional ℝ H]

lemma recipe_smooth (B : H → Alt q (H × V)) (s : ContDiff ℝ ∞ B) (u : V) :
    ContDiffOn ℝ ∞ (fun z : H × Ops V =>
      (B z.1).compContinuousLinearMap (atUnit (unitOf (z.2 u)))) {z | z.2 u ≠ 0} := by
  let p : H × Ops V → V := fun z => z.2 u
  have cp : ContDiff ℝ ∞ p :=
    ((ContinuousLinearMap.apply ℂ V u).restrictScalars ℝ).contDiff.comp contDiff_snd
  let F : H × V → Alt q (H × Ops V) :=
    fun z => (B z.1).compContinuousLinearMap (atUnit z.2)
  have cs : ContDiff ℝ ∞ F := by
    apply from_evaluations
    intro v
    exact eval_smooth (v := fun z i => ((v i).1,(v i).2 z.2)) (s.comp contDiff_fst)
      (fun i => contDiff_const.prodMk (((v i).2.restrictScalars ℝ).contDiff.comp contDiff_snd))
  intro z hz
  have h : ContDiffAt ℝ ∞ (fun y => (y.1,unitOf (p y))) z :=
    contDiffAt_fst.prodMk ((unitOf_smooth (show p z ≠ 0 from hz)).comp z cp.contDiffAt)
  exact (cs.contDiffAt.comp z h).contDiffWithinAt

theorem realize_exists (B : H → Alt q (H × V)) (s : ContDiff ℝ ∞ B)
    (h : ∀ x, invariant (B x)) :
    ∃ form, ContDiff ℝ ∞ form ∧ realize B form := by
  classical
  let C : Set (H × Ops V) := Prod.snd ⁻¹' lines V
  let f : AmbientForm (H × Ops V) q := fun z =>
    if e : z.2 ∈ lines V then
      (B z.1).compContinuousLinearMap (atUnit (Classical.choose e)) else 0
  have val (x : H) (u : V) (hu : ‖u‖ = 1) :
      f (x,ray u) = (B x).compContinuousLinearMap (atUnit u) := by
    have e : ray u ∈ lines V := ⟨u,hu,rfl⟩
    dsimp only [f]
    rw [dif_pos e]
    exact recipe_eq (h x) (Classical.choose_spec e).1 hu (Classical.choose_spec e).2
  have cl : IsClosed C := lines_closed.preimage continuous_snd
  suffices g : ∃ g, ContDiff ℝ ∞ g ∧ Set.EqOn g f C by
    obtain ⟨a,sa,ea⟩ := g
    exact ⟨a,sa,fun x u hu => (ea (show (x,ray u) ∈ C from ⟨u,hu,rfl⟩)).trans (val x u hu)⟩
  apply extend_glued cl
  intro z hZ
  obtain ⟨u,hu,e⟩ := (show z.2 ∈ lines V from hZ)
  have c : Continuous (fun y : H × Ops V => y.2 u) := continuous_snd.clm_apply continuous_const
  have nz : z.2 u ≠ 0 := by rw [← e,ray_self]; exact norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  refine ⟨{y | y.2 u ≠ 0},c.continuousAt.eventually_ne nz,_,recipe_smooth B s u,?_⟩
  intro y ny hy
  obtain ⟨v,hv,ev⟩ := (show y.2 ∈ lines V from hy)
  have g : ray (unitOf (y.2 u)) = y.2 := by
    have n : y.2 u ≠ 0 := ny
    rw [← ev] at n ⊢
    exact unitOf_proj n
  have t := val y.1 (unitOf (y.2 u)) (unitOf_norm ny)
  rw [g] at t
  exact t.symm

end GraphTransfer
end

open OMA.S_wp_hodge_conjecture Set Filter
open scoped InnerProductSpace Topology ContDiff
noncomputable section
namespace GraphTransfer

variable {V W H : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [NormedAddCommGroup H] [NormedSpace ℝ H]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] {q : ℕ}

def transverse (u : V) := (1 : Ops V) - ray u

omit [FiniteDimensional ℂ V] in
lemma transverse_mem (u v : V) : transverse u v ∈ (ℂ ∙ u)ᗮ := ray_perp u v

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
lemma transverse_iso (J : V →ₗᵢ[ℂ] W) (u v : V) :
    transverse (J u) (J v) = J (transverse u v) := by
  change J v - ray (J u) (J v) = J (v - ray u v)
  rw [ray_apply,J.inner_map_map,J.inner_map_map,ray_apply,map_sub,map_smul]

variable {B : H → Alt q (H × V)} {form : AmbientForm (H × Ops V) q}

lemma realize_app (r : realize B form) (x : H) {u : V} (hu : u ≠ 0)
    (v : Fin q → H × V) :
    form (x,ray u) (fun i => ((v i).1,fderiv ℝ ray u (v i).2)) =
      B x (fun i => ((v i).1,‖u‖⁻¹ • transverse u (v i).2)) := by
  have e := r x (unitOf u) (unitOf_norm hu)
  rw [ray_unitOf hu] at e
  rw [e]
  change B x (fun i => ((v i).1,(fderiv ℝ ray u (v i).2) (unitOf u))) = _
  have eq (w : V) : fderiv ℝ ray u w (unitOf u) = ‖u‖⁻¹ • transverse u w := by
    change ((fderiv ℝ ray u w).restrictScalars ℝ) (‖u‖⁻¹ • u) = _
    rw [map_smul]
    change ‖u‖⁻¹ • ((fderiv ℝ ray u w) u) = _
    rw [ray_d_self hu]
    rfl
  simp_rw [eq]

theorem realize_symmetric (r : realize B form) (hb : ∀ x, invariant (B x)) : symmetric form := by
  intro x u hu T v
  let J := asIso T
  have ne : T.val u ≠ 0 := iso_ne_zero J hu
  rw [realize_app r x ne (fun i => ((v i).1,T.val (v i).2)),realize_app r x hu v]
  have e (w : V) : ‖T.val u‖⁻¹ • transverse (T.val u) (T.val w) =
      T.val (‖u‖⁻¹ • transverse u w) := by
    have t : transverse (T.val u) (T.val w) = T.val (transverse u w) := transverse_iso J u w
    rw [T.val.norm_map_of_mem_unitary T.property,t]
    exact (map_smul (T.val.restrictScalars ℝ) _ _).symm
  simp_rw [e]
  exact DFunLike.congr_fun (hb x T) (fun i => ((v i).1,‖u‖⁻¹ • transverse u (v i).2))

lemma realize_zero (r : realize B form) {u : V} (hu : ‖u‖ = 1) :
    (fun x : H => back (plane u (transverse u)) form (x,0)) =
      fun x => along (transverse u) (B x) := by
  have hn : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  funext x
  apply ContinuousAlternatingMap.ext
  intro v
  simp only [back_apply,plane_d_zero hn (transverse_mem u)]
  have e : plane u (transverse u) (x,0) = (x,ray u) := by simp [plane]
  rw [e]
  have d (y : V) : fderiv ℝ ray u (transverse u y) = fderiv ℝ ray u y := ray_d_proj hn y
  simp_rw [d]
  rw [realize_app r x hn v,hu,inv_one]
  simp only [one_smul]
  rfl

end GraphTransfer
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter
open scoped Topology ContDiff
noncomputable section
namespace GraphTransfer

variable {q a b : ℕ} {E F P Q : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup P] [NormedSpace ℂ P] [NormedAddCommGroup Q] [NormedSpace ℂ Q]
  {x : E} {R : P → E} {S : Q → F}

theorem Jet.image {form : AmbientForm F q} {f : E → F} (j : Jet a b (back f form) x R)
    (df : ContDiffAt ℝ ∞ f x) (dform : DifferentiableAt ℝ form (f x))
    (lift : ∀ v : Q, ∃ w : P, ∀ z : ℂ, ‖z‖ = 1 →
      S (z • v) = fderiv ℝ f x (R (z • w))) :
    Jet a b form (f x) S := by
  suffices t : Jet a b form (f x) (fun p => fderiv ℝ f x (R p)) from t.total lift
  constructor
  · intro v
    have t := j.closed v
    unfold back at t
    rw [extDeriv_pullback dform df (by simp; decide)] at t
    exact t
  · exact j.pure

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] [FiniteDimensional ℝ E]

def onRay (R : P → E) (u : V) : (P × V) → E × Ops V :=
  fun v => (R v.1,fderiv ℝ ray u v.2)

theorem jet_realize_unit {B : E → Alt q (E × V)} {form : AmbientForm (E × Ops V) q}
    (r : realize B form) (s : ContDiff ℝ ∞ B) (hb : ∀ y, invariant (B y))
    (d : ContDiff ℝ ∞ form) (j : Jet a b (flat B) (x,0) (mixed R))
    {u : V} (hu : ‖u‖ = 1) : Jet a b form (x,ray u) (onRay R u) := by
  let f := plane (H:=E) u (transverse u)
  have hn : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  have sf : ContDiff ℝ ∞ f := plane_smooth hn (transverse_mem u)
  have sym : ∀ t, back f form (t.1,-t.2) = back f form t :=
    double_symm hn (transverse_mem u) (realize_symmetric r hb)
  have m : Jet a b (back f form) (x,0) (mixed R) := by
    apply (jet_flat_iff ((back_smooth sf d).differentiable (by simp) _) sym _).mp
    rw [realize_zero r hu]
    exact flat_along s j _
  have e : f (x,0) = (x,ray u) := by simp [f,plane]
  rw [← e]
  apply m.image sf.contDiffAt (d.differentiable (by simp) _)
  intro v
  refine ⟨v,fun z _ => ?_⟩
  unfold f
  rw [plane_d_zero hn (transverse_mem u)]
  exact Prod.ext rfl (ray_d_proj hn _).symm

theorem jet_realize {B : E → Alt q (E × V)} {form : AmbientForm (E × Ops V) q}
    (r : realize B form) (s : ContDiff ℝ ∞ B) (hb : ∀ y, invariant (B y))
    (d : ContDiff ℝ ∞ form) (j : Jet a b (flat B) (x,0) (mixed R))
    {u : V} (hu : u ≠ 0) : Jet a b form (x,ray u) (onRay R u) := by
  have a := jet_realize_unit r s hb d j (unitOf_norm hu)
  rw [ray_unitOf hu] at a
  apply a.total
  intro v
  let c : ℂ := ((‖u‖⁻¹ : ℝ) : ℂ)
  have hc : c ≠ 0 := by unfold c; exact_mod_cast inv_ne_zero (norm_ne_zero_iff.mpr hu)
  refine ⟨(v.1,c • v.2),fun z _ => ?_⟩
  refine Prod.ext ?_ ?_
  · rfl
  change fderiv ℝ ray u (z • v.2) = fderiv ℝ ray (unitOf u) (z • (c • v.2))
  rw [unitOf,← Complex.coe_smul,smul_comm z c]
  exact (ray_d_scale hu hc _).symm

end GraphTransfer
end

open OMA.S_wp_hodge_conjecture Set Filter
open scoped InnerProductSpace Topology ContDiff
noncomputable section
namespace GraphTransfer

variable {V W H : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [NormedAddCommGroup H] [NormedSpace ℝ H]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] {q : ℕ}

abbrev Perp (u : V) := ↥((ℂ ∙ u)ᗮ : Submodule ℂ V)
def incl (u : V) : Perp u →ₗᵢ[ℂ] V := (ℂ ∙ u)ᗮ.subtypeₗᵢ

def smallAt (form : AmbientForm (H × Ops V) q) (e : V) (x : H) :
    Alt q (H × Perp e) := back (plane e (incl e).toContinuousLinearMap) form (x,0)

lemma smallAt_eval (form : AmbientForm (H × Ops V) q) {e : V} (he : e ≠ 0)
    (x : H) (v : Fin q → H × Perp e) :
    smallAt form e x v = form (x,ray e)
      (fun i => ((v i).1,fderiv ℝ ray e (incl e (v i).2))) := by
  have k : ∀ w, (incl e).toContinuousLinearMap w ∈ (ℂ ∙ e)ᗮ := fun w => w.property
  simp only [smallAt,back_apply,plane_d_zero he k]
  simp only [plane,map_zero,add_zero]
  rfl

lemma smallAt_invariant {form : AmbientForm (H × Ops V) q}
    (h : symmetric form) {e : V} (he : e ≠ 0) (x : H) :
    invariant (smallAt form e x) := by
  intro T
  obtain ⟨U,u,w⟩ := unitary_of_perp e (incl e) ((incl e).comp (asIso T))
    (fun y => y.property) (fun y => (asIso T y).property)
  apply ContinuousAlternatingMap.ext
  intro v
  rw [along_apply,smallAt_eval _ he,smallAt_eval _ he]
  have a := h x e he U (fun i => ((v i).1,incl e (v i).2))
  simp only [u,w] at a
  exact a

def agree (J : V →ₗᵢ[ℂ] W) (form : AmbientForm (H × Ops V) q)
    (big : AmbientForm (H × Ops W) q) : Prop :=
  ∀ x : H, ∀ u : V, u ≠ 0 → ∀ v : Fin q → H × V,
    big (x,ray (J u)) (fun i => ((v i).1,fderiv ℝ ray (J u) (J (v i).2))) =
      form (x,ray u) (fun i => ((v i).1,fderiv ℝ ray u (v i).2))

lemma along_agree {J : V →ₗᵢ[ℂ] W} {form : AmbientForm (H × Ops V) q}
    {big : AmbientForm (H × Ops W) q} (h : symmetric form) (hb : symmetric big)
    {e : V} (he : ‖e‖ = 1)
    (base : ∀ x : H, ∀ v : Fin q → H × V,
      big (x,ray (J e)) (fun i => ((v i).1,fderiv ℝ ray (J e) (J (v i).2))) =
        form (x,ray e) (fun i => ((v i).1,fderiv ℝ ray e (v i).2))) :
    agree J form big := by
  have hn : e ≠ 0 := norm_ne_zero_iff.mp (by rw [he]; exact one_ne_zero)
  have allUnit (x : H) (u : V) (hu : ‖u‖ = 1) (v : Fin q → H × V) :
      big (x,ray (J u)) (fun i => ((v i).1,fderiv ℝ ray (J u) (J (v i).2))) =
        form (x,ray u) (fun i => ((v i).1,fderiv ℝ ray u (v i).2)) := by
    obtain ⟨T,ht⟩ := unitary_trans (he.trans hu.symm)
    obtain ⟨G,hG⟩ := same_norm J.toLinearMap (J.toLinearMap.comp T.val.toLinearMap)
      (fun y => by
        change ‖J y‖ = ‖J (T.val y)‖
        rw [J.norm_map,J.norm_map,T.val.norm_map_of_mem_unitary T.property])
    let y := fun i => ((v i).1,(Unitary.linearIsometryEquiv T).symm (v i).2)
    have ty (i) : T.val (y i).2 = (v i).2 := (Unitary.linearIsometryEquiv T).apply_symm_apply _
    have a := h x e hn T y
    have b := hb x (J e) (iso_ne_zero J hn) G (fun i => ((y i).1,J (y i).2))
    have eq (r : V) : G.val (J r) = J (T.val r) := hG r
    simp only [eq,ht,ty] at b
    simp only [ht,ty] at a
    exact b.trans ((base x y).trans a.symm)
  intro x u hu v
  let c : ℂ := ((‖u‖⁻¹ : ℝ) : ℂ)
  have hc : c ≠ 0 := by unfold c; exact_mod_cast inv_ne_zero (norm_ne_zero_iff.mpr hu)
  have n : ‖c • u‖ = 1 := by
    change ‖((‖u‖⁻¹ : ℝ) : ℂ) • u‖ = _
    rw [Complex.coe_smul]
    exact unitOf_norm hu
  have t := allUnit x (c • u) n (fun i => ((v i).1,c • (v i).2))
  simp only [J.map_smul,ray_scale hc,ray_d_scale hu hc,ray_d_scale (iso_ne_zero J hu) hc] at t
  exact t

end GraphTransfer
end

open OMA.S_wp_hodge_conjecture Set Filter
open scoped InnerProductSpace Topology ContDiff
noncomputable section
namespace GraphTransfer

variable {V W H : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [NormedAddCommGroup H] [NormedSpace ℝ H]
  [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] {q : ℕ}

variable [FiniteDimensional ℝ H] {a b : ℕ} {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]

def projectiveJet (a b : ℕ) (form : AmbientForm (H × Ops V) q) (x : H) (R : P → H) : Prop :=
  ∀ u : V, u ≠ 0 → Jet a b form (x,ray u) (onRay R u)

lemma small_smooth {form : AmbientForm (H × Ops V) q} {e : V} (he : e ≠ 0)
    (s : ContDiff ℝ ∞ form) : ContDiff ℝ ∞ (smallAt form e) := by
  have p := plane_smooth (H:=H) (L:=(incl e).toContinuousLinearMap) he
    (fun w => w.property)
  exact (back_smooth p s).comp (contDiff_id.prodMk contDiff_const)

lemma small_jet {form : AmbientForm (H × Ops V) q} {e : V} (he : e ≠ 0)
    (s : ContDiff ℝ ∞ form) (h : symmetric form) {x : H} {R : P → H}
    (j : projectiveJet a b form x R) :
    Jet a b (flat (smallAt form e)) (x,0) (mixed R) := by
  let L := (incl e).toContinuousLinearMap
  let f := plane (H:=H) e L
  have hL : ∀ y, L y ∈ (ℂ ∙ e)ᗮ := fun y => y.property
  have sf : ContDiff ℝ ∞ f := plane_smooth he hL
  have sym : ∀ t, back f form (t.1,-t.2) = back f form t := double_symm he hL h
  have jd := j e he
  rw [show (x,ray e) = f (x,0) by simp [f,plane]] at jd
  refine (jet_flat_iff ((back_smooth sf s).differentiable (by simp) _) sym _).mpr ?_
  apply jd.pull sf.contDiffAt (s.differentiable (by simp) _)
  intro v
  refine ⟨(v.1,L v.2),fun z _ => ?_⟩
  unfold f
  rw [plane_d_zero he hL]
  change (_, fderiv ℝ ray e (L (z • v.2))) = (_, fderiv ℝ ray e (z • L v.2))
  rw [map_smul]
  rfl

omit [FiniteDimensional ℝ H] in
lemma big_agree {form : AmbientForm (H × Ops V) q} (h : symmetric form)
    {e : V} (he : ‖e‖ = 1) {J : V →ₗᵢ[ℂ] W} {B : H → Alt q (H × W)}
    {big : AmbientForm (H × Ops W) q} (r : realize B big) (hb : ∀ x, invariant (B x))
    (backA : ∀ x, along (J.comp (incl e)).toContinuousLinearMap (B x) = smallAt form e x) :
    agree J form big := by
  apply along_agree h (realize_symmetric r hb) he
  intro x v
  have hn : e ≠ 0 := norm_ne_zero_iff.mp (by rw [he]; exact one_ne_zero)
  let z : Fin q → H × Perp e := fun i =>
    ((v i).1,⟨transverse e (v i).2,transverse_mem _ _⟩)
  rw [realize_app r x (iso_ne_zero J hn) (fun i => ((v i).1,J (v i).2))]
  simp only [J.norm_map,he,inv_one,one_smul,transverse_iso]
  have eq := DFunLike.congr_fun (backA x) z
  rw [smallAt_eval _ hn] at eq
  have d (y : V) : fderiv ℝ ray e (transverse e y) = fderiv ℝ ray e y := ray_d_proj hn y
  change _ = form (x,ray e) (fun i => ((v i).1,fderiv ℝ ray e (transverse e (v i).2))) at eq
  simp_rw [d] at eq
  exact eq

theorem projective_extend {form : AmbientForm (H × Ops V) q} (s : ContDiff ℝ ∞ form)
    (h : symmetric form) {e : V} (he : ‖e‖ = 1) (J : V →ₗᵢ[ℂ] W) :
    ∃ (big : AmbientForm (H × Ops W) q) (B : H → Alt q (H × W)),
      ContDiff ℝ ∞ big ∧ (∀ x, invariant (B x)) ∧ realize B big ∧ agree J form big ∧
      ∀ (x : H) (R : P → H), projectiveJet a b form x R → projectiveJet a b big x R := by
  have hn : e ≠ 0 := norm_ne_zero_iff.mp (by rw [he]; exact one_ne_zero)
  obtain ⟨L,span,lh,backL⟩ := lift_invariant q H (J.comp (incl e))
  let B := fun x => L (smallAt form e x)
  have ib : ∀ x, invariant (B x) := fun _ => lh _
  have sb : ContDiff ℝ ∞ B := L.contDiff.comp (small_smooth hn s)
  obtain ⟨big,d,r⟩ := realize_exists B sb ib
  refine ⟨big,B,d,ib,r,big_agree h he r ib (fun x =>
    backL _ (smallAt_invariant h hn x)),fun x R j u hu => ?_⟩
  exact jet_realize r sb ib d (flat_extend (small_smooth hn s) (small_jet hn s h j) span) hu

end GraphTransfer
end

open OMA.S_wp_hodge_conjecture MeasureTheory Set Filter
open scoped Topology InnerProductSpace ContDiff
noncomputable section
namespace GraphTransfer

variable {E H V W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ V]
  [FiniteDimensional ℂ W] {q : ℕ}

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
lemma ca_smooth {L : E → V →L[ℂ] W} {v : E → V}
    (s : ContDiff ℝ ∞ L) (h : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (fun x => L x (v x)) :=
  ((ContinuousLinearMap.restrictScalarsL ℂ V W ℝ ℝ).contDiff.comp s).clm_apply h

lemma smooth_adjoint : ContDiff ℝ ∞ (fun T : Ops V => T.adjoint) := by
  let F : Ops V →ₗ[ℝ] Ops V :=
    { toFun := fun T => T.adjoint
      map_add' := fun t s => map_add _ t s
      map_smul' := by
        intro c T
        simp only [RingHom.id_apply,← Complex.coe_smul]
        rw [map_smulₛₗ]
        simp }
  exact F.toContinuousLinearMap.contDiff

lemma smooth_turn {p T : E → Ops V} (sp : ContDiff ℝ ∞ p) (st : ContDiff ℝ ∞ T) :
    ContDiff ℝ ∞ (fun x => turn (T x) (p x)) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  apply opsAt
  intro v
  exact (ca_smooth st (ca_smooth sp
    (ca_smooth (smooth_adjoint.comp st) (contDiff_const (c:=v))))).contDiffAt

lemma rotate_all : ContDiff ℝ ∞
    (fun z : (H × Ops V) × Ops V => rotation z.2 z.1) :=
  contDiff_fst.fst.prodMk (smooth_turn contDiff_fst.snd contDiff_snd)

lemma rotation_mul (T G : GroupOf V) (x : H × Ops V) :
    rotation (T * G).val x = rotation T.val (rotation G.val x) := by
  refine Prod.ext ?_ ?_
  · rfl
  apply ContinuousLinearMap.ext
  intro v
  change turn (T.val ∘L G.val) x.2 v = turn T.val (turn G.val x.2) v
  simp only [turn_apply,ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.comp_apply]

def spinForm (form : AmbientForm (H × Ops V) q) (z : (H × Ops V) × Ops V) :=
  back (rotation z.2) form z.1

def spread (form : AmbientForm (H × Ops V) q) : AmbientForm (H × Ops V) q :=
  mean (prob V) (fun T => (T⁻¹).val) (spinForm form)

lemma spinForm_apply (form : AmbientForm (H × Ops V) q) (T : Ops V)
    (x : H × Ops V) (v : Fin q → H × Ops V) :
    spinForm form (x,T) v = form (rotation T x) (fun i => rotation T (v i)) := by
  change back (rotation (H:=H) T) form x v = _
  rw [back_apply,(rotation (H:=H) T).fderiv]

lemma c_inv : Continuous (fun T : GroupOf V => (T⁻¹).val) :=
  continuous_subtype_val.comp continuous_inv

variable [FiniteDimensional ℝ H] {form : AmbientForm (H × Ops V) q}

lemma spin_smooth (s : ContDiff ℝ ∞ form) : ContDiff ℝ ∞ (spinForm form) :=
  param_back rotate_all s

lemma spread_smooth (s : ContDiff ℝ ∞ form) : ContDiff ℝ ∞ (spread form) :=
  param_smooth (spin_smooth s) c_inv (prob V)

lemma spread_rot (s : ContDiff ℝ ∞ form) (G : GroupOf V)
    (x : H × Ops V) (v : Fin q → H × Ops V) :
    spread form (rotation G.val x) (fun i => rotation G.val (v i)) = spread form x v := by
  unfold spread
  rw [mean_apply _ (spin_smooth s) c_inv,mean_apply _ (spin_smooth s) c_inv]
  refine Eq.trans ?_ (integral_mul_left_eq_self (μ:=prob V)
    (fun T : GroupOf V => spinForm form (x,(T⁻¹).val) v) G⁻¹)
  apply integral_congr_ae
  filter_upwards with T
  simp only [mul_inv_rev,inv_inv,spinForm_apply,rotation_mul]

lemma spread_symmetric (s : ContDiff ℝ ∞ form) : symmetric (spread form) := by
  intro x u hu G v
  have h := spread_rot s G (x,ray u) (fun i => ((v i).1,fderiv ℝ ray u (v i).2))
  have e (w : V) : turn G.val (fderiv ℝ ray u w) =
      fderiv ℝ ray (G.val u) (G.val w) := turn_ray_d (asIso G) hu w
  have er (y : H × Ops V) : rotation G.val y = (y.1,turn G.val y.2) := rfl
  simpa only [er,turn_ray,e] using h

end GraphTransfer
end

end

section

open OMA.S_wp_hodge_conjecture MeasureTheory Set Filter ContinuousAlternatingMap
open scoped ContDiff Topology
noncomputable section
namespace GraphTransfer

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {q : ℕ}

def inc (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : E →L[ℝ] ℝ × E :=
  ContinuousLinearMap.inr ℝ ℝ E

def slice (B : AmbientForm (ℝ × E) q) (t : ℝ) : AmbientForm E q :=
  fun x => (B (t,x)).compContinuousLinearMap (inc E)

def insertTime (B : AmbientForm (ℝ × E) (q+1)) (t : ℝ) : AmbientForm E q :=
  fun x => ((B (t,x)).curryLeft (1,0)).compContinuousLinearMap (inc E)

lemma insertTime_smooth {B : AmbientForm (ℝ × E) (q+1)} (h : ContDiff ℝ ∞ B) (t : ℝ) :
    ContDiff ℝ ∞ (insertTime B t) := by
  let L := (curryLeftLI (𝕜:=ℝ) (E:=ℝ × E) (F:=ℂ) (n:=q)).toContinuousLinearMap
  have c := h.comp (contDiff_const (c:=t) |>.prodMk (contDiff_id (E:=E)))
  exact (compContinuousLinearMapCLM (inc E)).contDiff.comp
    ((L.contDiff.comp c).clm_apply (contDiff_const (c:=(1,0))))

lemma slice_smooth {B : AmbientForm (ℝ × E) q} (h : ContDiff ℝ ∞ B) :
    ContDiff ℝ ∞ (fun z : ℝ × E => slice B z.1 z.2) := by
  let L : ((ℝ × E) [⋀^Fin q]→L[ℝ] ℂ) →L[ℝ] (E [⋀^Fin q]→L[ℝ] ℂ) :=
    compContinuousLinearMapCLM (inc E)
  exact L.contDiff.comp h

def timed (v : Fin q → E) : Fin (q+1) → ℝ × E :=
  Fin.cons (1,0) (fun i => (0,v i))

omit [NormedSpace ℝ E] in
lemma timed_zero (v : Fin q → E) : (0 : Fin (q+1)).removeNth (timed v) =
    fun i => (0,v i) := by
  funext i
  simp [Fin.removeNth,timed]

omit [NormedSpace ℝ E] in
lemma timed_remove (v : Fin (q+1) → E) (i : Fin (q+1)) :
    i.succ.removeNth (timed v) = timed (i.removeNth v) := by
  funext j
  cases j using Fin.cases with
  | zero => simp [Fin.removeNth,timed]
  | succ j =>
    simp only [Fin.removeNth,timed,Fin.cons_succ,Fin.succ_succAbove_succ]

variable {t : ℝ} {x : E}

lemma dcoord {B : AmbientForm (ℝ × E) q} (h : DifferentiableAt ℝ B (t,x))
    (v : Fin q → E) :
    fderiv ℝ (fun z => B z (fun i => (0,v i))) (t,x) (1,0) =
      fderiv ℝ (fun s => slice B s x v) t 1 := by
  let f := fun z => B z (fun i => (0,v i))
  have df : DifferentiableAt ℝ f (t,x) :=
    ((ContinuousAlternatingMap.apply ℝ (ℝ × E) ℂ (fun i => (0,v i))).differentiableAt).comp (t,x) h
  let c := fun s : ℝ => (s,x)
  have dc : HasFDerivAt c (ContinuousLinearMap.inl ℝ ℝ E) t :=
    (hasFDerivAt_id t).prodMk (hasFDerivAt_const x t)
  exact (DFunLike.congr_fun (df.hasFDerivAt.comp t dc).fderiv 1).symm

lemma insert_coord {B : AmbientForm (ℝ × E) (q+1)} (h : DifferentiableAt ℝ B (t,x))
    (v : Fin q → E) (w : E) :
    fderiv ℝ (fun z => B z (timed v)) (t,x) (0,w) =
      fderiv ℝ (fun y => insertTime B t y v) x w := by
  let f := fun z => B z (timed v)
  have df : DifferentiableAt ℝ f (t,x) :=
    ((ContinuousAlternatingMap.apply ℝ (ℝ × E) ℂ (timed v)).differentiableAt).comp (t,x) h
  let c := fun y : E => (t,y)
  have dc : HasFDerivAt c (inc E) x := (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
  exact (DFunLike.congr_fun (df.hasFDerivAt.comp x dc).fderiv w).symm

theorem cartan_on_vectors {B : AmbientForm (ℝ × E) (q+1)}
    (h : ContDiff ℝ ∞ B) (t : ℝ) (x : E) (v : Fin (q+1) → E)
    (closed : extDeriv B (t,x) (timed v) = 0) :
    fderiv ℝ (fun s => slice B s x v) t 1 = extDeriv (insertTime B t) x v := by
  have db := h.differentiable (by simp) (t,x)
  rw [extDeriv_apply db,Fin.sum_univ_succ,timed_zero] at closed
  have ez : timed v 0 = (1,0) := rfl
  have es (i : Fin (q+1)) : timed v i.succ = (0,v i) := by simp [timed]
  simp only [ez,Fin.val_zero,pow_zero,one_smul,dcoord db,es,timed_remove,
    insert_coord db,Fin.val_succ,pow_succ,mul_neg_one,neg_smul,Finset.sum_neg_distrib] at closed
  rw [extDeriv_apply ((insertTime_smooth h t).differentiable (by simp) x)]
  exact sub_eq_zero.mp (by rw [sub_eq_add_neg]; exact closed)

end GraphTransfer
end

end

section

/-!
Stokes and tangency from @William7743's proof of R3.H2.R1.H2.
Charts and simplex coordinates adapted from @tharunekam. Projector identities
adapted from @AnilAlapati and @matthewalbert-tech.
https://github.com/William7743/open-math-agents/blob/013063e58e9bf4e17e662a02f3453ebe5f044e76/proofs/wp-hodge-conjecture.R3.H2.R1.H2.lean
https://github.com/lefttosolve2/open-math-agents/blob/076d4e34604bfb386f38f62706b7ad88852ce350/proofs/wp-hodge-conjecture.R2.H2.lean
-/
namespace VerifiedStokes

namespace PairCompact
open OMA.S_wp_hodge_conjecture Set
open scoped BigOperators
theorem normSum_ne_zero' {n : ℕ} {w : Fin (n + 1) → ℂ} (hw : w ≠ 0) :
    (∑ j, w j * star (w j)) ≠ 0 := by
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  have hp : 0 < ∑ j, Complex.normSq (w j) := Finset.sum_pos'
    (fun j _ => Complex.normSq_nonneg _) ⟨i, Finset.mem_univ _, Complex.normSq_pos.mpr hi⟩
  intro h0
  have hre : (∑ j, w j * star (w j)) = ((∑ j, Complex.normSq (w j) : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Complex.star_def, Complex.mul_conj]
  rw [hre, Complex.ofReal_eq_zero] at h0
  exact hp.ne' h0

theorem projPt_smul {n : ℕ} (w : Fin (n + 1) → ℂ) {α : ℂ} (hα : α ≠ 0) :
    projPt (α • w) = projPt w := by
  funext ij
  simp only [projPt, Pi.smul_apply, smul_eq_mul, star_mul']
  have hα' : α * star α ≠ 0 := mul_ne_zero hα (star_ne_zero.mpr hα)
  have hden : ∑ j, α * w j * (star α * star (w j)) = (α * star α) * ∑ j, w j * star (w j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [hden, show α * w ij.1 * (star α * star (w ij.2)) = (α * star α) * (w ij.1 * star (w ij.2))
    by ring, mul_div_mul_left _ _ hα']

end PairCompact

namespace W863SmoothChartLift

open OMA.S_wp_hodge_conjecture
open Filter Set
open scoped Topology ContDiff BigOperators

section Lift

variable {A P E : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Positive-order local lift theorem. Only continuity at the base point is
needed to enter the domain of the inverse. A complete chart parameter space
suffices even when the ambient normed space is not complete. -/
theorem contDiffAt_lift {r : ℕ∞ω} (hr : r ≠ 0)
    {f : P → E} {g : A → E} {v : A → P} {x : A}
    (hf : ContDiffAt ℝ r f (v x)) (hg : ContDiffAt ℝ r g x)
    (hv : ContinuousAt v x) (he : f ∘ v =ᶠ[𝓝 x] g)
    (L : E →L[ℝ] P) (left : Function.LeftInverse L (fderiv ℝ f (v x))) :
    ContDiffAt ℝ r v x := by
  let q : P → P := fun u => L (f u)
  have hq : ContDiffAt ℝ r q (v x) := L.contDiff.contDiffAt.comp (v x) hf
  have hid : L.comp (fderiv ℝ f (v x)) =
      (ContinuousLinearEquiv.refl ℝ P : P →L[ℝ] P) := by
    ext a
    exact left a
  have dq : HasFDerivAt q (ContinuousLinearEquiv.refl ℝ P : P →L[ℝ] P) (v x) := by
    rw [← hid]
    exact L.hasFDerivAt.comp (v x) (hf.differentiableAt hr).hasFDerivAt
  let inv := hq.localInverse dq hr
  have section_eq : ∀ᶠ y in 𝓝 (v x), inv (q y) = y :=
    (hq.hasStrictFDerivAt' dq hr).eventually_left_inverse
  have point : f (v x) = g x := he.self_of_nhds
  have hi : ContDiffAt ℝ r inv (L (g x)) := by
    rw [← point]
    exact hq.to_localInverse dq hr
  have local_eq : v =ᶠ[𝓝 x] fun y => inv (L (g y)) := by
    filter_upwards [hv section_eq, he] with y hy hey
    change f (v y) = g y at hey
    rw [← hey]
    exact hy.symm
  exact (hi.comp x (L.contDiff.contDiffAt.comp x hg)).congr_of_eventuallyEq local_eq

/-- All orders, including zero. In this formulation the local lift is
continuous on a neighborhood, precisely the zero-order regularity predicate. -/
theorem contDiffAt_lift_all {r : ℕ∞ω} {f : P → E} {g : A → E} {v : A → P} {x : A}
    (hf : ContDiffAt ℝ r f (v x)) (hg : ContDiffAt ℝ r g x)
    (hv : ContDiffAt ℝ 0 v x) (he : f ∘ v =ᶠ[𝓝 x] g)
    (L : E →L[ℝ] P) (left : Function.LeftInverse L (fderiv ℝ f (v x))) :
    ContDiffAt ℝ r v x := by
  rcases eq_or_ne r 0 with rfl | hr
  · exact hv
  · exact contDiffAt_lift hr hf hg hv.continuousAt he L left

theorem contDiffAt_lift_of_injective [FiniteDimensional ℝ E] {r : ℕ∞ω} (hr : r ≠ 0)
    {f : P → E} {g : A → E} {v : A → P} {x : A}
    (hf : ContDiffAt ℝ r f (v x)) (hg : ContDiffAt ℝ r g x)
    (hv : ContinuousAt v x) (he : f ∘ v =ᶠ[𝓝 x] g)
    (inj : Function.Injective (fderiv ℝ f (v x))) : ContDiffAt ℝ r v x := by
  obtain ⟨L, left⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional inj
  exact contDiffAt_lift hr hf hg hv he L left

end Lift

/-- The registered homogeneous-coordinate projector is real smooth at every
nonzero vector. This coordinate formula holds in all ambient dimensions. -/
theorem contDiffAt_projPt {n : ℕ} {z : Fin (n+1) → ℂ} (hz : z ≠ 0) (r : ℕ∞ω) :
    ContDiffAt ℝ r (projPt (n := n)) z := by
  apply contDiffAt_pi.mpr
  intro ij
  change ContDiffAt ℝ r (fun w : Fin (n+1) → ℂ =>
    w ij.1 * star (w ij.2) / (∑ i, w i * star (w i))) z
  have coord (i : Fin (n+1)) : ContDiffAt ℝ r (fun w : Fin (n+1) → ℂ => w i) z := by
    fun_prop
  have conj (i : Fin (n+1)) : ContDiffAt ℝ r (fun w : Fin (n+1) → ℂ => star (w i)) z :=
    Complex.conjCLE.contDiff.contDiffAt.comp z (coord i)
  have den : ContDiffAt ℝ r (fun w : Fin (n+1) → ℂ => ∑ i, w i * star (w i)) z :=
    ContDiffAt.sum fun i _ => (coord i).mul (conj i)
  simpa only [div_eq_mul_inv] using
    ((coord ij.1).mul (conj ij.2)).mul (den.fun_inv (PairCompact.normSum_ne_zero' hz))

theorem projected_chart {n d : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
    {z : HChartSpace d → Fin (n+1) → ℂ} (hl : HolLiftInto X U z)
    {p : HChartSpace d} (hp : p ∈ U) {r : ℕ∞ω} (hz : ContDiffAt ℝ r z p) :
    ContDiffAt ℝ r (fun t => projPt (z t)) p :=
  (contDiffAt_projPt (hl.2.2 p hp).1 r).comp p hz

end W863SmoothChartLift

-- W863CoordinateCauchy
/- A single Cauchy circle computes all coordinate derivatives at all nearby
centers. The integrals take values in a complete complex normed space. -/

namespace W863CoordinateCauchy

open Set Metric Complex
open scoped Real

variable {A F : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

private theorem line_derivative (y v : A) (t : ℂ) :
    HasDerivAt (fun w : ℂ => y + w • v) v t := by
  have linear : HasDerivAt (fun w : ℂ => w • v) v t := by
    have asFun : (⇑(ContinuousLinearMap.toSpanSingleton ℂ v) : ℂ → A) =
        (fun w : ℂ => w • v) := by
      funext w
      exact ContinuousLinearMap.toSpanSingleton_apply ℂ v w
    have deriv : HasDerivAt (ContinuousLinearMap.toSpanSingleton ℂ v) v t := by
      simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
        (ContinuousLinearMap.toSpanSingleton ℂ v).hasDerivAt (x := t)
    rw [asFun] at deriv
    exact deriv
  exact linear.const_add y

/-- One-variable Cauchy applied to a complex line in an open domain. -/
theorem directional {U : Set A} (ho : IsOpen U) {f : A → F}
    (hf : DifferentiableOn ℂ f U) (y v : A) {R : ℝ} (hR : 0 < R)
    (inside : ∀ t ∈ closedBall (0 : ℂ) R, y + t • v ∈ U) :
    (∮ t in C(0, R), (1 / t^2) • f (y + t • v)) =
      (2 * π * I) • fderiv ℂ f y v := by
  have hy : y ∈ U := by simpa using inside 0 (mem_closedBall_self hR.le)
  have slice : DifferentiableOn ℂ (fun t : ℂ => f (y + t • v)) (closedBall 0 R) :=
    hf.comp (fun t _ => (line_derivative y v t).differentiableAt.differentiableWithinAt) inside
  have hfy : HasFDerivAt f (fderiv ℂ f y) (y + (0 : ℂ) • v) := by
    simpa using (hf.differentiableAt (ho.mem_nhds hy)).hasFDerivAt
  have derivative : HasDerivAt (fun t : ℂ => f (y + t • v)) (fderiv ℂ f y v) 0 :=
    hfy.comp_hasDerivAt 0 (line_derivative y v 0)
  simpa only [sub_zero, derivative.deriv] using
    (DifferentiableOn.deriv_eq_smul_circleIntegral hR slice)

/-- The same radius works uniformly over all nearby centers and all vectors
in the closed unit ball, in any complex normed source. -/
theorem uniform_ball {U : Set A} (ho : IsOpen U) {f : A → F}
    (hf : DifferentiableOn ℂ f U) {x : A} (hx : x ∈ U) :
    ∃ R : ℝ, 0 < R ∧ ∀ y ∈ ball x R, ∀ v : A, ‖v‖ ≤ 1 →
      (∀ t ∈ closedBall (0 : ℂ) R, y + t • v ∈ U) ∧
      (∮ t in C(0, R), (1 / t^2) • f (y + t • v)) =
        (2 * π * I) • fderiv ℂ f y v := by
  obtain ⟨b, hb, hball⟩ := Metric.isOpen_iff.mp ho x hx
  refine ⟨b/2, half_pos hb, ?_⟩
  intro y hy v hv
  have inside (t : ℂ) (ht : t ∈ closedBall (0 : ℂ) (b/2)) : y + t • v ∈ U := by
    have ht' : ‖t‖ ≤ b/2 := by simpa only [mem_closedBall, dist_zero_right] using ht
    have hy' : ‖y-x‖ < b/2 := by simpa only [mem_ball, dist_eq_norm] using hy
    have htv : ‖t • v‖ ≤ b/2 := calc
      ‖t • v‖ ≤ ‖t‖ * ‖v‖ := norm_smul_le _ _
      _ ≤ ‖t‖ * 1 := mul_le_mul_of_nonneg_left hv (norm_nonneg _)
      _ ≤ b/2 := by rwa [mul_one]
    apply hball
    rw [mem_ball, dist_eq_norm, show y + t • v - x = (y-x) + t • v by abel]
    exact (norm_add_le _ _).trans_lt (by linarith)
  exact ⟨inside, directional ho hf y v (half_pos hb) inside⟩

/-- In a finite product the coordinate vectors have norm one for the actual
Pi supremum norm. Both the center and index may vary with a single radius. -/
theorem coordinates {d : ℕ} {U : Set (Fin d → ℂ)} (ho : IsOpen U)
    {f : (Fin d → ℂ) → F} (hf : DifferentiableOn ℂ f U) {x : Fin d → ℂ} (hx : x ∈ U) :
    ∃ R : ℝ, 0 < R ∧ ∀ y ∈ ball x R, ∀ i : Fin d,
      (∀ t ∈ closedBall (0 : ℂ) R, y + t • Pi.single i (1 : ℂ) ∈ U) ∧
      (∮ t in C(0, R), (1 / t^2) • f (y + t • Pi.single i (1 : ℂ))) =
        (2 * π * I) • fderiv ℂ f y (Pi.single i (1 : ℂ)) := by
  obtain ⟨R, hR, h⟩ := uniform_ball ho hf hx
  exact ⟨R, hR, fun y hy i => h y hy _ (by simp [Pi.norm_single])⟩

/-- Normalization used when differentiating the circle expression in the
center. The circle never passes through zero. -/
theorem normalized {U : Set A} (ho : IsOpen U) {f : A → F}
    (hf : DifferentiableOn ℂ f U) (y v : A) {R : ℝ} (hR : 0 < R)
    (inside : ∀ t ∈ closedBall (0 : ℂ) R, y + t • v ∈ U) :
    fderiv ℂ f y v = (2 * π * I)⁻¹ •
      (∮ t in C(0, R), (1 / t^2) • f (y + t • v)) := by
  rw [directional ho hf y v hR inside, smul_smul, inv_mul_cancel₀ two_pi_I_ne_zero, one_smul]

end W863CoordinateCauchy

-- W863HolomorphicC1
/- Local continuity of the first complex derivatives without a prior C¹
hypothesis. On a fixed circle the angular integrand is jointly continuous in
the center and the angle. The fixed-interval parameter integral is continuous. -/

namespace W863HolomorphicC1

open Set Metric Complex MeasureTheory
open scoped Real ContDiff Topology BigOperators

variable {A F : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

omit [CompleteSpace F] in
/-- Joint continuity under the angular integral for the actual Cauchy kernel. -/
theorem continuous_circle {U B : Set A} {f : A → F} (hf : ContinuousOn f U)
    (v : A) {R : ℝ} (hR : 0 < R)
    (inside : ∀ y ∈ B, ∀ t ∈ closedBall (0 : ℂ) R, y + t • v ∈ U) :
    ContinuousOn (fun y => ∮ t in C(0, R), (1 / t^2) • f (y + t • v)) B := by
  let z : B × ℝ → ℂ := fun p => circleMap 0 R p.2
  let S : B × ℝ → A := fun p => p.1.val + z p • v
  have cz : Continuous z := (continuous_circleMap 0 R).comp continuous_snd
  have cs : Continuous S := (continuous_subtype_val.comp continuous_fst).add
    (cz.smul continuous_const)
  have image (p : B × ℝ) : S p ∈ U := inside p.1 p.1.property _
    (sphere_subset_closedBall (circleMap_mem_sphere 0 hR.le p.2))
  have cf : Continuous (fun p : B × ℝ => f (S p)) := hf.comp_continuous cs image
  have cn (p : B × ℝ) : z p ≠ 0 := circleMap_ne_center hR.ne'
  have ck : Continuous (fun p : B × ℝ => (1 : ℂ) / (z p)^2) :=
    continuous_const.div (cz.pow 2) (fun p => pow_ne_zero _ (cn p))
  let I₀ := fun (y : B) (t : ℝ) =>
    (z (y,t) * I) • (((1 : ℂ) / (z (y,t))^2) • f (S (y,t)))
  have ci : Continuous I₀.uncurry :=
    (cz.mul continuous_const).smul (ck.smul cf)
  apply continuousOn_iff_continuous_domRestrict.mpr
  change Continuous (fun y : B => ∫ t : ℝ in 0..2*π,
    deriv (circleMap 0 R) t • ((1 / (circleMap 0 R t)^2) • f (y.val + circleMap 0 R t • v)))
  simp only [deriv_circleMap]
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ci 0 (2*π)

/-- Each fixed direction of norm at most one has a continuous directional
derivative on the entire open domain. -/
theorem continuousAt_direction {U : Set A} (ho : IsOpen U) {f : A → F}
    (hf : DifferentiableOn ℂ f U) {x : A} (hx : x ∈ U) (v : A) (hv : ‖v‖ ≤ 1) :
    ContinuousAt (fun y => fderiv ℂ f y v) x := by
  obtain ⟨R, hR, h⟩ := W863CoordinateCauchy.uniform_ball ho hf hx
  have disks (y : A) (hy : y ∈ ball x R) := (h y hy v hv).1
  have circ := continuous_circle hf.continuousOn v hR disks
  have hcont : ContinuousOn (fun y => fderiv ℂ f y v) (ball x R) :=
    (continuousOn_const.smul circ).congr fun y hy =>
      W863CoordinateCauchy.normalized ho hf y v hR (disks y hy)
  exact hcont.continuousAt (ball_mem_nhds _ hR)

omit [CompleteSpace F] in
/-- Expand an arbitrary direction in the standard basis of the finite product. -/
theorem expand {d : ℕ} (T : (Fin d → ℂ) →L[ℂ] F) (v : Fin d → ℂ) :
    T v = ∑ i, v i • T (Pi.single i (1 : ℂ)) := by
  have hv : v = ∑ i, v i • Pi.single i (1 : ℂ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  calc
    T v = T (∑ i, v i • Pi.single i (1 : ℂ)) := congrArg T hv
    _ = _ := by simp

theorem continuousOn_direction {d : ℕ} {U : Set (Fin d → ℂ)} (ho : IsOpen U)
    {f : (Fin d → ℂ) → F} (hf : DifferentiableOn ℂ f U) (v : Fin d → ℂ) :
    ContinuousOn (fun y => fderiv ℂ f y v) U := by
  apply continuousOn_of_forall_continuousAt
  intro x hx
  have hc (i : Fin d) : ContinuousAt (fun y => fderiv ℂ f y (Pi.single i (1 : ℂ))) x :=
    continuousAt_direction ho hf hx _ (by simp [Pi.norm_single])
  have sum : ContinuousAt (fun y => ∑ i : Fin d, v i • fderiv ℂ f y (Pi.single i (1 : ℂ))) x :=
    tendsto_finsetSum _ fun i _ => continuousAt_const.smul (hc i)
  exact sum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => expand (fderiv ℂ f y) v)

/-- Complex differentiability on the open domain implies C¹ in arbitrary finite
complex dimension. No smoothness of the derivative was assumed. -/
theorem contDiffOn_one {d : ℕ} {U : Set (Fin d → ℂ)} (ho : IsOpen U)
    {f : (Fin d → ℂ) → F} (hf : DifferentiableOn ℂ f U) : ContDiffOn ℂ 1 f U := by
  change ContDiffOn ℂ ((0 : ℕ∞ω) + 1) f U
  apply contDiffOn_succ_of_fderiv_apply hf (by simp)
  intro v
  rw [contDiffOn_zero]
  exact (continuousOn_direction ho hf v).congr fun x hx => by
    rw [fderivWithin_of_isOpen ho hx]

end W863HolomorphicC1

-- W863HolomorphicDerivative
/- Holomorphicity of the first coordinate derivative. Differentiate one fixed
Cauchy circle with respect to its complex center. A compact product of a
smaller closed center ball and the closed angular interval bounds all of
the operator-valued derivatives by one integrable constant. -/

namespace W863HolomorphicDerivative

open Set Metric Complex MeasureTheory Filter
open scoped Real Interval ContDiff Topology BigOperators

variable {A F : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A] [ProperSpace A]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

omit [CompleteSpace F] in
theorem differentiableAt_circle {U : Set A} (ho : IsOpen U) {f : A → F}
    (hf : DifferentiableOn ℂ f U) (hD : ContinuousOn (fderiv ℂ f) U)
    (x v : A) {R : ℝ} (hR : 0 < R)
    (inside : ∀ y ∈ ball x R, ∀ t ∈ closedBall (0 : ℂ) R, y + t • v ∈ U) :
    DifferentiableAt ℂ (fun y => ∮ t in C(0, R), (1 / t^2) • f (y + t • v)) x := by
  let z := circleMap 0 R
  let k : ℝ → ℂ := fun t => (z t * I) * (1 / (z t)^2)
  let F₀ : A → ℝ → F := fun y t => k t • f (y + z t • v)
  let F₁ : A → ℝ → A →L[ℂ] F := fun y t => k t • fderiv ℂ f (y + z t • v)
  have cz : Continuous z := continuous_circleMap 0 R
  have nz (t : ℝ) : z t ≠ 0 := circleMap_ne_center hR.ne'
  have ck : Continuous k := (cz.mul continuous_const).mul
    (continuous_const.div (cz.pow 2) (fun t => pow_ne_zero _ (nz t)))
  have inz (y : A) (hy : y ∈ ball x R) (t : ℝ) : y + z t • v ∈ U :=
    inside y hy _ (sphere_subset_closedBall (circleMap_mem_sphere 0 hR.le t))
  have c₀ (y : A) (hy : y ∈ ball x R) : Continuous (F₀ y) :=
    ck.smul (hf.continuousOn.comp_continuous
      (continuous_const.add (cz.smul continuous_const)) (inz y hy))
  have c₁ (y : A) (hy : y ∈ ball x R) : Continuous (F₁ y) :=
    ck.smul (hD.comp_continuous (continuous_const.add (cz.smul continuous_const)) (inz y hy))
  let K : Set (A × ℝ) := closedBall x (R/2) ×ˢ uIcc 0 (2*π)
  have compact : IsCompact K := (isCompact_closedBall x (R/2)).prod isCompact_uIcc
  have image : MapsTo (fun p : A × ℝ => p.1 + z p.2 • v) K U := by
    intro p hp
    exact inz p.1 ((mem_closedBall.mp hp.1).trans_lt (half_lt_self hR)) p.2
  have cprod : ContinuousOn (fun p : A × ℝ => F₁ p.1 p.2) K :=
    (ck.comp continuous_snd).continuousOn.smul (hD.comp
      (continuous_fst.add ((cz.comp continuous_snd).smul continuous_const)).continuousOn image)
  obtain ⟨M, hM⟩ := compact.exists_bound_of_continuousOn cprod
  have deriv_center (y : A) (hy : y ∈ ball x R) (t : ℝ) :
      HasFDerivAt (fun w => F₀ w t) (F₁ y t) y := by
    have trans : HasFDerivAt (fun w : A => w + z t • v) (ContinuousLinearMap.id ℂ A) y :=
      (hasFDerivAt_id y).add_const _
    have df := (hf.differentiableAt (ho.mem_nhds (inz y hy t))).hasFDerivAt
    simpa [F₀, F₁, Function.comp_def, Pi.smul_def] using (df.comp y trans).const_smul (k t)
  have smaller : ball x (R/2) ⊆ ball x R :=
    ball_subset_ball (half_le_self hR.le)
  have H : HasFDerivAt (fun y => ∫ t : ℝ in 0..2*π, F₀ y t)
      (∫ t : ℝ in 0..2*π, F₁ x t) x := by
    apply intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := F₀) (F' := F₁) (μ := volume) (bound := fun _ => M) (ball_mem_nhds x (half_pos hR))
    · filter_upwards [ball_mem_nhds x (half_pos hR)] with y hy
      exact (c₀ y (smaller hy)).aestronglyMeasurable
    · exact (c₀ x (mem_ball_self hR)).intervalIntegrable _ _
    · exact (c₁ x (mem_ball_self hR)).aestronglyMeasurable
    · exact Eventually.of_forall fun t ht y hy =>
        hM (y,t) ⟨ball_subset_closedBall hy, uIoc_subset_uIcc ht⟩
    · exact intervalIntegrable_const
    · exact Eventually.of_forall fun t _ y hy => deriv_center y (smaller hy) t
  change DifferentiableAt ℂ (fun y => ∫ t : ℝ in 0..2*π,
    deriv (circleMap 0 R) t •
      ((1 / (circleMap 0 R t)^2) • f (y + circleMap 0 R t • v))) x
  simp only [deriv_circleMap, smul_smul]
  exact H.differentiableAt

/-- The class of holomorphic maps on any open finite complex product is closed
under taking a first coordinate derivative. -/
theorem coordinate {d : ℕ} {U : Set (Fin d → ℂ)} (ho : IsOpen U)
    {f : (Fin d → ℂ) → F} (hf : DifferentiableOn ℂ f U) (i : Fin d) :
    DifferentiableOn ℂ (fun y => fderiv ℂ f y (Pi.single i (1 : ℂ))) U := by
  have hD := (W863HolomorphicC1.contDiffOn_one ho hf).continuousOn_fderiv_of_isOpen ho le_rfl
  intro x hx
  obtain ⟨R, hR, h⟩ := W863CoordinateCauchy.coordinates ho hf hx
  let v : Fin d → ℂ := Pi.single i 1
  have disks (y : Fin d → ℂ) (hy : y ∈ ball x R) := (h y hy i).1
  have dc := differentiableAt_circle ho hf hD x v hR disks
  have H := dc.const_smul ((2 * π * I)⁻¹)
  apply DifferentiableAt.differentiableWithinAt
  apply H.congr_of_eventuallyEq
  filter_upwards [ball_mem_nhds x hR] with y hy
  exact W863CoordinateCauchy.normalized ho hf y v hR (disks y hy)

end W863HolomorphicDerivative

-- W863HolomorphicCharts
/- All finite regularities for holomorphic maps on finite products of complex
lines. The only analytic induction step is closedness under a first coordinate
derivative. In particular the actual registered chart parametrizations are
smooth as real maps in every complex dimension. -/

namespace W863HolomorphicCharts

open OMA.S_wp_hodge_conjecture Set Filter
open scoped ContDiff Topology BigOperators

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

theorem finite_order {d : ℕ} {U : Set (Fin d → ℂ)} (ho : IsOpen U)
    {f : (Fin d → ℂ) → F} (hf : DifferentiableOn ℂ f U) (r : ℕ) :
    ContDiffOn ℂ r f U := by
  induction r generalizing f with
  | zero => exact contDiffOn_zero.mpr hf.continuousOn
  | succ r ih =>
    rw [Nat.cast_succ]
    apply contDiffOn_succ_of_fderiv_apply hf (by simp)
    intro v
    have each (i : Fin d) :
        ContDiffOn ℂ r (fun x => fderiv ℂ f x (Pi.single i (1 : ℂ))) U :=
      ih (f := fun x => fderiv ℂ f x (Pi.single i (1 : ℂ)))
        (W863HolomorphicDerivative.coordinate ho hf i)
    have total : ContDiffOn ℂ r
        (fun x => ∑ i : Fin d, v i • fderiv ℂ f x (Pi.single i (1 : ℂ))) U :=
      ContDiffOn.sum fun i _ => contDiffOn_const.smul (each i)
    exact total.congr fun x hx => by
      rw [fderivWithin_of_isOpen ho hx]
      exact W863HolomorphicC1.expand (fderiv ℂ f x) v

theorem complex_smooth {d : ℕ} {U : Set (Fin d → ℂ)} (ho : IsOpen U)
    {f : (Fin d → ℂ) → F} (hf : DifferentiableOn ℂ f U) : ContDiffOn ℂ ∞ f U :=
  contDiffOn_infty.mpr fun r => finite_order ho hf r

/-- Every registered holomorphic chart, including its real-projector
normalization, is smooth on its full open chart domain. -/
theorem projected {n d : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
    {z : HChartSpace d → Fin (n+1) → ℂ} (hl : HolLiftInto X U z) :
    ContDiffOn ℝ ∞ (fun p => projPt (z p)) U := by
  intro p hp
  apply ContDiffAt.contDiffWithinAt
  apply W863SmoothChartLift.projected_chart hl hp
  exact (((complex_smooth hl.1 hl.2.1).restrict_scalars ℝ) p hp).contDiffAt (hl.1.mem_nhds hp)

/-- A smooth ambient map with a continuous local lift to a registered
immersed chart automatically has smooth chart coordinates. -/
theorem lifted {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {n d : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
    {z : HChartSpace d → Fin (n+1) → ℂ} (hl : HolLiftInto X U z)
    {G : A → HSpace n} {v : A → HChartSpace d} {x : A} (hp : v x ∈ U)
    (hG : ContDiffAt ℝ ∞ G x) (hv : ContinuousAt v x)
    (he : (fun p => projPt (z p)) ∘ v =ᶠ[𝓝 x] G)
    (inj : Function.Injective (fderiv ℝ (fun p => projPt (z p)) (v x))) :
    ContDiffAt ℝ ∞ v x :=
  W863SmoothChartLift.contDiffAt_lift_of_injective (by simp)
    ((projected hl _ hp).contDiffAt (hl.1.mem_nhds hp)) hG hv he inj

end W863HolomorphicCharts

namespace W863SimplexInterior

open OMA.S_wp_hodge_conjecture
open Filter
open scoped Topology BigOperators

abbrev affine {j : ℕ} (t : BarySimplex j) : Param j := fun i => t.val i.succ

theorem affine_mem {j : ℕ} (t : BarySimplex j) :
    affine t ∈ OMA.S_wp_hodge_conjecture.stdSimplex j := by
  refine ⟨fun i => t.property.1 i.succ, ?_⟩
  have total := t.property.2
  rw [Fin.sum_univ_succ] at total
  change (∑ i : Fin j, t.val i.succ) ≤ 1
  linarith [t.property.1 0]

/-- Restore the omitted zeroth barycentric coordinate as one minus the other
coordinates' sum. This also applies to the zero-dimensional simplex. -/
noncomputable def bary {j : ℕ} (u : Param j)
    (hu : u ∈ OMA.S_wp_hodge_conjecture.stdSimplex j) : BarySimplex j :=
  ⟨Fin.cons (1 - ∑ i, u i) u, fun i => Fin.cases (sub_nonneg.mpr hu.2)
    (fun i => hu.1 i) i, by
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      exact sub_add_cancel _ _⟩

theorem affine_bary {j : ℕ} (u : Param j) (hu : u ∈ OMA.S_wp_hodge_conjecture.stdSimplex j) :
    affine (bary u hu) = u := by
  funext i
  change Fin.cons (α := fun _ : Fin (j+1) => ℝ) (1 - ∑ b, u b) u i.succ = u i
  exact Fin.cons_succ (α := fun _ : Fin (j+1) => ℝ) (1 - ∑ b, u b) u i

theorem bary_affine {j : ℕ} (t : BarySimplex j) : bary (affine t) (affine_mem t) = t := by
  apply Subtype.ext
  funext i
  refine Fin.cases ?_ (fun b => ?_) i
  · change 1 - (∑ b : Fin j, t.val b.succ) = t.val 0
    have total := t.property.2
    rw [Fin.sum_univ_succ] at total
    linarith
  · exact congrFun (affine_bary (affine t) (affine_mem t)) b

theorem extensions_eqOn {j : ℕ} {E : Type*} [TopologicalSpace E] (s : Simplex j E)
    (g h : Param j → E) (hg : ∀ t, g (affine t) = s t) (hh : ∀ t, h (affine t) = s t) :
    Set.EqOn g h (OMA.S_wp_hodge_conjecture.stdSimplex j) := by
  intro u hu
  simpa only [affine_bary] using (hg (bary u hu)).trans (hh (bary u hu)).symm

theorem extensions_germ {j : ℕ} {E : Type*} [TopologicalSpace E] (s : Simplex j E)
    (g h : Param j → E) (hg : ∀ t, g (affine t) = s t) (hh : ∀ t, h (affine t) = s t)
    {u : Param j} (hu : u ∈ interior (OMA.S_wp_hodge_conjecture.stdSimplex j)) :
    g =ᶠ[𝓝 u] h :=
  Filter.mem_of_superset (isOpen_interior.mem_nhds hu)
    (fun _ hv => extensions_eqOn s g h hg hh (interior_subset hv))

theorem extension_derivative {j : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Simplex j E) (hs : IsSmoothSimplex s) (g : Param j → E)
    (hg : ∀ t, g (affine t) = s t) {u : Param j}
    (hu : u ∈ interior (OMA.S_wp_hodge_conjecture.stdSimplex j)) :
    simplexExtension s u = g u ∧ fderiv ℝ (simplexExtension s) u = fderiv ℝ g u := by
  have pick (t : BarySimplex j) : simplexExtension s (affine t) = s t := by
    rw [simplexExtension, dif_pos hs]
    exact hs.choose_spec.2 t
  exact ⟨extensions_eqOn s _ _ pick hg (interior_subset hu),
    (extensions_germ s _ _ pick hg hu).fderiv_eq⟩

end W863SimplexInterior

-- W863SimplexSlice
/- Slice the registered affine simplex along an arbitrary coordinate. This uses
the volume-preserving finite product splitting and ordinary Bochner Fubini;
the equality is in Lebesgue measure, with no factorial or Jacobian factor. -/

namespace W863SimplexSlice

open MeasureTheory Set
open OMA.S_wp_hodge_conjecture (Param)
open scoped BigOperators

noncomputable def height {n : ℕ} (u : Param n) : ℝ := 1 - ∑ j, u j

theorem closed_domain (n : ℕ) : IsClosed (OMA.S_wp_hodge_conjecture.stdSimplex n) := by
  have h : OMA.S_wp_hodge_conjecture.stdSimplex n = (⋂ j : Fin n, {u : Param n | 0 ≤ u j}) ∩
      {u : Param n | ∑ j, u j ≤ 1} := by
    ext u
    simp [OMA.S_wp_hodge_conjecture.stdSimplex]
  rw [h]
  exact (isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)).inter
    (isClosed_le (continuous_finsetSum Finset.univ fun j _ => continuous_apply j) continuous_const)

theorem compact_domain (n : ℕ) : IsCompact (OMA.S_wp_hodge_conjecture.stdSimplex n) := by
  apply (show IsCompact (Icc (0 : Param n) 1) from isCompact_Icc).of_isClosed_subset (closed_domain n)
  intro u hu
  refine ⟨hu.1, fun j => ?_⟩
  exact (Finset.single_le_sum (fun i _ => hu.1 i) (Finset.mem_univ j)).trans hu.2

theorem height_nonneg {n : ℕ} {u : Param n} (hu : u ∈ OMA.S_wp_hodge_conjecture.stdSimplex n) : 0 ≤ height u :=
  sub_nonneg.mpr hu.2

theorem insert_mem_iff {n : ℕ} (i : Fin (n + 1)) (t : ℝ) (u : Param n) :
    i.insertNth t u ∈ OMA.S_wp_hodge_conjecture.stdSimplex (n + 1) ↔ u ∈ OMA.S_wp_hodge_conjecture.stdSimplex n ∧ t ∈ Icc 0 (height u) := by
  let w : Param (n+1) := Fin.insertNth (α := fun _ : Fin (n+1) => ℝ) i t u
  change ((∀ r, 0 ≤ w r) ∧ (∑ r, w r) ≤ 1) ↔
    ((∀ j, 0 ≤ u j) ∧ (∑ j, u j) ≤ 1) ∧ 0 ≤ t ∧ t ≤ 1 - ∑ j, u j
  dsimp only [w]
  rw [Fin.forall_iff_succAbove i, Fin.sum_univ_succAbove _ i]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  constructor
  · rintro ⟨⟨ht, hu⟩, hs⟩
    exact ⟨⟨hu, by linarith⟩, ht, by linarith⟩
  · rintro ⟨⟨hu, _⟩, ht, htop⟩
    exact ⟨⟨ht, hu⟩, by linarith⟩

/-- Every integrable function on the simplex admits the indicated coordinate slice. -/
theorem integral_slice {n : ℕ} (i : Fin (n + 1)) (f : Param (n + 1) → ℂ)
    (hf : IntegrableOn f (OMA.S_wp_hodge_conjecture.stdSimplex (n + 1))) :
    (∫ z in OMA.S_wp_hodge_conjecture.stdSimplex (n + 1), f z) =
      ∫ u in OMA.S_wp_hodge_conjecture.stdSimplex n, ∫ t in Icc 0 (height u), f (i.insertNth t u) := by
  classical
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
  have hp : MeasurePreserving e.symm (volume : Measure (ℝ × Param n)) volume :=
    MeasurePreserving.symm e (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i)
  let g := (OMA.S_wp_hodge_conjecture.stdSimplex (n + 1)).indicator f
  have hg : Integrable g := (integrable_indicator_iff (closed_domain _).measurableSet).mpr hf
  let inner := fun u : Param n => ∫ t in Icc 0 (height u), f (i.insertNth t u)
  have point (u : Param n) (t : ℝ) :
      g (i.insertNth t u) = if u ∈ OMA.S_wp_hodge_conjecture.stdSimplex n then
        (Icc 0 (height u)).indicator (fun r => f (i.insertNth r u)) t else 0 := by
    by_cases hu : u ∈ OMA.S_wp_hodge_conjecture.stdSimplex n <;> by_cases ht : t ∈ Icc 0 (height u) <;>
      simp [g, Set.indicator, insert_mem_iff, hu, ht]
  calc
    _ = ∫ z, g z := (integral_indicator (closed_domain _).measurableSet).symm
    _ = ∫ p : ℝ × Param n, g (e.symm p) := (hp.integral_comp' g).symm
    _ = ∫ u : Param n, ∫ t : ℝ, g (i.insertNth t u) :=
      integral_prod_symm _ (hp.integrable_comp_of_integrable hg)
    _ = ∫ u : Param n, (OMA.S_wp_hodge_conjecture.stdSimplex n).indicator inner u := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro u
      by_cases hu : u ∈ OMA.S_wp_hodge_conjecture.stdSimplex n
      · rw [Set.indicator_of_mem hu]
        calc
          _ = ∫ t : ℝ, (Icc 0 (height u)).indicator (fun r => f (i.insertNth r u)) t :=
            integral_congr_ae (Filter.Eventually.of_forall fun t => by
              simpa only [if_pos hu] using point u t)
          _ = inner u := integral_indicator measurableSet_Icc
      · rw [Set.indicator_of_notMem hu]
        calc
          _ = ∫ _t : ℝ, (0 : ℂ) :=
            integral_congr_ae (Filter.Eventually.of_forall fun t => by
              simpa only [if_neg hu] using point u t)
          _ = 0 := by simp
    _ = _ := integral_indicator (closed_domain _).measurableSet

end W863SimplexSlice

namespace W863BernsteinNatural

open OMA.S_wp_hodge_conjecture
open scoped BigOperators

theorem map_coord {j l : ℕ} (u : Fin (j+1) → Fin (l+1)) (x : BarySimplex j)
    (y : Fin (l+1)) :
    (_root_.stdSimplex.map u x).val y =
      ∑ a : Fin (j+1), if u a = y then x.val a else 0 := by
  classical
  change FunOnFinite.linearMap ℝ ℝ u x.val y = _
  rw [FunOnFinite.linearMap_apply_apply, Finset.sum_filter]
end W863BernsteinNatural

open MeasureTheory Set Filter
open scoped Topology ContDiff BigOperators
open OMA.S_wp_hodge_conjecture
namespace SimplexStokes
noncomputable section
variable {n : ℕ}

def basisVec (i : Fin n) : Param n := Pi.single i (1 : ℝ)

def topFrame (i : Fin n) : Param (n+1) :=
  basisVec i.succ - basisVec 0

/-- Column subtraction without choosing a matrix representation of the form. -/
lemma subtract_first {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E [⋀^Fin (n+1)]→L[ℝ] ℂ) (v : Fin (n+1) → E) :
    f (Fin.cons (v 0) (fun i : Fin n => v i.succ - v 0)) = f v := by
  classical
  let w : Finset (Fin n) → Fin (n+1) → E := fun s =>
    Fin.cons (v 0) (fun i : Fin n => if i ∈ s then v i.succ - v 0 else v i.succ)
  have h (s : Finset (Fin n)) : f (w s) = f v := by
    induction s using Finset.induction_on with
    | empty =>
      have eq : w ∅ = v := by
        funext i
        cases i using Fin.cases <;> simp [w]
      rw [eq]
    | @insert i s hi ih =>
      have eq : w (insert i s) = Function.update (w s) i.succ (w s i.succ - w s 0) := by
        funext j
        cases j using Fin.cases with
        | zero => simp [w,Ne.symm (Fin.succ_ne_zero i)]
        | succ j =>
          by_cases h : j = i
          · subst j; simp [w,hi]
          · simp [w,h]
      have zero : f (Function.update (w s) i.succ (w s 0)) = 0 :=
        f.map_eq_zero_of_eq _ (i := i.succ) (j := 0) (by simp [Ne.symm (Fin.succ_ne_zero i)]) (Fin.succ_ne_zero _)
      rw [eq,f.map_update_sub,Function.update_eq_self,zero,sub_zero,ih]
  simpa only [w,Finset.mem_univ,if_true] using h Finset.univ

/-- The slant facet carries the alternating sum of all coordinate minors. -/
lemma slant_orientation (η : Param (n+1) [⋀^Fin n]→L[ℝ] ℂ) :
    η topFrame = ∑ i : Fin (n+1), (-1) ^ i.val • η (i.removeNth basisVec) := by
  let L : Param (n+1) →L[ℝ] ℝ := ∑ i : Fin (n+1), ContinuousLinearMap.proj i
  have hL (i : Fin (n+1)) : L (basisVec i) = 1 := by
    simp [L,basisVec,Pi.single_apply]
  let F := ContinuousAlternatingMap.alternatizeUncurryFin (L.smulRight η)
  have base : F basisVec = ∑ i : Fin (n+1), (-1) ^ i.val • η (i.removeNth basisVec) := by
    simp only [F,ContinuousAlternatingMap.alternatizeUncurryFin_apply,
      ContinuousLinearMap.smulRight_apply,hL,one_smul]
  rw [← base,← subtract_first F basisVec]
  unfold F
  rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply,Fin.sum_univ_succ]
  simp [ContinuousLinearMap.smulRight_apply,hL]
  rfl

open W863SimplexSlice

abbrev Domain (n : ℕ) := OMA.S_wp_hodge_conjecture.stdSimplex n

def ins (i : Fin (n+1)) (t : ℝ) (x : Param n) : Param (n+1) :=
  i.insertNth t x

def topChart (i : Fin (n+1)) (x : Param n) : Param (n+1) :=
  ins i (height x) x

lemma swap_insert (i : Fin (n+1)) (a b : ℝ) (x : Param n) :
    ins i.castSucc a (ins i b x) = ins i.succ b (ins i a x) := by
  unfold ins
  apply Fin.insertNth_eq_iff.mpr
  constructor
  · rw [← Fin.succAbove_succ_self i,Fin.insertNth_apply_succAbove,Fin.insertNth_apply_same]
  · apply Fin.insertNth_eq_iff.mpr
    constructor
    · rw [Fin.removeNth_apply,Fin.succAbove_castSucc_self,Fin.insertNth_apply_same]
    · rw [Fin.removeNth_removeNth_eq_swap,Fin.succAbove_castSucc_self,Fin.predAbove_castSucc_self,
        Fin.removeNth_insertNth,Fin.removeNth_insertNth]

lemma height_ins (i : Fin (n+1)) (t : ℝ) (x : Param n) :
    height (ins i t x) = height x - t := by
  unfold height ins
  rw [Fin.sum_univ_succAbove _ i]
  simp only [Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
  ring

lemma adjacent (i : Fin (n+1)) (t : ℝ) (x : Param n) :
    topChart i.castSucc (ins i t x) = topChart i.succ (ins i (height x-t) x) := by
  unfold topChart
  rw [height_ins,swap_insert,height_ins,sub_sub_cancel]

lemma continuous_height : Continuous (height (n := n)) :=
  continuous_const.sub (continuous_finsetSum _ fun i _ => continuous_apply i)

lemma continuous_top (i : Fin (n+1)) : Continuous (topChart i) :=
  Continuous.finInsertNth (A := fun _ => ℝ) i continuous_height continuous_id

lemma continuous_base (i : Fin (n+1)) : Continuous (ins i 0) :=
  Continuous.finInsertNth (A := fun _ => ℝ) i continuous_const continuous_id

lemma integral_chart {f : Param (n+1) → ℂ} (hf : Continuous f)
    (i : Fin (n+1)) :
    (∫ x in Domain n, f (topChart i x)) = ∫ x in Domain n, f (topChart 0 x) := by
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih =>
    rw [← ih]
    cases n with
    | zero => exact Fin.elim0 i
    | succ n =>
      have integ (r : Fin (n+2)) :
          IntegrableOn (fun x => f (topChart r x)) (Domain (n+1)) :=
        (hf.comp (continuous_top r)).continuousOn.integrableOn_compact (compact_domain _)
      rw [integral_slice i _ (integ i.succ),integral_slice i _ (integ i.castSucc)]
      apply setIntegral_congr_fun (closed_domain _).measurableSet
      intro x hx
      have h := height_nonneg hx
      change (∫ t in Icc (0:ℝ) (height x), f (topChart i.succ (ins i t x))) =
        ∫ t in Icc (0:ℝ) (height x), f (topChart i.castSucc (ins i t x))
      simp only [adjacent,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le h]
      simpa only [sub_self,sub_zero] using
        (intervalIntegral.integral_comp_sub_left (a := 0) (b := height x)
          (fun t => f (topChart i.succ (ins i t x))) (height x)).symm

lemma ins_affine (i : Fin (n+1)) (t : ℝ) (x : Param n) :
    ins i t x = ins i 0 x + t • basisVec i := by
  funext j
  revert j
  rw [Fin.forall_iff_succAbove i]
  constructor
  · simp [ins,basisVec]
  · intro k
    simp [ins,basisVec,i.succAbove_ne k]

lemma ins_deriv (i : Fin (n+1)) (x : Param n) (t : ℝ) :
    HasDerivAt (fun r => ins i r x) (basisVec i) t := by
  have eq : (fun r => ins i r x) = fun r => ins i 0 x + r • basisVec i :=
    funext fun _ => ins_affine i _ x
  rw [eq]
  simpa only [id_eq,one_smul] using
    (((hasDerivAt_id' t).smul_const (basisVec i)).const_add (ins i 0 x))

lemma derivative_slice (i : Fin (n+1)) {f : Param (n+1) → ℂ} (hf : ContDiff ℝ 1 f) :
    (∫ x in Domain (n+1), fderiv ℝ f x (basisVec i)) =
    (∫ x in Domain n, f (topChart i x)) - ∫ x in Domain n, f (ins i 0 x) := by
  have h : Continuous (fun x => fderiv ℝ f x (basisVec i)) :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have top : IntegrableOn (fun x => f (topChart i x)) (Domain n) :=
    (hf.continuous.comp (continuous_top i)).continuousOn.integrableOn_compact (compact_domain _)
  have low : IntegrableOn (fun x => f (ins i 0 x)) (Domain n) :=
    (hf.continuous.comp (continuous_base i)).continuousOn.integrableOn_compact (compact_domain _)
  rw [integral_slice i _ (h.continuousOn.integrableOn_compact (compact_domain _)),← integral_sub top low]
  apply setIntegral_congr_fun (closed_domain _).measurableSet
  intro x hx
  have r : Continuous (fun t => ins i t x) := continuous_iff_continuousAt.mpr fun t =>
    (ins_deriv i x t).continuousAt
  change (∫ t in Icc 0 (height x), fderiv ℝ f (ins i t x) (basisVec i)) =
    f (ins i (height x) x) - f (ins i 0 x)
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (height_nonneg hx)]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f := fun t => f (ins i t x)) (height_nonneg hx)
    (hf.continuous.comp r).continuousOn
    (fun t _ => ((hf.differentiable one_ne_zero).differentiableAt.hasFDerivAt).comp_hasDerivAt t
      (ins_deriv i x t))
    ((h.comp r).intervalIntegrable _ _)

lemma eval_smooth {U E : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {r : WithTop ℕ∞}
    {η : U → E [⋀^Fin n]→L[ℝ] ℂ} {v : U → Fin n → E}
    (hη : ContDiff ℝ r η) (hv : ∀ i, ContDiff ℝ r (fun x => v x i)) :
    ContDiff ℝ r (fun x => η x (v x)) := by
  induction n with
  | zero =>
    have eq : (fun x => η x (v x)) = fun x => η x 0 := by
      funext x
      rw [Subsingleton.elim (v x) 0]
    rw [eq]
    exact (ContinuousAlternatingMap.apply ℝ E ℂ (0 : Fin 0 → E)).contDiff.comp hη
  | succ n ih =>
    let l := (ContinuousAlternatingMap.curryLeftLI
      (𝕜 := ℝ) (E := E) (F := ℂ) (n := n)).toContinuousLinearMap
    have h := ih (v := fun x => Fin.tail (v x))
      ((l.contDiff.comp hη).clm_apply (hv 0)) (fun i => hv i.succ)
    have eq : (fun x => η x (v x)) =
        fun x => (l (η x) (v x 0)) (Fin.tail (v x)) := by
      funext x
      change η x (v x) = η x (Fin.cons (v x 0) (Fin.tail (v x)))
      rw [Fin.cons_self_tail]
    rw [eq]
    exact h

lemma top_expansion (η : Param (n+1) [⋀^Fin n]→L[ℝ] ℂ) :
    η topFrame = ∑ i : Fin (n+1), (-1 : ℂ)^i.val * η (i.removeNth basisVec) := by
  simpa only [zsmul_eq_mul,Int.cast_pow,Int.cast_neg,Int.cast_one] using slant_orientation η

lemma d_expansion {η : AmbientForm (Param (n+1)) n} {x : Param (n+1)}
    (h : DifferentiableAt ℝ η x) :
    extDeriv η x basisVec = ∑ i : Fin (n+1), (-1 : ℂ)^i.val *
      fderiv ℝ (fun y => η y (i.removeNth basisVec)) x (basisVec i) := by
  simpa only [zsmul_eq_mul,Int.cast_pow,Int.cast_neg,Int.cast_one] using extDeriv_apply h basisVec

lemma int_linear {m : ℕ} (a : Fin m → ℂ) {f : Fin m → Param n → ℂ}
    (hf : ∀ i, Continuous (f i)) {g : Param n → ℂ} (eq : ∀ x, g x = ∑ i, a i * f i x) :
    (∫ x in Domain n, g x) = ∑ i, a i * ∫ x in Domain n, f i x := by
  have h (i : Fin m) (_ : i ∈ Finset.univ) :
      Integrable (fun x => a i * f i x) (volume.restrict (Domain n)) :=
    (continuous_const.mul (hf i)).continuousOn.integrableOn_compact (compact_domain _)
  rw [funext eq,integral_finsetSum _ h]
  exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _

set_option maxHeartbeats 600000 in
/-- Stokes in the registered affine simplex coordinates, including n = 0. -/
theorem stokes_domain {η : AmbientForm (Param (n+1)) n} (d : Differentiable ℝ η)
    (h : ∀ v : Fin n → Param (n+1), ContDiff ℝ 1 fun y => η y v) :
    (∫ x in Domain (n+1), extDeriv η x basisVec) =
      (∫ x in Domain n, η (topChart 0 x) topFrame) -
        ∑ i : Fin (n+1), (-1 : ℂ)^i.val * ∫ x in Domain n, η (ins i 0 x) (i.removeNth basisVec) := by
  let f := fun (i : Fin (n+1)) (x : Param (n+1)) => η x (i.removeNth basisVec)
  let a := fun i : Fin (n+1) => (-1 : ℂ)^i.val
  have hf (i) : ContDiff ℝ 1 (f i) := h _
  have hd (i) : Continuous (fun x => fderiv ℝ (f i) x (basisVec i)) :=
    ((hf i).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have ht (i) : Continuous (fun x => f i (topChart 0 x)) :=
    (hf i).continuous.comp (continuous_top _)
  rw [int_linear a hd (fun x => d_expansion (d x)),
      int_linear a ht (fun x => top_expansion (η (topChart 0 x))), ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [derivative_slice i (hf i),integral_chart (hf i).continuous i,mul_sub]

open W863SimplexInterior W863BernsteinNatural

lemma face_val (t : BarySimplex n) (i : Fin (n+2)) (l : Fin (n+1)) :
    (_root_.stdSimplex.map i.succAbove t).val (i.succAbove l) = t.val l := by
  rw [map_coord]
  simp only [Fin.succAbove_right_inj,Finset.sum_ite_eq',Finset.mem_univ,if_true]

lemma top_affine (t : BarySimplex n) :
    affine (_root_.stdSimplex.map (0 : Fin (n+2)).succAbove t) =
      topChart 0 (affine t) := by
  funext i
  change (_root_.stdSimplex.map (0 : Fin (n+2)).succAbove t).val
    ((0 : Fin (n+2)).succAbove i) = _
  rw [face_val]
  cases i using Fin.cases with
  | zero =>
    rw [topChart,ins,Fin.insertNth_apply_same]
    have total := t.property.2
    rw [Fin.sum_univ_succ] at total
    exact eq_sub_of_add_eq total
  | succ i =>
    exact (Fin.insertNth_apply_succAbove (α := fun _ => ℝ) 0 (height (affine t))
      (affine t) i).symm

lemma base_affine (t : BarySimplex n) (i : Fin (n+1)) :
    affine (_root_.stdSimplex.map i.succ.succAbove t) =
      ins i 0 (affine t) := by
  symm
  unfold ins
  apply Fin.insertNth_eq_iff.mpr
  constructor
  · change 0 = (_root_.stdSimplex.map i.succ.succAbove t).val i.succ
    rw [map_coord]
    simp [Fin.succAbove_ne]
  · funext l
    change t.val l.succ =
      (_root_.stdSimplex.map i.succ.succAbove t).val (i.succAbove l).succ
    rw [← Fin.succ_succAbove_succ,face_val]

lemma smooth_base (i : Fin (n+1)) : ContDiff ℝ ∞ (ins i 0) := by
  rw [contDiff_pi,Fin.forall_iff_succAbove i]
  simp only [ins,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
  exact ⟨contDiff_const,fun j => contDiff_apply ℝ ℝ j⟩

lemma smooth_top : ContDiff ℝ ∞ (topChart (0 : Fin (n+1))) := by
  rw [contDiff_pi,Fin.forall_iff_succAbove 0]
  simp only [topChart,ins,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
  exact ⟨contDiff_const.sub (ContDiff.sum fun i _ => contDiff_apply ℝ ℝ i),
    fun j => contDiff_apply ℝ ℝ j⟩

lemma coord {m : ℕ} {g : Param n → Param m} {x : Param n}
    (h : DifferentiableAt ℝ g x) (v : Param n) (i : Fin m) :
    fderiv ℝ g x v i = fderiv ℝ (fun y => g y i) x v := by
  rw [fderiv_apply h]
  rfl

lemma dt (x : Param n) (l : Fin n) :
    fderiv ℝ (topChart 0) x (basisVec l) = topFrame l := by
  have h : DifferentiableAt ℝ (topChart (0 : Fin (n+1))) x :=
    (smooth_top.differentiable (by simp)) x
  funext i
  rw [coord h]
  cases i using Fin.cases with
  | zero =>
    have dh : HasFDerivAt height (0 - ∑ i : Fin n, ContinuousLinearMap.proj i :
        Param n →L[ℝ] ℝ) x := by
      exact (hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) x).sub
        (HasFDerivAt.fun_sum fun i _ => hasFDerivAt_apply i x)
    simp only [topChart,ins,Fin.insertNth_apply_same]
    rw [dh.fderiv]
    simp [topFrame,basisVec,Pi.single_apply]
  | succ i =>
    have eq : (fun y : Param n => topChart 0 y i.succ) = fun y => y i := by
      funext y
      exact Fin.insertNth_apply_succAbove (α := fun _ => ℝ) 0 (height y) y i
    rw [eq,(hasFDerivAt_apply (𝕜 := ℝ) i x).fderiv]
    simp [topFrame,basisVec,Pi.single_apply]

lemma db (x : Param n) (i : Fin (n+1)) (l : Fin n) :
    fderiv ℝ (ins i 0) x (basisVec l) = i.removeNth basisVec l := by
  have h : DifferentiableAt ℝ (ins i 0) x := ((smooth_base i).differentiable (by simp)) x
  funext j
  rw [coord h]
  revert j
  rw [Fin.forall_iff_succAbove i]
  constructor
  · simp [ins,Fin.removeNth_apply,basisVec]
  · intro j
    simp only [ins,Fin.insertNth_apply_succAbove,Fin.removeNth_apply]
    rw [(hasFDerivAt_apply (𝕜 := ℝ) j x).fderiv]
    simp [basisVec,Pi.single_apply]

lemma convex_domain : Convex ℝ (Domain n) := by
  intro x hx y hy a b ha hb hab
  constructor
  · exact fun i => add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
  · simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum]
    exact (add_le_add (mul_le_mul_of_nonneg_left hx.2 ha)
      (mul_le_mul_of_nonneg_left hy.2 hb)).trans (by simpa using hab.le)

lemma inside_ae : ∀ᵐ x ∂volume.restrict (Domain n), x ∈ interior (Domain n) := by
  rw [ae_restrict_iff' (closed_domain _).measurableSet]
  have hf : ∀ᵐ x : Param n, x ∉ frontier (Domain n) := by
    rw [ae_iff]
    simpa using (convex_domain (n := n)).addHaar_frontier volume
  exact hf.mono fun x h hx => by
    by_contra hn
    exact h ⟨subset_closure hx,hn⟩

variable {N : ℕ}
lemma period_formula (η : AmbientForm (HSpace N) n) (s : Simplex n (HSpace N))
    (g : Param n → HSpace N) (hg : ContDiff ℝ ∞ g) (he : ∀ t, g (affine t) = s t) :
    simplexPeriod η s = ∫ x in Domain n, η (g x) (fun i => fderiv ℝ g x (basisVec i)) := by
  have hs : IsSmoothSimplex s := ⟨g,contDiff_infty.mp hg,he⟩
  apply integral_congr_ae
  filter_upwards [inside_ae (n := n)] with x hx
  obtain ⟨e,d⟩ := extension_derivative s hs g he hx
  simp only [e,d,basisVec]

def pull (η : AmbientForm (HSpace N) n) (g : Param (n+1) → HSpace N) :
    AmbientForm (Param (n+1)) n :=
  fun x => (η (g x)).compContinuousLinearMap (fderiv ℝ g x)

theorem pull_smooth {η : AmbientForm (HSpace N) n} (hη : ContDiff ℝ 1 η)
    {g : Param (n+1) → HSpace N} (hg : ContDiff ℝ ∞ g) :
    Differentiable ℝ (pull η g) ∧
      ∀ v : Fin n → Param (n+1), ContDiff ℝ 1 (fun x => pull η g x v) := by
  have h := hη.comp (contDiff_infty.mp hg 1)
  have dh : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (by decide)
  constructor
  · exact fun x => (h.differentiable one_ne_zero x).continuousAlternatingMapCompContinuousLinearMap
      (dh.differentiable one_ne_zero x)
  · intro v
    exact eval_smooth (v := fun x i => fderiv ℝ g x (v i)) h fun i =>
      dh.clm_apply contDiff_const

lemma face_period (η : AmbientForm (HSpace N) n) (s : Simplex (n+1) (HSpace N))
    (g : Param (n+1) → HSpace N) (hg : ContDiff ℝ ∞ g)
    (he : ∀ t, g (affine t) = s t)
    (i : Fin (n+2)) (τ : Param n → Param (n+1)) (v : Fin n → Param (n+1))
    (hτ : ContDiff ℝ ∞ τ)
    (hface : ∀ t : BarySimplex n,
      affine (_root_.stdSimplex.map i.succAbove t) = τ (affine t))
    (dτ : ∀ x l, fderiv ℝ τ x (basisVec l) = v l) :
    simplexPeriod η (simplexFace s i) =
      ∫ x in Domain n, pull η g (τ x) v := by
  have hf (t : BarySimplex n) : (g ∘ τ) (affine t) = simplexFace s i t := by
    rw [Function.comp_apply,← hface,he]
    rfl
  rw [period_formula η _ _ (hg.comp hτ) hf]
  apply integral_congr_ae
  filter_upwards with x
  rw [fderiv_comp x (hg.differentiable (by simp) _) (hτ.differentiable (by simp) _)]
  simp only [pull,ContinuousAlternatingMap.compContinuousLinearMap_apply,
    Function.comp_def,ContinuousLinearMap.comp_apply,dτ]

set_option maxHeartbeats 800000 in
/-- Exact orientation of all faces, using the registered arbitrary
extensions on both sides. -/
theorem stokes_simplex {η : AmbientForm (HSpace N) n} (hη : ContDiff ℝ 1 η)
    {s : Simplex (n+1) (HSpace N)} (hs : IsSmoothSimplex s) :
    (∑ i : Fin (n+2), (-1 : ℂ)^i.val * simplexPeriod η (simplexFace s i)) =
      simplexPeriod (extDeriv η) s := by
  obtain ⟨g,hg,he⟩ := hs
  have h : ContDiff ℝ ∞ g := contDiff_infty.mpr hg
  obtain ⟨dif,hp⟩ := pull_smooth hη h
  have st := stokes_domain dif hp
  have e : simplexPeriod (extDeriv η) s =
      ∫ x in Domain (n+1), extDeriv (pull η g) x basisVec := by
    rw [period_formula _ _ _ h he]
    apply integral_congr_ae
    filter_upwards with x
    unfold pull
    rw [extDeriv_pullback (hη.differentiable one_ne_zero (g x))
      (h.contDiffAt (x := x)) (by simp; decide)]
    rfl
  rw [e,st,Fin.sum_univ_succ,face_period η s g h he 0 (topChart 0) topFrame
    smooth_top top_affine dt]
  simp only [Fin.val_zero,pow_zero,one_mul,sub_eq_add_neg,← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [face_period η s g h he i.succ (ins i 0) (i.removeNth basisVec) (smooth_base i)
    (fun t => base_affine t i) (fun x => db x i)]
  simp [pow_succ,neg_mul]

variable {d k : ℕ} {X : Set (HSpace N)}

/-- Each derivative at a relative interior point of a smooth parametrisation
whose image stays in X lands in the derivative of a registered chart. -/
theorem tangent_lift {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (hX : SmoothProj N d X) {g : A → HSpace N} {x : A}
    (hg : ContDiffAt ℝ ∞ g x) (im : ∀ᶠ t in 𝓝 x, g t ∈ X) :
    ∃ (U : Set (HChartSpace d)) (z : HChartSpace d → Fin (N+1) → ℂ),
      HolLiftInto X U z ∧ ∃ p ∈ U, projPt (z p) = g x ∧
        ∃ L : A →L[ℝ] HChartSpace d,
          fderiv ℝ g x = (fderiv ℝ (fun t => projPt (z t)) p).comp L := by
  obtain ⟨U,V,z,h,hl,ho,hx,eq,cont,left,inj⟩ := hX.2.2 _ im.self_of_nhds
  let F := fun t => projPt (z t)
  let v := h ∘ g
  have rel : ∀ᶠ t in 𝓝 x, g t ∈ X ∩ V := im.and (hg.continuousAt (ho.mem_nhds hx))
  have inv {t : A} (ht : g t ∈ X ∩ V) : v t ∈ U ∧ F (v t) = g t := by
    rw [← eq] at ht
    obtain ⟨u,hu,he⟩ := ht
    have ev : v t = u := by rw [show v t = h (g t) from rfl, ← he,left u hu]
    rw [ev]
    exact ⟨hu,he⟩
  have hp := (inv rel.self_of_nhds).1
  have he : F ∘ v =ᶠ[𝓝 x] g := rel.mono fun t ht => (inv ht).2
  have hv : ContinuousAt v x :=
    (cont (g x) rel.self_of_nhds).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hg.continuousAt,rel⟩)
  have sm := W863HolomorphicCharts.lifted hl hp hg hv he (inj _ hp)
  have sf := (W863HolomorphicCharts.projected hl _ hp).contDiffAt (hl.1.mem_nhds hp)
  refine ⟨U,z,hl,v x,hp,he.eq_of_nhds,fderiv ℝ v x,?_⟩
  rw [← he.fderiv_eq, fderiv_comp x (sf.differentiableAt (by simp))
    (sm.differentiableAt (by simp))]

theorem closed_period {η : AmbientForm (HSpace N) (k)}
    (hX : SmoothProj N d X) (ht : ∀ (U : Set (HChartSpace d)) (z : HChartSpace d → Fin (N+1) → ℂ),
      HolLiftInto X U z → ∀ u ∈ U, ∀ v : Fin (k+1) → HChartSpace d,
        extDeriv η (projPt (z u)) (fun i => fderiv ℝ (fun t => projPt (z t)) u (v i)) = 0)
    {s : Simplex (k+1) (HSpace N)} (hs : IsSmoothSimplex s)
    (hin : ∀ t, s t ∈ X) : simplexPeriod (extDeriv η) s = 0 := by
  obtain ⟨g,hg,he⟩ := hs
  have h : ContDiff ℝ ∞ g := contDiff_infty.mpr hg
  rw [period_formula _ _ _ h he]
  apply setIntegral_eq_zero_of_ae_eq_zero
  rw [← ae_restrict_iff' (closed_domain _).measurableSet]
  filter_upwards [inside_ae (n := k+1)] with x hx
  have hok : ∀ᶠ t in 𝓝 x, g t ∈ X := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hx] with t ht
    have eq : g (affine (bary t ht)) = s (bary t ht) := he _
    rw [affine_bary] at eq
    rw [eq]
    exact hin _
  obtain ⟨U,z,hl,p,hp,e,L,l⟩ := tangent_lift hX h.contDiffAt hok
  rw [← e,l]
  exact ht U z hl p hp (fun i => L (basisVec i))

def periods (η : AmbientForm (HSpace N) n) :
    Chain n (HSpace N) →ₗ[ℚ] ℂ :=
  Finsupp.linearCombination ℚ (simplexPeriod η)

theorem periods_eq (η : AmbientForm (HSpace N) n) (c : Chain n (HSpace N)) :
    periods η c = period η c := by
  simp only [periods,Finsupp.linearCombination_apply,period,Rat.smul_def]

theorem stokes_chain {η : AmbientForm (HSpace N) n} (hη : ContDiff ℝ 1 η)
    {c : Chain (n+1) (HSpace N)} (hs : IsSmoothChain c) :
    periods η (boundary n c) = periods (extDeriv η) c := by
  classical
  rw [boundary,Finsupp.linearCombination_apply,periods_eq _ c,period]
  unfold Finsupp.sum
  rw [map_sum]
  refine Finset.sum_congr rfl ?_
  intro s h
  dsimp only
  rw [map_smul,map_sum,← stokes_simplex hη (hs _ (Finsupp.mem_support_iff.mp h))]
  simp [periods,Finsupp.linearCombination_single,Rat.smul_def]

end
end SimplexStokes
end VerifiedStokes

end

section

open OMA.S_wp_hodge_conjecture Set Filter MeasureTheory
open VerifiedStokes VerifiedStokes.SimplexStokes VerifiedStokes.W863SimplexInterior
  VerifiedStokes.W863SimplexSlice
open scoped ContDiff Topology
noncomputable section
namespace GraphTransfer

variable {n q : ℕ}

def simplexVol (q : ℕ) : Measure (Domain q) :=
  (volume : Measure (Param q)).comap Subtype.val

local instance domainCompact : CompactSpace (Domain q) :=
  isCompact_iff_compactSpace.mp (compact_domain q)

local instance domainFinite : IsFiniteMeasure (simplexVol q) := by
  constructor
  unfold simplexVol
  rw [(MeasurableEmbedding.subtype_coe (closed_domain q).measurableSet).comap_apply]
  simpa using (compact_domain q).measure_lt_top (μ:=volume)

lemma compact_derivative {f : ℝ × Param q → ℂ} (s : ContDiff ℝ ∞ f) (t : ℝ) :
    HasDerivAt (fun r => ∫ x in Domain q, f (r,x))
      (∫ x in Domain q, fderiv ℝ (fun r => f (r,x)) t 1) t := by
  have h := (param_d s (continuous_subtype_val (p:=fun x => x ∈ Domain q))
    (simplexVol q) t).hasDerivAt
  have i : Integrable (fun y : Domain q => firstD f (t,y.val)) (simplexVol q) :=
    integrable_compact ((smooth_firstD s).continuous.comp (continuous_const.prodMk continuous_subtype_val))
  let L := ContinuousLinearMap.apply ℝ ℂ (1:ℝ)
  have e : (∫ x : Domain q, firstD f (t,x.val) ∂simplexVol q) (1:ℝ) =
        ∫ x in Domain q, fderiv ℝ (fun r => f (r,x)) t 1 := by
    change L (∫ x : Domain q, firstD f (t,x.val) ∂simplexVol q) = _
    rw [← L.integral_comp_comm i]
    exact integral_subtype_comap (closed_domain q).measurableSet (fun y => firstD f (t,y) 1)
  have g : (fun r => ∫ x : Domain q, f (r,x.val) ∂simplexVol q) =
      fun r => ∫ x in Domain q, f (r,x) :=
    funext fun r => integral_subtype_comap (closed_domain q).measurableSet (fun y => f (r,y))
  rw [← g,← e]
  exact h

def AlongCylinder (B : AmbientForm (ℝ × HSpace n) (q+1)) (K : Set (HSpace n)) : Prop :=
  ∀ (g : Param (q+1) → HSpace n), ContDiff ℝ ∞ g →
    ∀ t : ℝ, ∀ y, (∀ᶠ w in 𝓝 y, g w ∈ K) →
      extDeriv B (t,g y) (timed (fun i => fderiv ℝ g y (basisVec i))) = 0

lemma simplex_derivative {K : Set (HSpace n)} {B : AmbientForm (ℝ × HSpace n) (q+1)}
    (h : ContDiff ℝ ∞ B) (c : AlongCylinder B K) {s : Simplex (q+1) (HSpace n)}
    (hs : IsSmoothSimplex s) (hi : ∀ t, s t ∈ K) (t : ℝ) :
    HasDerivAt (fun r => simplexPeriod (slice B r) s)
      (simplexPeriod (extDeriv (insertTime B t)) s) t := by
  obtain ⟨g,sg,eg⟩ := hs
  have dg := contDiff_infty.mpr sg
  let u := fun y => fun i => fderiv ℝ g y (basisVec i)
  let f := fun z : ℝ × Param (q+1) => slice B z.1 (g z.2) (u z.2)
  have d' : ContDiff ℝ ∞ (fderiv ℝ g) := dg.fderiv_right (by simp)
  have sf : ContDiff ℝ ∞ f := eval_smooth (v:=fun z : ℝ × Param (q+1) => u z.2)
    ((slice_smooth h).comp (contDiff_fst.prodMk (dg.comp contDiff_snd)))
    (fun i => (d'.comp contDiff_snd).clm_apply contDiff_const)
  have e : (fun r => simplexPeriod (slice B r) s) =
      fun r => ∫ y in Domain (q+1), f (r,y) :=
    funext fun r => period_formula _ _ _ dg eg
  have ed : (∫ y in Domain (q+1), fderiv ℝ (fun r => f (r,y)) t 1) =
      simplexPeriod (extDeriv (insertTime B t)) s := by
    rw [period_formula _ _ _ dg eg]
    apply integral_congr_ae
    filter_upwards [inside_ae (n:=q+1)] with y hy
    refine cartan_on_vectors h t (g y) (u y) (c g dg t y ?_)
    filter_upwards [mem_interior_iff_mem_nhds.mp hy] with w hw
    have qg : g (affine (bary w hw)) = s (bary w hw) := eg _
    rw [affine_bary] at qg
    rw [qg]
    exact hi _
  rw [e,← ed]
  exact compact_derivative sf t

theorem periods_constant {K : Set (HSpace n)} {B : AmbientForm (ℝ × HSpace n) (q+1)}
    (h : ContDiff ℝ ∞ B) (cl : AlongCylinder B K) {c : Chain (q+1) (HSpace n)}
    (hu : ChainIn K c) (sm : IsSmoothChain c) (cy : IsCycle c) (t r : ℝ) :
    period (slice B t) c = period (slice B r) c := by
  have hder (x : ℝ) : HasDerivAt (fun y => period (slice B y) c)
      (period (extDeriv (insertTime B x)) c) x := by
    unfold period Finsupp.sum
    apply HasDerivAt.fun_sum
    intro s hs
    have ne := Finsupp.mem_support_iff.mp hs
    exact (simplex_derivative h cl (sm _ ne) (hu _ ne) x).const_mul _
  apply is_const_of_deriv_eq_zero (f:=fun y => period (slice B y) c)
    (fun y => (hder y).differentiableAt) _ t r
  intro x
  have b : boundary q c = 0 := cy
  rw [(hder x).deriv,← periods_eq,← stokes_chain
    (contDiff_infty.mp (insertTime_smooth h x) 1) sm,b,map_zero]

end GraphTransfer
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter MeasureTheory
open VerifiedStokes.W863SimplexInterior VerifiedStokes.SimplexStokes
open scoped Topology ContDiff
noncomputable section
namespace GraphTransfer

variable {n N q : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : Set (HSpace n)} {c : Chain q (HSpace n)}

lemma germ_in {s : Simplex q (HSpace n)} (hi : ∀ t, s t ∈ K)
    {g : Param q → HSpace n} (eg : ∀ t, g (affine t) = s t)
    {y : Param q} (hy : y ∈ interior (Domain q)) : ∀ᶠ w in 𝓝 y, g w ∈ K := by
  filter_upwards [mem_interior_iff_mem_nhds.mp hy] with w hw
  have e := eg (bary w hw)
  rw [affine_bary] at e
  rw [e]
  exact hi _

theorem period_tangent {a b : AmbientForm (HSpace n) q}
    (hu : ChainIn K c) (hs : IsSmoothChain c)
    (h : ∀ (g : Param q → HSpace n), ContDiff ℝ ∞ g → ∀ x,
      (∀ᶠ w in 𝓝 x, g w ∈ K) → back g a x = back g b x) :
    period a c = period b c := by
  unfold period Finsupp.sum
  apply Finset.sum_congr rfl
  intro s sm
  have ne := Finsupp.mem_support_iff.mp sm
  obtain ⟨g,d,e⟩ := hs s ne
  have dg := contDiff_infty.mpr d
  dsimp only
  rw [period_formula _ _ g dg e,period_formula _ _ g dg e]
  congr 1
  apply integral_congr_ae
  filter_upwards [inside_ae (n:=q)] with y hy
  exact DFunLike.congr_fun (h g dg y (germ_in (hu s ne) e hy)) basisVec

theorem period_comp_eq (a : AmbientForm E q) {f g : HSpace n → E}
    (df : ContDiff ℝ ∞ f) (dg : ContDiff ℝ ∞ g) (e : EqOn f g K)
    (hu : ChainIn K c) (hs : IsSmoothChain c) :
    period (back f a) c = period (back g a) c := by
  apply period_tangent hu hs
  intro u du x hx
  have ef : f ∘ u =ᶠ[𝓝 x] g ∘ u := hx.mono fun _ m => e m
  have d := du.differentiable (by simp) x
  rw [← back_comp a d (df.differentiable (by simp) _),
    ← back_comp a d (dg.differentiable (by simp) _)]
  exact back_eq a ef

theorem simplex_push {F : C(HSpace n,HSpace N)} (d : ContDiff ℝ ∞ F)
    {s : Simplex q (HSpace n)} (hs : IsSmoothSimplex s) (a : AmbientForm (HSpace N) q) :
    simplexPeriod a (F.comp s) = simplexPeriod (back F a) s := by
  obtain ⟨g,h,e⟩ := hs
  have dg := contDiff_infty.mpr h
  rw [period_formula a (F.comp s) (F ∘ g) (d.comp dg) (fun t => congrArg F (e t)),
    period_formula _ _ _ dg e]
  apply integral_congr_ae
  filter_upwards with t
  rw [fderiv_comp _ (d.differentiable (by simp) _) (dg.differentiable (by simp) _)]
  rfl

theorem period_push {F : C(HSpace n,HSpace N)} (d : ContDiff ℝ ∞ F)
    (hs : IsSmoothChain c) (a : AmbientForm (HSpace N) q) :
    period a (Finsupp.mapDomain (fun s : Simplex q (HSpace n) => F.comp s) c) =
      period (back F a) c := by
  unfold period
  rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by simp [add_mul])]
  unfold Finsupp.sum
  apply Finset.sum_congr rfl
  intro s m
  dsimp only
  rw [simplex_push d (hs s (Finsupp.mem_support_iff.mp m))]

end GraphTransfer
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter MeasureTheory
open VerifiedStokes.W863SimplexInterior VerifiedStokes.SimplexStokes
open VerifiedStokes.W863SimplexSlice
open scoped Topology ContDiff
noncomputable section
namespace GraphTransfer

variable {n q : ℕ} {E G T : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [TopologicalSpace T] [CompactSpace T] [MeasurableSpace T] [OpensMeasurableSpace T]
  (μ : Measure T) [IsFiniteMeasure μ] {f : E × G → Alt q E} {p : T → G}
  {j : HSpace n → E}

local instance swapDomainCompact : CompactSpace (Domain q) := domainCompact
local instance swapDomainFinite : IsFiniteMeasure (simplexVol q) := domainFinite

lemma simplex_swap {h : Param q → T → ℂ} (c : Continuous (Function.uncurry h)) :
    (∫ y in Domain q, ∫ t, h y t ∂μ) = (∫ t, (∫ y in Domain q, h y t) ∂μ) ∧
      Integrable (fun t => ∫ y in Domain q, h y t) μ := by
  let a := fun y : Domain q => h y.val
  have d : Continuous (Function.uncurry a) :=
    c.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have i : Integrable (Function.uncurry a) ((simplexVol q).prod μ) := integrable_compact d
  have e : (fun t => ∫ y in Domain q, h y t) =
      fun t => ∫ x : Domain q, a x t ∂simplexVol q :=
    funext fun t => (integral_subtype_comap (closed_domain q).measurableSet (fun y => h y t)).symm
  have e' : (∫ t, (∫ y in Domain q, h y t) ∂μ) =
      ∫ t, (∫ x : Domain q, a x t ∂simplexVol q) ∂μ := congrArg (integral μ) e
  rw [e',e,← integral_integral_swap i]
  exact ⟨(integral_subtype_comap (closed_domain q).measurableSet
    (fun y => ∫ t, h y t ∂μ)).symm,i.integral_prod_right⟩

lemma simplex_mean (df : ContDiff ℝ ∞ f) (cp : Continuous p) (dj : ContDiff ℝ ∞ j)
    {s : Simplex q (HSpace n)} (hs : IsSmoothSimplex s) :
    simplexPeriod (back j (mean μ p f)) s =
      (∫ t, simplexPeriod (back j (fun x => f (x,p t))) s ∂μ) ∧
      Integrable (fun t => simplexPeriod (back j (fun x => f (x,p t))) s) μ := by
  obtain ⟨u,du,e⟩ := hs
  have d := contDiff_infty.mpr du
  let w := fun y i => fderiv ℝ j (u y) (fderiv ℝ u y (basisVec i))
  have dw (i : Fin q) : ContDiff ℝ ∞ (fun y => w y i) :=
    ((dj.fderiv_right (by simp)).comp d).clm_apply
      ((d.fderiv_right (by simp)).clm_apply contDiff_const)
  let h := fun y t => f (j (u y),p t) (w y)
  have ch : Continuous (Function.uncurry h) := by
    have d' : ContDiff ℝ ∞ (fun z : Param q × G => f (j (u z.1),z.2) (w z.1)) :=
      eval_smooth (v:=fun z : Param q × G => w z.1)
        (df.comp (((dj.comp d).comp contDiff_fst).prodMk contDiff_snd))
        (fun i => (dw i).comp contDiff_fst)
    exact d'.continuous.comp (continuous_fst.prodMk (cp.comp continuous_snd))
  have e' : (fun t => simplexPeriod (back j (fun x => f (x,p t))) s) =
      (fun t => ∫ y in Domain q, h y t) :=
    funext fun _ => period_formula _ _ _ d e
  rw [e',period_formula _ _ _ d e]
  simp only [back_apply,mean_apply μ df cp]
  exact simplex_swap μ ch

theorem mean_back_period (df : ContDiff ℝ ∞ f) (cp : Continuous p) (dj : ContDiff ℝ ∞ j)
    {c : Chain q (HSpace n)} (hs : IsSmoothChain c) :
    period (back j (mean μ p f)) c =
      ∫ t, period (back j (fun x => f (x,p t))) c ∂μ := by
  have h (s) (m : s ∈ c.support) := simplex_mean μ df cp dj (hs s (Finsupp.mem_support_iff.mp m))
  unfold period Finsupp.sum
  rw [integral_finsetSum _ (fun s m => (h s m).2.const_mul _)]
  apply Finset.sum_congr rfl
  intro s m
  dsimp only
  rw [(h s m).1,integral_const_mul]

end GraphTransfer
end

end

section

open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R1_H3_R2
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace GraphTransfer
variable {n m N q d : ℕ} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V]
abbrev Vec (n : ℕ) := Fin (n+1) → ℂ
abbrev index (n m N : ℕ) := Fin (n+1) × Fin (m+1) ≃ Fin (N+1)

def column (i : Fin (n+1)) : HSpace n →L[ℂ] Vec n :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (R:=ℂ) (j,i)

lemma column_eq (z : Vec n) (i : Fin (n+1)) :
    column i (projPt z) = (star (z i) / ∑ j, z j * star (z j)) • z := by
  funext j
  change z j * star (z i) / _ = _ * z j
  ring

lemma column_ne (z : Vec n) (hz : z ≠ 0) :
    ∃ i, column i (projPt z) ≠ 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hz
  refine ⟨i,?_⟩
  rw [column_eq]
  exact smul_ne_zero (div_ne_zero (star_ne_zero.mpr hi)
    (VerifiedStokes.PairCompact.normSum_ne_zero' hz)) hz

def representatives (K : Set (HSpace n)) :=
  ∀ x ∈ K, ∃ z : Vec n, z ≠ 0 ∧ projPt z = x

lemma reps_of_proj {X K : Set (HSpace n)} (p : ProjAlg n X) (h : K ⊆ X) :
    representatives K := by
  obtain ⟨_,_,c⟩ := p
  intro x hx
  obtain ⟨z,hz,e,_⟩ := (c x).mp (h hx)
  exact ⟨z,hz,e⟩

structure Moving (K : Set (HSpace n)) (F : ℝ × Vec n → V) : Prop where
  smooth : ContDiff ℝ ∞ F
  scale : ∀ (t : ℝ) (z : Vec n) (a : ℂ), F (t,a • z) = star a • F (t,z)
  nonzero : ∀ (t : ℝ) (z : Vec n), z ≠ 0 → projPt z ∈ K → F (t,z) ≠ 0

def Tracks (K : Set (HSpace n)) (F : ℝ × Vec n → V) (p : ℝ × HSpace n → Ops V) : Prop :=
  ∀ t z, z ≠ 0 → projPt z ∈ K → p (t,projPt z) = ray (F (t,z))

variable {K : Set (HSpace n)} {F : ℝ × Vec n → V}

lemma Moving.col (h : Moving K F) (t : ℝ) (z : Vec n) (i : Fin (n+1))
    (ncol : column i (projPt z) ≠ 0) :
    ray (F (t,column i (projPt z))) = ray (F (t,z)) := by
  rw [column_eq] at ncol ⊢
  rw [h.scale,ray_scale (star_ne_zero.mpr (left_ne_zero_of_smul ncol))]

lemma Moving.descend (h : Moving K F) (r : representatives K) (c : IsClosed K) :
    ∃ p : ℝ × HSpace n → Ops V, ContDiff ℝ ∞ p ∧ Tracks K F p := by
  classical
  let rep := fun x : HSpace n => if e : x ∈ K then Classical.choose (r x e) else 0
  have eq (x : HSpace n) (hx : x ∈ K) : projPt (rep x) = x := by
    dsimp only [rep]
    rw [dif_pos hx]
    exact (Classical.choose_spec (r x hx)).2
  let A := fun y : ℝ × HSpace n => ray (F (y.1, rep y.2))
  have ac (y : ℝ × HSpace n) (hy : y.2 ∈ K) (i) (ni : column i y.2 ≠ 0) :
      ray (F (y.1,column i y.2)) = A y := by
    have e := eq _ hy
    have ne : column i (projPt (rep y.2)) ≠ 0 := by rwa [e]
    simpa only [e] using h.col y.1 (rep y.2) i ne
  let C := (Prod.snd : ℝ × HSpace n → _) ⁻¹' K
  have hc : IsClosed C := c.preimage continuous_snd
  have loc : ∀ y ∈ C, ∃ U ∈ 𝓝 y, ∃ g : ℝ × HSpace n → Ops V,
      ContDiffOn ℝ ∞ g U ∧ ∀ w ∈ U, w ∈ C → g w = A w := by
    rintro ⟨t,x⟩ hx
    change x ∈ K at hx
    obtain ⟨z,hz,rfl⟩ := r _ hx
    obtain ⟨i,ni⟩ := column_ne z hz
    let G := fun y : ℝ × HSpace n => F (y.1,column i y.2)
    have dG : ContDiff ℝ ∞ G := h.smooth.comp
      (contDiff_fst.prodMk (((column i).restrictScalars ℝ).contDiff.comp contDiff_snd))
    have Gn : G (t,projPt z) ≠ 0 := by
      change F (t,column i (projPt z)) ≠ 0
      rw [column_eq] at ni ⊢
      rw [h.scale]
      exact smul_ne_zero (star_ne_zero.mpr (left_ne_zero_of_smul ni)) (h.nonzero t z hz hx)
    refine ⟨{y | G y ≠ 0 ∧ column i y.2 ≠ 0},?_,ray ∘ G,?_,fun w hw m => ac w m i hw.2⟩
    · exact (dG.continuous.continuousAt.eventually_ne Gn).and
        (((column i).continuous.comp continuous_snd).continuousAt.eventually_ne ni)
    · exact fun w hw => ((ray_smooth hw.1).comp w dG.contDiffAt).contDiffWithinAt
  obtain ⟨p,d,e⟩ := extend_glued hc A loc
  refine ⟨p,d,fun t z hz hK => ?_⟩
  obtain ⟨i,n⟩ := column_ne z hz
  exact (e (show (t,projPt z) ∈ C from hK)).trans
    ((ac _ hK i n).symm.trans (h.col t z i n))

lemma Tracks.col {p : ℝ × HSpace n → Ops V} (e : Tracks K F p)
    (h : Moving K F) (r : representatives K) (t : ℝ) {x : HSpace n} (hx : x ∈ K)
    {i : Fin (n+1)} (ncol : column i x ≠ 0) :
    p (t,x) = ray (F (t,column i x)) ∧ F (t,column i x) ≠ 0 := by
  obtain ⟨z,hz,rfl⟩ := r _ hx
  refine ⟨(e t z hz hx).trans (h.col t z i ncol).symm,?_⟩
  rw [column_eq] at ncol ⊢
  rw [h.scale]
  exact smul_ne_zero (star_ne_zero.mpr (left_ne_zero_of_smul ncol)) (h.nonzero t z hz hx)

end GraphTransfer
end

end

section

open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R1_H3_R2
open Set Filter VerifiedStokes.SimplexStokes
open scoped Topology ContDiff
noncomputable section
namespace GraphTransfer

variable {n d q k a b : ℕ} {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] {K X : Set (HSpace n)}

def Over (X : Set (HSpace n)) (d a b : ℕ) (form : AmbientForm (HSpace n × Ops V) q) :=
  ∀ {U : Set (HChartSpace d)} {z : HChartSpace d → Vec n}, HolLiftInto X U z →
    ∀ y ∈ U, projectiveJet a b form (projPt (z y)) (fderiv ℝ (fun r => projPt (z r)) y)

def sectionOf (p : HSpace n → Ops V) (x : HSpace n) := (x,p x)

def sweep (p : ℝ × HSpace n → Ops V) (x : ℝ × HSpace n) := (x.2,p x)

theorem tangent_over {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {form : AmbientForm (HSpace n × Ops V) q}
    (s : SmoothProj n d X) (h : Over X d a b form) {x : E} {g : E → HSpace n} {u : E → V}
    (sg : ContDiffAt ℝ ∞ g x) (ig : ∀ᶠ y in 𝓝 x, g y ∈ X)
    (du : DifferentiableAt ℝ u x) (nu : u x ≠ 0)
    {j : E → HSpace n × Ops V} (e : j =ᶠ[𝓝 x] fun y => (g y,(ray ∘ u) y))
    (v : Fin (q+1) → E) :
    extDeriv form (j x) (fun i => fderiv ℝ j x (v i)) = 0 := by
  obtain ⟨U,z,hl,w,hw,eq,L,hL⟩ := tangent_lift s sg ig
  have f := (sg.differentiableAt (by simp)).hasFDerivAt.prodMk
    ((ray_d nu).hasFDerivAt.comp x du.hasFDerivAt)
  have r := (h hl w hw _ nu).closed (fun i => (L (v i),fderiv ℝ u x (v i)))
  rw [e.self_of_nhds,e.fderiv_eq,f.fderiv,hL]
  rw [eq] at r
  exact r

lemma time_embedding {g : Param q → HSpace n} (sg : ContDiff ℝ ∞ g)
    (t : ℝ) (y : Param q) (v : Fin q → Param q) :
    timed (fun i => fderiv ℝ g y (v i)) =
      fun i => fderiv ℝ (fun z : ℝ × Param q => (z.1,g z.2)) (t,y) (timed v i) := by
  have hd := ((ContinuousLinearMap.fst ℝ ℝ (Param q)).hasFDerivAt (x:=(t,y))).prodMk
    ((sg.differentiable (by simp) y).hasFDerivAt.comp (t,y)
      (ContinuousLinearMap.snd ℝ ℝ (Param q)).hasFDerivAt)
  change HasFDerivAt (fun z : ℝ × Param q => (z.1,g z.2)) _ (t,y) at hd
  funext i
  rw [hd.fderiv]
  cases i using Fin.cases <;> simp [timed]

lemma sweep_closed {form : AmbientForm (HSpace n × Ops V) (q+1)}
    (s : SmoothProj n d X) (sub : K ⊆ X) (df : ContDiff ℝ ∞ form) (h : Over X d a b form)
    {F : ℝ × Vec n → V} (mv : Moving K F) {p : ℝ × HSpace n → Ops V}
    (dp : ContDiff ℝ ∞ p) (tr : Tracks K F p) :
    AlongCylinder (back (sweep p) form) K := by
  have ds : ContDiff ℝ ∞ (sweep p) := contDiff_snd.prodMk dp
  have rr := reps_of_proj s.1 sub
  intro g sg t y iy
  let f := fun z : ℝ × Param (q+1) => (z.1,g z.2)
  let z := (t,y)
  have sf : ContDiff ℝ ∞ f := contDiff_fst.prodMk (sg.comp contDiff_snd)
  have ig : ∀ᶠ z' in 𝓝 z, g z'.2 ∈ K := (continuous_snd.tendsto z).eventually iy
  obtain ⟨v,nv,ev⟩ := rr (g y) iy.self_of_nhds
  obtain ⟨i,ni⟩ := column_ne v nv
  rw [ev] at ni
  let u := fun w : ℝ × Param (q+1) => F (w.1,column i (g w.2))
  have sg' : ContDiff ℝ ∞ (fun w : ℝ × Param (q+1) => g w.2) := sg.comp contDiff_snd
  have du : ContDiff ℝ ∞ u := mv.smooth.comp
    (contDiff_fst.prodMk (((column i).restrictScalars ℝ).contDiff.comp sg'))
  have nu : u z ≠ 0 := (tr.col mv rr t iy.self_of_nhds ni).2
  have nn : ∀ᶠ w in 𝓝 z, column i (g w.2) ≠ 0 :=
    ((column i).continuous.comp sg'.continuous).continuousAt.eventually_ne ni
  have ep : sweep p ∘ f =ᶠ[𝓝 z] fun w => (g w.2,ray (u w)) :=
    (ig.and nn).mono fun w hw => Prod.ext rfl (tr.col mv rr w.1 hw.1 hw.2).1
  have e := tangent_over s h sg'.contDiffAt (ig.mono fun _ m => sub m)
    (du.differentiable (by simp) _) nu ep (timed basisVec)
  rw [fderiv_comp z (ds.differentiable (by simp) _) (sf.differentiable (by simp) _)] at e
  unfold back
  rw [extDeriv_pullback (df.differentiable (by simp) _) ds.contDiffAt (by simp; decide),
    time_embedding sg]
  exact e

end GraphTransfer
end

end

section

open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R1_H3_R2
open Set Filter MeasureTheory
open VerifiedStokes.SimplexStokes
open scoped Topology ContDiff
noncomputable section
namespace GraphTransfer

variable {n d q a b : ℕ} {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] {K X : Set (HSpace n)}
    {c : Chain q (HSpace n)} {form : AmbientForm (HSpace n × Ops V) q}
    {L : Vec n → V} {p : HSpace n → Ops V}

abbrev Static (K : Set (HSpace n)) (L : Vec n → V) :=
  Moving K (fun t => L t.2)

abbrev Models (K : Set (HSpace n)) (L : Vec n → V) (p : HSpace n → Ops V) : Prop :=
  ∀ z, z ≠ 0 → projPt z ∈ K → p (projPt z) = ray (L z)

lemma Static.represent (h : Static K L) (rr : representatives K) (hc : IsClosed K) :
    ∃ p, ContDiff ℝ ∞ p ∧ Models K L p := by
  obtain ⟨u,du,e⟩ := Moving.descend h rr hc
  exact ⟨fun x => u (0,x),du.comp (contDiff_const.prodMk contDiff_id),e 0⟩

omit [FiniteDimensional ℂ V] in
lemma section_smooth (s : ContDiff ℝ ∞ p) : ContDiff ℝ ∞ (sectionOf p) :=
  contDiff_id.prodMk s

omit [FiniteDimensional ℂ V] in
lemma sweep_slice {P : ℝ × HSpace n → Ops V} (s : ContDiff ℝ ∞ P)
    (form : AmbientForm (HSpace n × Ops V) q) (t : ℝ) :
    slice (back (sweep P) form) t = back (sectionOf (fun x => P (t,x))) form := by
  let f := fun y : HSpace n => (t,y)
  have ds : ContDiff ℝ ∞ (sweep P) := contDiff_snd.prodMk s
  funext x
  have h : HasFDerivAt f (inc (HSpace n)) x :=
    (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
  change _ = back (sweep P ∘ f) form x
  rw [back_comp form h.differentiableAt (ds.differentiable (by simp) _)]
  unfold back
  rw [h.fderiv]
  rfl

omit [FiniteDimensional ℂ V] in
lemma tracks_period {F : ℝ × Vec n → V} {P : ℝ × HSpace n → Ops V}
    (rr : representatives K) (s : ContDiff ℝ ∞ P) (tr : Tracks K F P)
    (t : ℝ) (dp : ContDiff ℝ ∞ p) (mp : Models K (fun z => F (t,z)) p)
    (hu : ChainIn K c) (hs : IsSmoothChain c) :
    period (slice (back (sweep P) form) t) c = period (back (sectionOf p) form) c := by
  rw [sweep_slice s]
  apply period_comp_eq form (section_smooth (s.comp (contDiff_const.prodMk contDiff_id)))
    (section_smooth dp) _ hu hs
  intro x hx
  obtain ⟨z,hz,rfl⟩ := rr x hx
  exact Prod.ext rfl ((tr t z hz hx).trans (mp z hz hx).symm)

theorem homotopy (pos : 0 < q) (s : SmoothProj n d X) (sub : K ⊆ X) (hc : IsClosed K)
    (df : ContDiff ℝ ∞ form) (h : Over X d a b form) {F : ℝ × Vec n → V} (mv : Moving K F)
    {p₀ p₁ : HSpace n → Ops V}
    (d₀ : ContDiff ℝ ∞ p₀) (m₀ : Models K (fun z => F (0,z)) p₀)
    (d₁ : ContDiff ℝ ∞ p₁) (m₁ : Models K (fun z => F (1,z)) p₁)
    (hu : ChainIn K c) (hs : IsSmoothChain c) (cy : IsCycle c) :
    period (back (sectionOf p₀) form) c = period (back (sectionOf p₁) form) c := by
  cases q with
  | zero => exact False.elim (by omega)
  | succ q =>
    have rr := reps_of_proj s.1 sub
    obtain ⟨P,dP,t⟩ := mv.descend rr hc
    have ds : ContDiff ℝ ∞ (sweep P) := contDiff_snd.prodMk dP
    rw [← tracks_period rr dP t 0 d₀ m₀ hu hs,← tracks_period rr dP t 1 d₁ m₁ hu hs]
    exact periods_constant (back_smooth ds df)
      (sweep_closed s sub df h mv dP t) hu hs cy 0 1

end GraphTransfer
end

end

section

open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R1_H3_R2
open Set Filter MeasureTheory
open VerifiedStokes.SimplexStokes
open scoped Topology ContDiff
noncomputable section
namespace GraphTransfer

variable {n d q a b : ℕ} {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] {K X : Set (HSpace n)}
    {c : Chain q (HSpace n)} {form : AmbientForm (HSpace n × Ops V) q}
    {L : Vec n → V} {p : HSpace n → Ops V}

lemma rotate_test (df : ContDiff ℝ ∞ form) (h : Over X d a b form) (T : GroupOf V) :
    Over X d a b (back (rotation T.val) form) := by
  intro U z hz y hy u hu
  let R := fderiv ℝ (fun r => projPt (z r)) y
  have e : rotation T.val (projPt (z y),ray u) = (projPt (z y),ray (T.val u)) :=
    Prod.ext rfl (turn_ray T u)
  have f : Jet a b form (rotation T.val (projPt (z y),ray u)) (onRay R (T.val u)) := by
    rw [e]
    exact h hz y hy _ (iso_ne_zero (asIso T) hu)
  apply f.pull (rotation (H:=HSpace n) T.val).contDiff.contDiffAt (df.differentiable (by simp) _)
  intro v
  refine ⟨(v.1,T.val v.2),fun t _ => ?_⟩
  rw [(rotation (H:=HSpace n) T.val).fderiv]
  refine Prod.ext ?_ ?_
  · rfl
  change turn T.val (fderiv ℝ ray u (t • v.2)) =
    fderiv ℝ ray (T.val u) (t • T.val v.2)
  rw [← map_smul]
  exact turn_ray_d (asIso T) hu _

lemma spread_over (df : ContDiff ℝ ∞ form) (h : Over X d a b form) :
    Over X d a b (spread form) := by
  intro U z hz y hy u hu
  constructor
  · intro v
    apply dmean_zero (prob V) (spin_smooth df) c_inv
    intro t
    exact (rotate_test df h t⁻¹ hz y hy u hu).closed v
  · intro s hs v
    apply mean_character (prob V) (spin_smooth df) c_inv
    intro t
    exact (rotate_test df h t⁻¹ hz y hy u hu).pure s hs v

lemma chord_moving (m : Static K L) (T : GroupOf V) :
    ∃ w : ℂ, w ≠ 0 ∧ Moving K (fun z => chord w T.val z.1 (L z.2)) := by
  obtain ⟨w,hw,nw⟩ := chord_exists T
  refine ⟨w,hw,?_,fun t z c => ?_,fun t z nz h => nw _ _ (m.nonzero t z nz h)⟩
  · have ct : ContDiff ℝ ∞ (fun z : ℝ × Vec n => (z.1:ℂ)) :=
      Complex.ofRealCLM.contDiff.comp contDiff_fst
    have ct' : ContDiff ℝ ∞ (fun z : ℝ × Vec n => ((1-z.1:ℝ):ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_const.sub contDiff_fst)
    exact ((ct'.mul contDiff_const).smul m.smooth).add
      (ct.smul ((T.val.restrictScalars ℝ).contDiff.comp m.smooth))
  · have e : L (c • z) = star c • L z := m.scale t z c
    simp only [chord,e,map_smul,smul_add,smul_comm (star c)]

lemma rotate_period (pos : 0 < q) (s : SmoothProj n d X) (sub : K ⊆ X) (hc : IsClosed K)
    (df : ContDiff ℝ ∞ form) (h : Over X d a b form)
    (m : Static K L) (dp : ContDiff ℝ ∞ p) (mp : Models K L p)
    (hu : ChainIn K c) (hs : IsSmoothChain c) (cy : IsCycle c) (T : GroupOf V) :
    period (back (sectionOf p) form) c =
      period (back (sectionOf p) (back (rotation T.val) form)) c := by
  obtain ⟨w,hw,mv⟩ := chord_moving m T
  let p' := turn T.val ∘ p
  have dp' : ContDiff ℝ ∞ p' := (turn T.val).contDiff.comp dp
  have comp : back (sectionOf p') form = back (sectionOf p) (back (rotation T.val) form) := by
    funext x
    exact back_comp form ((section_smooth dp).differentiable (by simp) x)
      ((rotation T.val).differentiableAt)
  rw [← comp]
  apply homotopy pos s sub hc df h mv dp _ dp' _ hu hs cy
  · intro z nz hz
    simp only [mp z nz hz,chord,sub_zero,Complex.ofReal_one,one_mul,
      Complex.ofReal_zero,zero_smul,add_zero,ray_scale hw]
  · intro z nz hz
    simp [p',chord,mp z nz hz,turn_ray]

theorem spread_period (pos : 0 < q) (s : SmoothProj n d X) (sub : K ⊆ X) (hc : IsClosed K)
    (df : ContDiff ℝ ∞ form) (h : Over X d a b form)
    (m : Static K L) (dp : ContDiff ℝ ∞ p) (mp : Models K L p)
    (hu : ChainIn K c) (hs : IsSmoothChain c) (cy : IsCycle c) :
    period (back (sectionOf p) form) c =
      period (back (sectionOf p) (spread form)) c := by
  unfold spread
  rw [mean_back_period _ (spin_smooth df) c_inv (section_smooth dp) hs]
  calc
    _ = ∫ _t, period (back (sectionOf p) form) c ∂prob V := by simp
    _ = _ := integral_congr_ae (Eventually.of_forall
      (fun t => rotate_period pos s sub hc df h m dp mp hu hs cy t⁻¹))

end GraphTransfer
end

end

section

open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R1_H3_R2
open Set Filter MeasureTheory
open VerifiedStokes.SimplexStokes
open scoped Topology ContDiff
noncomputable section
namespace GraphTransfer

variable {n d q a b : ℕ} {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] {K X : Set (HSpace n)}
    {c : Chain q (HSpace n)} {form : AmbientForm (HSpace n × Ops V) q}
    {L : Vec n → V} {p : HSpace n → Ops V}

lemma section_ray {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] {x : D}
    {g : D → HSpace n} {u : D → V} (dg : DifferentiableAt ℝ g x)
    (du : DifferentiableAt ℝ u x) (nu : u x ≠ 0)
    (e : p ∘ g =ᶠ[𝓝 x] ray ∘ u) (v : D) :
    fderiv ℝ (sectionOf p ∘ g) x v =
      (fderiv ℝ g x v,fderiv ℝ ray (u x) (fderiv ℝ u x v)) := by
  have h : sectionOf p ∘ g =ᶠ[𝓝 x] (fun w => (g w,(ray ∘ u) w)) :=
    e.mono fun _ m => Prod.ext rfl m
  rw [h.fderiv_eq,(dg.hasFDerivAt.prodMk
    ((ray_d nu).hasFDerivAt.comp x du.hasFDerivAt)).fderiv]
  rfl

lemma local_model {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] {x : D}
    {g : D → HSpace n} (dg : ContDiff ℝ ∞ g) (ig : ∀ᶠ y in 𝓝 x, g y ∈ K)
    (rr : representatives K) (m : Static K L) (mp : Models K L p) :
    ∃ u : D → V, ContDiff ℝ ∞ u ∧ u x ≠ 0 ∧ p ∘ g =ᶠ[𝓝 x] ray ∘ u := by
  obtain ⟨z,hz,e⟩ := rr _ ig.self_of_nhds
  obtain ⟨i,ni⟩ := column_ne z hz
  rw [e] at ni
  let u := L ∘ column i ∘ g
  have d : ContDiff ℝ ∞ u := m.smooth.comp
    ((contDiff_const (c:=(0:ℝ))).prodMk (((column i).restrictScalars ℝ).contDiff.comp dg))
  have nn : ∀ᶠ y in 𝓝 x, column i (g y) ≠ 0 :=
    ((column i).continuous.comp dg.continuous).continuousAt.eventually_ne ni
  have tr : Tracks K (fun t => L t.2) (fun t => p t.2) := fun _ => mp
  refine ⟨u,d,(tr.col m rr 0 ig.self_of_nhds ni).2,?_⟩
  exact (ig.and nn).mono fun _ hw => (tr.col m rr 0 hw.1 hw.2).1

theorem agree_period (J : V →ₗᵢ[ℂ] W) {big : AmbientForm (HSpace n × Ops W) q}
    (ag : agree J form big) (rr : representatives K) (m : Static K L)
    (dp : ContDiff ℝ ∞ p) (mp : Models K L p) (hu : ChainIn K c) (hs : IsSmoothChain c) :
    period (back (sectionOf p) form) c =
      period (back (sectionOf (turn J.toContinuousLinearMap ∘ p)) big) c := by
  apply period_tangent hu hs
  intro g dg x ig
  obtain ⟨u,du,nu,e⟩ := local_model dg ig rr m mp
  let p' := turn J.toContinuousLinearMap ∘ p
  have dp' : ContDiff ℝ ∞ p' := (turn J.toContinuousLinearMap).contDiff.comp dp
  have e' : p' ∘ g =ᶠ[𝓝 x] ray ∘ (J ∘ u) :=
    e.mono fun w hw => (congrArg (turn J.toContinuousLinearMap) hw).trans (turn_iso J (u w))
  have d := dg.differentiable (by simp) x
  have dux := du.differentiable (by simp) x
  have t := (J.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp x dux.hasFDerivAt
  rw [← back_comp form d ((section_smooth dp).differentiable (by simp) _),
    ← back_comp big d ((section_smooth dp').differentiable (by simp) _)]
  apply ContinuousAlternatingMap.ext
  intro v
  have eq : (sectionOf p ∘ g) x = (g x,ray (u x)) := Prod.ext rfl e.self_of_nhds
  have eq' : (sectionOf p' ∘ g) x = (g x,ray (J (u x))) := Prod.ext rfl e'.self_of_nhds
  have tp : fderiv ℝ (J ∘ u) x = (J.toContinuousLinearMap.restrictScalars ℝ).comp
      (fderiv ℝ u x) := t.fderiv
  have jp : DifferentiableAt ℝ (J ∘ u) x := t.differentiableAt
  simp only [back_apply,eq,eq',section_ray d dux nu e,
    section_ray d jp (iso_ne_zero J nu) e',tp]
  exact (ag (g x) (u x) nu (fun i => (fderiv ℝ g x (v i),fderiv ℝ u x (v i)))).symm

end GraphTransfer
end

end

section

open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R1_H3_R2
open Set Filter MeasureTheory
open VerifiedStokes.SimplexStokes
open scoped Topology ContDiff
noncomputable section
namespace GraphTransfer

variable {n d q a b : ℕ} {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] {K X : Set (HSpace n)}
    {c : Chain q (HSpace n)} {form : AmbientForm (HSpace n × Ops V) q}
    {L : Vec n → V} {p : HSpace n → Ops V}

variable {B : HSpace n → Alt q (HSpace n × V)} {D : Vec n →L[ℝ] V}

lemma ignore_phase (r : realize B form) (iB : ∀ x, invariant (B x))
    (x : HSpace n) {u : V} (nu : u ≠ 0) {t : ℂ} (ht : ‖t‖ = 1)
    (v : Fin q → HSpace n) (w : Fin q → V) :
    form (x,ray u) (fun i => (v i,fderiv ℝ ray u (t • w i))) =
      form (x,ray u) (fun i => (v i,fderiv ℝ ray u (w i))) := by
  rw [realize_app r x nu (fun i => (v i,t • w i)),realize_app r x nu (fun i => (v i,w i))]
  simp only [map_smul,smul_comm (‖u‖⁻¹ : ℝ) t]
  exact phase (iB x) ht (fun i => (v i,‖u‖⁻¹ • transverse u (w i)))

lemma jet_antilinear {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
    {x : HSpace n} {u : V} (nu : u ≠ 0) (r : realize B form) (iB : ∀ x, invariant (B x))
    {R : P → HSpace n} (h : projectiveJet a b form x R)
    (f : P → V) (hf : ∀ (t : ℂ) (w : P), f (t • w) = star t • f w) :
    Jet a b form (x,ray u) (fun w => (R w,fderiv ℝ ray u (f w))) := by
  constructor
  · intro v
    exact (h u nu).closed (fun i => (v i,f (v i)))
  · intro t ht v
    simp only [hf]
    let g := fun i => R (t • v i)
    let k := fun i => f (v i)
    have hc : ‖star t‖ = 1 := by rwa [norm_star]
    rw [ignore_phase r iB x nu hc g k,← ignore_phase r iB x nu ht g k]
    exact (h u nu).pure t ht (fun i => (v i,k i))

def Anti (D : Vec n →L[ℝ] V) : Prop := ∀ (t : ℂ) (w : Vec n), D (t • w) = star t • D w

omit [FiniteDimensional ℂ V] in
lemma anti_static (anti : Anti D) (nz : ∀ z, z ≠ 0 → projPt z ∈ K → D z ≠ 0) :
    Static K D :=
  ⟨D.contDiff.comp contDiff_snd,fun _ z t => anti t z,fun _ => nz⟩

lemma anti_test (df : ContDiff ℝ ∞ form) (h : Over X d a b form)
    (iB : ∀ x, invariant (B x)) (r : realize B form)
    (anti : Anti D) (m : Static X D) (dp : ContDiff ℝ ∞ p) (mp : Models X D p)
    {U : Set (HChartSpace d)} {z : HChartSpace d → Vec n} (hz : HolLiftInto X U z)
    (y : HChartSpace d) (hy : y ∈ U) :
    Jet a b (back (sectionOf p) form) (projPt (z y)) (fderiv ℝ (fun t => projPt (z t)) y) := by
  let g := fun t => projPt (z t)
  let u := D ∘ z
  have nz := (hz.2.2 y hy).1
  have nu : u y ≠ 0 := m.nonzero 0 (z y) nz (hz.2.2 y hy).2
  have e : p ∘ g =ᶠ[𝓝 y] ray ∘ u :=
    (hz.1.eventually_mem hy).mono fun w hw => mp (z w) (hz.2.2 w hw).1 (hz.2.2 w hw).2
  have dg : DifferentiableAt ℝ g y :=
    ((VerifiedStokes.W863HolomorphicCharts.projected hz).contDiffAt
      (hz.1.mem_nhds hy)).differentiableAt (by simp)
  have dz := hz.2.1.differentiableAt (hz.1.mem_nhds hy)
  have du : HasFDerivAt u (D.comp ((fderiv ℂ z y).restrictScalars ℝ)) y :=
    D.hasFDerivAt.comp y (dz.hasFDerivAt.restrictScalars ℝ)
  have lin (t : ℂ) (w : HChartSpace d) :
      fderiv ℝ u y (t • w) = star t • fderiv ℝ u y w := by
    rw [du.fderiv]
    change D (fderiv ℂ z y (t • w)) = star t • D (fderiv ℂ z y w)
    rw [map_smul,anti t]
  have j : Jet a b form (sectionOf p (g y))
      (fun w => (fderiv ℝ g y w,fderiv ℝ ray (u y) (fderiv ℝ u y w))) := by
    have eq : sectionOf p (g y) = (g y,ray (u y)) := Prod.ext rfl e.self_of_nhds
    rw [eq]
    exact jet_antilinear nu r iB (h hz y hy) (fderiv ℝ u y) lin
  have ds := section_smooth dp
  apply j.pull ds.contDiffAt (df.differentiable (by simp) _)
  intro v
  refine ⟨v,fun t _ => ?_⟩
  have q' := section_ray dg du.differentiableAt nu e (t • v)
  rw [fderiv_comp y (ds.differentiable (by simp) _) dg] at q'
  exact q'

end GraphTransfer
end

end

section

open Set Filter
open scoped InnerProductSpace ContDiff
noncomputable section
namespace GraphTransfer

variable (V W : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]

abbrev Blocks := WithLp 2 (V × W)

def leftBlock : V →ₗᵢ[ℂ] Blocks V W where
  toLinearMap := (WithLp.linearEquiv 2 ℂ (V × W)).symm.toLinearMap.comp (LinearMap.inl ℂ V W)
  norm_map' v := by
    change ‖WithLp.toLp 2 (v,(0:W))‖ = ‖v‖
    rw [← sq_eq_sq₀ (by positivity) (by positivity),WithLp.prod_norm_sq_eq_of_L2]
    change ‖v‖ ^ 2 + ‖(0:W)‖ ^ 2 = _
    simp

def rightBlock : W →ₗᵢ[ℂ] Blocks V W where
  toLinearMap := (WithLp.linearEquiv 2 ℂ (V × W)).symm.toLinearMap.comp (LinearMap.inr ℂ V W)
  norm_map' w := by
    change ‖WithLp.toLp 2 ((0:V),w)‖ = ‖w‖
    rw [← sq_eq_sq₀ (by positivity) (by positivity),WithLp.prod_norm_sq_eq_of_L2]
    change ‖(0:V)‖ ^ 2 + ‖w‖ ^ 2 = _
    simp

variable {V W}

lemma blocks_ne {v : V} {w : W} (hv : v ≠ 0) (hw : w ≠ 0) (t : ℝ) :
    (1-t) • leftBlock V W v + t • rightBlock V W w ≠ 0 := by
  intro h
  have p : t • w = 0 := by
    have e : (1-t) • (0:W) + t • w = 0 := congrArg WithLp.snd h
    simpa using e
  have e := (smul_eq_zero.mp p).resolve_right hw
  subst t
  simp at h
  exact hv ((leftBlock V W).injective (h.trans (map_zero (leftBlock V W)).symm))

end GraphTransfer
end

end

section

open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R1_H3_R2
open Set Filter MeasureTheory
open VerifiedStokes.SimplexStokes
open scoped Topology ContDiff
noncomputable section
namespace GraphTransfer

variable {n d q a b : ℕ} {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] {K X : Set (HSpace n)}
    {c : Chain q (HSpace n)} {form : AmbientForm (HSpace n × Ops V) q}
    {L : Vec n → V} {p : HSpace n → Ops V}

variable {D : Vec n →L[ℝ] W}

def blockLink (L : Vec n → V) (D : Vec n →L[ℝ] W) (t : ℝ × Vec n) :=
  (1 - t.1) • leftBlock V W (L t.2) + t.1 • rightBlock V W (D t.2)

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
lemma blockLink_moving (m : Static K L) (anti : Anti D) (all : Static X D) (sub : K ⊆ X) :
    Moving K (blockLink L D) := by
  constructor
  · have l := ((leftBlock V W).toContinuousLinearMap.restrictScalars ℝ).contDiff (n:=∞)
    have r := ((rightBlock V W).toContinuousLinearMap.restrictScalars ℝ).contDiff (n:=∞)
    exact ((contDiff_const.sub contDiff_fst).smul (l.comp m.smooth)).add
      (contDiff_fst.smul (r.comp all.smooth))
  · intro t z c
    have e : L (c • z) = star c • L z := m.scale t z c
    simp only [blockLink,e,anti c,map_smul,smul_add,smul_comm (star c)]
  · exact fun t z nz h => blocks_ne (m.nonzero t z nz h) (all.nonzero t z nz (sub h)) t

def fullMap (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (D : Vec n →L[ℝ] W) := ((rightBlock V W).toContinuousLinearMap.restrictScalars ℝ).comp D

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
lemma full_anti (anti : Anti D) : Anti (fullMap V D) := by
  intro t z
  change rightBlock V W (D (t • z)) = star t • rightBlock V W (D z)
  rw [anti t,map_smul]

lemma full_static (anti : Anti D) (all : Static X D) : Static X (fullMap V D) :=
  anti_static (full_anti anti) (fun z nz hx => iso_ne_zero (rightBlock V W) (all.nonzero 0 z nz hx))

theorem block_period (pos : 0 < q) (s : SmoothProj n d X) (sub : K ⊆ X) (hc : IsClosed K)
    {big : AmbientForm (HSpace n × Ops (Blocks V W)) q}
    (db : ContDiff ℝ ∞ big) (hb : Over X d a b big)
    (m : Static K L) (dp : ContDiff ℝ ∞ p) (mp : Models K L p)
    (anti : Anti D) (all : Static X D) {p₁ : HSpace n → Ops (Blocks V W)}
    (d₁ : ContDiff ℝ ∞ p₁) (m₁ : Models X (fullMap V D) p₁)
    (hu : ChainIn K c) (hs : IsSmoothChain c) (cy : IsCycle c) :
    period (back (sectionOf (turn (leftBlock V W).toContinuousLinearMap ∘ p)) big) c =
      period (back (sectionOf p₁) big) c := by
  apply homotopy pos s sub hc db hb (blockLink_moving m anti all sub)
    ((turn (leftBlock V W).toContinuousLinearMap).contDiff.comp dp) _ d₁ _ hu hs cy
  · intro z nz hz
    simp only [Function.comp_apply,mp z nz hz,turn_iso,blockLink,sub_zero,one_smul,
      zero_smul,add_zero]
  · intro z nz hz
    rw [m₁ z nz (sub hz)]
    simp only [blockLink,sub_self,zero_smul,one_smul,zero_add]
    rfl

def Tests (X : Set (HSpace n)) (d a b : ℕ) (f : AmbientForm (HSpace n) q) :=
  ∀ {U : Set (HChartSpace d)} {z : HChartSpace d → Vec n}, HolLiftInto X U z →
    ∀ y ∈ U, Jet a b f (projPt (z y)) (fderiv ℝ (fun r => projPt (z r)) y)

theorem transfer (pos : 0 < q) (s : SmoothProj n d X) (hc : IsClosed X)
    (df : ContDiff ℝ ∞ form) (h : Over X d a b form)
    {e : V} (he : ‖e‖ = 1)
    (anti : Anti D) (all : Static X D) :
    ∃ η : AmbientForm (HSpace n) q, ContDiff ℝ ∞ η ∧ Tests X d a b η ∧
      ∀ (K : Set (HSpace n)), K ⊆ X → IsClosed K → ∀ (L : Vec n → V), Static K L →
      ∀ p, ContDiff ℝ ∞ p → Models K L p → ∀ c : Chain q (HSpace n),
      ChainIn K c → IsSmoothChain c → IsCycle c →
      period (back (sectionOf p) form) c = period η c := by
  obtain ⟨big,B,db,ib,r,ag,j⟩ :=
    projective_extend (a:=a) (b:=b) (P:=HChartSpace d)
      (spread_smooth df) (spread_symmetric df) he (leftBlock V W)
  have hb : Over X d a b big := by
    intro U z hz y hy
    exact j _ _ (spread_over df h hz y hy)
  have ma : Static X (fullMap V D) := full_static anti all
  obtain ⟨p₁,d₁,m₁⟩ := Static.represent ma (reps_of_proj s.1 (Subset.rfl)) hc
  refine ⟨back (sectionOf p₁) big,back_smooth (section_smooth d₁) db,?_,?_⟩
  · intro U z hz y hy
    exact anti_test db hb ib r (full_anti anti) ma d₁ m₁ hz y hy
  · intro K sub cl L m p dp mp c hu hs cy
    rw [spread_period pos s sub cl df h m dp mp hu hs cy,
      agree_period _ ag (reps_of_proj s.1 sub) m dp mp hu hs]
    exact block_period pos s sub cl db hb m dp mp anti all d₁ m₁ hu hs cy

end GraphTransfer
end

end

section

open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R1_H3_R2
open Set Filter VerifiedStokes.PairCompact
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
noncomputable section
namespace GraphTransfer

variable {n m N d q k a b : ℕ} {X K : Set (HSpace n)}

theorem eval_smul {ι : Type*} {p : MvPolynomial ι ℂ} {d : ℕ}
    (hp : p.IsHomogeneous d) (c : ℂ) (z : ι → ℂ) :
    MvPolynomial.eval (c • z) p = c ^ d * MvPolynomial.eval z p := by
  classical
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← hp.degree_eq_sum_deg_support he]
  ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/076d4e34604bfb386f38f62706b7ad88852ce350/proofs/wp-hodge-conjecture.R2.H2.lean#L4501-L4546 (via LTS Wiki)
-- Adapted to local definitions with a direct continuity proof.
open Metric in
lemma projective_compact {n : ℕ} {X : Set (HSpace n)} (h : ProjAlg n X) :
    IsCompact X := by
  obtain ⟨S, hom, describes⟩ := h
  let Z : Set (Fin (n+1) → ℂ) := {z | ∀ p ∈ S, MvPolynomial.eval z p = 0}
  have closed : IsClosed Z := by
    have e : Z = ⋂ p : S, {z | MvPolynomial.eval z p.val = 0} := by
      ext z
      simp [Z]
    rw [e]
    exact isClosed_iInter fun p => isClosed_eq p.val.continuous_eval continuous_const
  have image : projPt '' (sphere 0 1 ∩ Z) = X := by
    ext x
    constructor
    · rintro ⟨z, ⟨hs, hz⟩, rfl⟩
      have norm_one : ‖z‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hs
      exact (describes _).mpr ⟨z, fun he => by simp [he] at norm_one, rfl, hz⟩
    · intro hx
      obtain ⟨z, hz, hproj, hzero⟩ := (describes x).mp hx
      let a : ℂ := (‖z‖ : ℂ)⁻¹
      have hz' : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
      have ha : a ≠ 0 := inv_ne_zero (by exact_mod_cast hz')
      have normalized : ‖a • z‖ = 1 := by
        rw [norm_smul]
        simp only [a, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
          inv_mul_cancel₀ hz']
      refine ⟨a • z, ⟨?_, ?_⟩, ?_⟩
      · simpa only [mem_sphere, dist_zero_right] using normalized
      · intro p hp
        obtain ⟨d, hd⟩ := hom p hp
        rw [eval_smul hd, hzero p hp, mul_zero]
      · exact (projPt_smul z ha).trans hproj
  rw [← image]
  apply ((isCompact_sphere (0 : Fin (n+1) → ℂ) 1).inter_right closed).image_of_continuousOn
  intro z hz
  have norm_one : ‖z‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hz.1
  have nz : z ≠ 0 := fun he => by simp [he] at norm_one
  apply ContinuousAt.continuousWithinAt
  apply continuousAt_pi.mpr
  intro ij
  exact ((continuous_apply ij.1).mul (continuous_apply ij.2).star).continuousAt.div
    (continuous_finsetSum _ (fun i _ =>
      (continuous_apply i).mul (continuous_apply i).star)).continuousAt (normSum_ne_zero' nz)

abbrev Hilb (m : ℕ) := EuclideanSpace ℂ (Fin (m+1))

def coords : Hilb m ≃L[ℂ] Vec m := EuclideanSpace.equiv _ _

def conjugateVec (n : ℕ) : Vec n →L[ℝ] Hilb n :=
  (coords.symm.toContinuousLinearMap.restrictScalars ℝ).comp
    (ContinuousLinearMap.pi fun j =>
      Complex.conjCLE.toContinuousLinearMap.comp (ContinuousLinearMap.proj j))

lemma conjugate_apply (z : Vec n) (i : Fin (n+1)) : conjugateVec n z i = star (z i) := rfl

lemma conjugate_ne {z : Vec n} (h : z ≠ 0) : conjugateVec n z ≠ 0 := by
  intro e
  apply h
  funext i
  have p := congrArg (fun w : Hilb n => w i) e
  change star (z i) = 0 at p
  exact star_eq_zero.mp p

lemma conjugate_smul (z : Vec n) (c : ℂ) :
    conjugateVec n (c • z) = star c • conjugateVec n z := by
  apply coords.injective
  funext i
  change star (c * z i) = star c * star (z i)
  rw [star_mul,mul_comm]

def coeff (i j : Fin (m+1)) : Ops (Hilb m) →L[ℂ] ℂ :=
  (EuclideanSpace.proj i).comp
    (ContinuousLinearMap.apply ℂ _ (EuclideanSpace.single j (1:ℂ)))

lemma coeff_ray (u : Hilb m) (i j : Fin (m+1)) :
    coeff i j (ray u) = projPt (coords u) (i,j) := by
  change ray u (EuclideanSpace.single j (1:ℂ)) i = _
  rw [ray_apply,EuclideanSpace.inner_single_right,one_mul,PiLp.inner_apply]
  simp only [RCLike.inner_apply]
  change ((∑ k, u k * star (u k))⁻¹ * star (u j)) * u i =
    u i * star (u j) / ∑ k, u k * star (u k)
  rw [div_eq_mul_inv]
  ring

def tens (e : index n m N) (z : Vec n) (w : Vec m) : Vec N :=
  fun j => z (e.symm j).1 * w (e.symm j).2

def tensorLocus (e : index n m N) (X : Set (HSpace n)) : Set (HSpace N) :=
  {x | ∃ z : Vec n, ∃ w : Vec m, z ≠ 0 ∧ w ≠ 0 ∧ projPt z ∈ X ∧ projPt (tens e z w) = x}

def sigmaMap (e : index n m N) (x : HSpace n × Ops (Hilb m)) : HSpace N :=
  fun ij => x.1 ((e.symm ij.1).1,(e.symm ij.2).1) * coeff (e.symm ij.1).2 (e.symm ij.2).2 x.2

lemma sigma_smooth (e : index n m N) : ContDiff ℝ ∞ (sigmaMap e) := by
  apply contDiff_pi.mpr
  intro ij
  let L : HSpace n →L[ℂ] ℂ := ContinuousLinearMap.proj ((e.symm ij.1).1,(e.symm ij.2).1)
  exact (((L.restrictScalars ℝ).contDiff).comp contDiff_fst).mul
      (((coeff (e.symm ij.1).2 (e.symm ij.2).2).restrictScalars ℝ).contDiff.comp contDiff_snd)

lemma sigma_eval (e : index n m N) (z : Vec n) (u : Hilb m) :
    sigmaMap e (projPt z,ray u) = projPt (tens e z (coords u)) := by
  funext ij
  rw [sigmaMap,coeff_ray]
  exact (tensor_projector e z (coords u) ij).symm

end GraphTransfer
end

end

section

open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R1_H3_R2
open Set Filter VerifiedStokes.PairCompact
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
noncomputable section
namespace GraphTransfer

variable {n m N d q k a b : ℕ} {X K : Set (HSpace n)}

theorem test_aux {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P]
    {Z : Set (HSpace N)} {form : AmbientForm (HSpace N) q} (h : Tests Z q a b form)
    (dim : Module.finrank ℂ P = q) {U : Set P} (op : IsOpen U)
    {f : P → Vec N} (df : DifferentiableOn ℂ f U)
    (hf : ∀ x ∈ U, f x ≠ 0 ∧ projPt (f x) ∈ Z) (x : P) (hx : x ∈ U) :
    Jet a b form (projPt (f x)) (fderiv ℝ (fun y => projPt (f y)) x) := by
  have dim' : Module.finrank ℂ P = Module.finrank ℂ (HChartSpace q) := by
    simp [HChartSpace,dim]
  let S : P ≃L[ℂ] HChartSpace q :=
    Classical.choice (FiniteDimensional.nonempty_continuousLinearEquiv_iff_finrank_eq.mpr dim')
  have l : HolLiftInto Z (S.symm ⁻¹' U) (f ∘ S.symm) :=
    ⟨op.preimage S.symm.continuous,df.comp S.symm.differentiable.differentiableOn
      (mapsTo_preimage _ _),fun _ hy => hf _ hy⟩
  let g := fun u => projPt (f (S.symm u))
  have hy : S x ∈ S.symm ⁻¹' U := by simpa
  have j : Jet a b form (g (S x)) (fderiv ℝ g (S x)) := h l (S x) hy
  have dg : DifferentiableAt ℝ g (S x) :=
    ((VerifiedStokes.W863HolomorphicCharts.projected l).contDiffAt (l.1.mem_nhds hy)).differentiableAt
      (by simp)
  have cd : (fun y => projPt (f y)) = g ∘ S := by ext t; simp [g]
  have cx : projPt (f x) = g (S x) := congrFun cd x
  rw [cd,cx,fderiv_comp x dg (S.toContinuousLinearMap.restrictScalars ℝ).differentiableAt]
  apply j.total
  intro v
  refine ⟨S v,fun t _ => ?_⟩
  have de : fderiv ℝ S x = S.toContinuousLinearMap.restrictScalars ℝ :=
    (S.toContinuousLinearMap.restrictScalars ℝ).fderiv
  rw [de,ContinuousLinearMap.comp_apply,← map_smul]
  rfl

def productLift (e : index n m N) (z : HChartSpace d → Vec n) (u : Hilb m)
    (v : HChartSpace d × Perp u) : Vec N :=
  tens e (z v.1) (coords (u + incl u v.2))

def productMap (z : HChartSpace d → Vec n) (u : Hilb m)
    (v : HChartSpace d × Perp u) : HSpace n × Ops (Hilb m) :=
  (projPt (z v.1),ray (u + incl u v.2))

lemma product_test (e : index n m N) (dim : d+m=q)
    {form : AmbientForm (HSpace N) q} (h : Tests (tensorLocus e X) q a b form)
    {U : Set (HChartSpace d)} {z : HChartSpace d → Vec n} (hz : HolLiftInto X U z)
    {y : HChartSpace d} (hy : y ∈ U) {u : Hilb m} (nu : u ≠ 0) :
    Jet a b form (sigmaMap e (projPt (z y),ray u))
      (fderiv ℝ (sigmaMap e ∘ productMap z u) (y,0)) := by
  have du : Module.finrank ℂ (HChartSpace d × Perp u) = q := by
    let _ : Fact (Module.finrank ℂ (Hilb m) = m + 1) := ⟨by simp [Hilb]⟩
    have r : Module.finrank ℂ (Perp u) = m :=
      Submodule.finrank_orthogonal_span_singleton nu
    rw [Module.finrank_prod,r]
    simpa [HChartSpace] using dim
  let S := (Prod.fst : HChartSpace d × Perp u → _) ⁻¹' U
  have dh : DifferentiableOn ℂ (productLift e z u) S := by
    have dy : DifferentiableOn ℂ (z ∘ Prod.fst) S :=
      hz.2.1.comp differentiable_fst.differentiableOn (mapsTo_preimage _ _)
    have dw : Differentiable ℂ (fun v : HChartSpace d × Perp u => coords (u + incl u v.2)) :=
      coords.differentiable.comp ((differentiable_const u).add
        ((incl u).toContinuousLinearMap.differentiable.comp differentiable_snd))
    apply differentiableOn_pi.mpr
    intro j
    exact (differentiableOn_pi.mp dy (e.symm j).1).mul
      (differentiable_pi.mp dw (e.symm j).2).differentiableOn
  have hp : ∀ v ∈ S, productLift e z u v ≠ 0 ∧
      projPt (productLift e z u v) ∈ tensorLocus e X := by
    intro v hv
    obtain ⟨nz,hx⟩ := hz.2.2 v.1 hv
    have nw : coords (u + incl u v.2) ≠ 0 :=
      map_ne_zero_iff coords coords.injective |>.mpr (cross_ne nu v.2.property)
    exact ⟨tensor_nonzero e nz nw,_,_,nz,nw,hx,rfl⟩
  have t := test_aux h du (hz.1.preimage continuous_fst) dh hp (y,0) hy
  have et : (fun v => projPt (productLift e z u v)) = sigmaMap e ∘ productMap z u :=
    funext fun v => (sigma_eval e (z v.1) (u + incl u v.2)).symm
  have eu : projPt (productLift e z u (y,0)) = sigmaMap e (projPt (z y),ray u) := by
    simpa only [Function.comp_apply,productMap,map_zero,add_zero] using congrFun et (y,0)
  rwa [et,eu] at t

lemma product_deriv {U : Set (HChartSpace d)} {z : HChartSpace d → Vec n}
    (hz : HolLiftInto X U z) {y : HChartSpace d} (hy : y ∈ U) {u : Hilb m} (nu : u ≠ 0) :
    DifferentiableAt ℝ (productMap z u) (y,0) ∧ ∀ v : HChartSpace d × Perp u,
      fderiv ℝ (productMap z u) (y,0) v =
        (fderiv ℝ (fun t => projPt (z t)) y v.1,fderiv ℝ ray u (incl u v.2)) := by
  let g := fun t => projPt (z t)
  have dg : DifferentiableAt ℝ g y :=
    ((VerifiedStokes.W863HolomorphicCharts.projected hz).contDiffAt
      (hz.1.mem_nhds hy)).differentiableAt (by simp)
  let f := fun v : HChartSpace d × Perp u => (g v.1,v.2)
  let p := plane (H:=HSpace n) u (incl u).toContinuousLinearMap
  have dp : ContDiff ℝ ∞ p := plane_smooth nu (fun v => v.property)
  have df := (dg.hasFDerivAt.comp (y,(0:Perp u))
    (ContinuousLinearMap.fst ℝ (HChartSpace d) (Perp u)).hasFDerivAt).prodMk
    (ContinuousLinearMap.snd ℝ (HChartSpace d) (Perp u)).hasFDerivAt
  have ch := (dp.differentiable (by simp) (f (y,0))).hasFDerivAt.comp (y,0) df
  change DifferentiableAt ℝ (p ∘ f) (y,0) ∧ ∀ v, fderiv ℝ (p ∘ f) (y,0) v = _
  refine ⟨ch.differentiableAt,fun v => ?_⟩
  rw [ch.fderiv]
  exact plane_d_zero nu (L:=(incl u).toContinuousLinearMap) (fun v => v.property)
    (g y) (fderiv ℝ g y v.1, v.2)

lemma sigma_over (e : index n m N) (dim : d+m=q)
    {form : AmbientForm (HSpace N) q} (df : ContDiff ℝ ∞ form)
    (h : Tests (tensorLocus e X) q a b form) : Over X d a b (back (sigmaMap e) form) := by
  intro U z hz y hy u nu
  have t := product_test e dim h hz hy nu
  obtain ⟨dp,dv⟩ := product_deriv hz hy nu
  have ds := sigma_smooth e
  apply t.pull ds.contDiffAt (df.differentiable (by simp) _)
  intro v
  let w : Perp u := ⟨transverse u v.2,transverse_mem u v.2⟩
  refine ⟨(v.1,w),fun c _ => ?_⟩
  rw [fderiv_comp (y,0) (ds.differentiable (by simp) _) dp,ContinuousLinearMap.comp_apply,dv]
  have ec : incl u (c • w) = transverse u (c • v.2) := by
    rw [map_smul,map_smul]; rfl
  have ev : fderiv ℝ ray u (incl u (c • w)) = fderiv ℝ ray u (c • v.2) := by
    rw [ec]
    exact ray_d_proj nu _
  have eq : productMap z u (y,0) = (projPt (z y),ray u) := by simp [productMap]
  simp only [eq,Prod.smul_fst,Prod.smul_snd,ev,onRay]

end GraphTransfer
end

end

section

open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R1_H3_R2
open Set Filter VerifiedStokes.PairCompact
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
noncomputable section
namespace GraphTransfer

variable {n m N d q k a b : ℕ} {X K : Set (HSpace n)}

def rows (A : Fin (m+1) → Fin (n+1) → ℂ) : Vec n →L[ℂ] Vec m :=
  ContinuousLinearMap.pi fun j => ∑ i, A j i • ContinuousLinearMap.proj i

lemma rows_apply (A : Fin (m+1) → Fin (n+1) → ℂ) (z : Vec n) (j : Fin (m+1)) :
    rows A z j = ∑ i, A j i * z i := by
  simp [rows]

lemma conjugate_anti : Anti (conjugateVec n) := fun c z => conjugate_smul z c

lemma conjugate_static (X : Set (HSpace n)) : Static X (conjugateVec n) :=
  anti_static conjugate_anti fun _ h _ => conjugate_ne h

def assigned (A : Fin (m+1) → Fin (n+1) → ℂ) :=
  (conjugateVec m).comp ((rows A).restrictScalars ℝ)

theorem assigned_anti (A : Fin (m+1) → Fin (n+1) → ℂ) : Anti (assigned A) := by
  intro c z
  change conjugateVec m (rows A (c • z)) = star c • conjugateVec m (rows A z)
  rw [map_smul,conjugate_smul]

theorem static_of_one {D : Vec n →L[ℝ] Hilb m} (anti : Anti D)
    (onK : ∀ x ∈ K, ∃ w : Vec n, w ≠ 0 ∧ projPt w = x ∧ D w ≠ 0) : Static K D := by
  apply anti_static anti
  intro z _ hz
  obtain ⟨w,nw,e,nD⟩ := onK _ hz
  obtain ⟨i,ni⟩ := column_ne w nw
  have p : D (column i (projPt w)) ≠ 0 := by
    rw [column_eq] at ni ⊢
    rw [anti]
    exact smul_ne_zero (star_ne_zero.mpr (left_ne_zero_of_smul ni)) nD
  rw [e,column_eq,anti] at p
  exact right_ne_zero_of_smul p

def GivenGraph (e : index n m N) (K : Set (HSpace n))
    (A : Fin (m+1) → Fin (n+1) → ℂ) (g : C(HSpace n, HSpace N)) :=
  ∀ x ∈ K, ∃ z : Vec n, z ≠ 0 ∧ projPt z = x ∧
    let w := fun a => ∑ i, A a i * z i
    w ≠ 0 ∧ projPt (fun j => z (e.symm j).1 * star (w (e.symm j).2)) = g x

variable {e : index n m N} {A : Fin (m+1) → Fin (n+1) → ℂ} {g : C(HSpace n,HSpace N)}

lemma assigned_static (gg : GivenGraph e K A g) : Static K (assigned A) := by
  apply static_of_one (assigned_anti A)
  intro x hx
  obtain ⟨z,nz,ez,hw,_⟩ := gg x hx
  refine ⟨z,nz,ez,conjugate_ne ?_⟩
  change rows A z ≠ 0
  rw [show rows A z = fun j => ∑ i, A j i * z i from funext (rows_apply A z)]
  exact hw

lemma given_agrees (gg : GivenGraph e K A g) {p : HSpace n → Ops (Hilb m)}
    (mp : Models K (assigned A) p) :
    EqOn g (sigmaMap e ∘ sectionOf p) K := by
  intro x hx
  obtain ⟨z,nz,rfl,_,hg⟩ := gg x hx
  have cp : coords (assigned A z) = fun a => star (∑ i, A a i * z i) := by
    funext j
    change star (rows A z j) = _
    rw [rows_apply]
  change g (projPt z) = sigmaMap e (projPt z,p (projPt z))
  rw [mp z nz hx,sigma_eval,cp]
  exact hg.symm

lemma graph_pull (s : SmoothProj n d X) (sub : K ⊆ X) (gg : GivenGraph e K A g)
    (dg : ContDiff ℝ ∞ g) (form : AmbientForm (HSpace N) q)
    {η : AmbientForm (HSpace n) q}
    (transferOn : ∀ (C : Set (HSpace n)), C ⊆ X → IsClosed C →
      ∀ L : Vec n → Hilb m, Static C L → ∀ p, ContDiff ℝ ∞ p → Models C L p →
      ∀ c : Chain q (HSpace n), ChainIn C c → IsSmoothChain c → IsCycle c →
        period (back (sectionOf p) (back (sigmaMap e) form)) c = period η c)
    (c : Chain q (HSpace n)) (hu : ChainIn K c) (hs : IsSmoothChain c) (cy : IsCycle c) :
    period form (Finsupp.mapDomain (fun u : Simplex q (HSpace n) => g.comp u) c)
      = period η c := by
  obtain ⟨C,hc,hx,ht,hi⟩ := compact_carrier (chainIn_mono sub hu) hu
  have gg' : GivenGraph e C A g := fun x tx => gg x (ht tx)
  have mv := assigned_static gg'
  obtain ⟨p,dp,mp⟩ := Static.represent mv (reps_of_proj s.1 hx) hc.isClosed
  have ds := section_smooth dp
  have df := sigma_smooth e
  have r : back (sigmaMap e ∘ sectionOf p) form =
      back (sectionOf p) (back (sigmaMap e) form) :=
    funext fun _ => back_comp form (ds.differentiable (by simp) _) (df.differentiable (by simp) _)
  rw [period_push dg hs,period_comp_eq form dg (df.comp ds) (given_agrees gg' mp) hi hs,r]
  exact transferOn C hx hc.isClosed _ mv _ dp mp c hi hs cy

theorem graph_test : H4 := by
  intro n m N d k hk dim e X s Z K sub A g dg gg form tf
  have sf := contDiff_infty.mpr tf.1
  obtain ⟨a,b,ab,ne,h⟩ := jet_from_test tf
  have t : Tests (tensorLocus e X) (2*k) a b form := h
  have j : Over X d a b (back (sigmaMap e) form) := sigma_over e dim sf t
  let v : Hilb m := EuclideanSpace.single 0 (1:ℂ)
  have hv : ‖v‖ = 1 := by simp [v]
  obtain ⟨η,dη,hη,tr⟩ := transfer (by omega) s (projective_compact s.1).isClosed
    (back_smooth (sigma_smooth e) sf) j hv conjugate_anti (conjugate_static X)
  refine ⟨η,⟨contDiff_infty.mp dη,a,b,ab,ne,?_⟩,?_⟩
  · intro U z h' u hu
    exact ⟨(hη h' u hu).closed,(hη h' u hu).pure⟩
  · exact graph_pull s sub (e:=e) (A:=A) (g:=g) gg (contDiff_infty.mpr dg) form tr

end GraphTransfer
end

end

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R1_H3_R2.H4 := by
  exact GraphTransfer.graph_test
