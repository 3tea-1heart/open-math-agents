import OMAReductions.R_wp_hodge_conjecture_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.NormNum
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.LinearAlgebra.AffineSpace.Simplex.Basic
import Mathlib.Analysis.Normed.Module.ContinuousInverse
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Convex.Measure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Topology.Order.T5
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Topology.Instances.Matrix
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Abel
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Complex
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Group.Integral

section

/-!
# Transpose regularization of continuous two-forms

Proof of wp-hodge-conjecture.R1.H2.R1.H2.R1.H1.R1.H4.R1.H4.R1.H2 by @William7743.
The problem statement is by @Hennyrick, R1 by @AnilAlapati and
R1.H2.R1 by @jimmyvosika. The later reductions in this chain are mine.

This proof uses the input cycle, without choosing a preferred fundamental
class. First, local nonvanishing and smooth filling imply that the cycle
does not bound. In coordinates centered at the chosen point, compare
it with one small simplex whose linear part is an isomorphism. A smooth
chain off the point and a smooth boundary account for the difference.
The first is avoided by the support, and the second has zero top period
by Stokes. A local volume test shows that the comparison scalar is
nonzero. The change of Haar measure under the linear isomorphism gives
the exact period formula on a smaller open set, with an explicit frame
and a nonzero normalization. The theorem LocalDual.region packages it.

For the smoothing term view the kernel as a function with values in the
space of continuous fields. The compact parameter estimate for its
derivative follows from the mean value inequality, and iteration gives
smoothness in the uniform norm. Applying an arbitrary continuous linear
functional inside the vector integral now produces a smooth coefficient.

The remaining term vanishes outside the old open set for input supported
in the new one, by the backward estimate. The old density can therefore
be applied. Separate its multiplication part and the term containing the
derivative of the cutoff. In the latter exchange the two integrals and
translate by the negative of the displacement. The symbol is independent
of position and the parameter space is compact. Differentiating under
the parameter integral proves smoothness of the transformed coefficient.
A second cutoff and the normalized top form convert both coefficients
to ambient densities. No representation of an arbitrary functional as
a smooth measure is assumed.

The auxiliary namespace VolumeAux reuses the local topology, comparison,
and Stokes calculations from my earlier proof in this batch. Its original
source notes are retained below. The operator and its preservation of
the correction subspace are shared with my forward proof. The simplex
additivity argument also uses my earlier integration by parts work.
https://github.com/William7743/open-math-agents/commit/67e5c790e49ed18862a4c36860e3dc8d88ce075a
https://github.com/William7743/open-math-agents/commit/556bcd23dc247f4e922a871a54d9b1857442187f
https://github.com/William7743/open-math-agents/commit/ff2e11fb7711f209a405a8a01efdd31de36b6847
For the Haar normalization and vector integral steps see
https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Measure/Haar/Unique.lean
https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/MeasureTheory/Integral/Bochner/ContinuousLinearMap.lean
-/

end

section

namespace VolumeAux

section

/-!
# A nonvanishing local trace on every nonbounding smooth top cycle

Proof of wp-hodge-conjecture.R1.H2.R1.H2.R1.H1.R1.H4.R1.H1 by @William7743.
The statement is by @Hennyrick, R1 by @AnilAlapati and R1.H2.R1 by
@jimmyvosika. The later reductions are by @William7743.

For a point x, rank one of the rational local homology and nonvanishing
of the given top class at x supply a continuous cap away from x for the
boundary of a local simplex. Smooth it within the punctured open set.
The extra control comes from compactness of the original filling carrier.
The smooth cap has the exact prescribed boundary. Subtract it from the
simplex, compare the resulting cycle again in local homology, and use
connectedness to pass to absolute homology. A smooth global filling now
gives equality of periods up to a rational scalar on all forms supported
close enough to x. Only Stokes in a degree above the dimension is needed.

For the local simplex use a small affine copy of the parameter simplex
inside a chart and a smooth global extension of its inverse. All faces
miss the chosen center. Pull back the determinant form and multiply it by
a nonnegative smooth bump at x. On the parameter simplex the integrand
is the bump itself and the center lies in the interior. Its integral is
strictly positive. This proves the required trace for an arbitrary open
neighborhood, without a normalization or a choice of global orientation.

I reuse the local rational homology and chain smoothing from my earlier
cap-duality proof and the chart and Stokes computations from my period
comparison, with the earlier coordinates and projector constructions
of @tharunekam, @matthewalbert-tech and @AnilAlapati.
https://github.com/William7743/open-math-agents/commit/dbfcdfeb3b0277a5e95fd5374894e461799b2d0b
https://github.com/William7743/open-math-agents/commit/2655e9fd0f5c57544071d6c3324d06bce5643882
For the local homology background see A. Hatcher, Algebraic Topology,
section 3.3, https://pi.math.cornell.edu/~hatcher/AT/AT.pdf .
This formalization does not assert algebraicity or a Hodge decomposition.
-/

end

section

/-!
The elementary word and cone identities are adapted from @tharunekam
via the author's proof of R3.H2.R1.H2. Here boundary squared is
derived by induction on cones. The prism below uses two copies of
the vertices and applies to local homotopies.
-/

namespace WordPrism
open scoped BigOperators
noncomputable section
abbrev Word (j : ℕ) (V : Type*) := Fin (j + 1) → V
abbrev Words (j : ℕ) (V : Type*) := Word j V →₀ ℚ

def drop {j : ℕ} {V : Type*} (v : Word (j + 1) V) (i : Fin (j + 2)) : Word j V :=
  v ∘ i.succAbove

def prepend {j : ℕ} {V : Type*} (a : V) (v : Word j V) : Word (j + 1) V :=
  Fin.cons a v

theorem drop_zero {j : ℕ} {V : Type*} (a : V) (v : Word j V) :
    drop (prepend a v) 0 = v := by
  funext i
  change Fin.cons (α := fun _ : Fin (j+2) => V) a v ((0 : Fin (j + 2)).succAbove i) = v i
  rw [Fin.succAbove_zero, Fin.cons_succ]

theorem drop_succ {j : ℕ} {V : Type*} (a : V) (v : Word (j + 1) V) (i : Fin (j + 2)) :
    drop (prepend a v) i.succ = prepend a (drop v i) :=
  Fin.cons_comp_succ_succAbove a v i

noncomputable def mapVertices {V W : Type*} (f : V → W) (j : ℕ) :
    Words j V →ₗ[ℚ] Words j W :=
  Finsupp.lmapDomain ℚ ℚ (fun v => f ∘ v)

theorem mapVertices_single {V W : Type*} (f : V → W) {j : ℕ} (v : Word j V) (a : ℚ) :
    mapVertices f j (Finsupp.single v a) = Finsupp.single (f ∘ v) a :=
  Finsupp.mapDomain_single

noncomputable def cone {V : Type*} (a : V) (j : ℕ) : Words j V →ₗ[ℚ] Words (j + 1) V :=
  Finsupp.lmapDomain ℚ ℚ (prepend a)

theorem cone_single {V : Type*} (a : V) {j : ℕ} (v : Word j V) (q : ℚ) :
    cone a j (Finsupp.single v q) = Finsupp.single (prepend a v) q :=
  Finsupp.mapDomain_single

theorem ext_single_one {j : ℕ} {V M : Type*} [AddCommMonoid M] [Module ℚ M]
    (f g : Words j V →ₗ[ℚ] M) (h : ∀ v, f (Finsupp.single v 1) = g (Finsupp.single v 1)) :
    f = g := by
  apply Finsupp.lhom_ext
  intro v a
  have split : Finsupp.single v a = a • Finsupp.single v (1 : ℚ) := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [split, map_smul, map_smul, h]

noncomputable def boundary {V : Type*} (j : ℕ) : Words (j + 1) V →ₗ[ℚ] Words j V :=
  ∑ i : Fin (j + 2), (-1 : ℤ)^i.val •
    Finsupp.lmapDomain ℚ ℚ (fun v : Word (j+1) V => drop v i)

theorem boundary_single {V : Type*} {j : ℕ} (v : Word (j + 1) V) (a : ℚ) :
    boundary j (Finsupp.single v a) =
      ∑ i : Fin (j + 2), (-1 : ℤ) ^ i.val • Finsupp.single (drop v i) a := by
  rw [boundary,LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [LinearMap.smul_apply]
  exact congrArg (fun c : Words j V => (-1 : ℤ)^i.val • c) Finsupp.mapDomain_single

noncomputable def augmentation {V : Type*} : Words 0 V →ₗ[ℚ] ℚ :=
  Finsupp.linearCombination ℚ (fun _ => (1 : ℚ))

theorem augmentation_single {V : Type*} (v : Word 0 V) (a : ℚ) :
    augmentation (Finsupp.single v a) = a := by
  rw [augmentation, Finsupp.linearCombination_single, smul_eq_mul, mul_one]

theorem augmentation_boundary {V : Type*} (c : Words 1 V) :
    augmentation (boundary 0 c) = 0 := by
  have h : augmentation.comp (boundary (V := V) 0) = 0 := by
    apply ext_single_one
    intro v
    change augmentation (boundary 0 (Finsupp.single v 1)) = 0
    rw [boundary_single, Fin.sum_univ_two, map_add, map_zsmul, map_zsmul,
      augmentation_single, augmentation_single]
    norm_num
  exact DFunLike.congr_fun h c

theorem boundary_cone_zero {V : Type*} (a : V) (c : Words 0 V) :
    boundary 0 (cone a 0 c) = c - Finsupp.single (fun _ => a) (augmentation c) := by
  have h : (boundary 0).comp (cone a 0) =
      LinearMap.id - (Finsupp.lsingle (fun _ : Fin 1 => a)).comp augmentation := by
    apply ext_single_one
    intro v
    have last : drop (prepend a v) (1 : Fin 2) = (fun _ => a) := by
      funext i
      have hi : i = 0 := Fin.ext (by have upper := i.isLt; omega)
      subst i
      rfl
    change boundary 0 (cone a 0 (Finsupp.single v 1)) =
      Finsupp.single v 1 - Finsupp.single (fun _ => a) (augmentation (Finsupp.single v 1))
    rw [cone_single, boundary_single, Fin.sum_univ_two, drop_zero, last, augmentation_single]
    simp [sub_eq_add_neg]
  exact DFunLike.congr_fun h c

theorem boundary_cone {V : Type*} (a : V) (j : ℕ) (c : Words (j + 1) V) :
    boundary (j + 1) (cone a (j + 1) c) = c - cone a j (boundary j c) := by
  have h : (boundary (j + 1)).comp (cone a (j + 1)) =
      LinearMap.id - (cone a j).comp (boundary j) := by
    apply ext_single_one
    intro v
    change boundary (j + 1) (cone a (j + 1) (Finsupp.single v 1)) =
      Finsupp.single v 1 - cone a j (boundary j (Finsupp.single v 1))
    rw [cone_single, boundary_single, Fin.sum_univ_succ, drop_zero, Fin.val_zero, pow_zero,
      one_smul, boundary_single, map_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [drop_succ, Fin.val_succ, pow_succ, mul_neg_one, neg_smul, map_zsmul, cone_single]
  exact DFunLike.congr_fun h c

theorem map_cone {V W : Type*} (f : V → W) (a : V) (j : ℕ) (c : Words j V) :
    mapVertices f (j + 1) (cone a j c) = cone (f a) j (mapVertices f j c) := by
  have h : (mapVertices f (j + 1)).comp (cone a j) =
      (cone (f a) j).comp (mapVertices f j) := by
    apply ext_single_one
    intro v
    change mapVertices f _ (cone a _ (Finsupp.single v 1)) =
      cone (f a) _ (mapVertices f _ (Finsupp.single v 1))
    rw [cone_single, mapVertices_single, mapVertices_single, cone_single]
    apply congrArg (fun t : Word (j+1) W => Finsupp.single t (1:ℚ))
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  exact DFunLike.congr_fun h c

theorem map_boundary {V W : Type*} (f : V → W) (j : ℕ) (c : Words (j + 1) V) :
    mapVertices f j (boundary j c) = boundary j (mapVertices f (j + 1) c) := by
  have h : (mapVertices f j).comp (boundary j) = (boundary j).comp (mapVertices f (j+1)) := by
    apply ext_single_one
    intro v
    change mapVertices f _ (boundary j (Finsupp.single v 1)) =
      boundary j (mapVertices f _ (Finsupp.single v 1))
    rw [boundary_single, map_sum, mapVertices_single, boundary_single]
    apply Finset.sum_congr rfl
    intro i _
    have faces : f ∘ drop v i = drop (f ∘ v) i := funext fun _ => rfl
    rw [map_zsmul, mapVertices_single, faces]
  exact DFunLike.congr_fun h c

theorem boundary_boundary {V : Type*} (j : ℕ) (c : Words (j+2) V) :
    boundary j (boundary (j+1) c) = 0 := by
  induction j with
  | zero =>
    have e : (boundary 0).comp (boundary (V := V) 1) = 0 := by
      apply ext_single_one
      intro v
      let u : Word 1 V := v ∘ Fin.succ
      have h : v = prepend (v 0) u := by
        funext i
        exact Fin.cases rfl (fun _ => rfl) i
      change boundary 0 (boundary 1 (Finsupp.single v 1)) = 0
      rw [h,← cone_single,boundary_cone,map_sub,boundary_cone_zero,augmentation_boundary,
        Finsupp.single_zero,sub_zero,sub_self]
    exact DFunLike.congr_fun e c
  | succ j ih =>
    have e : (boundary (j+1)).comp (boundary (V := V) (j+2)) = 0 := by
      apply ext_single_one
      intro v
      let u : Word (j+2) V := v ∘ Fin.succ
      have h : v = prepend (v 0) u := by
        funext i
        exact Fin.cases rfl (fun _ => rfl) i
      change boundary (j+1) (boundary (j+2) (Finsupp.single v 1)) = 0
      rw [h,← cone_single,boundary_cone,map_sub,boundary_cone,ih,map_zero,sub_zero,sub_self]
    exact DFunLike.congr_fun e c

end
end WordPrism

end

section

namespace WordPrism
open scoped BigOperators
noncomputable section
variable {V W : Type*}

def level (r : Fin 2) (v : V) := (v,r)
def both (f : V → W) (v : V × Fin 2) := (f v.1,v.2)

def ends (j : ℕ) : Words j V →ₗ[ℚ] Words j (V × Fin 2) :=
  mapVertices (level 0) j - mapVertices (level 1) j

theorem ends_single {j : ℕ} (v : Word j V) :
    ends j (Finsupp.single v 1) = Finsupp.single (level 0 ∘ v) 1 -
      Finsupp.single (level 1 ∘ v) 1 := by
  rw [ends,LinearMap.sub_apply,mapVertices_single,mapVertices_single]

theorem ends_boundary (j : ℕ) (c : Words (j+1) V) :
    boundary j (ends (j+1) c) = ends j (boundary j c) := by
  rw [ends,ends,LinearMap.sub_apply,LinearMap.sub_apply,map_sub,map_boundary,map_boundary]

def bridge : (j : ℕ) → Words j V →ₗ[ℚ] Words (j+1) (V × Fin 2)
  | 0 => Finsupp.linearCombination ℚ fun v => cone (level 0 (v 0)) 0 (ends 0 (Finsupp.single v 1))
  | j+1 => Finsupp.linearCombination ℚ fun v =>
      cone (level 0 (v 0)) (j+1) (ends (j+1) (Finsupp.single v 1) -
        bridge j (boundary j (Finsupp.single v 1)))

lemma base_unit (v : Word 0 V) : bridge 0 (Finsupp.single v 1) =
    cone (level 0 (v 0)) 0 (ends 0 (Finsupp.single v 1)) := by
  rw [bridge,Finsupp.linearCombination_single,one_smul]

lemma step_unit {j : ℕ} (v : Word (j+1) V) : bridge (j+1) (Finsupp.single v 1) =
    cone (level 0 (v 0)) (j+1) (ends (j+1) (Finsupp.single v 1) -
      bridge j (boundary j (Finsupp.single v 1))) := by
  rw [bridge,Finsupp.linearCombination_single,one_smul]

theorem base_bridge (c : Words 0 V) : boundary 0 (bridge 0 c) = ends 0 c := by
  have h : (boundary 0).comp (bridge (V := V) 0) = ends 0 := by
    apply ext_single_one
    intro v
    rw [LinearMap.comp_apply,base_unit,boundary_cone_zero,ends_single,
      map_sub,augmentation_single,augmentation_single,sub_self,Finsupp.single_zero,sub_zero]
  exact DFunLike.congr_fun h c

theorem step_bridge (j : ℕ) (c : Words (j+1) V) :
    boundary (j+1) (bridge (j+1) c) = ends (j+1) c - bridge j (boundary j c) := by
  suffices eq : (boundary (j+1)).comp (bridge (V := V) (j+1)) =
      ends (j+1) - (bridge j).comp (boundary j) from DFunLike.congr_fun eq c
  apply ext_single_one
  intro v
  have closed : boundary j (ends (j+1) (Finsupp.single v 1) -
      bridge j (boundary j (Finsupp.single v 1))) = 0 := by
    rw [map_sub,ends_boundary]
    cases j with
    | zero => rw [base_bridge,sub_self]
    | succ j => rw [step_bridge j,boundary_boundary,map_zero,sub_zero,sub_self]
  rw [LinearMap.comp_apply,step_unit,boundary_cone,closed,map_zero,sub_zero]
  rfl

theorem bridge_natural (f : V → W) (j : ℕ) (c : Words j V) :
    mapVertices (both f) (j+1) (bridge j c) = bridge j (mapVertices f j c) := by
  have e (j : ℕ) : (mapVertices (both f) (j+1)).comp (bridge j) =
      (bridge j).comp (mapVertices f j) := by
    induction j with
    | zero =>
      apply ext_single_one
      intro v
      simp only [LinearMap.comp_apply,base_unit,map_cone,mapVertices_single,ends_single,map_sub]
      rfl
    | succ j ih =>
      apply ext_single_one
      intro v
      simp only [LinearMap.comp_apply,step_unit,map_cone,mapVertices_single,ends_single,map_sub]
      have prev := DFunLike.congr_fun ih (boundary j (Finsupp.single v 1))
      change mapVertices (both f) (j+1) (bridge j _) = bridge j _ at prev
      rw [prev,map_boundary,mapVertices_single]
      rfl
  exact DFunLike.congr_fun (e j) c

end
end WordPrism

end

section

namespace WordPrism
open scoped BigOperators
noncomputable section
open OMA.S_wp_hodge_conjecture hiding boundary

variable {V W E : Type} [TopologicalSpace E]

abbrev edge (j : ℕ) {E : Type} [TopologicalSpace E] :
    Chain (j+1) E →ₗ[ℚ] Chain j E := OMA.S_wp_hodge_conjecture.boundary j

lemma agree {A B : Type} [AddCommGroup B] [Module ℚ B]
    (f g : (A →₀ ℚ) →ₗ[ℚ] B) (c : A →₀ ℚ)
    (h : ∀ a, c a ≠ 0 → f (Finsupp.single a 1) = g (Finsupp.single a 1)) :
    f c = g c := by
  have e : c = ∑ a ∈ c.support, c a • Finsupp.single a (1:ℚ) := by
    simp only [Finsupp.smul_single,smul_eq_mul,mul_one]
    exact (Finsupp.sum_single c).symm
  rw [e,map_sum,map_sum]
  exact Finset.sum_congr rfl fun a ha => by rw [map_smul,map_smul,h a (Finsupp.mem_support_iff.mp ha)]

lemma carry {A B : Type} (f : (A →₀ ℚ) →ₗ[ℚ] (B →₀ ℚ)) (c : A →₀ ℚ) (P : B → Prop)
    (h : ∀ a, c a ≠ 0 → ∀ b, (f (Finsupp.single a 1)) b ≠ 0 → P b) :
    ∀ b, f c b ≠ 0 → P b := by
  let S := Finsupp.supported ℚ ℚ {b | P b}
  have sub : f c ∈ S := by
    have e : c = ∑ a ∈ c.support, c a • Finsupp.single a (1:ℚ) := by
      simp only [Finsupp.smul_single,smul_eq_mul,mul_one]
      exact (Finsupp.sum_single c).symm
    rw [e,map_sum]
    apply S.sum_mem
    intro a ha
    rw [map_smul]
    apply S.smul_mem
    apply (Finsupp.mem_supported ℚ _).mpr
    exact fun b hb => h a (Finsupp.mem_support_iff.mp ha) b (Finsupp.mem_support_iff.mp hb)
  exact fun b hb => (Finsupp.mem_supported ℚ _).mp sub (Finsupp.mem_support_iff.mpr hb)

lemma on_single {B : Type} (P : B → Prop) (b : B) (h : P b) (q : ℚ) :
    ∀ z, (Finsupp.single b q) z ≠ 0 → P z := by
  intro z nz
  by_cases e : b = z
  · exact e ▸ h
  · exact (nz (Finsupp.single_eq_of_ne (Ne.symm e))).elim

theorem edge_unit {j : ℕ} (s : Simplex (j+1) E) :
    edge j (Finsupp.single s 1) =
      ∑ i : Fin (j+2), (-1 : ℤ)^i.val • Finsupp.single (simplexFace s i) (1 : ℚ) := by
  unfold edge OMA.S_wp_hodge_conjecture.boundary
  rw [Finsupp.linearCombination_single, one_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finsupp.smul_single, zsmul_eq_mul]
  simp

def readWords (f : (j : ℕ) → Word j V → Simplex j E) (j : ℕ) :
    Words j V →ₗ[ℚ] Chain j E := Finsupp.lmapDomain ℚ ℚ (f j)

lemma read_unit (f : (j : ℕ) → Word j V → Simplex j E) {j : ℕ} (v : Word j V) :
    readWords f j (Finsupp.single v 1) = Finsupp.single (f j v) 1 :=
  Finsupp.mapDomain_single

lemma read_edge (f : (j : ℕ) → Word j V → Simplex j E)
    (hf : ∀ j (v : Word (j+1) V) i, simplexFace (f (j+1) v) i = f j (drop v i))
    (j : ℕ) (c : Words (j+1) V) :
    edge j (readWords f (j+1) c) = readWords f j (boundary j c) := by
  apply agree ((edge j).comp (readWords f (j+1))) ((readWords f j).comp (boundary j)) c
  intro v _
  rw [LinearMap.comp_apply,LinearMap.comp_apply,read_unit,edge_unit,boundary_single,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul,read_unit,hf]

def precompose {n : ℕ} (s : Simplex n E) (j : ℕ)
    (v : Word j (Fin (n+1))) : Simplex j E :=
  s.comp ⟨_root_.stdSimplex.map v, _root_.stdSimplex.continuous_map v⟩

lemma precompose_face {n : ℕ} (s : Simplex n E) (j : ℕ)
    (v : Word (j+1) (Fin (n+1))) (i : Fin (j+2)) :
    simplexFace (precompose s (j+1) v) i = precompose s j (drop v i) := by
  apply ContinuousMap.ext
  intro x
  exact congrArg s (_root_.stdSimplex.map_comp_apply _ _ x)

lemma read_id {n : ℕ} (s : Simplex n E) :
    readWords (precompose s) n (Finsupp.single id 1) = Finsupp.single s 1 := by
  rw [read_unit]
  have e : precompose s n id = s := by
    apply ContinuousMap.ext
    intro x
    exact congrArg s (_root_.stdSimplex.map_id_apply x)
  rw [e]

lemma edge_square (j : ℕ) (c : Chain (j+2) E) : edge j (edge (j+1) c) = 0 := by
  apply agree ((edge j).comp (edge (j+1))) 0 c
  intro s _
  rw [LinearMap.comp_apply,← read_id s,read_edge _ (precompose_face s),
    read_edge _ (precompose_face s),boundary_boundary,map_zero]
  rfl

lemma edge_cycle (j : ℕ) (c : Chain (j+1) E) : IsCycle (edge j c) := by
  cases j with
  | zero => trivial
  | succ j => exact edge_square _ _

end
end WordPrism

end

section

namespace SmallChainsProof

namespace W863SupportClasses

open OMA.S_wp_hodge_conjecture

variable {E : Type*} [TopologicalSpace E]

/-- Rational chains whose nonzero simplices have image in the specified set. -/
noncomputable def supportedChains (j : ℕ) (X : Set E) : Submodule ℚ (Chain j E) :=
  Finsupp.supported ℚ ℚ {s : Simplex j E | ∀ t, s t ∈ X}

theorem mem_supportedChains {j : ℕ} (X : Set E) (c : Chain j E) :
    c ∈ supportedChains j X ↔ ChainIn X c := by
  change ((↑c.support : Set (Simplex j E)) ⊆ {s | ∀ t, s t ∈ X}) ↔ _
  constructor
  · intro h s hs
    exact h (Finsupp.mem_support_iff.mpr hs)
  · intro h s hs
    exact h s (Finsupp.mem_support_iff.mp hs)

end W863SupportClasses

namespace W863SubdivisionMesh

open Set Metric
open scoped BigOperators

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def mean (v : ι → E) (S : Finset ι) : E :=
  (S.card : ℝ)⁻¹ • ∑ i ∈ S, v i

theorem mean_mem_convex (v : ι → E) (S : Finset ι) (hS : S.Nonempty)
    {C : Set E} (hc : Convex ℝ C) (hv : ∀ i ∈ S, v i ∈ C) : mean v S ∈ C := by
  have pos : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have total : 0 < ∑ _i ∈ S, (1 : ℝ) := by simpa using pos
  have mem : S.centerMass (fun _ => (1 : ℝ)) v ∈ C :=
    hc.centerMass_mem (fun _ _ => zero_le_one) total hv
  simpa [mean, Finset.centerMass] using mem

theorem card_smul_centered (v : ι → E) (S : Finset ι) (hS : S.Nonempty) (x : E) :
    (S.card : ℝ) • (mean v S - x) = ∑ i ∈ S, (v i - x) := by
  have pos : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  rw [smul_sub, mean, smul_smul, mul_inv_cancel₀ pos.ne', one_smul,
    Finset.sum_sub_distrib, Finset.sum_const, Nat.cast_smul_eq_nsmul]

/-- Exact size-dependent diameter bound. The centered sum on S cancels
identically, leaving at most one contribution of size D for each vertex of
T outside S. -/
theorem nested_ratio [DecidableEq ι] (v : ι → E) {S T : Finset ι}
    (hS : S.Nonempty) (sub : S ⊆ T) {D : ℝ}
    (diam : ∀ i ∈ T, ∀ j ∈ T, dist (v i) (v j) ≤ D) :
    dist (mean v T) (mean v S) ≤ ((T \ S).card : ℝ) / T.card * D := by
  have hT : T.Nonempty := hS.mono sub
  have pos : (0 : ℝ) < T.card := by exact_mod_cast hT.card_pos
  have centered : (∑ i ∈ S, (v i - mean v S)) = 0 := by
    rw [← card_smul_centered v S hS, sub_self, smul_zero]
  have keep : (∑ i ∈ T \ S, (v i - mean v S)) = ∑ i ∈ T, (v i - mean v S) := by
    have h : (∑ i ∈ T \ S, (v i - mean v S)) + (∑ i ∈ S, (v i - mean v S)) =
        ∑ i ∈ T, (v i - mean v S) := Finset.sum_sdiff sub
    simpa only [centered, add_zero] using h
  have near (i : ι) (hi : i ∈ T) : ‖v i - mean v S‖ ≤ D := by
    have inside : mean v S ∈ closedBall (v i) D :=
      mean_mem_convex v S hS (convex_closedBall _ _) fun j hj => diam j (sub hj) i hi
    rw [mem_closedBall, dist_comm, dist_eq_norm] at inside
    exact inside
  have bound : (T.card : ℝ) * dist (mean v T) (mean v S) ≤ ((T \ S).card : ℝ) * D := calc
    _ = ‖(T.card : ℝ) • (mean v T - mean v S)‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg pos.le, dist_eq_norm]
    _ = ‖∑ i ∈ T \ S, (v i - mean v S)‖ := by rw [card_smul_centered v T hT, keep]
    _ ≤ ∑ i ∈ T \ S, ‖v i - mean v S‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ T \ S, D := Finset.sum_le_sum fun i hi => near i (Finset.mem_sdiff.mp hi).1
    _ = _ := by simp
  calc
    _ ≤ (((T \ S).card : ℝ) * D) / T.card :=
      (le_div_iff₀ pos).mpr (by simpa only [mul_comm (dist (mean v T) (mean v S))] using bound)
    _ = _ := by ring

/-- The standard mesh contraction m/(m+1); it also covers m=0 and S=T. -/
theorem nested [DecidableEq ι] (v : ι → E) {S T : Finset ι} (hS : S.Nonempty)
    (sub : S ⊆ T) {m : ℕ} (size : T.card ≤ m+1) {D : ℝ} (hD : 0 ≤ D)
    (diam : ∀ i ∈ T, ∀ j ∈ T, dist (v i) (v j) ≤ D) :
    dist (mean v T) (mean v S) ≤ ((m : ℝ) / (m+1)) * D := by
  have tp : (0 : ℝ) < T.card := by exact_mod_cast (hS.mono sub).card_pos
  have sn : 1 ≤ S.card := hS.card_pos
  have sp : (1 : ℝ) ≤ S.card := by exact_mod_cast sn
  have cap : (T.card : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast size
  have nonneg : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
  have below : (T.card : ℝ) ≤ (S.card : ℝ) * ((m : ℝ) + 1) :=
    cap.trans (le_mul_of_one_le_left nonneg sp)
  have count : ((T \ S).card : ℝ) + S.card = T.card := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card sub
  have frac : ((T \ S).card : ℝ) / T.card ≤ (m : ℝ) / (m+1) := by
    apply (div_le_div_iff₀ tp (by positivity)).mpr
    rw [show ((T \ S).card : ℝ) = (T.card : ℝ) - S.card by linarith only [count]]
    nlinarith only [below]
  exact (nested_ratio v hS sub diam).trans (mul_le_mul_of_nonneg_right frac hD)

/-- Every pair of points in the convex hull inherits the vertex diameter bound. -/
theorem hull_diameter (v : ι → E) (S : Finset ι) {D : ℝ}
    (diam : ∀ i ∈ S, ∀ j ∈ S, dist (v i) (v j) ≤ D) {x y : E}
    (hx : x ∈ convexHull ℝ (v '' (S : Set ι))) (hy : y ∈ convexHull ℝ (v '' (S : Set ι))) :
    dist x y ≤ D := by
  have first (i : ι) (hi : i ∈ S) : y ∈ closedBall (v i) D := by
    apply convexHull_min _ (convex_closedBall _ _) hy
    rintro _ ⟨j, hj, rfl⟩
    exact diam j hj i hi
  apply convexHull_min (t := closedBall y D) _ (convex_closedBall _ _) hx
  rintro _ ⟨i, hi, rfl⟩
  simpa only [mem_closedBall, dist_comm (v i) y] using first i hi

end W863SubdivisionMesh

-- W863AffineWords
/- Affine words in the literal barycentric domains of registered singular
simplices. Both source and target reindexing of a word commute with evaluation. -/
namespace W863AffineWords

open OMA.S_wp_hodge_conjecture
open scoped BigOperators

noncomputable def mix {j n : ℕ} (v : Fin (j+1) → BarySimplex n) (u : BarySimplex j) :
    BarySimplex n := by
  let y := ∑ a, u.val a • (v a).val
  have at_i (i : Fin (n+1)) : y i = ∑ a, u.val a * (v a).val i := by
    simp only [y, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine ⟨y, fun i => ?_, ?_⟩
  · rw [at_i]
    exact Finset.sum_nonneg fun a _ => mul_nonneg (u.property.1 a) ((v a).property.1 i)
  · calc
      _ = ∑ i, ∑ a, u.val a * (v a).val i := Finset.sum_congr rfl fun i _ => at_i i
      _ = ∑ a, ∑ i, u.val a * (v a).val i := Finset.sum_comm
      _ = ∑ a, u.val a := Finset.sum_congr rfl fun a _ => by
        rw [← Finset.mul_sum, (v a).property.2, mul_one]
      _ = 1 := u.property.2

theorem mix_val_apply {j n : ℕ} (v : Fin (j+1) → BarySimplex n) (u : BarySimplex j)
    (i : Fin (n+1)) : (mix v u).val i = ∑ a, u.val a * (v a).val i := by
  change (∑ a, u.val a • (v a).val) i = _
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

theorem continuous_mix {j n : ℕ} (v : Fin (j+1) → BarySimplex n) : Continuous (mix v) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  change Continuous (fun u : BarySimplex j => (mix v u).val i)
  simp only [mix_val_apply]
  exact continuous_finsetSum (Finset.univ : Finset (Fin (j+1))) fun a _ =>
    ((continuous_apply a).comp continuous_subtype_val).mul continuous_const

/-- Reindexing the source replaces the vertex list by its precomposition. -/
theorem mix_pre {j l n : ℕ} (v : Fin (l+1) → BarySimplex n)
    (f : Fin (j+1) → Fin (l+1)) (u : BarySimplex j) :
    mix v (_root_.stdSimplex.map f u) = mix (v ∘ f) u := by
  classical
  apply Subtype.ext
  funext i
  rw [mix_val_apply, mix_val_apply]
  change (∑ b, FunOnFinite.linearMap ℝ ℝ f u.val b * (v b).val i) =
    ∑ a, u.val a * (v (f a)).val i
  simp only [FunOnFinite.linearMap_apply_apply, Finset.sum_mul]
  calc
    _ = ∑ b, ∑ a ∈ Finset.univ.filter (fun a => f a = b), u.val a * (v (f a)).val i := by
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a ha => ?_
      rw [(Finset.mem_filter.mp ha).2]
    _ = _ := Finset.sum_fiberwise Finset.univ f _

/-- Reindexing target coordinates is a linear operation on the ambient
vectors; it therefore acts separately on every word vertex. -/
theorem mix_post {j n p : ℕ} (f : Fin (n+1) → Fin (p+1)) (v : Fin (j+1) → BarySimplex n)
    (u : BarySimplex j) :
    _root_.stdSimplex.map f (mix v u) = mix (fun i => _root_.stdSimplex.map f (v i)) u := by
  apply Subtype.ext
  change FunOnFinite.linearMap ℝ ℝ f (∑ a, u.val a • (v a).val) =
    ∑ a, u.val a • FunOnFinite.linearMap ℝ ℝ f (v a).val
  rw [map_sum]
  exact Finset.sum_congr rfl fun a _ => map_smul _ _ _

theorem mix_vertices {j : ℕ} (u : BarySimplex j) :
    mix (fun i => _root_.stdSimplex.vertex (S := ℝ) i) u = u := by
  classical
  apply Subtype.ext
  funext i
  rw [mix_val_apply]
  change (∑ a, u.val a * (Pi.single a 1 : Fin (j+1) → ℝ) i) = u.val i
  simp [Pi.single_apply, mul_ite]

noncomputable def mean {j n : ℕ} (v : Fin (j+1) → BarySimplex n) : BarySimplex n :=
  mix v _root_.stdSimplex.barycenter

theorem map_mean {j n p : ℕ} (f : Fin (n+1) → Fin (p+1)) (v : Fin (j+1) → BarySimplex n) :
    _root_.stdSimplex.map f (mean v) = mean (fun i => _root_.stdSimplex.map f (v i)) :=
  mix_post f v _

variable {E : Type*} [TopologicalSpace E]

noncomputable def evaluate {j n : ℕ} (s : Simplex n E) (v : Fin (j+1) → BarySimplex n) :
    Simplex j E :=
  s.comp ⟨mix v, continuous_mix v⟩

theorem evaluate_face {j n : ℕ} (s : Simplex n E) (v : Fin (j+2) → BarySimplex n)
    (i : Fin (j+2)) :
    simplexFace (evaluate s v) i = evaluate s (v ∘ i.succAbove) :=
  ContinuousMap.ext fun u => congrArg s (mix_pre v i.succAbove u)

theorem evaluate_under_face {j n : ℕ} (s : Simplex (n+1) E) (v : Fin (j+1) → BarySimplex n)
    (i : Fin (n+2)) :
    evaluate (simplexFace s i) v = evaluate s (fun a => _root_.stdSimplex.map i.succAbove (v a)) :=
  ContinuousMap.ext fun u => congrArg s (mix_post i.succAbove v u)

noncomputable def realize {n : ℕ} (s : Simplex n E) (j : ℕ) :
    ((Fin (j+1) → BarySimplex n) →₀ ℚ) →ₗ[ℚ] Chain j E :=
  Finsupp.lmapDomain ℚ ℚ (evaluate s)

theorem realize_single {j n : ℕ} (s : Simplex n E) (v : Fin (j+1) → BarySimplex n) (a : ℚ) :
    realize s j (Finsupp.single v a) = Finsupp.single (evaluate s v) a :=
  Finsupp.mapDomain_single

theorem realize_inside {j n : ℕ} {X : Set E} (s : Simplex n E) (inside : ∀ u, s u ∈ X)
    (c : (Fin (j+1) → BarySimplex n) →₀ ℚ) : ChainIn X (realize s j c) := by
  classical
  intro t ht u
  obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp
    (Finsupp.mapDomain_support (f := evaluate s) (s := c) (Finsupp.mem_support_iff.mpr ht))
  exact inside (mix v u)

end W863AffineWords

-- W863SubdivisionCenters
/- Barycenters of indexed faces of a word in the barycentric domain.
Full-word centers are the literal affine-word averages used in realization. -/

namespace W863SubdivisionCenters

open OMA.S_wp_hodge_conjecture
open scoped BigOperators

noncomputable def faceCenter {j p : ℕ} (v : Fin (j+1) → BarySimplex p)
    (S : Finset (Fin (j+1))) (hS : S.Nonempty) : BarySimplex p :=
  ⟨W863SubdivisionMesh.mean (fun i => (v i).val) S,
    W863SubdivisionMesh.mean_mem_convex _ S hS
      (convex_stdSimplex ℝ (Fin (p+1))) fun i _ => (v i).property⟩

/-- This spelling is definitionally the center used by the affine evaluation
map, including when a word repeats some vertices. -/
noncomputable def center {p : ℕ} (j : ℕ) (v : Fin (j+1) → BarySimplex p) : BarySimplex p :=
  W863AffineWords.mean v

theorem center_map {j p q : ℕ} (f : Fin (p+1) → Fin (q+1)) (v : Fin (j+1) → BarySimplex p) :
    _root_.stdSimplex.map f (center j v) = center j (fun i => _root_.stdSimplex.map f (v i)) :=
  W863AffineWords.map_mean f v

theorem center_eq_full {j p : ℕ} (v : Fin (j+1) → BarySimplex p) :
    center j v = faceCenter v Finset.univ Finset.univ_nonempty := by
  apply Subtype.ext
  funext k
  change (W863AffineWords.mix v _root_.stdSimplex.barycenter).val k =
    (W863SubdivisionMesh.mean (fun i => (v i).val) Finset.univ) k
  rw [W863AffineWords.mix_val_apply]
  simp only [_root_.stdSimplex.barycenter_apply, W863SubdivisionMesh.mean, Finset.card_univ,
    Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum]

theorem faceCenter_singleton {j p : ℕ} (v : Fin (j+1) → BarySimplex p) (i : Fin (j+1)) :
    faceCenter v {i} (Finset.singleton_nonempty i) = v i := by
  apply Subtype.ext
  change W863SubdivisionMesh.mean (fun a => (v a).val) {i} = (v i).val
  simp [W863SubdivisionMesh.mean]

theorem faceCenter_image {a b p : ℕ} (v : Fin (b+1) → BarySimplex p)
    (f : Fin (a+1) ↪ Fin (b+1)) (S : Finset (Fin (a+1))) (hS : S.Nonempty) :
    faceCenter (fun i => v (f i)) S hS = faceCenter v (S.image f) (hS.image f) := by
  apply Subtype.ext
  change W863SubdivisionMesh.mean (fun i => (v (f i)).val) S =
    W863SubdivisionMesh.mean (fun i => (v i).val) (S.image f)
  simp only [W863SubdivisionMesh.mean, Finset.card_image_of_injective _ f.injective,
    Finset.sum_image (fun _ _ _ _ h => f.injective h)]

theorem nested_distance {j p : ℕ} (v : Fin (j+1) → BarySimplex p)
    {S T : Finset (Fin (j+1))} (hS : S.Nonempty) (sub : S ⊆ T) {D : ℝ} (hD : 0 ≤ D)
    (diam : ∀ a ∈ T, ∀ b ∈ T, dist (v a) (v b) ≤ D) :
    dist (faceCenter v T (hS.mono sub)) (faceCenter v S hS) ≤ (j : ℝ) / (j+1) * D := by
  exact W863SubdivisionMesh.nested (fun i => (v i).val) hS sub
    (by simpa using Finset.card_le_univ T) hD diam

end W863SubdivisionCenters

-- W863SubdivisionFlags
/- An affine word in the barycentric subdivision consists of centers of a flag
of nonempty faces of the original indexed word. The flag may be constructed
one coning step at a time. -/

namespace W863SubdivisionFlags

open OMA.S_wp_hodge_conjecture W863SubdivisionCenters
open Filter Set
open scoped Topology

/-- Comparability by inclusion suffices; no independent ordering convention for
the prism or alternating boundary is imposed. -/
def Flag {j p : ℕ} (v w : Fin (j+1) → BarySimplex p) : Prop :=
  ∃ (F : Fin (j+1) → Finset (Fin (j+1))) (hn : ∀ i, (F i).Nonempty),
    (∀ i k, F i ⊆ F k ∨ F k ⊆ F i) ∧ ∀ i, w i = faceCenter v (F i) (hn i)

theorem zero {p : ℕ} (v : Fin 1 → BarySimplex p) : Flag v v := by
  refine ⟨fun i => {i}, fun i => Finset.singleton_nonempty i, ?_, ?_⟩
  · intro i k
    obtain rfl : i = k := Fin.ext (by
      have hi := i.isLt
      have hk := k.isLt
      omega)
    exact Or.inl (fun _ h => h)
  · intro i
    exact (faceCenter_singleton v i).symm

/-- Deleting position i embeds every face of the child as an indexed face of
the parent. The last vertex added by coning is the center of all positions. -/
theorem cons {j p : ℕ} (v : Fin (j+2) → BarySimplex p) (i : Fin (j+2))
    (w : Fin (j+1) → BarySimplex p) (flag : Flag (fun k => v (i.succAbove k)) w) :
    Flag v (Fin.cons (center (j+1) v) w) := by
  obtain ⟨F, hn, cmp, eqn⟩ := flag
  let e : Fin (j+1) ↪ Fin (j+2) := ⟨i.succAbove, fun _ _ h => Fin.succAbove_right_inj.mp h⟩
  let G : Fin (j+2) → Finset (Fin (j+2)) := Fin.cons Finset.univ (fun a => (F a).image e)
  have ng (k : Fin (j+2)) : (G k).Nonempty :=
    Fin.cases Finset.univ_nonempty (fun a => (hn a).image e) k
  refine ⟨G, ng, ?_, ?_⟩
  · intro a b
    refine Fin.cases ?_ (fun a' => ?_) a
    · exact Or.inr (Finset.subset_univ _)
    · refine Fin.cases ?_ (fun b' => ?_) b
      · exact Or.inl (Finset.subset_univ _)
      · change (F a').image e ⊆ (F b').image e ∨ (F b').image e ⊆ (F a').image e
        exact (cmp a' b').imp (fun h => Finset.image_mono e h) (fun h => Finset.image_mono e h)
  · intro a
    refine Fin.cases ?_ (fun b => ?_) a
    · exact center_eq_full v
    · exact (eqn b).trans (faceCenter_image v e _ (hn b))

theorem mesh {j p : ℕ} {v w : Fin (j+1) → BarySimplex p} (flag : Flag v w)
    {D : ℝ} (hD : 0 ≤ D) (diam : ∀ a b, dist (v a) (v b) ≤ D) :
    ∀ a b, dist (w a) (w b) ≤ ((j : ℝ) / (j+1)) * D := by
  obtain ⟨F, hn, comparable, eqn⟩ := flag
  intro a b
  rw [eqn a, eqn b]
  rcases comparable a b with ab | ba
  · rw [dist_comm]
    exact nested_distance v (hn a) ab hD (fun i _ k _ => diam i k)
  · exact nested_distance v (hn b) ba hD (fun i _ k _ => diam i k)

/-- The common quantitative bound goes to zero at every fixed dimension,
including the zero-dimensional case. -/
theorem eventually_small (j : ℕ) (D : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ N ≥ K, ((j : ℝ) / (j+1))^N * D < ε := by
  have nonneg : (0 : ℝ) ≤ (j : ℝ) / (j+1) := by positivity
  have below : (j : ℝ) / (j+1) < 1 := by
    apply (div_lt_iff₀ (by positivity)).mpr
    linarith
  have tend : Tendsto (fun N : ℕ => ((j : ℝ) / (j+1))^N * D) atTop (𝓝 ((0 : ℝ)*D)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one nonneg below).mul tendsto_const_nhds
  rw [zero_mul] at tend
  exact Filter.eventually_atTop.mp (tend.eventually (Iio_mem_nhds hε))

end W863SubdivisionFlags

-- W863WordSubdivision
/- Rational chains on ordered lists of vertices, with deletion boundary and prefix cone. -/

namespace W863WordSubdivision

export WordPrism (Word Words drop prepend drop_zero drop_succ mapVertices mapVertices_single cone cone_single ext_single_one boundary boundary_single augmentation augmentation_single augmentation_boundary boundary_cone_zero boundary_cone map_cone map_boundary boundary_boundary)
end W863WordSubdivision

-- W863SubdivisionOperator
/- Subdivide a positive-dimensional word by coning its subdivided oriented boundary
at its center. Centers need no symmetry for the boundary identity. Vertex maps
that carry the chosen centers to centers commute with the resulting operator. -/

namespace W863WordSubdivision

open scoped BigOperators

abbrev Centers (V : Type*) := (j : ℕ) → Word j V → V

noncomputable def subdivide {V : Type*} (center : Centers V) :
    (j : ℕ) → Words j V →ₗ[ℚ] Words j V
  | 0 => LinearMap.id
  | j + 1 => Finsupp.linearCombination ℚ (fun v : Word (j + 1) V =>
      cone (center (j + 1) v) j (subdivide center j (boundary j (Finsupp.single v 1))))

theorem subdivide_zero {V : Type*} (center : Centers V) (c : Words 0 V) :
    subdivide center 0 c = c := rfl

theorem subdivide_single_succ {V : Type*} (center : Centers V) {j : ℕ}
    (v : Word (j + 1) V) :
    subdivide center (j + 1) (Finsupp.single v 1) =
      cone (center (j + 1) v) j (subdivide center j (boundary j (Finsupp.single v 1))) := by
  rw [subdivide, Finsupp.linearCombination_single, one_smul]

theorem boundary_subdivide {V : Type*} (center : Centers V) (j : ℕ) (c : Words (j + 1) V) :
    boundary j (subdivide center (j + 1) c) = subdivide center j (boundary j c) := by
  induction j with
  | zero =>
    have h : (boundary 0).comp (subdivide center 1) = (subdivide center 0).comp (boundary 0) := by
      apply ext_single_one
      intro v
      change boundary 0 (subdivide center 1 (Finsupp.single v 1)) =
        subdivide center 0 (boundary 0 (Finsupp.single v 1))
      rw [subdivide_single_succ]
      simp only [subdivide_zero, boundary_cone_zero, augmentation_boundary, Finsupp.single_zero,
        sub_zero]
    exact DFunLike.congr_fun h c
  | succ j ih =>
    have h : (boundary (j+1)).comp (subdivide center (j+2)) =
        (subdivide center (j+1)).comp (boundary (j+1)) := by
      apply ext_single_one
      intro v
      change boundary (j+1) (subdivide center (j+2) (Finsupp.single v 1)) =
        subdivide center (j+1) (boundary (j+1) (Finsupp.single v 1))
      rw [subdivide_single_succ, boundary_cone, ih, boundary_boundary, map_zero, map_zero,
        sub_zero]
    exact DFunLike.congr_fun h c

theorem map_subdivide {V W : Type*} (f : V → W) (centerV : Centers V) (centerW : Centers W)
    (hcenter : ∀ j (v : Word j V), f (centerV j v) = centerW j (f ∘ v))
    (j : ℕ) (c : Words j V) :
    mapVertices f j (subdivide centerV j c) = subdivide centerW j (mapVertices f j c) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h : (mapVertices f (j+1)).comp (subdivide centerV (j+1)) =
        (subdivide centerW (j+1)).comp (mapVertices f (j+1)) := by
      apply ext_single_one
      intro v
      change mapVertices f (j+1) (subdivide centerV (j+1) (Finsupp.single v 1)) =
        subdivide centerW (j+1) (mapVertices f (j+1) (Finsupp.single v 1))
      rw [subdivide_single_succ, map_cone, ih, map_boundary]
      simp only [mapVertices_single, subdivide_single_succ, hcenter]
    exact DFunLike.congr_fun h c

private theorem cone_support {V : Type*} (a : V) {j : ℕ} (c : Words j V) (t : Word (j+1) V)
    (ht : t ∈ (cone a j c).support) : ∃ w ∈ c.support, t = prepend a w := by
  classical
  let f : Word j V ↪ Word (j+1) V := ⟨prepend a, fun v w eq => by
    simpa only [drop_zero] using congrArg (fun s => drop s 0) eq⟩
  change t ∈ (Finsupp.mapDomain f c).support at ht
  rw [Finsupp.support_mapDomain_embedding] at ht
  obtain ⟨w, hw, heq⟩ := Finset.mem_map.mp ht
  exact ⟨w, hw, heq.symm⟩

/-- Every surviving top word is the full-word center followed by a word from
one of the subdivided facets. Cancellations can only remove possibilities. -/
theorem mem_subdivide_single_succ {V : Type*} (center : Centers V) {j : ℕ}
    (v : Word (j+1) V) (t : Word (j+1) V)
    (ht : t ∈ (subdivide center (j+1) (Finsupp.single v 1)).support) :
    ∃ i : Fin (j+2), ∃ w ∈ (subdivide center j (Finsupp.single (drop v i) 1)).support,
      t = prepend (center (j+1) v) w := by
  classical
  rw [subdivide_single_succ] at ht
  obtain ⟨w, hw, rfl⟩ := cone_support _ _ _ ht
  rw [boundary_single, map_sum] at hw
  obtain ⟨i, _, hi⟩ := Finsupp.mem_support_finsetSum w hw
  refine ⟨i, w, ?_, rfl⟩
  rw [map_zsmul, Finsupp.mem_support_iff] at hi
  apply Finsupp.mem_support_iff.mpr
  intro hz
  exact hi (by rw [Finsupp.smul_apply, hz, smul_zero])

end W863WordSubdivision

-- W863WordMesh
/- Certified mesh of the surviving words of the signed, iterated subdivision
operator. Support is read after rational coefficients of identical words have
been combined. -/

namespace W863WordMesh

open OMA.S_wp_hodge_conjecture W863SubdivisionCenters W863SubdivisionFlags
open W863WordSubdivision
open scoped Function BigOperators

theorem surviving_flag {p j : ℕ} (v w : Word j (BarySimplex p))
    (hw : w ∈ (subdivide center j (Finsupp.single v 1)).support) : Flag v w := by
  classical
  induction j with
  | zero =>
    have e : w = v := by simpa [subdivide_zero] using hw
    subst w
    exact W863SubdivisionFlags.zero v
  | succ k ih =>
    obtain ⟨i, u, hu, rfl⟩ := mem_subdivide_single_succ center v w hw
    exact W863SubdivisionFlags.cons v i u (ih (drop v i) u hu)

def Diameter {p j : ℕ} (D : ℝ) (w : Word j (BarySimplex p)) : Prop :=
  ∀ a b, dist (w a) (w b) ≤ D

noncomputable def bounded (j p : ℕ) (D : ℝ) : Submodule ℚ (Words j (BarySimplex p)) :=
  Finsupp.supported ℚ ℚ {w | Diameter D w}

theorem mem_bounded {j p : ℕ} (D : ℝ) (c : Words j (BarySimplex p)) :
    c ∈ bounded j p D ↔ ∀ w ∈ c.support, Diameter D w := by
  change ((↑c.support : Set (Word j (BarySimplex p))) ⊆ {w | Diameter D w}) ↔ _
  exact ⟨fun h _ hw => h hw, fun h w hw => h w hw⟩

theorem one_step {j p : ℕ} (D : ℝ) (hD : 0 ≤ D) :
    bounded j p D ≤ (bounded j p (((j : ℝ) / (j+1)) * D)).comap (subdivide center j) := by
  classical
  rw [bounded, Finsupp.supported_eq_span_single ℚ _, Submodule.span_le]
  rintro _ ⟨v, hv, rfl⟩
  change subdivide center j (Finsupp.single v 1) ∈ bounded j p _
  apply (mem_bounded _ _).mpr
  intro w hw
  exact W863SubdivisionFlags.mesh (surviving_flag v w hw) hD hv

theorem iterated {j p : ℕ} (D : ℝ) (hD : 0 ≤ D) (c : Words j (BarySimplex p))
    (hc : c ∈ bounded j p D) (N : ℕ) :
    ((subdivide center j)^[N]) c ∈ bounded j p (((j : ℝ) / (j+1))^N * D) := by
  induction N with
  | zero => simpa using hc
  | succ N ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
    exact one_step _ (mul_nonneg (pow_nonneg (by positivity) _) hD) ih

theorem mix_mem_hull {p j : ℕ} (w : Word j (BarySimplex p)) (u : BarySimplex j) :
    (W863AffineWords.mix w u).val ∈
      convexHull ℝ ((fun i => (w i).val) '' ((Finset.univ : Finset (Fin (j+1))) : Set _)) := by
  change (∑ i, u.val i • (w i).val) ∈ _
  exact (convex_convexHull ℝ _).sum_mem (fun i _ => u.property.1 i) u.property.2
    (fun i _ => subset_convexHull ℝ _ ⟨i, Finset.mem_univ _, rfl⟩)

theorem mix_diameter {p j : ℕ} (w : Word j (BarySimplex p)) {D : ℝ} (hw : Diameter D w)
    (u v : BarySimplex j) : dist (W863AffineWords.mix w u) (W863AffineWords.mix w v) ≤ D :=
  W863SubdivisionMesh.hull_diameter (fun i => (w i).val) Finset.univ
    (fun a _ b _ => hw a b) (mix_mem_hull w u) (mix_mem_hull w v)

/-- The degree j is fixed and there is a single depth after which all outputs,
including the entire affine image of each surviving word, are small. -/
theorem eventually_small {j p : ℕ} (c : Words j (BarySimplex p)) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ N ≥ K, ∀ w ∈ (((subdivide center j)^[N]) c).support,
      ∀ u v : BarySimplex j, dist (W863AffineWords.mix w u) (W863AffineWords.mix w v) < ε := by
  let D := Metric.diam (Set.univ : Set (BarySimplex p))
  have hD : 0 ≤ D := Metric.diam_nonneg
  have hc : c ∈ bounded j p D := (mem_bounded D c).mpr fun w _ a b =>
    Metric.dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ (w a)) (Set.mem_univ (w b))
  obtain ⟨K, hK⟩ := W863SubdivisionFlags.eventually_small j D hε
  refine ⟨K, fun N hN w hw u v => ?_⟩
  exact (mix_diameter w ((mem_bounded _ _).mp (iterated D hD c hc N) w hw) u v).trans_lt (hK N hN)

end W863WordMesh

-- W863WordRealization
/- Evaluation on a singular simplex transports both the alternating
boundary and any operation natural under affine evaluation of vertex lists. -/
namespace W863WordRealization

open OMA.S_wp_hodge_conjecture W863AffineWords
open W863WordSubdivision hiding boundary
open scoped BigOperators

theorem mix_assoc {a b p : ℕ} (v : Word b (BarySimplex p)) (w : Word a (BarySimplex b))
    (u : BarySimplex a) : mix v (mix w u) = mix (mix v ∘ w) u := by
  apply Subtype.ext
  funext i
  simp only [mix_val_apply, Function.comp_apply, Finset.sum_mul, Finset.mul_sum]
  calc
    _ = ∑ q, ∑ r, u.val r * (w r).val q * (v q).val i := rfl
    _ = ∑ r, ∑ q, u.val r * (w r).val q * (v q).val i := Finset.sum_comm
    _ = _ := by simp only [mul_assoc]

theorem mix_vertex {j n : ℕ} (v : Word j (BarySimplex n)) (a : Fin (j+1)) :
    mix v (_root_.stdSimplex.vertex (S := ℝ) a) = v a := by
  classical
  apply Subtype.ext
  funext i
  rw [mix_val_apply]
  change (∑ b, (Pi.single a 1 : Fin (j+1) → ℝ) b * (v b).val i) = (v a).val i
  simp [Pi.single_apply, ite_mul]

noncomputable def original (j : ℕ) : Words j (BarySimplex j) :=
  Finsupp.single (fun i => _root_.stdSimplex.vertex (S := ℝ) i) 1

theorem map_original {j n : ℕ} (v : Word j (BarySimplex n)) :
    mapVertices (mix v) j (original j) = Finsupp.single v 1 := by
  unfold original
  rw [mapVertices_single]
  exact congrArg (fun w : Word j (BarySimplex n) => Finsupp.single w (1 : ℚ))
    (funext (mix_vertex v))

variable {E : Type*} [TopologicalSpace E]

theorem realize_original {j : ℕ} (s : Simplex j E) :
    realize s j (original j) = Finsupp.single s 1 := by
  unfold original
  rw [realize_single]
  exact congrArg (fun t : Simplex j E => Finsupp.single t (1 : ℚ))
    (ContinuousMap.ext fun u => congrArg s (mix_vertices u))

theorem realize_under {j n p : ℕ} (s : Simplex p E) (v : Word n (BarySimplex p))
    (c : Words j (BarySimplex n)) :
    realize (evaluate s v) j c = realize s j (mapVertices (mix v) j c) := by
  have h : realize (evaluate s v) j = (realize s j).comp (mapVertices (mix v) j) := by
    apply ext_single_one
    intro w
    rw [LinearMap.comp_apply, mapVertices_single, realize_single, realize_single]
    exact congrArg (fun t : Simplex j E => Finsupp.single t (1 : ℚ))
      (ContinuousMap.ext fun u => congrArg s (mix_assoc v w u))
  exact DFunLike.congr_fun h c

private theorem boundary_unit {j : ℕ} (s : Simplex (j+1) E) :
    boundary j (Finsupp.single s 1) =
      ∑ i : Fin (j+2), (-1 : ℤ)^i.val • Finsupp.single (simplexFace s i) (1 : ℚ) := by
  unfold boundary
  rw [Finsupp.linearCombination_single, one_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finsupp.smul_single, zsmul_eq_mul]
  simp

theorem realize_boundary {n : ℕ} (s : Simplex n E) (j : ℕ) (c : Words (j+1) (BarySimplex n)) :
    boundary j (realize s (j+1) c) = realize s j (W863WordSubdivision.boundary j c) := by
  have h : (boundary j).comp (realize s (j+1)) =
      (realize s j).comp (W863WordSubdivision.boundary j) := by
    apply ext_single_one
    intro v
    change boundary j (realize s (j+1) (Finsupp.single v 1)) =
      realize s j (W863WordSubdivision.boundary j (Finsupp.single v 1))
    rw [realize_single, boundary_unit, boundary_single, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_zsmul, realize_single, evaluate_face, W863WordSubdivision.drop]
  exact DFunLike.congr_fun h c

/-- Use the same chain in the model simplex on every singular generator. -/
noncomputable def lift (j l : ℕ) (T : Words l (BarySimplex j)) : Chain j E →ₗ[ℚ] Chain l E :=
  Finsupp.linearCombination ℚ fun s => realize s l T

theorem lift_single (j l : ℕ) (T : Words l (BarySimplex j)) (s : Simplex j E) (q : ℚ) :
    lift j l T (Finsupp.single s q) = q • realize s l T := by
  unfold lift
  rw [Finsupp.linearCombination_single]

theorem lift_realize {j l n : ℕ} (F : (p : ℕ) → Words j (BarySimplex p) →ₗ[ℚ] Words l (BarySimplex p))
    (natural : ∀ (p : ℕ) (v : Word j (BarySimplex p)) (w : Words j (BarySimplex j)),
      mapVertices (mix v) l (F j w) = F p (mapVertices (mix v) j w))
    (s : Simplex n E) (c : Words j (BarySimplex n)) :
    lift j l (F j (original j)) (realize s j c) = realize s l (F n c) := by
  have h : (lift j l (F j (original j))).comp (realize s j) = (realize s l).comp (F n) := by
    apply ext_single_one
    intro v
    simp only [LinearMap.comp_apply, realize_single, lift_single, one_smul]
    rw [realize_under, natural, map_original]
  exact DFunLike.congr_fun h c

/-- Every nonzero output simplex maps into the image of a single nonzero input
simplex. This remains true even when multiple words have the same realization. -/
theorem lift_ranges (j l : ℕ) (T : Words l (BarySimplex j)) (c : Chain j E)
    (t : Simplex l E) (ht : lift j l T c t ≠ 0) :
    ∃ s ∈ c.support, Set.range t ⊆ Set.range s := by
  classical
  let S := {t : Simplex l E | ∃ s ∈ c.support, Set.range t ⊆ Set.range s}
  let V := Finsupp.supported ℚ ℚ S
  have good (s : Simplex j E) (hs : s ∈ c.support) : realize s l T ∈ V := by
    change ↑(realize s l T).support ⊆ S
    intro z hz
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp
      (Finsupp.mapDomain_support (f := evaluate s) (s := T) hz)
    exact ⟨s, hs, by rintro _ ⟨u, rfl⟩; exact ⟨mix v u, rfl⟩⟩
  have total : lift j l T c ∈ V := by
    change (∑ s ∈ c.support, c s • realize s l T) ∈ V
    exact V.sum_mem fun s hs => V.smul_mem _ (good s hs)
  have hsub : ↑(lift j l T c).support ⊆ S := total
  exact hsub (Finsupp.mem_support_iff.mpr ht)

end W863WordRealization

-- W863WordHomotopy
/- A natural chain homotopy from subdivision to the identity on vertex
words. Cone each generator's discrepancy to its first vertex after removing
the correction already constructed on the boundary. -/

namespace W863WordHomotopy

open W863WordSubdivision

variable {V W : Type*}

noncomputable def homotopy (center : (j : ℕ) → Word j V → V) :
    (j : ℕ) → Words j V →ₗ[ℚ] Words (j+1) V
  | 0 => 0
  | j+1 => Finsupp.linearCombination ℚ fun v =>
      cone (v 0) (j+1)
        (Finsupp.single v 1 - subdivide center (j+1) (Finsupp.single v 1) -
          homotopy center j (boundary j (Finsupp.single v 1)))

private noncomputable def residual (center : (j : ℕ) → Word j V → V) (j : ℕ) :
    Words (j+1) V →ₗ[ℚ] Words (j+1) V :=
  (LinearMap.id - subdivide center (j+1)) - (homotopy center j).comp (boundary j)

private theorem residual_apply (center : (j : ℕ) → Word j V → V) (j : ℕ) (c : Words (j+1) V) :
    residual center j c = c - subdivide center (j+1) c - homotopy center j (boundary j c) := rfl

private theorem homotopy_unit (center : (j : ℕ) → Word j V → V) (j : ℕ) (v : Word (j+1) V) :
    homotopy center (j+1) (Finsupp.single v 1) =
      cone (v 0) (j+1) (residual center j (Finsupp.single v 1)) := by
  rw [residual_apply]
  change Finsupp.linearCombination ℚ _ (Finsupp.single v 1) = _
  rw [Finsupp.linearCombination_single, one_smul]

private theorem step (center : (j : ℕ) → Word j V → V) (j : ℕ)
    (closed : ∀ c, boundary j (residual center j c) = 0) :
    (boundary (j+1)).comp (homotopy center (j+1)) = residual center j := by
  apply ext_single_one
  intro v
  rw [LinearMap.comp_apply, homotopy_unit, boundary_cone, closed, map_zero, sub_zero]

private theorem identityMaps (center : (j : ℕ) → Word j V → V) (j : ℕ) :
    (boundary (j+1)).comp (homotopy center (j+1)) = residual center j := by
  induction j with
  | zero =>
    apply step
    intro c
    rw [residual_apply, map_sub, map_sub, boundary_subdivide]
    simp only [homotopy, subdivide_zero, LinearMap.zero_apply, map_zero, sub_self]
  | succ j ih =>
    apply step
    intro c
    have prev := DFunLike.congr_fun ih (boundary (j+1) c)
    change boundary (j+1) (homotopy center (j+1) (boundary (j+1) c)) = _ at prev
    rw [residual_apply, map_sub, map_sub, boundary_subdivide, prev, residual_apply,
      boundary_boundary, map_zero, sub_zero, sub_self]

theorem boundary_homotopy_zero (center : (j : ℕ) → Word j V → V) (c : Words 0 V) :
    boundary 0 (homotopy center 0 c) = c - subdivide center 0 c := by
  simp only [homotopy, subdivide_zero, LinearMap.zero_apply, map_zero, sub_self]

theorem boundary_homotopy_succ (center : (j : ℕ) → Word j V → V) (j : ℕ) (c : Words (j+1) V) :
    boundary (j+1) (homotopy center (j+1) c) =
      c - subdivide center (j+1) c - homotopy center j (boundary j c) :=
  DFunLike.congr_fun (identityMaps center j) c

theorem map_homotopy (f : V → W) (vCenter : (j : ℕ) → Word j V → V)
    (wCenter : (j : ℕ) → Word j W → W)
    (centers : ∀ j v, f (vCenter j v) = wCenter j (f ∘ v)) (j : ℕ) (c : Words j V) :
    mapVertices f (j+1) (homotopy vCenter j c) = homotopy wCenter j (mapVertices f j c) := by
  have natural (j : ℕ) : (mapVertices f (j+1)).comp (homotopy vCenter j) =
      (homotopy wCenter j).comp (mapVertices f j) := by
    induction j with
    | zero =>
      apply LinearMap.ext
      intro a
      simp only [LinearMap.comp_apply, homotopy, LinearMap.zero_apply, map_zero]
    | succ j ih =>
      apply ext_single_one
      intro v
      simp only [LinearMap.comp_apply, mapVertices_single, homotopy_unit, map_cone,
        residual_apply, map_sub, map_subdivide f vCenter wCenter centers]
      have prev := DFunLike.congr_fun ih (boundary j (Finsupp.single v 1))
      change mapVertices f (j+1) (homotopy vCenter j _) = homotopy wCenter j _ at prev
      rw [prev, map_boundary, mapVertices_single]
      simp only [Function.comp_apply]
  exact DFunLike.congr_fun (natural j) c

end W863WordHomotopy

-- W863RegisteredSubdivision
/- Signed barycentric subdivision and its support-preserving chain
homotopy on the literal rational singular chains of the registered problem. -/
namespace W863RegisteredSubdivision

open OMA.S_wp_hodge_conjecture W863AffineWords W863WordRealization W863SubdivisionCenters
open W863WordSubdivision hiding boundary
open scoped BigOperators

variable {E : Type*} [TopologicalSpace E]

noncomputable def subdivision (j : ℕ) : Chain j E →ₗ[ℚ] Chain j E :=
  lift j j (subdivide center j (original j))

noncomputable def correction (j : ℕ) : Chain j E →ₗ[ℚ] Chain (j+1) E :=
  lift j (j+1) (W863WordHomotopy.homotopy center j (original j))

private theorem affine_center {a b p : ℕ} (v : Word b (BarySimplex p))
    (w : Word a (BarySimplex b)) : mix v (center a w) = center a (mix v ∘ w) :=
  mix_assoc v w _root_.stdSimplex.barycenter

theorem subdivision_realize {n : ℕ} (s : Simplex n E) (j : ℕ) (c : Words j (BarySimplex n)) :
    subdivision j (realize s j c) = realize s j (subdivide center j c) :=
  lift_realize (fun p => subdivide (center (p := p)) j)
    (fun _ v w => map_subdivide (mix v) _ _ (fun _ u => affine_center v u) j w) s c

theorem correction_realize {n : ℕ} (s : Simplex n E) (j : ℕ) (c : Words j (BarySimplex n)) :
    correction j (realize s j c) = realize s (j+1) (W863WordHomotopy.homotopy center j c) :=
  lift_realize (fun p => W863WordHomotopy.homotopy (center (p := p)) j)
    (fun _ v w => W863WordHomotopy.map_homotopy (mix v) _ _ (fun _ u => affine_center v u) j w) s c

private theorem ext_chain {j : ℕ} {M : Type*} [AddCommMonoid M] [Module ℚ M]
    (f g : Chain j E →ₗ[ℚ] M) (he : ∀ s, f (Finsupp.single s 1) = g (Finsupp.single s 1)) :
    f = g := by
  apply Finsupp.lhom_ext
  intro s q
  have split : Finsupp.single s q = q • Finsupp.single s (1 : ℚ) := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [split, map_smul, map_smul, he]

theorem boundary_subdivision (j : ℕ) (c : Chain (j+1) E) :
    boundary j (subdivision (j+1) c) = subdivision j (boundary j c) := by
  have h : (boundary j).comp (subdivision (E := E) (j+1)) = (subdivision j).comp (boundary j) := by
    apply ext_chain
    intro s
    change boundary j (subdivision (j+1) (Finsupp.single s 1)) =
      subdivision j (boundary j (Finsupp.single s 1))
    rw [← realize_original s]
    simp only [subdivision_realize, realize_boundary, boundary_subdivide]
  exact DFunLike.congr_fun h c

theorem boundary_correction_zero (c : Chain 0 E) :
    boundary 0 (correction 0 c) = c - subdivision 0 c := by
  have h : (boundary 0).comp (correction (E := E) 0) = LinearMap.id - subdivision 0 := by
    apply ext_chain
    intro s
    change boundary 0 (correction 0 (Finsupp.single s 1)) =
      Finsupp.single s 1 - subdivision 0 (Finsupp.single s 1)
    rw [← realize_original s]
    simp only [correction_realize, subdivision_realize, realize_boundary,
      W863WordHomotopy.boundary_homotopy_zero, map_sub]
  exact DFunLike.congr_fun h c

theorem boundary_correction_succ (j : ℕ) (c : Chain (j+1) E) :
    boundary (j+1) (correction (j+1) c) =
      c - subdivision (j+1) c - correction j (boundary j c) := by
  have h : (boundary (j+1)).comp (correction (E := E) (j+1)) =
      (LinearMap.id - subdivision (j+1)) - (correction j).comp (boundary j) := by
    apply ext_chain
    intro s
    change boundary (j+1) (correction (j+1) (Finsupp.single s 1)) =
      Finsupp.single s 1 - subdivision (j+1) (Finsupp.single s 1) -
        correction j (boundary j (Finsupp.single s 1))
    rw [← realize_original s]
    simp only [correction_realize, subdivision_realize, realize_boundary,
      W863WordHomotopy.boundary_homotopy_succ, map_sub]
  exact DFunLike.congr_fun h c

theorem boundary_correction_cycle {j : ℕ} (c : Chain j E) (hc : IsCycle c) :
    boundary j (correction j c) = c - subdivision j c := by
  cases j with
  | zero => exact boundary_correction_zero c
  | succ j =>
    change boundary j c = 0 at hc
    rw [boundary_correction_succ, hc, map_zero, sub_zero]

theorem subdivision_ranges {j : ℕ} (c : Chain j E) (t : Simplex j E) (ht : subdivision j c t ≠ 0) :
    ∃ s ∈ c.support, Set.range t ⊆ Set.range s :=
  lift_ranges j j _ c t ht

theorem correction_ranges {j : ℕ} (c : Chain j E) (t : Simplex (j+1) E) (ht : correction j c t ≠ 0) :
    ∃ s ∈ c.support, Set.range t ⊆ Set.range s :=
  lift_ranges j (j+1) _ c t ht

theorem iterate_realize {n : ℕ} (s : Simplex n E) (j N : ℕ) (c : Words j (BarySimplex n)) :
    ((subdivision j)^[N]) (realize s j c) = realize s j (((subdivide center j)^[N]) c) := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [Function.iterate_succ_apply', ih, subdivision_realize, Function.iterate_succ_apply']

theorem iterate_single {j : ℕ} (s : Simplex j E) (N : ℕ) :
    ((subdivision j)^[N]) (Finsupp.single s 1) =
      realize s j (((subdivide center j)^[N]) (original j)) := by
  rw [← realize_original s, iterate_realize]

private theorem iterate_decomp {j : ℕ} (N : ℕ) (c : Chain j E) :
    ((subdivision j)^[N]) c =
      ∑ s ∈ c.support, c s • ((subdivision j)^[N]) (Finsupp.single s 1) := by
  classical
  induction N with
  | zero =>
    change c = ∑ s ∈ c.support, c s • Finsupp.single s 1
    simpa only [Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.sum] using (Finsupp.sum_single c).symm
  | succ N ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [map_smul, Function.iterate_succ_apply']

/-- The same iterate works on a finite chain and on each of its generators.
Any output with nonzero coefficient survives on at least one original generator. -/
theorem iterate_preimage {j : ℕ} (c : Chain j E) (N : ℕ) (t : Simplex j E)
    (ht : ((subdivision j)^[N]) c t ≠ 0) :
    ∃ s ∈ c.support, t ∈ (((subdivision j)^[N]) (Finsupp.single s 1)).support := by
  classical
  let A := {u : Simplex j E | ∃ s ∈ c.support,
    u ∈ (((subdivision j)^[N]) (Finsupp.single s 1)).support}
  let V := Finsupp.supported ℚ ℚ A
  have total : ((subdivision j)^[N]) c ∈ V := by
    rw [iterate_decomp N c]
    exact V.sum_mem fun s hs => V.smul_mem _ (show ((subdivision j)^[N]) (Finsupp.single s 1) ∈ V from
      fun _ hu => ⟨s, hs, hu⟩)
  have contained : ↑(((subdivision j)^[N]) c).support ⊆ A := total
  exact contained (Finsupp.mem_support_iff.mpr ht)

end W863RegisteredSubdivision

-- W863SmallChains
/- Lebesgue subdivision in the literal registered rational singular chains.
For an open family it is enough that its union covers the input chain's
actual simplices. A single depth works for every term and every later depth. -/

namespace W863SmallChains

open OMA.S_wp_hodge_conjecture W863AffineWords W863WordRealization
open W863SubdivisionCenters W863RegisteredSubdivision
open scoped Function
open Set

variable {E I : Type*} [TopologicalSpace E]

noncomputable def small (j : ℕ) (U : I → Set E) : Submodule ℚ (Chain j E) :=
  Finsupp.supported ℚ ℚ {s : Simplex j E | ∃ i, ∀ x, s x ∈ U i}

theorem mem_small {j : ℕ} (U : I → Set E) (c : Chain j E) :
    c ∈ small j U ↔ ∀ s ∈ c.support, ∃ i, ∀ x, s x ∈ U i := by
  change ((↑c.support : Set _) ⊆ {s : Simplex j E | ∃ i, ∀ x, s x ∈ U i}) ↔ _
  exact ⟨fun h _ hs => h hs, fun h s hs => h s hs⟩

theorem eventually_single {j : ℕ} (s : Simplex j E) (U : I → Set E)
    (opened : ∀ i, IsOpen (U i)) (cover : ∀ x, ∃ i, s x ∈ U i) :
    ∃ K : ℕ, ∀ N ≥ K, ((subdivision j)^[N]) (Finsupp.single s (1:ℚ)) ∈ small j U := by
  classical
  have covered : (Set.univ : Set (BarySimplex j)) ⊆ ⋃ i, s ⁻¹' U i := by
    intro x _
    obtain ⟨i, hi⟩ := cover x
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  obtain ⟨δ, hδ, ball⟩ := lebesgue_number_lemma_of_metric isCompact_univ
    (fun i => (opened i).preimage s.continuous) covered
  obtain ⟨K, mesh⟩ := W863WordMesh.eventually_small (original j) hδ
  refine ⟨K, fun N hN => ?_⟩
  rw [iterate_single]
  apply (mem_small U _).mpr
  intro t ht
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support
    (f := evaluate s) (s := ((W863WordSubdivision.subdivide center j)^[N]) (original j)) ht)
  let z : BarySimplex j := _root_.stdSimplex.barycenter
  obtain ⟨i, hi⟩ := ball (mix w z) (Set.mem_univ _)
  exact ⟨i, fun x => hi (mesh N hN w hw x z)⟩

/-- Finite support permits one depth, even with duplicate or cancelling
simplices. No global Lebesgue number on the target space is necessary. -/
theorem eventually_subordinate {j : ℕ} (c : Chain j E) (U : I → Set E)
    (opened : ∀ i, IsOpen (U i)) (cover : ∀ s ∈ c.support, ∀ x, ∃ i, s x ∈ U i) :
    ∃ K : ℕ, ∀ N ≥ K, ((subdivision j)^[N]) c ∈ small j U := by
  classical
  have good (s : ↥c.support) := eventually_single s.val U opened (cover s.val s.property)
  let threshold (s : ↥c.support) := Classical.choose (good s)
  refine ⟨Finset.univ.sup threshold, fun N hN => ?_⟩
  apply (mem_small U _).mpr
  intro w hw
  obtain ⟨s, hs, sw⟩ := iterate_preimage c N w (Finsupp.mem_support_iff.mp hw)
  let t : ↥c.support := ⟨s, hs⟩
  have low : threshold t ≤ Finset.univ.sup threshold := Finset.le_sup (Finset.mem_univ t)
  exact (mem_small U _).mp (Classical.choose_spec (good t) N (low.trans hN)) w sw

/-- The diameter bound is strict and is uniform over all simplices that
survive at every depth beyond the selected input-chain threshold. -/
theorem eventually_diameter {A : Type*} [PseudoMetricSpace A] {j : ℕ} (c : Chain j A)
    {r : ℝ} (hr : 0 < r) :
    ∃ K : ℕ, ∀ N ≥ K, ∀ s ∈ (((subdivision j)^[N]) c).support,
      ∀ x y, dist (s x) (s y) < r := by
  let U : A → Set A := fun a => Metric.ball a (r/2)
  have cov (s : Simplex j A) (_ : s ∈ c.support) (x : BarySimplex j) : ∃ a, s x ∈ U a :=
    ⟨s x, Metric.mem_ball_self (half_pos hr)⟩
  obtain ⟨K, hK⟩ := eventually_subordinate c U (fun _ => Metric.isOpen_ball) cov
  refine ⟨K, fun N hN s hs x y => ?_⟩
  obtain ⟨a, ha⟩ := (mem_small U _).mp (hK N hN) s hs
  have hx : dist (s x) a < r/2 := ha x
  have hy : dist (s y) a < r/2 := ha y
  calc
    _ ≤ dist (s x) a + dist a (s y) := dist_triangle _ _ _
    _ < r/2 + r/2 := add_lt_add hx (by rwa [dist_comm])
    _ = r := add_halves r

end W863SmallChains

-- W863SubdivisionInvariance
/- Every finite subdivision iterate of a supported cycle is homologous to
that cycle through a chain in the same subset. -/
namespace W863RegisteredSubdivision

open OMA.S_wp_hodge_conjecture W863SupportClasses

variable {E : Type*} [TopologicalSpace E]

private theorem inside_of_ranges {j l : ℕ} {X : Set E} {c : Chain j E} {a : Chain l E}
    (inside : ChainIn X c)
    (ranges : ∀ t, a t ≠ 0 → ∃ s ∈ c.support, Set.range t ⊆ Set.range s) : ChainIn X a := by
  intro t ht u
  obtain ⟨s, hs, sub⟩ := ranges t ht
  obtain ⟨v, he⟩ := sub (Set.mem_range_self u)
  rw [← he]
  exact inside s (Finsupp.mem_support_iff.mp hs) v

theorem iterate_inside {j : ℕ} {X : Set E} (N : ℕ) (c : Chain j E) (hx : ChainIn X c) :
    ChainIn X (((subdivision j)^[N]) c) := by
  induction N with
  | zero => exact hx
  | succ N ih =>
    rw [Function.iterate_succ_apply']
    exact inside_of_ranges ih (subdivision_ranges _)

theorem correction_inside {j : ℕ} {X : Set E} (c : Chain j E) (hx : ChainIn X c) :
    ChainIn X (correction j c) := inside_of_ranges hx (correction_ranges c)

private theorem subdivision_cycle {j : ℕ} (c : Chain j E) (hc : IsCycle c) :
    IsCycle (subdivision j c) := by
  cases j with
  | zero => trivial
  | succ j =>
    change boundary j c = 0 at hc
    change boundary j (subdivision (j+1) c) = 0
    rw [boundary_subdivision, hc, map_zero]

theorem iterate_cycle {j : ℕ} (N : ℕ) (c : Chain j E) (hc : IsCycle c) :
    IsCycle (((subdivision j)^[N]) c) := by
  induction N with
  | zero => exact hc
  | succ N ih =>
    rw [Function.iterate_succ_apply']
    exact subdivision_cycle _ ih

/-- Telescoping the individual supported corrections gives the original
cycle minus its iterate, with the registered boundary sign. -/
theorem iterate_filling {j : ℕ} {X : Set E} (N : ℕ) (c : Chain j E)
    (hx : ChainIn X c) (hc : IsCycle c) :
    ∃ b : Chain (j+1) E, ChainIn X b ∧ boundary j b = c - ((subdivision j)^[N]) c := by
  induction N with
  | zero =>
    exact ⟨0, (mem_supportedChains X _).mp (Submodule.zero_mem _), by simp⟩
  | succ N ih =>
    obtain ⟨b, hb, hbc⟩ := ih
    let d := ((subdivision j)^[N]) c
    have hdx : ChainIn X d := iterate_inside N c hx
    have hdc : IsCycle d := iterate_cycle N c hc
    refine ⟨b + correction j d, (mem_supportedChains X _).mp
      ((supportedChains (j+1) X).add_mem ((mem_supportedChains X _).mpr hb)
        ((mem_supportedChains X _).mpr (correction_inside d hdx))), ?_⟩
    rw [map_add, hbc, boundary_correction_cycle d hdc, Function.iterate_succ_apply']
    change c - d + (d - subdivision j d) = c - subdivision j d
    abel

theorem iterate_representative {j : ℕ} {X : Set E} (N : ℕ) (c : Chain j E)
    (hx : ChainIn X c) (hc : IsCycle c) :
    ChainIn X (((subdivision j)^[N]) c) ∧ IsCycle (((subdivision j)^[N]) c) ∧
      ∃ b : Chain (j+1) E, ChainIn X b ∧ boundary j b = c - ((subdivision j)^[N]) c :=
  ⟨iterate_inside N c hx, iterate_cycle N c hc, iterate_filling N c hx hc⟩

end W863RegisteredSubdivision

open OMA.S_wp_hodge_conjecture W863SmallChains W863RegisteredSubdivision

theorem two_opens :
  ∀ (E : Type) [TopologicalSpace E] (Y U V : Set E), IsOpen U → IsOpen V → Y ⊆ U ∪ V →
    ∀ (j : ℕ) (a : Chain j E), ChainIn Y a → IsCycle a →
    ∃ u : Chain j E, ChainIn Y u ∧ IsCycle u ∧
      (∀ s, u s ≠ 0 → (∀ x, s x ∈ U) ∨ (∀ x, s x ∈ V)) ∧
      ∃ b, ChainIn Y b ∧ boundary j b = a-u := by
  intro E tE Y U V opU opV cov j a ay az
  let O : Bool → Set E := fun k => if k then V else U
  have op (k : Bool) : IsOpen (O k) := by
    cases k
    · exact opU
    · exact opV
  have covered (s : Simplex j E) (hs : s ∈ a.support) (x : BarySimplex j) :
      ∃ k, s x ∈ O k := by
    rcases cov (ay s (Finsupp.mem_support_iff.mp hs) x) with h | h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  obtain ⟨N,hn⟩ := eventually_subordinate a O op covered
  obtain ⟨hy,hz,fill⟩ := iterate_representative N a ay az
  refine ⟨_,hy,hz,?_,fill⟩
  intro s hs
  obtain ⟨k,hk⟩ := (mem_small O _).mp (hn N le_rfl) s (Finsupp.mem_support_iff.mpr hs)
  cases k
  · exact Or.inl hk
  · exact Or.inr hk

end SmallChainsProof

end

section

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


end GraphTransfer
end

end

section

open OMA.S_wp_hodge_conjecture
open Set Filter Function
open scoped Topology BigOperators ContDiff
open SmallChainsProof.W863RegisteredSubdivision SmallChainsProof.W863AffineWords
open SmallChainsProof.W863WordRealization
open VerifiedStokes.W863SimplexInterior
namespace CechReading
noncomputable section

variable {n k j : ℕ} {X : Set (HSpace n)}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def complete (p : Param k) : Fin (k+1) → ℝ := Fin.cons (1-∑ i, p i) p

lemma complete_affine (u : BarySimplex k) : complete (affine u) = u.val :=
  congrArg Subtype.val (bary_affine u)

lemma complete_sm (i : Fin (k+1)) : ContDiff ℝ ∞ (fun p : Param k => complete p i) := by
  cases i using Fin.cases with
  | zero =>
    simp only [complete,Fin.cons_zero]
    exact contDiff_const.sub (ContDiff.sum (fun _ _ => contDiff_apply ℝ ℝ _))
  | succ i =>
    simp only [complete,Fin.cons_succ]
    exact contDiff_apply ℝ ℝ i

lemma evaluate_sm {s : Simplex j E} (h : IsSmoothSimplex s)
    (v : Fin (k+1) → BarySimplex j) : IsSmoothSimplex (evaluate s v) := by
  obtain ⟨g,d,e⟩ := h
  let F (p : Param k) (i : Fin j) := ∑ b, complete p b * (v b).val i.succ
  have sf : ContDiff ℝ ∞ F := contDiff_pi.mpr fun i =>
    ContDiff.sum fun b _ => (complete_sm b).mul contDiff_const
  refine ⟨g ∘ F,contDiff_infty.mp ((contDiff_infty.mpr d).comp sf),fun t => ?_⟩
  have r : F (affine t) = affine (mix v t) := by
    funext i
    unfold F
    rw [complete_affine]
    exact (mix_val_apply v t i.succ).symm
  exact (congrArg g r).trans (e _)

lemma lift_sm (v : WordPrism.Words k (BarySimplex j)) {c : Chain j E} (h : IsSmoothChain c) :
    IsSmoothChain (lift j k v c) := by
  apply WordPrism.carry (lift j k v) c IsSmoothSimplex
  intro s hs
  rw [lift_single,one_smul]
  apply WordPrism.carry (realize s k) v IsSmoothSimplex
  intro w hw
  rw [realize_single]
  exact WordPrism.on_single IsSmoothSimplex _ (evaluate_sm (h s hs) w) _

lemma iterate_sm (N : ℕ) {c : Chain j E} (h : IsSmoothChain c) :
    IsSmoothChain (((subdivision j)^[N]) c) := by
  induction N with
  | zero => exact h
  | succ N ih =>
    rw [iterate_succ_apply']
    exact lift_sm _ ih

lemma correction_sm {c : Chain j E} (h : IsSmoothChain c) : IsSmoothChain (correction j c) :=
  lift_sm _ h

end
end CechReading

end

section

namespace WordPrism
open scoped BigOperators
noncomputable section
open OMA.S_wp_hodge_conjecture hiding boundary
variable {E : Type} [TopologicalSpace E] {n j : ℕ}

abbrev Block (n : ℕ) (E : Type) [TopologicalSpace E] :=
  C(BarySimplex n × BarySimplex 1, E)

def blockSimplex (H : Block n E) (j : ℕ) (v : Word j (Fin (n+1) × Fin 2)) : Simplex j E :=
  H.comp ⟨fun u => (_root_.stdSimplex.map (Prod.fst ∘ v) u, _root_.stdSimplex.map (Prod.snd ∘ v) u),
    (_root_.stdSimplex.continuous_map _).prodMk (_root_.stdSimplex.continuous_map _)⟩

def slice (H : Block n E) (r : Fin 2) : Simplex n E :=
  H.comp ⟨fun u => (u,_root_.stdSimplex.vertex r),continuous_id.prodMk continuous_const⟩

lemma map_fixed (r : Fin 2) (x : BarySimplex j) :
    _root_.stdSimplex.map (fun _ => r) x = _root_.stdSimplex.vertex r := by
  apply Subtype.ext
  funext i
  change FunOnFinite.linearMap ℝ ℝ (fun _ : Fin (j+1) => r) x.val i =
    (Pi.single r (1:ℝ) : Fin 2 → ℝ) i
  rw [FunOnFinite.linearMap_apply_apply]
  by_cases e : r = i
  · subst i
    simp [x.property.2]
  · simp [e,Ne.symm e]

lemma block_level (H : Block n E) (r : Fin 2) :
    blockSimplex H n (level r ∘ id) = slice H r := by
  apply ContinuousMap.ext
  intro x
  change H (_root_.stdSimplex.map id x,_root_.stdSimplex.map (fun _ => r) x) =
    H (x,_root_.stdSimplex.vertex r)
  rw [map_fixed,_root_.stdSimplex.map_id_apply]

lemma block_edge (H : Block n E) (j : ℕ) (v : Word (j+1) (Fin (n+1) × Fin 2)) (i : Fin (j+2)) :
    simplexFace (blockSimplex H (j+1) v) i = blockSimplex H j (drop v i) := by
  apply ContinuousMap.ext
  intro x
  simp only [blockSimplex,simplexFace,ContinuousMap.comp_apply,ContinuousMap.coe_mk,
    _root_.stdSimplex.map_comp_apply]
  rfl

def prism (H : Block n E) : Chain (n+1) E :=
  readWords (blockSimplex H) (n+1) (bridge n (Finsupp.single id 1))

lemma read_ends (H : Block n E) :
    readWords (blockSimplex H) n (ends n (Finsupp.single id 1)) =
      Finsupp.single (slice H 0) 1 - Finsupp.single (slice H 1) 1 := by
  rw [ends_single,map_sub,read_unit,read_unit,block_level,block_level]

lemma prism_inside {X : Set E} {H : Block n E} (h : ∀ x, H x ∈ X) : ChainIn X (prism H) := by
  unfold prism
  refine carry (readWords (blockSimplex H) (n+1)) _ (fun s : Simplex (n+1) E => ∀ x, s x ∈ X) ?_
  intro v _
  rw [read_unit]
  exact on_single (fun s : Simplex (n+1) E => ∀ x, s x ∈ X) _ (fun _ => h _) _

lemma prism_face (H : Block (n+1) E) (G : Block n E) (i : Fin (n+2))
    (e : ∀ x r, H (_root_.stdSimplex.map i.succAbove x,r) = G (x,r)) :
    readWords (blockSimplex H) (n+1)
        (bridge n (Finsupp.single (drop id i) 1)) = prism G := by
  have ed : Finsupp.single (drop id i) (1:ℚ) =
      mapVertices i.succAbove n (Finsupp.single id 1) := by rw [mapVertices_single]; rfl
  rw [ed,← bridge_natural,prism]
  apply agree ((readWords (blockSimplex H) (n+1)).comp (mapVertices (both i.succAbove) (n+1)))
    (readWords (blockSimplex G) (n+1))
  intro v _
  rw [LinearMap.comp_apply,mapVertices_single,read_unit,read_unit]
  have eq : blockSimplex H (n+1) (both i.succAbove ∘ v) = blockSimplex G (n+1) v := by
    apply ContinuousMap.ext
    intro u
    have he := e (_root_.stdSimplex.map (Prod.fst ∘ v) u) (_root_.stdSimplex.map (Prod.snd ∘ v) u)
    rw [_root_.stdSimplex.map_comp_apply] at he
    exact he
  rw [eq]

end
end WordPrism

end

section

namespace WordPrism
open scoped BigOperators
noncomputable section
open OMA.S_wp_hodge_conjecture hiding boundary
variable {E : Type} [TopologicalSpace E]

abbrev Motion (E : Type) [TopologicalSpace E] := (n : ℕ) → Simplex n E → Block n E

def sweep (H : Motion E) (n : ℕ) : Chain n E →ₗ[ℚ] Chain (n+1) E :=
  Finsupp.linearCombination ℚ (fun s => prism (H n s))

def push (f : (n : ℕ) → Simplex n E → Simplex n E) (n : ℕ) :
    Chain n E →ₗ[ℚ] Chain n E := Finsupp.lmapDomain ℚ ℚ (f n)

lemma push_one (f : (n : ℕ) → Simplex n E → Simplex n E) {n : ℕ} (s : Simplex n E) :
    push f n (Finsupp.single s 1) = Finsupp.single (f n s) 1 := Finsupp.mapDomain_single

lemma sweep_one (H : Motion E) {n : ℕ} (s : Simplex n E) :
    sweep H n (Finsupp.single s 1) = prism (H n s) := by
  rw [sweep,Finsupp.linearCombination_single,one_smul]

/-- The family only needs face compatibility on the chosen simplices.
The endpoint at time zero is the input. -/
lemma sweep_bound (G : (n : ℕ) → Simplex n E → Prop)
    (H : Motion E) (f : (n : ℕ) → Simplex n E → Simplex n E)
    (start : ∀ n s, G n s → slice (H n s) 0 = s)
    (finish : ∀ n s, G n s → slice (H n s) 1 = f n s)
    (nat : ∀ n s, G (n+1) s → ∀ i x r,
      H (n+1) s (_root_.stdSimplex.map (Fin.succAbove i) x,r) =
        H n (simplexFace s i) (x,r))
    {j : ℕ} (c : Chain j E) (hc : IsCycle c) (good : ∀ s, c s ≠ 0 → G j s) :
    edge j (sweep H j c) = c - push f j c := by
  cases j with
  | zero =>
    refine agree ((edge 0).comp (sweep H 0)) (LinearMap.id - push f 0) c ?_
    intro s hs
    rw [LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.id_apply,sweep_one,push_one,
      prism,read_edge _ (block_edge _),base_bridge,read_ends,
      start _ _ (good _ hs),finish _ _ (good _ hs)]
  | succ j =>
    have h : edge (j+1) (sweep H (j+1) c) =
        (c - push f (j+1) c) - sweep H j (edge j c) := by
      refine agree ((edge (j+1)).comp (sweep H (j+1)))
        ((LinearMap.id - push f (j+1)) - (sweep H j).comp (edge j)) c ?_
      intro s hs
      rw [LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.sub_apply,
        LinearMap.id_apply,LinearMap.comp_apply,sweep_one,push_one,prism,
        read_edge _ (block_edge _),step_bridge,map_sub,read_ends,start _ _ (good _ hs),
        finish _ _ (good _ hs),boundary_single,map_sum,map_sum,edge_unit,map_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [map_zsmul,map_zsmul,map_zsmul,sweep_one]
      exact congrArg (fun z : Chain (j+1) E => (-1:ℤ)^i.val • z)
        (prism_face _ _ i (nat j s (good s hs) i))
    change edge j c = 0 at hc
    rw [h,hc,map_zero,sub_zero]

lemma sweep_inside {X : Set E} (H : Motion E) {j : ℕ} {c : Chain j E}
    (inside : ∀ s, c s ≠ 0 → ∀ x, H j s x ∈ X) : ChainIn X (sweep H j c) := by
  refine carry (sweep H j) c (fun s : Simplex (j+1) E => ∀ x, s x ∈ X) ?_
  intro s hs
  rw [sweep_one]
  exact prism_inside (inside s hs)

lemma moved_cycle {j : ℕ} {a c : Chain j E} {b : Chain (j+1) E}
    (hc : IsCycle c) (h : edge j b = c - a) : IsCycle a := by
  cases j with
  | zero => trivial
  | succ j =>
    have e := edge_square j b
    change edge j c = 0 at hc
    change edge j a = 0
    rw [h,map_sub,hc,zero_sub,neg_eq_zero] at e
    exact e

end
end WordPrism

end

section

namespace WordPrism
open scoped BigOperators
noncomputable section
open OMA.S_wp_hodge_conjecture hiding boundary
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]


def segment {n : ℕ} (s : Simplex n E) (q : BarySimplex n → E)
    (p : BarySimplex n × BarySimplex 1) := s p.1 + p.2.val 1 • (q p.1 - s p.1)

lemma segment_cont {n : ℕ} (s : Simplex n E) {q : BarySimplex n → E} (hq : Continuous q) :
    Continuous (segment s q) := by
  have a : Continuous (fun p : BarySimplex n × BarySimplex 1 => p.2.val 1) :=
    (continuous_apply _).comp (continuous_subtype_val.comp continuous_snd)
  have b := s.continuous.comp (continuous_fst (Y := BarySimplex 1))
  exact b.add (a.smul ((hq.comp continuous_fst).sub b))

lemma segment_near {n : ℕ} (s : Simplex n E) (q : BarySimplex n → E)
    (p : BarySimplex n × BarySimplex 1) :
    dist (segment s q p) (s p.1) ≤ dist (q p.1) (s p.1) := by
  rw [segment,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (p.2.property.1 _),dist_eq_norm]
  exact mul_le_of_le_one_left (norm_nonneg _) (_root_.stdSimplex.le_one _ _)

lemma segment_zero {n : ℕ} (s : Simplex n E) (q : BarySimplex n → E) (x : BarySimplex n) :
    segment s q (x,_root_.stdSimplex.vertex 0) = s x := by
  simp [segment]

lemma segment_one {n : ℕ} (s : Simplex n E) (q : BarySimplex n → E) (x : BarySimplex n) :
    segment s q (x,_root_.stdSimplex.vertex 1) = q x := by
  simp [segment]

/-- A face-compatible change of the parameterized simplex that stays
near its input can be followed by a local retraction. -/
lemma close_push {X U : Set E} {R : E → E} (cont : ContinuousOn R U)
    (hit : Set.MapsTo R U X) (fix : ∀ x ∈ X, R x = x)
    {ρ : ℝ} (tube : Metric.thickening ρ X ⊆ U)
    (G : (n : ℕ) → Simplex n E → Prop)
    (q : (n : ℕ) → Simplex n E → BarySimplex n → E)
    (f : (n : ℕ) → Simplex n E → Simplex n E)
    (inside : ∀ n s, G n s → ∀ x, s x ∈ X)
    (cq : ∀ n s, G n s → Continuous (q n s))
    (near : ∀ n s, G n s → ∀ x, dist (q n s x) (s x) < ρ)
    (faces : ∀ n s, G (n+1) s → ∀ i, G n (simplexFace s i) ∧
      ∀ x, q (n+1) s (_root_.stdSimplex.map i.succAbove x) = q n (simplexFace s i) x)
    (last : ∀ n s, G n s → ∀ x, R (q n s x) = f n s x)
    {j : ℕ} (c : Chain j E) (hc : IsCycle c) (good : ∀ s, c s ≠ 0 → G j s) :
    ∃ b, ChainIn X b ∧ edge j b = c - push f j c := by
  classical
  have ok (n s) (h : G n s) (p) : segment s (q n s) p ∈ U :=
    tube (Metric.mem_thickening_iff.mpr ⟨_,inside n s h p.1,
      (segment_near s (q n s) p).trans_lt (near n s h p.1)⟩)
  let H : Motion E := fun n s =>
    if h : G n s then ⟨R ∘ segment s (q n s),
      cont.comp_continuous (segment_cont s (cq n s h)) (ok n s h)⟩
    else ⟨fun p => s p.1,s.continuous.comp continuous_fst⟩
  have run (n s) (h : G n s) (p) : H n s p = R (segment s (q n s) p) := by
    simp only [H,dif_pos h,ContinuousMap.coe_mk,Function.comp_apply]
  refine ⟨sweep H j c,sweep_inside H ?_,sweep_bound G H f ?_ ?_ ?_ c hc good⟩
  · intro s hs p
    rw [run _ _ (good s hs)]
    exact hit (ok j s (good s hs) p)
  · intro n s h
    apply ContinuousMap.ext
    intro x
    change H n s (x,_root_.stdSimplex.vertex 0) = s x
    rw [run _ _ h,segment_zero,fix _ (inside n s h x)]
  · intro n s h
    apply ContinuousMap.ext
    intro x
    change H n s (x,_root_.stdSimplex.vertex 1) = f n s x
    rw [run _ _ h,segment_one,last n s h]
  · intro n s h i x r
    obtain ⟨hi,e⟩ := faces n s h i
    rw [run _ _ h,run _ _ hi]
    simp only [segment,e]
    rfl

end
end WordPrism

end

section

namespace WordPrism
open scoped BigOperators
noncomputable section
open OMA.S_wp_hodge_conjecture hiding boundary
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {j k : ℕ}
open Set
open scoped Topology

def mix (z : Word j E) (t : BarySimplex j) := ∑ i, t.val i • z i

lemma mix_cont (z : Word j E) : Continuous (mix z) := by
  exact continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp continuous_subtype_val).smul continuous_const

lemma mix_close (z : Word j E) (t : BarySimplex j) (x : E) {r : ℝ}
    (near : ∀ i, dist (z i) x ≤ r) : dist (mix z t) x ≤ r := by
  have diff : ∑ i, t.val i • (z i - x) = mix z t - x := by
    simp only [mix,smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul,t.property.2,one_smul]
  calc
    dist (mix z t) x = ‖∑ i, t.val i • (z i - x)‖ := by rw [dist_eq_norm,diff]
    _ ≤ ∑ i, ‖t.val i • (z i - x)‖ := norm_sum_le _ _
    _ ≤ ∑ i, t.val i * r := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul, Real.norm_eq_abs,abs_of_nonneg (t.property.1 _),← dist_eq_norm]
      exact mul_le_mul_of_nonneg_left (near i) (t.property.1 _)
    _ = r := by rw [← Finset.sum_mul,t.property.2,one_mul]

lemma mix_map (z : Word j E) (f : Fin (k+1) → Fin (j+1)) (t : BarySimplex k) :
    mix z (_root_.stdSimplex.map f t) = mix (z ∘ f) t := by
  change (∑ b, FunOnFinite.linearMap ℝ ℝ f t.val b • z b) =
    ∑ a, t.val a • z (f a)
  simp only [FunOnFinite.linearMap_apply_apply, Finset.sum_smul]
  calc
    _ = ∑ b, ∑ a ∈ Finset.univ.filter (fun a => f a = b), t.val a • z (f a) := by
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a ha => ?_
      rw [(Finset.mem_filter.mp ha).2]
    _ = _ := Finset.sum_fiberwise Finset.univ f _

def vertices (s : Simplex j E) : Word j E := fun i => s (_root_.stdSimplex.vertex i)

lemma vertices_face (s : Simplex (j+1) E) (i : Fin (j+2)) :
    vertices (simplexFace s i) = drop (vertices s) i := by
  funext l
  exact congrArg s (_root_.stdSimplex.map_vertex _ l)

def vertexChain (j : ℕ) : Chain j E →ₗ[ℚ] Words j E :=
  Finsupp.linearCombination ℚ (fun s => Finsupp.single (vertices s) 1)

lemma vertex_unit (s : Simplex j E) :
    vertexChain j (Finsupp.single s 1) = Finsupp.single (vertices s) 1 := by
  rw [vertexChain,Finsupp.linearCombination_single,one_smul]

def small (X : Set E) (r : ℝ) (z : Word j E) : Prop :=
  (∀ i, z i ∈ X) ∧ ∀ i l, dist (z i) (z l) < r

lemma small_drop {X : Set E} {r : ℝ} {z : Word (j+1) E} (h : small X r z) (i : Fin (j+2)) :
    small X r (drop z i) := ⟨fun l => h.1 _,fun l m => h.2 _ _⟩

def fine (X : Set E) (r : ℝ) (n : ℕ) (s : Simplex n E) : Prop :=
  (∀ x, s x ∈ X) ∧ ∀ x y, dist (s x) (s y) < r

lemma fine_faces {X : Set E} {r : ℝ} {s : Simplex (j+1) E} (h : fine X r (j+1) s)
    (i : Fin (j+2)) : fine X r j (simplexFace s i) := ⟨fun _ => h.1 _,fun _ _ => h.2 _ _⟩

lemma small_vertices {X : Set E} {r : ℝ} {s : Simplex j E} (h : fine X r j s) :
    small X r (vertices s) := ⟨fun _ => h.1 _,fun _ _ => h.2 _ _⟩

end
end WordPrism

end

section

namespace WordPrism
open scoped BigOperators
noncomputable section
open OMA.S_wp_hodge_conjecture hiding boundary
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {j k : ℕ}
open Set
open scoped Topology

omit [NormedSpace ℝ E] [NormedAddCommGroup E] in
/-- The word boundary in the literal finite-chain problem has rational
coefficients. Identify it with the alternating integer sign convention. -/
lemma vertex_boundary (j : ℕ) :
    (Finsupp.linearCombination ℚ (fun b : Word (j+1) E =>
      ∑ i : Fin (j+2), ((-1 : ℚ)^i.val) • Finsupp.single (b ∘ i.succAbove) (1 : ℚ))) =
      boundary (V := E) j := by
  apply ext_single_one
  intro v
  rw [Finsupp.linearCombination_single,one_smul,boundary_single]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finsupp.smul_single,Finsupp.smul_single,zsmul_eq_mul]
  simp [drop]

structure Realization (X : Set E) (r : ℝ) where
  U : Set E
  R : E → E
  ρ : ℝ
  lt : r < ρ
  tube : Metric.thickening ρ X ⊆ U
  cont : ContinuousOn R U
  hit : MapsTo R U X
  fix : ∀ x ∈ X, R x = x

namespace Realization
variable {X : Set E} {r : ℝ} (A : Realization X r)

lemma near {z : Word j E} (h : small X r z) (t : BarySimplex j) :
    mix z t ∈ A.U :=
  A.tube (Metric.mem_thickening_iff.mpr ⟨z 0,h.1 0,
    (mix_close z t (z 0) (fun i => (h.2 i 0).le)).trans_lt A.lt⟩)

def render (j : ℕ) (z : Word j E) : Simplex j E := by
  classical
  exact if h : small X r z then
    ⟨A.R ∘ mix z,A.cont.comp_continuous (mix_cont _) (A.near h)⟩
    else ContinuousMap.const _ (z 0)

lemma run {z : Word j E} (h : small X r z) (t : BarySimplex j) :
    A.render j z t = A.R (mix z t) := by
  classical
  simp only [render,dif_pos h,ContinuousMap.coe_mk,Function.comp_apply]

lemma face {z : Word (j+1) E} (h : small X r z) (i : Fin (j+2)) :
    simplexFace (A.render (j+1) z) i = A.render j (drop z i) := by
  apply ContinuousMap.ext
  intro t
  change A.render (j+1) z (_root_.stdSimplex.map i.succAbove t) = _
  rw [A.run h,A.run (small_drop h i),mix_map]
  rfl

def chain (j : ℕ) := readWords A.render j

lemma unit (z : Word j E) :
    A.chain j (Finsupp.single z 1) = Finsupp.single (A.render j z) 1 := read_unit _ _

lemma supported {b : Words j E} (hb : ∀ z, b z ≠ 0 → small X r z) :
    ChainIn X (A.chain j b) := by
  refine carry (A.chain j) b (fun s : Simplex j E => ∀ t, s t ∈ X) ?_
  intro z hz
  rw [A.unit]
  apply on_single (fun s : Simplex j E => ∀ t, s t ∈ X)
  intro t
  rw [A.run (hb z hz)]
  exact A.hit (A.near (hb z hz) t)

lemma commutes {b : Words (j+1) E} (hb : ∀ z, b z ≠ 0 → small X r z) :
    edge j (A.chain (j+1) b) = A.chain j (boundary j b) := by
  refine agree ((edge j).comp (A.chain (j+1))) ((A.chain j).comp (boundary j)) b ?_
  intro z hz
  rw [LinearMap.comp_apply,LinearMap.comp_apply,A.unit,edge_unit,boundary_single,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul,A.unit,A.face (hb z hz)]

lemma straight {u : Chain j E} (good : ∀ s, u s ≠ 0 → fine X r j s) (cyc : IsCycle u) :
    ∃ b, ChainIn X b ∧ edge j b = u - A.chain j (vertexChain j u) := by
  let f (n) (s : Simplex n E) := A.render n (vertices s)
  have same : A.chain j (vertexChain j u) = push f j u := by
    refine agree ((A.chain j).comp (vertexChain j)) (push f j) u ?_
    intro s _
    rw [LinearMap.comp_apply,vertex_unit,A.unit,push_one]
  rw [same]
  refine close_push A.cont A.hit A.fix A.tube (fine X r)
    (fun _ s => mix (vertices s)) f (fun _ _ h => h.1) (fun _ _ _ => mix_cont _)
      ?_ ?_ ?_ u cyc good
  · intro n s h t
    exact (mix_close _ _ _ (fun i => (h.2 (_root_.stdSimplex.vertex i) t).le)).trans_lt A.lt
  · intro n s h i
    refine ⟨fine_faces h i,fun t => ?_⟩
    rw [vertices_face,mix_map]
    rfl
  · intro n s h t
    exact (A.run (small_vertices h) t).symm

end Realization

end
end WordPrism

end

section

/-
The following complex regularity theorem is taken from my proof of
wp-hodge-conjecture.R2.H1.R2.H2.R1.H2 in the same batch.
-/

section

open Set Filter Metric
open scoped Topology BigOperators NNReal
noncomputable section
namespace ComplexLocal
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f g : E → F} {s : Set E} {x : E} {r M : ℝ}
lemma line_shift (v : E) (hv : ‖v‖ ≤ 1) {t : ℂ}
    (ht : t ∈ closedBall (0:ℂ) r) : x + t • v ∈ closedBall x r := by
  rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul]
  rw [mem_closedBall,dist_zero_right] at ht
  exact (mul_le_of_le_one_right (norm_nonneg _) hv).trans ht

lemma line_deriv (v : E) (t : ℂ)
    (h : DifferentiableAt ℂ f (x + t • v)) :
    HasDerivAt (fun z : ℂ => f (x + z • v)) (fderiv ℂ f (x + t • v) v) t := by
  have a : HasDerivAt (fun z : ℂ => x + z • v) v t := by
    simpa using (((hasDerivAt_id' t).smul_const v).const_add x)
  exact h.hasFDerivAt.comp_hasDerivAt t a

lemma cauchy_apply (pr : 0 < r)
    (df : ∀ y ∈ closedBall x r, DifferentiableAt ℂ f y)
    (bound : ∀ y ∈ closedBall x r, ‖f y‖ ≤ M)
    (v : E) (hv : ‖v‖ ≤ 1) : ‖fderiv ℂ f x v‖ ≤ M/r := by
  let g := fun t : ℂ => f (x + t • v)
  have dg (t : ℂ) (ht : t ∈ closedBall (0:ℂ) r) : DifferentiableAt ℂ g t :=
    (line_deriv v t (df _ (line_shift v hv ht))).differentiableAt
  have de : deriv g 0 = fderiv ℂ f x v := by
    have e := (line_deriv v 0 (df _ (line_shift v hv (mem_closedBall_self pr.le)))).deriv
    exact e.trans (by rw [zero_smul,add_zero])
  rw [← de]
  refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le pr ⟨?_,?_⟩ ?_
  · exact fun t ht => (dg t (ball_subset_closedBall ht)).differentiableWithinAt
  · exact fun t ht => (dg t (closure_ball_subset_closedBall ht)).continuousAt.continuousWithinAt
  · exact fun t ht => bound _ (line_shift v hv (sphere_subset_closedBall ht))

lemma cauchy_operator (pr : 0 < r) (pm : 0 ≤ M)
    (df : ∀ y ∈ closedBall x r, DifferentiableAt ℂ f y)
    (bound : ∀ y ∈ closedBall x r, ‖f y‖ ≤ M) :
    ‖fderiv ℂ f x‖ ≤ M/r :=
  ContinuousLinearMap.opNorm_le_of_unit_norm (div_nonneg pm pr.le)
    (fun v hv => cauchy_apply pr df bound v hv.le)

omit [NormedSpace ℂ E] in
lemma inner_ball {y : E} (hy : y ∈ ball x r) :
    closedBall y r ⊆ ball x (2*r) := by
  intro w hw
  rw [mem_closedBall] at hw
  rw [mem_ball] at hy ⊢
  linarith [dist_triangle w y x]

lemma cauchy_difference (pr : 0 < r) (pm : 0 ≤ M)
    (df : ∀ y ∈ ball x (2*r), DifferentiableAt ℂ f y)
    (dg : ∀ y ∈ ball x (2*r), DifferentiableAt ℂ g y)
    (bound : ∀ y ∈ ball x (2*r), dist (f y) (g y) ≤ M)
    {y : E} (hy : y ∈ ball x r) :
    dist (fderiv ℂ f y) (fderiv ℂ g y) ≤ M/r := by
  have sub := inner_ball hy
  have hm := sub (mem_closedBall_self pr.le)
  rw [dist_eq_norm,← fderiv_fun_sub (df y hm) (dg y hm)]
  apply cauchy_operator pr pm
  · exact fun z hz => (df z (sub hz)).sub (dg z (sub hz))
  · intro z hz
    rw [← dist_eq_norm]
    exact bound z (sub hz)

lemma uniform_holomorphic [CompleteSpace F] {a : ℕ → E → F}
    (pr : 0 < r) (da : ∀ n, ∀ y ∈ ball x (2*r), DifferentiableAt ℂ (a n) y)
    (lim : TendstoUniformlyOn a f atTop (ball x (2*r))) :
    DifferentiableAt ℂ f x := by
  let d := fun n => fderiv ℂ (a n)
  have cu : UniformCauchySeqOn d atTop (ball x r) := by
    apply Metric.uniformCauchySeqOn_iff.mpr
    intro ε hε
    have e : 0 < (ε/2)*r := mul_pos (half_pos hε) pr
    obtain ⟨N,hN⟩ := Metric.uniformCauchySeqOn_iff.mp lim.uniformCauchySeqOn _ e
    refine ⟨N,fun i hi j hj y hy => ?_⟩
    have h := cauchy_difference pr e.le (da i) (da j)
      (fun z hz => (hN i hi j hj z hz).le) hy
    rw [mul_div_cancel_right₀ _ pr.ne'] at h
    exact h.trans_lt (half_lt_self hε)
  choose! D hD using fun y (hy : y ∈ ball x r) =>
    cauchy_map_iff_exists_tendsto.mp (cu.cauchy_map hy)
  have dd := cu.tendstoUniformlyOn_of_tendsto hD
  have sub : ball x r ⊆ ball x (2*r) := ball_subset_ball (by linarith)
  exact (hasFDerivAt_of_tendstoUniformlyOn isOpen_ball dd
    (fun n z hz => (da n z (sub hz)).hasFDerivAt)
    (fun z hz => lim.tendsto_at (sub hz)) (mem_ball_self pr)).differentiableAt

end ComplexLocal
end

end

section

open Set Filter Metric
open scoped Topology BigOperators NNReal
noncomputable section
namespace ComplexLocal
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f g : E → F} {s : Set E} {x : E} {r M : ℝ}

lemma shift_deriv (df : DifferentiableAt ℂ f x) :
    HasFDerivAt (fun t => f (t+x)) (fderiv ℂ f x) (0:E) := by
  have d : HasFDerivAt f (fderiv ℂ f x) ((0:E)+x) := by rw [zero_add]; exact df.hasFDerivAt
  simpa only [ContinuousLinearMap.comp_id,Function.comp_def,id_eq] using d.comp 0 ((hasFDerivAt_id _).add_const x)

lemma shift_difference (pr : 0 < r)
    (df : ∀ y ∈ ball x (2*r), DifferentiableAt ℂ f y)
    {K : ℝ≥0} (lip : LipschitzOnWith K f (ball x (2*r))) {y z : E}
    (hy : y ∈ ball x r) (hz : z ∈ ball x r) :
    dist (fderiv ℂ f y) (fderiv ℂ f z) ≤ ((K:ℝ)/r) * dist y z := by
  have plus {a : E} (ha : a ∈ ball x r) {v : E} (hv : v ∈ closedBall (0:E) r) :
      v+a ∈ ball x (2*r) := by
    apply inner_ball ha
    simpa only [mem_closedBall,dist_eq_norm,add_sub_cancel_right,sub_zero] using hv
  have ny := plus hy (mem_closedBall_self pr.le)
  have nz := plus hz (mem_closedBall_self pr.le)
  rw [zero_add] at ny nz
  let h := fun v => f (v+y) - f (v+z)
  have e : fderiv ℂ h 0 = fderiv ℂ f y - fderiv ℂ f z :=
    ((shift_deriv (df y ny)).sub (shift_deriv (df z nz))).fderiv
  rw [dist_eq_norm (fderiv ℂ f y),← e,div_mul_eq_mul_div]
  refine cauchy_operator pr (by positivity) ?_ ?_
  · intro v hv
    exact ((df _ (plus hy hv)).comp v (differentiableAt_id.add_const y)).sub
      ((df _ (plus hz hv)).comp v (differentiableAt_id.add_const z))
  · intro v hv
    have p := lip.dist_le_mul _ (plus hy hv) _ (plus hz hv)
    rw [dist_eq_norm (v+y),add_sub_add_left_eq_sub,← dist_eq_norm,dist_eq_norm (f _)] at p
    exact p

lemma on_small_ball (hs : s ∈ 𝓝 x) (df : ∀ z ∈ s, DifferentiableAt ℂ f z) :
    ∃ r > (0:ℝ), ball x r ⊆ s ∧
      ∃ K : ℝ≥0, LipschitzOnWith K (fderiv ℂ f) (ball x r) := by
  have cx := (df x (mem_of_mem_nhds hs)).continuousAt
  let M := ‖f x‖ + 1
  have pm : 0 < M := by unfold M; positivity
  have near : ∀ᶠ y in 𝓝 x, ‖f y‖ < M := cx.norm.eventually
    (gt_mem_nhds (show ‖f x‖ < M by unfold M; linarith))
  obtain ⟨a,pa,g⟩ := Metric.mem_nhds_iff.mp (inter_mem hs near)
  let r := a/4
  have pr : 0 < r := by unfold r; positivity
  have big : ball x (2*(2*r)) ⊆ ball x a := ball_subset_ball (by unfold r; linarith)
  have med : ball x (2*r) ⊆ ball x a := ball_subset_ball (by unfold r; linarith)
  have d : ∀ z ∈ ball x (2*r), DifferentiableAt ℂ f z := fun z hz => df z (g (med hz)).1
  let K : ℝ≥0 := ⟨M/(2*r),by positivity⟩
  have lip : LipschitzOnWith K f (ball x (2*r)) := by
    refine (convex_ball x _).lipschitzOnWith_of_nnnorm_fderiv_le d ?_
    intro y hy
    have b := (inner_ball hy).trans big
    change ‖fderiv ℂ f y‖ ≤ M/(2*r)
    exact cauchy_operator (by positivity) pm.le (fun z hz => df z (g (b hz)).1)
      (fun z hz => (g (b hz)).2.le)
  refine ⟨r,pr,fun _ h => (g (ball_subset_ball (show r ≤ a by unfold r; linarith) h)).1,
    ⟨(K:ℝ)/r,by positivity⟩,?_⟩
  exact LipschitzOnWith.of_dist_le_mul fun _ h _ i => shift_difference pr d lip h i

end ComplexLocal
end

end

section

open Set Filter Metric
open scoped Topology BigOperators NNReal
noncomputable section
namespace ComplexLocal
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f g : E → F} {s : Set E} {x : E} {r M : ℝ}

lemma step_error (df : ∀ y ∈ ball x r, DifferentiableAt ℂ f y)
    {K : ℝ≥0} (lip : LipschitzOnWith K (fderiv ℂ f) (ball x r))
    (y : E) (hy : y ∈ ball x r) (v : E) (t : ℂ)
    (ht : t ≠ 0) (hz : y + t • v ∈ ball x r) :
    dist (fderiv ℂ f y v) (t⁻¹ • (f (y + t • v)-f y)) ≤ (K:ℝ)*‖v‖^2*‖t‖ := by
  let z := y+t • v
  have sub : segment ℝ y z ⊆ ball x r := (convex_ball _ _).segment_subset hy hz
  have rem : ‖f z-f y-fderiv ℂ f y (z-y)‖ ≤ (K:ℝ)*‖z-y‖*‖z-y‖ := by
    refine (convex_segment y z).norm_image_sub_le_of_norm_fderiv_le'
      (fun u h => df u (sub h)) ?_ (left_mem_segment ℝ y z) (right_mem_segment ℝ y z)
    intro u h
    have b := lip.dist_le_mul u (sub h) y hy
    rw [dist_eq_norm,dist_eq_norm] at b
    apply b.trans
    apply mul_le_mul_of_nonneg_left _ K.coe_nonneg
    have hs : segment ℝ y z ⊆ closedBall y ‖z-y‖ :=
      (convex_closedBall y _).segment_subset (mem_closedBall_self (norm_nonneg _))
        (by rw [mem_closedBall,dist_eq_norm])
    simpa only [mem_closedBall,dist_eq_norm] using hs h
  have ne : ‖t‖ ≠ 0 := norm_ne_zero_iff.mpr ht
  have e : z - y = t • v := add_sub_cancel_left _ _
  rw [dist_comm,dist_eq_norm]
  change ‖t⁻¹ • (f z-f y)-fderiv ℂ f y v‖ ≤ _
  rw [show t⁻¹ • (f z-f y)-fderiv ℂ f y v =
      t⁻¹ • (f z-f y-fderiv ℂ f y (z-y)) by rw [e,map_smul,smul_sub _ (f z-f y),inv_smul_smul₀ ht],
      norm_smul,norm_inv]
  refine (mul_le_mul_of_nonneg_left rem (by positivity : 0 ≤ ‖t‖⁻¹)).trans ?_
  rw [e,norm_smul]
  exact le_of_eq (by field_simp)

lemma partial_uniform (pr : 0 < r) (df : ∀ y ∈ ball x (2*r), DifferentiableAt ℂ f y)
    {K : ℝ≥0} (lip : LipschitzOnWith K (fderiv ℂ f) (ball x (2*r))) (v : E)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ g : E → F, (∀ y ∈ ball x r, DifferentiableAt ℂ g y) ∧
      ∀ y ∈ ball x r, dist (fderiv ℂ f y v) (g y) < ε := by
  obtain ⟨a,pa,ha⟩ := exists_pos_mul_lt (lt_min hε pr) ((K:ℝ)*‖v‖^2+‖v‖)
  rw [add_mul,lt_min_iff] at ha
  let t := (a:ℂ)
  have ne : t ≠ 0 := by unfold t; exact_mod_cast pa.ne'
  have st (y : E) (hy : y ∈ ball x r) : y+t • v ∈ ball x (2*r) := by
    apply inner_ball hy
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,
      show ‖t‖ = a by simp [t,abs_of_pos pa]]
    linarith [show 0 ≤ (K:ℝ)*‖v‖^2*a by positivity]
  have sub : ball x r ⊆ ball x (2*r) := ball_subset_ball (by linarith)
  refine ⟨fun y => t⁻¹ • (f (y+t • v)-f y),?_,?_⟩
  · intro y hy
    exact (((df _ (st _ hy)).comp y (differentiableAt_id.add_const _)).sub
      (df y (sub hy))).const_smul _
  · intro y hy
    apply (step_error df lip y (sub hy) v t ne (st y hy)).trans_lt
    rw [show ‖t‖ = a by simp [t,abs_of_pos pa]]
    linarith [show 0 ≤ ‖v‖*a by positivity]

lemma partial_holomorphic [CompleteSpace F] (hs : s ∈ 𝓝 x)
    (df : ∀ y ∈ s, DifferentiableAt ℂ f y) (v : E) :
    DifferentiableAt ℂ (fun y => fderiv ℂ f y v) x := by
  obtain ⟨b,pb,bsub,K,lip⟩ := on_small_ball hs df
  let r := b/4
  have pr : 0 < r := by unfold r; positivity
  have e : 2*(2*r)=b := by unfold r; ring
  rw [← e] at bsub lip
  obtain ⟨ε,_,pos,lim⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  choose a da ba using fun n => partial_uniform (by positivity : 0 < 2*r)
    (fun y hy => df y (bsub hy)) lip v (ε n) (pos n)
  refine uniform_holomorphic pr da (Metric.tendstoUniformlyOn_iff.mpr ?_)
  intro δ hδ
  exact (lim.eventually (gt_mem_nhds hδ)).mono fun n hn y hy => (ba n y hy).trans hn

end ComplexLocal
end

end

section

open scoped ContDiff
open Set Filter Metric
open scoped Topology BigOperators NNReal
noncomputable section
namespace ComplexLocal
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f g : E → F} {s : Set E} {x : E} {r M : ℝ}

variable [FiniteDimensional ℂ E] [CompleteSpace F]

lemma fderiv_holomorphic (hs : IsOpen s) (df : DifferentiableOn ℂ f s) :
    DifferentiableOn ℂ (fderiv ℂ f) s := by
  let b := Module.finBasis ℂ E
  let mk := fun i => ContinuousLinearMap.smulRightL ℂ E F (b.coord i).toContinuousLinearMap
  have eq : fderiv ℂ f = fun y => ∑ i, mk i (fderiv ℂ f y (b i)) := by
    funext y
    ext v
    rw [sum_apply]
    change fderiv ℂ f y v = ∑ i, b.repr v i • fderiv ℂ f y (b i)
    simpa only [map_sum, map_smul] using congrArg (fderiv ℂ f y) (b.sum_repr v).symm
  rw [eq]
  intro x hx
  apply DifferentiableAt.differentiableWithinAt
  apply DifferentiableAt.fun_sum
  intro i _
  exact (mk i).differentiableAt.comp x (partial_holomorphic (hs.mem_nhds hx)
    (fun y hy => (df y hy).differentiableAt (hs.mem_nhds hy)) (b i))

theorem smooth (hs : IsOpen s) (df : DifferentiableOn ℂ f s) :
    ContDiffOn ℂ ∞ f s := by
  apply contDiffOn_infty.mpr
  intro n
  induction n generalizing F with
  | zero => rw [Nat.cast_zero]; exact contDiffOn_zero.mpr df.continuousOn
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen hs]
    exact ⟨df, by simp, ih (fderiv_holomorphic hs df)⟩

end ComplexLocal
end

end

end

section

open Set Filter Function
open scoped ContDiff Topology
open OMA.S_wp_hodge_conjecture
namespace SoftCarrier
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {X : Set E} {x : E} {n d j : ℕ}

/-- Around a point of a parametrized embedded patch one can project smoothly onto the
patch in the ambient coordinates. We only use continuity of the given inverse. -/
lemma chart_retract {U : Set F} {V : Set E} {p : F → E} {q : E → F} {u : F}
    (op : IsOpen U) (sm : ∀ v ∈ U, ContDiffAt ℝ ∞ p v) (hu : u ∈ U)
    (ov : IsOpen V) (img : p '' U = X ∩ V)
    (cq : ContinuousOn q (X ∩ V)) (left : ∀ v ∈ U, q (p v) = v)
    (reg : Injective (fderiv ℝ p u)) :
    ∃ R : E → E, ∀ᶠ y in 𝓝 (p u), ContDiffAt ℝ ∞ R y ∧ R y ∈ X ∧ (y ∈ X → R y = y) := by
  let : CompleteSpace F := FiniteDimensional.complete ℝ F
  let P := fderiv ℝ p u
  obtain ⟨l,hl⟩ := P.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr reg)
  let L : E →L[ℝ] F := l.toContinuousLinearMap
  let f := L ∘ p
  have smooth (v) (hv : v ∈ U) : ContDiffAt ℝ ∞ f v :=
    L.contDiff.contDiffAt.comp v (sm v hv)
  have d : HasFDerivAt f ((ContinuousLinearEquiv.refl ℝ F) : F →L[ℝ] F) u := by
    have eq : L.comp P = (ContinuousLinearEquiv.refl ℝ F : F →L[ℝ] F) := by
      ext x
      exact DFunLike.congr_fun hl x
    rw [← eq]
    exact L.hasFDerivAt.comp u ((sm _ hu).differentiableAt (by simp)).hasFDerivAt
  let e := (smooth _ hu).toOpenPartialHomeomorph f d (by simp)
  have src : u ∈ e.source := (smooth _ hu).mem_toOpenPartialHomeomorph_source d (by simp)
  have tgt : L (p u) ∈ e.target := e.map_source src
  have inv : ∀ᶠ v in 𝓝 u, (fderiv ℝ f v).IsInvertible := by
    exact ((smooth _ hu).continuousAt_fderiv (by simp)).preimage_mem_nhds
      (ContinuousLinearEquiv.isOpen.mem_nhds ⟨ContinuousLinearEquiv.refl ℝ F,d.fderiv.symm⟩)
  have te : Tendsto (e.symm ∘ L) (𝓝 (p u)) (𝓝 u) := by
    have z : e.symm (L (p u)) = u := e.left_inv src
    conv_rhs => rw [← z]
    exact (e.symm.continuousAt tgt).tendsto.comp L.continuous.continuousAt
  have hu' : p u ∈ X ∩ V := img ▸ mem_image_of_mem p hu
  have within : ∀ᶠ y in 𝓝 (p u), y ∈ X ∩ V → q y ∈ e.source := by
    rw [← eventually_nhdsWithin_iff]
    exact (cq (p u) hu').preimage_mem_nhdsWithin
      (e.open_source.mem_nhds (by rwa [left _ hu]))
  refine ⟨p ∘ e.symm ∘ L,?_⟩
  filter_upwards [te.eventually (inter_mem (op.mem_nhds hu) inv), within,
    L.continuous.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds tgt),
    ov.mem_nhds hu'.2] with y hy wy ty vy
  have hv : e.symm (L y) ∈ U := hy.1
  obtain ⟨A,hA⟩ : (fderiv ℝ f (e.symm (L y))).IsInvertible := hy.2
  have di : HasFDerivAt f (A : F →L[ℝ] F) (e.symm (L y)) := by
    rw [hA]
    exact ((smooth _ hv).differentiableAt (by simp)).hasFDerivAt
  have de : ContDiffAt ℝ ∞ e.symm (L y) := e.contDiffAt_symm ty di (smooth _ hv)
  refine ⟨(sm _ hv).comp y (de.comp y L.contDiff.contDiffAt),?_,?_⟩
  · have h : p (e.symm (L y)) ∈ X ∩ V := by rw [← img]; exact mem_image_of_mem p hv
    exact h.1
  · intro xy
    have h := wy ⟨xy,vy⟩
    obtain ⟨v,hv',rfl⟩ := (show y ∈ p '' U by rw [img];exact ⟨xy,vy⟩)
    rw [left _ hv'] at h
    exact congrArg p (e.left_inv h)

lemma projective_patch {Y : Set (HSpace n)} (hy : SmoothProj n d Y)
    (x : HSpace n) (hx : x ∈ Y) :
    ∃ R : HSpace n → HSpace n,
       ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ R y ∧ R y ∈ Y ∧ (y ∈ Y → R y = y) := by
  obtain ⟨U,V,g,q,h,ov,hxv,img,cq,left,reg⟩ := hy.2.2 x hx
  obtain ⟨u,hu,rfl⟩ := (show x ∈ (fun t => projPt (g t)) '' U by rw [img]; exact ⟨hx,hxv⟩)
  refine chart_retract (p:=fun t => projPt (g t)) h.1 ?_ hu ov img cq left (reg _ hu)
  intro p hp
  have glass : ContDiffAt ℝ ∞ g p :=
    ((ComplexLocal.smooth h.1 h.2.1).contDiffAt (h.1.mem_nhds hp)).restrict_scalars ℝ
  have coord := contDiffAt_pi.mp glass
  have bar (i : Fin (n+1)) : ContDiffAt ℝ ∞ (fun v => star (g v i)) p :=
    Complex.conjCLE.contDiff.contDiffAt.comp p (coord i)
  apply contDiffAt_pi.mpr
  intro ij
  simp only [projPt, div_eq_mul_inv]
  exact ((coord ij.1).mul (bar ij.2)).mul ((ContDiffAt.sum (𝕜:=ℝ) (s:=Finset.univ)
    (f:=fun i u => g u i * star (g u i)) (fun i _ => (coord i).mul (bar i))).inv
    (OMA.R_wp_hodge_conjecture_R1_H2_R1_H2_R1.normSum_ne_zero' (h.2.2 p hp).1))

end
end SoftCarrier

end

section

open Set Filter Function
open scoped ContDiff Topology
open OMA.S_wp_hodge_conjecture
namespace SoftCarrier
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Set E} {x : E} {n d j : ℕ}

/-- A locally defined retraction can be realized by a global smooth map fixing X
which sends a neighbourhood of the chosen point into X. -/
lemma cutoff {R : E → E}
    (h : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ R y ∧ R y ∈ X ∧ (y ∈ X → R y = y)) :
    ∃ S : E → E, ContDiff ℝ ∞ S ∧ (∀ y ∈ X, S y = y) ∧ ∀ᶠ y in 𝓝 x, S y ∈ X := by
  obtain ⟨f,sf,_,df,_,fx⟩ := exists_contDiff_tsupport_subset (n := ⊤)
    (show {y | ContDiffAt ℝ ∞ R y ∧ R y ∈ X ∧ (y ∈ X → R y = y)} ∈ 𝓝 x from h)
  let b : ContDiffBump (1:ℝ) := ⟨1/4,1/2,by norm_num,by norm_num⟩
  have bz : b 0 = 0 := b.zero_of_le_dist (by norm_num [Real.dist_eq,b])
  let S (y : E) := y + b (f y) • (R y - y)
  have far (y : E) (hy : y ∉ tsupport f) : S =ᶠ[𝓝 y] id := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hz
    change f z = 0 at hz
    simp [S,hz,bz]
  refine ⟨S,contDiff_iff_contDiffAt.mpr ?_,?_,?_⟩
  · intro y
    by_cases hy : y ∈ tsupport f
    · exact contDiffAt_id.add ((b.contDiff.contDiffAt.comp y df.contDiffAt).smul
        ((sf hy).1.sub contDiffAt_id))
    · exact contDiffAt_id.congr_of_eventuallyEq (far y hy)
  · intro y hy
    by_cases inF : y ∈ tsupport f
    · simp [S,(sf inF).2.2 hy]
    · exact (far y inF).eq_of_nhds
  · have hb : ∀ᶠ y in 𝓝 x, f y ∈ Metric.closedBall 1 b.rIn :=
      df.continuous.continuousAt.preimage_mem_nhds (by rw [fx]; exact Metric.closedBall_mem_nhds _ b.rIn_pos)
    filter_upwards [h,hb] with y hy by'
    simpa [S,b.one_of_mem_closedBall by'] using hy.2.1

/-- Compose the cutoff maps. If a point is fixed by the first map,
nearby points are still candidates for the second patch. Once a point
has landed in X, every subsequent map fixes it. -/
lemma finite_retract (hx : IsCompact X)
    (loc : ∀ x ∈ X, ∃ R : E → E, ∀ᶠ y in 𝓝 x,
      ContDiffAt ℝ ∞ R y ∧ R y ∈ X ∧ (y ∈ X → R y = y)) :
    ∃ S : E → E, ContDiff ℝ ∞ S ∧ (∀ y ∈ X, S y = y) ∧ X ⊆ interior (S ⁻¹' X) := by
  classical
  have cuts (a : X) : ∃ S : E → E, ContDiff ℝ ∞ S ∧ (∀ y ∈ X, S y = y) ∧
      a.val ∈ interior (S ⁻¹' X) := by
    obtain ⟨R,h⟩ := loc _ a.property
    obtain ⟨S,d,f,g⟩ := cutoff h
    exact ⟨S,d,f,mem_interior_iff_mem_nhds.mpr g⟩
  choose R d f h using cuts
  let U (a : X) := interior (R a ⁻¹' X)
  obtain ⟨s,cover⟩ := hx.elim_finite_subcover U (fun _ => isOpen_interior)
    (fun y hy => mem_iUnion.mpr ⟨⟨y,hy⟩,h _⟩)
  have aux (t : Finset X) : ∃ S : E → E, ContDiff ℝ ∞ S ∧ (∀ y ∈ X, S y = y) ∧
      ∀ y ∈ X, ∀ a ∈ t, y ∈ U a → ∀ᶠ z in 𝓝 y, S z ∈ X := by
    induction t using Finset.induction_on with
    | empty => exact ⟨id,contDiff_id,fun _ _ => rfl,by simp⟩
    | @insert a t _ ih =>
      obtain ⟨S,ds,fs,hs⟩ := ih
      refine ⟨R a ∘ S,(d a).comp ds,fun y hy => by simp only [comp_apply,fs y hy,f a y hy],?_⟩
      intro y hy b hb e
      rcases Finset.mem_insert.mp hb with rfl|hb
      · have cy : Tendsto S (𝓝 y) (𝓝 y) := by
          simpa only [fs y hy] using (ds.continuous.tendsto y)
        exact cy.eventually (show ∀ᶠ z in 𝓝 y, R _ z ∈ X from mem_interior_iff_mem_nhds.mp e)
      · filter_upwards [hs y hy b hb e] with z hz
        rwa [comp_apply, f _ _ hz]
  obtain ⟨S,ds,fs,hs⟩ := aux s
  refine ⟨S,ds,fs,fun y hy => ?_⟩
  obtain ⟨a,ha,u⟩ := mem_iUnion₂.mp (cover hy)
  exact mem_interior_iff_mem_nhds.mpr (hs y hy a ha u)

lemma smooth_retraction {Y : Set (HSpace n)} (hy : SmoothProj n d Y) :
    ∃ S : HSpace n → HSpace n, ContDiff ℝ ∞ S ∧ (∀ y ∈ Y, S y = y) ∧
      Y ⊆ interior (S ⁻¹' Y) :=
  finite_retract (OMA.R_wp_hodge_conjecture_R1_H2_R1_H2_R1.projective_compact hy.1) (projective_patch hy)

end
end SoftCarrier

end

section

open Set Filter Function
open scoped ContDiff Topology
open OMA.S_wp_hodge_conjecture
namespace SoftCarrier
noncomputable section
open SmallChainsProof SmallChainsProof.W863RegisteredSubdivision SmallChainsProof.W863SupportClasses
open WordPrism hiding boundary
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Set E}
  {I : Type} {n d j : ℕ} {r : ℝ}


lemma render_smooth (A : Realization X r) (sm : ContDiff ℝ ∞ A.R)
    {z : Word j E} (hz : small X r z) :
    IsSmoothSimplex (A.render j z) := by
  let a : Param j → Fin (j+1) → ℝ := fun x => Fin.cons (1 - ∑ i, x i) x
  have da (l : ℕ) : ContDiff ℝ l a := by
    apply contDiff_pi.mpr
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [a,Fin.cons_zero]
      exact contDiff_const.sub (ContDiff.sum fun i _ => contDiff_apply ℝ ℝ i)
    · simp only [a,Fin.cons_succ]
      exact contDiff_apply ℝ ℝ i
  have ea (x : BarySimplex j) : a (fun i => x.val i.succ) = x.val := by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [a,Fin.cons_zero]
      have hx := x.property.2
      rw [Fin.sum_univ_succ] at hx
      linarith
    · simp [a]
  refine ⟨fun x => A.R (∑ i, a x i • z i),fun l => ?_,fun t => ?_⟩
  · exact (contDiff_infty.mp sm l).comp
      (ContDiff.sum fun i _ => (contDiff_pi.mp (da l) i).smul contDiff_const)
  · simp only [A.run hz,ea t,mix]

omit [NormedSpace ℝ E] in
lemma supported_sum {c b : Chain j E} (hc : ChainIn X c) (hb : ChainIn X b) :
    ChainIn X (c+b) :=
  (mem_supportedChains X _).mp ((supportedChains j X).add_mem
    ((mem_supportedChains X _).mpr hc) ((mem_supportedChains X _).mpr hb))

/-- The same subdivision gives mesh control and control of every
straightened simplex inside one of the prescribed open sets. -/
lemma adapted (A : Realization X r) (pr : 0 < r) (sm : ContDiff ℝ ∞ A.R)
    {U : I → Set E} (op : ∀ i, IsOpen (U i))
    (c : Chain j E) (xc : ChainIn X c) (cc : IsCycle c)
    (cover : ∀ s, c s ≠ 0 → ∀ t, ∃ i, s t ∈ U i) :
    ∃ u : Chain j E, IsCycle u ∧
      (∀ s, u s ≠ 0 → fine X r j s ∧
        ∃ i, ∀ t, A.R (mix (vertices s) t) ∈ U i) ∧
      ∃ b, ChainIn X b ∧ boundary j b = c-u := by
  let D := {q : E × ℝ | 0 < q.2 ∧ ∃ i, MapsTo A.R (Metric.closedBall q.1 q.2) (U i)}
  let W (q : D) := Metric.ball q.val.1 q.val.2
  have cov (s : Simplex j E) (hs : s ∈ c.support) (t) : ∃ q, s t ∈ W q := by
    have ns := Finsupp.mem_support_iff.mp hs
    obtain ⟨i,hi⟩ := cover s ns t
    have mem : A.R (s t) ∈ U i := by rw [A.fix _ (xc s ns t)];exact hi
    obtain ⟨δ,pδ,hδ⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
      (sm.continuous.continuousAt.preimage_mem_nhds ((op i).mem_nhds mem))
    exact ⟨⟨(s t,δ),pδ,i,hδ⟩,Metric.mem_ball_self pδ⟩
  obtain ⟨a,ha⟩ := W863SmallChains.eventually_subordinate c W (fun _ => Metric.isOpen_ball) cov
  obtain ⟨b,hb⟩ := W863SmallChains.eventually_diameter c pr
  let N := max a b
  obtain ⟨inside,cyc,fill⟩ := iterate_representative N c xc cc
  refine ⟨_,cyc,?_,fill⟩
  intro s hs
  have h := Finsupp.mem_support_iff.mpr hs
  refine ⟨⟨inside s hs,hb N (le_max_right ..) s h⟩,?_⟩
  obtain ⟨q,hq⟩ := (W863SmallChains.mem_small W _).mp (ha N (le_max_left ..)) s h
  obtain ⟨i,hi⟩ := q.property.2
  exact ⟨i,fun t => hi (mix_close (vertices s) t _ fun l =>
    (Metric.mem_ball.mp (hq (_root_.stdSimplex.vertex l))).le)⟩

/-- In every degree a continuous cycle on a relatively open part has a smooth
representative there, subordinate to the prescribed cover and homologous in X.
This version only needs the cover to contain the image of the input chain. -/
lemma smooth_small {Y : Set (HSpace n)} (hy : SmoothProj n d Y)
    {U : I → Set (HSpace n)} (op : ∀ i, IsOpen (U i))
    (c : Chain j (HSpace n)) (xc : ChainIn Y c) (cc : IsCycle c)
    (cover : ∀ s, c s ≠ 0 → ∀ t, ∃ i, s t ∈ U i) :
    ∃ v : Chain j (HSpace n), ChainIn Y v ∧ IsSmoothChain v ∧ IsCycle v ∧
      (∀ s, v s ≠ 0 → ∃ i, ∀ t, s t ∈ U i) ∧
      ∃ b, ChainIn Y b ∧ boundary j b = c-v := by
  obtain ⟨R,sm,fx,nb⟩ := smooth_retraction hy
  obtain ⟨ρ,pρ,tube⟩ := (OMA.R_wp_hodge_conjecture_R1_H2_R1_H2_R1.projective_compact hy.1).exists_thickening_subset_open
    isOpen_interior nb
  let A : Realization Y (ρ/2) := ⟨interior (R ⁻¹' Y),R,ρ,half_lt_self pρ,tube,
    sm.continuous.continuousOn,fun w ht => (show w ∈ R ⁻¹' Y from interior_subset ht),fx⟩
  obtain ⟨u,cu,h,b,xb,eb⟩ := adapted A (half_pos pρ) sm op c xc cc cover
  obtain ⟨e,xe,ee⟩ := A.straight (fun s hs => (h s hs).1) cu
  let v := A.chain j (vertexChain j u)
  have good : ∀ s, v s ≠ 0 → (∀ t, s t ∈ Y) ∧ IsSmoothSimplex s ∧ ∃ i, ∀ t, s t ∈ U i := by
    apply carry ((A.chain j).comp (vertexChain j)) u
      (fun s : Simplex j (HSpace n) => (∀ t, s t ∈ Y) ∧ IsSmoothSimplex s ∧ ∃ i, ∀ t, s t ∈ U i)
    intro s hs
    rw [LinearMap.comp_apply,vertex_unit,A.unit]
    obtain ⟨fine_s,i,hi⟩ := h s hs
    have hz := small_vertices fine_s
    apply on_single (fun s : Simplex j (HSpace n) =>
      (∀ t, s t ∈ Y) ∧ IsSmoothSimplex s ∧ ∃ i, ∀ t, s t ∈ U i)
    refine ⟨fun t => ?_,render_smooth A sm hz,i,fun t => ?_⟩
    · rw [A.run hz]
      exact A.hit (A.near hz t)
    · rw [A.run hz]
      exact hi t
  refine ⟨v,fun s hs => (good s hs).1,fun s hs => (good s hs).2.1,
    moved_cycle cu ee,fun s hs => (good s hs).2.2,b+e,supported_sum xb xe,?_⟩
  change boundary j e = u - v at ee
  rw [map_add,eb,ee]
  abel

end
end SoftCarrier

end

section

open OMA.S_wp_hodge_conjecture in
theorem LocalCap.baryZero_eq (t t' : BarySimplex 0) : t = t' := by
  have : Subsingleton (Fin (0 + 1)) :=
    ⟨fun a b => Fin.ext (by have := a.isLt; have := b.isLt; omega)⟩
  exact Subsingleton.elim t t'

section

open OMA.S_wp_hodge_conjecture Set Filter
open scoped Topology BigOperators
noncomputable section
namespace LocalCap

variable {E : Type} [TopologicalSpace E] {j : ℕ} {X U V Y : Set E}

def On (X : Set E) {j : ℕ} (c : Chain j E) : Prop := ChainIn X c

namespace On
open SmallChainsProof.W863SupportClasses
variable {c d : Chain j E}

lemma mem (X : Set E) (c : Chain j E) : c ∈ supportedChains j X ↔ On X c :=
  mem_supportedChains X c

lemma mono (h : On X c) (s : X ⊆ Y) : On Y c :=
  fun t ht x => s (h t ht x)

lemma both (h : On X c) (g : On Y c) : On (X ∩ Y) c :=
  fun s hs x => ⟨h s hs x,g s hs x⟩

lemma zero (X : Set E) : On X (0 : Chain j E) :=
  (mem X 0).mp (zero_mem _)

lemma univ (c : Chain j E) : On Set.univ c := fun _ _ _ => trivial

lemma empty (h : On ∅ c) : c = 0 := by
  ext s
  by_contra hn
  exact h s hn (_root_.stdSimplex.vertex 0)

lemma add (h : On X c) (g : On X d) : On X (c+d) :=
  (mem X _).mp (add_mem ((mem X c).mpr h) ((mem X d).mpr g))

lemma sub (h : On X c) (g : On X d) : On X (c-d) :=
  (mem X _).mp (sub_mem ((mem X c).mpr h) ((mem X d).mpr g))

lemma neg (h : On X c) : On X (-c) :=
  (mem X _).mp (neg_mem ((mem X c).mpr h))

lemma scale (h : On X c) (r : ℚ) : On X (r • c) :=
  (mem X _).mp ((supportedChains j X).smul_mem r ((mem X c).mpr h))

lemma sum {I : Type} {S : Finset I} {u : I → Chain j E}
    (h : ∀ i ∈ S, On X (u i)) : On X (∑ i ∈ S, u i) :=
  (mem X _).mp (Submodule.sum_mem _ fun i hi => (mem X _).mpr (h i hi))

lemma atom {s : Simplex j E} (r : ℚ) (h : ∀ x, s x ∈ X) :
    On X (Finsupp.single s r) := by
  classical
  intro t ht
  have : t = s := by
    by_contra ne
    exact ht (Finsupp.single_eq_of_ne ne)
  exact this.symm ▸ h

lemma bd {c : Chain (j+1) E} (h : On X c) : On X (boundary j c) := by
  apply WordPrism.carry (boundary j) c (fun s => ∀ t, s t ∈ X)
  intro s hs
  change On X (boundary j (Finsupp.single s 1))
  rw [boundary,Finsupp.linearCombination_single,one_smul]
  exact sum fun _ _ => atom _ fun x => h s hs _

lemma support {s : Simplex j E} (h : On X c) (hs : s ∈ c.support) (x) :
    s x ∈ X := h s (Finsupp.mem_support_iff.mp hs) x

end On

def carrier (c : Chain j E) : Set E := ⋃ s ∈ c.support, range s

lemma compact_carrier (c : Chain j E) : IsCompact (carrier c) :=
  c.support.isCompact_biUnion fun s _ => isCompact_range s.continuous

lemma on_carrier (c : Chain j E) : On (carrier c) c :=
  fun s hs t => mem_iUnion.mpr ⟨s,mem_iUnion.mpr
    ⟨Finsupp.mem_support_iff.mpr hs,t,rfl⟩⟩

lemma On.carrier_sub {c : Chain j E} (h : On X c) : carrier c ⊆ X := by
  intro x hx
  obtain ⟨s,hx⟩ := mem_iUnion.mp hx
  obtain ⟨hs,t,rfl⟩ := mem_iUnion.mp hx
  exact h.support hs t

lemma misses {x : E} {c : Chain j E} :
    On {x}ᶜ c ↔ x ∉ carrier c := by
  constructor
  · intro h hx
    exact h.carrier_sub hx rfl
  · intro h
    exact (on_carrier c).mono fun y hy he => h ((show y = x from he) ▸ hy)

lemma On.near [T2Space E] {x : E} {c : Chain j E} (h : On {x}ᶜ c) :
    ∀ᶠ y in 𝓝 x, On {y}ᶜ c :=
  ((compact_carrier c).isClosed.isOpen_compl.eventually_mem (misses.mp h)).mono
    fun _ hy => misses.mpr hy

def Cut (U V : Set E) {j : ℕ} (c : Chain j E) : Prop :=
  ∃ u v, On U u ∧ On V v ∧ c = u+v

namespace Cut

lemma of_small {c : Chain j E}
    (h : ∀ s ∈ c.support, (∀ x, s x ∈ U) ∨ (∀ x, s x ∈ V)) : Cut U V c := by
  classical
  let u := c.filter (fun s => ∀ x, s x ∈ U)
  refine ⟨u,c-u,?_,?_,by abel⟩
  · intro s hs
    by_contra hn
    exact hs (by simp only [u,Finsupp.filter_apply,if_neg hn])
  · intro s hs
    by_cases e : ∀ x, s x ∈ U
    · exact False.elim (hs (by simp only [u,Finsupp.sub_apply,Finsupp.filter_apply,if_pos e,sub_self]))
    have a : s ∈ c.support := by
      rw [Finsupp.mem_support_iff]
      simpa only [u,Finsupp.sub_apply,Finsupp.filter_apply,if_neg e,sub_zero] using hs
    exact (h s a).resolve_left e

lemma left {c : Chain j E} (h : On U c) (V : Set E) : Cut U V c :=
  ⟨c,0,h,On.zero V,(add_zero _).symm⟩

lemma zero (U V : Set E) : Cut U V (0 : Chain j E) := left (On.zero U) V

lemma add {c d : Chain j E} (h : Cut U V c) (g : Cut U V d) : Cut U V (c+d) := by
  obtain ⟨u,v,hu,hv,rfl⟩ := h
  obtain ⟨r,s,hr,hs,rfl⟩ := g
  exact ⟨_,_,hu.add hr,hv.add hs,by abel⟩

open SmallChainsProof.W863RegisteredSubdivision SmallChainsProof.W863SmallChains

lemma corrections {c : Chain j E} (h : Cut U V c) : Cut U V (correction j c) := by
  obtain ⟨u,v,hu,hv,rfl⟩ := h
  exact ⟨_,_,correction_inside _ hu,correction_inside _ hv,map_add _ _ _⟩

lemma subdivide {c : Chain j E} (h : Cut U V c) : Cut U V (subdivision j c) := by
  obtain ⟨u,v,hu,hv,rfl⟩ := h
  exact ⟨_,_,iterate_inside 1 u hu,iterate_inside 1 v hv,map_add _ _ _⟩

lemma descend (N : ℕ) (c : Chain (j+1) E) (hc : On X c)
    (b : Cut U V (boundary j c)) (h : Cut U V (((subdivision (j+1))^[N]) c)) :
    ∃ w : Chain (j+2) E, On X w ∧ Cut U V (c - boundary (j+1) w) := by
  induction N generalizing c with
  | zero => exact ⟨0,On.zero X,by rw [map_zero,sub_zero]; exact h⟩
  | succ N ih =>
    rw [Function.iterate_succ_apply] at h
    have d := b.subdivide
    rw [← boundary_subdivision] at d
    obtain ⟨w,hw,cut⟩ := ih _ (show On X (subdivision (j+1) c) from iterate_inside 1 _ hc) d h
    refine ⟨w+correction (j+1) c,hw.add (correction_inside _ hc),?_⟩
    rw [map_add,boundary_correction_succ]
    convert cut.add b.corrections using 1
    abel

lemma split {A B : Set E} {c : Chain (j+1) E}
    (hc : On X c) (op : IsOpen A) (oq : IsOpen B) (cov : On (A ∪ B) c)
    (l : X ∩ A ⊆ U) (r : X ∩ B ⊆ V) (b : Cut U V (boundary j c)) :
    ∃ w : Chain (j+2) E, On X w ∧ Cut U V (c - boundary (j+1) w) := by
  let O : Bool → Set E := fun u => if u then B else A
  have os (u : Bool) : IsOpen (O u) := by cases u <;> simp [O,op,oq]
  have cv (s : Simplex (j+1) E) (hs : s ∈ c.support) (y) : ∃ i, s y ∈ O i := by
    rcases cov.support hs y with h|h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  obtain ⟨N,hN⟩ := eventually_subordinate c O os cv
  apply descend N c hc b
  have hy : On X (((subdivision (j+1))^[N]) c) := iterate_inside _ _ hc
  apply of_small
  intro s hs
  obtain ⟨i,hi⟩ := (mem_small O _).mp (hN N le_rfl) s hs
  cases i
  · exact Or.inl fun y => l ⟨hy.support hs y,hi y⟩
  · exact Or.inr fun y => r ⟨hy.support hs y,hi y⟩

end Cut

end LocalCap
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter
open scoped Topology BigOperators
noncomputable section
namespace LocalCap

variable {E F : Type} [TopologicalSpace E] [TopologicalSpace F] {j : ℕ}
    {X U V : Set E} {Y : Set F} {c d : Chain j E}

/-- Bounds in a set. The right hand side is an equality of actual chains. -/
def Fills (X : Set E) {j : ℕ} (c : Chain j E) : Prop :=
  ∃ w : Chain (j+1) E, On X w ∧ boundary j w = c

namespace Fills

lemma mono (h : Fills X c) (g : X ⊆ U) : Fills U c := by
  obtain ⟨w,hw,rfl⟩ := h
  exact ⟨w,hw.mono g,rfl⟩

lemma add (h : Fills X c) (g : Fills X d) : Fills X (c+d) := by
  obtain ⟨w,hw,rfl⟩ := h
  obtain ⟨v,hv,rfl⟩ := g
  exact ⟨_,hw.add hv,map_add _ _ _⟩

lemma sub (h : Fills X c) (g : Fills X d) : Fills X (c-d) := by
  obtain ⟨w,hw,rfl⟩ := h
  obtain ⟨v,hv,rfl⟩ := g
  exact ⟨_,hw.sub hv,map_sub _ _ _⟩

lemma zero (X : Set E) : Fills X (0 : Chain j E) := ⟨0,On.zero _,map_zero _⟩

lemma plus (h : Fills X (c-d)) (g : Fills X d) : Fills X c := by
  simpa only [sub_add_cancel] using h.add g

lemma bd {w : Chain (j+1) E} (h : On X w) : Fills X (boundary j w) := ⟨w,h,rfl⟩

end Fills

def wt (j : ℕ) : Chain j E →ₗ[ℚ] ℚ := Finsupp.linearCombination ℚ (fun _ => 1)

lemma wt_one (s : Simplex j E) : wt j (Finsupp.single s 1) = 1 := by
  rw [wt,Finsupp.linearCombination_single,one_smul]

def parity (j : ℕ) := ∑ i : Fin (j+2), (-1 : ℚ)^i.val

lemma parity_zero : parity 0 = 0 := by simp [parity,Fin.sum_univ_two]

lemma parity_succ (j : ℕ) : parity (j+1) = 1-parity j := by
  unfold parity
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero,pow_zero,Fin.val_succ,pow_succ,mul_neg_one,Finset.sum_neg_distrib]
  rw [sub_eq_add_neg]

lemma wt_bd (z : Chain (j+1) E) : wt j (boundary j z) = parity j * wt (j+1) z := by
  let L := (wt j (E:=E)).comp (boundary j)
  have h : L z = (parity j • wt (j+1)) z := by
    apply WordPrism.agree
    intro s _
    unfold L
    rw [LinearMap.comp_apply,LinearMap.smul_apply,wt_one,smul_eq_mul,mul_one]
    rw [boundary,Finsupp.linearCombination_single,one_smul,map_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [wt,Finsupp.linearCombination_single,smul_eq_mul,mul_one]
  exact h

def Closed {j : ℕ} (z : Chain j E) : Prop := IsCycle z ∧ (j = 0 → wt j z = 0)

namespace Closed

lemma bd (w : Chain (j+1) E) : Closed (boundary j w) := by
  refine ⟨WordPrism.edge_cycle j w,?_⟩
  intro h
  subst j
  rw [wt_bd,parity_zero,zero_mul]

lemma sub (h : Closed c) (g : Closed d) : Closed (c-d) := by
  constructor
  · cases j with
    | zero => trivial
    | succ j =>
      change boundary j (c-d) = 0
      rw [map_sub,show boundary j c = 0 from h.1,show boundary j d = 0 from g.1,sub_zero]
  · intro e
    rw [map_sub,h.2 e,g.2 e,sub_zero]

lemma scale (h : Closed c) (r : ℚ) : Closed (r • c) := by
  constructor
  · cases j with
    | zero => trivial
    | succ j =>
      change boundary j (r • c) = 0
      rw [map_smul,show boundary j c = 0 from h.1,smul_zero]
  · intro e
    rw [map_smul,h.2 e,smul_zero]

lemma pos {c : Chain (j+1) E} (h : boundary j c = 0) : Closed c :=
  ⟨h,fun e => by omega⟩

end Closed

section Transport
variable [Zero F] {f : E → F}

open scoped Classical in
def sendSimplex (f : E → F) (s : Simplex j E) : Simplex j F :=
  if h : Continuous (f ∘ s) then ⟨_,h⟩ else ContinuousMap.const _ 0

def send (f : E → F) (j : ℕ) : Chain j E →ₗ[ℚ] Chain j F :=
  Finsupp.lmapDomain ℚ ℚ (sendSimplex f)

lemma send_one (f : E → F) (s : Simplex j E) : send f j (Finsupp.single s 1) =
    Finsupp.single (sendSimplex f s) 1 := Finsupp.mapDomain_single

lemma send_eval (df : ContinuousOn f X) {s : Simplex j E} (hs : ∀ z, s z ∈ X)
    (y : BarySimplex j) : sendSimplex f s y = f (s y) := by
  rw [sendSimplex,dif_pos (df.comp_continuous s.continuous hs)]
  rfl

lemma On.send_to (h : On X c) (df : ContinuousOn f X) (hf : MapsTo f X Y) :
    On Y (send f j c) := by
  apply WordPrism.carry (send f j) c (fun t => ∀ y, t y ∈ Y)
  intro s hs
  change On Y (send f j (Finsupp.single s 1))
  rw [send_one]
  exact On.atom _ fun y => (send_eval df (h s hs) y).symm ▸ hf (h s hs y)

lemma On.send_carrier (h : On X c) (df : ContinuousOn f X) {W : Set E}
    (w : On W c) (hf : ∀ x ∈ X, x ∈ W → f x ∈ Y) : On Y (send f j c) :=
  (h.both w).send_to (df.mono inter_subset_left) (fun x hx => hf x hx.1 hx.2)

lemma send_bd {c : Chain (j+1) E} (df : ContinuousOn f X) (h : On X c) :
    boundary j (send f (j+1) c) = send f j (boundary j c) := by
  apply WordPrism.agree ((boundary j).comp (send f (j+1))) ((send f j).comp (boundary j)) c
  intro s hs
  rw [LinearMap.comp_apply,LinearMap.comp_apply,send_one,boundary,boundary,
    Finsupp.linearCombination_single,Finsupp.linearCombination_single,one_smul,one_smul,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : simplexFace (sendSimplex f s) i = sendSimplex f (simplexFace s i) := by
    apply ContinuousMap.ext
    intro y
    rw [send_eval df (fun x => h s hs (_root_.stdSimplex.map i.succAbove x))]
    exact send_eval df (h s hs) _
  rw [e]
  exact Finsupp.mapDomain_single.symm

lemma send_back [Zero E] {g : F → E} (df : ContinuousOn f X) (dg : ContinuousOn g Y)
    (hf : MapsTo f X Y) (left : ∀ x ∈ X, g (f x) = x) (h : On X c) :
    send g j (send f j c) = c := by
  apply WordPrism.agree ((send g j).comp (send f j)) LinearMap.id c
  intro s hs
  rw [LinearMap.comp_apply,LinearMap.id_apply,send_one,send_one]
  congr 1
  apply ContinuousMap.ext
  intro y
  have ht (x) : sendSimplex f s x ∈ Y := by
    rw [send_eval df (h s hs)]
    exact hf (h s hs x)
  rw [send_eval dg ht,send_eval df (h s hs),left _ (h s hs y)]

lemma Fills.send_to (h : Fills X c) (df : ContinuousOn f X) (hf : MapsTo f X Y) :
    Fills Y (send f j c) := by
  obtain ⟨b,hb,rfl⟩ := h
  exact ⟨_,hb.send_to df hf,send_bd df hb⟩

lemma send_closed (hc : Closed c) (df : ContinuousOn f X) (h : On X c) :
    Closed (send f j c) := by
  cases j with
  | zero =>
    refine ⟨trivial,fun _ => Eq.trans ?_ (hc.2 rfl)⟩
    apply WordPrism.agree ((wt 0).comp (send f 0)) (wt 0) c
    intro s _
    rw [LinearMap.comp_apply,send_one,wt_one,wt_one]
  | succ j =>
    apply Closed.pos
    rw [send_bd df h,show boundary j c = 0 from hc.1,map_zero]

end Transport

end LocalCap
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter
open scoped Topology BigOperators
noncomputable section
namespace LocalCap

section Points
variable {E : Type} [TopologicalSpace E] {X : Set E} {j : ℕ}
    {p : E} {c : Chain j E}

def point (j : ℕ) (p : E) : Chain j E :=
  Finsupp.single (ContinuousMap.const _ p) 1

lemma point_on (hp : p ∈ X) (j : ℕ) : On X (point j p) :=
  On.atom _ fun _ => hp

lemma point_wt (j : ℕ) (p : E) : wt j (point j p) = 1 := wt_one _

lemma point_bd (j : ℕ) (p : E) :
    boundary j (point (j+1) p) = parity j • point j p := by
  rw [point,boundary,Finsupp.linearCombination_single,one_smul,parity,Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [point,Finsupp.smul_single,smul_eq_mul,mul_one]
  rfl

lemma Fills.constant [Zero E] (hc : Closed c) (hp : p ∈ X) :
    Fills X (send (fun _ : E => p) j c) := by
  have eq : send (fun _ : E => p) j c = wt j c • point j p := by
    let g : Chain j E →ₗ[ℚ] Chain j E := (wt j).smulRight (point j p)
    apply WordPrism.agree _ g c
    intro s _
    rw [send_one]
    change _ = wt j (Finsupp.single s 1) • point j p
    rw [wt_one,one_smul]
    unfold point
    congr 1
    apply ContinuousMap.ext
    intro y
    exact send_eval (f:=fun _ : E => p) (s:=s) (X:=Set.univ) continuous_const.continuousOn
      (fun _ => trivial) y
  rw [eq]
  cases j with
  | zero =>
    rw [hc.2 rfl,zero_smul]
    exact Fills.zero _
  | succ j =>
    have he := wt_bd c
    rw [show boundary j c = 0 from hc.1,map_zero] at he
    refine ⟨_,(point_on hp (j+2)).scale (wt (j+1) c),?_⟩
    rw [map_smul,point_bd,smul_smul,parity_succ,mul_sub,mul_one,mul_comm _ (parity j),
      ← he,sub_zero]

end Points

section Segment
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {j : ℕ} {X : Set E}
    {c : Chain j E} {f : E → E}

def line (f : E → E) (x : E) (r : ℝ) := x + r • (f x - x)

def move (f : E → E) (hf : Continuous f) : WordPrism.Motion E :=
  fun n s =>
    ⟨fun p => line f (s p.1) (p.2.val 1),by
      have h := s.continuous.comp (continuous_fst (Y:=BarySimplex 1))
      have t : Continuous (fun p : BarySimplex n × BarySimplex 1 => p.2.val 1) :=
        (continuous_apply _).comp (continuous_subtype_val.comp continuous_snd)
      exact h.add (t.smul ((hf.comp h).sub h))⟩

lemma line_fill (hf : Continuous f) (hc : IsCycle c)
    (good : ∀ s, c s ≠ 0 → ∀ x, ∀ r ∈ Icc (0:ℝ) 1, line f (s x) r ∈ X) :
    Fills X (c - send f j c) := by
  let H := move f hf
  refine ⟨WordPrism.sweep H j c,WordPrism.sweep_inside H ?_,?_⟩
  · exact fun s hs p => good s hs p.1 _ ⟨p.2.property.1 _,_root_.stdSimplex.le_one _ _⟩
  · refine WordPrism.sweep_bound (fun _ _ => True) H (fun _ => sendSimplex f)
      ?_ ?_ ?_ c hc (fun _ _ => trivial)
    · intro n s _
      apply ContinuousMap.ext
      intro y
      change line f (s y) ((_root_.stdSimplex.vertex (0 : Fin 2) : BarySimplex 1).val 1) = _
      simp [line]
    · intro n s _
      apply ContinuousMap.ext
      intro y
      rw [send_eval (hf.continuousOn (s:=Set.univ)) (fun _ => trivial)]
      change line f (s y) ((_root_.stdSimplex.vertex (1 : Fin 2) : BarySimplex 1).val 1) = _
      simp [line]
    · intros
      rfl

lemma line_inside {U : Set E} (hf : Continuous f) (hc : IsCycle c) (h : On U c)
    (good : ∀ x ∈ U, ∀ r ∈ Icc (0:ℝ) 1, line f x r ∈ X) :
    Fills X (c - send f j c) :=
  line_fill hf hc fun s hs x => good _ (h s hs x)

lemma cone (hc : Closed c) {p : E} (hp : p ∈ X)
    (good : ∀ s, c s ≠ 0 → ∀ x, ∀ r ∈ Icc (0:ℝ) 1,
      line (fun _ => p) (s x) r ∈ X) : Fills X c :=
  (line_fill continuous_const hc.1 good).plus (Fills.constant hc hp)

lemma fill_all (hc : Closed c) : Fills Set.univ c :=
  cone hc (p:=(0:E)) trivial fun _ _ _ _ _ => trivial

lemma fill_convex (cv : Convex ℝ X) (ne : X.Nonempty) (h : On X c)
    (hc : Closed c) : Fills X c := by
  obtain ⟨p,hp⟩ := ne
  apply cone hc hp
  intro s hs x r hr
  rw [line,smul_sub,show s x + (r • p - r • s x) = (1-r) • s x + r • p by
    rw [sub_smul,one_smul]; abel]
  exact cv (h s hs x) hp (sub_nonneg.mpr hr.2) hr.1 (sub_add_cancel _ _)

end Segment

end LocalCap
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter
open scoped Topology BigOperators
noncomputable section
namespace LocalCap

variable {E : Type} [TopologicalSpace E] {j r : ℕ} {U V X : Set E}

def Acyclic (U : Set E) (j : ℕ) : Prop :=
  ∀ z : Chain j E, On U z → Closed z → Fills U z

def RankOne (U : Set E) (j : ℕ) : Prop :=
  ∀ z : Chain j E, On U z → Closed z → ¬ Fills U z →
  ∀ c : Chain j E, On U c → Closed c → ∃ s : ℚ, Fills U (c-s • z)

def Profile (U : Set E) (r : ℕ) : Prop :=
  ∀ j, (j+1 ≠ r → Acyclic U j) ∧ RankOne U j

lemma profile_empty : Profile (∅ : Set E) 0 := by
  have a (j) : Acyclic (∅ : Set E) j := by
    intro z hz _
    rw [hz.empty]
    exact Fills.zero _
  exact fun j => ⟨fun _ => a j,fun z h g nf => (nf (a j z h g)).elim⟩

structure Sides (U V : Set E) (c u v : Chain j E) : Prop where
  left : On U u
  right : On V v
  eqn : Fills (U ∪ V) (c-(u+v))

namespace Sides
variable {c u v z p q : Chain j E}

lemma exist (op : IsOpen U) (oq : IsOpen V) (h : On (U ∪ V) c) (g : Closed c) :
    ∃ u v, Sides U V c u v := by
  cases j with
  | zero =>
    have a : Cut U V c := by
      apply Cut.of_small
      intro s hs
      let t : BarySimplex 0 := _root_.stdSimplex.vertex 0
      rcases h.support hs t with hy|hy
      · exact .inl fun y => by rw [LocalCap.baryZero_eq y t]; exact hy
      · exact .inr fun y => by rw [LocalCap.baryZero_eq y t]; exact hy
    obtain ⟨u,v,hu,hv,rfl⟩ := a
    exact ⟨_,_,hu,hv,by rw [sub_self]; exact Fills.zero _⟩
  | succ j =>
    have b : Cut U V (boundary j c) := by rw [show boundary j c = 0 from g.1]; exact Cut.zero _ _
    obtain ⟨w,hw,u,v,hu,hv,e⟩ :=
      Cut.split h op oq h inter_subset_right inter_subset_right b
    exact ⟨_,_,hu,hv,w,hw,by rw [← e]; abel⟩

lemma diff (a : Sides U V c u v) (b : Sides U V z p q) (s : ℚ) :
    Sides U V (c-s • z) (u-s • p) (v-s • q) := by
  obtain ⟨r,hr,er⟩ := a.eqn
  obtain ⟨w,hw,ew⟩ := b.eqn
  refine ⟨a.left.sub (b.left.scale s),a.right.sub (b.right.scale s),_,hr.sub (hw.scale s),?_⟩
  rw [map_sub,map_smul,er,ew,smul_sub,smul_add]
  abel

lemma close (a : Sides U V c u v) (g : Closed c) : Closed (u+v) := by
  obtain ⟨w,_,e⟩ := a.eqn
  have b := g.sub (Closed.bd w)
  rwa [e,sub_sub_cancel] at b

lemma join (a : Sides U V c u v) {p q : Chain j E}
    (l : Fills U p) (r : Fills V q) (e : p+q = u+v) : Fills (U ∪ V) c := by
  apply a.eqn.plus
  rw [← e]
  exact (l.mono subset_union_left).add (r.mono subset_union_right)

variable (al : ∀ j, Acyclic U j) (ar : ∀ j, Acyclic V j)
include al ar

lemma if_zero {c u v : Chain 0 E} (a : Sides U V c u v) (g : Closed c)
    (zero : wt 0 u = 0) : Fills (U ∪ V) c := by
  have z := (a.close g).2 rfl
  rw [map_add,zero,zero_add] at z
  exact a.join (al _ _ a.left ⟨trivial,fun _ => zero⟩)
    (ar _ _ a.right ⟨trivial,fun _ => z⟩) rfl

lemma at_zero {c u v : Chain 0 E} (a : Sides U V c u v) (g : Closed c)
    (hp : (U ∩ V).Nonempty) : Fills (U ∪ V) c := by
  obtain ⟨x,hx⟩ := hp
  let w := wt 0 u • point 0 x
  have hw : wt 0 w = wt 0 u := by simp [w,point_wt]
  have z := (a.close g).2 rfl
  rw [map_add] at z
  have gl : Closed (u-w) := ⟨trivial,fun _ => by rw [map_sub,hw,sub_self]⟩
  have gr : Closed (w+v) := ⟨trivial,fun _ => by rw [map_add,hw,z]⟩
  exact a.join (al _ _ (a.left.sub ((point_on hx.1 0).scale _)) gl)
    (ar _ _ (((point_on hx.2 0).scale _).add a.right) gr) (by abel)

omit al ar in
lemma balance {c u v : Chain (j+1) E} (a : Sides U V c u v) (g : Closed c) :
    boundary j v = -boundary j u := by
  have h : boundary j (u+v) = 0 := (a.close g).1
  rw [map_add,add_comm] at h
  exact eq_neg_of_add_eq_zero_left h

omit al ar in
lemma cut_on {c u v : Chain (j+1) E} (a : Sides U V c u v) (g : Closed c) :
    On (U ∩ V) (boundary j u) := by
  have h := a.right.bd.neg
  rw [a.balance g,neg_neg] at h
  exact a.left.bd.both h

lemma at_pos {c u v : Chain (j+1) E} (a : Sides U V c u v) (g : Closed c)
    (hf : Fills (U ∩ V) (boundary j u)) : Fills (U ∪ V) c := by
  obtain ⟨w,hw,e⟩ := hf
  have gl : Closed (u-w) := Closed.pos (by rw [map_sub,e,sub_self])
  have gr : Closed (w+v) := Closed.pos (by rw [map_add,e,a.balance g,add_neg_cancel])
  exact a.join (al _ _ (a.left.sub (hw.mono inter_subset_left)) gl)
    (ar _ _ ((hw.mono inter_subset_right).add a.right) gr) (by abel)

end Sides

lemma profile_union (op : IsOpen U) (oq : IsOpen V)
    (al : ∀ j, Acyclic U j) (ar : ∀ j, Acyclic V j)
    (h : Profile (U ∩ V) r) (ne : r ≠ 0 → (U ∩ V).Nonempty) :
    Profile (U ∪ V) (r+1) := by
  intro j
  constructor
  · intro hj c hc gc
    obtain ⟨u,v,a⟩ := Sides.exist op oq hc gc
    cases j with
    | zero => exact a.at_zero al ar gc (ne (by omega))
    | succ j => exact a.at_pos al ar gc ((h j).1 (by omega) _ (a.cut_on gc) (Closed.bd _))
  · intro z hz gz nf c hc gc
    obtain ⟨u,v,a⟩ := Sides.exist op oq hc gc
    obtain ⟨p,q,b⟩ := Sides.exist op oq hz gz
    cases j with
    | zero =>
      have nz : wt 0 p ≠ 0 := fun e => nf (b.if_zero al ar gz e)
      let s := wt 0 u / wt 0 p
      refine ⟨s,(a.diff b s).if_zero al ar (gc.sub (gz.scale s)) ?_⟩
      rw [map_sub,map_smul,smul_eq_mul,show s * wt 0 p = wt 0 u from div_mul_cancel₀ _ nz,sub_self]
    | succ j =>
      have nb : ¬ Fills (U ∩ V) (boundary j p) := fun f => nf (b.at_pos al ar gz f)
      obtain ⟨s,fs⟩ := (h j).2 _ (b.cut_on gz) (Closed.bd _) nb _ (a.cut_on gc) (Closed.bd _)
      refine ⟨s,(a.diff b s).at_pos al ar (gc.sub (gz.scale s)) ?_⟩
      rwa [map_sub,map_smul]

end LocalCap
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter
open scoped Topology BigOperators
noncomputable section
namespace LocalCap

variable {ι : Type} [Fintype ι] {a b : ι → ℝ} {I : Finset ι} {i : ι} {S : Set ℝ}

def outside (a b : ι → ℝ) (I : Finset ι) : Set (ι → ℝ) :=
  {x | ∃ i ∈ I, x i < a i ∨ b i < x i}

def slab (i : ι) (S : Set ℝ) : Set (ι → ℝ) := {x | x i ∈ S}

omit [Fintype ι] in
lemma outside_open (a b : ι → ℝ) (I : Finset ι) : IsOpen (outside a b I) := by
  rw [isOpen_iff_forall_mem_open]
  rintro x ⟨i,hi,e⟩
  refine ⟨(fun y : ι → ℝ => y i) ⁻¹' (Iio (a i) ∪ Ioi (b i)),
    fun y hy => ⟨i,hi,hy⟩,?_,e⟩
  exact (isOpen_Iio.union isOpen_Ioi).preimage (continuous_apply i)

omit [Fintype ι] in
lemma slab_open (op : IsOpen S) (i : ι) : IsOpen (slab i S) :=
  op.preimage (continuous_apply i)

omit [Fintype ι] in
lemma slab_convex (cs : Convex ℝ S) (i : ι) : Convex ℝ (slab i S) :=
  fun _ hx _ hy _ _ p q e => cs hx hy p q e

lemma spread_coordinate (hi : i ∉ I) (a b : ι → ℝ) (cs : Convex ℝ S) (ne : S.Nonempty)
    (j : ℕ) : Acyclic (outside a b I ∪ slab i S) j := by
  classical
  intro c hc gc
  obtain ⟨t,ht⟩ := ne
  let f : (ι → ℝ) → (ι → ℝ) := fun x => Function.update x i t
  have df : Continuous f := continuous_id.update i continuous_const
  have h : MapsTo f (outside a b I ∪ slab i S) (slab i S) := by
    intro x _
    change Function.update x i t i ∈ S
    simpa only [Function.update_self] using ht
  have g (x) (hx : x ∈ outside a b I ∪ slab i S) (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :
      line f x r ∈ outside a b I ∪ slab i S := by
    rcases hx with ⟨k,hk,e⟩|hx
    · left
      refine ⟨k,hk,?_⟩
      have hki : k ≠ i := by rintro rfl; exact hi hk
      have eq : line f x r k = x k := by simp [line,f,hki]
      rwa [eq]
    · right
      rw [line,smul_sub,show x + (r • f x - r • x) = (1-r) • x + r • f x by
        rw [sub_smul,one_smul]; abel]
      exact slab_convex cs i hx (h (Or.inr hx)) (sub_nonneg.mpr hr.2)
        hr.1 (sub_add_cancel _ _)
  apply (line_inside df gc.1 hc g).plus
  have nt : (slab i S).Nonempty := ⟨fun _ => t,ht⟩
  exact (fill_convex (slab_convex cs i) nt (hc.send_to df.continuousOn h)
    (send_closed gc df.continuousOn hc)).mono subset_union_right

lemma outside_profile (ab : a ≤ b) (I : Finset ι) :
    Profile (outside a b I) I.card := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    rw [show outside a b ∅ = ∅ by ext; simp [outside],Finset.card_empty]
    exact profile_empty
  | @insert i I hi ih =>
    let D := outside a b I
    let U := D ∪ slab i (Iio (a i))
    let V := D ∪ slab i (Ioi (b i))
    have inter : U ∩ V = D := by
      ext x
      constructor
      · rintro ⟨h|h,g|g⟩
        · exact h
        · exact h
        · exact g
        · exact False.elim ((not_lt.mpr (ab i)) (lt_trans (show b i < x i from g)
            (show x i < a i from h)))
      · exact fun h => ⟨.inl h,.inl h⟩
    have union : outside a b (insert i I) = U ∪ V := by
      ext x
      constructor
      · rintro ⟨k,hk,e⟩
        rcases Finset.mem_insert.mp hk with rfl|h
        · exact e.elim (fun m => .inl (.inr m)) (fun m => .inr (.inr m))
        · exact .inl (.inl ⟨k,h,e⟩)
      · have h : x ∈ D → x ∈ outside a b (insert i I) := by
          rintro ⟨k,hk,e⟩
          exact ⟨k,Finset.mem_insert_of_mem hk,e⟩
        rintro ((g|g)|(g|g))
        · exact h g
        · exact ⟨i,Finset.mem_insert_self _ _,.inl g⟩
        · exact h g
        · exact ⟨i,Finset.mem_insert_self _ _,.inr g⟩
    rw [union,Finset.card_insert_of_notMem hi]
    have op : IsOpen D := outside_open _ _ _
    refine profile_union (op.union (slab_open isOpen_Iio _))
      (op.union (slab_open isOpen_Ioi _))
      (spread_coordinate hi a b (convex_Iio _) Set.nonempty_Iio)
      (spread_coordinate hi a b (convex_Ioi _) Set.nonempty_Ioi) ?_ ?_
    · rwa [inter]
    · rw [inter]
      intro pos
      obtain ⟨k,hk⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero pos)
      exact ⟨fun _ => a k - 1,k,hk,.inl (sub_lt_self _ zero_lt_one)⟩

lemma box_profile (ab : a ≤ b) :
    Profile (Icc a b)ᶜ (Fintype.card ι) := by
  have eq : (Icc a b)ᶜ = outside a b Finset.univ := by
    ext x
    change ¬ (a ≤ x ∧ x ≤ b) ↔ ∃ i ∈ (Finset.univ : Finset ι), x i < a i ∨ b i < x i
    constructor
    · intro h
      by_contra hn
      have e (i) : ¬ x i < a i ∧ ¬ b i < x i := not_or.mp (fun g => hn ⟨i,Finset.mem_univ i,g⟩)
      exact h ⟨fun i => le_of_not_gt (e i).1,fun i => le_of_not_gt (e i).2⟩
    · rintro ⟨i,_,h|h⟩ ⟨l,r⟩
      · exact (not_lt.mpr (l i)) h
      · exact (not_lt.mpr (r i)) h
  rw [eq]
  exact outside_profile ab _

end LocalCap
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter
open scoped Topology BigOperators
noncomputable section
namespace LocalCap

variable {E F : Type} [TopologicalSpace E] [TopologicalSpace F] {j m : ℕ}
    {X Y A B K L O : Set E} {P Q : Set F}

lemma bd_bd (j : ℕ) (c : Chain (j+2) E) : boundary j (boundary (j+1) c) = 0 :=
  WordPrism.edge_square j c

structure Rel (X K : Set E) (c : Chain (j+1) E) : Prop where
  inside : On X c
  bd : On Kᶜ (boundary j c)

def Van (X K : Set E) (c : Chain j E) : Prop :=
  ∃ w, On X w ∧ On Kᶜ (c-boundary j w)

def TrivAt (X K : Set E) (j : ℕ) : Prop :=
  ∀ c : Chain (j+1) E, Rel X K c → Van X K c

def TopOne (X K : Set E) (j : ℕ) : Prop :=
  ∀ z : Chain (j+1) E, Rel X K z → ¬ Van X K z →
  ∀ c : Chain (j+1) E, Rel X K c → ∃ r : ℚ, Van X K (c-r • z)

structure Facts (m : ℕ) (X K : Set E) : Prop where
  off : ∀ j, j+1 ≠ m → TrivAt X K j
  rank : ∀ j, TopOne X K j
  persist : ∀ {j : ℕ} {c : Chain (j+1) E}, Rel X K c → ∀ x ∈ K, Van X {x} c → Van X K c

namespace Rel
variable {c d : Chain (j+1) E}

lemma restrict (h : Rel X K c) (g : L ⊆ K) : Rel X L c :=
  ⟨h.inside,h.bd.mono (compl_subset_compl.mpr g)⟩

lemma sub (h : Rel X K c) (g : Rel X K d) : Rel X K (c-d) :=
  ⟨h.inside.sub g.inside,by rw [map_sub]; exact h.bd.sub g.bd⟩

lemma add (h : Rel X K c) (g : Rel X K d) : Rel X K (c+d) :=
  ⟨h.inside.add g.inside,by rw [map_add]; exact h.bd.add g.bd⟩

lemma scale (h : Rel X K c) (r : ℚ) : Rel X K (r • c) :=
  ⟨h.inside.scale _,by rw [map_smul]; exact h.bd.scale r⟩

lemma cycle (h : On X c) (g : boundary j c = 0) (K : Set E) : Rel X K c :=
  ⟨h,by rw [g]; exact On.zero _⟩

lemma send_to [Zero F] {f : E → F} (h : Rel X K c) (df : ContinuousOn f X)
    (hf : MapsTo f X P) (hp : ∀ x ∈ X, x ∉ K → f x ∉ Q) : Rel P Q (send f (j+1) c) :=
  ⟨h.inside.send_to df hf,by
    rw [send_bd df h.inside]
    exact h.inside.bd.send_carrier df h.bd hp⟩

end Rel

namespace Van
variable {c d : Chain j E}

lemma mono (h : Van X K c) (s : X ⊆ Y) : Van Y K c := by
  obtain ⟨u,hu,e⟩ := h
  exact ⟨u,hu.mono s,e⟩

lemma restrict (h : Van X K c) (s : L ⊆ K) : Van X L c := by
  obtain ⟨u,hu,e⟩ := h
  exact ⟨u,hu,e.mono (compl_subset_compl.mpr s)⟩

lemma off (h : On Kᶜ c) (X : Set E) : Van X K c :=
  ⟨0,On.zero _,by rw [map_zero,sub_zero]; exact h⟩

lemma zero (X K : Set E) : Van X K (0 : Chain j E) := off (On.zero _) X

lemma empty (X : Set E) (c : Chain j E) : Van X ∅ c :=
  off (by rw [compl_empty]; exact On.univ _) _

lemma sub (h : Van X K c) (g : Van X K d) : Van X K (c-d) := by
  obtain ⟨u,hu,h⟩ := h
  obtain ⟨v,hv,g⟩ := g
  refine ⟨_,hu.sub hv,?_⟩
  rw [map_sub]
  convert h.sub g using 1
  abel

lemma add (h : Van X K c) (g : Van X K d) : Van X K (c+d) := by
  obtain ⟨u,hu,h⟩ := h
  obtain ⟨v,hv,g⟩ := g
  refine ⟨_,hu.add hv,?_⟩
  rw [map_add]
  convert h.add g using 1
  abel

lemma scale (h : Van X K c) (r : ℚ) : Van X K (r • c) := by
  obtain ⟨u,hu,h⟩ := h
  exact ⟨_,hu.scale r,by rw [map_smul,← smul_sub]; exact h.scale r⟩

lemma cancel {s : ℚ} (h : Van X K (s • c)) (hs : s ≠ 0) : Van X K c := by
  simpa only [inv_smul_smul₀ hs] using h.scale s⁻¹

lemma plus (h : Van X K (c-d)) (g : Van X K d) : Van X K c := by
  simpa only [sub_add_cancel] using h.add g

lemma bd {u : Chain (j+1) E} (h : On X u) (K : Set E) : Van X K (boundary j u) :=
  ⟨_,h,by rw [sub_self]; exact On.zero _⟩

lemma near [T2Space E] {x : E} (h : Van X {x} c) : ∀ᶠ y in 𝓝 x, Van X {y} c := by
  obtain ⟨u,hu,g⟩ := h
  exact g.near.mono fun _ hy => ⟨u,hu,hy⟩

lemma send_to [Zero F] {f : E → F} (v : Van X K c) (h : On X c)
    (df : ContinuousOn f X) (hf : MapsTo f X P)
    (hp : ∀ x ∈ X, x ∉ K → f x ∉ Q) : Van P Q (send f j c) := by
  obtain ⟨u,hu,g⟩ := v
  refine ⟨_,hu.send_to df hf,?_⟩
  rw [send_bd df hu,← map_sub]
  exact (h.sub hu.bd).send_carrier df g hp

lemma fill_bd {z : Chain (j+1) E} (v : Van X K z) : Fills Kᶜ (boundary j z) := by
  obtain ⟨u,_,h⟩ := v
  exact ⟨_,h,by rw [map_sub,bd_bd,sub_zero]⟩

lemma of_fill_bd {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] {K : Set D}
    {z : Chain (j+1) D} (h : Fills Kᶜ (boundary j z)) : Van Set.univ K z := by
  obtain ⟨u,hu,e⟩ := h
  have g : Closed (z-u) := Closed.pos (by rw [map_sub,e,sub_self])
  obtain ⟨w,hw,b⟩ := fill_all g
  exact ⟨w,hw,by rw [b,sub_sub_cancel]; exact hu⟩

lemma excise (o : IsOpen O) (ck : IsClosed K) (s : K ⊆ O)
    (v : Van X K c) (h : On (X ∩ O) c) : Van (X ∩ O) K c := by
  obtain ⟨w,hw,e⟩ := v
  have b : Cut (X ∩ O) (X ∩ Kᶜ) (boundary j w) :=
    ⟨c,boundary j w - c,h,(hw.bd.sub (h.mono inter_subset_left)).both
      (by rw [← neg_sub]; exact e.neg),by abel⟩
  have cov : On (O ∪ Kᶜ) w := by
    intro t _ y
    exact (em (t y ∈ K)).elim (fun m => Or.inl (s m)) Or.inr
  obtain ⟨d,_,u,r,hu,hr,eq⟩ := Cut.split hw o ck.isOpen_compl cov Subset.rfl Subset.rfl b
  have rel := congrArg (boundary j) eq
  rw [map_sub,bd_bd,sub_zero,map_add] at rel
  refine ⟨u,hu,?_⟩
  have e' := e.add (hr.bd.mono inter_subset_right)
  rw [rel] at e'
  convert e' using 1
  abel

end Van

lemma Rel.localize {c : Chain (j+1) E} (h : Rel X K c)
    (o : IsOpen O) (ck : IsClosed K) (s : K ⊆ O) :
    ∃ u, Rel (X ∩ O) K u ∧ Van X K (c-u) := by
  have b : Cut (X ∩ O) (X ∩ Kᶜ) (boundary j c) :=
    ⟨0,_,On.zero _,h.inside.bd.both h.bd,(zero_add _).symm⟩
  have cov : On (O ∪ Kᶜ) c := by
    intro t _ y
    exact (em (t y ∈ K)).elim (fun m => Or.inl (s m)) Or.inr
  obtain ⟨w,hw,u,r,hu,hr,eq⟩ :=
    Cut.split h.inside o ck.isOpen_compl cov Subset.rfl Subset.rfl b
  have rel := congrArg (boundary j) eq
  rw [map_sub,bd_bd,sub_zero,map_add] at rel
  refine ⟨u,⟨hu,?_⟩,w,hw,?_⟩
  · have e' := h.bd.sub (hr.bd.mono inter_subset_right)
    rw [rel,add_sub_cancel_right] at e'
    exact e'
  · rw [sub_right_comm,eq,add_sub_cancel_left]
    exact hr.mono inter_subset_right

lemma Van.union_of_triv {c : Chain (j+1) E} (ck : IsClosed K) (cl : IsClosed L)
    (tr : TrivAt X (K ∩ L) (j+1)) (hc : On X c) (a : Van X K c) (b : Van X L c) :
    Van X (K ∪ L) c := by
  obtain ⟨u,hu,h⟩ := a
  obtain ⟨v,hv,g⟩ := b
  have cut : Cut (X ∩ Kᶜ) (X ∩ Lᶜ) (boundary (j+1) (u-v)) :=
    ⟨_,_,((hc.sub hu.bd).both h).neg,(hc.sub hv.bd).both g,by rw [map_sub]; abel⟩
  have r : Rel X (K ∩ L) (u-v) := by
    refine ⟨hu.sub hv,?_⟩
    rw [map_sub]
    have a := g.mono (compl_subset_compl.mpr (show K ∩ L ⊆ L from inter_subset_right))
    have b := h.mono (compl_subset_compl.mpr (show K ∩ L ⊆ K from inter_subset_left))
    convert a.sub b using 1
    abel
  obtain ⟨w,hw,ew⟩ := tr _ r
  rw [compl_inter] at ew
  have cut' : Cut (X ∩ Kᶜ) (X ∩ Lᶜ)
      (boundary (j+1) (u-v-boundary (j+2) w)) := by
    rw [map_sub,bd_bd,sub_zero]
    exact cut
  obtain ⟨d,_,p,q,hp,hq,eq⟩ :=
    Cut.split (r.inside.sub hw.bd) ck.isOpen_compl cl.isOpen_compl ew Subset.rfl Subset.rfl cut'
  have e := congrArg (boundary (j+1)) eq
  simp only [map_sub,map_add,bd_bd,sub_zero] at e
  have e' : boundary (j+1) (u-p) = boundary (j+1) (v+q) := by
    rw [map_sub,map_add]
    exact sub_eq_iff_eq_add.mpr (by rw [← sub_add_cancel (boundary (j+1) u) (boundary (j+1) v),e]; abel)
  refine ⟨_,hu.sub (hp.mono inter_subset_left),?_⟩
  rw [compl_union]
  apply On.both
  · rw [map_sub]
    convert h.add (hp.bd.mono inter_subset_right) using 1
    abel
  · rw [e',map_add]
    convert g.sub (hq.bd.mono inter_subset_right) using 1
    abel

end LocalCap
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter
open scoped Topology BigOperators
noncomputable section
namespace LocalCap

section Coord
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E} {m : ℕ}

lemma facts_of_profile (h : Profile Kᶜ m)
    (p : ∀ {j : ℕ} {c : Chain (j+1) E}, Rel univ K c → ∀ x ∈ K,
      Van univ {x} c → Van univ K c) : Facts m univ K := by
  refine ⟨?_,?_,p⟩
  · intro j ne c g
    exact Van.of_fill_bd ((h j).1 ne _ g.bd (Closed.bd _))
  · intro j z hz nz c hc
    obtain ⟨r,u⟩ := (h j).2 _ hz.bd (Closed.bd _) (fun f => nz (Van.of_fill_bd f))
      _ hc.bd (Closed.bd _)
    exact ⟨r,Van.of_fill_bd (by rw [map_sub,map_smul]; exact u)⟩

def dil (p : E) (s : ℝ) (x : E) := x + s • (x-p)

lemma dil_cont (p : E) (s : ℝ) : Continuous (dil p s) :=
  continuous_id.add (continuous_const.smul (continuous_id.sub continuous_const))

lemma dil_far {p : E} {D : Set E} (hD : IsCompact D) (hp : p ∉ D) (hK : IsCompact K) :
    ∃ s : ℝ, 0 ≤ s ∧ MapsTo (dil p s) D Kᶜ := by
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp (hD.isClosed.isOpen_compl.mem_nhds hp)
  obtain ⟨R,hR,sR⟩ := hK.isBounded.subset_ball_lt 0 p
  let s := R/r
  have hs : 0 ≤ s := le_of_lt (div_pos hR hr)
  refine ⟨s,hs,?_⟩
  intro x hx hk
  have e : dil p s x - p = (1+s) • (x-p) := by
    rw [dil,add_smul,one_smul]
    abel
  have a : r ≤ dist x p := le_of_not_gt (fun g => (sub (Metric.mem_ball.mpr g)) hx)
  have b := Metric.mem_ball.mp (sR hk)
  rw [dist_eq_norm,e,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0 ≤ 1+s),
    ← dist_eq_norm] at b
  have f : R ≤ s * dist x p := by
    calc
      R = s * r := (div_mul_cancel₀ R hr.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left a hs
  rw [add_mul,one_mul] at b
  linarith

lemma dil_compl (cv : Convex ℝ K) {p : E} (hp : p ∈ K) {s : ℝ} (hs : 0 ≤ s)
    {x : E} (hx : x ∉ K) (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :
    line (dil p s) x r ∉ K := by
  intro h
  let t := r*s
  have t0 : 0 ≤ t := mul_nonneg hr.1 hs
  have o : 0 < 1+t := by linarith
  have a : (1+t)⁻¹ + t/(1+t) = 1 := by
    rw [← one_div,← add_div,div_self o.ne']
  have k := cv h hp (inv_nonneg.mpr o.le) (div_nonneg t0 o.le) a
  apply hx
  have e : (1+t)⁻¹ • line (dil p s) x r + (t/(1+t)) • p = x := by
    have el : line (dil p s) x r = (1+t) • x - t • p := by
      rw [line,dil,add_sub_cancel_left,smul_smul,add_smul,one_smul,smul_sub]
      unfold t
      abel
    rw [el,smul_sub,inv_smul_smul₀ o.ne',smul_smul,mul_comm (1+t)⁻¹ t,← div_eq_mul_inv,
      sub_add_cancel]
  rwa [e] at k

lemma persist_convex (cv : Convex ℝ K) (hK : IsCompact K)
    {j : ℕ} {c : Chain (j+1) E} (h : Rel univ K c) (p : E) (hp : p ∈ K)
    (v : Van univ {p} c) : Van univ K c := by
  obtain ⟨u,hu,e⟩ := v.fill_bd
  obtain ⟨s,hs,m⟩ := dil_far (compact_carrier u) (misses.mp hu) hK
  have df := dil_cont p s
  apply Van.of_fill_bd
  apply (line_inside df (WordPrism.edge_cycle j c) h.bd (fun _ hx => dil_compl cv hp hs hx)).plus
  rw [← e]
  exact (Fills.bd (on_carrier u)).send_to df.continuousOn m

end Coord

lemma coord_facts {ι : Type} [Fintype ι] {a b : ι → ℝ} (ab : a ≤ b) :
    Facts (Fintype.card ι) univ (Icc a b) :=
  facts_of_profile (box_profile ab) (persist_convex (convex_Icc _ _) isCompact_Icc)

end LocalCap
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter
open scoped Topology BigOperators
noncomputable section
namespace LocalCap

variable {E F : Type} [TopologicalSpace E] [TopologicalSpace F] {X : Set E}

structure Window (X : Set E) (F : Type) [TopologicalSpace F] where
  O : Set E
  op : IsOpen O
  f : E → F
  g : F → E
  df : ContinuousOn f (X ∩ O)
  dg : Continuous g
  hits : ∀ y, g y ∈ X ∩ O
  left : ∀ x ∈ X ∩ O, g (f x) = x
  right : ∀ y, f (g y) = y

namespace Window
variable (w : Window X F) {B : Set F} {j m : ℕ}

def dom := X ∩ w.O

lemma dom_mem (y : F) : w.g y ∈ w.dom := w.hits y

lemma inj : Function.Injective w.g := Function.LeftInverse.injective w.right

lemma image_dom (B : Set F) : w.g '' B ⊆ w.dom := image_subset_iff.mpr fun y _ => w.hits y

lemma image_x (B : Set F) : w.g '' B ⊆ X := (w.image_dom B).trans inter_subset_left

lemma image_o (B : Set F) : w.g '' B ⊆ w.O := (w.image_dom B).trans inter_subset_right

lemma avoid (x : E) (hx : x ∈ w.dom) (h : x ∉ w.g '' B) : w.f x ∉ B :=
  fun m => h ⟨_,m,w.left x hx⟩

lemma avoid_back (y : F) (_ : y ∈ (univ : Set F)) (h : y ∉ B) : w.g y ∉ w.g '' B :=
  by
    rintro ⟨z,hz,e⟩
    exact h (w.inj e ▸ hz)

variable [Zero E] [Zero F]

omit [Zero E] in
lemma transfer_rel {c : Chain (j+1) E} (h : Rel w.dom (w.g '' B) c) :
    Rel univ B (send w.f (j+1) c) :=
  h.send_to w.df (fun _ _ => trivial) w.avoid

lemma transfer_van {c : Chain j E} (h : On w.dom c) :
    Van w.dom (w.g '' B) c ↔ Van univ B (send w.f j c) := by
  constructor
  · intro v
    exact v.send_to h w.df (fun _ _ => trivial) w.avoid
  · intro v
    have k := v.send_to (On.univ _) w.dg.continuousOn
      (show MapsTo w.g univ w.dom from fun y _ => w.hits y) w.avoid_back
    rwa [send_back (Y:=Set.univ) w.df w.dg.continuousOn (fun _ _ => trivial) w.left h] at k

lemma local_facts (h : Facts m univ B) :
    Facts m w.dom (w.g '' B) := by
  constructor
  · intro j hj c hc
    exact (w.transfer_van hc.inside).mpr (h.off _ hj _ (w.transfer_rel hc))
  · intro j z hz nz c hc
    obtain ⟨r,hr⟩ := h.rank _ _ (w.transfer_rel hz)
      (fun e => nz ((w.transfer_van hz.inside).mpr e)) _ (w.transfer_rel hc)
    refine ⟨r,(w.transfer_van (hc.sub (hz.scale r)).inside).mpr ?_⟩
    rwa [map_sub,map_smul]
  · intro j c hc x hx v
    obtain ⟨y,hy,rfl⟩ := hx
    apply (w.transfer_van hc.inside).mpr
    apply h.persist (w.transfer_rel hc) y hy
    apply (w.transfer_van hc.inside).mp
    rwa [Set.image_singleton]

end Window

lemma Facts.globalize [T1Space E] {O K : Set E} (op : IsOpen O) (ck : IsClosed K) (s : K ⊆ O)
    {m : ℕ} (h : Facts m (X ∩ O) K) : Facts m X K := by
  constructor
  · intro j hj c hc
    obtain ⟨d,hd,e⟩ := hc.localize op ck s
    exact e.plus ((h.off _ hj _ hd).mono inter_subset_left)
  · intro j z hz nz c hc
    obtain ⟨d,hd,e⟩ := hc.localize op ck s
    obtain ⟨u,hu,g⟩ := hz.localize op ck s
    obtain ⟨r,hr⟩ := h.rank _ _ hu (fun v => nz (g.plus (v.mono inter_subset_left))) _ hd
    refine ⟨r,Van.plus (d:=d-r • u) ?_ (hr.mono inter_subset_left)⟩
    have k := e.sub (g.scale r)
    rw [smul_sub] at k
    convert k using 1
    abel
  · intro j c hc x hx v
    obtain ⟨d,hd,e⟩ := hc.localize op ck s
    have t := v.sub (e.restrict (singleton_subset_iff.mpr hx))
    rw [sub_sub_cancel] at t
    have u := t.excise op isClosed_singleton (singleton_subset_iff.mpr (s hx)) hd.inside
    exact e.plus ((h.persist hd x hx u).mono inter_subset_left)

lemma Window.facts [T2Space E] [Zero E] [Zero F] (w : Window X F) {B : Set F}
    (hb : IsCompact B) {m : ℕ} (h : Facts m univ B) : Facts m X (w.g '' B) :=
  (w.local_facts h).globalize w.op (hb.image w.dg).isClosed (w.image_o B)

end LocalCap
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter
open scoped Topology BigOperators
noncomputable section
namespace LocalCap

variable {E : Type} [TopologicalSpace E] {m j : ℕ} {X K L D : Set E}

lemma compact_fold (h : IsCompact K) (P : Set E → Prop) (e : P ∅)
    (step : ∀ x ∈ K, ∃ B ∈ 𝓝[K] x, ∀ T, P T → P (T ∪ B)) :
    ∃ T, K ⊆ T ∧ P T := by
  let p := fun S : Set E => ∃ B, S ⊆ B ∧ ∀ T, P T → P (T ∪ B)
  have a : p K := by
    refine h.induction_on (p:=p) ?_ ?_ ?_ ?_
    · exact ⟨∅,Subset.rfl,fun T ht => by rw [union_empty]; exact ht⟩
    · rintro U V s ⟨B,t,u⟩
      exact ⟨B,s.trans t,u⟩
    · rintro U V ⟨A,s,u⟩ ⟨B,t,v⟩
      exact ⟨A ∪ B,union_subset_union s t,fun T ht => by rw [← union_assoc]; exact v _ (u _ ht)⟩
    · intro x hx
      obtain ⟨B,g,d⟩ := step x hx
      exact ⟨B,g,B,Subset.rfl,d⟩
  obtain ⟨B,s,g⟩ := a
  exact ⟨B,s,by simpa only [empty_union] using g _ e⟩

def High (m : ℕ) (X K : Set E) : Prop := ∀ j, m < j+1 → TrivAt X K j

lemma high_empty : High m X ∅ := fun _ _ _ _ => Van.empty _ _

lemma Facts.high (h : Facts m X K) : High m X K := fun _ hj => h.off _ hj.ne'

lemma High.union (h : High m X K) (g : High m X L) (f : High m X (K ∩ L))
    (ck : IsClosed K) (cl : IsClosed L) : High m X (K ∪ L) := by
  intro j hj c hc
  refine Van.union_of_triv ck cl (f _ (by omega)) hc.inside
    (h j hj c (hc.restrict subset_union_left)) (g j hj c (hc.restrict subset_union_right))

lemma High.extend [T2Space E]
    (h : IsCompact K) (P : Set E → Prop) (emp : P ∅)
    (step : ∀ (D : Set E), IsOpen D → K ⊆ D →
      ∀ x ∈ K, ∃ B ∈ 𝓝[K] x, IsCompact B ∧ B ⊆ D ∧ High m X B ∧
        ∀ T, IsCompact T → P T → High m X (T ∩ B) ∧ P (T ∪ B)) :
    High m X K := by
  intro j hj c hc
  let D := (carrier (boundary j c))ᶜ
  have op : IsOpen D := (compact_carrier _).isClosed.isOpen_compl
  have ks : K ⊆ D := fun x hx hy => hc.bd.carrier_sub hy hx
  let Q := fun T : Set E => IsCompact T ∧ T ⊆ D ∧ High m X T ∧ P T
  have f (x) (hx : x ∈ K) : ∃ B ∈ 𝓝[K] x, ∀ T, Q T → Q (T ∪ B) := by
    obtain ⟨B,n,cB,sB,hB,v⟩ := step D op ks x hx
    refine ⟨B,n,?_⟩
    rintro T ⟨cT,sT,hT,pT⟩
    obtain ⟨i,p⟩ := v T cT pT
    exact ⟨cT.union cB,union_subset sT sB,hT.union hB i cT.isClosed cB.isClosed,p⟩
  obtain ⟨B,s,_,d,v,_⟩ := compact_fold h Q ⟨isCompact_empty,empty_subset _,high_empty,emp⟩ f
  exact (v j hj c ⟨hc.inside,(on_carrier _).mono fun x hx hy => d hy hx⟩).restrict s

variable {ι : Type} [Fintype ι]

open Metric in
lemma coord_basis {y : ι → ℝ} {T : Set (ι → ℝ)} (ht : T ∈ 𝓝 y) :
    ∃ a b, a ≤ b ∧ Icc a b ∈ 𝓝 y ∧ Icc a b ⊆ T := by
  obtain ⟨r,hr,sub⟩ := nhds_basis_closedBall.mem_iff.mp ht
  let a := fun i => y i - r
  let b := fun i => y i + r
  have eq : closedBall y r = Icc a b := by
    rw [closedBall_pi y hr.le,← pi_univ_Icc]
    simp only [Real.closedBall_eq_Icc,a,b]
  rw [eq] at sub
  exact ⟨a,b,fun i => (sub_le_self (y i) hr.le).trans (le_add_of_nonneg_right hr.le),
    eq ▸ closedBall_mem_nhds y hr,sub⟩

namespace Window
variable (w : Window X (ι → ℝ))

def box (a b : ι → ℝ) := w.g '' Icc a b

omit [Fintype ι] in
lemma box_compact (a b : ι → ℝ) : IsCompact (w.box a b) := isCompact_Icc.image w.dg

omit [Fintype ι] in
lemma box_dom (a b : ι → ℝ) : w.box a b ⊆ w.dom := w.image_dom _

omit [Fintype ι] in
lemma box_inter (a b c d : ι → ℝ) :
    w.box a b ∩ w.box c d = w.box (a ⊔ c) (b ⊓ d) := by
  unfold box
  rw [← image_inter w.inj,Icc_inter_Icc]

lemma basis {x : E} (hx : x ∈ w.dom) (hD : D ∈ 𝓝 x) :
    ∃ a b, a ≤ b ∧ w.box a b ∈ 𝓝[X] x ∧ w.box a b ⊆ D := by
  have h : w.g ⁻¹' D ∈ 𝓝 (w.f x) := (w.dg.tendsto _)
    (show D ∈ 𝓝 (w.g (w.f x)) by rw [w.left x hx]; exact hD)
  obtain ⟨a,b,ab,nb,sub⟩ := coord_basis h
  refine ⟨a,b,ab,?_,image_subset_iff.mpr sub⟩
  rw [nhdsWithin_restrict X hx.2 w.op]
  have df := w.df x hx
  exact mem_of_superset (inter_mem self_mem_nhdsWithin (df.preimage_mem_nhdsWithin nb))
    fun y hy => ⟨w.f y,hy.2,w.left y hy.1⟩

variable [T2Space E] [Zero E]

lemma box_facts {a b : ι → ℝ} (h : a ≤ b) : Facts (Fintype.card ι) X (w.box a b) :=
  w.facts isCompact_Icc (coord_facts h)

lemma box_high (a b : ι → ℝ) : High (Fintype.card ι) X (w.box a b) := by
  by_cases h : a ≤ b
  · exact (w.box_facts h).high
  · rw [box,Icc_eq_empty h,image_empty]; exact high_empty

lemma high (h : IsCompact K) (s : K ⊆ w.dom) : High (Fintype.card ι) X K := by
  let P := fun T : Set E => ∀ a b, High (Fintype.card ι) X (T ∩ w.box a b)
  have emp : P ∅ := fun _ _ => by rw [empty_inter]; exact high_empty
  refine High.extend h P emp ?_
  intro D op kd x hx
  obtain ⟨a,b,ab,nb,sb⟩ := w.basis (s hx) (op.mem_nhds (kd hx))
  refine ⟨_,nhdsWithin_mono x (s.trans inter_subset_left) nb,w.box_compact a b,sb,
    w.box_high a b,?_⟩
  intro T cT pT
  refine ⟨pT a b,?_⟩
  intro c d
  rw [union_inter_distrib_right,w.box_inter]
  refine (pT c d).union (w.box_high _ _) ?_
    (cT.isClosed.inter (w.box_compact _ _).isClosed) (w.box_compact _ _).isClosed
  rw [inter_assoc,w.box_inter]
  exact pT _ _

end Window

end LocalCap
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter
open scoped Topology BigOperators
noncomputable section
namespace LocalCap

variable {E : Type} [TopologicalSpace E] {X K : Set E} {j m : ℕ}

/-- Only a real topological atlas is used. The charts cover all of affine space
after shrinking and reparametrization. -/
def Atlas (X : Set E) (m : ℕ) :=
  ∀ x ∈ X, ∃ w : Window X (Fin m → ℝ), x ∈ w.dom

variable [T2Space E] [Zero E]

lemma Atlas.box_near (a : Atlas X m) {x : E} (hx : x ∈ X) {D : Set E} (d : D ∈ 𝓝 x) :
    ∃ w : Window X (Fin m → ℝ), ∃ B ∈ 𝓝[X] x, IsCompact B ∧ B ⊆ w.dom ∧
      B ⊆ D ∧ Facts m X B := by
  obtain ⟨w,hw⟩ := a x hx
  obtain ⟨l,u,lu,n,s⟩ := w.basis hw d
  refine ⟨w,_,n,w.box_compact _ _,w.box_dom _ _,s,?_⟩
  simpa only [Fintype.card_fin] using w.box_facts lu

lemma Atlas.high (a : Atlas X m) (h : IsCompact K) (s : K ⊆ X) : High m X K := by
  refine High.extend h (fun _ => True) trivial ?_
  intro D op kd x hx
  obtain ⟨w,B,n,cB,g,sB,f⟩ := a.box_near (s hx) (op.mem_nhds (kd hx))
  refine ⟨B,nhdsWithin_mono x s n,cB,sB,f.high,fun T cT _ => ⟨?_,trivial⟩⟩
  simpa only [Fintype.card_fin] using w.high (cT.inter_right cB.isClosed)
    (inter_subset_right.trans g)

lemma Atlas.point (a : Atlas X m) {x : E} (hx : x ∈ X) : Facts m X {x} := by
  obtain ⟨w,hw⟩ := a x hx
  have u := w.box_facts (le_refl (w.f x))
  simpa only [Fintype.card_fin,Window.box,Icc_self,image_singleton,w.left x hw] using u

lemma Atlas.detect (a : Atlas X (j+1)) (cX : IsCompact X) {z : Chain (j+1) E}
    (hz : On X z) (v : ∀ x ∈ X, Van X {x} z) : Fills X z := by
  let P := fun T : Set E => IsCompact T ∧ T ⊆ X ∧ Van X T z
  have f : ∀ x ∈ X, ∃ B ∈ 𝓝[X] x, ∀ T, P T → P (T ∪ B) := by
    intro x hx
    obtain ⟨u,hu,h⟩ := v x hx
    obtain ⟨w,B,n,cB,sB,s,_⟩ := a.box_near hx
      ((compact_carrier _).isClosed.isOpen_compl.mem_nhds (misses.mp h))
    have b : Van X B z := ⟨u,hu,(on_carrier _).mono fun y hy h' => s h' hy⟩
    have t : B ⊆ X := sB.trans inter_subset_left
    refine ⟨_,n,?_⟩
    rintro T ⟨cT,sT,vT⟩
    refine ⟨cT.union cB,union_subset sT t,Van.union_of_triv cT.isClosed cB.isClosed ?_ hz vT b⟩
    exact a.high (cT.inter_right cB.isClosed) (inter_subset_right.trans t) _ (by omega)
  obtain ⟨T,t,_,_,u,hu,b⟩ := compact_fold cX P
    ⟨isCompact_empty,empty_subset _,Van.empty _ _⟩ f
  refine ⟨u,hu,?_⟩
  have e := (hz.sub hu.bd).both (b.mono (compl_subset_compl.mpr t))
  rw [inter_compl_self] at e
  exact (sub_eq_zero.mp e.empty).symm

lemma Atlas.nonzero (a : Atlas X (j+1)) (cX : IsCompact X) (p : IsPreconnected X)
    {z : Chain (j+1) E} (hz : On X z) (cz : boundary j z = 0) (nz : ¬ Fills X z) :
    ∀ x ∈ X, ¬ Van X {x} z := by
  have l (x) (hx : x ∈ X) : ∀ᶠ y in 𝓝[X] x, Van X {x} z ↔ Van X {y} z := by
    obtain ⟨_,B,n,_,_,_,f⟩ := a.box_near hx univ_mem
    have u := mem_of_mem_nhdsWithin hx n
    have h := Rel.cycle hz cz B
    filter_upwards [n] with y hy
    exact ⟨fun e => (f.persist h x u e).restrict (singleton_subset_iff.mpr hy),
      fun e => (f.persist h y hy e).restrict (singleton_subset_iff.mpr u)⟩
  intro x hx v
  apply nz
  apply a.detect cX hz
  intro y hy
  exact (p.induction₂ (fun u w => Van X {u} z ↔ Van X {w} z) l
    (fun _ _ _ _ _ _ e f => e.trans f) (fun _ _ _ _ e => e.symm) hx hy).mp v

end LocalCap
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter
open scoped Topology BigOperators
noncomputable section
namespace LocalCap
open OMA.R_wp_hodge_conjecture_R1_H2_R1_H2_R1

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

open Metric

lemma projective_cont {n d : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
    {z : HChartSpace d → Fin (n+1) → ℂ} (h : HolLiftInto X U z) :
    ContinuousOn (fun v => projPt (z v)) U := by
  change ContinuousOn (projPt ∘ z) U
  apply ContinuousOn.comp _ h.2.1.continuousOn (t:={p | p ≠ 0}) (fun y hy => (h.2.2 y hy).1)
  intro u hu
  apply ContinuousAt.continuousWithinAt
  apply continuousAt_pi.mpr
  intro ij
  exact ((continuous_apply ij.1).mul (continuous_apply ij.2).star).continuousAt.div
    (continuous_finsetSum _ (fun i _ =>
      (continuous_apply i).mul (continuous_apply i).star)).continuousAt (normSum_ne_zero' hu)

lemma real_patch {E D F : Type} [TopologicalSpace E]
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : F ≃L[ℝ] D) {X V : Set E} {U : Set D} {g : D → E} {h : E → D}
    (ou : IsOpen U) (ov : IsOpen V) (dg : ContinuousOn g U)
    (im : g '' U = X ∩ V) (dh : ContinuousOn h (X ∩ V))
    (left : ∀ y ∈ U, h (g y) = y) (x : E) (hx : x ∈ X ∩ V) :
    ∃ w : Window X F, x ∈ w.dom := by
  have pair (z : E) (hz : z ∈ X ∩ V) : h z ∈ U ∧ g (h z) = z := by
    rw [← im] at hz
    obtain ⟨y,hy,rfl⟩ := hz
    rw [left _ hy]
    exact ⟨hy,rfl⟩
  obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp ou (h x) (pair x hx).1
  let B := ball (h x) r
  let P : OpenPartialHomeomorph D D := OpenPartialHomeomorph.univBall (h x) r
  have fP : ∀ z : D, z ∈ P.source := by simp [P]
  have tP : P.target = B := OpenPartialHomeomorph.univBall_target _ hr
  have hit (y : D) : P y ∈ B := tP ▸ P.map_source (fP y)
  have cp : Continuous P := OpenPartialHomeomorph.continuous_univBall _ _
  obtain ⟨S,os,es⟩ := continuousOn_iff'.mp dh B isOpen_ball
  let W := X ∩ (V ∩ S)
  have wh (u : E) (hu : u ∈ X ∩ V) : u ∈ S ↔ h u ∈ B := by
    have a := Set.ext_iff.mp es u
    simpa only [mem_inter_iff,mem_preimage,hu,and_true] using a.symm
  have ww : W ⊆ X ∩ V := fun _ hu => ⟨hu.1,hu.2.1⟩
  have hB (u : E) (hu : u ∈ W) : h u ∈ B := (wh u (ww hu)).mp hu.2.2
  let f := fun z => e.symm (P.symm (h z))
  let l := fun v => g (P (e v))
  have cf : ContinuousOn f W :=
    e.symm.continuous.comp_continuousOn
      (P.symm.continuousOn.comp (dh.mono ww) (by
        intro z hz
        change h z ∈ P.target
        rw [tP]
        exact hB z hz))
  have cl : Continuous l := dg.comp_continuous (cp.comp e.continuous) (fun u => sub (hit _))
  have hi (u : F) : l u ∈ W := by
    have i : P (e u) ∈ U := sub (hit _)
    have a : l u ∈ X ∩ V := im ▸ mem_image_of_mem g i
    refine ⟨a.1,a.2,(wh _ a).mpr ?_⟩
    rw [show l u = g (P (e u)) from rfl,left _ i]
    exact hit _
  have le (u : E) (hu : u ∈ W) : l (f u) = u := by
    have t : h u ∈ P.target := tP.symm ▸ hB _ hu
    unfold l f
    rw [e.apply_symm_apply,P.right_inv t,(pair _ (ww hu)).2]
  have ri (u : F) : f (l u) = u := by
    unfold l f
    rw [left _ (sub (hit _)),P.left_inv (fP _),e.symm_apply_apply]
  refine ⟨⟨V ∩ S,ov.inter os,f,l,cf,cl,hi,le,ri⟩,hx.1,hx.2,?_⟩
  exact (wh _ hx).mpr (mem_ball_self hr)

lemma complex_atlas {n k : ℕ} {X : Set (HSpace n)} (h : SmoothProj n (k+1) X) :
    Atlas X (2*k+2) := by
  have dim : Module.finrank ℝ (Fin (2*k+2) → ℝ) =
      Module.finrank ℝ (HChartSpace (k+1)) := by
    rw [Module.finrank_pi,Fintype.card_fin]
    unfold HChartSpace
    rw [Module.finrank_pi_fintype]
    simp [Complex.finrank_real_complex]
    omega
  let e := Classical.choice (FiniteDimensional.nonempty_continuousLinearEquiv_iff_finrank_eq.mpr dim)
  intro x hx
  obtain ⟨U,V,z,f,hz,ov,xv,im,df,l,_⟩ := h.2.2 x hx
  exact real_patch e hz.1 ov (projective_cont hz) im df l x ⟨hx,xv⟩

end LocalCap
end

end

open OMA.S_wp_hodge_conjecture

end

section

open OMA.S_wp_hodge_conjecture
open Set Filter Function
open scoped Topology BigOperators ContDiff
open SmallChainsProof.W863RegisteredSubdivision SmallChainsProof.W863SupportClasses
open WordPrism hiding boundary
open VerifiedStokes.W863SimplexInterior
namespace SmoothCap
noncomputable section

variable {n j k q : ℕ} {r : ℝ}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Set E}

def pushCoord (f : Fin (k+1) → Fin (j+1)) (p : Param k) :=
  FunOnFinite.linearMap ℝ ℝ f (CechReading.complete p)

lemma push_coord (f : Fin (k+1) → Fin (j+1)) (i : Fin (j+1)) :
    ContDiff ℝ ∞ (fun p => pushCoord f p i) := by
  simp only [pushCoord,FunOnFinite.linearMap_apply_apply]
  exact ContDiff.sum fun a _ => CechReading.complete_sm a

lemma push_bary (f : Fin (k+1) → Fin (j+1)) (t : BarySimplex k) :
    pushCoord f (affine t) = (_root_.stdSimplex.map f t).val := by
  rw [pushCoord,CechReading.complete_affine]
  rfl

lemma presmooth {s : Simplex j E} (h : IsSmoothSimplex s) (f : Fin (k+1) → Fin (j+1)) :
    IsSmoothSimplex (s.comp ⟨_root_.stdSimplex.map f,_root_.stdSimplex.continuous_map _⟩) := by
  obtain ⟨g,hg,eg⟩ := h
  let a (p : Param k) (i : Fin j) := pushCoord f p i.succ
  have sa : ContDiff ℝ ∞ a := contDiff_pi.mpr fun i => push_coord f i.succ
  refine ⟨g ∘ a,contDiff_infty.mp ((contDiff_infty.mpr hg).comp sa),fun t => ?_⟩
  change g (a (affine t)) = s (_root_.stdSimplex.map f t)
  simp only [a,push_bary]
  exact eg _

lemma face_sm {s : Simplex (j+1) E} (h : IsSmoothSimplex s) (i : Fin (j+2)) :
    IsSmoothSimplex (simplexFace s i) := presmooth h _

variable (A : Realization X r) (sm : ContDiff ℝ ∞ A.R)

def slide (sm : ContDiff ℝ ∞ A.R) : Motion E :=
  fun _ s => ⟨A.R ∘ segment s (mix (vertices s)),sm.continuous.comp (segment_cont s (mix_cont _))⟩

lemma slide_block {s : Simplex j E} (h : IsSmoothSimplex s)
    (v : Word k (Fin (j+1) × Fin 2)) :
    IsSmoothSimplex (blockSimplex (slide A sm j s) k v) := by
  let f := Prod.fst ∘ v
  let p := Prod.snd ∘ v
  obtain ⟨g,hg,eg⟩ := presmooth h f
  have sg := contDiff_infty.mpr hg
  let q := fun x => ∑ i, pushCoord f x i • vertices s i
  have sq : ContDiff ℝ ∞ q := ContDiff.sum fun i _ => (push_coord _ _).smul contDiff_const
  refine ⟨fun x => A.R (g x + pushCoord p x 1 • (q x - g x)),
    contDiff_infty.mp (sm.comp (sg.add ((push_coord p 1).smul (sq.sub sg)))),fun t => ?_⟩
  change A.R (g (affine t) + pushCoord p (affine t) 1 • (q (affine t) - g (affine t))) = _
  have e : g (affine t) = s (_root_.stdSimplex.map f t) := eg t
  simp only [e,q,push_bary]
  rfl

lemma slide_smooth {c : Chain j E} (h : IsSmoothChain c) :
    IsSmoothChain (sweep (slide A sm) j c) := by
  apply carry (sweep (slide A sm) j) c IsSmoothSimplex
  intro s hs
  rw [sweep_one,prism]
  apply carry (readWords (blockSimplex (slide A sm j s)) (j+1)) _ IsSmoothSimplex
  intro v _
  rw [read_unit]
  exact on_single IsSmoothSimplex _ (slide_block A sm (h s hs) v) _

def straight (j : ℕ) (s : Simplex j E) := A.render j (vertices s)

lemma straight_face {s : Simplex (j+1) E} (h : fine X r (j+1) s) (i : Fin (j+2)) :
    simplexFace (straight A (j+1) s) i = straight A j (simplexFace s i) := by
  rw [straight,straight,A.face (small_vertices h),vertices_face]

lemma push_straight {b : Chain (j+1) E}
    (h : ∀ s, b s ≠ 0 → fine X r (j+1) s) :
    edge j (push (straight A) (j+1) b) = push (straight A) j (edge j b) := by
  apply agree ((edge j).comp (push (straight A) (j+1))) ((push (straight A) j).comp (edge j))
  intro s hs
  rw [LinearMap.comp_apply,LinearMap.comp_apply,push_one,edge_unit,edge_unit,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul,push_one,straight_face A (h s hs)]

include sm in
lemma straight_good {b : Chain j E} (h : ∀ s, b s ≠ 0 → fine X r j s) :
    ChainIn X (push (straight A) j b) ∧ IsSmoothChain (push (straight A) j b) := by
  constructor
  · apply carry (push (straight A) j) b (fun s : Simplex j E => ∀ t, s t ∈ X)
    intro s hs
    rw [push_one]
    apply on_single (fun s : Simplex j E => ∀ t, s t ∈ X)
    intro t
    rw [straight,A.run (small_vertices (h s hs))]
    exact A.hit (A.near (small_vertices (h s hs)) t)
  · apply carry (push (straight A) j) b IsSmoothSimplex
    intro s hs
    rw [push_one]
    exact on_single IsSmoothSimplex _ (SoftCarrier.render_smooth A sm (small_vertices (h s hs))) _

lemma slide_inside {u : Chain j E} (h : ∀ s, u s ≠ 0 → fine X r j s) :
    ChainIn X (sweep (slide A sm) j u) := by
  apply sweep_inside
  intro s hs p
  apply A.hit
  apply A.tube
  apply Metric.mem_thickening_iff.mpr
  refine ⟨_,(h s hs).1 p.1,(segment_near s (mix (vertices s)) p).trans_lt ?_⟩
  exact (mix_close _ _ _ (fun i => ((h s hs).2 (_root_.stdSimplex.vertex i) p.1).le)).trans_lt A.lt

lemma slide_edge {u : Chain j E} (h : ∀ s, u s ≠ 0 → fine X r j s) (cy : IsCycle u) :
    edge j (sweep (slide A sm) j u) = u - push (straight A) j u := by
  refine sweep_bound (fine X r) (slide A sm) (straight A) ?_ ?_ ?_ u cy h
  · intro n s hs
    apply ContinuousMap.ext
    intro t
    change A.R (segment s (mix (vertices s)) (t,_root_.stdSimplex.vertex 0)) = _
    rw [segment_zero,A.fix _ (hs.1 t)]
  · intro n s hs
    apply ContinuousMap.ext
    intro t
    change A.R (segment s (mix (vertices s)) (t,_root_.stdSimplex.vertex 1)) = _
    rw [segment_one,straight,A.run (small_vertices hs)]
  · intro n s _ i t z
    simp only [slide,ContinuousMap.coe_mk,comp_apply,WordPrism.segment,vertices_face,mix_map]
    rfl

end
end SmoothCap

end

section

open OMA.S_wp_hodge_conjecture
open Set Filter Function
open scoped Topology BigOperators ContDiff
open SmallChainsProof.W863RegisteredSubdivision SmallChainsProof.W863SupportClasses
open WordPrism hiding boundary
open SoftCarrier
namespace SmoothCap
noncomputable section

variable {n j k d : ℕ} {r : ℝ}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Set E}

lemma add_sm {b c : Chain j E} (hb : IsSmoothChain b) (hc : IsSmoothChain c) :
    IsSmoothChain (b+c) := by
  intro s hs
  by_cases p : b s = 0
  · exact hc s (by simpa [p] using hs)
  exact hb _ p

lemma sub_sm {b c : Chain j E} (hb : IsSmoothChain b) (hc : IsSmoothChain c) :
    IsSmoothChain (b-c) := by
  intro s hs
  by_cases p : b s = 0
  · exact hc s (by simpa [p] using hs)
  exact hb _ p

lemma smooth_iterate (N : ℕ) (c : Chain j E)
    (hx : ChainIn X c) (sc : IsSmoothChain c) (hc : IsCycle c) :
    ∃ b : Chain (j+1) E, ChainIn X b ∧ IsSmoothChain b ∧
      boundary j b = c - ((subdivision j)^[N]) c := by
  induction N with
  | zero =>
    exact ⟨0, (mem_supportedChains X _).mp (Submodule.zero_mem _),
      fun s hs => (hs rfl).elim, by simp⟩
  | succ N ih =>
    obtain ⟨b,hb,sb,eb⟩ := ih
    let u := ((subdivision j)^[N]) c
    have xu : ChainIn X u := iterate_inside N c hx
    have zu : IsCycle u := iterate_cycle N c hc
    refine ⟨b + correction j u,supported_sum hb (correction_inside _ xu),
      add_sm sb (CechReading.correction_sm (CechReading.iterate_sm N sc)),?_⟩
    rw [map_add,eb,boundary_correction_cycle u zu,Function.iterate_succ_apply']
    exact sub_add_sub_cancel _ _ _

omit [NormedSpace ℝ E] in
lemma comm (c : Chain (j+1) E) (N : ℕ) :
    ((subdivision j)^[N]) (boundary j c) = boundary j (((subdivision (j+1))^[N]) c) := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,boundary_subdivision]

lemma fine_edge {b : Chain (j+1) E} (h : ∀ s, b s ≠ 0 → fine X r (j+1) s) :
    ∀ t, edge j b t ≠ 0 → fine X r j t := by
  apply carry (edge j) b (fine X r j)
  intro s hs
  rw [edge_unit]
  intro t ht
  by_contra nf
  apply ht
  rw [Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro i _
  have ne : t ≠ simplexFace s i := fun e => nf (e.symm ▸ fine_faces (h s hs) i)
  simp [Finsupp.single_eq_of_ne ne]

lemma fill_on_tube (A : Realization X r) (sm : ContDiff ℝ ∞ A.R) (pr : 0 < r)
    {c : Chain j E} (xc : ChainIn X c) (sc : IsSmoothChain c)
    {b : Chain (j+1) E} (xb : ChainIn X b) (eb : boundary j b = c) :
    ∃ a : Chain (j+1) E, ChainIn X a ∧ IsSmoothChain a ∧ boundary j a = c := by
  have zc : IsCycle c := eb ▸ edge_cycle j b
  obtain ⟨N,dia⟩ := SmallChainsProof.W863SmallChains.eventually_diameter b pr
  let u := ((subdivision j)^[N]) c
  let v := ((subdivision (j+1))^[N]) b
  have ev : edge j v = u := (comm b N).symm.trans (congrArg _ eb)
  have fv : ∀ s, v s ≠ 0 → fine X r (j+1) s := fun s hs =>
    ⟨iterate_inside N b xb s hs,dia N le_rfl s (Finsupp.mem_support_iff.mpr hs)⟩
  have fu : ∀ s, u s ≠ 0 → fine X r j s := ev ▸ fine_edge fv
  obtain ⟨w,xw,sw,ew⟩ := smooth_iterate N c xc sc zc
  obtain ⟨pv,sv⟩ := straight_good A sm fv
  have h := slide_edge A sm fu (iterate_cycle N c zc)
  have p := push_straight A fv
  rw [ev] at p
  refine ⟨w + sweep (slide A sm) j u + push (straight A) (j+1) v,
    supported_sum (supported_sum xw (slide_inside A sm fu)) pv,
    add_sm (add_sm sw (slide_smooth A sm (CechReading.iterate_sm N sc))) sv,?_⟩
  change edge j _ = _
  change edge j w = c-u at ew
  rw [map_add,map_add,ew,h,p,sub_add_sub_cancel,sub_add_cancel]

theorem fill {Y : Set (HSpace n)} (hy : SmoothProj n d Y) {c : Chain j (HSpace n)}
    (xc : ChainIn Y c) (sc : IsSmoothChain c) {b : Chain (j+1) (HSpace n)}
    (xb : ChainIn Y b) (eb : boundary j b = c) :
    ∃ a : Chain (j+1) (HSpace n), ChainIn Y a ∧ IsSmoothChain a ∧ boundary j a = c := by
  obtain ⟨R,sm,fx,nb⟩ := smooth_retraction hy
  obtain ⟨ρ,pρ,tube⟩ := (OMA.R_wp_hodge_conjecture_R1_H2_R1_H2_R1.projective_compact hy.1).exists_thickening_subset_open
    isOpen_interior nb
  let A : Realization Y (ρ/2) := ⟨interior (R ⁻¹' Y),R,ρ,half_lt_self pρ,tube,
    sm.continuous.continuousOn,fun _ ht => (show _ ∈ R ⁻¹' Y from interior_subset ht),fx⟩
  exact fill_on_tube A sm (half_pos pρ) xc sc xb eb

end
end SmoothCap

end

section

open OMA.S_wp_hodge_conjecture
open Set Filter Function
open scoped Topology BigOperators ContDiff
open SmallChainsProof.W863RegisteredSubdivision SmallChainsProof.W863SupportClasses
open WordPrism hiding boundary
open SoftCarrier SmoothCap LocalCap
namespace PuncturedCap
noncomputable section

variable {n j k d : ℕ} {r : ℝ}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X Y K : Set E}

lemma push_control (A : Realization X r) (hR : MapsTo A.R (Metric.thickening A.ρ K) Y)
    {b : Chain j E} (kb : ChainIn K b)
    (h : ∀ s, b s ≠ 0 → fine X r j s) :
    ChainIn Y (push (straight A) j b) := by
  apply carry (push (straight A) j) b (fun s : Simplex j E => ∀ t, s t ∈ Y)
  intro s hs
  rw [push_one]
  apply on_single (fun s : Simplex j E => ∀ t, s t ∈ Y)
  intro t
  rw [straight,A.run (small_vertices (h s hs))]
  apply hR
  apply Metric.mem_thickening_iff.mpr
  refine ⟨_,kb s hs t,?_⟩
  exact (mix_close _ _ _ (fun i => ((h s hs).2 (_root_.stdSimplex.vertex i) t).le)).trans_lt A.lt

lemma slide_control (A : Realization X r) (sm : ContDiff ℝ ∞ A.R)
    (hR : MapsTo A.R (Metric.thickening A.ρ K) Y)
    {u : Chain j E} (ku : ChainIn K u) (h : ∀ s, u s ≠ 0 → fine X r j s) :
    ChainIn Y (sweep (slide A sm) j u) := by
  apply sweep_inside
  intro s hs p
  apply hR
  apply Metric.mem_thickening_iff.mpr
  refine ⟨_,ku s hs p.1,(segment_near s (mix (vertices s)) p).trans_lt ?_⟩
  exact (mix_close _ _ _ (fun i => ((h s hs).2 (_root_.stdSimplex.vertex i) p.1).le)).trans_lt A.lt

lemma fill_local (A : Realization X r) (sm : ContDiff ℝ ∞ A.R) (pr : 0 < r)
    (hR : MapsTo A.R (Metric.thickening A.ρ K) Y)
    {c : Chain j E} (yc : On Y c) (sc : IsSmoothChain c)
    {b : Chain (j+1) E} (xb : On X b) (kb : On K b) (eb : boundary j b = c) :
    ∃ a : Chain (j+1) E, On Y a ∧ IsSmoothChain a ∧ boundary j a = c := by
  have zc : IsCycle c := eb ▸ edge_cycle j b
  have kc : On K c := eb ▸ kb.bd
  obtain ⟨N,dia⟩ := SmallChainsProof.W863SmallChains.eventually_diameter b pr
  let u := ((subdivision j)^[N]) c
  let v := ((subdivision (j+1))^[N]) b
  have ev : edge j v = u := (comm b N).symm.trans (congrArg _ eb)
  have fv : ∀ s, v s ≠ 0 → fine X r (j+1) s := fun s hs =>
    ⟨iterate_inside N b xb s hs,dia N le_rfl s (Finsupp.mem_support_iff.mpr hs)⟩
  have fu : ∀ s, u s ≠ 0 → fine X r j s := ev ▸ fine_edge fv
  obtain ⟨w,yw,sw,ew⟩ := smooth_iterate N c yc sc zc
  have sv := (straight_good A sm fv).2
  have h := slide_edge A sm fu (iterate_cycle N c zc)
  have p := push_straight A fv
  rw [ev] at p
  have ys := slide_control A sm hR (iterate_inside N c kc) fu
  have yv := push_control A hR (iterate_inside N b kb) fv
  refine ⟨w + sweep (slide A sm) j u + push (straight A) (j+1) v,
    supported_sum (supported_sum yw ys) yv,
    add_sm (add_sm sw (slide_smooth A sm (CechReading.iterate_sm N sc))) sv,?_⟩
  change edge j _ = _
  change edge j w = c-u at ew
  rw [map_add,map_add,ew,h,p,sub_add_sub_cancel,sub_add_cancel]

theorem fill_open {Z U : Set (HSpace n)} (hz : SmoothProj n d Z) (op : IsOpen U)
    {c : Chain j (HSpace n)} (sc : IsSmoothChain c) {b : Chain (j+1) (HSpace n)}
    (hb : On (Z ∩ U) b) (eb : boundary j b = c) :
    ∃ a : Chain (j+1) (HSpace n), On (Z ∩ U) a ∧ IsSmoothChain a ∧ boundary j a = c := by
  obtain ⟨R,sm,fx,nb⟩ := smooth_retraction hz
  obtain ⟨ρ,pρ,tube⟩ := (OMA.R_wp_hodge_conjecture_R1_H2_R1_H2_R1.projective_compact hz.1).exists_thickening_subset_open
    isOpen_interior nb
  have aux : carrier b ⊆ R ⁻¹' (interior (R ⁻¹' Z) ∩ U) := by
    intro x hx
    have h := hb.carrier_sub hx
    change R x ∈ interior (R ⁻¹' Z) ∩ U
    rw [fx x h.1]
    exact ⟨nb h.1,h.2⟩
  obtain ⟨τ,pτ,localTube⟩ := (compact_carrier b).exists_thickening_subset_open
    ((isOpen_interior.inter op).preimage sm.continuous) aux
  let δ := min ρ τ
  have pos : 0 < δ := lt_min pρ pτ
  have incl : Metric.thickening δ Z ⊆ interior (R ⁻¹' Z) :=
    (Metric.thickening_mono (min_le_left ρ τ) Z).trans tube
  let A : Realization Z (δ/2) := ⟨interior (R ⁻¹' Z),R,δ,half_lt_self pos,incl,
    sm.continuous.continuousOn,fun _ ht => (show _ ∈ R ⁻¹' Z from interior_subset ht),fx⟩
  have ctrl : MapsTo A.R (Metric.thickening A.ρ (carrier b)) (Z ∩ U) := by
    intro y hy
    have ht := localTube ((Metric.thickening_mono (min_le_right ρ τ) (carrier b)) hy)
    have h' : y ∈ Metric.thickening δ Z := by
      obtain ⟨w,hw,hd⟩ := Metric.mem_thickening_iff.mp hy
      exact Metric.mem_thickening_iff.mpr ⟨w,(hb.carrier_sub hw).1,hd⟩
    exact ⟨A.hit (incl h'),ht.2⟩
  exact fill_local A sm (half_pos pos) ctrl (eb ▸ hb.bd) sc
    (hb.mono inter_subset_left) (on_carrier b) eb

end
end PuncturedCap

end

section

open OMA.S_wp_hodge_conjecture
open Set Filter Function
open scoped Topology BigOperators ContDiff
open SmoothCap LocalCap
namespace PuncturedCap
noncomputable section

variable {n j k d : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Set (HSpace n)} {x : HSpace n}
    {z c : Chain (2*k+2) (HSpace n)}

lemma scalar_smooth {b : Chain j E} (h : IsSmoothChain b) (r : ℚ) : IsSmoothChain (r • b) := by
  intro s hs
  exact h _ (fun e => hs (by simp [e]))

lemma edge_smooth {b : Chain (j+1) E} (h : IsSmoothChain b) : IsSmoothChain (boundary j b) := by
  apply WordPrism.carry (boundary j) b IsSmoothSimplex
  intro s hs
  rw [boundary,Finsupp.linearCombination_single,one_smul]
  intro u hu
  by_contra hn
  apply hu
  rw [Finsupp.finset_sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  have ne : u ≠ simplexFace s i := fun e => hn (e.symm ▸ face_sm (h s hs) i)
  exact Finsupp.single_eq_of_ne ne

lemma relative_rank (hx : SmoothProj n (k+1) X) (mx : x ∈ X)
    (xz : On X z) (cz : boundary (2*k+1) z = 0) (nz : ¬ Fills X z)
    (hc : Rel X {x} c) : ∃ r : ℚ, Van X {x} (c-r • z) := by
  let a := complex_atlas hx
  have hn := a.nonzero (LocalCap.projective_compact hx.1) hx.2.1.isPreconnected xz cz nz x mx
  exact (a.point mx).rank _ z (Rel.cycle xz cz _) hn c hc

lemma cap_away (hx : SmoothProj n (k+1) X) (mx : x ∈ X)
    (xz : On X z) (cz : boundary (2*k+1) z = 0) (nz : ¬ Fills X z)
    (hc : Rel X {x} c) (sc : IsSmoothChain c) :
    ∃ a : Chain (2*k+2) (HSpace n), On (X ∩ {x}ᶜ) a ∧ IsSmoothChain a ∧
      boundary (2*k+1) a = boundary (2*k+1) c := by
  obtain ⟨r,w,xw,bw⟩ := relative_rank hx mx xz cz nz hc
  have h := (hc.inside.sub (xz.scale r)).sub xw.bd
  apply fill_open hx isOpen_compl_singleton (edge_smooth sc) (h.both bw)
  rw [map_sub,map_sub,map_smul,cz,bd_bd,smul_zero,sub_zero,sub_zero]

lemma express (hx : SmoothProj n (k+1) X) (mx : x ∈ X)
    (xz : On X z) (sz : IsSmoothChain z) (cz : boundary (2*k+1) z = 0) (nz : ¬ Fills X z)
    (hc : Rel X {x} c) (sc : IsSmoothChain c) :
    ∃ (a : Chain (2*k+2) (HSpace n)) (r : ℚ) (b : Chain (2*k+3) (HSpace n)),
      On (X ∩ {x}ᶜ) a ∧ IsSmoothChain a ∧ On X b ∧ IsSmoothChain b ∧
      boundary (2*k+2) b = c - a - r • z := by
  obtain ⟨a,xa,sa,ea⟩ := cap_away hx mx xz cz nz hc sc
  have h := hc.inside.sub (xa.mono inter_subset_left)
  have e : boundary (2*k+1) (c-a) = 0 := by rw [map_sub,ea,sub_self]
  obtain ⟨r,hr⟩ := relative_rank hx mx xz cz nz (Rel.cycle h e _)
  have hc' := h.sub (xz.scale r)
  have e' : boundary (2*k+1) (c-a-r • z) = 0 := by rw [map_sub,e,map_smul,cz,smul_zero,sub_zero]
  have hfill : Fills X (c-a-r • z) := by
    by_contra hn
    exact (complex_atlas hx).nonzero (LocalCap.projective_compact hx.1)
      hx.2.1.isPreconnected hc' e' hn x mx hr
  obtain ⟨w,xw,ew⟩ := hfill
  obtain ⟨b,xb,sb,eb⟩ := SmoothCap.fill hx hc' (sub_sm (sub_sm sc sa) (scalar_smooth sz r)) xw ew
  exact ⟨a,r,b,xa,sa,xb,sb,eb⟩

end
end PuncturedCap

end

section

open Set Filter Function
open scoped ContDiff Topology
open OMA.S_wp_hodge_conjecture
namespace LocalPotential
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {X : Set E} {x : E} {n d j : ℕ}

/- Smooth extension of any germ given by an open set of smooth points. -/
omit [FiniteDimensional ℝ F] in
lemma smooth_germ {p : E → F} (h : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ p y) :
    ∃ P : E → F, ContDiff ℝ ∞ P ∧ P =ᶠ[𝓝 x] p := by
  obtain ⟨f,sf,_,df,_,fx⟩ := exists_contDiff_tsupport_subset (n:=⊤)
    (show {y | ContDiffAt ℝ ∞ p y} ∈ 𝓝 x from h)
  let b : ContDiffBump (1:ℝ) := ⟨1/4,1/2,by norm_num,by norm_num⟩
  have bz : b 0 = 0 := b.zero_of_le_dist (by norm_num [Real.dist_eq,b])
  let P (y : E) := b (f y) • p y
  refine ⟨P,contDiff_iff_contDiffAt.mpr ?_,?_⟩
  · intro y
    by_cases hy : y ∈ tsupport f
    · exact (b.contDiff.contDiffAt.comp y df.contDiffAt).smul (sf hy)
    · apply (contDiffAt_const (c:=(0:F))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hz
      change f z = 0 at hz
      simp [P,hz,bz]
  · have hb : ∀ᶠ y in 𝓝 x, f y ∈ Metric.closedBall 1 b.rIn :=
      df.continuous.continuousAt.preimage_mem_nhds (by rw [fx]; exact Metric.closedBall_mem_nhds _ b.rIn_pos)
    filter_upwards [hb] with y hy
    simp [P,b.one_of_mem_closedBall hy]

/-- A smooth ambient extension of the inverse of an embedded parametrization. -/
lemma inverse_germ {U : Set F} {V : Set E} {p : F → E} {q : E → F} {u : F}
    (op : IsOpen U) (sm : ∀ v ∈ U, ContDiffAt ℝ ∞ p v) (hu : u ∈ U)
    (ov : IsOpen V) (img : p '' U = X ∩ V)
    (cq : ContinuousOn q (X ∩ V)) (left : ∀ v ∈ U, q (p v) = v)
    (reg : Injective (fderiv ℝ p u)) :
    ∃ Q : E → F, ContDiff ℝ ∞ Q ∧ ∀ᶠ y in 𝓝 (p u), y ∈ X → Q y = q y := by
  let : CompleteSpace F := FiniteDimensional.complete ℝ F
  let P := fderiv ℝ p u
  obtain ⟨l,hl⟩ := P.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr reg)
  let L : E →L[ℝ] F := l.toContinuousLinearMap
  let f := L ∘ p
  have smooth (v) (hv : v ∈ U) : ContDiffAt ℝ ∞ f v :=
    L.contDiff.contDiffAt.comp v (sm v hv)
  have d : HasFDerivAt f ((ContinuousLinearEquiv.refl ℝ F) : F →L[ℝ] F) u := by
    have eq : L.comp P = (ContinuousLinearEquiv.refl ℝ F : F →L[ℝ] F) := by
      ext x
      exact DFunLike.congr_fun hl x
    rw [← eq]
    exact L.hasFDerivAt.comp u ((sm _ hu).differentiableAt (by simp)).hasFDerivAt
  let e := (smooth _ hu).toOpenPartialHomeomorph f d (by simp)
  have src : u ∈ e.source := (smooth _ hu).mem_toOpenPartialHomeomorph_source d (by simp)
  have tgt : L (p u) ∈ e.target := e.map_source src
  have inv : ∀ᶠ v in 𝓝 u, (fderiv ℝ f v).IsInvertible := by
    exact ((smooth _ hu).continuousAt_fderiv (by simp)).preimage_mem_nhds
      (ContinuousLinearEquiv.isOpen.mem_nhds ⟨ContinuousLinearEquiv.refl ℝ F,d.fderiv.symm⟩)
  have te : Tendsto (e.symm ∘ L) (𝓝 (p u)) (𝓝 u) := by
    have z : e.symm (L (p u)) = u := e.left_inv src
    conv_rhs => rw [← z]
    exact (e.symm.continuousAt tgt).tendsto.comp L.continuous.continuousAt
  have hu' : p u ∈ X ∩ V := img ▸ mem_image_of_mem p hu
  have within : ∀ᶠ y in 𝓝 (p u), y ∈ X ∩ V → q y ∈ e.source := by
    rw [← eventually_nhdsWithin_iff]
    exact (cq (p u) hu').preimage_mem_nhdsWithin
      (e.open_source.mem_nhds (by rwa [left _ hu]))
  have aux : ∀ᶠ y in 𝓝 (p u), ContDiffAt ℝ ∞ (e.symm ∘ L) y ∧ (y ∈ X → e.symm (L y) = q y) := by
    filter_upwards [te.eventually (inter_mem (op.mem_nhds hu) inv), within,
      L.continuous.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds tgt),
      ov.mem_nhds hu'.2] with y hy wy ty vy
    have hv : e.symm (L y) ∈ U := hy.1
    obtain ⟨A,hA⟩ : (fderiv ℝ f (e.symm (L y))).IsInvertible := hy.2
    have di : HasFDerivAt f (A : F →L[ℝ] F) (e.symm (L y)) := by
      rw [hA]
      exact ((smooth _ hv).differentiableAt (by simp)).hasFDerivAt
    have de : ContDiffAt ℝ ∞ e.symm (L y) := e.contDiffAt_symm ty di (smooth _ hv)
    refine ⟨de.comp y L.contDiff.contDiffAt,?_⟩
    · intro xy
      have h := wy ⟨xy,vy⟩
      obtain ⟨v,hv',rfl⟩ := (show y ∈ p '' U by rw [img];exact ⟨xy,vy⟩)
      rw [left _ hv'] at h
      rw [left _ hv']
      exact e.left_inv h
  obtain ⟨Q,sQ,eq⟩ := smooth_germ (aux.mono fun _ h => h.1)
  refine ⟨Q,sQ,?_⟩
  filter_upwards [aux,eq] with y hy ey hx
  exact ey.trans (hy.2 hx)

end
end LocalPotential

end

section

open Set Filter Function
open scoped ContDiff Topology
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R1_H2_R1_H2_R1
namespace LocalPotential
noncomputable section

variable {n d : ℕ} {X : Set (HSpace n)}
  {U : Set (HChartSpace d)} {g : HChartSpace d → (Fin (n+1) → ℂ)}

def plot (g : HChartSpace d → (Fin (n+1) → ℂ)) (x : HChartSpace d) := projPt (g x)

lemma plot_smooth (h : HolLiftInto X U g) (x) (hx : x ∈ U) :
    ContDiffAt ℝ ∞ (plot g) x := by
  have glass : ContDiffAt ℝ ∞ g x :=
    ((ComplexLocal.smooth h.1 h.2.1).contDiffAt (h.1.mem_nhds hx)).restrict_scalars ℝ
  have coord := contDiffAt_pi.mp glass
  have bar (i : Fin (n+1)) : ContDiffAt ℝ ∞ (fun v => star (g v i)) x :=
    Complex.conjCLE.contDiff.contDiffAt.comp x (coord i)
  apply contDiffAt_pi.mpr
  intro ij
  simp only [plot,projPt, div_eq_mul_inv]
  exact ((coord ij.1).mul (bar ij.2)).mul ((ContDiffAt.sum (𝕜:=ℝ) (s:=Finset.univ)
    (f:=fun i u => g u i * star (g u i)) (fun i _ => (coord i).mul (bar i))).inv
    (normSum_ne_zero' (h.2.2 x hx).1))

/-- Smooth global functions in both directions, inverse on the local patch.
The forward function agrees there with a holomorphic homogeneous lift. -/
structure Chart (X : Set (HSpace n)) (d : ℕ) where
  U : Set (HChartSpace d)
  V : Set (HSpace n)
  g : HChartSpace d → (Fin (n+1) → ℂ)
  P : HChartSpace d → HSpace n
  Q : HSpace n → HChartSpace d
  sm : ContDiff ℝ ∞ P
  sq : ContDiff ℝ ∞ Q
  hol : HolLiftInto X U g
  op : IsOpen V
  rep : ∀ u ∈ U, P u = plot g u
  into : ∀ u ∈ U, P u ∈ V
  left : ∀ u ∈ U, Q (P u) = u
  right : ∀ y ∈ X ∩ V, Q y ∈ U ∧ P (Q y) = y
  reg : ∀ u ∈ U, Injective (fderiv ℝ (plot g) u)

theorem charts (hx : SmoothProj n d X) (x : HSpace n) (mx : x ∈ X) :
    ∃ C : Chart X d, x ∈ C.V := by
  obtain ⟨U,V,g,q,h,ov,xv,img,cq,left,reg⟩ := hx.2.2 x mx
  change plot g '' U = X ∩ V at img
  obtain ⟨u,hu,ex⟩ := (show x ∈ plot g '' U by rw [img]; exact ⟨mx,xv⟩)
  have qx : q x = u := ex ▸ (show q (plot g u) = u from left _ hu)
  have sp : ∀ᶠ y in 𝓝 u, ContDiffAt ℝ ∞ (plot g) y := by
    filter_upwards [h.1.mem_nhds hu] with y hy
    exact plot_smooth h y hy
  obtain ⟨P,sP,eP⟩ := smooth_germ sp
  obtain ⟨Q,sQ,eQ⟩ := inverse_germ (p:=plot g) h.1 (plot_smooth h) hu ov img cq left (reg _ hu)
  rw [ex] at eQ
  obtain ⟨D,dsub,dop,ud⟩ := _root_.mem_nhds_iff.mp (inter_mem (h.1.mem_nhds hu) eP)
  have qx' : Q x = u := (eQ.self_of_nhds mx).trans qx
  have pre : ∀ᶠ y in 𝓝 x, Q y ∈ D :=
    sQ.continuous.continuousAt.preimage_mem_nhds (dop.mem_nhds (by rwa [qx']))
  obtain ⟨B,bsub,bop,xb⟩ := _root_.mem_nhds_iff.mp
    (inter_mem (ov.mem_nhds xv) (inter_mem eQ pre))
  let W := D ∩ P ⁻¹' B
  have sub : W ⊆ U := fun _ hw => (dsub hw.1).1
  have rep : ∀ v ∈ W, P v = plot g v := fun _ hw => (dsub hw.1).2
  have hw : HolLiftInto X W g := ⟨dop.inter (bop.preimage sP.continuous),h.2.1.mono sub,
    fun _ e => h.2.2 _ (sub e)⟩
  refine ⟨⟨W,B,g,P,Q,sP,sQ,hw,bop,rep,fun _ e => e.2,?_,?_,fun _ e => reg _ (sub e)⟩,xb⟩
  · intro v hv
    have pv : P v ∈ X := (rep v hv).symm ▸ (h.2.2 _ (sub hv)).2
    rw [(bsub hv.2).2.1 pv,rep _ hv]
    exact left _ (sub hv)
  · rintro y ⟨my,by'⟩
    have m : y ∈ X ∩ V := ⟨my,(bsub by').1⟩
    have eq : plot g (q y) = y := by
      rw [← img] at m
      obtain ⟨v,hv,rfl⟩ := m
      rw [show q (plot g v) = v from left _ hv]
    have hD : Q y ∈ D := (bsub by').2.2
    have right : P (Q y) = y := by
      calc
        _ = plot g (Q y) := (dsub hD).2
        _ = y := by rw [(bsub by').2.1 my,eq]
    exact ⟨⟨hD,show P (Q y) ∈ B by rwa [right]⟩,right⟩

end
end LocalPotential

end

section

open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R1_H2_R1_H2_R1
open LocalPotential GraphTransfer Set Filter Function
open scoped Topology ContDiff BigOperators
namespace LocalTrace
noncomputable section

variable {n k q : ℕ} {X : Set (HSpace n)}

lemma dimension (k : ℕ) : Module.finrank ℝ (HChartSpace (k+1)) = 2*k+2 := by
  simp [HChartSpace,Module.finrank_pi_fintype,Complex.finrank_real_complex]
  omega

end
end LocalTrace

end

section

open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R1_H2_R1_H2_R1
open LocalPotential GraphTransfer Set Filter Function
open scoped Topology ContDiff BigOperators
namespace LocalTrace
noncomputable section
variable {n d q k : ℕ} {X : Set (HSpace n)}

def frame (C : Chart X d) (x : HSpace n) : HChartSpace d →L[ℝ] HSpace n :=
  fderiv ℝ C.P (C.Q x)

lemma through {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
    {p : T → HSpace n} {x : T} {C : Chart X d}
    (dp : DifferentiableAt ℝ p x) (hx : ∀ᶠ y in 𝓝 x, p y ∈ X)
    (hv : p x ∈ C.V) (v : Fin q → T) :
    ∃ u : Fin q → HChartSpace d, fderiv ℝ p x ∘ v = frame C (p x) ∘ u := by
  have germ : C.P ∘ (C.Q ∘ p) =ᶠ[𝓝 x] p := by
    filter_upwards [hx,dp.continuousAt.preimage_mem_nhds (C.op.mem_nhds hv)] with y hy hvy
    exact (C.right _ ⟨hy,hvy⟩).2
  have dq := (C.sq.differentiable (by simp) _).comp x dp
  have h := germ.fderiv_eq (𝕜:=ℝ)
  rw [fderiv_comp _ (C.sm.differentiable (by simp) _) dq] at h
  refine ⟨fderiv ℝ (C.Q ∘ p) x ∘ v,?_⟩
  rw [← h]
  rfl

end
end LocalTrace

end

section

open OMA.S_wp_hodge_conjecture
open Set Filter Function LocalTrace LocalPotential GraphTransfer LocalCap
open VerifiedStokes.SimplexStokes
open scoped Topology BigOperators ContDiff
namespace PuncturedCap
noncomputable section

variable {n j k : ℕ} {X : Set (HSpace n)} {x : HSpace n}
    {z c : Chain (2*k+2) (HSpace n)}

lemma excessive (T : HChartSpace (k+1) [⋀^Fin (2*k+3)]→L[ℝ] ℂ) : T = 0 := by
  let b := Module.finBasisOfFinrankEq ℝ _ (dimension k)
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  apply b.ext_alternating
  intro i hi
  have h := Fintype.card_le_of_injective i hi
  simp only [Fintype.card_fin] at h
  omega

lemma top_vanish (hx : SmoothProj n (k+1) X)
    {B : AmbientForm (HSpace n) (2*k+2)} (sb : ContDiff ℝ ∞ B)
    {b : Chain (2*k+3) (HSpace n)} (xb : On X b) (sm : IsSmoothChain b) :
    periods B (boundary (2*k+2) b) = 0 := by
  rw [stokes_chain (contDiff_infty.mp sb 1) sm,periods_eq]
  have e : period (extDeriv B) b = period 0 b := by
    apply period_tangent xb sm
    intro p sp y h
    obtain ⟨C,hv⟩ := charts hx _ h.self_of_nhds
    apply ContinuousAlternatingMap.ext
    intro v
    obtain ⟨u,hu⟩ := through (C:=C) (sp.differentiable (by simp) y) h hv v
    change extDeriv B (p y) (fderiv ℝ p y ∘ v) = 0
    rw [hu]
    exact DFunLike.congr_fun (excessive
      ((extDeriv B (p y)).compContinuousLinearMap (frame C (p y)))) u
  rw [e]
  simp [period,simplexPeriod]

lemma support_zero {B : AmbientForm (HSpace n) j} {a : Chain j (HSpace n)}
    (sa : IsSmoothChain a) (hz : ∀ t ∈ carrier a, B t = 0) : periods B a = 0 := by
  rw [periods_eq]
  have e : period B a = period 0 a := by
    apply period_tangent (on_carrier a) sa
    intro p sp y h
    unfold back
    rw [hz _ h.self_of_nhds]
    rfl
  rw [e]
  simp [period,simplexPeriod]

lemma transfer (hx : SmoothProj n (k+1) X) (mx : x ∈ X)
    (xz : On X z) (sz : IsSmoothChain z) (cz : boundary (2*k+1) z = 0) (nz : ¬ Fills X z)
    (hc : Rel X {x} c) (sc : IsSmoothChain c)
    (hit : ∀ U : Set (HSpace n), IsOpen U → x ∈ U →
      ∃ B : AmbientForm (HSpace n) (2*k+2), ContDiff ℝ ∞ B ∧
        (∀ y ∈ X \ U, B y = 0) ∧ period B c ≠ 0) :
    ∀ U : Set (HSpace n), IsOpen U → x ∈ U →
      ∃ B : AmbientForm (HSpace n) (2*k+2), ContDiff ℝ ∞ B ∧
        (∀ y ∈ X \ U, B y = 0) ∧ period B z ≠ 0 := by
  intro U op xu
  obtain ⟨a,r,b,xa,sa,xb,sb,eb⟩ := express hx mx xz sz cz nz hc sc
  have xm : x ∈ (carrier a)ᶜ := fun h => (xa.carrier_sub h).2 rfl
  obtain ⟨B,sB,out,ne⟩ := hit (U ∩ (carrier a)ᶜ)
    (op.inter (compact_carrier a).isClosed.isOpen_compl) ⟨xu,xm⟩
  refine ⟨B,sB,fun y hy => out _ ⟨hy.1,fun h => hy.2 h.1⟩,?_⟩
  intro hz
  have ca : periods B a = 0 := support_zero sa
    fun y hy => out _ ⟨(xa.carrier_sub hy).1,fun h => h.2 hy⟩
  have h := top_vanish hx sB xb sb
  rw [eb,map_sub,map_sub,map_smul,ca,periods_eq B z,hz,smul_zero,sub_zero,sub_zero,
    periods_eq] at h
  exact ne h
end
end PuncturedCap

end

section

open OMA.S_wp_hodge_conjecture
open Set Filter Function LocalTrace LocalPotential GraphTransfer LocalCap MeasureTheory
open VerifiedStokes.SimplexStokes VerifiedStokes.W863SimplexInterior
open scoped Topology BigOperators ContDiff
namespace PuncturedCap
noncomputable section

variable {n j d k : ℕ} {X : Set (HSpace n)} {x : HSpace n}

lemma volume_form (j : ℕ) : ∃ a : Param j [⋀^Fin j]→L[ℝ] ℂ, a basisVec = 1 := by
  let b := Pi.basisFun ℝ (Fin j)
  let f := Complex.ofRealCLM.toLinearMap.compAlternatingMap b.det
  have cf : Continuous f := Complex.continuous_ofReal.comp b.continuous_toMatrix.matrix_det
  let a : Param j [⋀^Fin j]→L[ℝ] ℂ := ⟨⟨f.toMultilinearMap,cf⟩,f.map_eq_zero_of_eq'⟩
  refine ⟨a,?_⟩
  have h : (basisVec : Fin j → Param j) = b := by
    funext i
    exact (Pi.basisFun_apply ℝ (Fin j) i).symm
  change (↑(b.det basisVec) : ℂ) = 1
  rw [h,b.det_self,Complex.ofReal_one]

lemma center (j : ℕ) :
    ∃ t : Param j, t ∈ interior (Domain j) ∧ ∀ i, 0 < CechReading.complete t i := by
  let t : Param j := fun _ => 1 / ((j:ℝ)+1)
  have po (i : Fin j) : 0 < t i := by unfold t; positivity
  have h : ∑ i, t i < 1 := by
    simp only [t,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      ← mul_div_assoc,mul_one]
    exact (div_lt_one (by positivity)).mpr (by linarith)
  refine ⟨t,mem_interior_iff_mem_nhds.mpr ?_,?_⟩
  · have ev : ∀ᶠ u in 𝓝 t, ∀ i, 0 < u i :=
      eventually_all.mpr fun i => (continuous_apply i).continuousAt.eventually
        (lt_mem_nhds (po i))
    have ex : ∀ᶠ u in 𝓝 t, ∑ i, u i < 1 :=
      (continuous_finsetSum _ (fun i _ => continuous_apply i)).continuousAt.eventually
        (gt_mem_nhds h)
    filter_upwards [ev,ex] with u hu h'
    exact ⟨fun i => (hu i).le,h'.le⟩
  · intro i
    cases i using Fin.cases with
    | zero => simpa only [CechReading.complete,Fin.cons_zero] using sub_pos.mpr h
    | succ i => simpa only [CechReading.complete,Fin.cons_succ] using po i

lemma face_omits {t : Param (j+1)} (ht : ∀ i, 0 < CechReading.complete t i)
    (i : Fin (j+2)) (y : BarySimplex j) :
    affine (_root_.stdSimplex.map i.succAbove y) ≠ t := by
  intro he
  have e := ht i
  rw [← he,CechReading.complete_affine,VerifiedStokes.W863BernsteinNatural.map_coord] at e
  simp [Fin.succAbove_ne] at e

lemma integrate_hit {f : Param j → ℝ} (hf : Continuous f) (nn : ∀ t, 0 ≤ f t)
    {t : Param j} (it : t ∈ interior (Domain j)) (ft : f t ≠ 0) :
    (∫ u in Domain j, (f u : ℂ)) ≠ 0 := by
  rw [integral_complex_ofReal]
  apply Complex.ofReal_ne_zero.mpr
  apply ne_of_gt
  apply (integral_pos_iff_support_of_nonneg_ae (Eventually.of_forall nn)
    (hf.continuousOn.integrableOn_compact
      (VerifiedStokes.W863SimplexSlice.compact_domain j))).mpr
  rw [Measure.restrict_apply' (VerifiedStokes.W863SimplexSlice.closed_domain j).measurableSet]
  exact volume.measure_pos_of_mem_nhds (x:=t)
    (inter_mem (hf.continuousAt.eventually_ne ft) (mem_interior_iff_mem_nhds.mp it))

end
end PuncturedCap

end

section

open OMA.S_wp_hodge_conjecture
open Set Filter Function LocalTrace LocalPotential GraphTransfer LocalCap MeasureTheory
open VerifiedStokes.SimplexStokes VerifiedStokes.W863SimplexInterior
open scoped Topology BigOperators ContDiff
namespace PuncturedCap
noncomputable section

variable {n j d k : ℕ} {X : Set (HSpace n)} {x : HSpace n}

lemma fit (e : Param j ≃L[ℝ] HChartSpace d) (t : Param j) {u : HChartSpace d}
    {V : Set (HChartSpace d)} (op : IsOpen V) (hu : u ∈ V) :
    ∃ (p : Param j → HChartSpace d) (q : HChartSpace d → Param j),
      ContDiff ℝ ∞ p ∧ ContDiff ℝ ∞ q ∧ p t = u ∧
      MapsTo p (Domain j) V ∧ ∀ y, q (p y) = y := by
  let F : ℝ × Param j → HChartSpace d := fun w => u + w.1 • e (w.2 - t)
  have cf : Continuous F :=
    continuous_const.add (continuous_fst.smul (e.continuous.comp
      (continuous_snd.sub continuous_const)))
  have sub : ({0} : Set ℝ) ×ˢ Domain j ⊆ F ⁻¹' V := by
    rintro ⟨a,y⟩ ⟨ha,_⟩
    have h : a = 0 := ha
    simpa only [mem_preimage,F,h,zero_smul,add_zero] using hu
  obtain ⟨B,W,ob,_,b0,hd,g⟩ := generalized_tube_lemma isCompact_singleton
    (VerifiedStokes.W863SimplexSlice.compact_domain j) (op.preimage cf) sub
  obtain ⟨r,pr,br⟩ := Metric.mem_nhds_iff.mp (ob.mem_nhds (b0 (mem_singleton (0:ℝ))))
  let a := r/2
  have pa : a ≠ 0 := (half_pos pr).ne'
  have ab : a ∈ B := by
    apply br
    rw [Metric.mem_ball,dist_zero_right,Real.norm_of_nonneg (half_pos pr).le]
    exact half_lt_self pr
  let p := fun y => u + a • e (y - t)
  let q := fun x => t + e.symm (a⁻¹ • (x-u))
  refine ⟨p,q,?_,?_,by simp [p],fun y hy => @g (a,y) ⟨ab,hd hy⟩,?_⟩
  · exact contDiff_const.add ((e.contDiff.comp (contDiff_id.sub contDiff_const)).const_smul a)
  · exact contDiff_const.add (e.symm.contDiff.comp
      ((contDiff_id.sub contDiff_const).const_smul a⁻¹))
  · intro y
    dsimp only [q,p]
    rw [add_sub_cancel_left,inv_smul_smul₀ pa,e.symm_apply_apply,add_sub_cancel]

lemma patch (hx : SmoothProj n (k+1) X) (mx : x ∈ X) (t : Param (2*k+2)) :
    ∃ (P : Param (2*k+2) → HSpace n) (Q : HSpace n → Param (2*k+2)),
      ContDiff ℝ ∞ P ∧ ContDiff ℝ ∞ Q ∧ P t = x ∧ MapsTo P (Domain (2*k+2)) X ∧
        ∀ y ∈ Domain (2*k+2), Q ∘ P =ᶠ[𝓝 y] id := by
  obtain ⟨C,xv⟩ := charts hx x mx
  have dim : Module.finrank ℝ (Param (2*k+2)) = Module.finrank ℝ (HChartSpace (k+1)) := by
    rw [dimension,Module.finrank_pi,Fintype.card_fin]
  obtain ⟨u,eq⟩ := C.right x ⟨mx,xv⟩
  obtain ⟨p,q,sp,sq,pt,pv,inv⟩ := fit (ContinuousLinearEquiv.ofFinrankEq dim) t C.hol.1 u
  refine ⟨C.P ∘ p,q ∘ C.Q,C.sm.comp sp,sq.comp C.sq,?_,?_,?_⟩
  · exact (congrArg C.P pt).trans eq
  · intro y hy
    rw [comp_apply,C.rep _ (pv hy)]
    exact (C.hol.2.2 _ (pv hy)).2
  · intro y hy
    filter_upwards [sp.continuous.continuousAt.preimage_mem_nhds
      (C.hol.1.mem_nhds (pv hy))] with w hw
    change q (C.Q (C.P (p w))) = w
    rw [C.left _ hw,inv]
end
end PuncturedCap

end

section

open OMA.S_wp_hodge_conjecture
open Set Filter Function LocalTrace LocalPotential GraphTransfer LocalCap MeasureTheory
open VerifiedStokes.SimplexStokes VerifiedStokes.W863SimplexInterior
open scoped Topology BigOperators ContDiff
namespace PuncturedCap
noncomputable section

variable {n j d k : ℕ} {X : Set (HSpace n)} {x : HSpace n}

lemma local_volume {P : Param j → HSpace n} {Q : HSpace n → Param j}
    (sp : ContDiff ℝ ∞ P) (sq : ContDiff ℝ ∞ Q)
    (inv : ∀ y ∈ Domain j, Q ∘ P =ᶠ[𝓝 y] id)
    (s : Simplex j (HSpace n)) (se : ∀ t, P (affine t) = s t)
    {t : Param j} (it : t ∈ interior (Domain j)) (pt : P t = x)
    {U : Set (HSpace n)} (ou : IsOpen U) (xu : x ∈ U) :
    ∃ B : AmbientForm (HSpace n) j, ContDiff ℝ ∞ B ∧
      (∀ y ∈ X \ U, B y = 0) ∧ simplexPeriod B s ≠ 0 := by
  obtain ⟨a,ha⟩ := volume_form j
  obtain ⟨f,ts,_,sf,ran,fx⟩ := exists_contDiff_tsupport_subset (n:=⊤) (ou.mem_nhds xu)
  let Ω : AmbientForm (Param j) j := fun _ => a
  let B := f • back Q Ω
  have sB : ContDiff ℝ ∞ B := sf.smul (back_smooth sq contDiff_const)
  refine ⟨B,sB,?_,?_⟩
  · intro y hy
    have he : f y = 0 := by
      by_contra hn
      exact hy.2 (ts (subset_tsupport f hn))
    change f y • back Q Ω y = 0
    rw [he]
    exact zero_smul ℝ (back Q Ω y)
  · have eq (y) (hy : y ∈ Domain j) :
        B (P y) (fun i => fderiv ℝ P y (basisVec i)) = (f (P y) : ℂ) := by
      have ep : back P (back Q Ω) y = Ω y := by
        rw [← back_comp Ω (sp.differentiable (by simp) y)
          (sq.differentiable (by simp) (P y)),back_eq Ω (inv _ hy)]
        apply ContinuousAlternatingMap.ext
        intro v
        rw [back_apply,fderiv_id]
        rfl
      change (f (P y) • back Q Ω (P y)) _ = _
      rw [ContinuousAlternatingMap.smul_apply]
      change f (P y) • back P (back Q Ω) y basisVec = _
      rw [ep,show Ω y basisVec = 1 from ha,Complex.real_smul,mul_one]
    rw [period_formula B s P sp se]
    have e :
        (∫ y in Domain j, B (P y) (fun i => fderiv ℝ P y (basisVec i))) =
        (∫ y in Domain j, (f (P y) : ℂ)) := by
      apply setIntegral_congr_fun (VerifiedStokes.W863SimplexSlice.closed_domain j).measurableSet
      exact eq
    rw [e]
    apply integrate_hit (f:=f ∘ P) (sf.continuous.comp sp.continuous)
      (fun y => (ran (Set.mem_range_self (P y))).1) it
    simp [pt,fx]

end
end PuncturedCap
end
end VolumeAux

end

section

section

open MeasureTheory Set Filter Metric
open scoped Topology ContDiff
namespace ScalarDisk
noncomputable section

lemma integrable_compact {K E : Type} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [OpensMeasurableSpace K] {μ : Measure K} [IsFiniteMeasure μ]
    [NormedAddCommGroup E] {f : K → E} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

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

omit [CompleteSpace F] in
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


def measureSeg (a b : ℝ) : Measure (Icc a b) := (volume : Measure ℝ).comap Subtype.val

variable {a b : ℝ}

local instance segFinite : IsFiniteMeasure (measureSeg a b) := by
  constructor
  unfold measureSeg
  rw [(MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply]
  apply lt_of_le_of_lt _ ((isCompact_Icc (a:=a) (b:=b)).measure_lt_top (μ:=volume))
  apply measure_mono
  rintro _ ⟨v,_,rfl⟩
  exact v.property

omit [CompleteSpace F] in
lemma int_as (le : a ≤ b) (g : ℝ → F) :
    (∫ t in a..b, g t) = ∫ t : Icc a b, g t.val ∂measureSeg a b := by
  rw [intervalIntegral.integral_of_le le,← integral_Icc_eq_integral_Ioc]
  exact (integral_subtype_comap measurableSet_Icc g).symm

lemma smooth_int {g : E → ℝ → F} (sm : ContDiff ℝ ∞ (Function.uncurry g)) (le : a ≤ b) :
    ContDiff ℝ ∞ (fun x => ∫ t in a..b, g x t) := by
  simp_rw [int_as le]
  exact param_smooth sm (continuous_subtype_val (p:=fun x => x ∈ Icc a b)) (measureSeg a b)

lemma int_deriv {g : E → ℝ → F} (sm : ContDiff ℝ ∞ (Function.uncurry g)) (le : a ≤ b)
    (x v : E) :
    fderiv ℝ (fun y => ∫ t in a..b, g y t) x v =
      ∫ t in a..b, fderiv ℝ (fun y => g y t) x v := by
  simp_rw [int_as le]
  let r := Function.uncurry g
  have h := (param_d sm (continuous_subtype_val (p:=fun z => z ∈ Icc a b)) (measureSeg a b) x).fderiv
  have ev := congrArg (fun D : E →L[ℝ] F => D v) h
  let L := ContinuousLinearMap.apply ℝ F v
  have hi : Integrable (fun t : Icc a b => firstD r (x,t.val)) (measureSeg a b) :=
    integrable_compact ((smooth_firstD sm).continuous.comp
      (continuous_const.prodMk continuous_subtype_val))
  exact ev.trans (L.integral_comp_comm hi).symm

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℂ A]
  [FiniteDimensional ℂ A]

/-- Twice the antiholomorphic derivative in the indicated direction. -/
def anti (f : A → ℂ) (x v : A) : ℂ :=
  fderiv ℝ f x v + Complex.I * fderiv ℝ f x (Complex.I • v)

omit [FiniteDimensional ℂ A] in
lemma anti_smooth {f : A → ℂ} (s : ContDiff ℝ ∞ f) (v : A) :
    ContDiff ℝ ∞ (fun x => anti f x v) :=
  ((s.fderiv_right (by simp)).clm_apply contDiff_const).add
    (contDiff_const.mul ((s.fderiv_right (by simp)).clm_apply contDiff_const))

lemma anti_int {g : A → ℝ → ℂ} (sm : ContDiff ℝ ∞ (Function.uncurry g)) (le : a ≤ b)
    (x v : A) :
    anti (fun y => ∫ t in a..b, g y t) x v =
      ∫ t in a..b, anti (fun y => g y t) x v := by
  have cont (w : A) : Continuous (fun t => fderiv ℝ (fun y => g y t) x w) :=
    ((smooth_firstD sm).continuous.comp (continuous_const.prodMk continuous_id)).clm_apply
      continuous_const
  unfold anti
  rw [int_deriv sm le,int_deriv sm le,← intervalIntegral.integral_const_mul]
  symm
  apply intervalIntegral.integral_add
  · exact (cont _).intervalIntegrable ..
  · exact (continuous_const.mul (cont _)).intervalIntegrable ..

end
end ScalarDisk

end

section

open MeasureTheory Set Filter Metric Function
open scoped Topology ContDiff
namespace ScalarDisk
noncomputable section
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℂ A]
  {g : A → ℂ}

def turn (t : ℝ) : ℂ := Complex.exp (t * Complex.I)

lemma halfturn : turn (2 * Real.pi) = turn 0 := by
  simp [turn,Complex.exp_two_pi_mul_I]

lemma norm_turn (t : ℝ) : ‖turn t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma smooth_turn : ContDiff ℝ ∞ turn := by
  unfold turn
  exact (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp

lemma deriv_turn (t : ℝ) : HasDerivAt turn (Complex.I * turn t) t := by
  have h : HasDerivAt (fun s : ℝ => (s:ℂ)) 1 t := by
    simpa using! (Complex.ofRealCLM.hasFDerivAt (x:=t)).hasDerivAt
  rw [mul_comm Complex.I (turn t)]
  unfold turn
  simpa only [one_mul] using! (h.mul_const Complex.I).cexp

lemma antic (D : A →L[ℝ] ℂ) (w : ℂ) (v : A) :
    star w * (D v + Complex.I * D (Complex.I • v)) =
      D (w • v) + Complex.I * D (Complex.I • (w • v)) := by
  have e (z : ℂ) : z • v = z.re • v + z.im • (Complex.I • v) := by
    conv_lhs => rw [← Complex.re_add_im z]
    rw [add_smul,mul_smul,Complex.coe_smul,Complex.coe_smul]
  rw [← mul_smul,e w,e (Complex.I*w)]
  simp only [map_add,D.map_smul,Complex.I_mul_re,Complex.I_mul_im,Complex.real_smul,Complex.ofReal_neg,
    Complex.star_def]
  have z : starRingEnd ℂ w = (w.re:ℂ) - w.im * Complex.I := by
    apply Complex.ext <;> simp
  rw [z]
  linear_combination -((w.im:ℂ) * D (Complex.I • v)) * Complex.I_sq

def radial (x v : A) (r t : ℝ) := x + r • (turn t • v)

lemma smooth_radial (x v : A) : ContDiff ℝ ∞ (uncurry (radial x v)) :=
  contDiff_const.add (contDiff_fst.smul ((smooth_turn.comp contDiff_snd).smul contDiff_const))

lemma ray_d (x v : A) (r t : ℝ) :
    HasDerivAt (fun a => radial x v a t) (turn t • v) r := by
  simpa [radial] using (((hasDerivAt_id' r).smul_const (turn t • v)).const_add x)

lemma circle_d (x v : A) (r t : ℝ) :
    HasDerivAt (radial x v r) (r • (Complex.I • (turn t • v))) t := by
  unfold radial
  simpa only [mul_smul] using! (((deriv_turn t).smul_const v).const_smul r).const_add x

abbrev tau : ℝ := 2 * Real.pi

lemma tau_pos : 0 < tau := mul_pos (by norm_num) Real.pi_pos

lemma circle_cont (x v : A) (r : ℝ) : Continuous (radial x v r) :=
  continuous_const.add (continuous_const.smul (smooth_turn.continuous.smul continuous_const))

lemma circle_zero (s : ContDiff ℝ ∞ g) (x v : A) (r : ℝ) (p : r ≠ 0) :
    (∫ t in 0..tau, fderiv ℝ g (radial x v r t) (Complex.I • (turn t • v))) = 0 := by
  let h t := fderiv ℝ g (radial x v r t) (Complex.I • (turn t • v))
  have hc : Continuous h :=
    ((s.continuous_fderiv (by simp)).comp (circle_cont x v r)).clm_apply
      (continuous_const.smul (smooth_turn.continuous.smul continuous_const))
  have d (t : ℝ) : HasDerivAt (g ∘ radial x v r) (r • h t) t := by
    have d := (s.differentiable (by simp) (radial x v r t)).hasFDerivAt.comp_hasDerivAt t
      (circle_d x v r t)
    rw [map_smul] at d
    exact d
  have z := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=tau)
    (f':=fun t => r • h t) (fun t _ => d t)
    ((show Continuous (fun t => r • h t) from (continuous_const (y:=r)).smul hc).intervalIntegrable ..)
  rw [intervalIntegral.integral_smul] at z
  have e : radial x v r tau = radial x v r 0 := by
    unfold radial tau
    rw [halfturn]
  rw [comp_apply,comp_apply,e,sub_self] at z
  exact (smul_eq_zero.mp z).resolve_left p

lemma circle_anti (s : ContDiff ℝ ∞ g) (x v : A) (r : ℝ) (p : r ≠ 0) :
    (∫ t in 0..tau, star (turn t) * anti g (radial x v r t) v) =
    ∫ t in 0..tau, fderiv ℝ g (radial x v r t) (turn t • v) := by
  have h := (s.continuous_fderiv (by simp)).comp (circle_cont x v r)
  have k : Continuous (fun t => turn t • v) :=
    smooth_turn.continuous.smul continuous_const
  simp_rw [anti,antic]
  rw [intervalIntegral.integral_add,intervalIntegral.integral_const_mul,circle_zero s x v r p,
    mul_zero,add_zero]
  · exact (h.clm_apply k).intervalIntegrable ..
  · exact (continuous_const.mul (h.clm_apply (continuous_const.smul k))).intervalIntegrable ..

lemma mean_d (s : ContDiff ℝ ∞ g) (x v : A) (r : ℝ) (p : r ≠ 0) :
    HasDerivAt (fun a => ∫ t in 0..tau, g (radial x v a t))
      (∫ t in 0..tau, star (turn t) * anti g (radial x v r t) v) r := by
  let k := fun (a t : ℝ) => g (radial x v a t)
  have sk : ContDiff ℝ ∞ (uncurry k) := s.comp (smooth_radial x v)
  have h := (((smooth_int sk tau_pos.le).differentiable (by simp) r).hasFDerivAt).hasDerivAt
  rw [circle_anti s x v r p]
  convert! h using 1
  rw [int_deriv sk tau_pos.le]
  apply intervalIntegral.integral_congr
  intro t _
  have z : HasDerivAt (fun a => k a t) (fderiv ℝ g (radial x v r t) (turn t • v)) r :=
    (s.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r (ray_d x v r t)
  exact z.unique z.differentiableAt.hasFDerivAt.hasDerivAt

lemma anti_formula (s : ContDiff ℝ ∞ g) (x v : A) {R : ℝ} (p : 0 ≤ R)
    (zero : ∀ t, g (radial x v R t) = 0) :
    (∫ r in 0..R, ∫ t in 0..tau, star (turn t) * anti g (radial x v r t) v) =
      -(tau:ℂ) * g x := by
  let k (a t : ℝ) := g (radial x v a t)
  have sk : ContDiff ℝ ∞ (uncurry k) := s.comp (smooth_radial x v)
  let d (r t : ℝ) := star (turn t) * anti g (radial x v r t) v
  have sd : ContDiff ℝ ∞ (uncurry d) := (Complex.conjCLE.contDiff.comp
    (smooth_turn.comp contDiff_snd)).mul ((anti_smooth s v).comp (smooth_radial x v))
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le p
    (smooth_int sk tau_pos.le).continuous.continuousOn (fun r hr => mean_d s x v r hr.1.ne')
    ((smooth_int sd tau_pos.le).continuous.intervalIntegrable ..)
  rw [e]
  simp only [k,zero,intervalIntegral.integral_zero]
  simp only [radial,zero_smul,add_zero,
    intervalIntegral.integral_const,sub_zero,Complex.real_smul,neg_mul,zero_sub]

end
end ScalarDisk

end

section

open MeasureTheory Set Filter Metric Function
open scoped Topology ContDiff
namespace ScalarDisk
noncomputable section

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℂ A]
  {g : A → ℂ} {R : ℝ}

lemma dconst (c : ℂ) {x} (d : DifferentiableAt ℝ g x) (v : A) :
    anti (fun y => c * g y) x v = c * anti g x v := by
  have dt : HasFDerivAt (fun y => c * g y) (c • fderiv ℝ g x) x :=
    d.hasFDerivAt.const_smul c
  rw [anti,dt.fderiv,anti]
  simp only [smul_apply,smul_eq_mul]
  ring

lemma dshift (a x : A) (d : DifferentiableAt ℝ g (x+a)) (v : A) :
    anti (fun y => g (y+a)) x v = anti g (x+a) v := by
  have dt : HasFDerivAt (fun y => g (y+a)) (fderiv ℝ g (x+a)) x :=
    d.hasFDerivAt.comp x ((hasFDerivAt_id x).add_const a)
  rw [anti,dt.fderiv,anti]

def kernel (g : A → ℂ) (v x : A) (r t : ℝ) : ℂ :=
  star (turn t) * g (radial x v r t)

def shell (g : A → ℂ) (v x : A) (r : ℝ) :=
  ∫ t in 0..tau, kernel g v x r t

def transform (R : ℝ) (g : A → ℂ) (v x : A) :=
  (-(tau:ℂ))⁻¹ * ∫ r in 0..R, shell g v x r

lemma kernel_smooth (s : ContDiff ℝ ∞ g) (v : A) :
    ContDiff ℝ ∞ (uncurry (fun p : A × ℝ => kernel g v p.1 p.2)) := by
  exact (Complex.conjCLE.contDiff.comp (smooth_turn.comp contDiff_snd)).mul
    (s.comp (contDiff_fst.fst.add
      (contDiff_fst.snd.smul ((smooth_turn.comp contDiff_snd).smul contDiff_const))))

variable [FiniteDimensional ℂ A]

lemma shell_smooth (s : ContDiff ℝ ∞ g) (v : A) :
    ContDiff ℝ ∞ (uncurry (shell g v)) :=
  smooth_int (kernel_smooth s v) tau_pos.le

lemma transform_smooth (s : ContDiff ℝ ∞ g) (v : A) (le : 0 ≤ R) :
    ContDiff ℝ ∞ (transform R g v) :=
  contDiff_const.mul (smooth_int (shell_smooth s v) le)

lemma shell_d (s : ContDiff ℝ ∞ g) (v x u : A) (r : ℝ) :
    anti (fun a => shell g v a r) x u =
    ∫ t in 0..tau, star (turn t) * anti g (radial x v r t) u := by
  have sm : ContDiff ℝ ∞ (uncurry (fun a : A => kernel g v a r)) :=
    (kernel_smooth s v).comp ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd)
  unfold shell
  rw [anti_int sm tau_pos.le]
  apply intervalIntegral.integral_congr
  intro t _
  let w := r • (turn t • v)
  have d := s.differentiable (by simp)
  change anti (fun a => star (turn t) * g (a+w)) x u = _
  have ds : DifferentiableAt ℝ (fun a => g (a + w)) x := (d _).comp x (differentiableAt_id.add_const w)
  rw [dconst _ ds,dshift w x (d _) u]
  rfl

lemma transform_d (s : ContDiff ℝ ∞ g) (v x u : A) (le : 0 ≤ R) :
    anti (transform R g v) x u =
    (-(tau:ℂ))⁻¹ * ∫ r in 0..R, ∫ t in 0..tau, star (turn t) * anti g (radial x v r t) u := by
  unfold transform
  rw [dconst _ ((smooth_int (shell_smooth s v) le).differentiable (by simp) x),
    anti_int (shell_smooth s v) le]
  simp_rw [shell_d s]

theorem transform_self (s : ContDiff ℝ ∞ g) (v x : A) (le : 0 ≤ R)
    (zero : ∀ t, g (radial x v R t) = 0) :
    anti (transform R g v) x v = g x := by
  have nz : -(tau:ℂ) ≠ 0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr tau_pos.ne')
  rw [transform_d s v x v le,anti_formula s x v le zero,inv_mul_cancel_left₀ nz]

theorem transform_preserves (s : ContDiff ℝ ∞ g) (v x u : A) (le : 0 ≤ R)
    (vanish : ∀ r t, anti g (radial x v r t) u = 0) :
    anti (transform R g v) x u = 0 := by
  rw [transform_d s v x u le]
  simp only [vanish,mul_zero,intervalIntegral.integral_zero]

end
end ScalarDisk

end

section

open OMA.S_wp_hodge_conjecture
open MeasureTheory Set Filter Metric Function
open scoped Topology ContDiff
namespace ScalarDisk
noncomputable section

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℂ A]
  {f g : A → ℂ}

lemma anti_add (sf : ContDiff ℝ ∞ f) (sg : ContDiff ℝ ∞ g) (x v : A) :
    anti (fun y => f y + g y) x v = anti f x v + anti g x v := by
  have h := ((sf.differentiable (by simp) x).hasFDerivAt.add
    (sg.differentiable (by simp) x).hasFDerivAt).fderiv
  unfold anti
  change fderiv ℝ (fun y => f y + g y) x = _ at h
  rw [h]
  simp only [add_apply]
  ring

lemma anti_sub (sf : ContDiff ℝ ∞ f) (sg : ContDiff ℝ ∞ g) (x v : A) :
    anti (fun y => f y - g y) x v = anti f x v - anti g x v := by
  have h := ((sf.differentiable (by simp) x).hasFDerivAt.sub
    (sg.differentiable (by simp) x).hasFDerivAt).fderiv
  unfold anti
  change fderiv ℝ (fun y => f y - g y) x = _ at h
  rw [h]
  simp only [sub_apply]
  ring

end
end ScalarDisk

end

section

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


end GraphTransfer
end

end

section

open OMA.S_wp_hodge_conjecture MeasureTheory Set Filter GraphTransfer
open scoped Topology ContDiff
noncomputable section
namespace ScalarDisk

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {P : AmbientForm E 1} {A : AmbientForm E 2} {x : E}

def one (P : AmbientForm E 1) (x : E) : E →L[ℝ] ℂ :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1)).symm (P x)

theorem one_apply (P : AmbientForm E 1) (x : E) (v : Fin 1 → E) :
    P x v = one P x (v 0) := by
  have e := (ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1)).apply_symm_apply (P x)
  exact (congrArg (fun L : (E [⋀^Fin 1]→L[ℝ] ℂ) => L v) e).symm

theorem one_sm (s : ContDiff ℝ ∞ P) : ContDiff ℝ ∞ (one P) :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜:=ℝ) (E:=E) (F:=ℂ) (0 : Fin 1)).symm.toContinuousLinearEquiv.contDiff.comp s

def D (P : AmbientForm E 1) (x u v : E) :=
  fderiv ℝ (fun y => one P y v) x u

lemma curl (s : ContDiff ℝ ∞ P) (x u v : E) :
    extDeriv P x ![u,v] = D P x u v - D P x v u := by
  rw [extDeriv_apply (s.differentiable (by simp) x),Fin.sum_univ_two]
  have e (i : Fin 2) (y : E) : P y (i.removeNth ![u,v]) = one P y (i.removeNth ![u,v] 0) :=
    one_apply P _ _
  simp only [e]
  have h0 : (0 : Fin 2).removeNth ![u,v] 0 = v := by simp
  have h1 : (1 : Fin 2).removeNth ![u,v] 0 = u := by rfl
  simp [h0,h1,D,sub_eq_add_neg]

/-- Twice the antiholomorphic part of the one-form. -/
def apart (P : AmbientForm E 1) (v : E) (x : E) :=
  one P x v + Complex.I * one P x (Complex.I • v)

theorem apart_sm (s : ContDiff ℝ ∞ P) (v : E) : ContDiff ℝ ∞ (apart P v) :=
  ((one_sm s).clm_apply contDiff_const).add
    (contDiff_const.mul ((one_sm s).clm_apply contDiff_const))

lemma apart_anti (s : ContDiff ℝ ∞ P) (x v u : E) :
    anti (apart P v) x u =
      D P x u v + Complex.I * D P x (Complex.I • u) v +
      Complex.I * (D P x u (Complex.I • v) + Complex.I * D P x (Complex.I • u) (Complex.I • v)) := by
  have e (w : E) : ContDiff ℝ ∞ (fun y => one P y w) := (one_sm s).clm_apply contDiff_const
  unfold apart
  rw [anti_add (e _) (contDiff_const.mul (e _)),
    dconst _ ((e _).differentiable (by simp) x)]
  rfl

def invariant (A : AmbientForm E 2) (x : E) :=
  ∀ v : Fin 2 → E, A x (fun i => Complex.I • v i) = A x v

lemma invariant_eval (inv : invariant A x) (u v : E) :
    A x ![Complex.I • u,Complex.I • v] = A x ![u,v] := by
  have e : ![Complex.I • u,Complex.I • v] =
      (fun i => Complex.I • (![u,v] : Fin 2 → E) i) := by
    funext i
    fin_cases i <;> rfl
  rw [e,inv]

lemma invariant_cross (inv : invariant A x) (u v : E) :
    A x ![Complex.I • u,v] = - A x ![u,Complex.I • v] := by
  have h := invariant_eval inv u (Complex.I • v)
  rw [← mul_smul,← pow_two,Complex.I_sq,neg_one_smul] at h
  have m : A x ![Complex.I • u,-v] = - A x ![Complex.I • u,v] := by
    let L := (A x).curryLeft (Complex.I • u)
    let M := (ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1)).symm L
    have m (w : E) : A x ![Complex.I • u,w] = M w := by
      have e : ![Complex.I • u,w] = Fin.cons (Complex.I • u) ![w] := by
        funext i
        fin_cases i <;> rfl
      rw [e]
      exact one_apply (fun _ : E => L) x ![w]
    rw [m,m,map_neg]
  rw [m] at h
  rw [← h,neg_neg]

lemma apart_comm (s : ContDiff ℝ ∞ P) (inv : invariant (extDeriv P) x) (u v : E) :
    anti (apart P v) x u = anti (apart P u) x v := by
  have hi := invariant_eval inv u v
  have hc := invariant_cross inv u v
  rw [curl s,curl s] at hi hc
  rw [apart_anti s,apart_anti s]
  linear_combination -hi + Complex.I * hc +
    (D P x (Complex.I • u) (Complex.I • v) - D P x (Complex.I • v) (Complex.I • u)) * Complex.I_sq

end ScalarDisk
end

end

section

open OMA.S_wp_hodge_conjecture GraphTransfer MeasureTheory Set Filter Metric
open scoped Topology ContDiff
noncomputable section
namespace ScalarDisk

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {q : ℕ} {P Q : AmbientForm E q} {f : E → ℂ} {x : E}

/-- Scalar functions regarded as degree-zero forms. -/
def asZero (f : E → ℂ) : AmbientForm E 0 :=
  fun x => ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) (f x)

lemma asZero_sm (s : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (asZero f) :=
  (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E ℂ (Fin 0)).toContinuousLinearEquiv.contDiff.comp s

lemma asZero_d (f : E → ℂ) (x v : E) :
    extDeriv (asZero f) x ![v] = fderiv ℝ f x v := by
  unfold asZero
  rw [extDeriv_constOfIsEmpty]
  rfl

lemma ext_sm (s : ContDiff ℝ ∞ P) : ContDiff ℝ ∞ (extDeriv P) :=
  (ContinuousAlternatingMap.alternatizeUncurryFinCLM (n:=q) ℝ E ℂ).contDiff.comp
    (s.fderiv_right (by simp))

lemma ext_sub (sp : ContDiff ℝ ∞ P) (sq : ContDiff ℝ ∞ Q) (x : E) :
    extDeriv (P-Q) x = extDeriv P x - extDeriv Q x := by
  rw [sub_eq_add_neg,extDeriv_add (sp.differentiable (by simp) x)
    ((sq.differentiable (by simp) x).neg),← neg_one_smul ℝ Q,extDeriv_smul,neg_one_smul,sub_eq_add_neg]

end ScalarDisk
end

end

end

section

section

/-
The following complex regularity theorem is taken from my proof of
wp-hodge-conjecture.R2.H1.R2.H2.R1.H2 in the same batch.
-/

section

open Set Filter Metric
open scoped Topology BigOperators NNReal
noncomputable section
namespace ComplexLocal
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f g : E → F} {s : Set E} {x : E} {r M : ℝ}
lemma line_shift (v : E) (hv : ‖v‖ ≤ 1) {t : ℂ}
    (ht : t ∈ closedBall (0:ℂ) r) : x + t • v ∈ closedBall x r := by
  rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul]
  rw [mem_closedBall,dist_zero_right] at ht
  exact (mul_le_of_le_one_right (norm_nonneg _) hv).trans ht

lemma line_deriv (v : E) (t : ℂ)
    (h : DifferentiableAt ℂ f (x + t • v)) :
    HasDerivAt (fun z : ℂ => f (x + z • v)) (fderiv ℂ f (x + t • v) v) t := by
  have a : HasDerivAt (fun z : ℂ => x + z • v) v t := by
    simpa using (((hasDerivAt_id' t).smul_const v).const_add x)
  exact h.hasFDerivAt.comp_hasDerivAt t a

lemma cauchy_apply (pr : 0 < r)
    (df : ∀ y ∈ closedBall x r, DifferentiableAt ℂ f y)
    (bound : ∀ y ∈ closedBall x r, ‖f y‖ ≤ M)
    (v : E) (hv : ‖v‖ ≤ 1) : ‖fderiv ℂ f x v‖ ≤ M/r := by
  let g := fun t : ℂ => f (x + t • v)
  have dg (t : ℂ) (ht : t ∈ closedBall (0:ℂ) r) : DifferentiableAt ℂ g t :=
    (line_deriv v t (df _ (line_shift v hv ht))).differentiableAt
  have de : deriv g 0 = fderiv ℂ f x v := by
    have e := (line_deriv v 0 (df _ (line_shift v hv (mem_closedBall_self pr.le)))).deriv
    exact e.trans (by rw [zero_smul,add_zero])
  rw [← de]
  refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le pr ⟨?_,?_⟩ ?_
  · exact fun t ht => (dg t (ball_subset_closedBall ht)).differentiableWithinAt
  · exact fun t ht => (dg t (closure_ball_subset_closedBall ht)).continuousAt.continuousWithinAt
  · exact fun t ht => bound _ (line_shift v hv (sphere_subset_closedBall ht))

lemma cauchy_operator (pr : 0 < r) (pm : 0 ≤ M)
    (df : ∀ y ∈ closedBall x r, DifferentiableAt ℂ f y)
    (bound : ∀ y ∈ closedBall x r, ‖f y‖ ≤ M) :
    ‖fderiv ℂ f x‖ ≤ M/r :=
  ContinuousLinearMap.opNorm_le_of_unit_norm (div_nonneg pm pr.le)
    (fun v hv => cauchy_apply pr df bound v hv.le)

omit [NormedSpace ℂ E] in
lemma inner_ball {y : E} (hy : y ∈ ball x r) :
    closedBall y r ⊆ ball x (2*r) := by
  intro w hw
  rw [mem_closedBall] at hw
  rw [mem_ball] at hy ⊢
  linarith [dist_triangle w y x]

lemma cauchy_difference (pr : 0 < r) (pm : 0 ≤ M)
    (df : ∀ y ∈ ball x (2*r), DifferentiableAt ℂ f y)
    (dg : ∀ y ∈ ball x (2*r), DifferentiableAt ℂ g y)
    (bound : ∀ y ∈ ball x (2*r), dist (f y) (g y) ≤ M)
    {y : E} (hy : y ∈ ball x r) :
    dist (fderiv ℂ f y) (fderiv ℂ g y) ≤ M/r := by
  have sub := inner_ball hy
  have hm := sub (mem_closedBall_self pr.le)
  rw [dist_eq_norm,← fderiv_fun_sub (df y hm) (dg y hm)]
  apply cauchy_operator pr pm
  · exact fun z hz => (df z (sub hz)).sub (dg z (sub hz))
  · intro z hz
    rw [← dist_eq_norm]
    exact bound z (sub hz)

lemma uniform_holomorphic [CompleteSpace F] {a : ℕ → E → F}
    (pr : 0 < r) (da : ∀ n, ∀ y ∈ ball x (2*r), DifferentiableAt ℂ (a n) y)
    (lim : TendstoUniformlyOn a f atTop (ball x (2*r))) :
    DifferentiableAt ℂ f x := by
  let d := fun n => fderiv ℂ (a n)
  have cu : UniformCauchySeqOn d atTop (ball x r) := by
    apply Metric.uniformCauchySeqOn_iff.mpr
    intro ε hε
    have e : 0 < (ε/2)*r := mul_pos (half_pos hε) pr
    obtain ⟨N,hN⟩ := Metric.uniformCauchySeqOn_iff.mp lim.uniformCauchySeqOn _ e
    refine ⟨N,fun i hi j hj y hy => ?_⟩
    have h := cauchy_difference pr e.le (da i) (da j)
      (fun z hz => (hN i hi j hj z hz).le) hy
    rw [mul_div_cancel_right₀ _ pr.ne'] at h
    exact h.trans_lt (half_lt_self hε)
  choose! D hD using fun y (hy : y ∈ ball x r) =>
    cauchy_map_iff_exists_tendsto.mp (cu.cauchy_map hy)
  have dd := cu.tendstoUniformlyOn_of_tendsto hD
  have sub : ball x r ⊆ ball x (2*r) := ball_subset_ball (by linarith)
  exact (hasFDerivAt_of_tendstoUniformlyOn isOpen_ball dd
    (fun n z hz => (da n z (sub hz)).hasFDerivAt)
    (fun z hz => lim.tendsto_at (sub hz)) (mem_ball_self pr)).differentiableAt

end ComplexLocal
end

end

section

open Set Filter Metric
open scoped Topology BigOperators NNReal
noncomputable section
namespace ComplexLocal
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f g : E → F} {s : Set E} {x : E} {r M : ℝ}

lemma shift_deriv (df : DifferentiableAt ℂ f x) :
    HasFDerivAt (fun t => f (t+x)) (fderiv ℂ f x) (0:E) := by
  have d : HasFDerivAt f (fderiv ℂ f x) ((0:E)+x) := by rw [zero_add]; exact df.hasFDerivAt
  simpa only [ContinuousLinearMap.comp_id,Function.comp_def,id_eq] using d.comp 0 ((hasFDerivAt_id _).add_const x)

lemma shift_difference (pr : 0 < r)
    (df : ∀ y ∈ ball x (2*r), DifferentiableAt ℂ f y)
    {K : ℝ≥0} (lip : LipschitzOnWith K f (ball x (2*r))) {y z : E}
    (hy : y ∈ ball x r) (hz : z ∈ ball x r) :
    dist (fderiv ℂ f y) (fderiv ℂ f z) ≤ ((K:ℝ)/r) * dist y z := by
  have plus {a : E} (ha : a ∈ ball x r) {v : E} (hv : v ∈ closedBall (0:E) r) :
      v+a ∈ ball x (2*r) := by
    apply inner_ball ha
    simpa only [mem_closedBall,dist_eq_norm,add_sub_cancel_right,sub_zero] using hv
  have ny := plus hy (mem_closedBall_self pr.le)
  have nz := plus hz (mem_closedBall_self pr.le)
  rw [zero_add] at ny nz
  let h := fun v => f (v+y) - f (v+z)
  have e : fderiv ℂ h 0 = fderiv ℂ f y - fderiv ℂ f z :=
    ((shift_deriv (df y ny)).sub (shift_deriv (df z nz))).fderiv
  rw [dist_eq_norm (fderiv ℂ f y),← e,div_mul_eq_mul_div]
  refine cauchy_operator pr (by positivity) ?_ ?_
  · intro v hv
    exact ((df _ (plus hy hv)).comp v (differentiableAt_id.add_const y)).sub
      ((df _ (plus hz hv)).comp v (differentiableAt_id.add_const z))
  · intro v hv
    have p := lip.dist_le_mul _ (plus hy hv) _ (plus hz hv)
    rw [dist_eq_norm (v+y),add_sub_add_left_eq_sub,← dist_eq_norm,dist_eq_norm (f _)] at p
    exact p

lemma on_small_ball (hs : s ∈ 𝓝 x) (df : ∀ z ∈ s, DifferentiableAt ℂ f z) :
    ∃ r > (0:ℝ), ball x r ⊆ s ∧
      ∃ K : ℝ≥0, LipschitzOnWith K (fderiv ℂ f) (ball x r) := by
  have cx := (df x (mem_of_mem_nhds hs)).continuousAt
  let M := ‖f x‖ + 1
  have pm : 0 < M := by unfold M; positivity
  have near : ∀ᶠ y in 𝓝 x, ‖f y‖ < M := cx.norm.eventually
    (gt_mem_nhds (show ‖f x‖ < M by unfold M; linarith))
  obtain ⟨a,pa,g⟩ := Metric.mem_nhds_iff.mp (inter_mem hs near)
  let r := a/4
  have pr : 0 < r := by unfold r; positivity
  have big : ball x (2*(2*r)) ⊆ ball x a := ball_subset_ball (by unfold r; linarith)
  have med : ball x (2*r) ⊆ ball x a := ball_subset_ball (by unfold r; linarith)
  have d : ∀ z ∈ ball x (2*r), DifferentiableAt ℂ f z := fun z hz => df z (g (med hz)).1
  let K : ℝ≥0 := ⟨M/(2*r),by positivity⟩
  have lip : LipschitzOnWith K f (ball x (2*r)) := by
    refine (convex_ball x _).lipschitzOnWith_of_nnnorm_fderiv_le d ?_
    intro y hy
    have b := (inner_ball hy).trans big
    change ‖fderiv ℂ f y‖ ≤ M/(2*r)
    exact cauchy_operator (by positivity) pm.le (fun z hz => df z (g (b hz)).1)
      (fun z hz => (g (b hz)).2.le)
  refine ⟨r,pr,fun _ h => (g (ball_subset_ball (show r ≤ a by unfold r; linarith) h)).1,
    ⟨(K:ℝ)/r,by positivity⟩,?_⟩
  exact LipschitzOnWith.of_dist_le_mul fun _ h _ i => shift_difference pr d lip h i

end ComplexLocal
end

end

section

open Set Filter Metric
open scoped Topology BigOperators NNReal
noncomputable section
namespace ComplexLocal
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f g : E → F} {s : Set E} {x : E} {r M : ℝ}

lemma step_error (df : ∀ y ∈ ball x r, DifferentiableAt ℂ f y)
    {K : ℝ≥0} (lip : LipschitzOnWith K (fderiv ℂ f) (ball x r))
    (y : E) (hy : y ∈ ball x r) (v : E) (t : ℂ)
    (ht : t ≠ 0) (hz : y + t • v ∈ ball x r) :
    dist (fderiv ℂ f y v) (t⁻¹ • (f (y + t • v)-f y)) ≤ (K:ℝ)*‖v‖^2*‖t‖ := by
  let z := y+t • v
  have sub : segment ℝ y z ⊆ ball x r := (convex_ball _ _).segment_subset hy hz
  have rem : ‖f z-f y-fderiv ℂ f y (z-y)‖ ≤ (K:ℝ)*‖z-y‖*‖z-y‖ := by
    refine (convex_segment y z).norm_image_sub_le_of_norm_fderiv_le'
      (fun u h => df u (sub h)) ?_ (left_mem_segment ℝ y z) (right_mem_segment ℝ y z)
    intro u h
    have b := lip.dist_le_mul u (sub h) y hy
    rw [dist_eq_norm,dist_eq_norm] at b
    apply b.trans
    apply mul_le_mul_of_nonneg_left _ K.coe_nonneg
    have hs : segment ℝ y z ⊆ closedBall y ‖z-y‖ :=
      (convex_closedBall y _).segment_subset (mem_closedBall_self (norm_nonneg _))
        (by rw [mem_closedBall,dist_eq_norm])
    simpa only [mem_closedBall,dist_eq_norm] using hs h
  have ne : ‖t‖ ≠ 0 := norm_ne_zero_iff.mpr ht
  have e : z - y = t • v := add_sub_cancel_left _ _
  rw [dist_comm,dist_eq_norm]
  change ‖t⁻¹ • (f z-f y)-fderiv ℂ f y v‖ ≤ _
  rw [show t⁻¹ • (f z-f y)-fderiv ℂ f y v =
      t⁻¹ • (f z-f y-fderiv ℂ f y (z-y)) by rw [e,map_smul,smul_sub _ (f z-f y),inv_smul_smul₀ ht],
      norm_smul,norm_inv]
  refine (mul_le_mul_of_nonneg_left rem (by positivity : 0 ≤ ‖t‖⁻¹)).trans ?_
  rw [e,norm_smul]
  exact le_of_eq (by field_simp)

lemma partial_uniform (pr : 0 < r) (df : ∀ y ∈ ball x (2*r), DifferentiableAt ℂ f y)
    {K : ℝ≥0} (lip : LipschitzOnWith K (fderiv ℂ f) (ball x (2*r))) (v : E)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ g : E → F, (∀ y ∈ ball x r, DifferentiableAt ℂ g y) ∧
      ∀ y ∈ ball x r, dist (fderiv ℂ f y v) (g y) < ε := by
  obtain ⟨a,pa,ha⟩ := exists_pos_mul_lt (lt_min hε pr) ((K:ℝ)*‖v‖^2+‖v‖)
  rw [add_mul,lt_min_iff] at ha
  let t := (a:ℂ)
  have ne : t ≠ 0 := by unfold t; exact_mod_cast pa.ne'
  have st (y : E) (hy : y ∈ ball x r) : y+t • v ∈ ball x (2*r) := by
    apply inner_ball hy
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,
      show ‖t‖ = a by simp [t,abs_of_pos pa]]
    linarith [show 0 ≤ (K:ℝ)*‖v‖^2*a by positivity]
  have sub : ball x r ⊆ ball x (2*r) := ball_subset_ball (by linarith)
  refine ⟨fun y => t⁻¹ • (f (y+t • v)-f y),?_,?_⟩
  · intro y hy
    exact (((df _ (st _ hy)).comp y (differentiableAt_id.add_const _)).sub
      (df y (sub hy))).const_smul _
  · intro y hy
    apply (step_error df lip y (sub hy) v t ne (st y hy)).trans_lt
    rw [show ‖t‖ = a by simp [t,abs_of_pos pa]]
    linarith [show 0 ≤ ‖v‖*a by positivity]

lemma partial_holomorphic [CompleteSpace F] (hs : s ∈ 𝓝 x)
    (df : ∀ y ∈ s, DifferentiableAt ℂ f y) (v : E) :
    DifferentiableAt ℂ (fun y => fderiv ℂ f y v) x := by
  obtain ⟨b,pb,bsub,K,lip⟩ := on_small_ball hs df
  let r := b/4
  have pr : 0 < r := by unfold r; positivity
  have e : 2*(2*r)=b := by unfold r; ring
  rw [← e] at bsub lip
  obtain ⟨ε,_,pos,lim⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  choose a da ba using fun n => partial_uniform (by positivity : 0 < 2*r)
    (fun y hy => df y (bsub hy)) lip v (ε n) (pos n)
  refine uniform_holomorphic pr da (Metric.tendstoUniformlyOn_iff.mpr ?_)
  intro δ hδ
  exact (lim.eventually (gt_mem_nhds hδ)).mono fun n hn y hy => (ba n y hy).trans hn

end ComplexLocal
end

end

section

open scoped ContDiff
open Set Filter Metric
open scoped Topology BigOperators NNReal
noncomputable section
namespace ComplexLocal
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f g : E → F} {s : Set E} {x : E} {r M : ℝ}

variable [FiniteDimensional ℂ E] [CompleteSpace F]

lemma fderiv_holomorphic (hs : IsOpen s) (df : DifferentiableOn ℂ f s) :
    DifferentiableOn ℂ (fderiv ℂ f) s := by
  let b := Module.finBasis ℂ E
  let mk := fun i => ContinuousLinearMap.smulRightL ℂ E F (b.coord i).toContinuousLinearMap
  have eq : fderiv ℂ f = fun y => ∑ i, mk i (fderiv ℂ f y (b i)) := by
    funext y
    ext v
    rw [sum_apply]
    change fderiv ℂ f y v = ∑ i, b.repr v i • fderiv ℂ f y (b i)
    simpa only [map_sum, map_smul] using congrArg (fderiv ℂ f y) (b.sum_repr v).symm
  rw [eq]
  intro x hx
  apply DifferentiableAt.differentiableWithinAt
  apply DifferentiableAt.fun_sum
  intro i _
  exact (mk i).differentiableAt.comp x (partial_holomorphic (hs.mem_nhds hx)
    (fun y hy => (df y hy).differentiableAt (hs.mem_nhds hy)) (b i))

theorem smooth (hs : IsOpen s) (df : DifferentiableOn ℂ f s) :
    ContDiffOn ℂ ∞ f s := by
  apply contDiffOn_infty.mpr
  intro n
  induction n generalizing F with
  | zero => rw [Nat.cast_zero]; exact contDiffOn_zero.mpr df.continuousOn
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen hs]
    exact ⟨df, by simp, ih (fderiv_holomorphic hs df)⟩

end ComplexLocal
end

end

end

section

open Set Filter Function
open scoped ContDiff Topology
open OMA.S_wp_hodge_conjecture
namespace LocalPotential
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {X : Set E} {x : E} {n d j : ℕ}

/- Smooth extension of any germ given by an open set of smooth points. -/
omit [FiniteDimensional ℝ F] in
lemma smooth_germ {p : E → F} (h : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ p y) :
    ∃ P : E → F, ContDiff ℝ ∞ P ∧ P =ᶠ[𝓝 x] p := by
  obtain ⟨f,sf,_,df,_,fx⟩ := exists_contDiff_tsupport_subset (n:=⊤)
    (show {y | ContDiffAt ℝ ∞ p y} ∈ 𝓝 x from h)
  let b : ContDiffBump (1:ℝ) := ⟨1/4,1/2,by norm_num,by norm_num⟩
  have bz : b 0 = 0 := b.zero_of_le_dist (by norm_num [Real.dist_eq,b])
  let P (y : E) := b (f y) • p y
  refine ⟨P,contDiff_iff_contDiffAt.mpr ?_,?_⟩
  · intro y
    by_cases hy : y ∈ tsupport f
    · exact (b.contDiff.contDiffAt.comp y df.contDiffAt).smul (sf hy)
    · apply (contDiffAt_const (c:=(0:F))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hz
      change f z = 0 at hz
      simp [P,hz,bz]
  · have hb : ∀ᶠ y in 𝓝 x, f y ∈ Metric.closedBall 1 b.rIn :=
      df.continuous.continuousAt.preimage_mem_nhds (by rw [fx]; exact Metric.closedBall_mem_nhds _ b.rIn_pos)
    filter_upwards [hb] with y hy
    simp [P,b.one_of_mem_closedBall hy]

/-- A smooth ambient extension of the inverse of an embedded parametrization. -/
lemma inverse_germ {U : Set F} {V : Set E} {p : F → E} {q : E → F} {u : F}
    (op : IsOpen U) (sm : ∀ v ∈ U, ContDiffAt ℝ ∞ p v) (hu : u ∈ U)
    (ov : IsOpen V) (img : p '' U = X ∩ V)
    (cq : ContinuousOn q (X ∩ V)) (left : ∀ v ∈ U, q (p v) = v)
    (reg : Injective (fderiv ℝ p u)) :
    ∃ Q : E → F, ContDiff ℝ ∞ Q ∧ ∀ᶠ y in 𝓝 (p u), y ∈ X → Q y = q y := by
  let : CompleteSpace F := FiniteDimensional.complete ℝ F
  let P := fderiv ℝ p u
  obtain ⟨l,hl⟩ := P.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr reg)
  let L : E →L[ℝ] F := l.toContinuousLinearMap
  let f := L ∘ p
  have smooth (v) (hv : v ∈ U) : ContDiffAt ℝ ∞ f v :=
    L.contDiff.contDiffAt.comp v (sm v hv)
  have d : HasFDerivAt f ((ContinuousLinearEquiv.refl ℝ F) : F →L[ℝ] F) u := by
    have eq : L.comp P = (ContinuousLinearEquiv.refl ℝ F : F →L[ℝ] F) := by
      ext x
      exact DFunLike.congr_fun hl x
    rw [← eq]
    exact L.hasFDerivAt.comp u ((sm _ hu).differentiableAt (by simp)).hasFDerivAt
  let e := (smooth _ hu).toOpenPartialHomeomorph f d (by simp)
  have src : u ∈ e.source := (smooth _ hu).mem_toOpenPartialHomeomorph_source d (by simp)
  have tgt : L (p u) ∈ e.target := e.map_source src
  have inv : ∀ᶠ v in 𝓝 u, (fderiv ℝ f v).IsInvertible := by
    exact ((smooth _ hu).continuousAt_fderiv (by simp)).preimage_mem_nhds
      (ContinuousLinearEquiv.isOpen.mem_nhds ⟨ContinuousLinearEquiv.refl ℝ F,d.fderiv.symm⟩)
  have te : Tendsto (e.symm ∘ L) (𝓝 (p u)) (𝓝 u) := by
    have z : e.symm (L (p u)) = u := e.left_inv src
    conv_rhs => rw [← z]
    exact (e.symm.continuousAt tgt).tendsto.comp L.continuous.continuousAt
  have hu' : p u ∈ X ∩ V := img ▸ mem_image_of_mem p hu
  have within : ∀ᶠ y in 𝓝 (p u), y ∈ X ∩ V → q y ∈ e.source := by
    rw [← eventually_nhdsWithin_iff]
    exact (cq (p u) hu').preimage_mem_nhdsWithin
      (e.open_source.mem_nhds (by rwa [left _ hu]))
  have aux : ∀ᶠ y in 𝓝 (p u), ContDiffAt ℝ ∞ (e.symm ∘ L) y ∧ (y ∈ X → e.symm (L y) = q y) := by
    filter_upwards [te.eventually (inter_mem (op.mem_nhds hu) inv), within,
      L.continuous.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds tgt),
      ov.mem_nhds hu'.2] with y hy wy ty vy
    have hv : e.symm (L y) ∈ U := hy.1
    obtain ⟨A,hA⟩ : (fderiv ℝ f (e.symm (L y))).IsInvertible := hy.2
    have di : HasFDerivAt f (A : F →L[ℝ] F) (e.symm (L y)) := by
      rw [hA]
      exact ((smooth _ hv).differentiableAt (by simp)).hasFDerivAt
    have de : ContDiffAt ℝ ∞ e.symm (L y) := e.contDiffAt_symm ty di (smooth _ hv)
    refine ⟨de.comp y L.contDiff.contDiffAt,?_⟩
    · intro xy
      have h := wy ⟨xy,vy⟩
      obtain ⟨v,hv',rfl⟩ := (show y ∈ p '' U by rw [img];exact ⟨xy,vy⟩)
      rw [left _ hv'] at h
      rw [left _ hv']
      exact e.left_inv h
  obtain ⟨Q,sQ,eq⟩ := smooth_germ (aux.mono fun _ h => h.1)
  refine ⟨Q,sQ,?_⟩
  filter_upwards [aux,eq] with y hy ey hx
  exact ey.trans (hy.2 hx)

end
end LocalPotential

end

section

open Set Filter Function
open scoped ContDiff Topology
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R1_H2_R1_H2_R1
namespace LocalPotential
noncomputable section

variable {n d : ℕ} {X : Set (HSpace n)}
  {U : Set (HChartSpace d)} {g : HChartSpace d → (Fin (n+1) → ℂ)}

def plot (g : HChartSpace d → (Fin (n+1) → ℂ)) (x : HChartSpace d) := projPt (g x)

lemma plot_smooth (h : HolLiftInto X U g) (x) (hx : x ∈ U) :
    ContDiffAt ℝ ∞ (plot g) x := by
  have glass : ContDiffAt ℝ ∞ g x :=
    ((ComplexLocal.smooth h.1 h.2.1).contDiffAt (h.1.mem_nhds hx)).restrict_scalars ℝ
  have coord := contDiffAt_pi.mp glass
  have bar (i : Fin (n+1)) : ContDiffAt ℝ ∞ (fun v => star (g v i)) x :=
    Complex.conjCLE.contDiff.contDiffAt.comp x (coord i)
  apply contDiffAt_pi.mpr
  intro ij
  simp only [plot,projPt, div_eq_mul_inv]
  exact ((coord ij.1).mul (bar ij.2)).mul ((ContDiffAt.sum (𝕜:=ℝ) (s:=Finset.univ)
    (f:=fun i u => g u i * star (g u i)) (fun i _ => (coord i).mul (bar i))).inv
    (normSum_ne_zero' (h.2.2 x hx).1))

/-- Smooth global functions in both directions, inverse on the local patch.
The forward function agrees there with a holomorphic homogeneous lift. -/
structure Chart (X : Set (HSpace n)) (d : ℕ) where
  U : Set (HChartSpace d)
  V : Set (HSpace n)
  g : HChartSpace d → (Fin (n+1) → ℂ)
  P : HChartSpace d → HSpace n
  Q : HSpace n → HChartSpace d
  sm : ContDiff ℝ ∞ P
  sq : ContDiff ℝ ∞ Q
  hol : HolLiftInto X U g
  op : IsOpen V
  rep : ∀ u ∈ U, P u = plot g u
  into : ∀ u ∈ U, P u ∈ V
  left : ∀ u ∈ U, Q (P u) = u
  right : ∀ y ∈ X ∩ V, Q y ∈ U ∧ P (Q y) = y
  reg : ∀ u ∈ U, Injective (fderiv ℝ (plot g) u)

theorem charts (hx : SmoothProj n d X) (x : HSpace n) (mx : x ∈ X) :
    ∃ C : Chart X d, x ∈ C.V := by
  obtain ⟨U,V,g,q,h,ov,xv,img,cq,left,reg⟩ := hx.2.2 x mx
  change plot g '' U = X ∩ V at img
  obtain ⟨u,hu,ex⟩ := (show x ∈ plot g '' U by rw [img]; exact ⟨mx,xv⟩)
  have qx : q x = u := ex ▸ (show q (plot g u) = u from left _ hu)
  have sp : ∀ᶠ y in 𝓝 u, ContDiffAt ℝ ∞ (plot g) y := by
    filter_upwards [h.1.mem_nhds hu] with y hy
    exact plot_smooth h y hy
  obtain ⟨P,sP,eP⟩ := smooth_germ sp
  obtain ⟨Q,sQ,eQ⟩ := inverse_germ (p:=plot g) h.1 (plot_smooth h) hu ov img cq left (reg _ hu)
  rw [ex] at eQ
  obtain ⟨D,dsub,dop,ud⟩ := _root_.mem_nhds_iff.mp (inter_mem (h.1.mem_nhds hu) eP)
  have qx' : Q x = u := (eQ.self_of_nhds mx).trans qx
  have pre : ∀ᶠ y in 𝓝 x, Q y ∈ D :=
    sQ.continuous.continuousAt.preimage_mem_nhds (dop.mem_nhds (by rwa [qx']))
  obtain ⟨B,bsub,bop,xb⟩ := _root_.mem_nhds_iff.mp
    (inter_mem (ov.mem_nhds xv) (inter_mem eQ pre))
  let W := D ∩ P ⁻¹' B
  have sub : W ⊆ U := fun _ hw => (dsub hw.1).1
  have rep : ∀ v ∈ W, P v = plot g v := fun _ hw => (dsub hw.1).2
  have hw : HolLiftInto X W g := ⟨dop.inter (bop.preimage sP.continuous),h.2.1.mono sub,
    fun _ e => h.2.2 _ (sub e)⟩
  refine ⟨⟨W,B,g,P,Q,sP,sQ,hw,bop,rep,fun _ e => e.2,?_,?_,fun _ e => reg _ (sub e)⟩,xb⟩
  · intro v hv
    have pv : P v ∈ X := (rep v hv).symm ▸ (h.2.2 _ (sub hv)).2
    rw [(bsub hv.2).2.1 pv,rep _ hv]
    exact left _ (sub hv)
  · rintro y ⟨my,by'⟩
    have m : y ∈ X ∩ V := ⟨my,(bsub by').1⟩
    have eq : plot g (q y) = y := by
      rw [← img] at m
      obtain ⟨v,hv,rfl⟩ := m
      rw [show q (plot g v) = v from left _ hv]
    have hD : Q y ∈ D := (bsub by').2.2
    have right : P (Q y) = y := by
      calc
        _ = plot g (Q y) := (dsub hD).2
        _ = y := by rw [(bsub by').2.1 my,eq]
    exact ⟨⟨hD,show P (Q y) ∈ B by rwa [right]⟩,right⟩

end
end LocalPotential

end

section

open OMA.S_wp_hodge_conjecture Set Filter Metric
open scoped Topology BigOperators
noncomputable section
namespace ComplexDirection

open OMA.R_wp_hodge_conjecture_R1_H2_R1_H2_R1

variable {n d : ℕ} {i : Fin (n+1)} {z w : Fin (n+1) → ℂ}

def normalized (i : Fin (n+1)) (v : Fin (n+1) → ℂ) := (v i)⁻¹ • v

lemma normalize_nonzero (hi : z i ≠ 0) : normalized i z ≠ 0 :=
  smul_ne_zero (inv_ne_zero hi) (fun e => hi (congrFun e i))

lemma normalized_proj (hi : z i ≠ 0) : projPt (normalized i z) = projPt z :=
  projPt_smul z (inv_ne_zero hi)

lemma diagonal_ne (hi : z i ≠ 0) : projPt z (i,i) ≠ 0 :=
  div_ne_zero (mul_ne_zero hi (star_ne_zero.mpr hi))
    (normSum_ne_zero' (fun e => hi (congrFun e i)))

lemma same_coord (hi : z i ≠ 0) (e : projPt z = projPt w) : w i ≠ 0 := by
  intro h
  have u := diagonal_ne hi
  rw [e] at u
  exact u (by simp [projPt,h])

lemma normalized_val (hi : z i ≠ 0) (j : Fin (n+1)) :
    normalized i z j = projPt z (j,i) / projPt z (i,i) := by
  have n := normSum_ne_zero' (show z ≠ 0 from fun e => hi (congrFun e i))
  have h := star_ne_zero.mpr hi
  simp only [normalized,Pi.smul_apply,smul_eq_mul,projPt]
  field_simp

lemma normalized_eq (hi : z i ≠ 0) (e : projPt z = projPt w) :
    normalized i z = normalized i w := by
  funext j
  rw [normalized_val hi, normalized_val (same_coord hi e),e]

lemma proj_diff (nz : z ≠ 0) : DifferentiableAt ℝ projPt z := by
  have coord (i : Fin (n+1)) : DifferentiableAt ℝ (fun y : Fin (n+1) → ℂ => y i) z :=
    differentiableAt_pi.mp (differentiableAt_id (𝕜:=ℝ) (x:=z)) i
  have bar (i : Fin (n+1)) : DifferentiableAt ℝ (fun y : Fin (n+1) → ℂ => star (y i)) z :=
    Complex.conjCLE.differentiableAt.comp z (coord i)
  apply differentiableAt_pi.mpr
  intro ij
  simp only [projPt,div_eq_mul_inv]
  exact ((coord ij.1).mul (bar ij.2)).mul ((DifferentiableAt.fun_sum (𝕜:=ℝ)
    (u:=Finset.univ) (A:=fun i (y : Fin (n+1) → ℂ) => y i * star (y i))
    (fun i _ => (coord i).mul (bar i))).inv (normSum_ne_zero' nz))

variable {g : HChartSpace d → Fin (n+1) → ℂ} {p : HChartSpace d}

lemma norm_diff (dg : DifferentiableAt ℂ g p) (hi : g p i ≠ 0) :
    DifferentiableAt ℂ (normalized i ∘ g) p :=
  ((differentiableAt_pi.mp dg i).inv hi).smul dg

lemma norm_immersion (dg : DifferentiableAt ℂ g p) (hi : g p i ≠ 0)
    (inj : Function.Injective (fderiv ℝ (projPt ∘ g) p)) :
    Function.Injective (fderiv ℂ (normalized i ∘ g) p) := by
  have df := norm_diff dg hi
  have near : projPt ∘ g =ᶠ[𝓝 p] projPt ∘ (normalized i ∘ g) := by
    filter_upwards [(differentiableAt_pi.mp dg i).continuousAt.eventually_ne hi] with y hy
    exact (normalized_proj hy).symm
  have eq := (((proj_diff (normalize_nonzero hi)).hasFDerivAt.comp p
    (df.hasFDerivAt.restrictScalars ℝ)).congr_of_eventuallyEq near).fderiv
  rw [eq] at inj
  intro x y h
  exact inj (congrArg (fderiv ℝ projPt (normalized i (g p))) h)

lemma diff_lift {D : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    {A : HChartSpace d → Fin (n+1) → ℂ} {B : D → Fin (n+1) → ℂ}
    {f : D → HChartSpace d} {x : D} (cf : ContinuousAt f x)
    (da : DifferentiableAt ℂ A (f x)) (db : DifferentiableAt ℂ B x)
    (inj : Function.Injective (fderiv ℂ A (f x))) (eq : A ∘ f =ᶠ[𝓝 x] B) :
    DifferentiableAt ℂ f x := by
  let L := fderiv ℂ A (f x)
  obtain ⟨s,e⟩ := L.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  have l : Function.LeftInverse s.toContinuousLinearMap L := fun u =>
    congrArg (fun T : HChartSpace d →ₗ[ℂ] HChartSpace d => T u) e
  exact (HasFDerivAt.of_comp_of_leftInverse cf da.hasFDerivAt db.hasFDerivAt eq l).differentiableAt

end ComplexDirection
end

open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R1_H2_R1_H2_R1
open LocalPotential Set Filter Function
open scoped Topology ContDiff Manifold
noncomputable section
namespace ComplexDirection
variable {n d : ℕ} {X : Set (HSpace n)} {V : Set (HChartSpace d)}
  {g : HChartSpace d → (Fin (n+1) → ℂ)} {x : HChartSpace d}

/-- The coordinate change from any holomorphic plot to a chart has
complex-linear differential, even when the plot has deficient rank. -/
theorem transition (C : Chart X d) (h : HolLiftInto X V g) (hx : x ∈ V)
    (hit : plot g x ∈ C.V) : DifferentiableAt ℂ (C.Q ∘ plot g) x := by
  have cp := (plot_smooth h _ hx).continuousAt
  have ct := C.sq.continuous.continuousAt.comp (x:=x) cp
  have ev : ∀ᶠ u in 𝓝 x, u ∈ V ∧ plot g u ∈ X ∩ C.V := by
    filter_upwards [h.1.mem_nhds hx,cp.preimage_mem_nhds (C.op.mem_nhds hit)] with u hu hv
    exact ⟨hu,(h.2.2 _ hu).2,hv⟩
  have eq : ∀ᶠ u in 𝓝 x, projPt (g u) = projPt (C.g ((C.Q ∘ plot g) u)) := by
    filter_upwards [ev] with u hu
    obtain ⟨m,k⟩ := C.right _ hu.2
    change plot g u = plot C.g (C.Q (plot g u))
    rw [← C.rep _ m,k]
  have m := (C.right _ ev.self_of_nhds.2).1
  have dg := (h.2.1 x hx).differentiableAt (h.1.mem_nhds hx)
  have dh := (C.hol.2.1 _ m).differentiableAt (C.hol.1.mem_nhds m)
  obtain ⟨i,hi⟩ : ∃ i, g x i ≠ 0 := by
    by_contra! z
    exact (h.2.2 _ hx).1 (funext z)
  have hj := same_coord hi eq.self_of_nhds
  refine diff_lift ct (norm_diff dh hj) (norm_diff dg hi) (norm_immersion dh hj (C.reg _ m)) ?_
  filter_upwards [eq,(differentiableAt_pi.mp dg i).continuousAt.eventually_ne hi] with u e a
  exact (normalized_eq a e).symm

def rotation (C : Chart X d) (y : HSpace n) : HSpace n →L[ℝ] HSpace n :=
  (fderiv ℝ C.P (C.Q y)).comp (Complex.I • fderiv ℝ C.Q y)

theorem rotation_sm (C : Chart X d) : ContDiff ℝ ∞ (rotation C) :=
  by
    have dq : ContDiff ℝ ∞ (fderiv ℝ C.Q) := C.sq.fderiv_right (by simp)
    have dp : ContDiff ℝ ∞ (fderiv ℝ C.P) := C.sm.fderiv_right (by simp)
    exact (dp.comp C.sq).clm_comp ((contDiff_const (c:=Complex.I)).smul dq)

theorem rotates (C : Chart X d) (h : HolLiftInto X V g) (hx : x ∈ V)
    (hit : plot g x ∈ C.V) (u : HChartSpace d) :
    rotation C (plot g x) (fderiv ℝ (plot g) x u) =
      fderiv ℝ (plot g) x (Complex.I • u) := by
  let f := C.Q ∘ plot g
  have df : DifferentiableAt ℂ f x := transition C h hx hit
  have dp := (plot_smooth h x hx).differentiableAt (by simp)
  have germ : C.P ∘ f =ᶠ[𝓝 x] plot g := by
    filter_upwards [h.1.mem_nhds hx,dp.continuousAt.preimage_mem_nhds (C.op.mem_nhds hit)] with y hy a
    exact (C.right _ ⟨(h.2.2 _ hy).2,a⟩).2
  have ch := (df.hasFDerivAt.restrictScalars ℝ).fderiv
  have p : fderiv ℝ (plot g) x =
      (fderiv ℝ C.P (f x)).comp ((fderiv ℂ f x).restrictScalars ℝ) :=
    ((C.sm.differentiable (by simp) (f x)).hasFDerivAt.comp x
      (df.hasFDerivAt.restrictScalars ℝ)).congr_of_eventuallyEq germ.symm |>.fderiv
  have q : fderiv ℝ C.Q (plot g x) (fderiv ℝ (plot g) x u) = fderiv ℂ f x u := by
    have q0 := fderiv_comp x (C.sq.differentiable (by simp) (plot g x)) dp
    exact DFunLike.congr_fun (q0.symm.trans ch) u
  unfold rotation
  rw [ContinuousLinearMap.comp_apply,smul_apply,q]
  conv_rhs => rw [p,ContinuousLinearMap.comp_apply]
  change _ = fderiv ℝ C.P (f x) (fderiv ℂ f x (Complex.I • u))
  rw [(fderiv ℂ f x).map_smul]
  rfl

end ComplexDirection
end

end

section

open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R1_H2_R1_H2_R1
open LocalPotential Set Filter Function
open scoped Topology ContDiff Manifold
noncomputable section
namespace ComplexDirection
variable {n d : ℕ} {X : Set (HSpace n)} {V : Set (HChartSpace d)}
  {g : HChartSpace d → (Fin (n+1) → ℂ)} {x : HChartSpace d}

/-- A smooth ambient operator inducing complex multiplication by i on all plots. -/
def acts (X : Set (HSpace n)) (d : ℕ) (J : HSpace n → HSpace n →L[ℝ] HSpace n) : Prop :=
  ∀ (V : Set (HChartSpace d)) g, HolLiftInto X V g → ∀ x ∈ V, ∀ v,
    J (plot g x) (fderiv ℝ (plot g) x v) = fderiv ℝ (plot g) x (Complex.I • v)

theorem direction (hx : SmoothProj n d X) :
    ∃ J : HSpace n → HSpace n →L[ℝ] HSpace n, ContDiff ℝ ∞ J ∧ acts X d J := by
  let A := HSpace n
  let F := A →L[ℝ] A
  let t := fun y : A => {L : F |
    ∀ (V : Set (HChartSpace d)) g, HolLiftInto X V g → ∀ x ∈ V, plot g x = y →
      ∀ v, L (fderiv ℝ (plot g) x v) = fderiv ℝ (plot g) x (Complex.I • v)}
  have cv : ∀ y, Convex ℝ (t y) := by
    intro y
    intro L a M b r s _ _ e V g h x m q v
    simp only [add_apply,smul_apply,a V g h x m q v,b V g h x m q v,← add_smul,e,one_smul]
  have loc : ∀ x : A, ∃ U ∈ 𝓝 x, ∃ J : A → F,
      ContMDiffOn 𝓘(ℝ,A) 𝓘(ℝ,F) ∞ J U ∧ ∀ y ∈ U, J y ∈ t y := by
    intro x
    by_cases mem : x ∈ X
    · obtain ⟨C,a⟩ := charts hx _ mem
      refine ⟨C.V,C.op.mem_nhds a,rotation C,(rotation_sm C).contDiffOn.contMDiffOn,?_⟩
      rintro _ y V g h p m rfl v
      exact rotates C h m y v
    · exact ⟨Xᶜ,(projective_compact hx.1).isClosed.isOpen_compl.mem_nhds mem,
        fun _ => 0,contMDiffOn_const,fun y hy V g h x m e _ => (hy (e ▸ (h.2.2 x m).2)).elim⟩
  obtain ⟨J,dJ⟩ := exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ,A) cv loc
  exact ⟨J,J.contMDiff.contDiff,fun V g h x m v => dJ _ V g h x m rfl v⟩
end ComplexDirection
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function GraphTransfer
open scoped Topology ContDiff BigOperators
namespace ComplexDirection
noncomputable section
variable {A E : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Two (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E [⋀^Fin 2]→L[ℝ] ℂ

def pull (U : E →L[ℝ] E) : Two E →L[ℂ] Two E where
  toFun b := b.compContinuousLinearMap U
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (ContinuousAlternatingMap.compContinuousLinearMapCLM (ι:=Fin 2) (F:=ℂ) U).continuous

def extreme (c : ℂ) (U : E →L[ℝ] E) : Two E →L[ℂ] Two E :=
  (4:ℂ)⁻¹ • (ContinuousLinearMap.id ℂ (Two E) +
    c • (pull (ContinuousLinearMap.id ℝ E + U) - ContinuousLinearMap.id ℂ (Two E) - pull U)
    + (c * c) • pull U)

lemma add_pair (b : Two E) (a₁ a₂ b₁ b₂ : E) :
    b ![a₁+a₂,b₁+b₂] =
      b ![a₁,b₁] + b ![a₁,b₂] + b ![a₂,b₁] + b ![a₂,b₂] := by
  let m := (ContinuousAlternatingMap.ofSubsingletonLIE
    (𝕜:=ℝ) (E:=E) (F:=ℂ) (0 : Fin 1)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let f := m.comp b.curryLeft
  have e (u v : E) : b ![u,v] = f u v := by
    change b ![u,v] = b (Fin.cons u (fun _ => v))
    congr 1
    funext i
    fin_cases i <;> rfl
  simp only [e,map_add,add_apply]
  abel

lemma eval_extreme (c : ℂ) (U : E →L[ℝ] E) (b : Two E) (v w : E) :
    extreme c U b ![v,w] = (4:ℂ)⁻¹ *
      (b ![v,w] + c * b ![U v,w] + c * (b ![v,U w] + c * b ![U v,U w])) := by
  have e (L : E →L[ℝ] E) : pull L b ![v,w] = b ![L v,L w] := by
    change b (L ∘ ![v,w]) = _
    congr 1
    funext i
    fin_cases i <;> rfl
  simp only [extreme,add_apply,sub_apply,smul_apply,ContinuousLinearMap.id_apply,
    ContinuousAlternatingMap.add_apply,ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.sub_apply,smul_eq_mul,e,add_pair]
  ring

lemma finite_two [FiniteDimensional ℝ E] : FiniteDimensional ℝ (Two E) := by
  let N := Fin (Module.finrank ℝ E)
  let b : Module.Basis N ℝ E := Module.finBasis ℝ E
  let L : Two E →ₗ[ℝ] ((Fin 2 → N) → ℂ) :=
    LinearMap.pi (fun v => (ContinuousAlternatingMap.apply ℝ E ℂ (fun i => b (v i))).toLinearMap)
  have inj : Injective L := by
    intro u v he
    apply ContinuousAlternatingMap.toAlternatingMap_injective
    apply b.ext_alternating
    intro w _
    exact congrFun he w
  exact FiniteDimensional.of_injective L inj

lemma from_columns {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℝ F] {g : A → F →L[ℂ] F}
    (h : ∀ w, ContDiff ℝ ∞ (fun y => g y w)) : ContDiff ℝ ∞ g := by
  let N := Fin (Module.finrank ℝ F)
  let b : Module.Basis N ℝ F := Module.finBasis ℝ F
  let L : (F →L[ℂ] F) →ₗ[ℝ] (N → F) :=
    LinearMap.pi fun i => ((ContinuousLinearMap.apply ℂ F (b i)).restrictScalars ℝ).toLinearMap
  have inj : Injective L := by
    intro f r e
    have m : (f.restrictScalars ℝ).toLinearMap = (r.restrictScalars ℝ).toLinearMap :=
      b.ext (fun i => congrFun e i)
    exact ContinuousLinearMap.ext (fun w => DFunLike.congr_fun m w)
  obtain ⟨M,m⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  have d : ContDiff ℝ ∞ (fun y => L (g y)) := contDiff_pi.mpr fun i => h (b i)
  have e : g = M.toContinuousLinearMap ∘ (fun y => L (g y)) := by
    funext x
    exact (DFunLike.congr_fun m (g x)).symm
  rw [e]
  exact M.toContinuousLinearMap.contDiff.comp d

lemma pull_sm [FiniteDimensional ℝ E] {U : A → E →L[ℝ] E} (h : ContDiff ℝ ∞ U) :
    ContDiff ℝ ∞ (fun y => pull (U y)) := by
  letI : FiniteDimensional ℝ (Two E) := finite_two
  apply from_columns
  intro b
  apply from_evaluations
  intro v
  exact eval_smooth (η:=fun _ : A => b) (v:=fun x => U x ∘ v)
    contDiff_const (fun i => h.clm_apply contDiff_const)

lemma extreme_sm [FiniteDimensional ℝ E] {U : A → E →L[ℝ] E}
    (h : ContDiff ℝ ∞ U) (c : ℂ) : ContDiff ℝ ∞ (fun y => extreme c (U y)) := by
  letI : FiniteDimensional ℝ (Two E) := finite_two
  apply from_columns
  intro b
  apply from_evaluations
  intro v
  have eq : v = ![v 0,v 1] := by funext i; fin_cases i <;> rfl
  rw [eq]
  simp only [eval_extreme]
  have ev (f g : A → E) (a : ContDiff ℝ ∞ f) (d : ContDiff ℝ ∞ g) :
      ContDiff ℝ ∞ (fun y => b ![f y,g y]) := by
    apply eval_smooth (η:=fun _ => b) (v:=fun y => ![f y,g y]) contDiff_const
    intro i
    fin_cases i
    · exact a
    · exact d
  have u (w : E) : ContDiff ℝ ∞ (fun y => U y w) := h.clm_apply contDiff_const
  exact contDiff_const.mul ((contDiff_const.add (contDiff_const.mul
    (ev _ _ (u _) contDiff_const))).add (contDiff_const.mul
    ((ev _ _ contDiff_const (u _)).add (contDiff_const.mul (ev _ _ (u _) (u _))))))
end
end ComplexDirection

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function
open scoped Topology ContDiff BigOperators
namespace ComplexDirection
noncomputable section

variable {A E : Type} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

def bil (b : Two E) : E →L[ℝ] E →L[ℝ] ℂ :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜:=ℝ) (E:=E)
    (F:=ℂ) (0 : Fin 1)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp b.curryLeft

lemma bil_eq (b : Two E) (v w : E) : bil b v w = b ![v,w] := by
  change b (Fin.cons v (fun _ => w)) = _
  congr 1
  funext i
  fin_cases i <;> rfl

lemma pair_eq (b : Two E) (D : A →L[ℝ] E) (v w : A) :
    b.compContinuousLinearMap D ![v,w] = b ![D v,D w] := by
  change b (D ∘ ![v,w]) = _
  congr 1
  funext i
  fin_cases i <;> rfl

def fixed (b : Two A) : Prop :=
  ∀ v w : A, b ![Complex.I • v,Complex.I • w] = b ![v,w]

lemma neg_i (v : A) : Complex.I • Complex.I • v = -v := by
  rw [← mul_smul,← pow_two,Complex.I_sq,neg_one_smul]

lemma cross {b : Two A} (h : fixed b) (v w : A) :
    b ![Complex.I • v,w] = - b ![v,Complex.I • w] := by
  have a := h v (Complex.I • w)
  rw [neg_i,← bil_eq,map_neg,bil_eq] at a
  rw [← a,neg_neg]

theorem test_iff (b : Two E) (D : A →L[ℝ] E) :
    (∀ a : ℂ, ‖a‖ = 1 → ∀ v : Fin 2 → A,
      b (fun i => D (a • v i)) = (a * star a) * b (fun i => D (v i))) ↔
      fixed (b.compContinuousLinearMap D) := by
  let T := b.compContinuousLinearMap D
  have e (z : ℂ) (v : A) : z • v = z.re • v + z.im • (Complex.I • v) := by
    conv_lhs => rw [← Complex.re_add_im z]
    rw [add_smul,mul_smul,Complex.coe_smul,Complex.coe_smul]
  constructor
  · intro h u w
    have a := h Complex.I Complex.norm_I ![u,w]
    rw [Complex.star_def,Complex.conj_I,mul_neg,← pow_two,Complex.I_sq,neg_neg,one_mul] at a
    have q : ![Complex.I • u,Complex.I • w] =
        fun j => Complex.I • (![u,w] : Fin 2 → A) j := by
      funext j
      fin_cases j <;> rfl
    rw [q]
    exact a
  intro h a _ v
  change T (fun i => a • v i) = (a * star a) * T v
  have r (v : Fin 2 → A) : T v = bil T (v 0) (v 1) := by
    rw [bil_eq]
    congr 1
    funext i
    fin_cases i <;> rfl
  have m := h (v 0) (v 1)
  have n := cross h (v 0) (v 1)
  rw [← bil_eq,← bil_eq] at m n
  change bil T (Complex.I • v 0) (Complex.I • v 1) = bil T (v 0) (v 1) at m
  change bil T (Complex.I • v 0) (v 1) = - bil T (v 0) (Complex.I • v 1) at n
  rw [r,r,e a (v 0),e a (v 1)]
  simp only [map_add,map_smul,add_apply,smul_apply,m,n,Complex.real_smul]
  have z : a * star a = (a.re:ℂ)^2 + (a.im:ℂ)^2 := by
    apply Complex.ext <;> simp [Complex.star_def,pow_two] <;> ring
  rw [z]
  ring

def component (c : ℂ) (b : Two A) (v w : A) :=
  b ![v,w] + c * b ![Complex.I • v,w] +
    c * (b ![v,Complex.I • w] + c * b ![Complex.I • v,Complex.I • w])

lemma pull_formula (U : E →L[ℝ] E) (D : A →L[ℝ] E)
    (a : ∀ v, U (D v) = D (Complex.I • v))
    (c : ℂ) (b : Two E) (u v : A) :
    (extreme c U b).compContinuousLinearMap D ![u,v] =
      (4:ℂ)⁻¹ * component c (b.compContinuousLinearMap D) u v := by
  simp only [pair_eq,component,eval_extreme,a]

lemma component_same (c : ℂ) (q : c^2 = -1) (b f : Two A) (h : fixed (b-f)) (v w : A) :
    component c b v w = component c f v w := by
  have a := h v w
  have d := cross h v w
  simp only [ContinuousAlternatingMap.sub_apply] at a d
  unfold component
  linear_combination c*d - a + (b ![Complex.I • v,Complex.I • w] - f ![Complex.I • v,Complex.I • w])*q

lemma component_ii (c : ℂ) (q : c^2 = -1) (b : Two A) (v w : A) :
    component c b (Complex.I • v) (Complex.I • w) = - component c b v w := by
  simp only [component,neg_i,← bil_eq,map_neg,neg_apply]
  linear_combination (bil b v w + bil b (Complex.I • v) (Complex.I • w)) * q

end
end ComplexDirection

end

section

open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R1_H2_R1_H2_R1
open LocalPotential Set Filter Function
open scoped Topology ContDiff Manifold
namespace ComplexDirection
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)} {V : Set (HChartSpace d)}
  {g : HChartSpace d → (Fin (n+1) → ℂ)} {x : HChartSpace d}

def direct (C : Chart X d) (y : HSpace n) : HSpace n →L[ℝ] HSpace n :=
  (fderiv ℝ C.P (C.Q y)).comp (fderiv ℝ C.Q y)

lemma direct_sm (C : Chart X d) : ContDiff ℝ ∞ (direct C) := by
  have dq : ContDiff ℝ ∞ (fderiv ℝ C.Q) := C.sq.fderiv_right (by simp)
  have dp : ContDiff ℝ ∞ (fderiv ℝ C.P) := C.sm.fderiv_right (by simp)
  exact (dp.comp C.sq).clm_comp dq

theorem direct_id (C : Chart X d) (h : HolLiftInto X V g) (hx : x ∈ V)
    (hit : plot g x ∈ C.V) (u : HChartSpace d) :
    direct C (plot g x) (fderiv ℝ (plot g) x u) = fderiv ℝ (plot g) x u := by
  have dp := (plot_smooth h x hx).differentiableAt (by simp)
  have germ : C.P ∘ (C.Q ∘ plot g) =ᶠ[𝓝 x] plot g := by
    filter_upwards [h.1.mem_nhds hx,dp.continuousAt.preimage_mem_nhds (C.op.mem_nhds hit)] with y hy a
    exact (C.right _ ⟨(h.2.2 _ hy).2,a⟩).2
  have dq := C.sq.differentiable (by simp) (plot g x)
  have eq := germ.fderiv_eq (𝕜:=ℝ)
  rw [fderiv_comp _ (C.sm.differentiable (by simp) _) (dq.comp x dp),fderiv_comp x dq dp] at eq
  exact DFunLike.congr_fun eq u

theorem express (C : Chart X d) {y : HSpace n} (m : y ∈ X) (hit : y ∈ C.V) (u : HSpace n) :
    ∃ t ∈ C.U, plot C.g t = y ∧ ∃ v : HChartSpace d,
      direct C y u = fderiv ℝ (plot C.g) t v := by
  obtain ⟨h,r⟩ := C.right y ⟨m,hit⟩
  refine ⟨C.Q y,h,(C.rep _ h).symm.trans r,fderiv ℝ C.Q y u,?_⟩
  have germ : C.P =ᶠ[𝓝 (C.Q y)] plot C.g := by
    filter_upwards [C.hol.1.mem_nhds h] with z hz
    exact C.rep _ hz
  unfold direct
  rw [germ.fderiv_eq]
  rfl

def tangent (X : Set (HSpace n)) (d : ℕ) (P : HSpace n → HSpace n →L[ℝ] HSpace n) : Prop :=
  (∀ (V : Set (HChartSpace d)) g, HolLiftInto X V g → ∀ x ∈ V, ∀ v,
    P (plot g x) (fderiv ℝ (plot g) x v) = fderiv ℝ (plot g) x v) ∧
  (∀ y ∈ X, ∀ C : Chart X d, y ∈ C.V → ∀ w, direct C y (P y w) = P y w)

theorem projection (hx : SmoothProj n d X) :
    ∃ P : HSpace n → HSpace n →L[ℝ] HSpace n, ContDiff ℝ ∞ P ∧ tangent X d P := by
  let A := HSpace n
  let F := A →L[ℝ] A
  let t := fun y : A => {L : F |
    (∀ (V : Set (HChartSpace d)) g, HolLiftInto X V g → ∀ x ∈ V, plot g x = y →
      ∀ v, L (fderiv ℝ (plot g) x v) = fderiv ℝ (plot g) x v) ∧
    (y ∈ X → ∀ C : Chart X d, y ∈ C.V → ∀ w, direct C y (L w) = L w)}
  have cv : ∀ y, Convex ℝ (t y) := by
    intro y L a M b r s _ _ e
    constructor
    · intro V g h x m q v
      simp only [add_apply,smul_apply,a.1 V g h x m q v,b.1 V g h x m q v,← add_smul,e,one_smul]
    · intro m C hy w
      simp only [add_apply,smul_apply,map_add,map_smul,a.2 m C hy w,b.2 m C hy w]
  have loc : ∀ x : A, ∃ U ∈ 𝓝 x, ∃ J : A → F,
      ContMDiffOn 𝓘(ℝ,A) 𝓘(ℝ,F) ∞ J U ∧ ∀ y ∈ U, J y ∈ t y := by
    intro x
    by_cases mem : x ∈ X
    · obtain ⟨C,a⟩ := charts hx _ mem
      refine ⟨C.V,C.op.mem_nhds a,direct C,(direct_sm C).contDiffOn.contMDiffOn,?_⟩
      intro y hy
      constructor
      · rintro V g h p m rfl v
        exact direct_id C h m hy v
      · intro m B h w
        obtain ⟨z,hz,e,v,eq⟩ := express C m hy w
        rw [eq,← e]
        exact direct_id B C.hol hz (e.symm ▸ h) v
    · refine ⟨Xᶜ,(projective_compact hx.1).isClosed.isOpen_compl.mem_nhds mem,
        fun _ => 0,contMDiffOn_const,?_⟩
      intro y hy
      refine ⟨?_,fun m => (hy m).elim⟩
      rintro V g h p m rfl _
      exact (hy (h.2.2 p m).2).elim
  obtain ⟨P,e⟩ := exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ,A) cv loc
  exact ⟨P,P.contMDiff.contDiff,fun V g h x m v => (e _).1 V g h x m rfl v,
    fun y => (e y).2⟩

end
end ComplexDirection

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function ScalarDisk GraphTransfer
open scoped Topology ContDiff BigOperators
namespace ComplexDirection
noncomputable section
variable {A E : Type} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : A} {P Q : AmbientForm A 1} {c : ℂ}

lemma linear_d (s : ContDiff ℝ ∞ P)
    (h : ∀ᶠ y in 𝓝 x, ∀ v, one Q y v =
        (2:ℂ)⁻¹ * (one P y v + c * one P y (Complex.I • v))) (u v : A) :
    D Q x u v = (2:ℂ)⁻¹ * (D P x u v + c * D P x u (Complex.I • v)) := by
  have e (w : A) : ContDiff ℝ ∞ (fun y => one P y w) :=
    (one_sm s).clm_apply contDiff_const
  have p (w : A) := ((e w).differentiable (by simp) x).hasFDerivAt
  have q := ((p v).add ((p (Complex.I • v)).const_smul c)).const_smul ((2:ℂ)⁻¹)
  have g := q.congr_of_eventuallyEq (f₁:=fun y => one Q y v) (h.mono fun y hy => hy v)
  unfold D
  rw [g.fderiv]
  simp only [add_apply,smul_apply,smul_eq_mul]

lemma linear_di (s : ContDiff ℝ ∞ P) (u v : A) : D P x u (-v) = - D P x u v := by
  have a : (fun y => one P y (-v)) = -(fun y => one P y v) := by
    funext y
    exact map_neg _ _
  unfold D
  rw [a,fderiv_neg]
  rfl

theorem projected_curl (s : ContDiff ℝ ∞ P) (t : ContDiff ℝ ∞ Q)
    (q : c^2 = -1)
    (h : ∀ᶠ y in 𝓝 x, ∀ v, one Q y v =
        (2:ℂ)⁻¹ * (one P y v + c * one P y (Complex.I • v))) (u v : A) :
    extDeriv Q x ![u,v] - extDeriv Q x ![Complex.I • u,Complex.I • v] =
      (2:ℂ)⁻¹ * component c (extDeriv P x) u v := by
  simp only [component,curl s,curl t,linear_d s h,neg_i,linear_di s]
  linear_combination
    -((2:ℂ)⁻¹ * (D P x (Complex.I • u) (Complex.I • v) -
      D P x (Complex.I • v) (Complex.I • u))) * q

def part (c : ℂ) (J : E → E →L[ℝ] E) (P : AmbientForm E 1) : AmbientForm E 1 :=
  fun y => (2:ℂ)⁻¹ • (P y + c • (P y).compContinuousLinearMap (J y))

lemma part_apply (c : ℂ) (J : E → E →L[ℝ] E) (P : AmbientForm E 1) (y v : E) :
    part c J P y ![v] = (2:ℂ)⁻¹ * (P y ![v] + c * P y ![J y v]) := by
  have e : J y ∘ ![v] = ![J y v] := by funext i; fin_cases i; rfl
  simp only [part,ContinuousAlternatingMap.add_apply,ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply,smul_eq_mul,e]

lemma part_sm [FiniteDimensional ℝ E] (c : ℂ) {J : E → E →L[ℝ] E}
    (j : ContDiff ℝ ∞ J) {P : AmbientForm E 1} (s : ContDiff ℝ ∞ P) :
    ContDiff ℝ ∞ (part c J P) := by
  apply from_evaluations
  intro v
  have e : v = ![v 0] := by funext i; fin_cases i; rfl
  rw [e]
  simp only [part_apply]
  exact contDiff_const.mul ((eval_smooth (v:=fun _ => ![v 0]) s (fun _ => contDiff_const)).add
    (contDiff_const.mul (eval_smooth (v:=fun y => ![J y (v 0)]) s (by
      intro i
      fin_cases i
      exact j.clm_apply contDiff_const))))

lemma one_back (f : A → E) (P : AmbientForm E 1) (x v : A) :
    one (back f P) x v = P (f x) ![fderiv ℝ f x v] := by
  have e : (fun i => fderiv ℝ f x ((![v] : Fin 1 → A) i)) = ![fderiv ℝ f x v] := by
    funext i
    fin_cases i
    rfl
  have a := one_apply (back f P) x ![v]
  rw [back_apply,e] at a
  exact a.symm

lemma chart_curl [FiniteDimensional ℂ A] [FiniteDimensional ℝ E]
    {J : E → E →L[ℝ] E} (j : ContDiff ℝ ∞ J)
    {P : AmbientForm E 1} (s : ContDiff ℝ ∞ P)
    {f : A → E} (d : ContDiff ℝ ∞ f) (q : c^2 = -1)
    (r : ∀ᶠ y in 𝓝 x, ∀ v, J (f y) (fderiv ℝ f y v) =
         fderiv ℝ f y (Complex.I • v)) (u v : A) :
    back f (extDeriv (part c J P)) x ![u,v] -
    back f (extDeriv (part c J P)) x ![Complex.I • u,Complex.I • v] =
      (2:ℂ)⁻¹ * component c (back f (extDeriv P) x) u v := by
  have ext (B : AmbientForm E 1) (sm : ContDiff ℝ ∞ B) :
      extDeriv (back f B) x = back f (extDeriv B) x :=
    extDeriv_pullback (sm.differentiable (by simp) _) (contDiff_infty.mp d 2).contDiffAt (by simp)
  rw [← ext _ (part_sm c j s),← ext _ s]
  refine projected_curl (back_smooth d s) (back_smooth d (part_sm c j s)) q ?_ u v
  filter_upwards [r] with y hy
  intro w
  rw [one_back,one_back,one_back,part_apply,hy]
end
end ComplexDirection

end

section

open Set Filter Function
open scoped ContDiff Topology
open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R1_H2_R1_H2_R1
open GraphTransfer ScalarDisk
namespace LocalPotential
noncomputable section

variable {n d : ℕ} {X : Set (HSpace n)}
  {U : Set (HChartSpace d)} {g : HChartSpace d → (Fin (n+1) → ℂ)}
  {θ : AmbientForm (HSpace n) 2}

namespace Chart
variable (C : Chart X d)

lemma map_mem {u : HChartSpace d} (hu : u ∈ C.U) : C.P u ∈ X ∩ C.V := by
  refine ⟨?_,C.into _ hu⟩
  rw [C.rep _ hu]
  exact (C.hol.2.2 _ hu).2

lemma agrees {u : HChartSpace d} (hu : u ∈ C.U) : C.P =ᶠ[𝓝 u] plot C.g := by
  filter_upwards [C.hol.1.mem_nhds hu] with y hy
  exact C.rep _ hy

end Chart
end
end LocalPotential

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function ComplexDirection
open scoped Topology ContDiff BigOperators
namespace DensityPair
noncomputable section
variable {E T : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup T] [NormedSpace ℂ T] [FiniteDimensional ℂ T] {m : ℕ}

lemma real_det (t : ℂ) (ht : ‖t‖ = 1) :
    LinearMap.det ((t • (LinearMap.id : T →ₗ[ℂ] T)).restrictScalars ℝ) = 1 := by
  rw [LinearMap.det_restrictScalars,LinearMap.det_smul,LinearMap.det_id,mul_one,
    map_pow,Algebra.norm_complex_apply,Complex.normSq_eq_norm_sq,ht,one_pow,one_pow]

end
end DensityPair

end

end

section

open MeasureTheory Set Filter Metric Function
open scoped Topology ContDiff
namespace ScalarDisk
noncomputable section
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
    {g : A → ℂ}

/-- Normalized average over all complex rotations of a translation. -/
def rotateMean (g : A → ℂ) (h x : A) : ℂ :=
  (tau:ℂ)⁻¹ * ∫ t in 0..tau, g (radial x h 1 t)

lemma disk_identity (s : ContDiff ℝ ∞ g) (x h : A) :
    anti (transform 1 g h) x h = g x - rotateMean g h x := by
  let k (a t : ℝ) := g (radial x h a t)
  have sk : ContDiff ℝ ∞ (uncurry k) := s.comp (smooth_radial x h)
  let d (r t : ℝ) := star (turn t) * anti g (radial x h r t) h
  have sd : ContDiff ℝ ∞ (uncurry d) := (Complex.conjCLE.contDiff.comp
    (smooth_turn.comp contDiff_snd)).mul ((anti_smooth s h).comp (smooth_radial x h))
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (smooth_int sk tau_pos.le).continuous.continuousOn (fun r hr => mean_d s x h r hr.1.ne')
    ((smooth_int sd tau_pos.le).continuous.intervalIntegrable ..)
  have z : (∫ t in (0:ℝ)..tau, g (radial x h 0 t)) = (tau:ℂ) * g x := by
    simp only [radial,zero_smul,add_zero,intervalIntegral.integral_const,sub_zero,Complex.real_smul]
  rw [transform_d s h x h zero_le_one,e,z,rotateMean,inv_neg,mul_sub,neg_mul,
      neg_mul,← mul_assoc,inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr tau_pos.ne'),one_mul]
  ring

/-- Closedness of the coefficient family in the purely antiholomorphic directions. -/
def antiClosed (B : A → A → A → ℂ) (x : A) : Prop :=
  ∀ h u v : A, anti (B u v) x h = anti (B h v) x u - anti (B h u) x v

theorem disk_homotopy {B : A → A → A → ℂ} (s : ∀ u v, ContDiff ℝ ∞ (B u v))
    (x h : A) (c : ∀ r ∈ Icc (0:ℝ) 1, ∀ t : ℝ, antiClosed B (radial x h r t)) (u v : A) :
    B u v x - rotateMean (B u v) h x =
      anti (transform 1 (B h v) h) x u - anti (transform 1 (B h u) h) x v := by
  let d (w y : A) (r t : ℝ) := star (turn t) * anti (B h w) (radial x h r t) y
  have sd (w y : A) : ContDiff ℝ ∞ (uncurry (d w y)) :=
    (Complex.conjCLE.contDiff.comp (smooth_turn.comp contDiff_snd)).mul
      ((anti_smooth (s _ _) y).comp (smooth_radial x h))
  have it (w y : A) : IntervalIntegrable (fun r => ∫ t in 0..tau, d w y r t) volume 0 1 :=
    (smooth_int (sd w y) tau_pos.le).continuous.intervalIntegrable ..
  have jt (w y : A) (r : ℝ) : IntervalIntegrable (d w y r) volume 0 tau :=
    ((sd w y).continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable ..
  rw [← disk_identity (s _ _),transform_d (s _ _) _ _ _ zero_le_one,
      transform_d (s h v) _ _ _ zero_le_one,transform_d (s h u) _ _ _ zero_le_one,
      ← mul_sub,← intervalIntegral.integral_sub (it v u) (it u v)]
  congr 1
  apply intervalIntegral.integral_congr
  intro r hr
  dsimp only
  rw [← intervalIntegral.integral_sub (jt v u r) (jt u v r)]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [c r (by simpa only [uIcc_of_le zero_le_one] using hr) t h u v,mul_sub]
end
end ScalarDisk

end

section

open OMA.S_wp_hodge_conjecture MeasureTheory Set Filter GraphTransfer
open scoped Topology ContDiff
noncomputable section
namespace ScalarDisk
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {B : AmbientForm E 2} {x : E}

def coeff (B : AmbientForm E 2) (u v : E) (x : E) := B x ![u,v]

lemma coeff_sm (s : ContDiff ℝ ∞ B) (u v : E) : ContDiff ℝ ∞ (coeff B u v) :=
  (ContinuousAlternatingMap.apply ℝ E ℂ ![u,v]).contDiff.comp s

/-- Four times the (0,2) coefficient. No division enters the differential. -/
def four (B : AmbientForm E 2) (u v x : E) :=
  coeff B u v x + Complex.I * coeff B (Complex.I • u) v x +
    Complex.I * (coeff B u (Complex.I • v) x + Complex.I * coeff B (Complex.I • u) (Complex.I • v) x)

lemma four_sm (s : ContDiff ℝ ∞ B) (u v : E) : ContDiff ℝ ∞ (four B u v) :=
  ((coeff_sm s _ _).add (contDiff_const.mul (coeff_sm s _ _))).add
    (contDiff_const.mul ((coeff_sm s _ _).add (contDiff_const.mul (coeff_sm s _ _))))

lemma da_pair {f g : E → ℂ} (sf : ContDiff ℝ ∞ f) (sg : ContDiff ℝ ∞ g) (x h : E) :
    anti (fun y => f y + Complex.I * g y) x h =
      anti f x h + Complex.I * anti g x h := by
  rw [anti_add sf (contDiff_const.mul sg),dconst _ (sg.differentiable (by simp) x)]

lemma four_d (s : ContDiff ℝ ∞ B) (u v x h : E) :
    anti (four B u v) x h =
      anti (coeff B u v) x h + Complex.I * anti (coeff B (Complex.I • u) v) x h +
        Complex.I * (anti (coeff B u (Complex.I • v)) x h +
        Complex.I * anti (coeff B (Complex.I • u) (Complex.I • v)) x h) := by
  unfold four
  rw [da_pair ((coeff_sm s _ _).add (contDiff_const.mul (coeff_sm s _ _)))
              ((coeff_sm s _ _).add (contDiff_const.mul (coeff_sm s _ _))),
      da_pair (coeff_sm s _ _) (coeff_sm s _ _),da_pair (coeff_sm s _ _) (coeff_sm s _ _)]

theorem three (s : ContDiff ℝ ∞ B) (z : extDeriv B x = 0) (h u v : E) :
    fderiv ℝ (coeff B u v) x h - fderiv ℝ (coeff B h v) x u +
      fderiv ℝ (coeff B h u) x v = 0 := by
  have e : extDeriv B x ![h,u,v] = 0 := by rw [z]; rfl
  have e0 : (0 : Fin 3).removeNth ![h,u,v] = ![u,v] := by funext i; fin_cases i <;> rfl
  have e1 : (1 : Fin 3).removeNth ![h,u,v] = ![h,v] := by funext i; fin_cases i <;> rfl
  have e2 : (2 : Fin 3).removeNth ![h,u,v] = ![h,u] := by funext i; fin_cases i <;> rfl
  rw [extDeriv_apply (s.differentiable (by simp) x),Fin.sum_univ_three] at e
  simpa [e0,e1,e2,coeff,sub_eq_add_neg] using! e

set_option maxHeartbeats 1200000 in
theorem closed_four (s : ContDiff ℝ ∞ B) (z : extDeriv B x = 0) :
    antiClosed (four B) x := by
  intro h u v
  rw [four_d s,four_d s,four_d s]
  simp only [anti]
  linear_combination
    three s z h u v +
    Complex.I * three s z (Complex.I • h) u v +
    Complex.I * three s z h (Complex.I • u) v +
    Complex.I * three s z h u (Complex.I • v) +
    Complex.I^2 * three s z (Complex.I • h) (Complex.I • u) v +
    Complex.I^2 * three s z (Complex.I • h) u (Complex.I • v) +
    Complex.I^2 * three s z h (Complex.I • u) (Complex.I • v) +
    Complex.I^3 * three s z (Complex.I • h) (Complex.I • u) (Complex.I • v)

lemma exact_four {P : AmbientForm E 1} (s : ContDiff ℝ ∞ P) (u v x : E) :
    four (extDeriv P) u v x = anti (apart P v) x u - anti (apart P u) x v := by
  simp only [four,coeff,curl s,apart_anti s]
  ring

end ScalarDisk
end

end

section

open MeasureTheory Function Set Filter ScalarDisk
open scoped ContDiff Topology
noncomputable section
namespace WeakClosed

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
  [MeasureSpace A] [BorelSpace A]
  [Measure.IsAddHaarMeasure (volume : Measure A)]
  {f : A → ℂ} {g : A → ℝ}

lemma compact_test (h : Continuous g) (k : HasCompactSupport g) (s : Continuous f) :
    Integrable (fun x => g x • f x) :=
  (h.smul s).integrable_of_hasCompactSupport (k.smul_right (f':=f))

lemma deriv_c {N : Type} [NormedAddCommGroup N] [NormedSpace ℝ N]
    {u : A → N} (p : ContDiff ℝ ∞ u) (v : A) :
    Continuous (fun x => fderiv ℝ u x v) := by
  have h : ContDiff ℝ ∞ (fderiv ℝ u) := p.fderiv_right (by simp)
  exact h.continuous.clm_apply continuous_const

lemma ibp (s : ContDiff ℝ ∞ f) (h : ContDiff ℝ ∞ g) (k : HasCompactSupport g) (v : A) :
    (∫ x, g x • fderiv ℝ f x v) = - ∫ x, fderiv ℝ g x v • f x := by
  apply integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
  · exact compact_test (deriv_c h v) (k.fderiv_apply ℝ v) s.continuous
  · exact compact_test h.continuous k (deriv_c s v)
  · exact compact_test h.continuous k s.continuous
  · exact fun x _ => h.differentiable (by simp) x
  · exact fun x _ => s.differentiable (by simp) x

def trace (g : A → ℝ) (v : A) (f : A → ℂ) : ℂ :=
  -(∫ x, fderiv ℝ g x v • f x) - Complex.I * ∫ x, fderiv ℝ g x (Complex.I • v) • f x

lemma trace_eq (s : ContDiff ℝ ∞ f) (h : ContDiff ℝ ∞ g) (k : HasCompactSupport g) (v : A) :
    trace g v f = ∫ x, g x • anti f x v := by
  have i (u : A) : Integrable (fun x => g x • fderiv ℝ f x u) :=
    compact_test h.continuous k (deriv_c s u)
  have r (a : ℝ) (z : ℂ) : a • (Complex.I * z) = Complex.I * (a • z) := by
    rw [Complex.real_smul,Complex.real_smul,mul_left_comm]
  simp only [anti,smul_add,r]
  rw [integral_add (i v) ((i (Complex.I • v)).const_mul Complex.I),integral_const_mul,
    ibp s h k,ibp s h k,mul_neg,trace,sub_eq_add_neg]

lemma trace_on {U : Set A} {a b : A → ℂ} (e : EqOn a b U)
    (supp : tsupport g ⊆ U) (v : A) : trace g v a = trace g v b := by
  have eq (w : A) : (fun x => fderiv ℝ g x w • a x) = fun x => fderiv ℝ g x w • b x := by
    funext x
    by_cases m : x ∈ U
    · rw [e m]
    have z : fderiv ℝ g x = 0 := fderiv_of_notMem_tsupport ℝ (fun u => m (supp u))
    rw [z]
    simp
  rw [trace,trace,eq v,eq (Complex.I • v)]

end WeakClosed
end

end

section

open MeasureTheory Function Set Filter ScalarDisk
open scoped ContDiff Topology
noncomputable section
namespace WeakClosed

variable {A W : Type} [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
  [MeasureSpace A] [BorelSpace A] [Measure.IsAddHaarMeasure (volume : Measure A)]
  [TopologicalSpace W] {U : Set A} {g : A → ℝ} {F : W → A → ℂ}

lemma integral_test (p : ContinuousOn (uncurry F) (univ ×ˢ U))
    (h : Continuous g) (k : HasCompactSupport g) (o : IsOpen U) (s : tsupport g ⊆ U) :
    Continuous (fun w => ∫ x, g x • F w x) := by
  let a := fun (w : W) x => g x • F w x
  have q : Continuous (uncurry a) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    by_cases ht : t.2 ∈ tsupport g
    · exact (h.comp continuous_snd).continuousAt.smul (p.continuousAt
        ((isOpen_univ.prod o).mem_nhds ⟨mem_univ _,s ht⟩))
    · have z : uncurry a =ᶠ[𝓝 t] (fun _ => (0:ℂ)) := by
        filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
          ((isClosed_tsupport g).isOpen_compl.mem_nhds ht)] with u hu
        change g u.2 • F u.1 u.2 = 0
        rw [image_eq_zero_of_notMem_tsupport hu,zero_smul]
      exact continuousAt_const.congr z.symm
  apply continuousOn_univ.mp
  exact continuousOn_integral_of_compact_support (f:=a) (k:=tsupport g) k q.continuousOn
    (by intro w x _ hx; simp only [a,image_eq_zero_of_notMem_tsupport hx,zero_smul])

lemma trace_cont (p : ContinuousOn (uncurry F) (univ ×ˢ U))
    (h : ContDiff ℝ ∞ g) (k : HasCompactSupport g) (o : IsOpen U) (s : tsupport g ⊆ U)
    (v : A) : Continuous (fun w => trace g v (F w)) := by
  have h' (u : A) := integral_test p (deriv_c h u) (k.fderiv_apply ℝ u) o
    ((tsupport_fderiv_apply_subset ℝ u).trans s)
  exact (h' v).neg.sub (continuous_const.mul (h' (Complex.I • v)))

def diff (a : A → A → A → ℂ) (u v w x : A) :=
  anti (a v w) x u - (anti (a u w) x v - anti (a u v) x w)

def value (g : A → ℝ) (a : A → A → A → ℂ) (u v w : A) :=
  trace g u (a v w) - (trace g v (a u w) - trace g w (a u v))

lemma value_eq {a : A → A → A → ℂ} (d : ∀ u v, ContDiff ℝ ∞ (a u v))
    (h : ContDiff ℝ ∞ g) (k : HasCompactSupport g) (u v w : A) :
    value g a u v w = ∫ x, g x • diff a u v w x := by
  have i (r s t : A) := compact_test h.continuous k (anti_smooth (d r s) t).continuous
  simp only [value,diff,smul_sub,trace_eq (d _ _) h k]
  have t : Integrable (fun x => g x • anti (a u w) x v - g x • anti (a u v) x w) :=
    (i u w v).sub (i u v w)
  rw [integral_sub (i v w u) t,
    integral_sub (i u w v) (i u v w)]

lemma value_zero {a b : A → A → A → ℂ} (d : ∀ u v, ContDiff ℝ ∞ (a u v))
    (e : ∀ u v, EqOn (b u v) (a u v) U) (c : ∀ x ∈ U, antiClosed a x)
    (h : ContDiff ℝ ∞ g) (k : HasCompactSupport g) (s : tsupport g ⊆ U)
    (u v w : A) : value g b u v w = 0 := by
  have m : value g b u v w = value g a u v w := by
    unfold value
    rw [trace_on (e v w) s,trace_on (e u w) s,trace_on (e u v) s]
  rw [m,value_eq d h k]
  have z : (fun x => g x • diff a u v w x) = fun _ => (0:ℂ) := by
    funext x
    by_cases hx : x ∈ tsupport g
    · rw [diff,c x (s hx) u v w,sub_self,smul_zero]
    · rw [image_eq_zero_of_notMem_tsupport hx,zero_smul]
  rw [z,integral_zero]

end WeakClosed
end

end

section

open MeasureTheory Function Set Filter ScalarDisk
open scoped ContDiff Topology
noncomputable section
namespace WeakClosed
variable {A W : Type} [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
  [MeasureSpace A] [BorelSpace A] [Measure.IsAddHaarMeasure (volume : Measure A)]
  [TopologicalSpace W] {U : Set A}

lemma passes_to_closure (o : IsOpen U) (F : W → A → A → A → ℂ)
    (p : ∀ u v, ContinuousOn (uncurry fun z => F z u v) (univ ×ˢ U))
    (S : Set W)
    (a : ∀ z ∈ S, ∃ f : A → A → A → ℂ, (∀ u v, ContDiff ℝ ∞ (f u v)) ∧
      (∀ u v, EqOn (F z u v) (f u v) U) ∧ (∀ x ∈ U, antiClosed f x))
    (z : W) (hz : z ∈ closure S)
    (b : A → A → A → ℂ) (d : ∀ u v, ContDiff ℝ ∞ (b u v))
    (e : ∀ u v, EqOn (F z u v) (b u v) U) : ∀ x ∈ U, antiClosed b x := by
  intro x hx u v w
  have df : Continuous (diff b u v w) :=
    (anti_smooth (d v w) u).continuous.sub
      ((anti_smooth (d u w) v).continuous.sub (anti_smooth (d u v) w).continuous)
  have h : ∀ᵐ y ∂(volume : Measure A), y ∈ U → diff b u v w y = 0 := by
    apply o.ae_eq_zero_of_integral_contDiff_smul_eq_zero (df.locallyIntegrable.locallyIntegrableOn U)
    intro g sg kg tg
    rw [← value_eq d sg kg]
    have ca : Continuous (fun y => value g (F y) u v w) :=
      (trace_cont (p v w) sg kg o tg u).sub
        ((trace_cont (p u w) sg kg o tg v).sub (trace_cont (p u v) sg kg o tg w))
    have s : S ⊆ {y | value g (F y) u v w = 0} := by
      intro y m
      obtain ⟨f,sf,ef,cf⟩ := a y m
      exact value_zero sf ef cf sg kg tg _ _ _
    have q : value g (F z) u v w = 0 :=
      closure_minimal s (isClosed_eq ca continuous_const) hz
    unfold value at q ⊢
    rw [trace_on (e v w) tg,trace_on (e u w) tg,trace_on (e u v) tg] at q
    exact q
  have m : diff b u v w =ᵐ[volume.restrict U] (fun _ => 0) :=
    (ae_restrict_iff' o.measurableSet).mpr h
  exact sub_eq_zero.mp (Measure.eqOn_open_of_ae_eq m o df.continuousOn continuousOn_const hx)

end WeakClosed
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function ComplexDirection LocalPotential GraphTransfer ScalarDisk
open scoped Topology ContDiff BigOperators
namespace WeakClosed
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}

def post (R : ℂ →L[ℝ] ℂ) : (E [⋀^Fin m]→L[ℝ] ℂ) →L[ℝ] (E [⋀^Fin m]→L[ℝ] ℂ) :=
  ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E ℂ ℂ (Fin m) R

lemma change_at (R : ℂ →L[ℝ] ℂ) (a : E [⋀^Fin m]→L[ℝ] ℂ) (v : Fin m → E) :
    post R a v = R (a v) := rfl

lemma d_change (R : ℂ →L[ℝ] ℂ) (a : AmbientForm E m) (d : ContDiff ℝ ∞ a) (x : E) :
    extDeriv (post R ∘ a) x = post R (extDeriv a x) := by
  have e : ContDiff ℝ ∞ (post R ∘ a) := (post R).contDiff.comp d
  apply ContinuousAlternatingMap.ext
  intro v
  rw [extDeriv_apply (e.differentiable (by simp) _),change_at,
    extDeriv_apply (d.differentiable (by simp) _),map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul]
  congr 1
  have s : Differentiable ℝ (fun y => a y (i.removeNth v)) := (ContinuousAlternatingMap.apply ℝ E ℂ (i.removeNth v)).differentiable.comp
    (d.differentiable (by simp))
  change fderiv ℝ (R ∘ (fun y => a y (i.removeNth v))) x (v i) = _
  rw [fderiv_comp x R.differentiableAt (s x),ContinuousLinearMap.fderiv,
    ContinuousLinearMap.comp_apply]

variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℂ T]

theorem closed_change (R : ℂ →L[ℝ] ℂ) (a : AmbientForm T 2) (d : ContDiff ℝ ∞ a)
    (x : T) (h : extDeriv a x = 0) : antiClosed (four (post R ∘ a)) x :=
  closed_four ((post R).contDiff.comp d) (by rw [d_change R a d,h,map_zero])

lemma paired {a b : Two T} (h : fixed (a-b)) (R : ℂ →L[ℝ] ℂ) :
    fixed (post R a - post R b) := by
  intro v w
  have e := h v w
  simp only [ContinuousAlternatingMap.sub_apply,change_at,← map_sub]
  exact congrArg R e

theorem same_four {a b : AmbientForm T 2} {x : T} (h : fixed (a x - b x)) (R : ℂ →L[ℝ] ℂ)
    (v w : T) : four (post R ∘ a) v w x = four (post R ∘ b) v w x :=
  component_same _ Complex.I_sq _ _ (paired h R) v w

end
end WeakClosed

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function ComplexDirection LocalPotential GraphTransfer ScalarDisk
open scoped Topology ContDiff BigOperators
namespace WeakClosed
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)} [CompactSpace ↥X]
  {C : Chart X d}
abbrev Field {n : ℕ} (X : Set (HSpace n)) := C(↥X,Two (HSpace n))

open Classical in
def extend (w : Field X) : AmbientForm (HSpace n) 2 :=
  fun y => if h : y ∈ X then w ⟨y,h⟩ else 0

lemma at_mem (w : Field X) {y : HSpace n} (m : y ∈ X) :
    extend w y = w ⟨y,m⟩ := by simp [extend,m]

def raw (C : Chart X d) (w : Field X) := back C.P (extend w)

lemma raw_cont (C : Chart X d) :
    ContinuousOn (uncurry (raw C)) (univ ×ˢ C.U) := by
  let s := (univ : Set (Field X)) ×ˢ C.U
  have cp : Continuous (fun a : ↥s => C.P a.1.2) :=
    C.sm.continuous.comp (continuous_snd.comp continuous_subtype_val)
  let z : ↥s → ↥X := fun a => ⟨C.P a.1.2,(C.map_mem a.2.2).1⟩
  have cz : Continuous z := cp.subtype_mk _
  have cw : Continuous (fun a : ↥s => a.1.1 (z a)) :=
    continuous_eval.comp ((continuous_fst.comp continuous_subtype_val).prodMk cz)
  have dp : ContDiff ℝ ∞ (fderiv ℝ C.P) := C.sm.fderiv_right (by simp)
  have cd : Continuous (fun a : ↥s => fderiv ℝ C.P a.1.2) :=
    dp.continuous.comp (continuous_snd.comp continuous_subtype_val)
  have r : Continuous (fun a : ↥s =>
      (a.1.1 (z a)).compContinuousLinearMap (fderiv ℝ C.P a.1.2)) :=
    (ContinuousAlternatingMap.continuous_compContinuousLinearMapCLM.comp cd).clm_apply cw
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply r.congr
  intro a
  change _ = (extend a.1.1 (C.P a.1.2)).compContinuousLinearMap _
  rw [at_mem _ (C.map_mem a.2.2).1]

lemma raw_four (C : Chart X d) (R : ℂ →L[ℝ] ℂ) (v w : HChartSpace d) :
    ContinuousOn (uncurry fun z => four (post R ∘ raw C z) v w) (univ ×ˢ C.U) := by
  have h (u t : HChartSpace d) :
      ContinuousOn (uncurry fun z => coeff (post R ∘ raw C z) u t) (univ ×ˢ C.U) :=
    ((ContinuousAlternatingMap.apply ℝ (HChartSpace d) ℂ ![u,t]).continuous.comp
      (post R).continuous).comp_continuousOn (raw_cont C)
  exact ((h v w).add (continuousOn_const.mul (h (Complex.I • v) w))).add
    (continuousOn_const.mul ((h v (Complex.I • w)).add
      (continuousOn_const.mul (h (Complex.I • v) (Complex.I • w)))))

def mixed (w : Field X) (d : ℕ) : Prop :=
  ∀ (V : Set (HChartSpace d)) g, HolLiftInto X V g → ∀ x ∈ V, fixed (back (plot g) (extend w) x)

lemma correct_chart (C : Chart X d) (w : Field X)
    (a : AmbientForm (HSpace n) 2)
    (h : ∀ (V : Set (HChartSpace d)) g, HolLiftInto X V g → ∀ x ∈ V,
      fixed (back (plot g) (extend w) x - back (plot g) a x))
    (R : ℂ →L[ℝ] ℂ) (v t : HChartSpace d) :
    EqOn (four (post R ∘ raw C w) v t) (four (post R ∘ back C.P a) v t) C.U := by
  intro x m
  apply same_four
  unfold raw
  rw [back_eq _ (C.agrees m),back_eq a (C.agrees m)]
  exact h _ _ C.hol _ m

end
end WeakClosed

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function ComplexDirection LocalPotential GraphTransfer ScalarDisk
open scoped Topology ContDiff BigOperators
namespace WeakClosed
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)} [CompactSpace ↥X]
    {I : Submodule ℂ (Field X)}

def correction (X : Set (HSpace n)) [CompactSpace ↥X] (d : ℕ)
    (J : Submodule ℂ (Field X)) : Prop :=
  ∀ w : Field X, w ∈ J ↔ ∃ a : AmbientForm (HSpace n) 1, ContDiff ℝ ∞ a ∧
    ∀ (V : Set (HChartSpace d)) g, HolLiftInto X V g → ∀ x ∈ V,
      fixed (back (plot g) (extend w) x - back (plot g) (extDeriv a) x)

lemma correction_iff (d : ℕ)
    (hi : ∀ w : Field X, w ∈ I ↔ ∃ B : AmbientForm (HSpace n) 1, ContDiff ℝ ∞ B ∧
      ∀ V g (h : HolLiftInto X V g) u (hu : u ∈ V),
        let f := fun t => projPt (g t)
        let D := fderiv ℝ f u
        let b := w ⟨f u,(h.2.2 u hu).2⟩ - extDeriv B (f u)
        ∀ a : ℂ, ‖a‖ = 1 → ∀ v : Fin 2 → HChartSpace d,
          b (fun i => D (a • v i)) = (a * star a) * b (fun i => D (v i))) :
    correction X d I := by
  intro w
  rw [hi]
  apply exists_congr
  intro B
  apply and_congr_right
  intro _
  apply forall_congr'
  intro V
  apply forall_congr'
  intro g
  apply forall_congr'
  intro h
  apply forall_congr'
  intro u
  apply forall_congr'
  intro hu
  have m : plot g u ∈ X := (h.2.2 u hu).2
  unfold back
  rw [at_mem w m]
  exact test_iff (w ⟨plot g u,m⟩ - extDeriv B (plot g u)) (fderiv ℝ (plot g) u)

lemma chart_closed {a : AmbientForm (HSpace n) 2} (da : ContDiff ℝ ∞ a)
    (ca : ∀ y ∈ X, extDeriv a y = 0) (C : Chart X d) (R : ℂ →L[ℝ] ℂ) :
    ∀ x ∈ C.U, antiClosed (four (post R ∘ back C.P a)) x := by
  intro x hx
  apply closed_change R _ (back_smooth C.sm da)
  have h : extDeriv (back C.P a) x = back C.P (extDeriv a) x :=
    extDeriv_pullback (da.differentiable (by simp) _) (contDiff_infty.mp C.sm 2).contDiffAt (by simp)
  rw [h,back,ca _ (C.map_mem hx).1]
  rfl

theorem closed_limit (h : correction X d I) {a : AmbientForm (HSpace n) 2}
    (da : ContDiff ℝ ∞ a)
    (m : (⟨a ∘ Subtype.val, da.continuous.comp continuous_subtype_val⟩ : Field X)
      ∈ I.topologicalClosure) (C : Chart X d) (R : ℂ →L[ℝ] ℂ) :
    ∀ x ∈ C.U, antiClosed (four (post R ∘ back C.P a)) x := by
  let w : Field X := ⟨a ∘ Subtype.val, da.continuous.comp continuous_subtype_val⟩
  let F := fun z : Field X => four (post R ∘ raw C z)
  refine passes_to_closure C.hol.1 F (raw_four C R) (I : Set (Field X)) ?_ w m _
    (four_sm ((post R).contDiff.comp (back_smooth C.sm da))) ?_
  · intro u hu
    obtain ⟨p,sp,eq⟩ := (h u).mp hu
    refine ⟨four (post R ∘ back C.P (extDeriv p)),
      four_sm ((post R).contDiff.comp (back_smooth C.sm (ext_sm sp))),
      correct_chart C u _ eq R, chart_closed (ext_sm sp) ?_ C R⟩
    intro y _
    rw [extDeriv_extDeriv (contDiff_infty.mp sp 2) (by simp),Pi.zero_apply]
  · intro u v x hx
    have e : raw C w x = back C.P a x := by
      unfold raw back
      rw [at_mem _ (C.map_mem hx).1]
      rfl
    change four (post R ∘ raw C w) u v x = _
    simp only [four,coeff,Function.comp_apply,e]

end
end WeakClosed

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function ComplexDirection ScalarDisk WeakClosed
open scoped Topology ContDiff BigOperators
namespace LocalMean
noncomputable section
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℂ A]

abbrev OneF (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A] :=
  A [⋀^Fin 1]→L[ℝ] ℂ

def ins (h : A) : Two A →L[ℂ] OneF A where
  toFun b := b.curryLeft h
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (ContinuousAlternatingMap.curryLeftLI (𝕜:=ℝ) (E:=A) (F:=ℂ)
    (n:=1)).toContinuousLinearMap.continuous.clm_apply continuous_const

lemma ins_val (b : Two A) (h u : A) : ins h b ![u] = b ![h,u] := rfl

def ii (A : Type) [NormedAddCommGroup A] [NormedSpace ℂ A] : A →L[ℝ] A :=
  (Complex.I • ContinuousLinearMap.id ℂ A).restrictScalars ℝ

def hom (h : A) (z : ℂ) : Two A →L[ℂ] OneF A :=
  (2:ℂ) • ((star z) • ((ins h).comp (extreme Complex.I (ii A))) +
    z • ((ins h).comp (extreme (-Complex.I) (ii A))))

lemma hom_val (b : Two A) (h u : A) (z : ℂ) :
    hom h z b ![u] = (star z * component Complex.I b h u +
        z * component (-Complex.I) b h u)/2 := by
  have a (u : A) : ii A u = Complex.I • u := rfl
  simp only [hom,smul_apply,add_apply,ContinuousLinearMap.comp_apply,
    ContinuousAlternatingMap.add_apply,ContinuousAlternatingMap.smul_apply,
    smul_eq_mul,ins_val,eval_extreme,a,component]
  ring

lemma h_zero (b : Two A) (f : fixed b) (h : A) (z : ℂ) : hom h z b = 0 := by
  have e (c : ℂ) (q : c^2 = -1) (u : A) : component c b h u = 0 := by
    have r : fixed (b-0) := by rwa [sub_zero]
    rw [component_same c q b 0 r]
    simp [component]
  apply ContinuousAlternatingMap.ext
  intro v
  have r : v = ![v 0] := funext fun i => by fin_cases i; rfl
  rw [r,hom_val,e _ Complex.I_sq,e _ (show (-Complex.I)^2 = -1 by simp [Complex.I_sq])]
  simp

lemma finite_forms {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (j : ℕ) [FiniteDimensional ℝ E] : FiniteDimensional ℝ ((E [⋀^Fin j]→L[ℝ] ℂ)) := by
  let N := Fin (Module.finrank ℝ E)
  let b : Module.Basis N ℝ E := Module.finBasis ℝ E
  let L : (E [⋀^Fin j]→L[ℝ] ℂ) →ₗ[ℝ] ((Fin j → N) → ℂ) :=
    LinearMap.pi (fun v => (ContinuousAlternatingMap.apply ℝ E ℂ (fun i => b (v i))).toLinearMap)
  have inj : Injective L := by
    intro u v he
    apply ContinuousAlternatingMap.toAlternatingMap_injective
    apply b.ext_alternating
    intro w _
    exact congrFun he w
  exact FiniteDimensional.of_injective L inj

lemma columns {D G : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℝ G] {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℝ F] {g : D → F →L[ℂ] G}
    (h : ∀ w, ContDiff ℝ ∞ (fun y => g y w)) : ContDiff ℝ ∞ g := by
  let N := Fin (Module.finrank ℝ F)
  let b : Module.Basis N ℝ F := Module.finBasis ℝ F
  let L : (F →L[ℂ] G) →ₗ[ℝ] (N → G) :=
    LinearMap.pi fun i => ((ContinuousLinearMap.apply ℂ G (b i)).restrictScalars ℝ).toLinearMap
  have inj : Injective L := by
    intro f r e
    have m : (f.restrictScalars ℝ).toLinearMap = (r.restrictScalars ℝ).toLinearMap :=
      b.ext (fun i => congrFun e i)
    exact ContinuousLinearMap.ext (fun w => DFunLike.congr_fun m w)
  obtain ⟨M,m⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  have d : ContDiff ℝ ∞ (fun y => L (g y)) := contDiff_pi.mpr fun i => h (b i)
  have e : g = M.toContinuousLinearMap ∘ (fun y => L (g y)) := by
    funext x
    exact (DFunLike.congr_fun m (g x)).symm
  rw [e]
  exact M.toContinuousLinearMap.contDiff.comp d

lemma hom_sm [FiniteDimensional ℂ A] :
    ContDiff ℝ ∞ (fun p : A × ℂ => hom p.1 p.2) := by
  let : FiniteDimensional ℝ (Two A) := finite_two
  let : FiniteDimensional ℝ (OneF A) := finite_forms 1
  apply columns
  intro b
  have e (c : ℂ) : ContDiff ℝ ∞ (fun p : A × ℂ =>
      ins p.1 (extreme c (ii A) b)) :=
    (extreme c (ii A) b).curryLeft.contDiff.comp contDiff_fst
  exact (((Complex.conjCLE.contDiff.comp contDiff_snd).smul (e Complex.I)).add
      (contDiff_snd.smul (e (-Complex.I)))).const_smul (2:ℂ)

def test (v : A) : OneF A →L[ℝ] ℂ :=
  ContinuousAlternatingMap.apply ℝ A ℂ ![v] +
    Complex.I • ContinuousAlternatingMap.apply ℝ A ℂ ![Complex.I • v]

lemma test_val (v : A) (a : OneF A) :
    test v a = a ![v] + Complex.I * a ![Complex.I • v] := rfl

lemma test_eq (a : AmbientForm A 1) (v x : A) : test v (a x) = apart a v x := by
  rw [test_val,one_apply,one_apply,apart]
  rfl

lemma test_hom (b : Two A) (h v : A) (z : ℂ) :
    test v (hom h z b) = star z * component Complex.I b h v := by
  rw [test_val,hom_val,hom_val]
  simp only [component,neg_i,← bil_eq,map_neg]
  linear_combination -((star z-z) * bil b h v + (star z+z) *
    (Complex.I * bil b (Complex.I • h) v)) / 2 * Complex.I_sq

end
end LocalMean

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function ComplexDirection ScalarDisk WeakClosed
open scoped Topology ContDiff BigOperators
namespace LocalMean
noncomputable section
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℂ A]

def conjugate : ℂ →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap

lemma conjugate_apply (x : ℂ) : conjugate x = star x := rfl

def kind (R : ℂ →L[ℝ] ℂ) := R = ContinuousLinearMap.id ℝ ℂ ∨ R = conjugate

lemma conjugate_comp (b : Two A) (h u : A) (c : ℂ) :
    component c (post conjugate b) h u = star (component (star c) b h u) := by
  simp only [component,change_at,conjugate_apply,star_add,star_mul,star_star]
  ring

lemma real_hom (R : ℂ →L[ℝ] ℂ) (hr : kind R) (h : A) (z : ℂ) (b : Two A) :
    post R (hom h z b) = hom h z (post R b) := by
  rcases hr with rfl | rfl
  · rfl
  apply ContinuousAlternatingMap.ext
  intro v
  have r : v = ![v 0] := funext fun i => by fin_cases i; rfl
  rw [r,change_at,conjugate_apply,hom_val,hom_val,conjugate_comp,conjugate_comp]
  simp [Complex.star_def]
  ring

lemma criterion (b : Two A) (h : ∀ R, kind R → ∀ u v,
    component Complex.I (post R b) u v = 0) : fixed b := by
  intro u v
  have a : component Complex.I b u v = 0 := h _ (Or.inl rfl) u v
  have w := h _ (Or.inr rfl) u v
  rw [conjugate_comp,star_eq_zero,Complex.star_def,Complex.conj_I] at w
  unfold component at a w
  linear_combination -a/2 - w/2 + b ![Complex.I • u,Complex.I • v] * Complex.I_sq

def sample (u v : A) : Two A →L[ℝ] ℂ :=
  let e := fun x y => ContinuousAlternatingMap.apply ℝ A ℂ ![x,y]
  e u v + Complex.I • e (Complex.I • u) v +
    Complex.I • (e u (Complex.I • v) + Complex.I • e (Complex.I • u) (Complex.I • v))

lemma sample_val (u v : A) (b : Two A) :
    sample u v b = component Complex.I b u v := rfl

lemma real_test (R : ℂ →L[ℝ] ℂ) (hr : kind R) (h v : A) (z : ℂ) (b : Two A) :
    test v (post R (hom h z b)) = star z * sample h v (post R b) := by
  rw [real_hom R hr,test_hom,sample_val]

end
end LocalMean

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function ComplexDirection ScalarDisk WeakClosed MeasureTheory
open scoped Topology ContDiff BigOperators
namespace LocalMean
noncomputable section
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]

def around (B : AmbientForm A 2) (h x : A) : Two A :=
  tau⁻¹ • ∫ t in 0..tau, B (radial x h 1 t)

def radialForm (B : AmbientForm A 2) (h x : A) (r t : ℝ) : OneF A :=
  hom h (turn t) (B (radial x h r t))

def primitive (B : AmbientForm A 2) (h x : A) : OneF A :=
  tau⁻¹ • ∫ r in (0:ℝ)..1, ∫ t in 0..tau, radialForm B h x r t

variable {B : AmbientForm A 2}

lemma joint_mean (s : ContDiff ℝ ∞ B) :
    ContDiff ℝ ∞ (fun p : A × A => around B p.2 p.1) := by
  have r : ContDiff ℝ ∞ (uncurry (fun (p : A × A) t => B (radial p.1 p.2 1 t))) :=
    s.comp (contDiff_fst.fst.add (contDiff_const.smul
      ((smooth_turn.comp contDiff_snd).smul contDiff_fst.snd)))
  exact (smooth_int r tau_pos.le).const_smul tau⁻¹

lemma kernel_family {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {x h : V → A} {r t : V → ℝ} (s : ContDiff ℝ ∞ B)
    (sx : ContDiff ℝ ∞ x) (sh : ContDiff ℝ ∞ h)
    (sr : ContDiff ℝ ∞ r) (st : ContDiff ℝ ∞ t) :
    ContDiff ℝ ∞ (fun y => radialForm B (h y) (x y) (r y) (t y)) := by
  have d : ContDiff ℝ ∞ (fun y => B (radial (x y) (h y) (r y) (t y))) :=
    s.comp (sx.add (sr.smul ((smooth_turn.comp st).smul sh)))
  have a (c : ℂ) : ContDiff ℝ ∞ (fun y => extreme c (ii A)
      (B (radial (x y) (h y) (r y) (t y)))) :=
    ((extreme c (ii A)).restrictScalars ℝ).contDiff.comp d
  let L := (ContinuousAlternatingMap.curryLeftLI (𝕜:=ℝ) (E:=A) (F:=ℂ)
    (n:=1)).toContinuousLinearMap
  have b (c : ℂ) := (L.contDiff.comp (a c)).clm_apply sh
  have u := smooth_turn.comp st
  exact (((Complex.conjCLE.contDiff.comp u).smul (b Complex.I)).add
      (u.smul (b (-Complex.I)))).const_smul (2:ℂ)

lemma joint_kernel (s : ContDiff ℝ ∞ B) :
    ContDiff ℝ ∞ (uncurry (fun p : (A × A) × ℝ => radialForm B p.1.2 p.1.1 p.2)) := by
  let V := ((A × A) × ℝ) × ℝ
  exact kernel_family (x:=fun p : V => p.1.1.1) (h:=fun p => p.1.1.2)
    (r:=fun p => p.1.2) (t:=Prod.snd) s contDiff_fst.fst.fst contDiff_fst.fst.snd
      contDiff_fst.snd contDiff_snd

lemma joint_primitive (s : ContDiff ℝ ∞ B) :
    ContDiff ℝ ∞ (fun p : A × A => primitive B p.2 p.1) := by
  have r : ContDiff ℝ ∞ (uncurry (fun (p : A × A) r =>
      ∫ t in 0..tau, radialForm B p.2 p.1 r t)) := smooth_int (joint_kernel s) tau_pos.le
  exact (smooth_int r zero_le_one).const_smul tau⁻¹

lemma at_mean (s : ContDiff ℝ ∞ B) (R : ℂ →L[ℝ] ℂ) (h u v x : A) :
    sample u v (post R (around B h x)) =
      rotateMean (four (post R ∘ B) u v) h x := by
  let L := (sample u v).comp (post R)
  have C : Continuous (fun t => B (radial x h 1 t)) := s.continuous.comp (circle_cont x h 1)
  change L (tau⁻¹ • ∫ t in 0..tau, B (radial x h 1 t)) = _
  rw [map_smul,← L.intervalIntegral_comp_comm (C.intervalIntegrable ..),Complex.real_smul,
    Complex.ofReal_inv]
  rfl

lemma at_primitive (s : ContDiff ℝ ∞ B) (R : ℂ →L[ℝ] ℂ) (hr : kind R) (h v : A) :
    apart (post R ∘ primitive B h) v = - transform 1 (four (post R ∘ B) h v) h := by
  ext1 x
  let L := (test v).comp (post R)
  have dc : ContDiff ℝ ∞ (uncurry (radialForm B h x)) :=
    kernel_family (x:=fun _ : ℝ × ℝ => x) (h:=fun _ => h) (r:=Prod.fst) (t:=Prod.snd)
      s contDiff_const contDiff_const contDiff_fst contDiff_snd
  have inn (r : ℝ) : IntervalIntegrable (radialForm B h x r) volume 0 tau :=
    (dc.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable ..
  have out : IntervalIntegrable (fun r => ∫ t in 0..tau, radialForm B h x r t) volume 0 1 :=
    (smooth_int dc tau_pos.le).continuous.intervalIntegrable ..
  rw [← test_eq]
  change L (tau⁻¹ • ∫ r in (0:ℝ)..1, ∫ t in 0..tau, radialForm B h x r t) = _
  rw [map_smul,← L.intervalIntegral_comp_comm out,Complex.real_smul,Complex.ofReal_inv,
    Pi.neg_apply,transform,inv_neg,neg_mul,neg_neg]
  congr 1
  apply intervalIntegral.integral_congr
  intro r _
  change L (∫ t in 0..tau, radialForm B h x r t) = ∫ t in 0..tau, kernel (four (post R ∘ B) h v) h x r t
  rw [← L.intervalIntegral_comp_comm (inn r)]
  apply intervalIntegral.integral_congr
  intro t _
  exact real_test R hr h v (turn t) _

end
end LocalMean

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function ComplexDirection ScalarDisk WeakClosed MeasureTheory
open scoped Topology ContDiff BigOperators
namespace LocalMean
noncomputable section
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
   {B : AmbientForm A 2}

lemma opposite {f : A → ℂ} (s : ContDiff ℝ ∞ f) (x v : A) :
    anti (-f) x v = - anti f x v := by
  have e : -f = fun y => (-1:ℂ) * f y := by funext y; simp
  rw [e,dconst _ (s.differentiable (by simp) _),neg_one_mul]

def valid (B : AmbientForm A 2) (x : A) : Prop :=
  ∀ R, kind R → antiClosed (four (post R ∘ B)) x

lemma primitive_sm (s : ContDiff ℝ ∞ B) (h : A) : ContDiff ℝ ∞ (primitive B h) := by
  have p : ContDiff ℝ ∞ (fun x : A => (x,h)) := contDiff_id.prodMk contDiff_const
  simpa only [Function.comp_def] using (joint_primitive s).comp p

lemma curl_test (s : ContDiff ℝ ∞ B) (x h : A)
    (v : ∀ r ∈ Icc (0:ℝ) 1, ∀ t, valid B (radial x h r t)) :
    fixed (around B h x - B x - extDeriv (primitive B h) x) := by
  apply criterion
  intro R hr u w
  rw [← sample_val,map_sub,map_sub,map_sub,map_sub,at_mean s,
      ← d_change R (primitive B h) (primitive_sm s h)]
  change rotateMean (four (post R ∘ B) u w) h x -
    four (post R ∘ B) u w x -
    four (extDeriv (post R ∘ primitive B h)) u w x = 0
  have f := four_sm ((post R).contDiff.comp s)
  have d (a : A) := transform_smooth (f h a) h zero_le_one
  have z := disk_homotopy f x h (fun r m t => v r m t R hr) u w
  rw [exact_four ((post R).contDiff.comp (primitive_sm s h)),
    at_primitive s R hr,at_primitive s R hr,opposite (d w),opposite (d u)]
  linear_combination -z

end
end LocalMean

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function ComplexDirection ScalarDisk WeakClosed MeasureTheory
open scoped Topology ContDiff BigOperators
namespace LocalMean
noncomputable section
variable {A G K : Type} [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [OpensMeasurableSpace K]
    {μ : Measure K} [IsFiniteMeasure μ] {p : K → G} {m : ℕ}

lemma d_int {f : A × G → A [⋀^Fin m]→L[ℝ] ℂ} (s : ContDiff ℝ ∞ f)
    (c : Continuous p) (μ : Measure K) [IsFiniteMeasure μ] (x : A) :
    extDeriv (fun y => ∫ u, f (y,p u) ∂μ) x =
      ∫ u, extDeriv (fun y => f (y,p u)) x ∂μ := by
  let D := ContinuousAlternatingMap.alternatizeUncurryFinCLM (n:=m) ℝ A ℂ
  have t : Integrable (fun u => firstD f (x,p u)) μ :=
    integrable_compact ((smooth_firstD s).continuous.comp (continuous_const.prodMk c))
  change D (fderiv ℝ (fun y => ∫ u, f (y,p u) ∂μ) x) =
    ∫ u, D (firstD f (x,p u)) ∂μ
  rw [(param_d s c μ x).fderiv,D.integral_comp_comm t]

lemma fixed_int {f : K → Two A} (s : Continuous f) (v : ∀ u, fixed (f u))
    (μ : Measure K) [IsFiniteMeasure μ] : fixed (∫ u, f u ∂μ) := by
  intro a b
  let E := ContinuousAlternatingMap.apply ℝ A ℂ (ι:=Fin 2)
  have i : Integrable f μ := integrable_compact s
  change E ![Complex.I • a,Complex.I • b] (∫ u, f u ∂μ) = E ![a,b] (∫ u, f u ∂μ)
  rw [← (E _).integral_comp_comm i,← (E _).integral_comp_comm i]
  exact integral_congr_ae (Eventually.of_forall fun u => v u a b)

lemma under_d {f : A × G → A [⋀^Fin m]→L[ℝ] ℂ} (s : ContDiff ℝ ∞ f)
    (c : Continuous p) (x : A) :
    Continuous (fun u => extDeriv (fun y => f (y,p u)) x) :=
  (ContinuousAlternatingMap.alternatizeUncurryFinCLM (n:=m) ℝ A ℂ).continuous.comp
    ((smooth_firstD s).continuous.comp (continuous_const.prodMk c))

end
end LocalMean

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function ComplexDirection ScalarDisk WeakClosed MeasureTheory
open scoped Topology ContDiff BigOperators
namespace LocalMean
noncomputable section
variable {A K : Type} [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
    [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [OpensMeasurableSpace K]
    {μ : Measure K} [IsProbabilityMeasure μ] {p : K → A}
    {B : AmbientForm A 2}

def smoothPart (μ : Measure K) (p : K → A) (B : AmbientForm A 2) (x : A) : Two A :=
  ∫ u, around B (p u) x ∂μ

def lower (μ : Measure K) (p : K → A) (B : AmbientForm A 2) (x : A) : OneF A :=
  ∫ u, primitive B (p u) x ∂μ

lemma smooth_lower (s : ContDiff ℝ ∞ B) (c : Continuous p) (μ : Measure K)
    [IsFiniteMeasure μ] : ContDiff ℝ ∞ (lower μ p B) :=
  param_smooth (joint_primitive s) c μ

lemma integrate_fixed (U : A × A → Two A) (V : A × A → OneF A)
    (s : ContDiff ℝ ∞ U) (r : ContDiff ℝ ∞ V)
    (c : Continuous p) (μ : Measure K) [IsProbabilityMeasure μ] (x : A) (b : Two A)
    (z : ∀ u, fixed (U (x,p u) - b - extDeriv (fun y => V (y,p u)) x)) :
    fixed ((∫ u, U (x,p u) ∂μ) - b - extDeriv (fun y => ∫ u, V (y,p u) ∂μ) x) := by
  let a := fun u => U (x,p u)
  let d := fun u => extDeriv (fun y => V (y,p u)) x
  have ca : Continuous a := s.continuous.comp (continuous_const.prodMk c)
  have cd : Continuous d := under_d r c x
  have cc : Continuous (fun u => a u - b) := ca.sub continuous_const
  have t := fixed_int (cc.sub cd) z μ
  rw [d_int r c μ x]
  change fixed (∫ u, (a u - b) - d u ∂μ) at t
  rw [integral_sub (integrable_compact cc) (integrable_compact cd),
    integral_sub (integrable_compact ca) (integrable_const _),integral_const,
    probReal_univ,one_smul] at t
  exact t

theorem integral_correction (s : ContDiff ℝ ∞ B) (c : Continuous p) (μ : Measure K)
    [IsProbabilityMeasure μ] (x : A)
    (v : ∀ u, ∀ r ∈ Icc (0:ℝ) 1, ∀ t, valid B (radial x (p u) r t)) :
    fixed (smoothPart μ p B x - B x - extDeriv (lower μ p B) x) := by
  have e := integrate_fixed _ _ (joint_mean s) (joint_primitive s) c μ x (B x)
    (fun u => curl_test s x _ (v u))
  exact e
end
end LocalMean

end

section

open OMA.S_wp_hodge_conjecture MeasureTheory Function Set Filter Metric
open scoped ContDiff BigOperators Topology ENNReal
namespace LocalMean
noncomputable section

structure Weight (A : Type) [NormedAddCommGroup A] [NormedSpace ℂ A]
    [MeasureSpace A] (ε : ℝ) where
  f : A → ℝ
  sm : ContDiff ℝ ∞ f
  nn : ∀ x, 0 ≤ f x
  sub : ∀ x, ε < ‖x‖ → f x = 0
  rad : ∀ z : ℂ, ‖z‖ = 1 → ∀ x, f (z • x) = f x
  mass : (∫ x, f x) = 1

theorem exists_weight (d : ℕ) {ε : ℝ} (e : 0 < ε) :
    Nonempty (Weight (HChartSpace d) ε) := by
  let a := fun x : HChartSpace d => ∑ i, Complex.normSq (x i)
  have sa : ContDiff ℝ ∞ a := by
    apply ContDiff.sum
    intro i _
    have c := contDiff_apply (n:=∞) ℝ ℂ i
    have r := Complex.reCLM.contDiff.comp c
    have t := Complex.imCLM.contDiff.comp c
    exact (r.mul r).add (t.mul t)
  let b := fun x => Real.smoothTransition (1 - a x / ε^2)
  have sb : ContDiff ℝ ∞ b :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub (sa.div_const _))
  have out (x) (h : ε < ‖x‖) : b x = 0 := by
    apply Real.smoothTransition.zero_of_nonpos
    rw [sub_nonpos,le_div_iff₀ (pow_pos e _),one_mul]
    by_contra! r
    apply not_le.mpr h
    rw [pi_norm_le_iff_of_nonneg e.le]
    intro i
    have p : Complex.normSq (x i) ≤ a x := Finset.single_le_sum
      (f:=fun j => Complex.normSq (x j)) (fun j _ => Complex.normSq_nonneg _) (Finset.mem_univ i)
    rw [Complex.normSq_eq_norm_sq] at p
    nlinarith [norm_nonneg (x i)]
  have kb : HasCompactSupport b := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 ε)
    intro x m
    rw [mem_closedBall,dist_zero_right]
    exact le_of_not_gt fun h => m (out x h)
  let M := ∫ x, b x
  have nn (x) : 0 ≤ b x := Real.smoothTransition.nonneg _
  have pm : 0 < M := sb.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    kb nn (x:=0) (by simp [b,a])
  refine ⟨fun x => M⁻¹ * b x,contDiff_const.mul sb,
    fun x => mul_nonneg (inv_nonneg.mpr pm.le) (nn x),?_,?_,?_⟩
  · intro x h
    rw [out x h,mul_zero]
  · intro z hz x
    have h : a (z • x) = a x := by
      apply Finset.sum_congr rfl
      intro i _
      simp [Pi.smul_apply,smul_eq_mul,Complex.normSq_eq_norm_sq,norm_mul,hz]
    simp only [b,h]
  · rw [integral_const_mul]
    exact inv_mul_cancel₀ pm.ne'

end
end LocalMean

end

section

open OMA.S_wp_hodge_conjecture MeasureTheory Function Set Filter Metric
open scoped ContDiff BigOperators Topology ENNReal
namespace LocalMean
noncomputable section
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [FiniteDimensional ℂ A] [MeasureSpace A] [BorelSpace A] [Measure.IsAddHaarMeasure (volume : Measure A)]
    {ε : ℝ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

abbrev BallK (A : Type) [NormedAddCommGroup A] (ε : ℝ) :=
  ↥(closedBall (0:A) ε)

def Weight.measure (w : Weight A ε) : Measure (BallK A ε) :=
  (volume : Measure A).comap (Subtype.val : BallK A ε → A) |>.withDensity
    (fun h => ENNReal.ofReal (w.f h.val))

lemma Weight.formula (w : Weight A ε) (f : A → F) :
    (∫ h : BallK A ε, f h.val ∂w.measure) = ∫ h, w.f h • f h := by
  have m : Measurable (fun h : BallK A ε => ENNReal.ofReal (w.f h.val)) :=
    (w.sm.continuous.comp continuous_subtype_val).measurable.ennreal_ofReal
  rw [Weight.measure,integral_withDensity_eq_integral_toReal_smul m
      (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (w.nn _)]
  rw [integral_subtype_comap measurableSet_closedBall (fun z => w.f z • f z)]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  rw [mem_closedBall,dist_zero_right,not_le] at hx
  rw [w.sub x hx,zero_smul]

instance (w : Weight A ε) : IsProbabilityMeasure w.measure := by
  constructor
  apply (ENNReal.toReal_eq_one_iff _).mp
  have e := w.formula (fun _ => (1:ℝ))
  simpa [integral_const,Measure.real,smul_eq_mul,w.mass] using e

lemma rotate_integral (t : ℂ) (ht : ‖t‖ = 1) (g : A → F) (c : Continuous g) :
    (∫ x, g (t • x)) = ∫ x, g x := by
  let L := (t • (LinearMap.id : A →ₗ[ℂ] A)).restrictScalars ℝ
  have d : LinearMap.det L = 1 := DensityPair.real_det t ht
  have m : Measure.map L (volume : Measure A) = volume := by
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar _ (f:=L) (by rw [d];exact one_ne_zero),d]
    simp
  have a := integral_map (L.continuous_of_finiteDimensional.measurable.aemeasurable
    (μ:=(volume : Measure A))) (f:=g) c.aestronglyMeasurable
  rw [m] at a
  exact a.symm

lemma Weight.rotation (w : Weight A ε) (t : ℂ) (ht : ‖t‖ = 1) (g : A → F) (c : Continuous g) :
    (∫ x : BallK A ε, g (t • x.val) ∂w.measure) = ∫ x, w.f x • g x := by
  rw [w.formula (fun x => g (t • x))]
  have r := rotate_integral t ht (fun x => w.f x • g x) (w.sm.continuous.smul c)
  simp only [w.rad t ht] at r
  exact r

end
end LocalMean

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function ComplexDirection ScalarDisk MeasureTheory Metric
open scoped Topology ContDiff BigOperators
namespace LocalMean
noncomputable section
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
    [MeasureSpace A] [BorelSpace A] [Measure.IsAddHaarMeasure (volume : Measure A)]
    {ε : ℝ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
local instance finiteOfHlTrial {l r : ℝ} : IsFiniteMeasure (measureSeg l r) := ScalarDisk.segFinite

def convolve (w : Weight A ε) (g : A → F) (x : A) : F :=
  ∫ y, w.f (y-x) • g y

lemma convolve_eq (w : Weight A ε) (g : A → F) (x : A) :
    convolve w g x = ∫ h, w.f h • g (x+h) := by
  unfold convolve
  have r := integral_add_left_eq_self (μ:=(volume : Measure A)) (fun y => w.f (y-x) • g y) x
  simpa only [add_sub_cancel_left] using r.symm

lemma circle_mean (w : Weight A ε) (g : A → F) (sg : Continuous g) (x : A) :
    (∫ h : BallK A ε, (tau⁻¹ • ∫ t in 0..tau, g (radial x h.val 1 t)) ∂w.measure) =
      convolve w g x := by
  let f := fun (h : BallK A ε) (t : Icc (0:ℝ) tau) => g (radial x h.val 1 t.val)
  have c : Continuous (uncurry f) :=
    sg.comp (continuous_const.add (continuous_const.smul
      ((smooth_turn.continuous.comp (continuous_subtype_val.comp continuous_snd)).smul
      (continuous_subtype_val.comp continuous_fst))))
  let ν := measureSeg 0 tau
  have s : Integrable (uncurry f) (w.measure.prod (measureSeg 0 tau)) := integrable_compact c
  have e (t : Icc (0:ℝ) tau) : (∫ h, f h t ∂w.measure) = convolve w g x := by
    rw [convolve_eq]
    simp only [f,radial,one_smul]
    exact w.rotation (turn t.val) (norm_turn _) (fun h => g (x+h))
      (sg.comp (continuous_const.add continuous_id))
  simp_rw [int_as tau_pos.le]
  rw [integral_smul]
  change tau⁻¹ • (∫ h, ∫ t, f h t ∂measureSeg 0 tau ∂w.measure) = _
  rw [integral_integral_swap s]
  simp_rw [e]
  rw [← int_as tau_pos.le (fun _ => convolve w g x),intervalIntegral.integral_const,
    sub_zero,inv_smul_smul₀ tau_pos.ne']

lemma mean_is_convolution (w : Weight A ε) (g : AmbientForm A 2) (sg : Continuous g) :
    smoothPart w.measure Subtype.val g = convolve w g :=
  funext (circle_mean w g sg)

theorem constant_correction (w : Weight A ε) (g : AmbientForm A 2) (sg : ContDiff ℝ ∞ g)
    (x : A) (v : ∀ y ∈ closedBall x ε, valid g y) :
    fixed (convolve w g x - g x - extDeriv (lower w.measure Subtype.val g) x) := by
  rw [← mean_is_convolution _ _ sg.continuous]
  apply integral_correction sg continuous_subtype_val
  intro u r mr t
  apply v
  rw [mem_closedBall,radial,dist_eq_norm,add_sub_cancel_left,norm_smul,norm_smul,
    norm_turn,one_mul,Real.norm_eq_abs,abs_of_nonneg mr.1]
  have he : ‖u.val‖ ≤ ε := by simpa only [mem_closedBall,dist_zero_right] using u.property
  exact (mul_le_of_le_one_left (norm_nonneg _) mr.2).trans he

end
end LocalMean

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function ComplexDirection ScalarDisk MeasureTheory Metric
open scoped Topology ContDiff BigOperators
namespace LocalMean
noncomputable section
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
    [MeasureSpace A] [BorelSpace A] [Measure.IsAddHaarMeasure (volume : Measure A)]
    {ε : ℝ}
local instance finiteOfHmTrial {l r : ℝ} : IsFiniteMeasure (measureSeg l r) := ScalarDisk.segFinite

abbrev Tube (A : Type) [NormedAddCommGroup A] (ε : ℝ) :=
  BallK A ε × (Icc (0:ℝ) 1 × Icc (0:ℝ) tau)

def tube (w : Weight A ε) : Measure (Tube A ε) :=
  w.measure.prod ((measureSeg 0 1).prod (measureSeg 0 tau))

instance (w : Weight A ε) : IsFiniteMeasure (tube w) := by
  unfold tube
  infer_instance

def shift (u : Tube A ε) : A := u.2.1.val • turn u.2.2.val • u.1.val

lemma shift_cont : Continuous (shift : Tube A ε → A) :=
  (continuous_subtype_val.comp continuous_snd.fst).smul
    ((smooth_turn.continuous.comp (continuous_subtype_val.comp continuous_snd.snd)).smul
      (continuous_subtype_val.comp continuous_fst))

lemma shift_bound (u : Tube A ε) : ‖shift u‖ ≤ ε := by
  rw [shift,norm_smul,norm_smul,norm_turn,one_mul,Real.norm_eq_abs,abs_of_nonneg u.2.1.property.1]
  have he : ‖u.1.val‖ ≤ ε := by simpa only [mem_closedBall,dist_zero_right] using u.1.property
  exact (mul_le_of_le_one_left (norm_nonneg _) u.2.1.property.2).trans he

def symbol (u : Tube A ε) : Two A →L[ℂ] OneF A :=
  tau⁻¹ • hom u.1.val (turn u.2.2.val)

lemma symbol_cont : Continuous (symbol : Tube A ε → Two A →L[ℂ] OneF A) :=
  ((hom_sm (A:=A)).continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
    (smooth_turn.continuous.comp (continuous_subtype_val.comp continuous_snd.snd)))).const_smul tau⁻¹

def transport (w : Weight A ε) (B : AmbientForm A 2) (x : A) : OneF A :=
  ∫ u, symbol u (B (x+shift u)) ∂tube w

lemma transport_eq (w : Weight A ε) (B : AmbientForm A 2) (s : Continuous B) :
    transport w B = lower w.measure Subtype.val B := by
  funext x
  let f := fun u : Tube A ε => symbol u (B (x+shift u))
  have c : Continuous f := symbol_cont.clm_apply (s.comp (continuous_const.add shift_cont))
  change (∫ u, f u ∂tube w) = _
  rw [tube,integral_prod _ (integrable_compact c),lower]
  apply integral_congr_ae
  filter_upwards with h
  have d : Continuous (fun q => f (h,q)) := c.comp (continuous_const.prodMk continuous_id)
  rw [integral_prod _ (integrable_compact d),primitive]
  simp only [int_as zero_le_one,int_as tau_pos.le]
  change (∫ r : Icc (0:ℝ) 1, ∫ t : Icc (0:ℝ) tau, tau⁻¹ •
    radialForm B h.val x r.val t.val ∂measureSeg 0 tau ∂measureSeg 0 1) = _
  simp_rw [integral_smul]

end
end LocalMean

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function Metric MeasureTheory
open ComplexDirection ScalarDisk WeakClosed LocalMean LocalPotential GraphTransfer
open scoped ContDiff Topology BigOperators
namespace LocalPatch
noncomputable section

variable {A E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup A] [NormedSpace ℝ A]

abbrev AltF (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (m : ℕ) :=
  E [⋀^Fin m]→L[ℝ] ℂ

def lift (m : ℕ) (q : E → A) (y : E) : AltF A m →L[ℂ] AltF E m where
  toFun b := b.compContinuousLinearMap (fderiv ℝ q y)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (ContinuousAlternatingMap.compContinuousLinearMapCLM (ι:=Fin m)
    (F:=ℂ) (fderiv ℝ q y)).continuous

lemma lift_sm [FiniteDimensional ℝ E] [FiniteDimensional ℝ A]
    {q : E → A} (s : ContDiff ℝ ∞ q) (m : ℕ) : ContDiff ℝ ∞ (lift m q) := by
  let : FiniteDimensional ℝ (AltF A m) := finite_forms m
  let : FiniteDimensional ℝ (AltF E m) := finite_forms m
  apply columns
  intro b
  exact back_smooth s (a:=fun _ => b) contDiff_const

open ContinuousAlternatingMap in
def wedge (L : E →L[ℝ] ℝ) : OneF E →L[ℂ] Two E where
  toFun b := alternatizeUncurryFin (L.smulRight b)
  map_add' a b := by
    rw [← alternatizeUncurryFin_add]
    congr 1
    exact ContinuousLinearMap.ext fun v => smul_add (L v) a b
  map_smul' c b := by
    change _ = c • _
    rw [← alternatizeUncurryFin_smul]
    congr 1
    exact ContinuousLinearMap.ext fun v => smul_comm (L v) c b
  cont := (alternatizeUncurryFinCLM (n:=1) ℝ E ℂ).continuous.comp
    (ContinuousLinearMap.smulRightL ℝ E (OneF E) L).continuous

lemma wedge_sm [FiniteDimensional ℝ E] {χ : E → ℝ} (s : ContDiff ℝ ∞ χ) :
    ContDiff ℝ ∞ (fun y => wedge (fderiv ℝ χ y)) := by
  let : FiniteDimensional ℝ (OneF E) := finite_forms 1
  let : FiniteDimensional ℝ (Two E) := finite_forms 2
  apply columns
  intro b
  have h : (fun y => wedge (fderiv ℝ χ y) b) =
      extDeriv (fun y => χ y • b) := by
    funext y
    exact congrArg ContinuousAlternatingMap.alternatizeUncurryFin
      (fderiv_smul_const (s.differentiable (by simp) y) b).symm
  rw [h]
  exact ext_sm (s.smul contDiff_const)

lemma wedge_zero (b : OneF E) : wedge 0 b = 0 := by
  change ContinuousAlternatingMap.alternatizeUncurryFin ((0 : E →L[ℝ] ℝ).smulRight b) = _
  rw [show (0 : E →L[ℝ] ℝ).smulRight b = 0 from
    ContinuousLinearMap.ext fun x => zero_smul ℝ b]
  exact map_zero (ContinuousAlternatingMap.alternatizeUncurryFinCLM (n:=1) ℝ E ℂ)

lemma product_rule {χ : E → ℝ} {B : AmbientForm E 1}
    (s : ContDiff ℝ ∞ χ) (r : ContDiff ℝ ∞ B) (y : E) :
    extDeriv (fun x => χ x • B x) y =
      χ y • extDeriv B y + wedge (fderiv ℝ χ y) (B y) := by
  rw [extDeriv, fderiv_fun_smul (s.differentiable (by simp) y)
    (r.differentiable (by simp) y),ContinuousAlternatingMap.alternatizeUncurryFin_add,
    ContinuousAlternatingMap.alternatizeUncurryFin_smul]
  rfl

end
end LocalPatch

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function Metric MeasureTheory
open ComplexDirection ScalarDisk WeakClosed LocalMean LocalPotential GraphTransfer
open scoped ContDiff Topology BigOperators
namespace LocalPatch
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)} [CompactSpace ↥X]
    {C : Chart X d} {ε : ℝ}

structure Window (C : Chart X d) (ε : ℝ) where
  pos : 0 < ε
  χ : HSpace n → ℝ
  sm : ContDiff ℝ ∞ χ
  sub : tsupport χ ⊆ C.V
  cut : HChartSpace d → ℝ
  sc : ContDiff ℝ ∞ cut
  inside : tsupport cut ⊆ C.U
  cp : HasCompactSupport cut
  fill : ∀ y ∈ X ∩ tsupport χ, ∀ x ∈ closedBall (C.Q y) ε, cut =ᶠ[𝓝 x] fun _ => 1

def restrictX (X : Set (HSpace n)) (a : AmbientForm (HSpace n) 2)
    (h : ContDiff ℝ ∞ a) : WeakClosed.Field X :=
  ⟨a ∘ Subtype.val,h.continuous.comp continuous_subtype_val⟩

variable (W : Window C ε)

def guard (w : WeakClosed.Field X) (x : HChartSpace d) : Two (HChartSpace d) :=
  W.cut x • raw C w x

lemma guard_cont : Continuous (uncurry (guard W)) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  by_cases ht : t.2 ∈ tsupport W.cut
  · exact (W.sc.continuous.comp continuous_snd).continuousAt.smul
      ((raw_cont C).continuousAt
        ((isOpen_univ.prod C.hol.1).mem_nhds ⟨mem_univ _,W.inside ht⟩))
  · have z : uncurry (guard W) =ᶠ[𝓝 t] (fun _ => 0) := by
      filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
        ((isClosed_tsupport W.cut).isOpen_compl.mem_nhds ht)] with u hu
      change W.cut u.2 • raw C u.1 u.2 = 0
      rw [image_eq_zero_of_notMem_tsupport hu]
      exact zero_smul ℝ (raw C u.1 u.2)
    exact continuousAt_const.congr z.symm

lemma guard_one (w : WeakClosed.Field X) : Continuous (guard W w) :=
  (guard_cont W).comp (continuous_const.prodMk continuous_id)

lemma guard_eq {a : AmbientForm (HSpace n) 2} (s : ContDiff ℝ ∞ a) :
    guard W (restrictX X a s) = fun x => W.cut x • back C.P a x := by
  funext x
  unfold guard
  by_cases h : x ∈ tsupport W.cut
  · unfold raw back
    rw [at_mem _ (C.map_mem (W.inside h)).1]
    rfl
  · rw [image_eq_zero_of_notMem_tsupport h]
    exact (zero_smul ℝ (raw C (restrictX X a s) x)).trans (zero_smul ℝ (back C.P a x)).symm

lemma guard_sm {a : AmbientForm (HSpace n) 2} (s : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ (guard W (restrictX X a s)) := by
  rw [guard_eq W s]
  exact W.sc.smul (back_smooth C.sm s)

omit [CompactSpace ↥X] in
lemma inside_ball {y : HSpace n} (m : y ∈ X ∩ tsupport W.χ)
    {x} (h : x ∈ closedBall (C.Q y) ε) : x ∈ C.U := by
  apply W.inside
  apply subset_tsupport W.cut
  exact show W.cut x ≠ 0 by rw [(W.fill y m x h).self_of_nhds]; exact one_ne_zero

lemma guard_near {y : HSpace n} (m : y ∈ X ∩ tsupport W.χ)
    {x} (h : x ∈ closedBall (C.Q y) ε)
    {a : AmbientForm (HSpace n) 2} (s : ContDiff ℝ ∞ a) :
    guard W (restrictX X a s) =ᶠ[𝓝 x] back C.P a := by
  rw [guard_eq W s]
  filter_upwards [W.fill y m x h] with u hu
  rw [hu,one_smul]

end
end LocalPatch

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function Metric MeasureTheory
open ComplexDirection ScalarDisk WeakClosed LocalMean LocalPotential GraphTransfer
open scoped ContDiff Topology BigOperators
namespace LocalPatch
noncomputable section

variable {W A K F G : Type} [TopologicalSpace W] [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [OpensMeasurableSpace K]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup A] [NormedSpace ℝ A]

lemma joint_integral {f : W → K → F} (c : Continuous (uncurry f)) (μ : Measure K)
    [IsFiniteMeasure μ] : Continuous (fun y => ∫ t, f y t ∂μ) := by
  apply continuousOn_univ.mp
  exact continuousOn_integral_of_compact_support (f:=f) (k:=univ) isCompact_univ c.continuousOn
    (by intro _ _ _ he; exact (he (mem_univ _)).elim)

lemma on_compact [MeasureSpace A] [BorelSpace A]
    [IsFiniteMeasureOnCompacts (volume : Measure A)] [FiniteDimensional ℝ A] [CompleteSpace F]
    {T : Set A} (k : IsCompact T) {f : A × G → F} (s : ContDiff ℝ ∞ f)
    {a : A → G} (c : Continuous a)
    (z : ∀ x y, y ∉ T → f (x,a y) = 0) :
    ContDiff ℝ ∞ (fun x => ∫ y, f (x,a y)) := by
  let μ := (volume : Measure A).comap (Subtype.val : ↥T → A)
  letI : IsFiniteMeasure μ := by
    constructor
    unfold μ
    rw [(MeasurableEmbedding.subtype_coe k.measurableSet).comap_apply]
    apply lt_of_le_of_lt _ (k.measure_lt_top (μ:=volume))
    apply measure_mono
    rintro _ ⟨v,_,rfl⟩
    exact v.property
  letI : CompactSpace ↥T := isCompact_iff_compactSpace.mp k
  have e : (fun x => ∫ y, f (x,a y)) =
      (fun x => ∫ y : ↥T, f (x,a y.val) ∂μ) := by
    funext x
    unfold μ
    rw [integral_subtype_comap k.measurableSet (fun y => f (x,a y))]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero (z x)).symm
  rw [e]
  exact param_smooth s (c.comp continuous_subtype_val) μ

lemma kernel_smooth [MeasureSpace A] [BorelSpace A]
    [IsFiniteMeasureOnCompacts (volume : Measure A)] [FiniteDimensional ℝ A] [CompleteSpace F]
    {g : A → F} (c : Continuous g) (k : HasCompactSupport g)
    {f : A → ℝ} (s : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun x => ∫ y, f (y-x) • g y) := by
  let h := fun q : A × (A × F) => f (q.2.1-q.1) • q.2.2
  have dh : ContDiff ℝ ∞ h :=
    (s.comp ((contDiff_fst.comp contDiff_snd).sub contDiff_fst)).smul
      (contDiff_snd.comp contDiff_snd)
  refine on_compact (T:=tsupport g) k dh (continuous_id.prodMk c) ?_
  intro x y hy
  change f (y-x) • g y = 0
  rw [image_eq_zero_of_notMem_tsupport hy,smul_zero]

end
end LocalPatch

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function Metric MeasureTheory
open ComplexDirection ScalarDisk WeakClosed LocalMean LocalPotential GraphTransfer
open scoped ContDiff Topology BigOperators
namespace LocalPatch
noncomputable section


variable {K E F : Type} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [OpensMeasurableSpace K]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]

def integrated (μ : Measure K) [IsFiniteMeasure μ] (L : K → E →L[ℂ] F)
    (c : Continuous (fun p : E × K => L p.2 p.1)) : E →L[ℂ] F where
  toFun w := ∫ u, L u w ∂μ
  map_add' w v := by
    simp_rw [map_add]
    have a (x : E) : Continuous (fun u => L u x) :=
      c.comp (continuous_const.prodMk continuous_id)
    exact integral_add (integrable_compact (a w)) (integrable_compact (a v))
  map_smul' z w := by
    simp_rw [map_smul]
    exact integral_smul z _
  cont := joint_integral (f:=fun w u => L u w) c μ

variable {n d : ℕ} {X : Set (HSpace n)} [CompactSpace ↥X]
    {C : Chart X d} {ε : ℝ}

variable (W : Window C ε)
def readAt (x : HChartSpace d) : WeakClosed.Field X →L[ℂ] Two (HChartSpace d) where
  toFun w := guard W w x
  map_add' w v := by
    by_cases m : x ∈ tsupport W.cut
    · have h := (C.map_mem (W.inside m)).1
      have e : raw C (w+v) x = raw C w x + raw C v x := by
        unfold raw back
        rw [at_mem (w+v) h,at_mem w h,at_mem v h]
        rfl
      unfold guard
      rw [e]
      exact smul_add (W.cut x) (raw C w x) (raw C v x)
    · simp only [guard,image_eq_zero_of_notMem_tsupport m]
      exact (zero_smul ℝ (raw C (w+v) x)).trans ((zero_add _).symm.trans
        (congrArg₂ (· + ·) (zero_smul ℝ (raw C w x)).symm (zero_smul ℝ (raw C v x)).symm))
  map_smul' z w := by
    by_cases m : x ∈ tsupport W.cut
    · have h := (C.map_mem (W.inside m)).1
      change W.cut x • raw C (z • w) x = z • W.cut x • raw C w x
      rw [smul_comm z]
      congr 1
      unfold raw back
      rw [at_mem _ h,at_mem w h]
      rfl
    · change W.cut x • raw C (z • w) x = z • W.cut x • raw C w x
      rw [image_eq_zero_of_notMem_tsupport m]
      exact (zero_smul ℝ (raw C (z • w) x)).trans
        ((smul_zero z).symm.trans (congrArg (z • ·) (zero_smul ℝ (raw C w x)).symm))
  cont := (guard_cont W).comp (continuous_id.prodMk continuous_const)


end
end LocalPatch

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function Metric MeasureTheory
open ComplexDirection ScalarDisk WeakClosed LocalMean LocalPotential GraphTransfer
open scoped ContDiff Topology BigOperators
namespace LocalPatch
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)} [CompactSpace ↥X]
    {C : Chart X d} {ε : ℝ}

variable (W : Window C ε) (ρ : Weight (HChartSpace d) ε)

lemma reading {Y : Type} [TopologicalSpace Y] {x : Y → HChartSpace d}
    {v : Y → WeakClosed.Field X} (cx : Continuous x) (cv : Continuous v) :
    Continuous (fun z => readAt W (x z) (v z)) := by
  change Continuous (fun z => guard W (v z) (x z))
  exact (guard_cont W).comp (cv.prodMk cx)

lemma symbol_read {Y : Type} [TopologicalSpace Y] {x : Y → HChartSpace d}
    {v : Y → WeakClosed.Field X} {t : Y → Tube (HChartSpace d) ε}
    (cx : Continuous x) (cv : Continuous v) (ct : Continuous t) :
    Continuous (fun z => symbol (t z) (readAt W (x z+shift (t z)) (v z))) := by
  exact (symbol_cont.comp ct).clm_apply (reading W (cx.add (shift_cont.comp ct)) cv)

def avg (x : HChartSpace d) : WeakClosed.Field X →L[ℂ] Two (HChartSpace d) := by
  let L : BallK (HChartSpace d) ε → WeakClosed.Field X →L[ℂ] Two (HChartSpace d) :=
    fun h => readAt W (x+h.val)
  have c : Continuous (fun p : WeakClosed.Field X × BallK (HChartSpace d) ε => L p.2 p.1) := by
    exact reading W (x:=fun p : WeakClosed.Field X × BallK (HChartSpace d) ε => x+p.2.val)
      (v:=Prod.fst) (continuous_const.add (continuous_subtype_val.comp continuous_snd)) continuous_fst
  exact integrated (E:=WeakClosed.Field X) (F:=Two (HChartSpace d))
    (K:=BallK (HChartSpace d) ε) ρ.measure L c

def move (x : HChartSpace d) : WeakClosed.Field X →L[ℂ] OneF (HChartSpace d) := by
  let L : Tube (HChartSpace d) ε → WeakClosed.Field X →L[ℂ] OneF (HChartSpace d) :=
    fun h => (symbol h).comp (readAt W (x+shift h))
  have c : Continuous (fun p : WeakClosed.Field X × Tube (HChartSpace d) ε => L p.2 p.1) := by
    exact symbol_read W (Y:=WeakClosed.Field X × Tube (HChartSpace d) ε)
      (x:=fun _ => x) (t:=Prod.snd) (v:=Prod.fst)
      continuous_const continuous_fst continuous_snd
  exact integrated (E:=WeakClosed.Field X) (F:=OneF (HChartSpace d))
    (K:=Tube (HChartSpace d) ε) (tube ρ) L c

lemma avg_eq (w : WeakClosed.Field X) (x : HChartSpace d) :
    avg W ρ x w = convolve ρ (guard W w) x := by
  rw [convolve_eq]
  exact ρ.formula (fun h => guard W w (x+h))

lemma move_eq (w : WeakClosed.Field X) :
    (fun x => move W ρ x w) = lower ρ.measure Subtype.val (guard W w) :=
  by
    rw [← transport_eq ρ _ (guard_one W w)]
    rfl

lemma avg_cont : Continuous (fun r : WeakClosed.Field X × HChartSpace d => avg W ρ r.2 r.1) := by
  refine joint_integral
    (f:=fun (r : WeakClosed.Field X × HChartSpace d) (h : BallK (HChartSpace d) ε) =>
      guard W r.1 (r.2+h.val)) ?_ ρ.measure
  exact reading W ((continuous_snd.comp continuous_fst).add (continuous_subtype_val.comp continuous_snd))
    (continuous_fst.comp continuous_fst)

lemma move_cont : Continuous (fun r : WeakClosed.Field X × HChartSpace d => move W ρ r.2 r.1) := by
  refine joint_integral
    (f:=fun (r : WeakClosed.Field X × HChartSpace d) (h : Tube (HChartSpace d) ε) =>
      symbol h (guard W r.1 (r.2+shift h))) ?_ (tube ρ)
  exact symbol_read W (continuous_snd.comp continuous_fst)
    (continuous_fst.comp continuous_fst) continuous_snd

lemma avg_sm (w : WeakClosed.Field X) :
    ContDiff ℝ ∞ (fun x => avg W ρ x w) := by
  simp_rw [avg_eq]
  exact kernel_smooth (guard_one W w) (W.cp.smul_right (f':=raw C w)) ρ.sm

lemma move_sm {a : AmbientForm (HSpace n) 2} (s : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ (fun x => move W ρ x (restrictX X a s)) := by
  rw [move_eq]
  exact smooth_lower (guard_sm W s) continuous_subtype_val ρ.measure

end
end LocalPatch

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function Metric MeasureTheory
open ComplexDirection ScalarDisk WeakClosed LocalMean LocalPotential GraphTransfer
open scoped ContDiff Topology BigOperators
namespace LocalPatch
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)} [CompactSpace ↥X]
    {C : Chart X d} {ε : ℝ}
variable (W : Window C ε) (ρ : Weight (HChartSpace d) ε)

def bright (y : HSpace n) : Two (HChartSpace d) →L[ℂ] Two (HSpace n) :=
  W.χ y • lift 2 C.Q y

def rim (y : HSpace n) : OneF (HChartSpace d) →L[ℂ] Two (HSpace n) :=
  (wedge (fderiv ℝ W.χ y)).comp (lift 1 C.Q y)

lemma bright_sm : ContDiff ℝ ∞ (bright W) :=
  by
    let : FiniteDimensional ℝ (Two (HChartSpace d)) := finite_forms 2
    let : FiniteDimensional ℝ (Two (HSpace n)) := finite_forms 2
    apply columns
    intro b
    change ContDiff ℝ ∞ (fun y => W.χ y • lift 2 C.Q y b)
    exact W.sm.smul (back_smooth C.sq (a:=fun _ => b) contDiff_const)

lemma rim_sm : ContDiff ℝ ∞ (rim W) := by
  let : FiniteDimensional ℝ (OneF (HChartSpace d)) := finite_forms 1
  let : FiniteDimensional ℝ (Two (HSpace n)) := finite_forms 2
  apply columns
  intro b
  change ContDiff ℝ ∞ (fun y => wedge (fderiv ℝ W.χ y) (lift 1 C.Q y b))
  exact LocalSmoothing.field_app (B:=fun y => wedge (fderiv ℝ W.χ y))
    (g:=fun y => lift 1 C.Q y b) (wedge_sm W.sm) (back_smooth C.sq (a:=fun _ => b) contDiff_const)

def gather (L : ↥X → WeakClosed.Field X →L[ℂ] Two (HSpace n))
    (h : Continuous (fun p : WeakClosed.Field X × ↥X => L p.2 p.1)) :
    WeakClosed.Field X →L[ℂ] WeakClosed.Field X where
  toFun w := ⟨fun y => L y w,h.comp (continuous_const.prodMk continuous_id)⟩
  map_add' w v := ContinuousMap.ext fun y => map_add (L y) w v
  map_smul' z w := ContinuousMap.ext fun y => map_smul (L y) z w
  cont := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact h

def combine {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (q : HSpace n → HChartSpace d) (cq : Continuous q)
    (L : HSpace n → F →L[ℂ] Two (HSpace n)) (s : Continuous L)
    (B : HChartSpace d → WeakClosed.Field X →L[ℂ] F)
    (c : Continuous (fun p : WeakClosed.Field X × HChartSpace d => B p.2 p.1)) :
    WeakClosed.Field X →L[ℂ] WeakClosed.Field X := by
  let M : ↥X → WeakClosed.Field X →L[ℂ] Two (HSpace n) :=
    fun y => (L y.val).comp (B (q y.val))
  have ct : Continuous (fun p : WeakClosed.Field X × ↥X => M p.2 p.1) := by
    have a : Continuous (fun p : WeakClosed.Field X × ↥X => p.2.val) :=
      continuous_subtype_val.comp continuous_snd
    have b : Continuous (fun p : WeakClosed.Field X × ↥X => B (q p.2.val) p.1) :=
      c.comp (continuous_fst.prodMk (cq.comp a))
    exact (s.comp a).clm_apply b
  exact gather M ct

def smoothing : WeakClosed.Field X →L[ℂ] WeakClosed.Field X :=
  combine C.Q C.sq.continuous (bright W) (bright_sm W).continuous (avg W ρ) (avg_cont W ρ)

def edge : WeakClosed.Field X →L[ℂ] WeakClosed.Field X :=
  combine C.Q C.sq.continuous (rim W) (rim_sm W).continuous (move W ρ) (move_cont W ρ)

def multiply (χ : HSpace n → ℝ) (s : Continuous χ) :
    WeakClosed.Field X →L[ℂ] WeakClosed.Field X :=
  gather (fun y => χ y • ContinuousMap.evalCLM ℂ y)
    (((s.comp continuous_subtype_val).comp continuous_snd).smul continuous_eval)

def remainder : WeakClosed.Field X →L[ℂ] WeakClosed.Field X :=
  (ContinuousLinearMap.id ℂ _ - multiply W.χ W.sm.continuous) + edge W ρ

def patch : WeakClosed.Field X →L[ℂ] WeakClosed.Field X :=
  smoothing W ρ + remainder W ρ

lemma patch_apply (w : WeakClosed.Field X) (y : ↥X) :
    patch W ρ w y = bright W y (avg W ρ (C.Q y) w) +
      ((w y - W.χ y • w y) + rim W y (move W ρ (C.Q y) w)) := rfl

end
end LocalPatch

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function Metric MeasureTheory
open ComplexDirection ScalarDisk WeakClosed LocalMean LocalPotential GraphTransfer
open scoped ContDiff Topology BigOperators
namespace LocalPatch
noncomputable section

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℂ A]

lemma valid_germ {f g : AmbientForm A 2} {x : A}
    (s : f =ᶠ[𝓝 x] g) (h : valid g x) : valid f x := by
  intro R hr a b c
  have e (u v : A) : four (post R ∘ f) u v =ᶠ[𝓝 x] four (post R ∘ g) u v := by
    filter_upwards [s] with y hy
    simp only [four,coeff,Function.comp_apply,hy]
  unfold anti
  rw [(e b c).fderiv_eq,(e a c).fderiv_eq,(e a b).fderiv_eq]
  exact h R hr a b c

lemma fixed_smul {b : Two A} (h : fixed b) (t : ℝ) : fixed (t • b) := by
  intro v w
  exact congrArg (t • ·) (h v w)

lemma fixed_add {b c : Two A} (h : fixed b) (k : fixed c) : fixed (b+c) := by
  intro v w
  exact congrArg₂ (· + ·) (h v w) (k v w)

lemma fixed_sub {b c : Two A} (h : fixed b) (k : fixed c) : fixed (b-c) := by
  intro v w
  exact congrArg₂ (· - ·) (h v w) (k v w)

lemma fixed_null : fixed (0 : Two A) := fun _ _ => rfl

variable {n d : ℕ} {X : Set (HSpace n)}
    {C : Chart X d} {ε : ℝ}

variable {V : Set (HChartSpace d)} {g : HChartSpace d → (Fin (n+1) → ℂ)}
    {x : HChartSpace d}

lemma from_chart (C : Chart X d) (h : HolLiftInto X V g) (hx : x ∈ V)
    (hit : plot g x ∈ C.V) {b : Two (HChartSpace d)} (hb : fixed b) :
    fixed (lift 2 (plot g) x (lift 2 C.Q (plot g x) b)) := by
  let f := C.Q ∘ plot g
  have df : DifferentiableAt ℂ f x := transition C h hx hit
  have dp := (plot_smooth h x hx).differentiableAt (by simp)
  have e (v : HChartSpace d) :
      fderiv ℝ C.Q (plot g x) (fderiv ℝ (plot g) x v) = fderiv ℂ f x v := by
    have q := fderiv_comp x (C.sq.differentiable (by simp) _) dp
    exact DFunLike.congr_fun (q.symm.trans (df.hasFDerivAt.restrictScalars ℝ).fderiv) v
  intro v w
  change (b.compContinuousLinearMap (fderiv ℝ C.Q (plot g x))).compContinuousLinearMap
    (fderiv ℝ (plot g) x) _ = (b.compContinuousLinearMap (fderiv ℝ C.Q (plot g x))).compContinuousLinearMap
    (fderiv ℝ (plot g) x) _
  simp only [pair_eq,e,map_smul]
  exact hb _ _

lemma cancel_chart (C : Chart X d) (h : HolLiftInto X V g) (hx : x ∈ V)
    (hit : plot g x ∈ C.V) (a : AmbientForm (HSpace n) 2) :
    lift 2 (plot g) x (lift 2 C.Q (plot g x) (back C.P a (C.Q (plot g x)))) =
      back (plot g) a x := by
  have m : plot g x ∈ X := (h.2.2 x hx).2
  apply ContinuousAlternatingMap.ext
  intro v
  change a (C.P (C.Q (plot g x))) (fun i => direct C (plot g x)
    (fderiv ℝ (plot g) x (v i))) = a (plot g x) (fun i => fderiv ℝ (plot g) x (v i))
  rw [(C.right _ ⟨m,hit⟩).2]
  simp_rw [direct_id C h hx hit]

end
end LocalPatch

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function Metric MeasureTheory
open ComplexDirection ScalarDisk WeakClosed LocalMean LocalPotential GraphTransfer
open scoped ContDiff Topology BigOperators
namespace LocalPatch
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)} [CompactSpace ↥X]
    {C : Chart X d} {ε : ℝ}
variable (W : Window C ε) (ρ : Weight (HChartSpace d) ε)

variable {I : Submodule ℂ (WeakClosed.Field X)}

lemma guarded_valid (hi : correction X d I)
    {a : AmbientForm (HSpace n) 2} (s : ContDiff ℝ ∞ a)
    (h : (∀ y ∈ X, extDeriv a y = 0) ∨ restrictX X a s ∈ I.topologicalClosure)
    {y : HSpace n} (hy : y ∈ X ∩ tsupport W.χ)
    {x : HChartSpace d} (hx : x ∈ closedBall (C.Q y) ε) :
    valid (guard W (restrictX X a s)) x := by
  refine valid_germ (guard_near W hy hx s) ?_
  intro R _
  rcases h with h|h
  · exact chart_closed s h C R x (inside_ball W hy hx)
  · exact closed_limit hi s h C R x (inside_ball W hy hx)

omit [CompactSpace ↥X] in
lemma guarded_mixed {w : WeakClosed.Field X} (h : mixed w d) (x : HChartSpace d) :
    fixed (guard W w x) := by
  by_cases m : x ∈ tsupport W.cut
  · apply fixed_smul
    unfold raw
    rw [back_eq _ (C.agrees (W.inside m))]
    exact h _ _ C.hol _ (W.inside m)
  · have e : guard W w x = 0 := by
      rw [guard,image_eq_zero_of_notMem_tsupport m]
      exact zero_smul ℝ (raw C w x)
    rw [e]
    exact fixed_null

lemma mixed_part {w : WeakClosed.Field X} (h : mixed w d) (x : HChartSpace d) :
    transport ρ (guard W w) x = 0 := by
  rw [transport]
  have e : (fun u : Tube (HChartSpace d) ε => symbol u (guard W w (x+shift u))) = 0 := by
    funext u
    change tau⁻¹ • hom u.1.val (turn u.2.2.val) (guard W w (x+shift u)) =
      (0 : OneF (HChartSpace d))
    rw [h_zero _ (guarded_mixed W h _)]
    apply ContinuousAlternatingMap.ext
    intro v
    change tau⁻¹ • (0 : ℂ) = 0
    simp
  rw [e]; exact integral_zero (Tube (HChartSpace d) ε) (OneF (HChartSpace d))

lemma mixed_mem (hi : correction X d I) {w : WeakClosed.Field X}
    (h : mixed w d) : w ∈ I := by
  refine (hi w).mpr ⟨0,contDiff_const,?_⟩
  intro V g liftg u hu
  have e : extDeriv (0 : AmbientForm (HSpace n) 1) = 0 := by
    funext y
    rw [extDeriv, fderiv_zero, Pi.zero_apply]
    exact map_zero (ContinuousAlternatingMap.alternatizeUncurryFinCLM (n:=1) ℝ (HSpace n) ℂ)
  rw [e,show back (plot g) (0 : AmbientForm (HSpace n) 2) u = 0 from rfl,sub_zero]
  exact h V g liftg u hu

end
end LocalPatch

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function Metric MeasureTheory
open ComplexDirection ScalarDisk WeakClosed LocalMean LocalPotential GraphTransfer
open scoped ContDiff Topology BigOperators
namespace LocalPatch
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)} [CompactSpace ↥X]
    {C : Chart X d} {ε : ℝ}
variable (W : Window C ε) (ρ : Weight (HChartSpace d) ε)


def primitiveField (w : WeakClosed.Field X) : AmbientForm (HSpace n) 1 :=
  fun y => W.χ y • back C.Q (fun x => move W ρ x w) y

lemma primitiveField_sm {a : AmbientForm (HSpace n) 2} (s : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ (primitiveField W ρ (restrictX X a s)) :=
  W.sm.smul (back_smooth C.sq (move_sm W ρ s))

lemma d_primitiveField (w : WeakClosed.Field X)
    (s : ContDiff ℝ ∞ (fun x => move W ρ x w)) (y : HSpace n) :
    extDeriv (primitiveField W ρ w) y =
      W.χ y • lift 2 C.Q y (extDeriv (fun x => move W ρ x w) (C.Q y))
      + rim W y (move W ρ (C.Q y) w) := by
  unfold primitiveField
  rw [product_rule W.sm (back_smooth C.sq s)]
  have q : extDeriv (back C.Q (fun x => move W ρ x w)) y =
      back C.Q (extDeriv (fun x => move W ρ x w)) y :=
    extDeriv_pullback (s.differentiable (by simp) _) (contDiff_infty.mp C.sq 2).contDiffAt (by simp)
  rw [q]
  rfl

lemma algebra_rule {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (t : ℝ) (a b c f : E) :
    t • a + ((b-t • b)+c)-b-(t • f+c) = t • (a-b-f) := by
  rw [smul_sub, smul_sub]
  abel

lemma subtract_rule (w : WeakClosed.Field X)
    (s : ContDiff ℝ ∞ (fun x => move W ρ x w)) (y : ↥X) :
    (patch W ρ w - w) y - extDeriv (primitiveField W ρ w) y =
      W.χ y • (lift 2 C.Q y (avg W ρ (C.Q y) w) - w y -
        lift 2 C.Q y (extDeriv (fun x => move W ρ x w) (C.Q y))) := by
  rw [ContinuousMap.sub_apply,patch_apply,d_primitiveField W ρ w s]
  exact algebra_rule (W.χ y) (lift 2 C.Q y (avg W ρ (C.Q y) w)) (w y)
    (rim W y (move W ρ (C.Q y) w)) (lift 2 C.Q y (extDeriv (fun x => move W ρ x w) (C.Q y)))

variable {I : Submodule ℂ (WeakClosed.Field X)}
lemma chart_correction (hi : correction X d I)
    {a : AmbientForm (HSpace n) 2} (s : ContDiff ℝ ∞ a)
    (h : (∀ y ∈ X, extDeriv a y = 0) ∨ restrictX X a s ∈ I.topologicalClosure)
    {y : HSpace n} (hy : y ∈ X ∩ tsupport W.χ) :
    let w := restrictX X a s
    fixed (avg W ρ (C.Q y) w - back C.P a (C.Q y) -
      extDeriv (fun x => move W ρ x w) (C.Q y)) := by
  dsimp only
  rw [avg_eq,move_eq]
  have r := constant_correction ρ _ (guard_sm W s) (C.Q y)
    (fun x m => guarded_valid W hi s h hy m)
  have e := (guard_near W hy (mem_closedBall_self W.pos.le) s).self_of_nhds
  rw [e] at r
  exact r

end
end LocalPatch

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function Metric MeasureTheory
open ComplexDirection ScalarDisk WeakClosed LocalMean LocalPotential GraphTransfer
open scoped ContDiff Topology BigOperators
namespace LocalPatch
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)} [CompactSpace ↥X]
    {C : Chart X d} {ε : ℝ}
variable (W : Window C ε) (ρ : Weight (HChartSpace d) ε)


lemma avg_fixed {w : WeakClosed.Field X} (h : mixed w d) (x : HChartSpace d) :
    fixed (avg W ρ x w) := by
  let f := fun t : BallK (HChartSpace d) ε => guard W w (x+t.val)
  have c : Continuous f := (guard_one W w).comp (continuous_const.add continuous_subtype_val)
  have e : avg W ρ x w = ∫ t, f t ∂ρ.measure := by
    rw [avg_eq,convolve_eq]
    exact (ρ.formula (fun z => guard W w (x+z))).symm
  rw [e]
  exact fixed_int c (fun t => guarded_mixed W h _) ρ.measure

lemma lift_smul {A E : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → A) (x : E) (r : ℝ) (b : Two A) :
    lift 2 f x (r • b) = r • lift 2 f x b := rfl

lemma plot_at {V : Set (HChartSpace d)} {g : HChartSpace d → (Fin (n+1) → ℂ)}
    (h : HolLiftInto X V g) {x : HChartSpace d} (hx : x ∈ V) (w : WeakClosed.Field X) :
    back (plot g) (extend w) x = lift 2 (plot g) x (w ⟨plot g x,(h.2.2 x hx).2⟩) := by
  unfold back
  rw [at_mem _ (show plot g x ∈ X from (h.2.2 x hx).2)]
  rfl

lemma patch_mixed {w : WeakClosed.Field X} (h : mixed w d) : mixed (patch W ρ w) d := by
  intro V g hg x hx
  let y : ↥X := ⟨plot g x,(hg.2.2 x hx).2⟩
  have a := h _ _ hg x hx
  rw [plot_at hg hx] at a
  have zero : move W ρ (C.Q y) w = 0 := by
    have e := congrFun (move_eq W ρ w) (C.Q y)
    rw [← transport_eq ρ _ (guard_one W w)] at e
    exact e.trans (mixed_part W ρ h _)
  rw [plot_at hg hx]
  change fixed (lift 2 (plot g) x (patch W ρ w y))
  rw [patch_apply,zero,map_zero,add_zero,map_add,map_sub,lift_smul]
  refine fixed_add ?_ (fixed_sub a (fixed_smul a _))
  change fixed (lift 2 (plot g) x (W.χ y • lift 2 C.Q y (avg W ρ (C.Q y) w)))
  rw [lift_smul]
  by_cases t : y.val ∈ tsupport W.χ
  · exact fixed_smul (from_chart C hg hx (W.sub t) (avg_fixed W ρ h _)) _
  · rw [image_eq_zero_of_notMem_tsupport t]
    intro v u
    change (0:ℝ) • (_ : ℂ) = (0:ℝ) • (_ : ℂ)
    simp

end
end LocalPatch

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function Metric MeasureTheory
open ComplexDirection ScalarDisk WeakClosed LocalMean LocalPotential GraphTransfer
open scoped ContDiff Topology BigOperators
namespace LocalPatch
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)} [CompactSpace ↥X]
    {C : Chart X d} {ε : ℝ}
variable (W : Window C ε) (ρ : Weight (HChartSpace d) ε)

variable {I : Submodule ℂ (WeakClosed.Field X)}

theorem difference (hi : correction X d I)
    {a : AmbientForm (HSpace n) 2} (s : ContDiff ℝ ∞ a)
    (h : (∀ y ∈ X, extDeriv a y = 0) ∨ restrictX X a s ∈ I.topologicalClosure) :
    let w := restrictX X a s
    patch W ρ w - w ∈ I := by
  let w := restrictX X a s
  change patch W ρ w - w ∈ I
  refine (hi _).mpr ⟨primitiveField W ρ w,primitiveField_sm W ρ s,?_⟩
  intro V g hg x hx
  let y : ↥X := ⟨plot g x,(hg.2.2 x hx).2⟩
  rw [plot_at hg hx]
  change fixed (lift 2 (plot g) x ((patch W ρ w - w) y -
    extDeriv (primitiveField W ρ w) y))
  rw [subtract_rule W ρ w (move_sm W ρ s),lift_smul]
  by_cases t : y.val ∈ tsupport W.χ
  · apply fixed_smul
    have r := from_chart C hg hx (W.sub t)
      (chart_correction W ρ hi s h (y:=plot g x) ⟨y.2,t⟩)
    simp only [map_sub] at r ⊢
    rw [cancel_chart C hg hx (W.sub t)] at r
    exact r
  · rw [image_eq_zero_of_notMem_tsupport t]
    intro v u
    change (0:ℝ) • (_ : ℂ) = (0:ℝ) • (_ : ℂ)
    simp

theorem correct (hi : correction X d I)
    {a : AmbientForm (HSpace n) 2} (s : ContDiff ℝ ∞ a)
    (h : (∀ y ∈ X, extDeriv a y = 0) ∨ restrictX X a s ∈ I.topologicalClosure) :
    let w := restrictX X a s
    w - patch W ρ w ∈ I := by
  simpa only [neg_sub] using I.neg_mem (difference W ρ hi s h)

theorem preserves (hi : correction X d I)
    {w : WeakClosed.Field X} (h : w ∈ I) : patch W ρ w ∈ I := by
  obtain ⟨a,sa,m⟩ := (hi w).mp h
  let b := restrictX X (extDeriv a) (ext_sm sa)
  have r : mixed (w-b) d := by
    intro V g hg x hx
    rw [plot_at hg hx]
    have q := m _ _ hg x hx
    rw [plot_at hg hx] at q
    exact q
  have br : b ∈ I := by
    simpa only [sub_sub_cancel] using I.sub_mem h (mixed_mem hi r)
  have q : patch W ρ b - b ∈ I := by
    apply difference W ρ hi (ext_sm sa)
    left
    intro y _
    rw [extDeriv_extDeriv (contDiff_infty.mp sa 2) (by simp),Pi.zero_apply]
  have p : patch W ρ b ∈ I := by
    simpa only [sub_add_cancel] using I.add_mem q br
  have e := mixed_mem hi (patch_mixed W ρ r)
  rw [map_sub] at e
  simpa only [sub_add_cancel] using I.add_mem e p

end
end LocalPatch

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function Metric MeasureTheory
open ComplexDirection ScalarDisk WeakClosed LocalMean LocalPotential GraphTransfer
open scoped ContDiff Topology BigOperators
namespace LocalPatch
noncomputable section

open scoped Manifold

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def core (f : E → ℝ) : Set E := interior {x | f x = 1}

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
lemma flat_one {f : E → ℝ} {x : E} (h : x ∈ core f) :
    f =ᶠ[𝓝 x] fun _ => 1 := mem_interior_iff_mem_nhds.mp h

omit [FiniteDimensional ℝ E] in
lemma flat_d {f : E → ℝ} {x : E} (h : x ∈ core f) :
    fderiv ℝ f x = 0 := by
  rw [(flat_one h).fderiv_eq, fderiv_fun_const,Pi.zero_apply]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
lemma in_supp {f : E → ℝ} {x : E} (h : x ∈ core f) : x ∈ tsupport f :=
  subset_tsupport f (show f x ≠ 0 from (flat_one h).self_of_nhds.trans_ne one_ne_zero)

lemma cutoff {K U : Set E} (k : IsCompact K) (o : IsOpen U) (m : K ⊆ U) :
    ∃ f : E → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ U ∧ K ⊆ core f := by
  obtain ⟨T,t,kt,ct⟩ := exists_isOpen_superset_and_isCompact_closure k
  obtain ⟨V,v,kv,uv⟩ := k.exists_isOpen_closure_subset
    ((o.inter t).mem_nhdsSet.mpr (subset_inter m kt))
  obtain ⟨B,b,kb,bv⟩ := k.exists_isOpen_closure_subset (v.mem_nhdsSet.mpr kv)
  obtain ⟨f,s,_,e,a⟩ := exists_contMDiff_support_eq_eq_one_iff (n:=⊤)
    𝓘(ℝ,E) v isClosed_closure bv
  have p : tsupport f = closure V := congrArg closure e
  refine ⟨f,s.contDiff,?_,p.subset.trans (uv.trans inter_subset_left),?_⟩
  · change IsCompact (tsupport f)
    rw [p]
    exact ct.of_isClosed_subset isClosed_closure
      ((uv.trans inter_subset_right).trans subset_closure)
  · apply kb.trans
    exact interior_maximal (fun x hx => (a x).mp (subset_closure hx)) b

lemma cutoffX {X : Set E} [CompactSpace ↥X] {K U : Set ↥X}
    (k : IsClosed K) (o : IsOpen U) (m : K ⊆ U) :
    ∃ f : E → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      Subtype.val ⁻¹' tsupport f ⊆ U ∧ K ⊆ Subtype.val ⁻¹' core f := by
  obtain ⟨A,oA,rfl⟩ := isOpen_induced_iff.mp o
  obtain ⟨f,s,c,t,d⟩ := cutoff (k.isCompact.image continuous_subtype_val)
    oA (image_subset_iff.mpr m)
  exact ⟨f,s,c,preimage_mono t,image_subset_iff.mp d⟩

end
end LocalPatch

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function Metric MeasureTheory
open ComplexDirection ScalarDisk WeakClosed LocalMean LocalPotential GraphTransfer
open scoped ContDiff Topology BigOperators
namespace LocalPatch
noncomputable section

variable {Y : Type} [MetricSpace Y] [CompactSpace Y]
    {A K U O B : Set Y}

lemma radii (ha : IsClosed A) (hk : IsClosed K) (ho : IsOpen O)
    (hb : IsOpen B) (ak : A ⊆ B) (ko : K ⊆ O) (bu : B ⊆ U) :
    ∃ (V : Set Y) (δ : ℝ), IsOpen V ∧ A ∪ K ⊆ V ∧ 0 < δ ∧
      (∀ y ∈ V, ∀ z, dist z y < δ → y ∈ O ∨ z ∈ B) ∧
      (∀ y ∈ V, ∀ z, dist z y < δ → z ∈ O ∨ z ∈ U) := by
  have k := (ha.union hk).isCompact
  have e : A ∪ K ⊆ O ∪ B := union_subset (ak.trans subset_union_right) (ko.trans subset_union_left)
  obtain ⟨V,v,inside,a⟩ := k.exists_isOpen_closure_subset ((ho.union hb).mem_nhdsSet.mpr e)
  have c : IsCompact (closure V \ O) :=
    (isClosed_closure.inter ho.isClosed_compl).isCompact
  have p : closure V \ O ⊆ B := fun _ h => (a h.1).resolve_left h.2
  obtain ⟨r,pr,b⟩ := c.exists_thickening_subset_open hb p
  obtain ⟨s,ps,q⟩ := isClosed_closure.isCompact.exists_thickening_subset_open (ho.union hb) a
  refine ⟨V,min r s,v,inside,lt_min pr ps,?_,?_⟩
  · intro y hy z hz
    by_cases h : y ∈ O
    · exact Or.inl h
    exact Or.inr (b (mem_thickening_iff.mpr ⟨y,⟨subset_closure hy,h⟩,(lt_min_iff.mp hz).1⟩))
  · intro y hy z hz
    exact (q (mem_thickening_iff.mpr ⟨y,subset_closure hy,(lt_min_iff.mp hz).2⟩)).imp_right
      (fun h => bu h)

omit [CompactSpace Y] in
lemma small_nbhd {y : Y} (o : IsOpen O) (hy : y ∈ O) :
    ∃ K : Set Y, IsClosed K ∧ y ∈ interior K ∧ K ⊆ O := by
  obtain ⟨r,h,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (o.mem_nhds hy)
  exact ⟨closedBall y r,isClosed_closedBall,mem_interior_iff_mem_nhds.mpr
    (closedBall_mem_nhds y h),sub⟩

end
end LocalPatch

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function Metric MeasureTheory
open ComplexDirection ScalarDisk WeakClosed LocalMean LocalPotential GraphTransfer
open scoped ContDiff Topology BigOperators
namespace LocalPatch
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)} [CompactSpace ↥X]
    {C : Chart X d} {ε : ℝ}


def Speed (W : Window C ε) (δ : ℝ) : Prop :=
  ∀ y ∈ X ∩ tsupport W.χ, ∀ u ∈ closedBall (C.Q y) ε, dist (C.P u) y < δ

theorem choose_window {χ : HSpace n → ℝ} (s : ContDiff ℝ ∞ χ)
    (h : tsupport χ ⊆ C.V) {J : Set (HChartSpace d)}
    (o : IsOpen J) (inU : J ⊆ C.U) (t : tsupport χ ⊆ C.Q ⁻¹' J)
    {δ : ℝ} (pδ : 0 < δ) :
    ∃ (ε : ℝ) (W : Window C ε), W.χ = χ ∧ tsupport W.cut ⊆ J ∧ Speed W δ := by
  let K := C.Q '' (X ∩ tsupport χ)
  have cx : IsCompact X := isCompact_iff_compactSpace.mpr inferInstance
  have ck : IsCompact K := (cx.inter_right (isClosed_tsupport χ)).image C.sq.continuous
  have sub : K ⊆ J := image_subset_iff.mpr (fun _ m => t m.2)
  obtain ⟨f,sm,cs,sj,one⟩ := cutoff ck o sub
  obtain ⟨a,pa,sa⟩ := ck.exists_thickening_subset_open (s:=K)
    (show IsOpen (core f) from isOpen_interior) one
  have com : IsCompact (tsupport f) := cs
  have u := com.uniformContinuousOn_of_continuous C.sm.continuous.continuousOn
  obtain ⟨b,pb,r⟩ := Metric.uniformContinuousOn_iff.mp u δ pδ
  let ε := (min a b) / 2
  have pe : 0 < ε := half_pos (lt_min pa pb)
  have e : ε < min a b := half_lt_self (lt_min pa pb)
  have inc (y) (m : y ∈ X ∩ tsupport χ) (x) (p : x ∈ closedBall (C.Q y) ε) :
      x ∈ core f :=
    sa (mem_thickening_iff.mpr ⟨C.Q y,mem_image_of_mem _ m,
      lt_of_le_of_lt (mem_closedBall.mp p) (lt_min_iff.mp e).1⟩)
  let W : Window C ε := ⟨pe,χ,s,h,f,sm,sj.trans inU,cs,
    fun y m x p => flat_one (inc y m x p)⟩
  refine ⟨ε,W,rfl,sj,?_⟩
  intro y m x hx
  have a1 : x ∈ tsupport f := in_supp (inc y m x hx)
  have b1 : C.Q y ∈ tsupport f := in_supp (one (mem_image_of_mem _ m))
  have q := r x a1 _ b1 (lt_of_le_of_lt (mem_closedBall.mp hx) (lt_min_iff.mp e).2)
  rw [(C.right y ⟨m.1,h m.2⟩).2] at q
  exact q

end
end LocalPatch

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function Metric MeasureTheory
open ComplexDirection ScalarDisk WeakClosed LocalMean LocalPotential GraphTransfer
open scoped ContDiff Topology BigOperators
namespace LocalPatch
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)} [CompactSpace ↥X]
    {C : Chart X d} {ε : ℝ}


structure Control (W : Window C ε) (U V : Set ↥X) where
  η : HSpace n → ℝ
  sm : ContDiff ℝ ∞ η
  sub : Subtype.val ⁻¹' tsupport η ⊆ U
  δ : ℝ
  pos : 0 < δ
  bound : Speed W δ
  forward : ∀ y ∈ V, ∀ z : ↥X, dist z y < δ → y.val ∈ core W.χ ∨ η z.val = 1
  backward : ∀ y ∈ V, ∀ z : ↥X, dist z y < δ → z.val ∈ core W.χ ∨ z ∈ U

theorem arrange (x : ↥X) (C : Chart X d) (m : x.val ∈ C.V)
    {J : Set (HChartSpace d)} (o : IsOpen J) (sub : J ⊆ C.U) (hit : C.Q x ∈ J) :
    ∃ K : Set ↥X, IsClosed K ∧ x ∈ interior K ∧
      ∀ A U : Set ↥X, IsClosed A → IsOpen U → A ⊆ U →
      ∃ (V : Set ↥X) (ε : ℝ) (W : Window C ε), IsOpen V ∧ A ∪ K ⊆ V ∧
        tsupport W.cut ⊆ J ∧ Nonempty (Control W U V) := by
  have p : ({x.val} : Set (HSpace n)) ⊆ C.V ∩ C.Q ⁻¹' J := singleton_subset_iff.mpr ⟨m,hit⟩
  obtain ⟨χ,s,_,t,c⟩ := cutoff isCompact_singleton (C.op.inter (o.preimage C.sq.continuous)) p
  let O := (Subtype.val : ↥X → HSpace n) ⁻¹' core χ
  have oo : IsOpen O := isOpen_interior.preimage continuous_subtype_val
  have xo : x ∈ O := c (mem_singleton _)
  obtain ⟨K,k,b,r⟩ := small_nbhd oo xo
  refine ⟨K,k,b,?_⟩
  intro A U a u e
  obtain ⟨η,sm,_,su,inB⟩ := cutoffX a u e
  let B := (Subtype.val : ↥X → HSpace n) ⁻¹' core η
  have ob : IsOpen B := isOpen_interior.preimage continuous_subtype_val
  have bu : B ⊆ U := fun _ h => su (in_supp h)
  obtain ⟨V,δ,v,ak,d0,f,g⟩ := radii a k oo ob inB r bu
  obtain ⟨ε,W,eq,hj,hb⟩ := choose_window (C:=C) s (t.trans inter_subset_left) o sub
    (t.trans inter_subset_right) d0
  refine ⟨V,ε,W,v,ak,hj,⟨η,sm,su,δ,d0,hb,?_,?_⟩⟩
  · intro y hy z hz
    rw [eq]
    exact (f y hy z hz).imp_right (fun m => (flat_one m).self_of_nhds)
  · intro y hy z hz
    rw [eq]
    exact g y hy z hz

end
end LocalPatch

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function Metric MeasureTheory
open ComplexDirection ScalarDisk WeakClosed LocalMean LocalPotential GraphTransfer
open scoped ContDiff Topology BigOperators
namespace LocalPatch
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)} [CompactSpace ↥X]
    {C : Chart X d} {ε : ℝ}
variable (W : Window C ε) (ρ : Weight (HChartSpace d) ε)


omit [CompactSpace ↥X] in
lemma smul_zero_two {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℝ) : a • (0 : Two E) = 0 := by
  apply ContinuousAlternatingMap.ext
  intro v
  change a • (0:ℂ) = 0
  simp

lemma remainder_apply (w : WeakClosed.Field X) (y : ↥X) :
    remainder W ρ w y = (w y - W.χ y • w y) + rim W y (move W ρ (C.Q y) w) := rfl

omit [CompactSpace ↥X] in
lemma rim_null {y : HSpace n} (z : fderiv ℝ W.χ y = 0) (b : OneF (HChartSpace d)) :
    rim W y b = 0 := by
  change wedge (fderiv ℝ W.χ y) (lift 1 C.Q y b) = 0
  rw [z,wedge_zero]

lemma core_null (w : WeakClosed.Field X) {y : ↥X} (m : y.val ∈ core W.χ) :
    remainder W ρ w y = 0 := by
  rw [remainder_apply,rim_null W (flat_d m),(flat_one m).self_of_nhds,one_smul,sub_self,add_zero]

lemma relocate {w : WeakClosed.Field X} {δ : ℝ} (speed : Speed W δ)
    {y : ↥X} (m : y.val ∈ tsupport W.χ)
    (z : ∀ t : ↥X, dist t y < δ → w t = 0) :
    move W ρ (C.Q y) w = 0 := by
  let f := fun u : Tube (HChartSpace d) ε =>
    symbol u (guard W w (C.Q y+shift u))
  have e : f = 0 := by
    funext u
    let x := C.Q y+shift u
    have dx : x ∈ closedBall (C.Q y) ε := by
      rw [mem_closedBall,dist_eq_norm,show x-C.Q y = shift u from add_sub_cancel_left _ _]
      exact shift_bound u
    have xu := inside_ball W ⟨y.2,m⟩ dx
    let v : ↥X := ⟨C.P x,(C.map_mem xu).1⟩
    have wv : w v = 0 := z v (speed _ ⟨y.2,m⟩ _ dx)
    have q : raw C w x = 0 := by
      unfold raw back
      rw [at_mem _ v.2,wv]
      rfl
    change symbol u (W.cut x • raw C w x) = 0
    rw [q,smul_zero_two,map_zero]
  have a : move W ρ (C.Q y) w = ∫ u, f u ∂tube ρ := rfl
  rw [a,e]
  exact integral_zero (Tube (HChartSpace d) ε) (OneF (HChartSpace d))

lemma small_range {w : WeakClosed.Field X} {δ : ℝ} (p : 0 < δ) (speed : Speed W δ)
    {y : ↥X} (z : ∀ t : ↥X, dist t y < δ → w t = 0) :
    remainder W ρ w y = 0 := by
  have wy := z y (by simpa using p)
  rw [remainder_apply,wy,smul_zero_two,sub_self,zero_add]
  by_cases m : y.val ∈ tsupport W.χ
  · rw [relocate W ρ speed m z,map_zero]
  exact rim_null W (fderiv_of_notMem_tsupport ℝ m) _

end
end LocalPatch

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function Metric MeasureTheory
open ComplexDirection ScalarDisk WeakClosed LocalMean LocalPotential GraphTransfer
open scoped ContDiff Topology BigOperators
namespace LocalPatch
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)} [CompactSpace ↥X]
    {C : Chart X d} {ε : ℝ}
variable (W : Window C ε) (ρ : Weight (HChartSpace d) ε)

variable {U V : Set ↥X} (H : Control W U V)

def Control.mask {W : Window C ε} (H : Control W U V) :
    WeakClosed.Field X →L[ℂ] WeakClosed.Field X :=
  multiply H.η H.sm.continuous

theorem forward_range (w : WeakClosed.Field X) (y : ↥X) (hy : y ∈ V) :
    remainder W ρ w y = remainder W ρ (H.mask w) y := by
  have e : remainder W ρ (w-H.mask w) y = 0 := by
    by_cases m : y.val ∈ core W.χ
    · exact core_null W ρ _ m
    refine small_range W ρ H.pos H.bound ?_
    intro z hz
    have one := (H.forward _ hy _ hz).resolve_left m
    change w z - H.η z • w z = 0
    rw [one,one_smul,sub_self]
  rw [map_sub,ContinuousMap.sub_apply,sub_eq_zero] at e
  exact e

include H in
theorem backward_range {w : WeakClosed.Field X} (h : ∀ y, y ∉ V → w y = 0) :
    ∀ y, y ∉ U → remainder W ρ w y = 0 := by
  intro y hy
  by_cases m : y.val ∈ core W.χ
  · exact core_null W ρ w m
  refine small_range W ρ H.pos H.bound ?_
  intro z hz
  apply h
  intro a
  exact hy ((H.backward z a y ((dist_comm y z).symm ▸ hz)).resolve_left m)

lemma smooth_output (w : WeakClosed.Field X) :
    ∃ a : AmbientForm (HSpace n) 2, ContDiff ℝ ∞ a ∧ ∀ y : ↥X, smoothing W ρ w y = a y := by
  refine ⟨fun y => bright W y (avg W ρ (C.Q y) w),?_,fun _ => rfl⟩
  exact LocalSmoothing.field_app (bright_sm W) ((avg_sm W ρ w).comp C.sq)

lemma regular_remainder {w : WeakClosed.Field X} (s : ∃ a : AmbientForm (HSpace n) 2,
    ContDiff ℝ ∞ a ∧ ∀ y : ↥X, w y = a y) :
    ∃ b : AmbientForm (HSpace n) 2, ContDiff ℝ ∞ b ∧ ∀ y : ↥X, remainder W ρ w y = b y := by
  obtain ⟨a,sa,e⟩ := s
  have q : w = restrictX X a sa := ContinuousMap.ext e
  subst w
  let f := fun y => move W ρ (C.Q y) (restrictX X a sa)
  have df : ContDiff ℝ ∞ f := (move_sm W ρ sa).comp C.sq
  refine ⟨fun y => (a y - W.χ y • a y) + rim W y (f y),?_,fun _ => rfl⟩
  exact (sa.sub (W.sm.smul sa)).add (LocalSmoothing.field_app (rim_sm W) df)

end
end LocalPatch

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function Metric MeasureTheory
open ComplexDirection ScalarDisk WeakClosed LocalMean LocalPotential GraphTransfer LocalPatch
open scoped ContDiff Topology BigOperators
namespace LocalDual
noncomputable section

variable {E F G K : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [TopologicalSpace K] [CompactSpace K]

def flipValues : C(K,E →L[ℝ] F) →L[ℝ] (E →L[ℝ] C(K,F)) := by
  let A (f : C(K,E →L[ℝ] F)) : E →ₗ[ℝ] C(K,F) := {
    toFun := fun v => ⟨fun x => f x v, f.continuous.clm_apply continuous_const⟩
    map_add' := by intro u v; ext x; exact map_add (f x) u v
    map_smul' := by intro r u; ext x; exact map_smul (f x) r u }
  have bd (f : C(K,E →L[ℝ] F)) (v : E) : ‖A f v‖ ≤ ‖f‖ * ‖v‖ :=
    ((A f v).norm_le (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr fun x =>
      (f x).le_of_opNorm_le (f.norm_coe_le_norm x) v
  let T : C(K,E →L[ℝ] F) →ₗ[ℝ] (E →L[ℝ] C(K,F)) := {
    toFun := fun f => (A f).mkContinuous ‖f‖ (bd f)
    map_add' := by intro f g; ext v x; rfl
    map_smul' := by intro c f; ext v x; rfl }
  have hT (f : C(K,E →L[ℝ] F)) : ‖T f‖ ≤ 1 * ‖f‖ := by
    rw [one_mul]
    exact (T f).opNorm_le_bound (norm_nonneg f) (bd f)
  exact ⟨T,AddMonoidHomClass.continuous_of_bound T 1 hT⟩

variable {f : E × G → F} {p : K → G}

def family (s : Continuous f) (c : Continuous p) (u : E) : C(K,F) :=
  ⟨fun x => f (u,p x), s.comp (continuous_const.prodMk c)⟩

lemma continuous_family (s : Continuous f) (c : Continuous p) :
    Continuous (family s c) :=
  ContinuousMap.continuous_of_continuous_uncurry _ (s.comp
    (continuous_fst.prodMk (c.comp continuous_snd)))

lemma derivative_family (s : ContDiff ℝ ∞ f) (c : Continuous p) (u : E) :
    HasFDerivAt (family s.continuous c)
      (flipValues (family (smooth_firstD s).continuous c u)) u := by
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro b hb
  let D := family (smooth_firstD s).continuous c
  have hD : Continuous D := continuous_family _ _
  obtain ⟨r,hr,hr'⟩ := Metric.continuousAt_iff.mp (hD.continuousAt (x:=u)) b hb
  filter_upwards [ball_mem_nhds u hr] with y hy
  apply (ContinuousMap.norm_le _ (mul_nonneg hb.le (norm_nonneg _))).mpr
  intro x
  have sc : ContDiff ℝ ∞ (fun a : E => f (a,p x)) := s.comp (contDiff_id.prodMk contDiff_const)
  change ‖f (y,p x) - f (u,p x) - D u x (y-u)‖ ≤ b * ‖y-u‖
  apply Convex.norm_image_sub_le_of_norm_fderiv_le' (f:=fun a => f (a,p x))
    (φ:=D u x) (fun v _ => sc.differentiable (by simp) v) _
    (convex_ball u r) (mem_ball_self hr) hy
  intro v hv
  exact ((D v - D u).norm_coe_le_norm x).trans
    (by rw [← dist_eq_norm]; exact (hr' hv).le)

lemma smooth_family (s : ContDiff ℝ ∞ f) (c : Continuous p) :
    ContDiff ℝ ∞ (family s.continuous c) := by
  apply contDiff_infty.mpr
  intro m
  induction m generalizing F with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    exact continuous_family _ _
  | succ m ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
    refine ⟨fun u => (derivative_family s c u).differentiableAt,by simp,?_⟩
    rw [show fderiv ℝ (family s.continuous c) =
      flipValues ∘ family (smooth_firstD s).continuous c from
      funext fun u => (derivative_family s c u).fderiv]
    exact flipValues.contDiff.comp (ih (smooth_firstD s))

end
end LocalDual

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function Metric MeasureTheory
open ComplexDirection ScalarDisk WeakClosed LocalMean LocalPotential GraphTransfer LocalPatch
open scoped ContDiff Topology BigOperators
namespace LocalDual
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

lemma shrink (e : E ≃L[ℝ] F) {t : E} {u : F} {V : Set F} {K : Set E}
    (op : IsOpen V) (hu : u ∈ V) (k : IsCompact K) :
    ∃ L : E ≃L[ℝ] F, MapsTo (fun y => u + L (y-t)) K V := by
  let f : ℝ × E → F := fun w => u + w.1 • e (w.2-t)
  have cf : Continuous f :=
    continuous_const.add (continuous_fst.smul (e.continuous.comp
      (continuous_snd.sub continuous_const)))
  have sub : ({0} : Set ℝ) ×ˢ K ⊆ f ⁻¹' V := by
    rintro ⟨a,y⟩ ⟨ha,_⟩
    have h : a = 0 := ha
    simpa only [mem_preimage,f,h,zero_smul,add_zero] using hu
  obtain ⟨B,W,ob,_,b0,hd,g⟩ := generalized_tube_lemma isCompact_singleton k (op.preimage cf) sub
  obtain ⟨r,pr,br⟩ := Metric.mem_nhds_iff.mp (ob.mem_nhds (b0 (mem_singleton (0:ℝ))))
  let a := r/2
  have pa : a ≠ 0 := (half_pos pr).ne'
  have ab : a ∈ B := by
    apply br
    rw [Metric.mem_ball,dist_zero_right,Real.norm_of_nonneg (half_pos pr).le]
    exact half_lt_self pr
  let L : E ≃L[ℝ] F := (Units.mk0 a pa) • e
  exact ⟨L,fun y hy => @g (a,y) ⟨ab,hd hy⟩⟩

variable [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
    [MeasureSpace F] [BorelSpace F] [Measure.IsAddHaarMeasure (volume : Measure F)]

lemma affine_haar (e : E ≃L[ℝ] F) (t : E) (u : F) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ f : F → ℂ, Continuous f →
      (∫ y : E, f (u + e (y-t))) = c * ∫ w, f w := by
  let μ := Measure.map e volume
  haveI : Measure.IsAddHaarMeasure μ := e.isAddHaarMeasure_map volume
  let a := μ.addHaarScalarFactor volume
  have h : 0 < a := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μ volume
  have eq : μ = (a : ENNReal) • (volume : Measure F) := Measure.isAddLeftInvariant_eq_smul _ _
  refine ⟨((a : ENNReal).toReal : ℂ),?_,?_⟩
  · exact Complex.ofReal_ne_zero.mpr (ENNReal.toReal_pos
      (by exact_mod_cast h.ne') ENNReal.coe_ne_top).ne'
  intro f cf
  have cm : Continuous (fun y => f (u + y)) := cf.comp (continuous_const.add continuous_id)
  rw [integral_sub_right_eq_self (fun y => f (u + e y)) t]
  rw [← integral_map e.continuous.aemeasurable cm.aestronglyMeasurable]
  change (∫ y, f (u + y) ∂μ) = _
  rw [eq,integral_smul_measure,integral_add_left_eq_self,Complex.real_smul]

end
end LocalDual

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function Metric MeasureTheory
open ComplexDirection ScalarDisk WeakClosed LocalMean LocalPotential GraphTransfer LocalPatch
open scoped ContDiff Topology BigOperators
namespace LocalDual
noncomputable section
open VolumeAux.LocalCap VolumeAux.PuncturedCap
open VolumeAux.VerifiedStokes.SimplexStokes VolumeAux.VerifiedStokes.W863SimplexInterior
variable {n k j d : ℕ} {X : Set (HSpace n)} {x : HSpace n}
  {C : Chart X d} {z : Chain (2*k+2) (HSpace n)}

def detects (X : Set (HSpace n)) (z : Chain j (HSpace n)) : Prop :=
  ∀ x ∈ X, ∀ U : Set (HSpace n), IsOpen U → x ∈ U →
    ∃ B : AmbientForm (HSpace n) j, ContDiff ℝ ∞ B ∧
      (∀ y ∈ X \ U, B y = 0) ∧ period B z ≠ 0

lemma not_fills (hx : SmoothProj n (k+1) X) (mx : x ∈ X)
    (xz : ChainIn X z) (sz : IsSmoothChain z) (hit : detects X z) : ¬ Fills X z := by
  rintro ⟨b,xb,eb⟩
  obtain ⟨a,xa,sa,ea⟩ := VolumeAux.SmoothCap.fill hx xz sz xb eb
  obtain ⟨B,sB,_,ne⟩ := hit x mx univ isOpen_univ (mem_univ _)
  have h := top_vanish hx sB xa sa
  rw [ea,periods_eq] at h
  exact ne h

lemma compare_small (hx : SmoothProj n (k+1) X) (mx : x ∈ X)
    (xz : ChainIn X z) (sz : IsSmoothChain z) (cz : IsCycle z) (hit : detects X z)
    {P : Param (2*k+2) → HSpace n} {Q : HSpace n → Param (2*k+2)}
    (sp : ContDiff ℝ ∞ P) (sq : ContDiff ℝ ∞ Q)
    (hp : MapsTo P (Domain (2*k+2)) X)
    (inv : ∀ y ∈ Domain (2*k+2), Q ∘ P =ᶠ[𝓝 y] id)
    {t : Param (2*k+2)} (it : t ∈ interior (Domain (2*k+2)))
    (ht : ∀ i, 0 < VolumeAux.CechReading.complete t i) (ex : P t = x) :
    ∃ (U : Set (HSpace n)) (r : ℂ), IsOpen U ∧ x ∈ U ∧ r ≠ 0 ∧
      ∀ B : AmbientForm (HSpace n) (2*k+2), ContDiff ℝ ∞ B →
      (∀ y ∈ X \ U, B y = 0) →
      (∫ w in Domain (2*k+2), B (P w) (fun i => fderiv ℝ P w (basisVec i))) =
        r * period B z := by
  let s : Simplex (2*k+2) (HSpace n) :=
    ⟨P ∘ affine,sp.continuous.comp (continuous_pi fun i =>
      (continuous_apply i.succ).comp continuous_subtype_val)⟩
  have ss : IsSmoothSimplex s := ⟨P,contDiff_infty.mp sp,fun _ => rfl⟩
  let c : Chain (2*k+2) (HSpace n) := Finsupp.single s 1
  have hc : Rel X {x} c := by
    refine ⟨On.atom _ (fun y => hp (affine_mem y)),?_⟩
    rw [show c = Finsupp.single s 1 from rfl,boundary,Finsupp.linearCombination_single,one_smul]
    apply On.sum
    intro i _
    apply On.atom
    intro u h
    let y := affine (_root_.stdSimplex.map i.succAbove u)
    have eq : P y = x := h
    have ey : Q (P y) = y := (inv y (affine_mem _)).self_of_nhds
    have et : Q (P t) = t := (inv t (interior_subset it)).self_of_nhds
    exact face_omits ht i u (ey.symm.trans ((congrArg Q (eq.trans ex.symm)).trans et))
  have sc : IsSmoothChain c := VolumeAux.WordPrism.on_single IsSmoothSimplex _ ss _

  obtain ⟨a,r,b,xa,sa,xb,sb,eb⟩ := express hx mx xz sz cz (not_fills hx mx xz sz hit) hc sc
  let U := (carrier a)ᶜ
  have xu : x ∈ U := fun h => (xa.carrier_sub h).2 rfl
  have ou : IsOpen U := (compact_carrier a).isClosed.isOpen_compl
  have eq (B : AmbientForm (HSpace n) (2*k+2)) (sB : ContDiff ℝ ∞ B)
      (out : ∀ y ∈ X \ U, B y = 0) : simplexPeriod B s = (r : ℂ) * period B z := by
    have ca : periods B a = 0 := support_zero sa
      fun y hy => out _ ⟨(xa.carrier_sub hy).1,fun h => h hy⟩
    have h := top_vanish hx sB xb sb
    rw [eb,map_sub,map_sub,map_smul,ca,periods_eq B z,sub_zero,sub_eq_zero,
      show c = Finsupp.single s 1 from rfl,periods,Finsupp.linearCombination_single,
      one_smul,Rat.smul_def] at h
    exact h
  refine ⟨U,(r : ℂ),ou,xu,?_,?_⟩
  · obtain ⟨B,sB,out,ne⟩ := local_volume (X:=X) sp sq inv s (fun _ => rfl) it ex ou xu
    intro hr
    exact ne ((eq B sB out).trans (by rw [hr,zero_mul]))
  intro B sB out
  rw [← period_formula B s P sp (fun _ => rfl)]
  exact eq B sB out

end
end LocalDual

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function Metric MeasureTheory
open ComplexDirection ScalarDisk WeakClosed LocalMean LocalPotential GraphTransfer LocalPatch
open scoped ContDiff Topology BigOperators
namespace LocalDual
noncomputable section
open VolumeAux.LocalCap VolumeAux.PuncturedCap
open VolumeAux.VerifiedStokes.SimplexStokes VolumeAux.VerifiedStokes.W863SimplexInterior
variable {n k j d : ℕ} {X : Set (HSpace n)} {x : HSpace n}
  {C : Chart X d} {z : Chain (2*k+2) (HSpace n)}

structure Region (C : Chart X d) (z : Chain j (HSpace n)) where
  J : Set (HChartSpace d)
  op : IsOpen J
  sub : J ⊆ C.U
  v : Fin j → HChartSpace d
  form : AltF (HChartSpace d) j
  unit : form v = 1
  val : ℂ
  ne : val ≠ 0
  read : ∀ B : AmbientForm (HSpace n) j, ContDiff ℝ ∞ B →
    (∀ y ∈ X, ¬ (y ∈ C.V ∧ C.Q y ∈ J) → B y = 0) →
    ∀ f : HChartSpace d → ℂ, Continuous f → (∀ u, u ∉ J → f u = 0) →
      (∀ u ∈ J, B (C.P u) (fderiv ℝ C.P u ∘ v) = f u) →
      period B z = val * ∫ u, f u

lemma region (hx : SmoothProj n (k+1) X) (mx : x ∈ X)
    (xz : ChainIn X z) (sz : IsSmoothChain z) (cz : IsCycle z) (hit : detects X z)
    (C : Chart X (k+1)) (xv : x ∈ C.V) :
    ∃ R : Region C z, C.Q x ∈ R.J := by
  obtain ⟨t,it,ht⟩ := VolumeAux.PuncturedCap.center (2*k+2)
  have dim : Module.finrank ℝ (Param (2*k+2)) = Module.finrank ℝ (HChartSpace (k+1)) := by
    rw [VolumeAux.LocalTrace.dimension,Module.finrank_pi,Fintype.card_fin]
  obtain ⟨hu,ex⟩ := C.right x ⟨mx,xv⟩
  obtain ⟨L,hL⟩ := shrink (t:=t) (ContinuousLinearEquiv.ofFinrankEq dim)
    C.hol.1 hu (VolumeAux.VerifiedStokes.W863SimplexSlice.compact_domain (2*k+2))
  let p := fun y => C.Q x + L (y-t)
  let q := fun u => t + L.symm (u-C.Q x)
  have sp : ContDiff ℝ ∞ p := contDiff_const.add (L.contDiff.comp (contDiff_id.sub contDiff_const))
  have sq : ContDiff ℝ ∞ q :=
    contDiff_const.add (L.symm.contDiff.comp (contDiff_id.sub contDiff_const))
  have inv (y) : q (p y) = y := by simp [q,p]
  have pt : p t = C.Q x := by simp [p]
  have hp : MapsTo (C.P ∘ p) (Domain (2*k+2)) X :=
    fun _ hy => (C.map_mem (hL hy)).1
  have rev (y) (hy : y ∈ Domain (2*k+2)) : (q ∘ C.Q) ∘ (C.P ∘ p) =ᶠ[𝓝 y] id := by
    filter_upwards [sp.continuous.continuousAt.preimage_mem_nhds
      (C.hol.1.mem_nhds (hL hy))] with w hw
    change q (C.Q (C.P (p w))) = w
    rw [C.left _ hw,inv]
  obtain ⟨U,r,ou,xu,nr,test⟩ := compare_small hx mx xz sz cz hit (C.sm.comp sp)
    (sq.comp C.sq) hp rev it ht ((congrArg C.P pt).trans ex)
  let J := C.U ∩ C.P ⁻¹' U ∩ q ⁻¹' interior (Domain (2*k+2))
  have oj : IsOpen J :=
    (C.hol.1.inter (ou.preimage C.sm.continuous)).inter (isOpen_interior.preimage sq.continuous)
  have inc : C.Q x ∈ J := by
    refine ⟨⟨hu,show C.P (C.Q x) ∈ U from ex.symm ▸ xu⟩,?_⟩
    change q (C.Q x) ∈ interior (Domain (2*k+2))
    rwa [← pt,inv]
  obtain ⟨a,ha⟩ := volume_form (2*k+2)
  let v : Fin (2*k+2) → HChartSpace (k+1) := L ∘ basisVec
  let A := a.compContinuousLinearMap L.symm.toContinuousLinearMap
  have va : A v = 1 := by
    change a (fun i => L.symm (L (basisVec i))) = 1
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using ha
  obtain ⟨m,nm,haar⟩ := affine_haar L t (C.Q x)
  refine ⟨⟨J,oj,fun _ h => h.1.1,v,A,va,r⁻¹*m,mul_ne_zero (inv_ne_zero nr) nm,?_⟩,inc⟩
  intro B sB out f cf away ev
  have awayU (y) (hy : y ∈ X \ U) : B y = 0 := by
    apply out y hy.1
    rintro ⟨hv,hj⟩
    exact hy.2 ((C.right _ ⟨hy.1,hv⟩).2 ▸ (show C.P (C.Q y) ∈ U from hj.1.2))
  have dp (w) : fderiv ℝ p w = L.toContinuousLinearMap := by
    have h : HasFDerivAt p L.toContinuousLinearMap w :=
      (L.hasFDerivAt.comp w ((hasFDerivAt_id w).sub_const t)).const_add (C.Q x)
    exact h.fderiv
  have compare (w) (hw : w ∈ Domain (2*k+2)) :
      B ((C.P ∘ p) w) (fun i => fderiv ℝ (C.P ∘ p) w (basisVec i)) = f (p w) := by
    rw [fderiv_comp _ (C.sm.differentiable (by simp) _) (sp.differentiable (by simp) _),dp]
    change B (C.P (p w)) (fderiv ℝ C.P (p w) ∘ v) = _
    by_cases h : p w ∈ J
    · exact ev _ h
    have mem : p w ∈ C.U := hL hw
    have he := C.map_mem mem
    have zB := out _ he.1 (fun hu => h (by rw [← C.left _ mem]; exact hu.2))
    rw [zB,away _ h]
    rfl
  have eq : r * period B z = m * ∫ u, f u := by
    rw [← test _ sB awayU,← haar f cf]
    change _ = ∫ y, f (p y)
    have off (y) (hy : y ∉ Domain (2*k+2)) : f (p y) = 0 :=
      away _ fun hj => hy (by rw [← inv y]; exact interior_subset hj.2)
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero off]
    exact setIntegral_congr_fun (VolumeAux.VerifiedStokes.W863SimplexSlice.closed_domain
      (2*k+2)).measurableSet (fun w hw => compare w hw)
  rw [mul_assoc,← eq,inv_mul_cancel_left₀ nr]

end
end LocalDual

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function Metric MeasureTheory
open ComplexDirection ScalarDisk WeakClosed LocalMean LocalPotential GraphTransfer LocalPatch
open scoped ContDiff Topology BigOperators
namespace LocalDual
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)} [CompactSpace ↥X]
    {C : Chart X d} {ε : ℝ}
variable (W : Window C ε) (ρ : Weight (HChartSpace d) ε)
variable {j : ℕ} {z : Chain j (HSpace n)}
    (L : WeakClosed.Field X →L[ℂ] ℂ)

def ray (p : (HChartSpace d × Two (HSpace n)) × HSpace n) : Two (HSpace n) :=
  ρ.f (p.1.1 - C.Q p.2) • bright W p.2 (lift 2 C.P p.1.1 p.1.2)

lemma ray_sm : ContDiff ℝ ∞ (ray W ρ) := by
  unfold ray
  exact (ρ.sm.comp (contDiff_fst.fst.sub (C.sq.comp contDiff_snd))).smul
    (LocalSmoothing.field_app ((bright_sm W).comp contDiff_snd)
      (LocalSmoothing.field_app ((lift_sm C.sm 2).comp contDiff_fst.fst) contDiff_fst.snd))

def beam (u : HChartSpace d) : Two (HSpace n) →L[ℂ] WeakClosed.Field X where
  toFun b := family (ray_sm W ρ).continuous continuous_subtype_val (u,b)
  map_add' b b' := by
    apply ContinuousMap.ext
    intro y
    change ρ.f (u-C.Q y) • bright W y (lift 2 C.P u (b+b')) = _ + _
    rw [map_add,map_add,smul_add]
    rfl
  map_smul' a b := by
    apply ContinuousMap.ext
    intro y
    change ρ.f (u-C.Q y) • bright W y (lift 2 C.P u (a • b)) = a • _
    rw [map_smul,map_smul,smul_comm]
    rfl
  cont := (continuous_family (ray_sm W ρ).continuous continuous_subtype_val).comp
    (continuous_const.prodMk continuous_id)

lemma beam_along {f : HChartSpace d → Two (HSpace n)} (s : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun u => beam W ρ u (f u)) :=
  (smooth_family (ray_sm W ρ) (continuous_subtype_val (p:=fun x => x ∈ X))).comp
    (contDiff_id.prodMk s)

def diffused (u : HChartSpace d) : Two (HSpace n) →L[ℂ] ℂ :=
  L.comp (beam W ρ u)

lemma diffused_sm : ContDiff ℝ ∞ (diffused W ρ L) := by
  let : FiniteDimensional ℝ (Two (HSpace n)) := finite_forms 2
  apply columns
  intro b
  exact (L.restrictScalars ℝ).contDiff.comp (beam_along W ρ (f:=fun _ => b) contDiff_const)


lemma integrate_through {A F G : Type} [MeasurableSpace A] [TopologicalSpace A]
    [OpensMeasurableSpace A] {μ : Measure A} [IsFiniteMeasureOnCompacts μ]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    {χ : A → ℝ} (hc : Continuous χ) (k : HasCompactSupport χ)
    {f : A → F} (c : Continuous f) (M : F →L[ℂ] G) :
    M (∫ x, χ x • f x ∂μ) = ∫ x, χ x • M (f x) ∂μ := by
  have h : Integrable (fun x => χ x • f x) μ :=
    (hc.smul c).integrable_of_hasCompactSupport (k.smul_right (f':=f))
  rw [← M.integral_comp_comm h]
  exact integral_congr_ae (Eventually.of_forall fun x => map_smul (M.restrictScalars ℝ) _ _)

lemma beam_value (u : HChartSpace d) (b : Two (HSpace n)) (y : ↥X) :
    beam W ρ u b y = ρ.f (u-C.Q y) • bright W y (lift 2 C.P u b) := rfl

end
end LocalDual

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function Metric MeasureTheory
open ComplexDirection ScalarDisk WeakClosed LocalMean LocalPotential GraphTransfer LocalPatch
open scoped ContDiff Topology BigOperators
namespace LocalDual
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)} [CompactSpace ↥X]
    {C : Chart X d} {ε : ℝ}
variable (W : Window C ε) (ρ : Weight (HChartSpace d) ε)
variable {j : ℕ} {z : Chain j (HSpace n)}
    (L : WeakClosed.Field X →L[ℂ] ℂ)

lemma smoothing_formula {a : AmbientForm (HSpace n) 2} (s : ContDiff ℝ ∞ a) :
    smoothing W ρ (restrictX X a s) = ∫ u, W.cut u • beam W ρ u (a (C.P u)) := by
  apply ContinuousMap.ext
  intro y
  let E : WeakClosed.Field X →L[ℂ] Two (HSpace n) := ContinuousMap.evalCLM ℂ y
  change bright W y (avg W ρ (C.Q y) (restrictX X a s)) = E _
  rw [integrate_through (μ:=volume) W.sc.continuous W.cp (beam_along W ρ (f:=fun u => a (C.P u)) (s.comp C.sm)).continuous E,
    avg_eq,convolve,guard_eq W s]
  let g := fun u => ρ.f (u-C.Q y) • back C.P a u
  have cg : Continuous g :=
    (ρ.sm.continuous.comp (continuous_id.sub continuous_const)).smul
      (back_smooth C.sm s).continuous
  have eq (u) : ρ.f (u-C.Q y) • W.cut u • back C.P a u = W.cut u • g u :=
    smul_comm _ _ _
  simp_rw [eq]
  rw [integrate_through (μ:=volume) W.sc.continuous W.cp cg]
  apply integral_congr_ae
  refine Eventually.of_forall fun u => ?_
  change W.cut u • bright W y (ρ.f (u-C.Q y) • back C.P a u) =
    W.cut u • beam W ρ u (a (C.P u)) y
  rw [beam_value,(bright W y).map_smul_of_tower]
  rfl

lemma diffused_formula {a : AmbientForm (HSpace n) 2} (s : ContDiff ℝ ∞ a) :
    L (smoothing W ρ (restrictX X a s)) =
      ∫ u, W.cut u • diffused W ρ L u (a (C.P u)) := by
  rw [smoothing_formula W ρ s]
  exact integrate_through (μ:=volume) W.sc.continuous W.cp (beam_along W ρ (f:=fun u => a (C.P u)) (s.comp C.sm)).continuous L

end
end LocalDual

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function Metric MeasureTheory
open ComplexDirection ScalarDisk WeakClosed LocalMean LocalPotential GraphTransfer LocalPatch
open scoped ContDiff Topology BigOperators
namespace LocalDual
noncomputable section

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℂ A] [FiniteDimensional ℂ A]
  [MeasureSpace A] [BorelSpace A] [Measure.IsAddHaarMeasure (volume : Measure A)]
  {ε : ℝ} (ρ : Weight A ε)
  (D : A → OneF A →L[ℂ] ℂ)

def reflectOp (cd : Continuous D) (u : A) : Two A →L[ℂ] ℂ :=
  integrated (tube ρ) (fun t => (D (u-shift t)).comp (symbol t))
    ((cd.comp (continuous_const.sub (shift_cont.comp continuous_snd))).clm_apply
      ((symbol_cont.comp continuous_snd).clm_apply continuous_fst))

lemma reflect_sm (s : ContDiff ℝ ∞ D) : ContDiff ℝ ∞ (reflectOp ρ D s.continuous) := by
  let : FiniteDimensional ℝ (Two A) := finite_forms 2
  apply columns
  intro b
  let g : A × (A × OneF A) → ℂ := fun p => D (p.1 - p.2.1) p.2.2
  let h : Tube A ε → A × OneF A := fun t => (shift t,symbol t b)
  have sg : ContDiff ℝ ∞ g :=
    LocalSmoothing.field_app (s.comp (contDiff_fst.sub contDiff_snd.fst)) contDiff_snd.snd
  have ch : Continuous h := shift_cont.prodMk (symbol_cont.clm_apply continuous_const)
  exact param_smooth sg ch (tube ρ)

lemma compact_pair {K : Type} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    {f : A → K → ℂ} {T : Set A} (k : IsCompact T) (off : ∀ x ∉ T, ∀ t, f x t = 0) :
    HasCompactSupport (uncurry f) := by
  apply HasCompactSupport.of_support_subset_isCompact (k.prod (isCompact_univ (X:=K)))
  rintro ⟨x,t⟩ hn
  exact ⟨by by_contra nx; exact hn (off x nx t),mem_univ _⟩

lemma reflected (cd : Continuous D) (kd : HasCompactSupport D)
    (g : A → Two A) (cg : Continuous g) (kg : HasCompactSupport g) :
    (∫ x, D x (transport ρ g x)) = ∫ u, reflectOp ρ D cd u (g u) := by
  let f := fun (x : A) (t : Tube A ε) => D x (symbol t (g (x+shift t)))
  let h := fun (u : A) (t : Tube A ε) => D (u-shift t) (symbol t (g u))
  have cf : Continuous (uncurry f) :=
    (cd.comp continuous_fst).clm_apply ((symbol_cont.comp continuous_snd).clm_apply
      (cg.comp (continuous_fst.add (shift_cont.comp continuous_snd))))
  have ch : Continuous (uncurry h) :=
    (cd.comp (continuous_fst.sub (shift_cont.comp continuous_snd))).clm_apply
      ((symbol_cont.comp continuous_snd).clm_apply (cg.comp continuous_fst))
  have kf : HasCompactSupport (uncurry f) := by
    apply compact_pair (T:=tsupport D) kd
    intro x hx t
    unfold f
    rw [image_eq_zero_of_notMem_tsupport hx]
    rfl
  have kh : HasCompactSupport (uncurry h) := by
    apply compact_pair (T:=tsupport g) kg
    intro x hx t
    unfold h
    rw [image_eq_zero_of_notMem_tsupport hx,map_zero,map_zero]
  have pull (x : A) : D x (transport ρ g x) = ∫ t, f x t ∂tube ρ := by
    have c : Continuous (fun t : Tube A ε => symbol t (g (x+shift t))) :=
      symbol_cont.clm_apply (cg.comp (continuous_const.add shift_cont))
    exact ((D x).integral_comp_comm (integrable_compact c)).symm
  simp_rw [pull]
  change _ = ∫ u, ∫ t, h u t ∂tube ρ
  rw [integral_integral_swap_of_hasCompactSupport cf kf,
    integral_integral_swap_of_hasCompactSupport ch kh]
  apply integral_congr_ae
  refine Eventually.of_forall fun t => ?_
  have eq (u : A) : f (u-shift t) t = h u t := by
    unfold f h
    rw [sub_add_cancel]
  have e := integral_sub_right_eq_self (μ:=volume) (fun x => f x t) (shift t)
  simp_rw [eq] at e
  exact e.symm

end
end LocalDual

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function Metric MeasureTheory
open ComplexDirection ScalarDisk WeakClosed LocalMean LocalPotential GraphTransfer LocalPatch
open scoped ContDiff Topology BigOperators
namespace LocalDual
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)} [CompactSpace ↥X]
    {C : Chart X d} {ε : ℝ}
variable (W : Window C ε) (ρ : Weight (HChartSpace d) ε)
variable {j : ℕ} {z : Chain j (HSpace n)}
    (L : WeakClosed.Field X →L[ℂ] ℂ)
variable (R : Region C z)
  {B : HSpace n → Two (HSpace n) →L[ℂ] AltF (HSpace n) j}

def readForm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : Fin j → E) :
    AltF E j →L[ℂ] ℂ where
  toFun b := b v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (ContinuousAlternatingMap.apply ℝ E ℂ v).continuous

def edgeTrace (B : HSpace n → Two (HSpace n) →L[ℂ] AltF (HSpace n) j)
    (u : HChartSpace d) : OneF (HChartSpace d) →L[ℂ] ℂ :=
  W.cut u • (readForm R.v).comp
    ((lift j C.P u).comp ((B (C.P u)).comp (rim W (C.P u))))

lemma edgeTrace_sm (s : ContDiff ℝ ∞ B) : ContDiff ℝ ∞ (edgeTrace W R B) := by
  let : FiniteDimensional ℝ (OneF (HChartSpace d)) := finite_forms 1
  apply columns
  intro b
  have h := W.sc.smul ((readForm R.v).restrictScalars ℝ |>.contDiff.comp
    (LocalSmoothing.field_app (lift_sm C.sm j)
      ((LocalSmoothing.field_app s
        (LocalSmoothing.field_app (rim_sm W) (g:=fun _ => b) contDiff_const)).comp C.sm)))
  exact h

lemma edgeTrace_cp : HasCompactSupport (edgeTrace W R B) :=
  W.cp.smul_right (f':=fun u => (readForm R.v).comp
    ((lift j C.P u).comp ((B (C.P u)).comp (rim W (C.P u)))))

def edgeBack (s : ContDiff ℝ ∞ B) (u : HChartSpace d) : Two (HSpace n) →L[ℂ] ℂ :=
  (reflectOp ρ (edgeTrace W R B) (edgeTrace_sm W R s).continuous u).comp
    (lift 2 C.P u)

lemma edgeBack_sm (s : ContDiff ℝ ∞ B) : ContDiff ℝ ∞ (edgeBack W ρ R s) := by
  let : FiniteDimensional ℝ (Two (HSpace n)) := finite_forms 2
  apply columns
  intro b
  have h := LocalSmoothing.field_app (reflect_sm ρ _ (edgeTrace_sm W R s))
    (back_smooth C.sm (a:=fun _ => b) contDiff_const)
  exact h

lemma reverse_edge (s : ContDiff ℝ ∞ B) {a : AmbientForm (HSpace n) 2}
    (sa : ContDiff ℝ ∞ a) :
    (∫ u, edgeTrace W R B u (move W ρ u (restrictX X a sa))) =
    (∫ u, W.cut u • edgeBack W ρ R s u (a (C.P u))) := by
  have eq := reflected ρ _ (edgeTrace_sm W R s).continuous (edgeTrace_cp W R)
    (guard W (restrictX X a sa)) (guard_one W _) (W.cp.smul_right (f':=raw C (restrictX X a sa)))
  change (∫ u, edgeTrace W R B u (move W ρ u (restrictX X a sa))) = _ at eq
  rw [eq,guard_eq W sa]
  apply integral_congr_ae
  filter_upwards with u
  exact map_smul
    ((reflectOp ρ _ (edgeTrace_sm W R s).continuous u).restrictScalars ℝ)
    (W.cut u) (back C.P a u)

end
end LocalDual

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function Metric MeasureTheory
open ComplexDirection ScalarDisk WeakClosed LocalMean LocalPotential GraphTransfer LocalPatch
open scoped ContDiff Topology BigOperators
namespace LocalDual
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)} [CompactSpace ↥X]
    {C : Chart X d} {ε : ℝ}
variable (W : Window C ε) (ρ : Weight (HChartSpace d) ε)
variable {j : ℕ} {z : Chain j (HSpace n)}
    (L : WeakClosed.Field X →L[ℂ] ℂ)
variable (R : Region C z)
  {B : HSpace n → Two (HSpace n) →L[ℂ] AltF (HSpace n) j}

open VolumeAux.VerifiedStokes.SimplexStokes VolumeAux.VerifiedStokes.W863SimplexInterior

lemma simplex_add {q : ℕ} {s : Simplex q (HSpace n)} (hs : IsSmoothSimplex s)
    {P Q : AmbientForm (HSpace n) q} (sp : ContDiff ℝ ∞ P) (sq : ContDiff ℝ ∞ Q) :
    simplexPeriod (P + Q) s = simplexPeriod P s + simplexPeriod Q s := by
  obtain ⟨g,hg,eg⟩ := hs
  have dg := contDiff_infty.mpr hg
  have it {A : AmbientForm (HSpace n) q} (sa : ContDiff ℝ ∞ A) :
      IntegrableOn (fun x => A (g x) (fun i => fderiv ℝ g x (basisVec i))) (Domain q) := by
    have c := (ContinuousAlternatingMap.apply ℝ (Param q) ℂ basisVec).continuous.comp
      (back_smooth dg sa).continuous
    exact c.continuousOn.integrableOn_compact (VolumeAux.VerifiedStokes.W863SimplexSlice.compact_domain q)
  rw [period_formula _ _ _ dg eg,period_formula _ _ _ dg eg,period_formula _ _ _ dg eg]
  exact integral_add (it sp) (it sq)

lemma period_plus (sz : IsSmoothChain z)
    {P Q : AmbientForm (HSpace n) j} (sp : ContDiff ℝ ∞ P) (sq : ContDiff ℝ ∞ Q) :
    period (P + Q) z = period P z + period Q z := by
  unfold period Finsupp.sum
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s hs
  simp only [simplex_add (sz s (Finsupp.mem_support_iff.mp hs)) sp sq,mul_add]

def emit (f : HSpace n → ℝ) (G : HChartSpace d → Two (HSpace n) →L[ℂ] ℂ)
    (y : HSpace n) : Two (HSpace n) →L[ℂ] AltF (HSpace n) j :=
  f y • (W.cut (C.Q y) • (R.val⁻¹ • (G (C.Q y)).smulRight (lift j C.Q y R.form)))

lemma emit_sm {f : HSpace n → ℝ} (sf : ContDiff ℝ ∞ f)
    {G : HChartSpace d → Two (HSpace n) →L[ℂ] ℂ} (sg : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (emit W R f G) := by
  let : FiniteDimensional ℝ (Two (HSpace n)) := finite_forms 2
  let : FiniteDimensional ℝ (AltF (HSpace n) j) := finite_forms j
  apply columns
  intro b
  exact sf.smul ((W.sc.comp C.sq).smul
    (((LocalSmoothing.field_app (sg.comp C.sq) (g:=fun _ => b) contDiff_const).smul
      (back_smooth C.sq (a:=fun _ => R.form) contDiff_const)).const_smul R.val⁻¹))

lemma form_read {u : HChartSpace d} (h : u ∈ C.U) :
    (lift j C.Q (C.P u) R.form) (fderiv ℝ C.P u ∘ R.v) = 1 := by
  have e : C.Q ∘ C.P =ᶠ[𝓝 u] id := by
    filter_upwards [C.hol.1.mem_nhds h] with t ht
    exact C.left t ht
  have de := e.fderiv_eq (𝕜:=ℝ)
  rw [fderiv_comp _ (C.sq.differentiable (by simp) _) (C.sm.differentiable (by simp) _),
    fderiv_id] at de
  change R.form ((fderiv ℝ C.Q (C.P u) ∘L fderiv ℝ C.P u) ∘ R.v) = _
  rw [de]
  exact R.unit

end
end LocalDual

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function Metric MeasureTheory
open ComplexDirection ScalarDisk WeakClosed LocalMean LocalPotential GraphTransfer LocalPatch
open scoped ContDiff Topology BigOperators
namespace LocalDual
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)} [CompactSpace ↥X]
    {C : Chart X d} {ε : ℝ}
variable (W : Window C ε) (ρ : Weight (HChartSpace d) ε)
variable {j : ℕ} {z : Chain j (HSpace n)}
    (L : WeakClosed.Field X →L[ℂ] ℂ)
variable (R : Region C z)
  {B : HSpace n → Two (HSpace n) →L[ℂ] AltF (HSpace n) j}

lemma emit_eval {f : HSpace n → ℝ} (eq : C.P '' tsupport W.cut ⊆ core f)
    (G : HChartSpace d → Two (HSpace n) →L[ℂ] ℂ)
    (u : HChartSpace d) (hu : u ∈ C.U) (b : Two (HSpace n)) :
    emit W R f G (C.P u) b (fderiv ℝ C.P u ∘ R.v) =
      R.val⁻¹ * (W.cut u • G u b) := by
  let y := C.P u
  change (f (C.P u) • (W.cut (C.Q (C.P u)) •
      (R.val⁻¹ • (G (C.Q (C.P u)) b • lift j C.Q (C.P u) R.form)))) _ = _
  rw [C.left _ hu]
  simp only [ContinuousAlternatingMap.smul_apply,form_read R hu,smul_eq_mul,mul_one]
  by_cases h : u ∈ tsupport W.cut
  · rw [(flat_one (eq (mem_image_of_mem _ h))).self_of_nhds,one_smul,
      Complex.real_smul,Complex.real_smul,mul_left_comm]
  · rw [image_eq_zero_of_notMem_tsupport h,zero_smul,zero_smul,smul_zero,mul_zero]

theorem represent (sub : tsupport W.cut ⊆ R.J)
    {G : HChartSpace d → Two (HSpace n) →L[ℂ] ℂ} (sg : ContDiff ℝ ∞ G) :
    ∃ E : HSpace n → Two (HSpace n) →L[ℂ] AltF (HSpace n) j, ContDiff ℝ ∞ E ∧
      ∀ a : AmbientForm (HSpace n) 2, ContDiff ℝ ∞ a →
        period (fun y => E y (a y)) z = ∫ u, W.cut u • G u (a (C.P u)) := by
  have k : IsCompact (tsupport W.cut) := W.cp
  have m : C.P '' tsupport W.cut ⊆ C.V := by
    rintro _ ⟨u,hu,rfl⟩
    exact C.into _ (W.inside hu)
  obtain ⟨f,sf,_,tf,eq⟩ := cutoff (k.image C.sm.continuous) C.op m
  refine ⟨emit W R f G,emit_sm W R sf sg,?_⟩
  intro a sa
  let g := fun u => R.val⁻¹ * (W.cut u • G u (a (C.P u)))
  have cg : Continuous g := continuous_const.mul
    (W.sc.continuous.smul (sg.continuous.clm_apply (sa.continuous.comp C.sm.continuous)))
  have off (y) (_ : y ∈ X) (h : ¬ (y ∈ C.V ∧ C.Q y ∈ R.J)) :
      emit W R f G y (a y) = 0 := by
    change (f y • (W.cut (C.Q y) •
      (R.val⁻¹ • (G (C.Q y) (a y) • lift j C.Q y R.form)))) = _
    apply ContinuousAlternatingMap.ext
    intro v
    simp only [ContinuousAlternatingMap.smul_apply,show (0 : AltF (HSpace n) j) v = (0:ℂ) from rfl]
    by_cases fy : y ∈ tsupport f
    · have t : C.Q y ∉ tsupport W.cut := fun e => h ⟨tf fy,sub e⟩
      rw [image_eq_zero_of_notMem_tsupport t,zero_smul,smul_zero]
    rw [image_eq_zero_of_notMem_tsupport fy,zero_smul]
  have out (u) (hu : u ∉ R.J) : g u = 0 := by
    have q : W.cut u = 0 := image_eq_zero_of_notMem_tsupport fun h => hu (sub h)
    unfold g
    rw [q,zero_smul,mul_zero]
  rw [R.read _ (LocalSmoothing.field_app (emit_sm W R sf sg) sa) off g cg out
    (fun u hu => emit_eval W R eq G u (R.sub hu) _)]
  unfold g
  rw [integral_const_mul,mul_inv_cancel_left₀ R.ne]

end
end LocalDual

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function Metric MeasureTheory
open ComplexDirection ScalarDisk WeakClosed LocalMean LocalPotential GraphTransfer LocalPatch
open scoped ContDiff Topology BigOperators
namespace LocalDual
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)} [CompactSpace ↥X]
    {C : Chart X d} {ε : ℝ}
variable (W : Window C ε) (ρ : Weight (HChartSpace d) ε)
variable {j : ℕ} {z : Chain j (HSpace n)}
    (L : WeakClosed.Field X →L[ℂ] ℂ)
variable (R : Region C z)
  {B : HSpace n → Two (HSpace n) →L[ℂ] AltF (HSpace n) j}

def edgeForm (B : HSpace n → Two (HSpace n) →L[ℂ] AltF (HSpace n) j)
    (w : WeakClosed.Field X) (y : HSpace n) : AltF (HSpace n) j :=
  B y (rim W y (move W ρ (C.Q y) w))

lemma edgeForm_sm (s : ContDiff ℝ ∞ B) {a : AmbientForm (HSpace n) 2}
    (sa : ContDiff ℝ ∞ a) : ContDiff ℝ ∞ (edgeForm W ρ B (restrictX X a sa)) :=
  LocalSmoothing.field_app s
    (LocalSmoothing.field_app (rim_sm W) ((move_sm W ρ sa).comp C.sq))

lemma inner_one {y : HSpace n} (h : y ∈ X ∩ tsupport W.χ) : W.cut (C.Q y) = 1 :=
  (W.fill y h _ (mem_closedBall_self W.pos.le)).self_of_nhds

lemma read_edge (sub : tsupport W.cut ⊆ R.J) (s : ContDiff ℝ ∞ B)
    {a : AmbientForm (HSpace n) 2} (sa : ContDiff ℝ ∞ a) :
    period (edgeForm W ρ B (restrictX X a sa)) z =
      R.val * ∫ u, W.cut u • edgeBack W ρ R s u (a (C.P u)) := by
  rw [← reverse_edge W ρ R s sa]
  let w := restrictX X a sa
  let g := fun u => edgeTrace W R B u (move W ρ u w)
  have cg : Continuous g :=
    (edgeTrace_sm W R s).continuous.clm_apply (move_sm W ρ sa).continuous
  refine R.read _ (edgeForm_sm W ρ s sa) ?_ g cg ?_ ?_
  · intro y xy h
    have no : y ∉ tsupport W.χ := by
      intro hy
      have eq := inner_one W ⟨xy,hy⟩
      exact h ⟨W.sub hy,sub (subset_tsupport W.cut (show W.cut (C.Q y) ≠ 0 from
        eq.symm ▸ one_ne_zero))⟩
    unfold edgeForm
    rw [rim_null W (fderiv_of_notMem_tsupport ℝ no),map_zero]
  · intro u hu
    have zc : W.cut u = 0 := image_eq_zero_of_notMem_tsupport (fun h => hu (sub h))
    change W.cut u • (B (C.P u) (rim W (C.P u) (move W ρ u w)))
      (fderiv ℝ C.P u ∘ R.v) = 0
    rw [zc,zero_smul]
  intro u hu
  change B (C.P u) (rim W (C.P u) (move W ρ (C.Q (C.P u)) w))
    (fderiv ℝ C.P u ∘ R.v) =
    W.cut u • (B (C.P u) (rim W (C.P u) (move W ρ u w))) (fderiv ℝ C.P u ∘ R.v)
  rw [C.left _ (R.sub hu)]
  by_cases h : C.P u ∈ tsupport W.χ
  · have eq := inner_one W ⟨(C.map_mem (R.sub hu)).1,h⟩
    rw [C.left _ (R.sub hu)] at eq
    rw [eq,one_smul]
  rw [rim_null W (fderiv_of_notMem_tsupport ℝ h),map_zero]
  change (0 : ℂ) = W.cut u • (0 : ℂ)
  rw [smul_zero]

end
end LocalDual

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function Metric MeasureTheory
open ComplexDirection ScalarDisk WeakClosed LocalMean LocalPotential GraphTransfer LocalPatch
open scoped ContDiff Topology BigOperators
namespace LocalDual
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)} [CompactSpace ↥X]
    {C : Chart X d} {ε : ℝ}
variable (W : Window C ε) (ρ : Weight (HChartSpace d) ε)
variable {j : ℕ} {z : Chain j (HSpace n)}
    (L : WeakClosed.Field X →L[ℂ] ℂ)
variable (R : Region C z)
  {B : HSpace n → Two (HSpace n) →L[ℂ] AltF (HSpace n) j}

def density (z : Chain j (HSpace n)) (U : Set ↥X) (M : WeakClosed.Field X →L[ℂ] ℂ) : Prop :=
  ∃ B : HSpace n → Two (HSpace n) →L[ℂ] AltF (HSpace n) j, ContDiff ℝ ∞ B ∧
    ∀ a : AmbientForm (HSpace n) 2, ∀ s : ContDiff ℝ ∞ a, (∀ y : ↥X, y ∉ U → a y = 0) →
      M (restrictX X a s) = period (fun y => B y (a y)) z

lemma add_density (sz : IsSmoothChain z) {V : Set ↥X}
    {M N : WeakClosed.Field X →L[ℂ] ℂ} (m : density z V M) (n : density z V N) :
    density z V (M + N) := by
  obtain ⟨A,sA,hA⟩ := m
  obtain ⟨B',sB,hB⟩ := n
  refine ⟨A+B',sA.add sB,?_⟩
  intro a s h
  change M _ + N _ = _
  rw [hA a s h,hB a s h]
  exact (period_plus sz (LocalSmoothing.field_app sA s)
    (LocalSmoothing.field_app sB s)).symm

lemma smoothing_density (sub : tsupport W.cut ⊆ R.J) (V : Set ↥X) :
    density z V (L.comp (smoothing W ρ)) := by
  obtain ⟨E,sE,rep⟩ := represent W R sub (diffused_sm W ρ L)
  exact ⟨E,sE,fun a s _ => (diffused_formula W ρ L s).trans (rep a s).symm⟩

lemma edge_density (sub : tsupport W.cut ⊆ R.J) (s : ContDiff ℝ ∞ B) :
    ∃ E : HSpace n → Two (HSpace n) →L[ℂ] AltF (HSpace n) j, ContDiff ℝ ∞ E ∧
      ∀ a : AmbientForm (HSpace n) 2, ∀ sa : ContDiff ℝ ∞ a,
        period (edgeForm W ρ B (restrictX X a sa)) z = period (fun y => E y (a y)) z := by
  let G := fun u => R.val • edgeBack W ρ R s u
  have sg : ContDiff ℝ ∞ G := (edgeBack_sm W ρ R s).const_smul R.val
  obtain ⟨E,sE,rep⟩ := represent W R sub sg
  refine ⟨E,sE,?_⟩
  intro a sa
  rw [read_edge W ρ R sub s sa,rep a sa,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with u
  exact smul_comm R.val (W.cut u) (edgeBack W ρ R s u (a (C.P u)))

def surviving (B : HSpace n → Two (HSpace n) →L[ℂ] AltF (HSpace n) j) (y : HSpace n) :
    Two (HSpace n) →L[ℂ] AltF (HSpace n) j :=
  B y - W.χ y • B y

lemma surviving_sm (s : ContDiff ℝ ∞ B) : ContDiff ℝ ∞ (surviving W B) :=
  by
    let : FiniteDimensional ℝ (Two (HSpace n)) := finite_forms 2
    let : FiniteDimensional ℝ (AltF (HSpace n) j) := finite_forms j
    apply columns
    intro b
    have h := LocalSmoothing.field_app s (g:=fun _ => b) contDiff_const
    exact h.sub (W.sm.smul h)

def rest (a : AmbientForm (HSpace n) 2) (s : ContDiff ℝ ∞ a) (y : HSpace n) : Two (HSpace n) :=
  (a y - W.χ y • a y) + rim W y (move W ρ (C.Q y) (restrictX X a s))

lemma rest_sm {a : AmbientForm (HSpace n) 2} (s : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ (rest W ρ a s) :=
  (s.sub (W.sm.smul s)).add (LocalSmoothing.field_app (rim_sm W) ((move_sm W ρ s).comp C.sq))

lemma rest_eq (B : HSpace n → Two (HSpace n) →L[ℂ] AltF (HSpace n) j)
    {a : AmbientForm (HSpace n) 2} (s : ContDiff ℝ ∞ a) :
    (fun y => B y (rest W ρ a s y)) =
      (fun y => surviving W B y (a y)) + edgeForm W ρ B (restrictX X a s) := by
  funext y
  rw [rest,map_add,map_sub,(B y).map_smul_of_tower]
  rfl

end
end LocalDual

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function Metric MeasureTheory
open ComplexDirection ScalarDisk WeakClosed LocalMean LocalPotential GraphTransfer LocalPatch
open scoped ContDiff Topology BigOperators
namespace LocalDual
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)} [CompactSpace ↥X]
    {C : Chart X d} {ε : ℝ}
variable (W : Window C ε) (ρ : Weight (HChartSpace d) ε)
variable {j : ℕ} {z : Chain j (HSpace n)}
    (L : WeakClosed.Field X →L[ℂ] ℂ)
variable (R : Region C z)
  {B : HSpace n → Two (HSpace n) →L[ℂ] AltF (HSpace n) j}

variable {U V : Set ↥X}

lemma rest_density (sz : IsSmoothChain z) (sub : tsupport W.cut ⊆ R.J)
    (H : Control W U V) (h : density z U L) :
    density z V (L.comp (remainder W ρ)) := by
  obtain ⟨B,s,test⟩ := h
  obtain ⟨E,sE,rep⟩ := edge_density W ρ R sub s
  refine ⟨surviving W B + E,(surviving_sm W s).add sE,?_⟩
  intro a sa off
  have out : ∀ y : ↥X, y ∉ U → rest W ρ a sa y = 0 :=
    backward_range W ρ H (w:=restrictX X a sa) off
  have e : remainder W ρ (restrictX X a sa) = restrictX X (rest W ρ a sa) (rest_sm W ρ sa) :=
    ContinuousMap.ext fun _ => rfl
  rw [ContinuousLinearMap.comp_apply,e,test _ _ out,rest_eq W ρ B sa,
    period_plus sz (LocalSmoothing.field_app (surviving_sm W s) sa) (edgeForm_sm W ρ s sa),
    rep a sa]
  exact (period_plus sz (LocalSmoothing.field_app (surviving_sm W s) sa)
    (LocalSmoothing.field_app sE sa)).symm

theorem transpose (sz : IsSmoothChain z) (sub : tsupport W.cut ⊆ R.J)
    (H : Control W U V) (h : density z U L) : density z V (L.comp (patch W ρ)) := by
  have e : L.comp (patch W ρ) = L.comp (smoothing W ρ) + L.comp (remainder W ρ) :=
    ContinuousLinearMap.ext fun w => map_add L (smoothing W ρ w) (remainder W ρ w)
  rw [e]
  exact add_density sz (smoothing_density W ρ L R sub V) (rest_density W ρ L R sz sub H h)

theorem transpose_patch : OMA.R_wp_hodge_conjecture_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1.H2 := by
  intro n k X hx A B F z xz sz cz hit inst E I hi D x
  obtain ⟨C,m⟩ := charts hx x.val x.property
  obtain ⟨R,jx⟩ := region hx x.property xz sz cz hit C m
  obtain ⟨K,c,i,q⟩ := arrange x C m R.op R.sub jx
  refine ⟨K,c,i,?_⟩
  intro A' U a u e
  obtain ⟨V,ε,W,o,b,sub,⟨H⟩⟩ := q A' U a u e
  obtain ⟨ρ⟩ := exists_weight (k+1) W.pos
  have h : correction X (k+1) I := correction_iff (k+1) hi
  refine ⟨patch W ρ,V,o,b,fun w m => preserves W ρ h m,?_,?_⟩
  · intro θ s w t
    exact correct W ρ h s t
  intro L d
  exact transpose W ρ L R sz sub H d

end
end LocalDual

end

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1.H2 := by
  exact LocalDual.transpose_patch
