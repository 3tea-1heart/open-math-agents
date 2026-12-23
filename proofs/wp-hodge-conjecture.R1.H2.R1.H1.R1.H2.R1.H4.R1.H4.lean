import OMAReductions.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Tactic.FunProp
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Complex
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Normed.Module.Alternating.Curry
import Mathlib.LinearAlgebra.Matrix.Trace

section

/-!
# Detection of a nonnegative top form on smooth projective charts

Proof of wp-hodge-conjecture.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4 by @William7743.
The original statement is by @Hennyrick, R1 by @AnilAlapati and
R1.H2.R1 by @jimmyvosika. The remaining reductions on this path are mine.

I construct a nonbounding smooth rational top cycle and compare it
locally with a simplex in an interleaved complex coordinate frame.
The real determinant of every change of full-rank holomorphic frames
is strictly positive. The local integration formula uses the original
simplex convention and a nonzero real comparison factor.

A smooth volume bump supported in two overlapping neighbourhoods
gives a strictly positive integral in both comparisons. Consequently
the signs of the factors agree on overlaps. Connectedness fixes one
sign globally. A finite smooth partition of unity then shows that
a top form which is nonnegative in the specified phase and strictly
positive somewhere has nonzero period on the selected top cycle.

The vanishing condition in the problem applies to that cycle. At each
point all three blocks of the two-form therefore vanish in a full-rank
frame. Expansion on a real basis and passage from arbitrary smooth
simplex germs to the chart prove the required vanishing of periods.

The smooth fundamental cycle, punctured local cap, determinant,
transition and comparison calculations adapt my previous submissions.
For local homology see Hatcher, Algebraic Topology, Section 3.3.
https://github.com/William7743/open-math-agents/commit/dbfcdfeb3b0277a5e95fd5374894e461799b2d0b
https://github.com/William7743/open-math-agents/commit/67e5c790e49ed18862a4c36860e3dc8d88ce075a
https://github.com/William7743/open-math-agents/commit/397fcb52cb6dac138165d2805ff303d4ee38e45f
https://github.com/William7743/open-math-agents/commit/06e84f06e5a8b2d38e4e2ee67d350798e6409f8a
https://github.com/William7743/open-math-agents/commit/9e2065502d2b4c14c694bb533508d1c88f7e68d7

The simplex arguments adapt @tharunekam and the projector calculations
adapt @matthewalbert-tech, @AnilAlapati, @tharunekam and @Baseball6438.
https://github.com/William7743/open-math-agents/commit/dbfcdfeb3b0277a5e95fd5374894e461799b2d0b
https://github.com/William7743/open-math-agents/commit/2655e9fd0f5c57544071d6c3324d06bce5643882
https://github.com/William7743/open-math-agents/blob/013063e58e9bf4e17e662a02f3453ebe5f044e76/proofs/wp-hodge-conjecture.R3.H2.R1.H2.lean
https://github.com/William7743/open-math-agents/blob/1c227905b31b994b459e57bd2926cc120bb770fc/proofs/wp-hodge-conjecture.R1.H2.R1.H2.R1.H2.lean
https://github.com/William7743/open-math-agents/commit/b1ab4df58c35741a134fbc530e49292d4773a0e9
https://github.com/William7743/open-math-agents/commit/8c44bafbea2a4d277dd2ebcb7ccc8cb29799ee40
https://github.com/William7743/open-math-agents/commit/2ba5203daaa91a7290774f732baaf09620c3d936
-/

end

section

section

open OMA.S_wp_hodge_conjecture Set
open scoped BigOperators
namespace FiberPiece
-- Compactness and projection use @AnilAlapati, @matthewalbert-tech,
-- @tharunekam and @Baseball6438, as adapted in @William7743's R3.H2.R3.
-- Source: https://github.com/William7743/open-math-agents/blob/eea7a592933f874ddfc030b5a67373a6abb65e52/reductions/wp-hodge-conjecture.R3.H2.R3.lean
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


end FiberPiece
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
    (FiberPiece.normSum_ne_zero' (h.2.2 p hp).1))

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
  finite_retract (FiberPiece.projective_compact hy.1) (projective_patch hy)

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
  obtain ⟨ρ,pρ,tube⟩ := (FiberPiece.projective_compact hy.1).exists_thickening_subset_open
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

end

section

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
open FiberPiece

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

end

section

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
  obtain ⟨ρ,pρ,tube⟩ := (FiberPiece.projective_compact hy.1).exists_thickening_subset_open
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
  obtain ⟨ρ,pρ,tube⟩ := (FiberPiece.projective_compact hz.1).exists_thickening_subset_open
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
open OMA.S_wp_hodge_conjecture FiberPiece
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

open OMA.S_wp_hodge_conjecture FiberPiece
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

open OMA.S_wp_hodge_conjecture FiberPiece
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

end

section

section

section

open OMA.S_wp_hodge_conjecture Set Filter
open scoped Topology BigOperators
noncomputable section
namespace LocalCap
open scoped unitInterval

/-- Local choices with an open agreement relation. The adjustment in
'matchLocal' can be reused at every point where the second choice works. -/
structure Layers (A B : Type) [TopologicalSpace A] where
  ok : A → B → Prop
  eq : A → B → B → Prop
  has : ∀ x, ∃ a, ok x a
  valid : ∀ {x a}, ok x a → ∀ᶠ y in 𝓝 x, ok y a
  refl : ∀ x b, eq x b b
  sym : ∀ {x b c}, eq x b c → eq x c b
  trans : ∀ {x b c d}, eq x b c → eq x c d → eq x b d
  stable : ∀ {x b c}, ok x b → ok x c → ∀ᶠ y in 𝓝 x, eq y b c ↔ eq x b c
  matchLocal : ∀ {x b c}, ok x b → ok x c →
    ∃ d, eq x b d ∧ ∀ y, ok y c → ok y d

namespace Layers
variable {A B : Type} [TopologicalSpace A] (L : Layers A B)
    {H : I × A → A} {x : A} {t u : I} {b : B}

def Path (H : I × A → A) (x : A) (t : I) (f : I → B) :=
  ∀ s ≤ t, L.ok (H (s,x)) (f s) ∧ ∀ᶠ r in 𝓝[Iic t] s, L.eq (H (r,x)) (f s) (f r)

def Reach (H : I × A → A) (b : B) (x : A) (t : I) :=
  ∃ f : I → B, f 0 = b ∧ ∀ᶠ y in 𝓝 x, L.Path H y t f

lemma Path.restrict {L : Layers A B} {f : I → B}
    (p : L.Path H x u f) (h : t ≤ u) : L.Path H x t f :=
  fun s hs => ⟨(p s (hs.trans h)).1,
    (p s (hs.trans h)).2.filter_mono (nhdsWithin_mono _ (Iic_subset_Iic.mpr h))⟩

lemma Reach.restrict {L : Layers A B} (p : L.Reach H b x u) (h : t ≤ u) :
    L.Reach H b x t := by
  obtain ⟨f,ef,g⟩ := p
  exact ⟨f,ef,g.mono fun _ a => a.restrict h⟩

lemma grow_path {f : I → B} (p : L.Path H x t f) {d : B}
    (works : ∀ s ∈ Icc t u, L.ok (H (s,x)) d)
    (link : ∀ᶠ s in 𝓝 t, L.eq (H (s,x)) (f t) d) :
    L.Path H x u (fun s => if s ≤ t then f s else d) := by
  intro s hs
  dsimp only
  by_cases le : s ≤ t
  · rw [if_pos le]
    refine ⟨(p s le).1,?_⟩
    have pre := (eventually_nhdsWithin_iff.mp (p s le).2).filter_mono
      (nhdsWithin_le_nhds (s:=Iic u))
    rcases le.eq_or_lt with rfl|lt
    · filter_upwards [pre,link.filter_mono nhdsWithin_le_nhds] with r h k
      split_ifs with e
      · exact h e
      · exact k
    · filter_upwards [pre,mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds lt)] with r h k
      rw [if_pos (show r ≤ t from k)]
      exact h k
  · rw [if_neg le]
    have lt := lt_of_not_ge le
    refine ⟨works _ ⟨lt.le,hs⟩,?_⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds lt)] with r h
    rw [if_neg (not_le.mpr (show t < r from h))]
    exact L.refl _ _

lemma grow (hc : Continuous H) (le : t ≤ u) (p : L.Reach H b x t)
    {a : B} (works : ∀ᶠ y in 𝓝 x, ∀ s ∈ Icc t u, L.ok (H (s,y)) a) :
    L.Reach H b x u := by
  obtain ⟨f,e,v⟩ := p
  have fa := (v.self_of_nhds t le_rfl).1
  have ca := works.self_of_nhds t ⟨le_rfl,le⟩
  obtain ⟨d,ed,od⟩ := L.matchLocal fa ca
  have near := (hc.tendsto (t,x)).eventually ((L.stable fa (od _ ca)).mono
    fun _ r => r.mpr ed)
  obtain ⟨J,hJ,V,hV,k⟩ := mem_nhds_prod_iff.mp near
  refine ⟨fun s => if s ≤ t then f s else d,by simp only [if_pos (show (0:I) ≤ t from t.property.1),e],?_⟩
  filter_upwards [v,works,hV] with y p w hy
  exact L.grow_path p (fun s h => od _ (w _ h))
    (show ∀ᶠ s in 𝓝 t, L.eq (H (s,y)) (f t) d from
      (show ∀ᶠ s in 𝓝 t, s ∈ J from hJ).mono fun _ h => k ⟨h,hy⟩)

lemma reach_all (hc : Continuous H) (start : ∀ y, L.ok (H (0,y)) b) (x : A) (s : I) :
    L.Reach H b x s := by
  have base : L.Reach H b x 0 :=
    ⟨fun _ => b,rfl,Eventually.of_forall fun y t ht => by
      have e : t = 0 := le_antisymm ht t.property.1
      subst t
      exact ⟨start y,Eventually.of_forall fun _ => L.refl _ _⟩⟩
  have near (t : I) : ∀ᶠ u in 𝓝 t, L.Reach H b x t ↔ L.Reach H b x u := by
    obtain ⟨a,ha⟩ := L.has (H (t,x))
    obtain ⟨J,hJ,V,hV,k⟩ := mem_nhds_prod_iff.mp ((hc.tendsto (t,x)).eventually (L.valid ha))
    have g (r q : I) (le : r ≤ q) (m : Icc r q ⊆ J) :
        L.Reach H b x r ↔ L.Reach H b x q := by
      refine ⟨fun p => L.grow hc le p (a:=a) ?_,fun p => p.restrict le⟩
      filter_upwards [hV] with y hy
      exact fun z hz => k ⟨m hz,hy⟩
    filter_upwards [ordConnectedComponent_mem_nhds.mpr hJ] with u hu
    have sub := mem_ordConnectedComponent.mp hu
    rcases le_total t u with h|h
    · exact g _ _ h (Icc_subset_uIcc.trans sub)
    · rw [uIcc_comm] at sub
      exact (g _ _ h (Icc_subset_uIcc.trans sub)).symm
  have e : L.Reach H b x 0 ↔ L.Reach H b x s :=
    isPreconnected_univ.induction₂ (fun r q => L.Reach H b x r ↔ L.Reach H b x q)
      (fun t _ => (near t).filter_mono nhdsWithin_le_nhds)
      (fun _ _ _ _ _ _ e f => e.trans f) (fun _ _ _ _ e => e.symm)
      (mem_univ 0) (mem_univ s)
  exact e.mp base

end Layers

end LocalCap
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter
open scoped Topology BigOperators
noncomputable section
namespace LocalCap
open scoped unitInterval

namespace Layers
variable {A B : Type} [TopologicalSpace A] (L : Layers A B)
    {H : I × A → A} {x : A} {t u : I} {b : B}

lemma compare (hc : Continuous H) {f g : I → B}
    (p : L.Path H x 1 f) (q : L.Path H x 1 g) (e : f 0 = g 0) :
    L.eq (H (1,x)) (f 1) (g 1) := by
  let P := fun s => L.eq (H (s,x)) (f s) (g s)
  have localEq (s : I) : ∀ᶠ r in 𝓝 s, P s ↔ P r := by
    obtain ⟨a,i⟩ := p s s.property.2
    obtain ⟨b,j⟩ := q s s.property.2
    have k : Continuous (fun r => H (r,x)) := hc.comp (continuous_id.prodMk continuous_const)
    have h := (k.tendsto s).eventually (L.stable a b)
    have one : Iic (1:I) = univ := eq_univ_of_forall fun r => r.property.2
    rw [one,nhdsWithin_univ] at i j
    filter_upwards [h,i,j] with r eq u v
    exact ⟨fun z => L.trans (L.sym u) (L.trans (eq.mpr z) v),
      fun z => eq.mp (L.trans u (L.trans z (L.sym v)))⟩
  have w : P 0 ↔ P 1 :=
    isPreconnected_univ.induction₂ (fun r s => P r ↔ P s)
      (fun s _ => (localEq s).filter_mono nhdsWithin_le_nhds)
      (fun _ _ _ _ _ _ e h => e.trans h) (fun _ _ _ _ e => e.symm)
      (mem_univ 0) (mem_univ 1)
  exact w.mp (show L.eq _ (f 0) (g 0) by rw [e]; exact L.refl _ _)

lemma section_of_homotopy (hc : Continuous H)
    (start : ∀ y, L.ok (H (0,y)) b) (done : ∀ y, H (1,y) = y) :
    ∃ f : A → B, (∀ x, L.ok x (f x)) ∧
      ∀ x, ∀ᶠ y in 𝓝 x, L.eq y (f x) (f y) := by
  have all : ∀ x, ∃ f : I → B, f 0 = b ∧ ∀ᶠ y in 𝓝 x, L.Path H y 1 f :=
    fun x => L.reach_all hc start x 1
  choose f h0 hf using all
  refine ⟨fun x => f x 1,?_,?_⟩
  · intro x
    simpa only [done] using ((hf x).self_of_nhds 1 le_rfl).1
  · intro x
    filter_upwards [hf x] with y h
    simpa only [done] using L.compare hc h (hf y).self_of_nhds ((h0 x).trans (h0 y).symm)

theorem global_section [ContractibleSpace A] :
    ∃ f : A → B, (∀ x, L.ok x (f x)) ∧
      ∀ x, ∀ᶠ y in 𝓝 x, L.eq y (f x) (f y) := by
  obtain ⟨p,⟨h⟩⟩ := id_nullhomotopic A
  obtain ⟨b,hb⟩ := L.has p
  apply L.section_of_homotopy (b:=b) h.symm.continuous
  · intro y
    rw [show h.symm (0,y) = p from h.symm.map_zero_left y]
    exact hb
  · intro y
    exact h.symm.map_one_left y

end Layers

end LocalCap
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter
open scoped Topology BigOperators
noncomputable section
namespace LocalCap

variable {E : Type} [TopologicalSpace E] {X U : Set E} {j : ℕ}
    {z : Chain (j+2) E} {x : E}

structure Orientation (X : Set E) (z : Chain (j+2) E) : Prop where
  inside : On X z
  bd : boundary (j+1) z = 0
  nz : ∀ x ∈ X, ¬ Van X {x} z
  one : ∀ x ∈ X, TopOne X {x} (j+1)
  off : ∀ x ∈ X, TrivAt X {x} j

lemma Atlas.orient [T2Space E] [Zero E] (a : Atlas X (j+2))
    (cX : IsCompact X) (p : IsPreconnected X) (hz : On X z)
    (cz : boundary (j+1) z = 0) (nz : ¬ Fills X z) : Orientation X z :=
  ⟨hz,cz,a.nonzero cX p hz cz nz,fun _ h => (a.point h).rank _,
    fun _ h => (a.point h).off _ (by omega)⟩

lemma Van.flip {m : ℕ} {K : Set E} {a b : Chain m E} (v : Van X K (a-b)) :
    Van X K (b-a) := by
  have h := v.scale (-1)
  rwa [neg_one_smul,neg_sub] at h

lemma Van.join {m : ℕ} {K : Set E} {a b c : Chain m E}
    (v : Van X K (a-b)) (w : Van X K (b-c)) : Van X K (a-c) := by
  simpa only [sub_add_sub_cancel] using v.add w

namespace Orientation
variable (o : Orientation X z)
include o

lemma coefficient {c : Chain (j+2) E} (hx : x ∈ X)
    (h : Rel X {x} c) : ∃ s : ℚ, Van X {x} (c-s • z) :=
  o.one x hx z (Rel.cycle o.inside o.bd _) (o.nz x hx) c h

lemma unique {c : Chain (j+2) E} {s t : ℚ} (hx : x ∈ X)
    (h : Van X {x} (c-s • z)) (g : Van X {x} (c-t • z)) : s = t := by
  by_contra hn
  have e : Van X {x} ((s-t) • z) := by
    rw [sub_smul]
    convert g.sub h using 1
    abel
  exact o.nz _ hx (e.cancel (sub_ne_zero.mpr hn))

lemma stops {c : Chain (j+2) E} {s : ℚ} (hx : x ∈ X)
    (h : Van X {x} (c-s • z)) : Van X {x} c ↔ s = 0 := by
  constructor
  · intro v
    exact o.unique hx h (by rw [zero_smul,sub_zero]; exact v)
  · intro e
    rwa [e,zero_smul,sub_zero] at h

lemma stable [T2Space E] {c : Chain (j+2) E} (hx : x ∈ X) (h : Rel X {x} c) :
    ∀ᶠ y in 𝓝[X] x, Van X {y} c ↔ Van X {x} c := by
  obtain ⟨s,hs⟩ := o.coefficient hx h
  filter_upwards [hs.near.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with y hy yx
  exact (o.stops yx hy).trans (o.stops hx hs).symm

end Orientation

def Filler (X : Set E) (b : Chain (j+1) E) (x : E) (c : Chain (j+2) E) :=
  On X c ∧ On {x}ᶜ (b-boundary (j+1) c)

lemma Filler.sub {b : Chain (j+1) E} {c d : Chain (j+2) E}
    (h : Filler X b x c) (g : Filler X b x d) : Rel X {x} (c-d) := by
  refine ⟨h.1.sub g.1,?_⟩
  rw [map_sub]
  convert g.2.sub h.2 using 1
  abel

def Family (X U : Set E) (b : Chain (j+1) E) (A : E → Chain (j+2) E) : Prop :=
  ∀ x ∈ U, Filler X b x (A x) ∧ ∀ᶠ y in 𝓝[U] x, Van X {y} (A x - A y)

variable [T2Space E] {b : Chain (j+1) E}

theorem Orientation.family (o : Orientation X z) (s : U ⊆ X)
    (cont : U.Nonempty → ContractibleSpace U) (h : ∀ x ∈ U, Rel X {x} b) :
    ∃ A, Family X U b A := by
  classical
  by_cases ne : U.Nonempty
  · let _ : ContractibleSpace U := cont ne
    let L : Layers U (Chain (j+2) E) := {
      ok := fun x c => Filler X b x.val c
      eq := fun x c d => Van X {x.val} (c-d)
      has := fun x => o.off _ (s x.property) _ (h _ x.property)
      valid := by
        intro x c hc
        exact ((continuous_subtype_val.tendsto x).eventually hc.2.near).mono
          fun _ hy => ⟨hc.1,hy⟩
      refl := fun x c => by rw [sub_self]; exact Van.zero _ _
      sym := fun v => v.flip
      trans := fun a b => a.join b
      stable := by
        intro x c d hc hd
        have r : Tendsto (fun y : U => (y:E)) (𝓝 x) (𝓝[X] x.val) :=
          tendsto_nhdsWithin_iff.mpr ⟨continuous_subtype_val.tendsto _,
            Eventually.of_forall fun y => s y.property⟩
        exact r.eventually (o.stable (s x.property) (Filler.sub hc hd))
      matchLocal := by
        intro x c d hc hd
        obtain ⟨r,hr⟩ := o.coefficient (s x.property) (Filler.sub hc hd)
        refine ⟨d+r • z,?_,?_⟩
        · rwa [← sub_sub]
        · intro y e
          refine ⟨e.1.add (o.inside.scale r),?_⟩
          rw [map_add,map_smul,o.bd,smul_zero,add_zero]
          exact e.2
    }
    obtain ⟨f,hf,nf⟩ := L.global_section
    let A := fun x => if e : x ∈ U then f ⟨x,e⟩ else 0
    have a (y : U) : A y.val = f y := by simp [A,y.property]
    refine ⟨A,?_⟩
    intro x hx
    let u : U := ⟨x,hx⟩
    change Filler X b u.val (A u.val) ∧ ∀ᶠ y in 𝓝[U] u.val, Van X {y} (A u.val - A y)
    rw [a,nhdsWithin_eq_map_subtype_coe]
    refine ⟨hf u,?_⟩
    rw [eventually_map]
    exact (nf u).mono fun y hy => by rw [a y]; exact hy
  · exact ⟨fun _ => 0,fun x hx => False.elim (ne ⟨x,hx⟩)⟩

end LocalCap
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter
open scoped Topology BigOperators
noncomputable section
namespace LocalCap

variable {E I : Type} [TopologicalSpace E] {X U : Set E} {j : ℕ}
    {z : Chain (j+2) E} {V : I → Set E} {d : I → I → I → ℚ}
    {B : I → Chain (j+1) E} {Q : I → I → Chain (j+2) E}

structure Gluing (X : Set E) (z : Chain (j+2) E) (V : I → Set E)
    (d : I → I → I → ℚ) (B : I → Chain (j+1) E) (Q : I → I → Chain (j+2) E) : Prop where
  cycles : ∀ i, ∀ x ∈ V i, Rel X {x} (B i)
  inside : ∀ i k, On X (Q i k)
  overlap : ∀ i k, ∀ x ∈ V i ∩ V k, On {x}ᶜ (B i - B k - boundary (j+1) (Q i k))
  triple : ∀ i k r, ∀ x ∈ V i ∩ V k ∩ V r,
    On {x}ᶜ (Q k r - Q i r + Q i k - d i k r • z)

variable [T2Space E]

lemma Orientation.uniform (o : Orientation X z)
    (s : U ⊆ X) (p : IsPreconnected U) {D : E → Chain (j+2) E}
    (h : ∀ x ∈ U, Rel X {x} (D x))
    (n : ∀ x ∈ U, ∀ᶠ y in 𝓝[U] x, Van X {y} (D x - D y)) :
    ∃ r : ℚ, ∀ x ∈ U, Van X {x} (D x - r • z) := by
  by_cases ne : U.Nonempty
  · obtain ⟨x,hx⟩ := ne
    obtain ⟨r,hr⟩ := o.coefficient (s hx) (h _ hx)
    let P := fun u => Van X {u} (D u - r • z)
    have near (u) (hu : u ∈ U) : ∀ᶠ y in 𝓝[U] u, P u ↔ P y := by
      have v := (h u hu).sub ((Rel.cycle o.inside o.bd {u}).scale r)
      filter_upwards [n u hu,(o.stable (s hu) v).filter_mono (nhdsWithin_mono u s)] with y e f
      exact ⟨fun a => e.flip.join (f.mpr a),fun b => f.mp (e.join b)⟩
    refine ⟨r,fun y hy => ?_⟩
    exact (p.induction₂ (fun u w => P u ↔ P w) near
      (fun _ _ _ _ _ _ e f => e.trans f) (fun _ _ _ _ e => e.symm) hx hy).mp hr
  · exact ⟨0,fun x hx => False.elim (ne ⟨x,hx⟩)⟩

lemma Gluing.solve (o : Orientation X z) (g : Gluing X z V d B Q)
    (sub : ∀ i, V i ⊆ X) (cont : ∀ i, (V i).Nonempty → ContractibleSpace (V i))
    (pre : ∀ i k, IsPreconnected (V i ∩ V k)) :
    ∃ a : I → I → ℚ, ∀ i k r, ∀ _ ∈ V i ∩ V k ∩ V r,
      d i k r = a k r - a i r + a i k := by
  choose A h using fun i => o.family (sub i) (cont i) (g.cycles i)
  let W := fun i k x => A k x - A i x + Q i k
  have rel (i k) (x) (hx : x ∈ V i ∩ V k) : Rel X {x} (W i k x) := by
    have a := (h i x hx.1).1
    have b := (h k x hx.2).1
    refine ⟨(b.1.sub a.1).add (g.inside _ _),?_⟩
    unfold W
    rw [map_add,map_sub]
    convert (a.2.sub b.2).sub (g.overlap i k x hx) using 1
    abel
  have near (i k) (x) (hx : x ∈ V i ∩ V k) :
      ∀ᶠ y in 𝓝[V i ∩ V k] x, Van X {y} (W i k x - W i k y) := by
    have a := (h i x hx.1).2
    have b := (h k x hx.2).2
    filter_upwards [a.filter_mono (nhdsWithin_mono _ inter_subset_left),
      b.filter_mono (nhdsWithin_mono _ inter_subset_right)] with y e f
    unfold W
    convert f.sub e using 1
    abel
  choose a ha using fun i k =>
    o.uniform (inter_subset_left.trans (sub i)) (pre i k) (rel i k) (near i k)
  refine ⟨a,?_⟩
  intro i k r x hx
  have hi := hx.1.1
  have hk := hx.1.2
  have hr := hx.2
  have b := ((ha k r x ⟨hk,hr⟩).sub (ha i r x ⟨hi,hr⟩)).add (ha i k x hx.1)
  apply o.unique (sub i hi) (Van.off (g.triple i k r x hx) X)
  rw [add_smul,sub_smul]
  unfold W at b
  convert b using 1
  abel

end LocalCap
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter
open scoped Topology BigOperators
noncomputable section
namespace LocalCap

variable {E I : Type} [TopologicalSpace E] {j : ℕ}

def gen (s : Simplex j E) : Chain j E := Finsupp.single s 1

def drop0 (s : Simplex (j+1) E) : Simplex j E := simplexFace s 0

def first (l : E → I) (s : Simplex j E) := l (s (_root_.stdSimplex.vertex 0))

def tailSum (s : Simplex (j+1) E) : Chain j E :=
  ∑ i : Fin (j+1), ((-1:ℚ)^i.val) • gen (simplexFace s i.succ)

lemma gen_bd (s : Simplex (j+1) E) :
    boundary j (gen s) = gen (drop0 s) - tailSum s := by
  have e : boundary j (gen s) =
      ∑ i : Fin (j+2), ((-1:ℚ)^i.val) • gen (simplexFace s i) := by
    simp only [gen,boundary,Finsupp.linearCombination_single,one_smul,
      Finsupp.smul_single,smul_eq_mul,mul_one]
  rw [e,Fin.sum_univ_succ,sub_eq_add_neg,tailSum,← Finset.sum_neg_distrib]
  simp only [Fin.val_zero,pow_zero,one_smul,Fin.val_succ,pow_succ,mul_neg_one,
    neg_smul,drop0]

lemma first_skip (l : E → I) (s : Simplex (j+1) E) (i : Fin (j+1)) :
    first l (simplexFace s i.succ) = first l s := by
  change l (s (_root_.stdSimplex.map i.succ.succAbove (_root_.stdSimplex.vertex 0))) = _
  rw [_root_.stdSimplex.map_vertex,Fin.succ_succAbove_zero]
  rfl

lemma drop_skip (s : Simplex (j+2) E) (i : Fin (j+2)) :
    drop0 (simplexFace s i.succ) = simplexFace (drop0 s) i := by
  apply ContinuousMap.ext
  intro x
  change s (_root_.stdSimplex.map i.succ.succAbove (_root_.stdSimplex.map Fin.succ x)) =
    s (_root_.stdSimplex.map Fin.succ (_root_.stdSimplex.map i.succAbove x))
  rw [_root_.stdSimplex.map_comp_apply,_root_.stdSimplex.map_comp_apply]
  congr 2
  exact funext (Fin.succ_succAbove_succ i)

def cap0 (l : E → I) (a : I → ℚ) (j : ℕ) : Chain j E →ₗ[ℚ] Chain j E :=
  Finsupp.linearCombination ℚ fun s => a (first l s) • gen s

def cap1 (l : E → I) (a : I → I → ℚ) (j : ℕ) :
    Chain (j+1) E →ₗ[ℚ] Chain j E :=
  Finsupp.linearCombination ℚ fun s => a (first l s) (first l (drop0 s)) • gen (drop0 s)

def cap2 (l : E → I) (a : I → I → I → ℚ) (j : ℕ) :
    Chain (j+2) E →ₗ[ℚ] Chain j E :=
  Finsupp.linearCombination ℚ fun s =>
    a (first l s) (first l (drop0 s)) (first l (drop0 (drop0 s))) • gen (drop0 (drop0 s))

lemma cap0_gen (l : E → I) (a : I → ℚ) (s : Simplex j E) :
    cap0 l a j (gen s) = a (first l s) • gen s := by
  rw [gen,cap0,Finsupp.linearCombination_single,one_smul]
  rfl

lemma cap1_gen (l : E → I) (a : I → I → ℚ) (s : Simplex (j+1) E) :
    cap1 l a j (gen s) = a (first l s) (first l (drop0 s)) • gen (drop0 s) := by
  rw [gen,cap1,Finsupp.linearCombination_single,one_smul]

lemma cap2_gen (l : E → I) (a : I → I → I → ℚ) (s : Simplex (j+2) E) :
    cap2 l a j (gen s) =
      a (first l s) (first l (drop0 s)) (first l (drop0 (drop0 s))) • gen (drop0 (drop0 s)) := by
  rw [gen,cap2,Finsupp.linearCombination_single,one_smul]

lemma cap0_tail (l : E → I) (a : I → ℚ) (s : Simplex (j+1) E) :
    cap0 l a j (tailSum s) = a (first l s) • tailSum s := by
  rw [tailSum,map_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,cap0_gen,first_skip,smul_comm]

lemma cap1_tail (l : E → I) (a : I → I → ℚ) (s : Simplex (j+2) E) :
    cap1 l a j (tailSum s) =
      a (first l s) (first l (drop0 (drop0 s))) • gen (drop0 (drop0 s)) -
      a (first l s) (first l (drop0 s)) • tailSum (drop0 s) := by
  rw [tailSum,map_sum,Fin.sum_univ_succ,tailSum,Finset.smul_sum,sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  congr 1
  · rw [map_smul,Fin.val_zero,pow_zero,one_smul,cap1_gen,first_skip,drop_skip]
    rfl
  · apply Finset.sum_congr rfl
    intro i _
    rw [map_smul,Fin.val_succ,pow_succ,mul_neg_one,neg_smul,cap1_gen,first_skip,
      drop_skip,first_skip,smul_comm]

def del0 (a : I → ℚ) : I → I → ℚ := fun i j => a i - a j
def del1 (a : I → I → ℚ) : I → I → I → ℚ :=
  fun i j k => a j k - a i k + a i j

lemma cap0_bd (l : E → I) (a : I → ℚ) (c : Chain (j+1) E) (h : boundary j c = 0) :
    boundary j (cap0 l a (j+1) c) = cap1 l (del0 a) j c := by
  suffices e : boundary j (cap0 l a (j+1) c) - cap0 l a j (boundary j c) = cap1 l (del0 a) j c by
    rwa [h,map_zero,sub_zero] at e
  apply WordPrism.agree (((boundary j).comp (cap0 l a (j+1))) -
    (cap0 l a j).comp (boundary j)) (cap1 l (del0 a) j) c
  intro s _
  change boundary j (cap0 l a (j+1) (gen s)) - cap0 l a j (boundary j (gen s)) =
    cap1 l (del0 a) j (gen s)
  rw [cap0_gen,map_smul,gen_bd,smul_sub,map_sub,cap0_gen,cap0_tail,cap1_gen,
    del0,sub_smul]
  abel

lemma cap1_bd (l : E → I) (a : I → I → ℚ) (c : Chain (j+2) E)
    (h : boundary (j+1) c = 0) :
    boundary j (cap1 l a (j+1) c) = cap2 l (del1 a) j c := by
  suffices e : boundary j (cap1 l a (j+1) c) + cap1 l a j (boundary (j+1) c) =
      cap2 l (del1 a) j c by rwa [h,map_zero,add_zero] at e
  apply WordPrism.agree (((boundary j).comp (cap1 l a (j+1))) +
    (cap1 l a j).comp (boundary (j+1))) (cap2 l (del1 a) j) c
  intro s _
  change boundary j (cap1 l a (j+1) (gen s)) + cap1 l a j (boundary (j+1) (gen s)) =
    cap2 l (del1 a) j (gen s)
  rw [cap1_gen,map_smul,gen_bd,smul_sub,gen_bd,map_sub,cap1_gen,cap1_tail,cap2_gen,
    del1,add_smul,sub_smul]
  abel

end LocalCap
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter
open scoped Topology BigOperators
noncomputable section
namespace LocalCap

variable {E I : Type} [TopologicalSpace E] {X : Set E} {j k : ℕ}
    {z : Chain (j+2) E} {V : I → Set E} {d : I → I → I → ℚ} {l : E → I}

lemma On.linear (L : Chain j E →ₗ[ℚ] Chain k E) (c : Chain j E)
    (h : ∀ s, c s ≠ 0 → On X (L (gen s))) : On X (L c) :=
  WordPrism.carry L c (fun t => ∀ y, t y ∈ X) h

lemma On.drop {s : Simplex (j+1) E} (h : ∀ y, s y ∈ X) :
    ∀ y, drop0 s y ∈ X := fun y => h (_root_.stdSimplex.map Fin.succ y)

lemma On.cap_one (l : E → I) (a : I → I → ℚ) (h : On X z) :
    On X (cap1 l a (j+1) z) := by
  apply On.linear
  intro s hs
  rw [cap1_gen]
  exact (On.atom _ (On.drop (h _ hs))).scale _

lemma On.cap_zero (l : E → I) (a : I → ℚ) (h : On X z) :
    On X (cap0 l a (j+2) z) := by
  apply On.linear
  intro s hs
  rw [cap0_gen]
  exact (On.atom _ (h _ hs)).scale _

def rear (j : ℕ) : C(BarySimplex j,BarySimplex (j+2)) :=
  ⟨_root_.stdSimplex.map (fun i : Fin (j+1) => (⟨2+i.val, by omega⟩ : Fin (j+3))),
    _root_.stdSimplex.continuous_map _⟩

lemma drop_rear (s : Simplex (j+2) E) : drop0 (drop0 s) = s.comp (rear j) := by
  apply ContinuousMap.ext
  intro x
  change s (_root_.stdSimplex.map Fin.succ (_root_.stdSimplex.map Fin.succ x)) =
    s (_root_.stdSimplex.map (fun i : Fin (j+1) => (⟨2+i.val, by omega⟩ : Fin (j+3))) x)
  rw [_root_.stdSimplex.map_comp_apply]
  congr 2
  funext i
  exact Fin.ext (by simp; omega)

lemma first1 (l : E → I) (s : Simplex (j+2) E) :
    first l (drop0 s) = l (s (_root_.stdSimplex.vertex 1)) := by
  change l (s (_root_.stdSimplex.map Fin.succ (_root_.stdSimplex.vertex 0))) = _
  rw [_root_.stdSimplex.map_vertex,Fin.succ_zero_eq_one]

lemma first2 (l : E → I) (s : Simplex (j+2) E) :
    first l (drop0 (drop0 s)) = l (s (_root_.stdSimplex.vertex 2)) := by
  change l (s (_root_.stdSimplex.map Fin.succ
    (_root_.stdSimplex.map Fin.succ (_root_.stdSimplex.vertex 0)))) = _
  rw [_root_.stdSimplex.map_vertex,_root_.stdSimplex.map_vertex,
    Fin.succ_zero_eq_one,Fin.succ_one_eq_two]

def Marked (V : I → Set E) (l : E → I) (z : Chain (j+2) E) : Prop :=
  ∀ s, z s ≠ 0 → ∀ x i, s x ∈ V (l (s (_root_.stdSimplex.vertex i)))

def Four (V : I → Set E) (d : I → I → I → ℚ) : Prop :=
  ∀ i k p q, ∀ _ ∈ V i ∩ V k ∩ V p ∩ V q, d k p q - d i p q + d i k q - d i k p = 0

lemma Marked.hit (h : Marked V l z) {s : Simplex (j+2) E} (hs : z s ≠ 0) (y) :
    s y ∈ V (first l s) ∩ V (first l (drop0 s)) ∩ V (first l (drop0 (drop0 s))) := by
  rw [first1,first2]
  exact ⟨⟨h _ hs y 0,h _ hs y 1⟩,h _ hs y 2⟩

lemma test_off {x : E} (L : Chain (j+2) E →ₗ[ℚ] Chain k E)
    (h : Marked V l z)
    (zero : ∀ s, x ∈ V (first l s) ∩ V (first l (drop0 s)) ∩ V (first l (drop0 (drop0 s))) →
      L (gen s) = 0)
    (away : ∀ s, (∀ y, s y ∈ ({x}ᶜ : Set E)) → On {x}ᶜ (L (gen s))) :
    On {x}ᶜ (L z) := by
  apply On.linear
  intro s hs
  by_cases e : ∃ y, s y = x
  · obtain ⟨y,rfl⟩ := e
    rw [zero _ (h.hit hs y)]
    exact On.zero _
  · exact away s fun y hy => e ⟨y,hy⟩

end LocalCap
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter
open scoped Topology BigOperators
noncomputable section
namespace LocalCap

variable {E I : Type} [TopologicalSpace E] {X K L U V : Set E} {j m : ℕ}

lemma On.off_point {c : Chain j E} (h : On Kᶜ c) {x : E} (hx : x ∈ K) : On {x}ᶜ c :=
  h.mono (compl_subset_compl.mpr (singleton_subset_iff.mpr hx))

lemma On.all_off {c : Chain j E} (h : ∀ x ∈ K, On {x}ᶜ c) : On Kᶜ c := by
  intro s hs t hx
  exact h (s t) hx s hs t rfl

lemma Van.at_point {c : Chain j E} (h : Van X K c) {x : E} (hx : x ∈ K) :
    Van X {x} c := h.restrict (singleton_subset_iff.mpr hx)

/-- Correct two fillers. The new filler agrees with the first one on K and
the prescribed transition is retained on K ∩ L. The supported correction in
Cut.split is taken in the complement of the overlap. -/
lemma merge_fillers (ck : IsClosed K) (cl : IsClosed L) {c : Chain j E}
    {a b : Chain (j+1) E} {q : Chain (j+2) E}
    (hc : On X c) (ha : On X a) (hb : On X b) (hq : On X q)
    (ea : On Kᶜ (c-boundary j a)) (eb : On Lᶜ (c-boundary j b))
    (eq : On (K ∩ L)ᶜ (a-b-boundary (j+1) q)) :
    ∃ (d : Chain (j+1) E) (t : Chain (j+2) E),
      On X d ∧ On X t ∧ On (K ∪ L)ᶜ (c-boundary j d) ∧
      On Kᶜ (d-a) ∧ On Lᶜ (d-b-boundary (j+1) t) ∧ On (K ∩ L)ᶜ (t-q) := by
  let S := X ∩ (K ∩ L)ᶜ
  have cut : Cut (X ∩ Kᶜ) (X ∩ Lᶜ) (boundary j (a-b-boundary (j+1) q)) :=
    ⟨_,_,((hc.sub ha.bd).both ea).neg,(hc.sub hb.bd).both eb,by
      rw [map_sub,map_sub,bd_bd]; abel⟩
  have onS : On S (a-b-boundary (j+1) q) := ((ha.sub hb).sub hq.bd).both eq
  have e := eq
  rw [compl_inter] at e
  obtain ⟨w,hw,p,r,hp,hr,er⟩ :=
    Cut.split (U := X ∩ Kᶜ) (V := X ∩ Lᶜ) onS ck.isOpen_compl cl.isOpen_compl e
      (fun _ h => ⟨h.1.1,h.2⟩) (fun _ h => ⟨h.1.1,h.2⟩) cut
  have u : On Kᶜ (a-p-a) := by
    convert (hp.mono inter_subset_right).neg using 1
    abel
  have v : On Lᶜ (a-p-b-boundary (j+1) (q+w)) := by
    rw [map_add]
    convert hr.mono inter_subset_right using 1
    rw [show a - p - b - (boundary (j+1) q + boundary (j+1) w) =
        (a-b-boundary (j+1) q-boundary (j+1) w)-p by abel,er]
    abel
  refine ⟨a-p,q+w,ha.sub (hp.mono inter_subset_left),hq.add (hw.mono inter_subset_left),
    ?_,u,v,?_⟩
  · rw [compl_union]
    apply On.both
    · have f := ea.sub u.bd
      rw [map_sub] at f
      convert f using 1
      abel
    · have f := eb.sub v.bd
      rw [map_sub,map_sub,bd_bd] at f
      convert f using 1
      abel
  · rw [add_sub_cancel_left]
    exact hw.mono inter_subset_right

variable [T2Space E] [Zero E]

lemma Atlas.local_top (atlas : Atlas X (j+1)) (ck : IsCompact K)
    (sk : K ⊆ X) {z : Chain (j+1) E} (hz : On X z)
    (v : ∀ x ∈ K, Van X {x} z) : Van X K z := by
  let P := fun T : Set E => IsCompact T ∧ T ⊆ X ∧ Van X T z
  have f : ∀ x ∈ K, ∃ B ∈ 𝓝[K] x, ∀ T, P T → P (T ∪ B) := by
    intro x hx
    obtain ⟨u,hu,h⟩ := v x hx
    obtain ⟨w,B,n,cB,sB,s,_⟩ := atlas.box_near (sk hx)
      ((compact_carrier _).isClosed.isOpen_compl.mem_nhds (misses.mp h))
    have b : Van X B z := ⟨u,hu,(on_carrier _).mono fun y hy h' => s h' hy⟩
    have t : B ⊆ X := sB.trans inter_subset_left
    refine ⟨_,nhdsWithin_mono x sk n,?_⟩
    rintro T ⟨cT,sT,vT⟩
    refine ⟨cT.union cB,union_subset sT t,Van.union_of_triv cT.isClosed cB.isClosed ?_ hz vT b⟩
    exact atlas.high (cT.inter_right cB.isClosed) (inter_subset_right.trans t) _ (by omega)
  obtain ⟨T,t,_,_,h⟩ := compact_fold ck P
    ⟨isCompact_empty,empty_subset _,Van.empty _ _⟩ f
  exact h.restrict t

/-- Glue top-dimensional fillers which agree modulo local boundaries on the
overlap. Both resulting local classes, and the actual boundary condition,
are retained. -/
lemma Atlas.merge_top (atlas : Atlas X (j+2)) (ck : IsCompact K) (cl : IsCompact L)
    (sk : K ⊆ X) {c : Chain (j+1) E} {a b : Chain (j+2) E}
    (hc : On X c) (ha : On X a) (hb : On X b)
    (ea : On Kᶜ (c-boundary (j+1) a)) (eb : On Lᶜ (c-boundary (j+1) b))
    (agree : ∀ x ∈ K ∩ L, Van X {x} (a-b)) :
    ∃ d : Chain (j+2) E, On X d ∧ On (K ∪ L)ᶜ (c-boundary (j+1) d) ∧
      Van X K (d-a) ∧ Van X L (d-b) := by
  obtain ⟨q,hq,eq⟩ := atlas.local_top (ck.inter_right cl.isClosed)
    (inter_subset_left.trans sk) (ha.sub hb) agree
  obtain ⟨d,t,hd,ht,ed,u,v,_⟩ := merge_fillers ck.isClosed cl.isClosed hc ha hb hq ea eb eq
  exact ⟨d,hd,ed,Van.off u X,t,ht,v⟩

end LocalCap
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter
open scoped Topology BigOperators
noncomputable section
namespace LocalCap

variable {E I : Type} [TopologicalSpace E] {X K L U V : Set E} {j m : ℕ}

variable [T2Space E] [Zero E]

/-- Turn a section of local relative fillers into one chain on a compact
subset. The values are compared modulo local top-dimensional boundaries. -/
lemma Family.compact (atlas : Atlas X (j+2))
    {b : Chain (j+1) E} {A : E → Chain (j+2) E}
    (fam : Family X U b A) (hb : On X b) (ck : IsCompact K) (sk : K ⊆ X) (su : K ⊆ U) :
    ∃ q, On X q ∧ On Kᶜ (b-boundary (j+1) q) ∧
      ∀ x ∈ K, Van X {x} (q-A x) := by
  let P := fun T : Set E => IsCompact T ∧ T ⊆ K ∧
    ∃ q, On X q ∧ On Tᶜ (b-boundary (j+1) q) ∧ ∀ x ∈ T, Van X {x} (q-A x)
  have emp : P ∅ := by
    refine ⟨isCompact_empty,empty_subset _,0,On.zero _,?_,fun _ h => h.elim⟩
    rw [compl_empty]
    exact On.univ _
  have step (x : E) (hx : x ∈ K) : ∃ B ∈ 𝓝[K] x, ∀ T, P T → P (T ∪ B) := by
    obtain ⟨⟨ha,ea⟩,near⟩ := fam x (su hx)
    have good : ∀ᶠ y in 𝓝[U] x, On {y}ᶜ (b-boundary (j+1) (A x)) ∧
        Van X {y} (A x-A y) := (ea.near.filter_mono nhdsWithin_le_nhds).and near
    obtain ⟨D,nD,sD⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp good
    obtain ⟨_,B,nB,cB,_,bD,_⟩ := atlas.box_near (sk hx) nD
    have r (y : E) (hy : y ∈ B ∩ K) :
        On {y}ᶜ (b-boundary (j+1) (A x)) ∧ Van X {y} (A x-A y) :=
      sD ⟨bD hy.1,su hy.2⟩
    have c := cB.inter_right ck.isClosed
    refine ⟨B ∩ K,inter_mem (nhdsWithin_mono x sk nB) self_mem_nhdsWithin,?_⟩
    rintro T ⟨cT,sT,q,hq,eq,agree⟩
    obtain ⟨d,hd,ed,l,u⟩ := atlas.merge_top cT c (sT.trans sk) hb hq ha eq
      (On.all_off fun y hy => (r y hy).1)
      (fun y hy => (agree y hy.1).join (r y hy.2).2.flip)
    refine ⟨cT.union c,union_subset sT inter_subset_right,d,hd,ed,?_⟩
    rintro y (hy|hy)
    · exact (l.at_point hy).join (agree y hy)
    · exact (u.at_point hy).join (r y hy).2
  obtain ⟨T,t,_,_,q,hq,eq,h⟩ := compact_fold ck P emp step
  exact ⟨q,hq,eq.mono (compl_subset_compl.mpr t),fun x hx => h x (t hx)⟩

end LocalCap
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter
open scoped Topology BigOperators
noncomputable section
namespace LocalCap

variable {E I : Type} [TopologicalSpace E] {X K L U V : Set E} {j m : ℕ}

variable {c : Chain j E} {S : I → Set E}
    {B : I → Chain (j+1) E} {Q : I → I → Chain (j+2) E}

/-- Two layers of compatible fillers over compact pieces. -/
structure Descent (X : Set E) (c : Chain j E) (S : I → Set E)
    (B : I → Chain (j+1) E) (Q : I → I → Chain (j+2) E) : Prop where
  base : On X c
  comp : ∀ i, IsCompact (S i)
  sub : ∀ i, S i ⊆ X
  one : ∀ i, On X (B i)
  fill : ∀ i, On (S i)ᶜ (c-boundary j (B i))
  two : ∀ i k, On X (Q i k)
  pair : ∀ i k, On (S i ∩ S k)ᶜ (B i-B k-boundary (j+1) (Q i k))
  triple : ∀ i k l, ∀ x ∈ S i ∩ S k ∩ S l, Van X {x} (Q k l-Q i l+Q i k)

/-- A compatible filler on the union constructed so far. -/
structure Stage (X : Set E) (c : Chain j E) (S : I → Set E)
    (B : I → Chain (j+1) E) (Q : I → I → Chain (j+2) E)
    (K : Set E) (u : Chain (j+1) E) (A : I → Chain (j+2) E) : Prop where
  comp : IsCompact K
  sub : K ⊆ X
  one : On X u
  fill : On Kᶜ (c-boundary j u)
  two : ∀ i, On X (A i)
  pair : ∀ i, On (K ∩ S i)ᶜ (u-B i-boundary (j+1) (A i))
  triple : ∀ i k, ∀ x ∈ K ∩ S i ∩ S k, Van X {x} (A i - A k + Q i k)

lemma Stage.empty (X : Set E) (c : Chain j E) (S : I → Set E)
    (B : I → Chain (j+1) E) (Q : I → I → Chain (j+2) E) :
    Stage X c S B Q ∅ 0 (fun _ => 0) := by
  refine ⟨isCompact_empty,empty_subset _,On.zero _,?_,fun _ => On.zero _,?_,?_⟩
  · rw [compl_empty]; exact On.univ _
  · intro i; rw [empty_inter,compl_empty]; exact On.univ _
  · intro i k x h; exact h.1.1.elim

variable [T2Space E] [Zero E] {u : Chain (j+1) E} {A : I → Chain (j+2) E}

lemma Stage.advance (stage : Stage X c S B Q K u A)
    (D : Descent X c S B Q) (atlas : Atlas X (j+2)) (l : I) :
    ∃ v R, Stage X c S B Q (K ∪ S l) v R := by
  obtain ⟨v,t,hv,ht,ev,old,new,glue⟩ := merge_fillers stage.comp.isClosed
    (D.comp l).isClosed D.base stage.one (D.one l) (stage.two l)
    stage.fill (D.fill l) (stage.pair l)
  have extend (i : I) :
      ∃ w, On X w ∧ On ((K ∪ S l) ∩ S i)ᶜ (v-B i-boundary (j+1) w) ∧
        Van X (K ∩ S i) (w-A i) ∧ Van X (S l ∩ S i) (w-(t+Q l i)) := by
    rw [union_inter_distrib_right]
    refine atlas.merge_top (stage.comp.inter_right (D.comp i).isClosed)
      ((D.comp l).inter_right (D.comp i).isClosed)
      (inter_subset_left.trans stage.sub) (hv.sub (D.one i)) (stage.two i)
      (ht.add (D.two l i)) ?_ ?_ ?_
    · have h := old.mono (compl_subset_compl.mpr (show K ∩ S i ⊆ K from inter_subset_left))
      convert h.add (stage.pair i) using 1
      abel
    · have h := new.mono (compl_subset_compl.mpr (show S l ∩ S i ⊆ S l from inter_subset_left))
      rw [map_add]
      convert h.add (D.pair l i) using 1
      abel
    · intro x hx
      have a := stage.triple l i x ⟨⟨hx.1.1,hx.2.1⟩,hx.1.2⟩
      have b := Van.off (glue.off_point (show x ∈ K ∩ S l from ⟨hx.1.1,hx.2.1⟩)) X
      convert (a.add b).scale (-1) using 1
      rw [neg_one_smul]
      abel
  choose R hR using extend
  refine ⟨v,R,stage.comp.union (D.comp l),union_subset stage.sub (D.sub l),hv,ev,
    fun i => (hR i).1,fun i => (hR i).2.1,?_⟩
  intro i k x hx
  rcases hx.1.1 with h | h
  · have a := ((hR i).2.2.1.at_point ⟨h,hx.1.2⟩).sub ((hR k).2.2.1.at_point ⟨h,hx.2⟩)
    convert a.add (stage.triple i k x ⟨⟨h,hx.1.2⟩,hx.2⟩) using 1
    abel
  · have a := ((hR i).2.2.2.at_point ⟨h,hx.1.2⟩).sub ((hR k).2.2.2.at_point ⟨h,hx.2⟩)
    convert a.add (D.triple l i k x ⟨⟨h,hx.1.2⟩,hx.2⟩) using 1
    abel

lemma Descent.fills [Fintype I] (D : Descent X c S B Q)
    (atlas : Atlas X (j+2)) (cover : X ⊆ ⋃ i, S i) : Fills X c := by
  classical
  have part (s : Finset I) : ∃ u A, Stage X c S B Q (⋃ i ∈ s, S i) u A := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty]
      exact ⟨_,_,Stage.empty _ _ _ _ _⟩
    | @insert i s _ ih =>
      obtain ⟨u,A,h⟩ := ih
      rw [Finset.set_biUnion_insert,union_comm]
      exact h.advance D atlas i
  obtain ⟨b,P,h⟩ := part Finset.univ
  have e : X ⊆ ⋃ i ∈ (Finset.univ : Finset I), S i := by simpa using cover
  have z := (D.base.sub h.one.bd).both (h.fill.mono (compl_subset_compl.mpr e))
  rw [inter_compl_self] at z
  exact ⟨b,h.one,(sub_eq_zero.mp z.empty).symm⟩

end LocalCap
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter
open scoped Topology BigOperators
noncomputable section
namespace LocalCap

variable {E I : Type} [TopologicalSpace E] {X K L U V : Set E} {j m : ℕ}

variable [T2Space E] {z : Chain (j+2) E} {c : Chain j E}
    {B : I → Chain (j+1) E} {W S : I → Set E}

/-- Differences of first fillers have an ordered family of local top
fillers. The order is B k - B i. -/
lemma Orientation.transitions (o : Orientation X z)
    (sub : ∀ i, W i ⊆ X) (cont : ∀ i k, (W i ∩ W k).Nonempty →
      ContractibleSpace (↥(W i ∩ W k)))
    (hb : ∀ i, On X (B i)) (eb : ∀ i, On (W i)ᶜ (c-boundary j (B i))) :
    ∃ A : I → I → E → Chain (j+2) E, ∀ i k, Family X (W i ∩ W k) (B k-B i) (A i k) := by
  have t (i k : I) (x : E) (hx : x ∈ W i ∩ W k) : Rel X {x} (B k-B i) := by
    refine ⟨(hb k).sub (hb i),?_⟩
    rw [map_sub]
    convert ((eb i).off_point hx.1).sub ((eb k).off_point hx.2) using 1
    abel
  choose A hA using fun i k =>
    o.family (inter_subset_left.trans (sub i)) (cont i k) (t i k)
  exact ⟨A,hA⟩

/-- On each triple the obstruction is a constant multiple of the orientation.
Uniqueness gives the cocycle condition on all ordered quadruples. -/
lemma Orientation.obstruction (o : Orientation X z)
    (sub : ∀ i, W i ⊆ X) (pre : ∀ i k r, IsPreconnected (W i ∩ W k ∩ W r))
    {A : I → I → E → Chain (j+2) E}
    (fam : ∀ i k, Family X (W i ∩ W k) (B k-B i) (A i k)) :
    ∃ d, Four W d ∧ ∀ i k r, ∀ x ∈ W i ∩ W k ∩ W r,
      Van X {x} (A k r x-A i r x+A i k x-d i k r • z) := by
  let C := fun i k r x => A k r x-A i r x+A i k x
  have rel (i k r : I) (x : E) (h : x ∈ W i ∩ W k ∩ W r) :
      Rel X {x} (C i k r x) := by
    have a := (fam k r x ⟨h.1.2,h.2⟩).1
    have b := (fam i r x ⟨h.1.1,h.2⟩).1
    have e := (fam i k x h.1).1
    refine ⟨(a.1.sub b.1).add e.1,?_⟩
    unfold C
    rw [map_add,map_sub]
    convert ((b.2.sub a.2).sub e.2) using 1
    abel
  have near (i k r : I) (x : E) (h : x ∈ W i ∩ W k ∩ W r) :
      ∀ᶠ y in 𝓝[W i ∩ W k ∩ W r] x, Van X {y} (C i k r x-C i k r y) := by
    have a := (fam k r x ⟨h.1.2,h.2⟩).2
    have b := (fam i r x ⟨h.1.1,h.2⟩).2
    have e := (fam i k x h.1).2
    have sa : W i ∩ W k ∩ W r ⊆ W k ∩ W r := fun _ hy => ⟨hy.1.2,hy.2⟩
    have sb : W i ∩ W k ∩ W r ⊆ W i ∩ W r := fun _ hy => ⟨hy.1.1,hy.2⟩
    filter_upwards [a.filter_mono (nhdsWithin_mono _ sa),
      b.filter_mono (nhdsWithin_mono _ sb),e.filter_mono (nhdsWithin_mono _ inter_subset_left)]
      with y f g l
    unfold C
    convert (f.sub g).add l using 1
    abel
  choose d hd using fun i k r =>
    o.uniform (inter_subset_left.trans (inter_subset_left.trans (sub i)))
      (pre i k r) (rel i k r) (near i k r)
  refine ⟨d,?_,hd⟩
  intro i k r a x hx
  have b := hd k r a x ⟨⟨hx.1.1.2,hx.1.2⟩,hx.2⟩
  have g := hd i r a x ⟨⟨hx.1.1.1,hx.1.2⟩,hx.2⟩
  have h := hd i k a x ⟨hx.1.1,hx.2⟩
  have e := hd i k r x hx.1
  by_contra hn
  apply o.nz x (sub i hx.1.1.1)
  apply Van.cancel _ hn
  rw [sub_smul,add_smul,sub_smul]
  unfold C at b g h e
  convert ((g.sub b).sub h).add e using 1
  abel

/-- Restrict all the transitions to closed cores without altering the
triple obstruction. -/
lemma Orientation.data [Zero E] (o : Orientation X z) (atlas : Atlas X (j+2))
    (sub : ∀ i, W i ⊆ X) (cont : ∀ i k, (W i ∩ W k).Nonempty →
      ContractibleSpace (↥(W i ∩ W k)))
    (pre : ∀ i k r, IsPreconnected (W i ∩ W k ∩ W r))
    (compact : ∀ i, IsCompact (S i)) (sm : ∀ i, S i ⊆ W i)
    (hb : ∀ i, On X (B i)) (eb : ∀ i, On (W i)ᶜ (c-boundary j (B i))) :
    ∃ (d : I → I → I → ℚ) (Q : I → I → Chain (j+2) E),
      Four W d ∧ (∀ i k, On X (Q i k)) ∧
      (∀ i k, On (S i ∩ S k)ᶜ (B k-B i-boundary (j+1) (Q i k))) ∧
      ∀ i k r, ∀ x ∈ S i ∩ S k ∩ S r, Van X {x} (Q k r-Q i r+Q i k-d i k r • z) := by
  obtain ⟨A,hA⟩ := o.transitions sub cont hb eb
  obtain ⟨d,f,v⟩ := o.obstruction sub pre hA
  choose Q hQ using fun i k => Family.compact atlas (hA i k) ((hb k).sub (hb i))
    ((compact i).inter_right (compact k).isClosed)
    (inter_subset_left.trans ((sm i).trans (sub i))) (inter_subset_inter (sm i) (sm k))
  refine ⟨d,Q,f,fun i k => (hQ i k).1,fun i k => (hQ i k).2.1,?_⟩
  intro i k r x hx
  have a := (hQ k r).2.2 x ⟨hx.1.2,hx.2⟩
  have b := (hQ i r).2.2 x ⟨hx.1.1,hx.2⟩
  have e := (hQ i k).2.2 x hx.1
  have g := v i k r x ⟨⟨sm i hx.1.1,sm k hx.1.2⟩,sm r hx.2⟩
  convert ((a.sub b).add e).add g using 1
  abel

end LocalCap
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter
open scoped Topology BigOperators
noncomputable section
namespace LocalCap

variable {E I : Type} [TopologicalSpace E] {X : Set E} {j : ℕ}
    {z : Chain (j+2) E} {V : I → Set E} {d : I → I → I → ℚ} {l : E → I}

lemma cap_layers (cz : boundary (j+1) z = 0)
    (h : Marked V l z) (f : Four V d) :
    (∀ i, ∀ x ∈ V i, On {x}ᶜ (cap2 l d j z-boundary j (cap1 l (d i) (j+1) z))) ∧
    (∀ i k, ∀ x ∈ V i ∩ V k, On {x}ᶜ
      (cap1 l (d k) (j+1) z-cap1 l (d i) (j+1) z-boundary (j+1) (cap0 l (d i k) (j+2) z))) ∧
    (∀ i k r, ∀ x ∈ V i ∩ V k ∩ V r, On {x}ᶜ
      (cap0 l (d k r) (j+2) z-cap0 l (d i r) (j+2) z+cap0 l (d i k) (j+2) z-d i k r • z)) := by
  refine ⟨?_,?_,?_⟩
  · intro i x hx
    rw [cap1_bd _ _ _ cz]
    refine test_off (cap2 l d j - cap2 l (del1 (d i)) j) h ?_ ?_
    · intro s a
      rw [LinearMap.sub_apply,cap2_gen,cap2_gen,← sub_smul]
      have e := f i _ _ _ x ⟨⟨⟨hx,a.1.1⟩,a.1.2⟩,a.2⟩
      unfold del1
      rw [show d (first l s) (first l (drop0 s)) (first l (drop0 (drop0 s))) -
        (d i (first l (drop0 s)) (first l (drop0 (drop0 s))) -
          d i (first l s) (first l (drop0 (drop0 s))) + d i (first l s) (first l (drop0 s))) = 0
        by linarith,zero_smul]
    · intro s a
      rw [LinearMap.sub_apply,cap2_gen,cap2_gen,← sub_smul]
      exact (On.atom _ (On.drop (On.drop a))).scale _
  · intro i k x hx
    rw [cap0_bd _ _ _ cz]
    refine test_off (cap1 l (d k) (j+1)-cap1 l (d i) (j+1)-
      cap1 l (del0 (d i k)) (j+1)) h ?_ ?_
    · intro s a
      rw [LinearMap.sub_apply,LinearMap.sub_apply,cap1_gen,cap1_gen,cap1_gen,
        ← sub_smul,← sub_smul]
      have e := f i k _ _ x ⟨⟨hx,a.1.1⟩,a.1.2⟩
      unfold del0
      rw [show d k (first l s) (first l (drop0 s)) - d i (first l s) (first l (drop0 s)) -
        (d i k (first l s)-d i k (first l (drop0 s))) = 0 by linarith,zero_smul]
    · intro s a
      rw [LinearMap.sub_apply,LinearMap.sub_apply,cap1_gen,cap1_gen,cap1_gen,
        ← sub_smul,← sub_smul]
      exact (On.atom _ (On.drop a)).scale _
  · intro i k r x hx
    refine test_off (cap0 l (d k r) (j+2) - cap0 l (d i r) (j+2) +
      cap0 l (d i k) (j+2) - d i k r • LinearMap.id) h ?_ ?_
    · intro s a
      rw [LinearMap.sub_apply,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,
        LinearMap.id_apply,cap0_gen,cap0_gen,cap0_gen,← sub_smul,← add_smul,← sub_smul,
        f i k r _ x ⟨hx,a.1.1⟩,zero_smul]
    · intro s a
      rw [LinearMap.sub_apply,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.smul_apply,
        LinearMap.id_apply,cap0_gen,cap0_gen,cap0_gen,← sub_smul,← add_smul,← sub_smul]
      exact (On.atom _ a).scale _

lemma On.cap_two (l : E → I) (d : I → I → I → ℚ) (h : On X z) :
    On X (cap2 l d j z) := by
  apply On.linear
  intro s hs
  rw [cap2_gen]
  exact (On.atom _ (On.drop (On.drop (h _ hs)))).scale _

/-- Subtract the capped cocycle, including its lower cap operators, to kill
the obstruction in degree two. -/
lemma Orientation.onto_cover [T2Space E] [Zero E] [Fintype I]
    (o : Orientation X z) (atlas : Atlas X (j+2))
    (sub : ∀ i, V i ⊆ X) (cont : ∀ i k, (V i ∩ V k).Nonempty →
      ContractibleSpace (↥(V i ∩ V k)))
    (pre : ∀ i k r, IsPreconnected (V i ∩ V k ∩ V r))
    {S : I → Set E} (compact : ∀ i, IsCompact (S i)) (sm : ∀ i, S i ⊆ V i)
    (cov : X ⊆ ⋃ i, S i) (h : Marked V l z)
    {c : Chain j E} (hc : On X c)
    (local_bd : ∀ i, Van X (V i) c) :
    ∃ d, Four V d ∧ Fills X (c-cap2 l d j z) := by
  choose B hb eb using local_bd
  obtain ⟨d,Q,f,hq,eq,tr⟩ := o.data atlas sub cont pre compact sm hb eb
  obtain ⟨ca,pair,triple⟩ := cap_layers o.bd h f
  let a := fun i => B i-cap1 l (d i) (j+1) z
  let P := fun i k => cap0 l (d i k) (j+2) z-Q i k
  have D : Descent X (c-cap2 l d j z) S a P := by
    refine ⟨hc.sub (On.cap_two _ _ o.inside),compact,
      fun i => (sm i).trans (sub i),
      fun i => (hb i).sub (On.cap_one _ _ o.inside),?_,
      fun i k => (On.cap_zero _ _ o.inside).sub (hq i k),?_,?_⟩
    · intro i
      apply On.all_off
      intro x hx
      unfold a
      rw [map_sub]
      convert ((eb i).off_point (sm i hx)).sub (ca i x (sm i hx)) using 1
      abel
    · intro i k
      apply On.all_off
      intro x hx
      have e := pair i k x ⟨sm i hx.1,sm k hx.2⟩
      unfold P a
      rw [map_sub]
      convert e.sub ((eq i k).off_point hx) using 1
      abel
    · intro i k r x hx
      have e := triple i k r x ⟨⟨sm i hx.1.1,sm k hx.1.2⟩,sm r hx.2⟩
      unfold P
      convert (Van.off e X).sub (tr i k r x hx) using 1
      abel
  exact ⟨d,f,D.fills atlas cov⟩

end LocalCap
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter
open scoped Topology BigOperators
noncomputable section
namespace LocalCap

variable {E : Type} [MetricSpace E] [Zero E] {X : Set E} {j : ℕ}

lemma Window.vanish_zero (w : Window X (Fin 2 → ℝ)) (a b : Fin 2 → ℝ)
    (c : Chain 0 E) : Van X (w.box a b) c := by
  have he (x y : BarySimplex 0) : x = y := by
    apply Subtype.ext
    funext i
    rw [show i = 0 from Fin.ext (by simp)]
    have a := x.2.2
    have b := y.2.2
    rw [Fin.sum_univ_one] at a b
    exact a.trans b.symm
  have cut : Cut w.dom (w.box a b)ᶜ c := by
    apply Cut.of_small
    intro s hs
    by_cases h : s (_root_.stdSimplex.vertex 0) ∈ w.box a b
    · left
      intro x
      rw [he x (_root_.stdSimplex.vertex 0)]
      exact w.box_dom a b h
    · right
      intro x
      rw [he x (_root_.stdSimplex.vertex 0)]
      exact h
  obtain ⟨u,v,hu,hv,rfl⟩ := cut
  let p : Fin 2 → ℝ := fun i => b i + 1
  have po : w.g p ∉ w.box a b := by
    apply w.avoid_back p trivial
    intro h
    have e := h.2 (0 : Fin 2)
    simp [p] at e
    exact one_pos.not_ge e
  have hp : On w.dom (point 0 (w.g p)) := point_on (w.dom_mem p) _
  let d := u - wt 0 u • point 0 (w.g p)
  have hd : On w.dom d := hu.sub (hp.scale _)
  have cd : Closed d := by
    refine ⟨trivial,fun _ => ?_⟩
    unfold d
    rw [map_sub,map_smul,point_wt,smul_eq_mul,mul_one,sub_self]
  have f := (fill_all (send_closed cd w.df hd)).send_to w.dg.continuousOn
    (show MapsTo w.g univ X from fun y _ => (w.dom_mem y).1)
  rw [send_back (Y:=Set.univ) w.df w.dg.continuousOn (fun _ _ => trivial) w.left hd] at f
  obtain ⟨q,hq,eq⟩ := f
  refine ⟨q,hq,?_⟩
  rw [eq]
  unfold d
  convert hv.add ((point_on (show w.g p ∈ (w.box a b)ᶜ from po) 0).scale (wt 0 u)) using 1
  abel

lemma Atlas.tiny (atlas : Atlas X (j+2)) (x : E) (hx : x ∈ X) :
    ∃ U, IsOpen U ∧ x ∈ U ∧
      ∀ c : Chain j E, On X c → IsCycle c → Van X (X ∩ U) c := by
  obtain ⟨w,hw⟩ := atlas x hx
  obtain ⟨a,b,ab,nb,_⟩ := w.basis hw (D:=Set.univ) univ_mem
  obtain ⟨T,nT,sT⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp nb
  obtain ⟨U,uT,op,xu⟩ := mem_nhds_iff.mp nT
  have g : X ∩ U ⊆ w.box a b := fun _ h => sT ⟨uT h.2,h.1⟩
  refine ⟨U,op,xu,?_⟩
  intro c hc cyc
  apply Van.restrict _ g
  cases j with
  | zero => exact w.vanish_zero _ _ c
  | succ k =>
    apply (w.box_facts ab).off k _ c (Rel.cycle hc cyc _)
    rw [Fintype.card_fin]
    omega

lemma Atlas.small (atlas : Atlas X (j+2)) (comp : IsCompact X) :
    ∃ δ > (0:ℝ), ∀ Y : Set E, Y ⊆ X →
      (∀ x ∈ Y, ∀ y ∈ Y, dist x y < δ) →
      ∀ c : Chain j E, On X c → IsCycle c → Van X Y c := by
  choose U op mem tiny using fun x : X => atlas.tiny x.val x.property
  obtain ⟨δ,pos,h⟩ := lebesgue_number_lemma_of_metric comp op
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,mem ⟨x,hx⟩⟩)
  refine ⟨δ,pos,?_⟩
  intro Y sy dm c hc cc
  by_cases ne : Y.Nonempty
  · obtain ⟨x,hx⟩ := ne
    obtain ⟨i,s⟩ := h x (sy hx)
    exact (tiny i c hc cc).restrict fun y hy => ⟨sy hy,s (dm y hy x hx)⟩
  · rw [not_nonempty_iff_eq_empty.mp ne]
    exact Van.empty _ _

end LocalCap
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter
open SmallChainsProof.W863RegisteredSubdivision SmallChainsProof.W863SmallChains
open scoped Topology BigOperators
noncomputable section
namespace LocalCap

variable {E I : Type} [MetricSpace E] {X : Set E} {j : ℕ}
    {U : I → Set E} {z : Chain (j+2) E}

/-- The two kinds of contractibility consequences used in descent. -/
lemma two_three
    (ct : ∀ T : Set I, T.Nonempty → (X ∩ ⋂ i ∈ T, U i).Nonempty →
      ContractibleSpace (↥(X ∩ ⋂ i ∈ T, U i))) :
    (∀ i k, ((X ∩ U i) ∩ (X ∩ U k)).Nonempty →
       ContractibleSpace (↥((X ∩ U i) ∩ (X ∩ U k)))) ∧
    ∀ i k r, IsPreconnected ((X ∩ U i) ∩ (X ∩ U k) ∩ (X ∩ U r)) := by
  classical
  constructor
  · intro i k
    let T : Set I := {i,k}
    have e : (X ∩ U i) ∩ (X ∩ U k) = X ∩ ⋂ l ∈ T, U l := by
      ext x
      simp [T]
      tauto
    rw [e]
    exact ct T ⟨i,by simp [T]⟩
  · intro i k r
    let T : Set I := {i,k,r}
    have e : (X ∩ U i) ∩ (X ∩ U k) ∩ (X ∩ U r) = X ∩ ⋂ l ∈ T, U l := by
      ext x
      simp [T]
      tauto
    rw [e]
    by_cases ne : (X ∩ ⋂ i ∈ T, U i).Nonempty
    · let _ := ct T ⟨i,by simp [T]⟩ ne
      exact isPreconnected_iff_preconnectedSpace.mpr inferInstance
    · rw [not_nonempty_iff_eq_empty.mp ne]
      exact isPreconnected_empty

end LocalCap
end

end

end

section

section

open OMA.S_wp_hodge_conjecture Set Filter Metric
open scoped Topology BigOperators
noncomputable section
namespace LocalCap

variable {E : Type} [TopologicalSpace E] {j : ℕ} {U V : Set E}

def Witness (A : Set E) (j : ℕ) : Prop :=
  ∃ c : Chain j E, On A c ∧ Closed c ∧ ¬ Fills A c

/-- A filling of a cycle already split into two parts admits a cut
on the intersection with exactly the prescribed boundary. -/
lemma cut_for_filling (op : IsOpen U) (oq : IsOpen V)
    {a b : Chain j E} (ha : On U a) (hb : On V b)
    (f : Fills (U ∪ V) (a-b)) :
    ∃ u, On (U ∩ V) (a - boundary j u) := by
  obtain ⟨d,hd,eq⟩ := f
  have cut : Cut U V (boundary j d) := ⟨a,-b,ha,hb.neg,by rw [eq,sub_eq_add_neg]⟩
  obtain ⟨w,_,u,v,hu,hv,e⟩ := Cut.split hd op oq hd inter_subset_right inter_subset_right cut
  have g := congrArg (boundary j) e
  rw [map_sub,bd_bd,sub_zero,eq,map_add] at g
  refine ⟨u,(ha.sub hu.bd).both ?_⟩
  rw [show a-boundary j u = b+boundary j v by
    rw [sub_eq_iff_eq_add]
    rw [sub_eq_iff_eq_add.mp g]
    abel]
  exact hb.add hv.bd

lemma witness_zero (op : IsOpen U) (oq : IsOpen V) (dis : U ∩ V = ∅)
    (l : U.Nonempty) (r : V.Nonempty) : Witness (U ∪ V) 0 := by
  obtain ⟨x,hx⟩ := l
  obtain ⟨y,hy⟩ := r
  refine ⟨point 0 x - point 0 y,
    ((point_on hx _).mono subset_union_left).sub ((point_on hy _).mono subset_union_right),
    ⟨trivial,fun _ => by rw [map_sub,point_wt,point_wt,sub_self]⟩,?_⟩
  intro f
  obtain ⟨u,h⟩ := cut_for_filling op oq (point_on hx _) (point_on hy _) f
  rw [dis] at h
  have e := congrArg (wt 0) h.empty
  rw [map_sub,point_wt,wt_bd,parity_zero,zero_mul,sub_zero,map_zero] at e
  exact one_ne_zero e

lemma suspend (op : IsOpen U) (oq : IsOpen V)
    (al : Acyclic U j) (ar : Acyclic V j)
    (w : Witness (U ∩ V) j) : Witness (U ∪ V) (j+1) := by
  obtain ⟨z,hz,c,nf⟩ := w
  obtain ⟨a,ha,ea⟩ := al _ (hz.mono inter_subset_left) c
  obtain ⟨b,hb,eb⟩ := ar _ (hz.mono inter_subset_right) c
  refine ⟨a-b,(ha.mono subset_union_left).sub (hb.mono subset_union_right),
    Closed.pos (by rw [map_sub,ea,eb,sub_self]),?_⟩
  intro f
  obtain ⟨u,h⟩ := cut_for_filling op oq ha hb f
  exact nf ⟨_,h,by rw [map_sub,bd_bd,ea,sub_zero]⟩

end LocalCap
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter Metric
open scoped Topology BigOperators
noncomputable section
namespace LocalCap

variable {ι : Type} [Fintype ι] {a b : ι → ℝ}

lemma puncture_box (ab : a ≤ b) (I : Finset ι) (j : ℕ) (size : I.card = j+1) :
    Witness (outside a b I) j := by
  classical
  induction I using Finset.induction_on generalizing j with
  | empty => simp at size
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
    rw [Finset.card_insert_of_notMem hi,Nat.succ.injEq] at size
    rw [union]
    have op : IsOpen U := (outside_open _ _ _).union (slab_open isOpen_Iio _)
    have oq : IsOpen V := (outside_open _ _ _).union (slab_open isOpen_Ioi _)
    cases j with
    | zero =>
      have g : D = ∅ := by simp [D,Finset.card_eq_zero.mp size,outside]
      exact witness_zero op oq (inter.trans g)
        ⟨fun _ => a i - 1,.inr (sub_lt_self (a i) zero_lt_one)⟩
        ⟨fun _ => b i + 1,.inr (lt_add_one (b i))⟩
    | succ j =>
      refine suspend op oq (spread_coordinate hi a b (convex_Iio _) Set.nonempty_Iio _)
        (spread_coordinate hi a b (convex_Ioi _) Set.nonempty_Ioi _) ?_
      rw [inter]
      exact ih _ size

lemma puncture_witness (ab : a ≤ b) (j : ℕ) (e : Fintype.card ι = j+1) :
    Witness (Icc a b)ᶜ j := by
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
  exact puncture_box ab _ j (by rwa [Finset.card_univ])

lemma puncture_origin (j : ℕ) :
    ∃ c : Chain (j+1) (Fin (j+1) → ℝ), Rel univ {0} c ∧ ¬ Van univ {0} c := by
  obtain ⟨z,hz,cl,nf⟩ := puncture_witness (le_refl (0 : Fin (j+1) → ℝ)) j
    (Fintype.card_fin _)
  rw [Icc_self] at hz nf
  obtain ⟨c,hc,ec⟩ := fill_all cl
  refine ⟨c,⟨hc,ec.symm ▸ hz⟩,?_⟩
  intro v
  apply nf
  rw [← ec]
  exact v.fill_bd

end LocalCap
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter Metric
open scoped Topology BigOperators
noncomputable section
namespace LocalCap

open WordPrism
variable {A E : Type} [TopologicalSpace A] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {j : ℕ} {f g : A → E} {S : Set A} {W : Set E}

def across (H : (n : ℕ) → Simplex n A → Block n E) (n : ℕ) :
    Chain n A →ₗ[ℚ] Chain (n+1) E :=
  Finsupp.linearCombination ℚ (fun s => prism (H n s))

omit [NormedSpace ℝ E] in
lemma across_one (H : (n : ℕ) → Simplex n A → Block n E) {n : ℕ} (s : Simplex n A) :
    across H n (Finsupp.single s 1) = prism (H n s) := by
  rw [across,Finsupp.linearCombination_single,one_smul]

omit [NormedSpace ℝ E] in
lemma across_bound (G : (n : ℕ) → Simplex n A → Prop)
    (H : (n : ℕ) → Simplex n A → Block n E) (f g : A → E)
    (start : ∀ n s, G n s → slice (H n s) 0 = sendSimplex f s)
    (finish : ∀ n s, G n s → slice (H n s) 1 = sendSimplex g s)
    (nat : ∀ n s, G (n+1) s → ∀ i x r,
      H (n+1) s (_root_.stdSimplex.map (Fin.succAbove i) x,r) =
        H n (simplexFace s i) (x,r))
    {j : ℕ} (c : Chain j A) (hc : IsCycle c) (good : ∀ s, c s ≠ 0 → G j s) :
    edge j (across H j c) = send f j c - send g j c := by
  cases j with
  | zero =>
    refine agree ((edge 0).comp (across H 0)) (send f 0 - send g 0) c ?_
    intro s hs
    rw [LinearMap.comp_apply,LinearMap.sub_apply,send_one,across_one,send_one,
      prism,read_edge _ (block_edge _),base_bridge,read_ends,
      start _ _ (good _ hs),finish _ _ (good _ hs)]
  | succ j =>
    have h : edge (j+1) (across H (j+1) c) =
        (send f (j+1) c - send g (j+1) c) - across H j (edge j c) := by
      refine agree ((edge (j+1)).comp (across H (j+1)))
        ((send f (j+1) - send g (j+1)) - (across H j).comp (edge j)) c ?_
      intro s hs
      rw [LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.sub_apply,
        send_one,LinearMap.comp_apply,across_one,send_one,prism,
        read_edge _ (block_edge _),step_bridge,map_sub,read_ends,start _ _ (good _ hs),
        finish _ _ (good _ hs),boundary_single,map_sum,map_sum,edge_unit,map_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [map_zsmul,map_zsmul,map_zsmul,across_one]
      exact congrArg (fun z : Chain (j+1) E => (-1:ℤ)^i.val • z)
        (prism_face _ _ i (nat j s (good s hs) i))
    change edge j c = 0 at hc
    rw [h,hc,map_zero,sub_zero]

def straight (f g : A → E) (n : ℕ) (s : Simplex n A) : Block n E :=
  ⟨fun p => sendSimplex f s p.1 +
      p.2.val 1 • (sendSimplex g s p.1-sendSimplex f s p.1),by
    have a := (sendSimplex f s).continuous.comp (continuous_fst (Y:=BarySimplex 1))
    have b := (sendSimplex g s).continuous.comp (continuous_fst (Y:=BarySimplex 1))
    have t : Continuous (fun p : BarySimplex n × BarySimplex 1 => p.2.val 1) :=
      (continuous_apply _).comp (continuous_subtype_val.comp continuous_snd)
    exact a.add (t.smul (b.sub a))⟩

lemma straight_eval (df : ContinuousOn f S) (dg : ContinuousOn g S)
    {s : Simplex j A} (h : ∀ y, s y ∈ S) (x : BarySimplex j) (r : BarySimplex 1) :
    straight f g j s (x,r) = f (s x) + r.val 1 • (g (s x)-f (s x)) := by
  change sendSimplex f s x + r.val 1 • (sendSimplex g s x - sendSimplex f s x) = _
  rw [send_eval df h,send_eval dg h]

lemma straight_fill {c : Chain j A} (df : ContinuousOn f S) (dg : ContinuousOn g S)
    (hc : On S c) (cc : IsCycle c)
    (inside : ∀ x ∈ S, ∀ r ∈ Icc (0:ℝ) 1, f x + r • (g x-f x) ∈ W) :
    Fills W (send f j c - send g j c) := by
  refine ⟨across (straight f g) j c,?_,?_⟩
  · refine carry (across (straight f g) j) c (fun s : Simplex (j+1) E => ∀ x, s x ∈ W) ?_
    intro s hs
    rw [across_one]
    apply prism_inside
    rintro ⟨x,r⟩
    rw [straight_eval df dg (hc s hs)]
    exact inside _ (hc s hs x) _ ⟨r.property.1 _,_root_.stdSimplex.le_one _ _⟩
  · refine across_bound (fun _ s => ∀ x, s x ∈ S) (straight f g) f g ?_ ?_ ?_ c cc hc
    · intro n s h
      apply ContinuousMap.ext
      intro x
      simp [slice,straight]
    · intro n s h
      apply ContinuousMap.ext
      intro x
      simp [slice,straight]
    · intro n s h i x r
      rw [straight_eval df dg h,straight_eval df dg
        (s:=simplexFace s i) (fun y => h (_root_.stdSimplex.map i.succAbove y))]
      rfl

lemma straight_van {c : Chain (j+1) A} (df : ContinuousOn f S) (dg : ContinuousOn g S)
    (hc : On S c) {K : Set A} {B : Set E} (bd : On K (boundary j c))
    (inside : ∀ x ∈ S, x ∈ K → ∀ r ∈ Icc (0:ℝ) 1, f x + r • (g x-f x) ∉ B) :
    Van univ B (send f (j+1) c - send g (j+1) c) := by
  apply Van.of_fill_bd
  rw [map_sub,send_bd df hc,send_bd dg hc]
  exact straight_fill (df.mono inter_subset_left) (dg.mono inter_subset_left)
    (hc.bd.both bd) (Closed.bd c).1 (fun x hx => inside x hx.1 hx.2)

end LocalCap
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter Metric
open scoped Topology BigOperators
noncomputable section
namespace LocalCap

variable {E D F : Type} [TopologicalSpace E] [NormedAddCommGroup D]
    [TopologicalSpace F] {j : ℕ} {X : Set E}

lemma send_eq [Zero F] {f g : E → F} (df : ContinuousOn f X) (dg : ContinuousOn g X)
    (e : EqOn f g X) {c : Chain j E} (hc : On X c) :
    send f j c = send g j c := by
  apply WordPrism.agree _ _ c
  intro s hs
  rw [send_one,send_one]
  congr 1
  apply ContinuousMap.ext
  intro x
  rw [send_eval df (hc s hs),send_eval dg (hc s hs),e (hc s hs x)]

lemma send_then [Zero F] {f : E → D} {g : D → F} (df : ContinuousOn f X)
    (dg : Continuous g) {c : Chain j E} (hc : On X c) :
    send g j (send f j c) = send (g ∘ f) j c := by
  apply WordPrism.agree ((send g j).comp (send f j)) _ c
  intro s hs
  rw [LinearMap.comp_apply,send_one,send_one,send_one]
  congr 1
  apply ContinuousMap.ext
  intro x
  rw [send_eval (dg.continuousOn (s:=univ)) (fun _ => trivial),send_eval df (hc s hs),
    send_eval (dg.comp_continuousOn df) (hc s hs)]
  rfl

lemma send_identity [Zero E] (c : Chain j E) : send id j c = c := by
  apply WordPrism.agree _ LinearMap.id c
  intro s _
  rw [LinearMap.id_apply,send_one]
  congr 1
  apply ContinuousMap.ext
  intro y
  exact send_eval (X:=univ) (f:=id) (s:=s) continuous_id.continuousOn (fun _ => trivial) y

structure Plate (X : Set E) (D : Type) [TopologicalSpace D] where
  V : Set E
  T : Set D
  up : E → D
  down : D → E
  ov : IsOpen V
  ot : IsOpen T
  df : ContinuousOn up (X ∩ V)
  dg : ContinuousOn down T
  ft : MapsTo up (X ∩ V) T
  gt : MapsTo down T (X ∩ V)
  left : ∀ y ∈ X ∩ V, down (up y) = y
  right : ∀ y ∈ T, up (down y) = y

namespace Plate
variable (w : Plate X D) {x : E} {c : Chain j E}

def dom := X ∩ w.V

def coords (x : E) (z : E) := w.up z - w.up x

def source (x : E) := (fun z => z+w.up x) ⁻¹' w.T

def chart (x : E) (z : D) := w.down (z+w.up x)

lemma os (x : E) : IsOpen (w.source x) :=
  w.ot.preimage (continuous_id.add continuous_const)

lemma oin (hx : x ∈ w.dom) : (0:D) ∈ w.source x := by
  change (0:D)+w.up x ∈ w.T
  rw [zero_add]
  exact w.ft hx

lemma lower (x : E) : MapsTo (w.chart x) (w.source x) w.dom :=
  fun _ h => w.gt h

lemma raise (x : E) : MapsTo (w.coords x) w.dom (w.source x) := by
  intro y hy
  change w.up y - w.up x + w.up x ∈ w.T
  rw [sub_add_cancel]
  exact w.ft hy

lemma cu (x : E) : ContinuousOn (w.coords x) w.dom := w.df.sub continuousOn_const

lemma cd (x : E) : ContinuousOn (w.chart x) (w.source x) :=
  w.dg.comp (continuous_id.add continuous_const).continuousOn (fun _ h => h)

lemma cu_cd (x : E) (z : D) (hz : z ∈ w.source x) : w.coords x (w.chart x z) = z := by
  rw [coords,chart,w.right _ hz,add_sub_cancel_right]

lemma cd_cu (x : E) (z : E) (hz : z ∈ w.dom) : w.chart x (w.coords x z) = z := by
  rw [coords,chart,sub_add_cancel,w.left _ hz]

lemma center (x : E) : w.coords x x = 0 := sub_self _

lemma inject (x : E) (hx : x ∈ w.dom) (z : E) (hz : z ∈ w.dom) (ne : z ∉ ({x} : Set E)) :
    w.coords x z ∉ ({0} : Set D) := by
  intro h
  have e : w.coords x z = w.coords x x := (show w.coords x z = 0 from h).trans (w.center _).symm
  apply ne
  change z = x
  calc
    _ = w.chart x (w.coords x z) := (w.cd_cu _ _ hz).symm
    _ = w.chart x (w.coords x x) := by rw [e]
    _ = x := w.cd_cu _ _ hx

lemma away (x : E) (z : D) (hz : z ∈ w.source x) (ne : z ∉ ({0} : Set D)) :
    w.chart x z ∉ ({x} : Set E) := by
  intro e
  exact ne ((w.cu_cd _ _ hz).symm.trans (by rw [show w.chart x z = x from e,w.center]))

variable [Zero E] [T2Space E]

lemma transfer (hx : x ∈ w.dom) (hc : On w.dom c) :
    Van X {x} c ↔ Van univ {0} (send (w.coords x) j c) := by
  constructor
  · intro v
    have e := v.excise w.ov isClosed_singleton (singleton_subset_iff.mpr hx.2) hc
    exact e.send_to hc (w.cu _) (fun _ _ => trivial) (w.inject _ hx)
  · intro v
    have h := hc.send_to (w.cu _) (w.raise x)
    have g := v.excise (w.os _) isClosed_singleton (singleton_subset_iff.mpr (w.oin hx))
      (h.mono (subset_inter (subset_univ _) Subset.rfl))
    rw [univ_inter] at g
    have u := g.send_to h (w.cd _) (w.lower _) (w.away _)
    rw [send_back (w.cu _) (w.cd _) (w.raise _) (w.cd_cu _) hc] at u
    exact u.mono inter_subset_left

end Plate

end LocalCap
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter Metric
open scoped Topology BigOperators
noncomputable section
namespace LocalCap

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    [FiniteDimensional ℂ D] {j : ℕ}

def linearArc (L : D →L[ℂ] D) (z : ℂ) (v : D) := v + z • (L v - v)

/-- Singular parameters lie over the finite set of eigenvalues of L - 1. -/
lemma finite_bad (L : D →L[ℂ] D) :
    {z : ℂ | ∃ v : D, v ≠ 0 ∧ linearArc L z v = 0}.Finite := by
  let A : Module.End ℂ D := L.toLinearMap - LinearMap.id
  have inj : Function.Injective (fun z : ℂ => -z⁻¹) := neg_injective.comp inv_injective
  apply (A.finite_hasEigenvalue.preimage inj.injOn).subset
  rintro z ⟨v,nv,e⟩
  have nz : z ≠ 0 := by
    rintro rfl
    exact nv (by simpa [linearArc] using e)
  have ev : z • A v = -v := eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans e)
  refine Module.End.hasEigenvalue_of_hasEigenvector (x:=v)
    ⟨Module.End.mem_eigenspace_iff.mpr ?_,nv⟩
  change A v = -z⁻¹ • v
  rw [← inv_smul_smul₀ nz (A v),ev,smul_neg,neg_smul]

omit [FiniteDimensional ℂ D] in
lemma arc_cont (L : D →L[ℂ] D) (z : ℂ) : Continuous (linearArc L z) :=
  continuous_id.add (continuous_const.smul (L.continuous.sub continuous_id))

omit [FiniteDimensional ℂ D] in
lemma arc_point (L : D →L[ℂ] D) (z w : ℂ) (v : D) (r : ℝ) :
    linearArc L z v + r • (linearArc L w v - linearArc L z v) =
      linearArc L (z + r • (w-z)) v := by
  rw [linearArc,linearArc,linearArc,add_sub_add_left_eq_sub,add_smul,
    smul_assoc,sub_smul,add_assoc]

lemma linear_orientation (L : D →L[ℂ] D) (inj : Function.Injective L)
    {c : Chain (j+1) D} (rel : Rel univ {0} c) :
    Van univ {0} (send L (j+1) c - c) := by
  let B := {z : ℂ | ∃ v : D, v ≠ 0 ∧ linearArc L z v = 0}
  have fin : B.Finite := finite_bad L
  have conn : IsConnected Bᶜ :=
    fin.countable.isConnected_compl_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num)
  have first : (0:ℂ) ∈ Bᶜ := by
    rintro ⟨v,nv,hv⟩
    exact nv (by simpa [linearArc] using hv)
  have last : (1:ℂ) ∈ Bᶜ := by
    rintro ⟨v,nv,hv⟩
    apply nv
    apply inj
    rw [map_zero]
    simpa [linearArc] using hv
  let a := fun z => send (linearArc L z) (j+1) c
  have step (z : ℂ) (hz : z ∈ Bᶜ) : ∀ᶠ w in 𝓝[Bᶜ] z, Van univ {0} (a z-a w) := by
    obtain ⟨r,pr,sub⟩ := Metric.isOpen_iff.mp fin.isClosed.isOpen_compl z hz
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z pr)] with w hw
    refine straight_van (arc_cont L z).continuousOn (arc_cont L w).continuousOn
      rel.inside rel.bd ?_
    intro v _ nv t ht
    rw [arc_point]
    have p : z + t • (w-z) ∈ ball z r := by
      rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ht.1]
      apply (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt
      rwa [← dist_eq_norm]
    intro e
    exact sub p ⟨v,nv,e⟩
  have act := conn.isPreconnected.induction₂ (fun z w => Van univ {0} (a z-a w)) step
    (fun _ _ _ _ _ _ h g => h.join g) (fun _ _ _ _ h => h.flip) last first
  have e : linearArc L 1 = L := by funext x; simp [linearArc]
  have f : linearArc L 0 = id := by funext x; simp [linearArc]
  unfold a at act
  rwa [e,f,send_identity] at act

end LocalCap
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter Metric
open scoped Topology BigOperators
noncomputable section
namespace LocalCap

variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]

/-- Local comparison of an immersion with its complex differential. -/
lemma punctured_estimate {f : D → D} {L : D →L[ℂ] D} {p : D}
    (df : HasFDerivAt f L p) (inj : Function.Injective L) :
    ∀ᶠ u in 𝓝 p, u ≠ p → ∀ r ∈ Icc (0:ℝ) 1,
      L (u-p) + r • (f u - f p - L (u-p)) ≠ 0 := by
  obtain ⟨A,hA,bound⟩ := L.toLinearMap.exists_antilipschitzWith (LinearMap.ker_eq_bot.mpr inj)
  have pa : 0 < (A:ℝ) := by exact_mod_cast hA
  have pos : 0 < 1/(2*(A:ℝ)) := by positivity
  filter_upwards [df.isLittleO.def pos] with u hu
  intro ne r hr eq
  change ‖f u - f p - L (u-p)‖ ≤ 1/(2*(A:ℝ))*‖u-p‖ at hu
  have v := bound.le_mul_dist u p
  change dist u p ≤ (A:ℝ) * dist (L u) (L p) at v
  rw [dist_eq_norm,dist_eq_norm,← map_sub] at v
  have g : ‖L (u-p)‖ ≤ 1/(2*(A:ℝ))*‖u-p‖ := by
    rw [eq_neg_of_add_eq_zero_left eq,norm_neg,norm_smul,Real.norm_of_nonneg hr.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hr.2).trans hu
  have h := v.trans (mul_le_mul_of_nonneg_left g pa.le)
  rw [← mul_assoc,show (A:ℝ)*(1/(2*(A:ℝ))) = 1/2 by field_simp] at h
  linarith [norm_pos_iff.mpr (sub_ne_zero.mpr ne)]

variable {E : Type} [TopologicalSpace E] {X : Set E} {x : E} {w v : Plate X D} {j : ℕ}

def CompatibleAt (x : E) (w v : Plate X D) : Prop :=
  ∃ L : D →L[ℂ] D, HasFDerivAt (v.up ∘ w.down) L (w.up x) ∧ Function.Injective L

lemma comparison_in_chart (hx : x ∈ w.dom) (hy : x ∈ v.dom)
    (compat : CompatibleAt x w v) :
    ∃ O, IsOpen O ∧ x ∈ O ∧ X ∩ O ⊆ w.dom ∩ v.dom ∧
      ∀ c : Chain (j+1) E, On (X ∩ O) c → On {x}ᶜ (boundary j c) →
        Van univ {0} (send (w.coords x) (j+1) c - send (v.coords x) (j+1) c) := by
  obtain ⟨L,dL,inj⟩ := compat
  have est := punctured_estimate dL inj
  obtain ⟨A,hA,oA,mem⟩ := _root_.mem_nhds_iff.mp est
  obtain ⟨B,bx,sb⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
    ((w.df _ hx).preimage_mem_nhdsWithin (oA.mem_nhds mem))
  obtain ⟨O,sub,op,xo⟩ := _root_.mem_nhds_iff.mp
    (inter_mem bx (inter_mem (w.ov.mem_nhds hx.2) (v.ov.mem_nhds hy.2)))
  have l : X ∩ O ⊆ w.dom := fun _ h => ⟨h.1,(sub h.2).2.1⟩
  have r : X ∩ O ⊆ v.dom := fun _ h => ⟨h.1,(sub h.2).2.2⟩
  refine ⟨O,op,xo,subset_inter l r,?_⟩
  intro c hc bd
  have rel : Rel univ {0} (send (w.coords x) (j+1) c) :=
    (show Rel w.dom {x} c from ⟨hc.mono l,bd⟩).send_to (w.cu x)
      (fun _ _ => trivial) (w.inject x hx)
  have h := linear_orientation L inj rel
  rw [send_then (w.cu x) L.continuous (hc.mono l)] at h
  refine h.flip.join (straight_van (L.continuous.comp_continuousOn ((w.cu x).mono l))
    ((v.cu x).mono r) hc bd ?_)
  intro y hy' ny t ht
  have p : w.up y ∈ A := sb ⟨(sub hy'.2).1,l hy'⟩
  have ne : w.up y ≠ w.up x := fun e => w.inject x hx y (l hy') ny (sub_eq_zero.mpr e)
  have result := hA p ne t ht
  simp only [Function.comp_apply,w.left _ (l hy'),w.left _ hx] at result
  exact result

end LocalCap
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter Metric
open scoped Topology BigOperators
noncomputable section
namespace LocalCap

variable {E D : Type} [TopologicalSpace E] [NormedAddCommGroup D]
    {X : Set E} {j : ℕ}

structure Stamp (w : Plate X D) (x : E) (q : Chain (j+1) D) (a : Chain (j+1) E) : Prop where
  center : x ∈ w.dom
  inside : On w.dom a
  cycle : Rel X {x} a
  value : Van univ {0} (send (w.coords x) (j+1) a - q)

variable {w : Plate X D} {x : E} {q : Chain (j+1) D} {a b : Chain (j+1) E}

lemma Plate.choose_stamp [Zero E] (hx : x ∈ w.dom) (hq : Rel univ {0} q) :
    ∃ a, Stamp w x q a := by
  obtain ⟨u,hu,e⟩ := hq.localize (w.os x) isClosed_singleton (singleton_subset_iff.mpr (w.oin hx))
  rw [univ_inter] at hu
  have v := hu.send_to (w.cd x) (w.lower x) (w.away x)
  refine ⟨_,hx,v.inside,⟨v.inside.mono inter_subset_left,v.bd⟩,?_⟩
  rw [send_back (w.cd x) (w.cu x) (w.lower x) (w.cu_cd x) hu.inside]
  exact e.flip

lemma Stamp.nonzero [Zero E] [T2Space E] (s : Stamp w x q a) (nq : ¬ Van univ {0} q) :
    ¬ Van X {x} a :=
  fun z => nq (s.value.flip.plus ((w.transfer s.center s.inside).mp z))

lemma Stamp.refine [Zero E] [T2Space E] (s : Stamp w x q a)
    (hb : On w.dom b) (g : Rel X {x} b) (e : Van X {x} (a-b)) :
    Stamp w x q b := by
  have d := (w.transfer s.center (s.inside.sub hb)).mp e
  rw [map_sub] at d
  exact ⟨s.center,hb,g,d.flip.join s.value⟩

lemma Stamp.same [Zero E] [T2Space E] (s : Stamp w x q a) (t : Stamp w x q b) :
    Van X {x} (a-b) := by
  apply (w.transfer s.center (s.inside.sub t.inside)).mpr
  rw [map_sub]
  exact s.value.join t.value.flip

lemma Stamp.near [NormedSpace ℝ D] [T2Space E] (s : Stamp w x q a) :
    ∀ᶠ y in 𝓝[X] x, Stamp w y q a := by
  let K := carrier (boundary j a)
  have sub : K ⊆ w.dom := s.inside.bd.carrier_sub
  have closed : IsClosed (w.up '' K) :=
    ((compact_carrier _).image_of_continuousOn (w.df.mono sub)).isClosed
  have outside : w.up x ∉ w.up '' K := by
    rintro ⟨z,hz,eq⟩
    have e : z = x := by
      calc
        _ = w.down (w.up z) := (w.left _ (sub hz)).symm
        _ = w.down (w.up x) := by rw [eq]
        _ = x := w.left _ s.center
    exact misses.mp s.cycle.bd (e ▸ hz)
  obtain ⟨r,pr,small⟩ := Metric.isOpen_iff.mp closed.isOpen_compl _ outside
  have dom : w.dom ∈ 𝓝[X] x := inter_mem self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds (w.ov.mem_nhds s.center.2))
  have nu : ∀ᶠ y in 𝓝[X] x, w.up y ∈ ball (w.up x) r := by
    have step := (w.df _ s.center).preimage_mem_nhdsWithin (ball_mem_nhds _ pr)
    exact (nhdsWithin_le_of_mem dom) step
  filter_upwards [dom,nu,s.cycle.bd.near.filter_mono nhdsWithin_le_nhds] with y hy dy bd
  refine ⟨hy,s.inside,⟨s.cycle.inside,bd⟩,Van.join ?_ s.value⟩
  refine straight_van (w.cu y) (w.cu x) s.inside (on_carrier _) ?_
  intro z _ hz t ht e
  have eq : (w.up z - w.up y) + t • ((w.up z - w.up x) - (w.up z - w.up y)) = 0 := e
  rw [sub_sub_sub_cancel_left] at eq
  have g : w.up z-w.up x = (1-t) • (w.up y-w.up x) := by
    have e' := eq_neg_of_add_eq_zero_right eq
    rw [sub_smul,one_smul,e']
    abel
  refine small ?_ ⟨z,hz,rfl⟩
  rw [mem_ball,dist_eq_norm,g,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
  apply (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ ht.1)).trans_lt
  rwa [← dist_eq_norm]

end LocalCap
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter Metric
open scoped Topology BigOperators
noncomputable section
namespace LocalCap

variable {E D : Type} [TopologicalSpace E] [Zero E] [T2Space E]
    [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
    {X : Set E} {j : ℕ} {w v : Plate X D} {x : E} {q : Chain (j+1) D}
    {a b : Chain (j+1) E}

/-- Normalize a single representative inside both charts by excision.
The coordinate transition acts trivially on its local class. -/
lemma Stamp.compare (s : Stamp w x q a) (t : Stamp v x q b) (h : CompatibleAt x w v) :
    Van X {x} (a-b) := by
  obtain ⟨O,op,xo,sub,g⟩ := comparison_in_chart (j:=j) s.center t.center h
  obtain ⟨c,hc,e⟩ := s.cycle.localize op isClosed_singleton (singleton_subset_iff.mpr xo)
  have m := s.refine (hc.inside.mono (sub.trans inter_subset_left))
    ⟨hc.inside.mono inter_subset_left,hc.bd⟩ e
  have n : Stamp v x q c :=
    ⟨t.center,hc.inside.mono (sub.trans inter_subset_right),m.cycle,
      (g c hc.inside hc.bd).flip.join m.value⟩
  exact e.join (n.same t)

theorem glue_orientation (atlas : Atlas X (j+2)) (ck : IsCompact X) (ne : X.Nonempty)
    (S : Set (Plate X D)) (cov : ∀ x ∈ X, ∃ w ∈ S, x ∈ w.dom)
    (compat : ∀ w ∈ S, ∀ v ∈ S, ∀ x ∈ w.dom ∩ v.dom, CompatibleAt x w v)
    (z : Chain (j+2) D) (rel : Rel univ {0} z) (nz : ¬ Van univ {0} z) :
    ∃ c : Chain (j+2) E, On X c ∧ IsCycle c ∧ ¬ Fills X c := by
  classical
  obtain ⟨p,hp⟩ := ne
  have : Nonempty (Plate X D) := ⟨(cov p hp).choose⟩
  choose! W good hW using cov
  choose! A hA using fun x hx => Plate.choose_stamp (hW x hx) rel
  have fam : Family X X (0 : Chain (j+1) E) A := by
    intro x hx
    refine ⟨⟨(hA x hx).cycle.inside,?_⟩,?_⟩
    · rw [zero_sub]
      exact (hA x hx).cycle.bd.neg
    filter_upwards [(hA x hx).near,self_mem_nhdsWithin] with y hy gy
    exact hy.compare (hA y gy) (compat _ (good x hx) _ (good y gy) _ ⟨hy.center,hW y gy⟩)
  obtain ⟨c,hc,bd,eq⟩ := Family.compact atlas fam (On.zero X) ck Subset.rfl Subset.rfl
  rw [zero_sub] at bd
  have e' := bd.neg
  rw [neg_neg] at e'
  have e := hc.bd.both e'
  rw [inter_compl_self] at e
  refine ⟨c,hc,e.empty,?_⟩
  rintro ⟨d,hd,ed⟩
  exact (hA p hp).nonzero nz ((eq p hp).flip.plus ⟨d,hd,by rw [ed,sub_self]; exact On.zero _⟩)

end LocalCap
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter Metric
open scoped Topology BigOperators
noncomputable section
namespace LocalCap

open FiberPiece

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

end LocalCap
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter Metric
open scoped Topology BigOperators
noncomputable section
namespace LocalCap

variable {n d : ℕ} {X : Set (HSpace n)} {w v : Plate X (HChartSpace d)} {x : HSpace n}

/-- The only data beyond the homeomorphism are a holomorphic lift and
the real rank condition from SmoothProj. -/
def Regular (w : Plate X (HChartSpace d)) :=
  ∃ g, HolLiftInto X w.T g ∧ w.down = projPt ∘ g ∧
    ∀ u ∈ w.T, Function.Injective (fderiv ℝ w.down u)

lemma regular_cover (hX : SmoothProj n d X) (x : HSpace n) (hx : x ∈ X) :
    ∃ w : Plate X (HChartSpace d), Regular w ∧ x ∈ w.dom := by
  obtain ⟨T,V,g,h,hg,ov,hv,im,ch,r,inj⟩ := hX.2.2 x hx
  have pair (y : HSpace n) (hy : y ∈ X ∩ V) : h y ∈ T ∧ projPt (g (h y)) = y := by
    rw [← im] at hy
    obtain ⟨u,hu,rfl⟩ := hy
    rw [r _ hu]
    exact ⟨hu,rfl⟩
  let w : Plate X (HChartSpace d) := {
    V := V
    T := T
    up := h
    down := projPt ∘ g
    ov := ov
    ot := hg.1
    df := ch
    dg := projective_cont hg
    ft := fun y hy => (pair y hy).1
    gt := fun y hy => im ▸ mem_image_of_mem _ hy
    left := fun y hy => (pair y hy).2
    right := r }
  exact ⟨w,⟨g,hg,rfl,inj⟩,hx,hv⟩

lemma overlap (hx : x ∈ w.dom) (hy : x ∈ v.dom) :
    ∀ᶠ u in 𝓝 (w.up x), u ∈ w.T ∧ w.down u ∈ v.dom := by
  have z := w.ft hx
  have d := (w.dg _ z).continuousAt (w.ot.mem_nhds z)
  have e : w.down (w.up x) ∈ v.V := by rw [w.left _ hx]; exact hy.2
  filter_upwards [w.ot.mem_nhds z,d.preimage_mem_nhds (v.ov.mem_nhds e)] with y h k
  exact ⟨h,(w.gt h).1,k⟩

lemma diff_transition (a : Regular w) (b : Regular v)
    (hx : x ∈ w.dom) (hy : x ∈ v.dom) : DifferentiableAt ℂ (v.up ∘ w.down) (w.up x) := by
  let p := w.up x
  let f := v.up ∘ w.down
  have hp : p ∈ w.T := w.ft hx
  have eq : w.down p = x := w.left _ hx
  have hq : f p ∈ v.T := v.ft (by rw [eq]; exact hy)
  have cont : ContinuousAt f p := by
    have tend : Tendsto w.down (𝓝 p) (𝓝[v.dom] (w.down p)) :=
      tendsto_nhdsWithin_iff.mpr ⟨((w.dg _ hp).continuousAt (w.ot.mem_nhds hp)).tendsto,
        (overlap hx hy).mono fun _ h => h.2⟩
    exact Tendsto.comp (v.df _ (show w.down p ∈ v.dom from eq.symm ▸ hy)) tend
  obtain ⟨g,hg,eg,_⟩ := a
  obtain ⟨h,hh,eh,inj⟩ := b
  have proj (u) (hu : w.down u ∈ v.dom) : projPt (g u) = projPt (h (f u)) := by
    change (projPt ∘ g) u = (projPt ∘ h) (v.up (w.down u))
    rw [← eg,← eh,v.left _ hu]
  obtain ⟨i,hi⟩ : ∃ i, g p i ≠ 0 := by
    by_contra! he
    exact (hg.2.2 _ hp).1 (funext he)
  have hj := same_coord hi (proj p (by rw [eq]; exact hy))
  have dg := (hg.2.1 p hp).differentiableAt (hg.1.mem_nhds hp)
  have dh := (hh.2.1 _ hq).differentiableAt (hh.1.mem_nhds hq)
  have iv := inj _ hq
  rw [eh] at iv
  refine diff_lift cont (norm_diff dh hj) (norm_diff dg hi) (norm_immersion dh hj iv) ?_
  filter_upwards [overlap hx hy,(differentiableAt_pi.mp dg i).continuousAt.eventually_ne hi]
    with u hu gu
  exact (normalized_eq gu (proj u hu.2)).symm

lemma compatible (a : Regular w) (b : Regular v)
    (hx : x ∈ w.dom) (hy : x ∈ v.dom) : CompatibleAt x w v := by
  have d1 := (diff_transition a b hx hy).hasFDerivAt
  have e := (diff_transition b a hy hx).hasFDerivAt
  have z : (v.up ∘ w.down) (w.up x) = v.up x := congrArg v.up (w.left _ hx)
  have g : HasFDerivAt (w.up ∘ v.down) (fderiv ℂ (w.up ∘ v.down) (v.up x))
      ((v.up ∘ w.down) (w.up x)) := by rw [z]; exact e
  have id_eq : id =ᶠ[𝓝 (w.up x)] (w.up ∘ v.down) ∘ (v.up ∘ w.down) := by
    filter_upwards [overlap hx hy] with u hu
    simp only [Function.comp_apply,v.left _ hu.2,w.right _ hu.1,id]
  have inv := ((g.comp _ d1).congr_of_eventuallyEq id_eq).unique (hasFDerivAt_id _)
  refine ⟨_,d1,?_⟩
  apply Function.LeftInverse.injective (g:=fderiv ℂ (w.up ∘ v.down) (v.up x))
  intro u
  exact congrArg (fun Q : HChartSpace d →L[ℂ] HChartSpace d => Q u) inv

end LocalCap
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter Metric
open scoped Topology BigOperators
noncomputable section
namespace LocalCap

lemma complex_origin (k : ℕ) :
    ∃ c : Chain (2*k+2) (HChartSpace (k+1)), Rel univ {0} c ∧ ¬ Van univ {0} c := by
  have dim : Module.finrank ℝ (Fin (2*k+2) → ℝ) =
      Module.finrank ℝ (HChartSpace (k+1)) := by
    rw [Module.finrank_pi,Fintype.card_fin]
    unfold HChartSpace
    rw [Module.finrank_pi_fintype]
    simp [Complex.finrank_real_complex]
    omega
  let e := Classical.choice (FiniteDimensional.nonempty_continuousLinearEquiv_iff_finrank_eq.mpr dim)
  obtain ⟨c,hc,nc⟩ := puncture_origin (2*k+1)
  have ne (z : Fin (2*k+2) → ℝ) (_ : z ∈ univ) (h : z ∉ ({0} : Set (Fin (2*k+2) → ℝ))) :
      e z ∉ ({0} : Set (HChartSpace (k+1))) := by
    intro f
    exact h (e.injective ((show e z = 0 from f).trans (map_zero e).symm))
  have ne' (z : HChartSpace (k+1)) (_ : z ∈ univ)
      (h : z ∉ ({0} : Set (HChartSpace (k+1)))) :
      e.symm z ∉ ({0} : Set (Fin (2*k+2) → ℝ)) := by
    intro f
    exact h (e.symm.injective ((show e.symm z = 0 from f).trans (map_zero e.symm).symm))
  have rel := hc.send_to e.continuous.continuousOn (fun _ _ => mem_univ _) ne
  refine ⟨_,rel,?_⟩
  intro v
  have g := v.send_to rel.inside e.symm.continuous.continuousOn (fun _ _ => mem_univ _) ne'
  rw [send_back e.continuous.continuousOn e.symm.continuous.continuousOn
    (fun _ _ => mem_univ _) (fun _ _ => e.symm_apply_apply _) hc.inside] at g
  exact nc g

theorem fundamental :
  ∀ (n k : ℕ) (X : Set (HSpace n)), SmoothProj n (k+1) X →
    ∃ t : Chain (2*k+2) (HSpace n), ChainIn X t ∧ IsCycle t ∧
      ¬ ∃ b, ChainIn X b ∧ boundary (2*k+2) b = t := by
  intro n k X hX
  obtain ⟨z,hz,nz⟩ := complex_origin k
  exact glue_orientation (complex_atlas hX) (projective_compact hX.1) hX.2.1.nonempty
    {w : Plate X (HChartSpace (k+1)) | Regular w} (regular_cover hX)
    (fun _ hw _ hv _ h => compatible hw hv h.1 h.2) z hz nz

end LocalCap
end

end

end

end

section

section

open OMA.S_wp_hodge_conjecture
open Set Filter Function
open scoped Topology BigOperators ContDiff
open SmallChainsProof.W863SupportClasses
open CechReading
namespace SmoothCap
noncomputable section

variable {n k q r : ℕ} {X : Set (HSpace n)}

lemma smooth_fundamental (h : SmoothProj n (k+1) X) :
    ∃ z : Chain (2*k+2) (HSpace n), ChainIn X z ∧ IsSmoothChain z ∧ IsCycle z ∧
      ¬ ∃ b, ChainIn X b ∧ boundary (2*k+2) b = z := by
  obtain ⟨u,xu,zu,nu⟩ := LocalCap.fundamental n k X h
  obtain ⟨z,xz,sz,cz,_,w,xw,ew⟩ := SoftCarrier.smooth_small h
    (U := fun _ : Unit => Set.univ) (fun _ => isOpen_univ) u xu zu
    (fun _ _ _ => ⟨(),mem_univ _⟩)
  refine ⟨z,xz,sz,cz,?_⟩
  rintro ⟨v,xv,ev⟩
  exact nu ⟨w+v,SoftCarrier.supported_sum xw xv,by rw [map_add,ew,ev,sub_add_cancel]⟩

end
end SmoothCap
end
section

open OMA.S_wp_hodge_conjecture Set Filter Metric
open scoped Topology BigOperators
noncomputable section
namespace ComplexDirection

open FiberPiece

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

open OMA.S_wp_hodge_conjecture FiberPiece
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

end ComplexDirection
end
end

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function MeasureTheory
open LocalPotential GraphTransfer LocalTrace LocalCap PuncturedCap
open VerifiedStokes.SimplexStokes VerifiedStokes.W863SimplexInterior
open scoped BigOperators Topology ContDiff
namespace PositiveTrace
noncomputable section
variable {n d k j : ℕ} {X : Set (HSpace n)} {x : HSpace n}
  {z : Chain (2*k+2) (HSpace n)}

lemma compare_small (hx : SmoothProj n (k+1) X) (mx : x ∈ X)
    (xz : ChainIn X z) (sz : IsSmoothChain z) (cz : IsCycle z) (nf : ¬ Fills X z)
    {P : Param (2*k+2) → HSpace n} {Q : HSpace n → Param (2*k+2)}
    (sp : ContDiff ℝ ∞ P) (sq : ContDiff ℝ ∞ Q)
    (hp : MapsTo P (Domain (2*k+2)) X)
    (inv : ∀ y ∈ Domain (2*k+2), Q ∘ P =ᶠ[𝓝 y] id)
    {t : Param (2*k+2)} (it : t ∈ interior (Domain (2*k+2)))
    (ht : ∀ i, 0 < CechReading.complete t i) (ex : P t = x) :
    ∃ (U : Set (HSpace n)) (r : ℝ), IsOpen U ∧ x ∈ U ∧ r ≠ 0 ∧
      ∀ B : AmbientForm (HSpace n) (2*k+2), ContDiff ℝ ∞ B →
      (∀ y ∈ X \ U, B y = 0) →
      (∫ w in Domain (2*k+2), B (P w) (fun i => fderiv ℝ P w (basisVec i))) =
        (r : ℂ) * period B z := by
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
  have sc : IsSmoothChain c := WordPrism.on_single IsSmoothSimplex _ ss _

  obtain ⟨a,r,b,xa,sa,xb,sb,eb⟩ := express hx mx xz sz cz nf hc sc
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
  refine ⟨U,(r : ℝ),ou,xu,?_,?_⟩
  · obtain ⟨B,sB,out,ne⟩ := local_volume (X:=X) sp sq inv s (fun _ => rfl) it ex ou xu
    intro hr
    have rc : (r:ℂ) = 0 := by exact_mod_cast (show r = 0 from Rat.cast_eq_zero.mp hr)
    exact ne ((eq B sB out).trans (by rw [rc,zero_mul]))
  intro B sB out
  rw [← period_formula B s P sp (fun _ => rfl)]
  simpa using eq B sB out


end
end PositiveTrace

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function MeasureTheory
open LocalPotential GraphTransfer LocalTrace LocalCap PuncturedCap
open VerifiedStokes.SimplexStokes VerifiedStokes.W863SimplexInterior
open scoped BigOperators Topology ContDiff
namespace PositiveTrace
noncomputable section
variable {n d k j : ℕ} {X : Set (HSpace n)} {x : HSpace n}
  {z : Chain (2*k+2) (HSpace n)}

def even (i : Fin d) : Fin (2*d) := ⟨2*i.val,by omega⟩
def odd (i : Fin d) : Fin (2*d) := ⟨2*i.val+1,by omega⟩
def label (i : Fin (2*d)) : Fin d := ⟨i.val/2,by omega⟩

lemma cases_pair (p : Fin (2*d) → Prop) (ev : ∀ j, p (even j)) (od : ∀ j, p (odd j))
    (i : Fin (2*d)) : p i := by
  by_cases h : i.val % 2 = 0
  · have e : i = even (label i) := by ext; simp only [even,label]; omega
    rw [e]
    exact ev _
  · have e : i = odd (label i) := by ext; simp only [odd,label]; omega
    rw [e]
    exact od _

def reframe (d : ℕ) : Param (2*d) ≃ₗ[ℝ] HChartSpace d where
  toFun t j := (t (even j) : ℂ) + (t (odd j) : ℂ)*Complex.I
  invFun u i := if i.val % 2 = 0 then (u (label i)).re else (u (label i)).im
  map_add' x y := by funext i; simp; ring
  map_smul' a x := by funext i; simp [Complex.real_smul]; ring
  left_inv t := by
    funext i
    apply cases_pair _ _ _ i
    · intro j
      have hj : label (even j) = j := by ext; simp [label,even]
      simp [hj,show (even j).val % 2 = 0 by simp [even]]
    · intro j
      have hj : label (odd j) = j := by ext; simp only [label,odd]; omega
      simp [hj,show (odd j).val % 2 ≠ 0 by simp only [odd]; omega]
  right_inv u := by
    funext j
    have he : label (even j) = j := by ext; simp [label,even]
    have ho : label (odd j) = j := by ext; simp only [label,odd]; omega
    simp [he,ho,show (even j).val % 2 = 0 by simp [even],
      show (odd j).val % 2 ≠ 0 by simp only [odd]; omega,Complex.re_add_im]

def coordinates (d : ℕ) := (reframe d).toContinuousLinearEquiv

def first (i : Fin d) : HChartSpace d := Pi.single i 1
def second (i : Fin d) : HChartSpace d := Complex.I • first i
def canonical (i : Fin (2*d)) : HChartSpace d :=
  if i.val % 2 = 0 then first (label i) else second (label i)

lemma phase (i : Fin (2*d)) :
    coordinates d (basisVec i) = canonical i := by
  funext j
  change (basisVec i (even j) : ℂ) + (basisVec i (odd j) : ℂ)*Complex.I = _
  have he : even j = i ↔ j = label i ∧ i.val % 2 = 0 := by
    rw [Fin.ext_iff,Fin.ext_iff]
    simp only [even,label]
    omega
  have ho : odd j = i ↔ j = label i ∧ i.val % 2 ≠ 0 := by
    rw [Fin.ext_iff,Fin.ext_iff]
    simp only [odd,label]
    omega
  simp only [basisVec,Pi.single_apply,he,ho]
  by_cases h : i.val % 2 = 0
  · by_cases g : j = label i <;> simp [canonical,first,h,g]
  · by_cases g : j = label i <;> simp [canonical,second,first,h,g]

end
end PositiveTrace

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function MeasureTheory
open LocalPotential GraphTransfer LocalTrace LocalCap PuncturedCap
open VerifiedStokes.SimplexStokes VerifiedStokes.W863SimplexInterior
open scoped BigOperators Topology ContDiff
namespace PositiveTrace
noncomputable section
variable {n d k j : ℕ} {X : Set (HSpace n)} {x : HSpace n}
  {z : Chain (2*k+2) (HSpace n)}

abbrev Tangent (n d : ℕ) := HChartSpace d →L[ℝ] HSpace n

def Oriented (X : Set (HSpace n)) (x : HSpace n) (D : Tangent n d) : Prop :=
  ∃ U : Set (HChartSpace d), ∃ g, HolLiftInto X U g ∧ ∃ u ∈ U,
    plot g u = x ∧ Injective D ∧ D = fderiv ℝ (plot g) u

lemma orient (C : Chart X d) (mx : x ∈ X) (hit : x ∈ C.V) :
    Oriented X x (frame C x) := by
  obtain ⟨m,e⟩ := C.right _ ⟨mx,hit⟩
  have eq : C.P =ᶠ[𝓝 (C.Q x)] plot C.g :=
    (C.hol.1.eventually_mem m).mono fun _ h => C.rep _ h
  have de : frame C x = fderiv ℝ (plot C.g) (C.Q x) := eq.fderiv_eq
  exact ⟨C.U,C.g,C.hol,C.Q x,m,eq.self_of_nhds.symm.trans e,de.symm ▸ C.reg _ m,de⟩

lemma transition_linear (C : Chart X d) (hit : x ∈ C.V) {D : Tangent n d}
    (o : Oriented X x D) :
    ∃ L : HChartSpace d →L[ℂ] HChartSpace d, Injective L ∧
      ∀ v, D v = frame C x (L v) := by
  obtain ⟨U,g,h,t,ht,rfl,inj,rfl⟩ := o
  have dg := (plot_smooth h t ht).differentiableAt (by simp)
  have dl := ComplexDirection.transition C h ht hit
  have eq : C.P ∘ (C.Q ∘ plot g) =ᶠ[𝓝 t] plot g := by
    filter_upwards [h.1.mem_nhds ht,dg.continuousAt.preimage_mem_nhds (C.op.mem_nhds hit)]
      with u hu cu
    exact (C.right _ ⟨(h.2.2 _ hu).2,cu⟩).2
  let L := fderiv ℂ (C.Q ∘ plot g) t
  have dp := eq.fderiv_eq (𝕜:=ℝ)
  rw [fderiv_comp _ (C.sm.differentiable (by simp) _) (dl.restrictScalars ℝ),
    dl.fderiv_restrictScalars ℝ] at dp
  have e (v) : fderiv ℝ (plot g) t v = frame C (plot g t) (L v) := by rw [← dp]; rfl
  exact ⟨L,fun u v hu => inj (by rw [e,e,hu]),e⟩

lemma all_dim : Module.finrank ℝ (HChartSpace d) = 2*d := by
  unfold HChartSpace
  rw [Module.finrank_pi_fintype]
  simp [Complex.finrank_real_complex,Nat.mul_comm]

lemma rescale (A : HSpace n [⋀^Fin (2*d)]→L[ℝ] ℂ) (F : Tangent n d)
    (L : HChartSpace d →L[ℂ] HChartSpace d) (hl : Injective L)
    (v : Fin (2*d) → HChartSpace d) :
    ∃ s : ℝ, 0 < s ∧ A (fun i => F (L (v i))) = s • A (F ∘ v) := by
  let M := L.toLinearMap.restrictScalars ℝ
  have pd : 0 < LinearMap.det M := by
    rw [show M = L.toLinearMap.restrictScalars ℝ by rfl,LinearMap.det_restrictScalars,
      Algebra.norm_complex_apply,Complex.normSq_pos]
    exact fun h => (LinearMap.det_eq_zero_iff_ker_ne_bot.mp h)
      (LinearMap.ker_eq_bot.mpr hl)
  let e := Module.finBasisOfFinrankEq ℝ _ (all_dim (d:=d))
  have aux (f : HChartSpace d [⋀^Fin (2*d)]→ₗ[ℝ] ℝ) :
      f (M ∘ v) = LinearMap.det M * f v := by
    rw [f.eq_smul_basis_det e]
    simp only [AlternatingMap.smul_apply,Module.Basis.det_comp,smul_eq_mul]
    ring
  let a := (A.compContinuousLinearMap F).toAlternatingMap
  refine ⟨_,pd,?_⟩
  apply Complex.ext
  · rw [Complex.smul_re,smul_eq_mul]
    exact aux (Complex.reCLM.toLinearMap.compAlternatingMap a)
  · rw [Complex.smul_im,smul_eq_mul]
    exact aux (Complex.imCLM.toLinearMap.compAlternatingMap a)

lemma compare (C : Chart X d) (hit : x ∈ C.V)
    {D : Tangent n d} (o : Oriented X x D) (A : HSpace n [⋀^Fin (2*d)]→L[ℝ] ℂ) :
    ∃ s : ℝ, 0 < s ∧ A (D ∘ canonical) = s • A (frame C x ∘ canonical) := by
  obtain ⟨L,i,e⟩ := transition_linear C hit o
  rw [show D ∘ canonical = fun i => frame C x (L (canonical i)) from funext fun _ => e _]
  exact rescale A _ _ i _

end
end PositiveTrace

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function MeasureTheory
open LocalPotential GraphTransfer LocalTrace LocalCap PuncturedCap
open VerifiedStokes.SimplexStokes VerifiedStokes.W863SimplexInterior
open scoped BigOperators Topology ContDiff
namespace PositiveTrace
noncomputable section
variable {n d k j : ℕ} {X : Set (HSpace n)} {x : HSpace n}
  {z : Chain (2*k+2) (HSpace n)}

variable {D : Tangent n d}
  {A : HSpace n [⋀^Fin 2]→L[ℝ] ℂ}

def EmptyAt (A : HSpace n [⋀^Fin 2]→L[ℝ] ℂ) (D : Tangent n d) : Prop :=
  ∀ i j, A ![D (first i),D (first j)] = 0 ∧
    A ![D (second i),D (second j)] = 0 ∧ A ![D (first i),D (second j)] = 0

lemma vanish_columns (h : EmptyAt A D) (i j : Fin (2*d)) :
    A ![D (canonical i),D (canonical j)] = 0 := by
  rw [canonical,canonical]
  split <;> split
  · exact (h _ _).1
  · exact (h _ _).2.2
  · have swap (v w : HSpace n) : A ![w,v] = -A ![v,w] := by
      have eq : ![w,v] = ![v,w] ∘ Equiv.swap (0:Fin 2) 1 := by
        ext t
        fin_cases t <;> simp
      rw [eq]
      exact A.toAlternatingMap.map_swap _ (by decide : (0:Fin 2) ≠ 1)
    rw [swap (D (first _)) (D (second _)),(h _ _).2.2,neg_zero]
  · exact (h _ _).2.1

lemma vanish_all (h : EmptyAt A D) : A.compContinuousLinearMap D = 0 := by
  let b := (Pi.basisFun ℝ (Fin (2*d))).map (reframe d)
  have eb (i) : b i = canonical i := by
    rw [show b i = reframe d (Pi.basisFun ℝ _ i) from Module.Basis.map_apply _ _ _,
      Pi.basisFun_apply]
    exact phase i
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  apply b.ext_alternating
  intro w _
  change A (fun i => D (b (w i))) = 0
  simp only [eb]
  have eq : (fun i => D (canonical (w i))) =
      ![D (canonical (w 0)), D (canonical (w 1))] := by
    funext i
    fin_cases i <;> rfl
  rw [eq,vanish_columns h]

lemma period_zero {B : AmbientForm (HSpace n) 2} (hx : SmoothProj n d X)
    (h : ∀ y ∈ X, ∃ D : Tangent n d, Oriented X y D ∧ EmptyAt (B y) D)
    {c : Chain 2 (HSpace n)} (ic : ChainIn X c) (sc : IsSmoothChain c) :
    period B c = 0 := by
  have ez : period (0 : AmbientForm (HSpace n) 2) c = 0 := by
    simp [period,Finsupp.sum,simplexPeriod]
  refine (period_tangent ic sc ?_).trans ez
  intro g sg u gu
  have mx := gu.self_of_nhds
  obtain ⟨D,o,zero⟩ := h _ mx
  obtain ⟨C,hv⟩ := charts hx _ mx
  obtain ⟨L,i,e⟩ := transition_linear C hv o
  have surj : Surjective L := LinearMap.injective_iff_surjective (f:=L.toLinearMap) |>.mp i
  apply ContinuousAlternatingMap.ext
  intro v
  obtain ⟨t,dt⟩ := through (sg.differentiable (by simp) u) gu hv v
  choose w ew using fun j => surj (t j)
  have gh : fderiv ℝ g u ∘ v = D ∘ w := by
    rw [dt]
    funext j
    rw [Function.comp_apply,Function.comp_apply,e,ew]
  change B (g u) (fderiv ℝ g u ∘ v) = 0
  rw [gh]
  exact congrArg (fun a : HChartSpace d [⋀^Fin 2]→L[ℝ] ℂ => a w) (vanish_all zero)

end
end PositiveTrace

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function MeasureTheory
open LocalPotential GraphTransfer LocalTrace LocalCap PuncturedCap
open VerifiedStokes.SimplexStokes VerifiedStokes.W863SimplexInterior
open scoped BigOperators Topology ContDiff
namespace PositiveTrace
noncomputable section
variable {n d k j : ℕ} {X : Set (HSpace n)} {x : HSpace n}
  {z : Chain (2*k+2) (HSpace n)}

lemma fit_plus (e : Param j ≃L[ℝ] HChartSpace d) (t : Param j) {u : HChartSpace d}
    {V : Set (HChartSpace d)} (op : IsOpen V) (hu : u ∈ V) :
    ∃ (p : Param j → HChartSpace d) (q : HChartSpace d → Param j),
      ContDiff ℝ ∞ p ∧ ContDiff ℝ ∞ q ∧ p t = u ∧
      MapsTo p (Domain j) V ∧ (∀ y, q (p y) = y) ∧ (∀ u, p (q u) = u) ∧
      ∃ a : ℝ, 0 < a ∧ ∀ y w, fderiv ℝ p y w = a • e w := by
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
  refine ⟨p,q,?_,?_,by simp [p],fun y hy => @g (a,y) ⟨ab,hd hy⟩,?_,?_,a,half_pos pr,?_⟩
  · exact contDiff_const.add ((e.contDiff.comp (contDiff_id.sub contDiff_const)).const_smul a)
  · exact contDiff_const.add (e.symm.contDiff.comp
      ((contDiff_id.sub contDiff_const).const_smul a⁻¹))
  · intro y
    dsimp only [q,p]
    rw [add_sub_cancel_left,inv_smul_smul₀ pa,e.symm_apply_apply,add_sub_cancel]

  · intro w
    dsimp only [q,p]
    rw [add_sub_cancel_left,e.apply_symm_apply,smul_inv_smul₀ pa,add_sub_cancel]
  · intro y w
    have h : HasFDerivAt p (a • e.toContinuousLinearMap) y :=
      ((e.hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const t)).const_smul a).const_add u
    rw [h.fderiv]
    rfl

structure Rule (X : Set (HSpace n)) (z : Chain (2*k+2) (HSpace n))
    (U : Set (HSpace n)) (r : ℝ) where
  op : IsOpen U
  nr : r ≠ 0
  C : Chart X (k+1)
  P : Param (2*k+2) → HSpace n
  sm : ContDiff ℝ ∞ P
  im : MapsTo P (Domain (2*k+2)) (X ∩ C.V)
  reach : ∀ y ∈ X ∩ U, ∃ w ∈ interior (Domain (2*k+2)), P w = y
  pos : ∀ w ∈ Domain (2*k+2), ∃ a : ℝ, 0 < a ∧ ∀ i,
    fderiv ℝ P w (basisVec i) = a • frame C (P w) (canonical i)
  read : ∀ A : AmbientForm (HSpace n) (2*k+2), ContDiff ℝ ∞ A →
    (∀ y ∈ X \ U, A y = 0) →
    (∫ w in Domain (2*k+2), A (P w) (fun i => fderiv ℝ P w (basisVec i))) =
      (r : ℂ) * period A z

lemma rules (hx : SmoothProj n (k+1) X) (mx : x ∈ X)
    (xz : ChainIn X z) (sz : IsSmoothChain z) (cz : IsCycle z) (nf : ¬ Fills X z) :
    ∃ U r, Nonempty (Rule X z U r) ∧ x ∈ U := by
  obtain ⟨C,hv⟩ := charts hx _ mx
  obtain ⟨hu,e⟩ := C.right _ ⟨mx,hv⟩
  obtain ⟨t,it,ht⟩ := PuncturedCap.center (2*k+2)
  obtain ⟨p,q,sp,sq,pt,inc,left,right,a,pa,dp⟩ :=
    fit_plus (coordinates (k+1)) t C.hol.1 hu
  let P := C.P ∘ p
  have hp : MapsTo P (Domain (2*k+2)) (X ∩ C.V) := by
    intro y hy
    refine ⟨?_,C.into _ (inc hy)⟩
    change C.P (p y) ∈ X
    rw [C.rep _ (inc hy)]
    exact (C.hol.2.2 _ (inc hy)).2
  have inv (w) (hw : w ∈ Domain (2*k+2)) : (q ∘ C.Q) ∘ P =ᶠ[𝓝 w] id := by
    filter_upwards [sp.continuous.continuousAt.preimage_mem_nhds (C.hol.1.mem_nhds (inc hw))]
      with y hy
    change q (C.Q (C.P (p y))) = y
    rw [C.left _ hy,left]
  obtain ⟨V,r,ov,xv,nr,h⟩ := compare_small hx mx xz sz cz nf (C.sm.comp sp)
    (sq.comp C.sq) (fun _ hy => (hp hy).1) inv it ht ((congrArg C.P pt).trans e)
  let U := V ∩ C.V ∩ (q ∘ C.Q) ⁻¹' interior (Domain (2*k+2))
  have ou : IsOpen U := (ov.inter C.op).inter
    (isOpen_interior.preimage (sq.comp C.sq).continuous)
  refine ⟨U,r,⟨⟨ou,nr,C,P,C.sm.comp sp,hp,?_,?_,?_⟩⟩,⟨xv,hv⟩,?_⟩
  · rintro y ⟨my,⟨_,yv⟩,hy⟩
    refine ⟨q (C.Q y),hy,?_⟩
    change C.P (p (q (C.Q y))) = y
    rw [right,(C.right _ ⟨my,yv⟩).2]
  · intro w hw
    refine ⟨a,pa,fun i => ?_⟩
    rw [show P = C.P ∘ p from rfl,fderiv_comp _ (C.sm.differentiable (by simp) _)
      (sp.differentiable (by simp) _),ContinuousLinearMap.comp_apply,dp,phase,map_smul]
    rw [frame,Function.comp_apply,C.left _ (inc hw)]
  · intro A sA out
    exact h A sA (fun y hy => out y ⟨hy.1,fun given => hy.2 given.1.1⟩)
  · change q (C.Q x) ∈ interior (Domain (2*k+2))
    rwa [← pt,left]

end
end PositiveTrace

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function MeasureTheory
open LocalPotential GraphTransfer LocalTrace LocalCap PuncturedCap
open VerifiedStokes.SimplexStokes VerifiedStokes.W863SimplexInterior
open scoped BigOperators Topology ContDiff
namespace PositiveTrace
noncomputable section
variable {n d k j : ℕ} {X : Set (HSpace n)} {x : HSpace n}
  {z : Chain (2*k+2) (HSpace n)}

abbrev TopForm (n d : ℕ) := AmbientForm (HSpace n) (2*d)

def test (a : ℂ) (B : TopForm n d) (x : HSpace n) (D : Tangent n d) :=
  (a * B x (D ∘ canonical)).re

def Weak (X : Set (HSpace n)) (a : ℂ) (B : TopForm n d) :=
  ∀ y ∈ X, ∃ D, Oriented X y D ∧ 0 ≤ test a B y D

def Strong (X : Set (HSpace n)) (a : ℂ) (B : TopForm n d) (x : HSpace n) :=
  ∃ D, Oriented X x D ∧ 0 < test a B x D

lemma scale_re (a v : ℂ) (s : ℝ) : (a * (s • v)).re = s * (a * v).re := by
  rw [mul_smul_comm,Complex.smul_re,smul_eq_mul]

lemma scale_chart (C : Chart X d) (hit : x ∈ C.V)
    {D : Tangent n d} (o : Oriented X x D) (a : ℂ) (B : TopForm n d) :
    ∃ s : ℝ, 0 < s ∧ test a B x D = s * test a B x (frame C x) := by
  obtain ⟨s,ps,es⟩ := compare C hit o (B x)
  exact ⟨s,ps,by rw [test,es,scale_re,test]⟩

variable {U : Set (HSpace n)} {r : ℝ}
  {B : TopForm n (k+1)} {a : ℂ}

def Rule.value (R : Rule X z U r) (a : ℂ) (B : TopForm n (k+1)) (t : Param (2*k+2)) :=
  (a * B (R.P t) (fun i => fderiv ℝ R.P t (basisVec i))).re

lemma Rule.apply_test (R : Rule X z U r)
    (a : ℂ) (B : TopForm n (k+1)) (t : Param (2*k+2)) (it : t ∈ Domain (2*k+2)) :
    ∃ s : ℝ, 0 < s ∧ R.value a B t = s * test a B (R.P t) (frame R.C (R.P t)) := by
  obtain ⟨v,pv,w⟩ := R.pos _ it
  refine ⟨∏ _ : Fin (2*k+2), v, Finset.prod_pos (fun _ _ => pv),?_⟩
  have ew := congrArg (B (R.P t)) (funext w)
  have sm := (B (R.P t)).map_smul_univ (fun _ => v) (frame R.C (R.P t) ∘ canonical)
  exact (congrArg (fun u : ℂ => (a*u).re) (ew.trans sm)).trans (scale_re _ _ _)

lemma Rule.nn (R : Rule X z U r) (weak : Weak X a B)
    (t) (it : t ∈ Domain (2*k+2)) : 0 ≤ R.value a B t := by
  obtain ⟨D,o,h⟩ := weak _ (R.im it).1
  obtain ⟨s,p,e⟩ := scale_chart R.C (R.im it).2 o a B
  obtain ⟨v,pv,ev⟩ := R.apply_test a B _ it
  rw [e] at h
  rw [ev]
  exact mul_nonneg pv.le (nonneg_of_mul_nonneg_right h p)

lemma Rule.strict (R : Rule X z U r) (strong : Strong X a B x)
    (t) (it : t ∈ Domain (2*k+2)) (eq : R.P t = x) : 0 < R.value a B t := by
  subst x
  obtain ⟨D,o,h⟩ := strong
  obtain ⟨s,p,e⟩ := scale_chart R.C (R.im it).2 o a B
  obtain ⟨v,pv,ev⟩ := R.apply_test a B _ it
  rw [e] at h
  rw [ev]
  exact mul_pos pv (pos_of_mul_pos_right h p.le)

end
end PositiveTrace

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function MeasureTheory
open LocalPotential GraphTransfer LocalTrace LocalCap PuncturedCap
open VerifiedStokes.SimplexStokes VerifiedStokes.W863SimplexInterior
open scoped BigOperators Topology ContDiff
namespace PositiveTrace
noncomputable section
variable {n d k j : ℕ} {X : Set (HSpace n)} {x : HSpace n}
  {z : Chain (2*k+2) (HSpace n)}

variable {U : Set (HSpace n)} {r : ℝ}
  {B : TopForm n (k+1)} {a : ℂ}

lemma Rule.sign (R : Rule X z U r) (sm : ContDiff ℝ ∞ B)
    (out : ∀ y ∈ X \ U, B y = 0) (weak : Weak X a B) :
    0 ≤ r * (a * period B z).re ∧
      ∀ y ∈ X ∩ U, Strong X a B y → 0 < r * (a * period B z).re := by
  let J := Domain (2*k+2)
  have cj := VerifiedStokes.W863SimplexSlice.compact_domain (2*k+2)
  have mj : MeasurableSet J := cj.measurableSet
  let f := fun t => B (R.P t) (fun i => fderiv ℝ R.P t (basisVec i))
  have cf : Continuous f := (ContinuousAlternatingMap.apply ℝ (Param (2*k+2)) ℂ
    basisVec).continuous.comp (back_smooth R.sm sm).continuous
  have cg : Continuous (R.value a B) := Complex.continuous_re.comp (continuous_const.mul cf)
  have I : IntegrableOn (fun t => a * f t) J :=
    ((continuous_const.mul cf).continuousOn.integrableOn_compact cj)
  have id : (∫ t in J, R.value a B t) = r * (a * period B z).re := by
    refine (integral_re I).trans ?_
    rw [integral_const_mul]
    change (a * (∫ t in Domain (2*k+2), B (R.P t)
      (fun i => fderiv ℝ R.P t (basisVec i)))).re = _
    refine (congrArg (fun u : ℂ => (a*u).re) (R.read B sm out)).trans ?_
    change (a * ((r:ℂ) * period B z)).re = _
    rw [mul_left_comm,Complex.re_ofReal_mul]
  have nn : ∀ᵐ t ∂volume.restrict J, 0 ≤ R.value a B t :=
    (ae_restrict_mem mj).mono (fun t h => R.nn weak t h)
  rw [← id]
  refine ⟨integral_nonneg_of_ae nn,?_⟩
  intro y hy pos
  obtain ⟨w,iw,ew⟩ := R.reach _ hy
  have nz := (R.strict pos _ (interior_subset iw) ew).ne'
  apply (integral_pos_iff_support_of_nonneg_ae nn
    (cg.continuousOn.integrableOn_compact cj)).mpr
  rw [Measure.restrict_apply' mj]
  exact volume.measure_pos_of_mem_nhds (x:=w)
    (inter_mem (cg.continuousAt.eventually_ne nz) (mem_interior_iff_mem_nhds.mp iw))

end
end PositiveTrace

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function MeasureTheory
open LocalPotential GraphTransfer LocalTrace LocalCap PuncturedCap
open VerifiedStokes.SimplexStokes VerifiedStokes.W863SimplexInterior
open scoped BigOperators Topology ContDiff
namespace PositiveTrace
noncomputable section
variable {n d k j : ℕ} {X : Set (HSpace n)} {x : HSpace n}
  {z : Chain (2*k+2) (HSpace n)}

lemma reference (d : ℕ) : ∃ b : HChartSpace d [⋀^Fin (2*d)]→L[ℝ] ℂ, b canonical = 1 := by
  obtain ⟨a,ha⟩ := volume_form (2*d)
  refine ⟨a.compContinuousLinearMap (coordinates d).symm.toContinuousLinearMap,?_⟩
  change a (fun i => (coordinates d).symm (canonical i)) = 1
  simp only [← phase,ContinuousLinearEquiv.symm_apply_apply]
  exact ha

lemma chart_pull (C : Chart X d) (y) (hy : y ∈ X ∩ C.V) (u : HChartSpace d) :
    fderiv ℝ C.Q y (frame C y u) = u := by
  obtain ⟨m,t⟩ := C.right y hy
  have eq : C.Q ∘ C.P =ᶠ[𝓝 (C.Q y)] id :=
    (C.hol.1.eventually_mem m).mono fun _ h => C.left _ h
  have e := eq.fderiv_eq (𝕜:=ℝ)
  rw [fderiv_comp _ (C.sq.differentiable (by simp) _) (C.sm.differentiable (by simp) _),
    t,fderiv_id] at e
  exact DFunLike.congr_fun e u

lemma bump (hx : SmoothProj n d X) (mx : x ∈ X) {U : Set (HSpace n)}
    (op : IsOpen U) (xu : x ∈ U) :
    ∃ B : TopForm n d, ContDiff ℝ ∞ B ∧ (∀ y ∈ X \ U, B y = 0) ∧
      Weak X 1 B ∧ Strong X 1 B x := by
  obtain ⟨C,hv⟩ := charts hx _ mx
  obtain ⟨f,hf,_,sf,ran,fx⟩ := exists_contDiff_tsupport_subset (n:=⊤)
    ((op.inter C.op).mem_nhds (show x ∈ U ∩ C.V from ⟨xu,hv⟩))
  obtain ⟨b,hb⟩ := reference d
  let A : TopForm n d := back C.Q (fun _ => b)
  let B : TopForm n d := f • A
  have val (y : HSpace n) (hy : y ∈ X ∩ C.V) : test 1 B y (frame C y) = f y := by
    have e : A y (frame C y ∘ canonical) = 1 := by
      change b (fun i => fderiv ℝ C.Q y (frame C y (canonical i))) = 1
      simp only [chart_pull C y hy]
      exact hb
    change ((1:ℂ) * (f y • A y) (frame C y ∘ canonical)).re = _
    rw [one_mul,ContinuousAlternatingMap.smul_apply,e,Complex.real_smul,mul_one,
      Complex.ofReal_re]
  have out (y : HSpace n) (hy : y ∉ U ∩ C.V) : B y = 0 := by
    have h : f y = 0 := Classical.byContradiction fun p => hy (hf (subset_tsupport f p))
    change f y • A y = 0
    rw [h]
    exact zero_smul ℝ (A y)
  refine ⟨B,sf.smul (back_smooth C.sq contDiff_const),
    (fun y hy => out y (fun e => hy.2 e.1)),?_,
    frame C x,orient C mx hv,?_⟩
  · intro y my
    by_cases mem : y ∈ C.V
    · exact ⟨_,orient C my mem,(val y ⟨my,mem⟩).symm ▸ (ran (mem_range_self y)).1⟩
    obtain ⟨D,v⟩ := charts hx y my
    refine ⟨_,orient D my v,?_⟩
    rw [test,out y (fun e => mem e.2)]
    simp
  · rw [val x ⟨mx,hv⟩,fx]
    exact zero_lt_one

end
end PositiveTrace

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function MeasureTheory
open LocalPotential GraphTransfer LocalTrace LocalCap PuncturedCap
open VerifiedStokes.SimplexStokes VerifiedStokes.W863SimplexInterior
open scoped BigOperators Topology ContDiff
namespace PositiveTrace
noncomputable section
variable {n d k j : ℕ} {X : Set (HSpace n)} {x : HSpace n}
  {z : Chain (2*k+2) (HSpace n)}

def marked (X : Set (HSpace n)) (z : Chain (2*k+2) (HSpace n)) (s : ℝ) :
    Set (HSpace n) :=
  {y | ∃ U r, Nonempty (Rule X z U r) ∧ 0 < s*r ∧ y ∈ U}

lemma marked_open (s : ℝ) : IsOpen (marked X z s) := by
  rw [isOpen_iff_forall_mem_open]
  rintro y ⟨U,r,⟨R⟩,p,a⟩
  exact ⟨U,fun w hw => ⟨U,r,⟨R⟩,p,hw⟩,R.op,a⟩

lemma separate (hx : SmoothProj n (k+1) X) (mx : x ∈ X)
    (pos : x ∈ marked X z 1) (neg : x ∈ marked X z (-1)) : False := by
  obtain ⟨U,r,⟨R⟩,p,u⟩ := pos
  obtain ⟨V,s,⟨S⟩,q,v⟩ := neg
  obtain ⟨B,sB,out,w,a⟩ := bump hx mx (R.op.inter S.op) ⟨u,v⟩
  have h := (R.sign sB (fun y hy => out _ ⟨hy.1,fun j => hy.2 j.1⟩) w).2 x ⟨mx,u⟩ a
  have g := (S.sign sB (fun y hy => out _ ⟨hy.1,fun j => hy.2 j.2⟩) w).2 x ⟨mx,v⟩ a
  have i : 0 < r := by simpa using p
  have j : s < 0 := by simpa using q
  exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg j.le
    (pos_of_mul_pos_right h i.le).le)) g

lemma global_sign (hx : SmoothProj n (k+1) X)
    (xz : ChainIn X z) (sz : IsSmoothChain z) (cz : IsCycle z) (nf : ¬ Fills X z) :
    ∃ s, X ⊆ marked X z s := by
  let U := marked X z 1
  let V := marked X z (-1)
  have cover : X ⊆ U ∪ V := by
    intro y my
    obtain ⟨W,r,⟨R⟩,a⟩ := rules hx my xz sz cz nf
    rcases lt_or_gt_of_ne R.nr with h|h
    · exact Or.inr ⟨W,r,⟨R⟩,by simpa using h,a⟩
    exact Or.inl ⟨W,r,⟨R⟩,by simpa using h,a⟩
  by_cases p : (X ∩ U).Nonempty
  · refine ⟨1,fun y my => (cover my).resolve_right ?_⟩
    intro yv
    obtain ⟨w,mw,pu,pv⟩ := hx.2.1.isPreconnected U V (marked_open _) (marked_open _)
      cover p ⟨y,my,yv⟩
    exact separate hx mw pu pv
  exact ⟨-1,fun y my => (cover my).resolve_left (fun h => p ⟨y,my,h⟩)⟩

lemma sign_transfer {U : Set (HSpace n)} {r s : ℝ} (R : Rule X z U r) (p : 0 < s*r)
    {a : ℂ} {B : TopForm n (k+1)} (sm : ContDiff ℝ ∞ B)
    (out : ∀ y ∈ X \ U, B y = 0) (weak : Weak X a B) :
    0 ≤ s * (a * period B z).re ∧
      ∀ y ∈ X ∩ U, Strong X a B y → 0 < s * (a * period B z).re := by
  have e (v : ℝ) : s*v = (s*r)*(r*v) / r^2 := by
    have := R.nr
    field_simp
  obtain ⟨h,g⟩ := R.sign sm out weak
  rw [e]
  exact ⟨div_nonneg (mul_nonneg p.le h) (sq_nonneg _),fun y m t =>
    div_pos (mul_pos p (g y m t)) (sq_pos_of_ne_zero R.nr)⟩

end
end PositiveTrace

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function MeasureTheory
open LocalPotential GraphTransfer LocalTrace LocalCap PuncturedCap
open VerifiedStokes.SimplexStokes VerifiedStokes.W863SimplexInterior
open scoped BigOperators Topology ContDiff
namespace PositiveTrace
noncomputable section
variable {n d k j : ℕ} {X : Set (HSpace n)} {x : HSpace n}
  {z : Chain (2*k+2) (HSpace n)}

open scoped Manifold
lemma weights {s : ℝ} (hx : SmoothProj n (k+1) X) (mark : X ⊆ marked X z s) :
    ∃ (ι : Type) (_ : Fintype ι) (f : ι → HSpace n → ℝ),
      (∀ i, ContDiff ℝ ∞ (f i)) ∧ (∀ i y, 0 ≤ f i y) ∧
      (∀ y ∈ X, ∑ i, f i y = 1) ∧
      (∀ i, ∃ U r, Nonempty (Rule X z U r) ∧ 0 < s*r ∧ tsupport (f i) ⊆ U) := by
  classical
  let J := {U : Set (HSpace n) // ∃ r, Nonempty (Rule X z U r) ∧ 0 < s*r}
  have op (i : J) : IsOpen i.val := by
    obtain ⟨_,⟨R⟩,_⟩ := i.property
    exact R.op
  have cover : X ⊆ ⋃ i : J, i.val := by
    intro y my
    obtain ⟨U,r,R,h,hy⟩ := mark my
    exact mem_iUnion.mpr ⟨⟨U,r,R,h⟩,hy⟩
  have cp := FiberPiece.projective_compact hx.1
  obtain ⟨t,ht⟩ := cp.elim_finite_subcover _ op cover
  let V := fun i : ↥t => i.val.val
  have ev : X ⊆ ⋃ i, V i := by
    intro y my
    obtain ⟨i,hi,h⟩ := mem_iUnion₂.mp (ht my)
    exact mem_iUnion.mpr ⟨⟨i,hi⟩,h⟩
  obtain ⟨P,hP⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    𝓘(ℝ,HSpace n) cp.isClosed V (fun i => op i.val) ev
  refine ⟨↥t,inferInstance,fun i => P i, fun i => contMDiff_iff_contDiff.mp
    (P i).contMDiff, P.nonneg,?_,?_⟩
  · intro y hy
    simpa only [finsum_eq_sum_of_fintype] using P.sum_eq_one hy
  · intro i
    obtain ⟨r,R,p⟩ := i.val.property
    exact ⟨V i,r,R,p,hP i⟩

variable {ι : Type} [Fintype ι] {f : ι → HSpace n → ℝ}
lemma weighted_simplex (sf : ∀ i, ContDiff ℝ ∞ (f i))
    (hf : ∀ y ∈ X, ∑ i, f i y = 1)
    {A : AmbientForm (HSpace n) j} (sA : ContDiff ℝ ∞ A)
    {w : Simplex j (HSpace n)} (iw : ∀ t, w t ∈ X) (sw : IsSmoothSimplex w) :
    ∑ i, simplexPeriod (f i • A) w = simplexPeriod A w := by
  obtain ⟨g,d,e⟩ := sw
  have sg := contDiff_infty.mpr d
  let L (B : AmbientForm (HSpace n) j) (t : Param j) :=
    B (g t) (fun i => fderiv ℝ g t (basisVec i))
  have eq (B) : simplexPeriod B w = ∫ t in Domain j, L B t :=
    period_formula B w g sg e
  have h (i) : IntegrableOn (L (f i • A)) (Domain j) := by
    have hc : Continuous (L (f i • A)) :=
      (ContinuousAlternatingMap.apply ℝ (Param j) ℂ basisVec).continuous.comp
        (back_smooth sg ((sf i).smul sA)).continuous
    exact hc.continuousOn.integrableOn_compact (VerifiedStokes.W863SimplexSlice.compact_domain _)
  simp_rw [eq]
  rw [← integral_finsetSum _ (fun i _ => h i)]
  apply setIntegral_congr_fun (VerifiedStokes.W863SimplexSlice.closed_domain _).measurableSet
  intro t ht
  have b : g (affine (bary t ht)) = w (bary t ht) := e (bary t ht)
  rw [affine_bary] at b
  have mt : g t ∈ X := b.symm ▸ iw _
  have coef (i) : L (f i • A) t = f i (g t) • L A t := rfl
  simp only [coef,← Finset.sum_smul,hf _ mt,one_smul]

lemma weighted_sum (sf : ∀ i, ContDiff ℝ ∞ (f i))
    (hf : ∀ y ∈ X, ∑ i, f i y = 1)
    {A : AmbientForm (HSpace n) j} (sA : ContDiff ℝ ∞ A)
    {c : Chain j (HSpace n)} (ic : ChainIn X c) (sc : IsSmoothChain c) :
    ∑ i, period (f i • A) c = period A c := by
  unfold period Finsupp.sum
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w hw => ?_
  have nz := Finsupp.mem_support_iff.mp hw
  rw [← Finset.mul_sum,weighted_simplex sf hf sA (ic w nz) (sc w nz)]

end
end PositiveTrace

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function MeasureTheory
open LocalPotential GraphTransfer LocalTrace LocalCap PuncturedCap
open VerifiedStokes.SimplexStokes VerifiedStokes.W863SimplexInterior
open scoped BigOperators Topology ContDiff
namespace PositiveTrace
noncomputable section
variable {n d k j : ℕ} {X : Set (HSpace n)} {x : HSpace n}
  {z : Chain (2*k+2) (HSpace n)}

variable {B : TopForm n (k+1)} {a : ℂ}

lemma weigh (f : HSpace n → ℝ) (B : TopForm n d) (x : HSpace n) (D : Tangent n d) :
    test a (f • B) x D = f x * test a B x D := scale_re _ _ _

lemma strict_sum (hx : SmoothProj n (k+1) X) (xz : ChainIn X z) (sz : IsSmoothChain z)
    (cz : IsCycle z) (nf : ¬ Fills X z) (sB : ContDiff ℝ ∞ B)
    (w : Weak X a B) (mx : x ∈ X) (pos : Strong X a B x) :
    period B z ≠ 0 := by
  obtain ⟨s,ms⟩ := global_sign hx xz sz cz nf
  obtain ⟨ι,fi,f,sf,nn,hf,pack⟩ := weights hx ms
  let T i := s * (a * period (f i • B) z).re
  have pulse (i) : 0 ≤ T i ∧ (0 < f i x → 0 < T i) := by
    obtain ⟨U,r,⟨R⟩,sr,sub⟩ := pack i
    have outside (y : HSpace n) (hy : y ∈ X \ U) : (f i • B) y = 0 := by
      have e : f i y = 0 := Classical.byContradiction fun nz =>
        hy.2 (sub (subset_tsupport _ nz))
      change f i y • B y = 0
      rw [e]
      exact zero_smul ℝ (B y)
    have weak : Weak X a (f i • B) := by
      intro y my
      obtain ⟨D,o,h⟩ := w y my
      refine ⟨_,o,?_⟩
      rw [weigh]
      exact mul_nonneg (nn i y) h
    obtain ⟨lo,hi⟩ := sign_transfer R sr ((sf i).smul sB) outside weak
    refine ⟨lo,fun e => hi x ⟨mx,sub (subset_tsupport _ e.ne')⟩ ?_⟩
    obtain ⟨D,o,h⟩ := pos
    refine ⟨_,o,?_⟩
    rw [weigh]
    exact mul_pos e h
  have ht : 0 < ∑ i, T i := by
    apply Finset.sum_pos' (fun i _ => (pulse i).1)
    have h : ∃ i, 0 < f i x := by
      by_contra! bad
      have g := Finset.sum_nonpos (s:=Finset.univ) (fun i _ => bad i)
      rw [hf x mx] at g
      exact (one_pos.not_ge g)
    obtain ⟨i,p⟩ := h
    exact ⟨i,Finset.mem_univ _,(pulse i).2 p⟩
  intro hz
  have h : ∑ i, T i = 0 := by
    dsimp only [T]
    rw [← Finset.mul_sum,← Complex.re_sum,← Finset.mul_sum,weighted_sum sf hf sB xz sz,hz]
    simp
  exact ht.ne' h

lemma no_strict (hx : SmoothProj n (k+1) X) (sB : ContDiff ℝ ∞ B) (w : Weak X a B)
    (p : ∀ z, ChainIn X z ∧ IsSmoothChain z ∧ IsCycle z → period B z = 0)
    (mx : x ∈ X) : ¬ Strong X a B x := by
  obtain ⟨v,xv,sv,cv,nv⟩ := SmoothCap.smooth_fundamental hx
  exact fun h => strict_sum hx xv sv cv nv sB w mx h (p _ ⟨xv,sv,cv⟩)

end
end PositiveTrace

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function MeasureTheory
open LocalPotential GraphTransfer LocalTrace LocalCap PuncturedCap
open VerifiedStokes.SimplexStokes VerifiedStokes.W863SimplexInterior
open scoped BigOperators Topology ContDiff
namespace PositiveTrace
noncomputable section
variable {n d k j : ℕ} {X : Set (HSpace n)} {x : HSpace n}
  {z : Chain (2*k+2) (HSpace n)}

lemma reindex (D : Tangent n d) : D ∘ canonical =
    fun i : Fin (2*d) => if i.val % 2 = 0 then
      D (first (label i)) else D (second (label i)) := by
  funext i
  simp only [Function.comp_apply,canonical]
  split <;> rfl

theorem positive : OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1.H4 := by
  intro n d X hx hd B G _ sm c ne point vanish z hz
  cases d with
  | zero => omega
  | succ k =>
    have values (x) (mx : x ∈ X) :
        ∃ D : Tangent n (k+1), Oriented X x D ∧
          0 ≤ test (2/c) G x D ∧ (test (2/c) G x D = 0 → EmptyAt (B x) D) := by
      obtain ⟨U,g,h,t,ht,eq,inj,a,pa,ea,za⟩ := point x mx
      let D := fderiv ℝ (plot g) t
      refine ⟨D,⟨U,g,h,t,ht,eq,inj,rfl⟩,?_⟩
      have e : 2 * G x (D ∘ canonical) = c * a := by
        rw [reindex]
        exact ea
      have r : test (2/c) G x D = a := by
        rw [test,div_mul_eq_mul_div,e,mul_div_cancel_left₀ _ ne,Complex.ofReal_re]
      rw [r]
      exact ⟨pa,za⟩
    have weak : Weak X (2/c) G := by
      intro y my
      obtain ⟨D,o,h,_⟩ := values y my
      exact ⟨D,o,h⟩
    refine period_zero hx ?_ hz.1 hz.2.1
    intro y my
    obtain ⟨D,o,h,w⟩ := values y my
    exact ⟨D,o,w (le_antisymm (le_of_not_gt
      (fun p => no_strict hx sm weak vanish my ⟨D,o,p⟩)) h)⟩

end
end PositiveTrace

end

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1.H4 := by
  exact PositiveTrace.positive
