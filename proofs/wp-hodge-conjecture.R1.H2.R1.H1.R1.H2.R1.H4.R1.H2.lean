import OMAReductions.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Tactic.Ring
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
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Contractible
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
import Mathlib.Analysis.Normed.Module.Alternating.Curry
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.LinearAlgebra.Matrix.Trace

section

/-!
# Multiplication descends to smooth period classes

Proof of wp-hodge-conjecture.R1.H2.R1.H1.R1.H2.R1.H4.R1.H2 by @William7743.
The original statement is by @Hennyrick, R1 by @AnilAlapati and
R1.H2.R1 by @jimmyvosika. The remaining reductions on this path are mine.

I reuse my proof of the right kernel property, including its separate
degree-zero case. Here both factors in the same period class are closed.
I check the subtraction formula for all degrees and prove closure of the
new product by working above a smooth neighbourhood retraction. Expansion
of the wedges identifies their difference with the product of the
difference, so the zero-period result applies. In particular this works
for a prescribed first product, independent of how it was constructed.

For the prior right kernel calculation and product closure see
https://github.com/William7743/open-math-agents/commit/9e2065502d2b4c14c694bb533508d1c88f7e68d7
https://github.com/William7743/open-math-agents/commit/5d8f31486168b28a5edd91dea5043737071f251a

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

namespace TransportFill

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
end VerifiedStokes

end

section

open OMA.S_wp_hodge_conjecture FiberPiece
open Set Filter Function
open scoped Topology BigOperators
namespace CechReading
noncomputable section

variable {n r k j : ℕ} {X : Set (HSpace n)} {U : Fin r → Set (HSpace n)}
  {l : HSpace n → Fin r} {d : Fin r → Fin r → Fin r → ℚ}

def Cocycle (X : Set (HSpace n)) (U : Fin r → Set (HSpace n))
    (d : Fin r → Fin r → Fin r → ℚ) : Prop :=
  ∀ i j a b, ∀ x ∈ X ∩ U i ∩ U j ∩ U a ∩ U b,
    d j a b - d i a b + d i j b - d i j a = 0

def lives (Y : Set (HSpace n)) (s : Simplex k (HSpace n)) := ∀ t, s t ∈ Y

def point (s : Simplex k (HSpace n)) (i : Fin (k+1)) := s (_root_.stdSimplex.vertex i)

lemma coord (s : Simplex (k+1) (HSpace n)) (i : Fin (k+2)) (a : Fin (k+1)) :
    point (simplexFace s i) a = point s (i.succAbove a) := by
  simp [point,simplexFace]

lemma lives_face {Y : Set (HSpace n)} {s : Simplex (k+1) (HSpace n)}
    (hs : lives Y s) (i : Fin (k+2)) : lives Y (simplexFace s i) :=
  fun t => hs (_root_.stdSimplex.map i.succAbove t)

lemma lives_point {Y : Set (HSpace n)} {s : Simplex k (HSpace n)}
    (hs : lives Y s) (i : Fin (k+1)) : point s i ∈ Y := hs _

end
end CechReading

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

open OMA.S_wp_hodge_conjecture FiberPiece
open Set Filter Function
open scoped Topology BigOperators ContDiff
namespace CechReading
noncomputable section

variable {n r k : ℕ} {X : Set (HSpace n)} {U : Fin r → Set (HSpace n)}
  {l : HSpace n → Fin r} {d : Fin r → Fin r → Fin r → ℚ}

def first (k : ℕ) : C(BarySimplex 2, BarySimplex (k+2)) :=
  ⟨_root_.stdSimplex.map (fun i : Fin 3 => (⟨i.val,by omega⟩ : Fin (k+3))),
    _root_.stdSimplex.continuous_map _⟩

def last (k : ℕ) : C(BarySimplex k, BarySimplex (k+2)) :=
  ⟨_root_.stdSimplex.map (fun i : Fin (k+1) => (⟨2+i.val,by omega⟩ : Fin (k+3))),
    _root_.stdSimplex.continuous_map _⟩

def sample (d : Fin r → Fin r → Fin r → ℚ) (l : HSpace n → Fin r)
    (s : Simplex (k+2) (HSpace n)) :=
  d (l (point s 0)) (l (point s 1)) (l (point s 2))

def marked (U : Fin r → Set (HSpace n)) (l : HSpace n → Fin r)
    (z : Chain k (HSpace n)) : Prop :=
  ∀ s, z s ≠ 0 → ∀ t i, s t ∈ U (l (point s i))

lemma point_first (s : Simplex (k+2) (HSpace n)) (i : Fin 3) :
    point (s.comp (first k)) i = point s ⟨i.val,by omega⟩ := by
  simp [point,first]

def readCap (d : Fin r → Fin r → Fin r → ℚ) (l : HSpace n → Fin r) (k : ℕ) :
    Chain (k+2) (HSpace n) →ₗ[ℚ] Chain k (HSpace n) :=
  Finsupp.linearCombination ℚ (fun s =>
    sample d l s • Finsupp.single (s.comp (last k)) (1:ℚ))

lemma expand (d : Fin r → Fin r → Fin r → ℚ) (l : HSpace n → Fin r) (z : Chain (k+2) (HSpace n)) :
    readCap d l k z =
      ∑ s ∈ z.support, (z s * sample d l s) • Finsupp.single (s.comp (last k)) (1:ℚ) := by
  simp only [readCap,Finsupp.linearCombination_apply,Finsupp.sum,smul_smul]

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
end TransportFill

end

section

namespace TransportForms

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

open Set Filter Function MeasureTheory
open scoped ContDiff Topology
open OMA.S_wp_hodge_conjecture
open GraphTransfer ScalarDisk
open VerifiedStokes.W863SimplexInterior VerifiedStokes.SimplexStokes
namespace LocalPotential
noncomputable section

variable {n d k : ℕ} {X : Set (HSpace n)} {θ : AmbientForm (HSpace n) 2}
  {W : Set (HSpace n)} {E : Type} [TopologicalSpace E]

def pt : BarySimplex 0 := _root_.stdSimplex.vertex 0

lemma zero_unique (t : BarySimplex 0) : pt = t := by
  apply Subtype.ext
  funext i
  have h := t.property.2
  rw [Fin.sum_univ_one] at h
  fin_cases i
  simpa [pt] using h.symm

lemma first_face (s : Simplex 1 E) : simplexFace s 0 pt = s (_root_.stdSimplex.vertex 1) := by
  change s (_root_.stdSimplex.map (0 : Fin 2).succAbove (_root_.stdSimplex.vertex 0)) = _
  rw [_root_.stdSimplex.map_vertex]
  rfl

lemma second_face (s : Simplex 1 E) : simplexFace s 1 pt = s (_root_.stdSimplex.vertex 0) := by
  change s (_root_.stdSimplex.map (1 : Fin 2).succAbove (_root_.stdSimplex.vertex 0)) = _
  rw [_root_.stdSimplex.map_vertex]
  rfl

lemma period_point (f : HSpace n → ℂ) (s : Simplex 0 (HSpace n)) :
    simplexPeriod (asZero f) s = f (s pt) := by
  have h : Domain 0 = Set.univ := by
    ext t
    simp [Domain,OMA.S_wp_hodge_conjecture.stdSimplex]
  rw [period_formula _ _ (fun _ => s pt) contDiff_const
    (fun t => congrArg s (zero_unique t)),h,setIntegral_univ,
    Measure.volume_pi_eq_dirac (0:Param 0),integral_dirac]
  rfl

lemma period_exact {f : HSpace n → ℂ} (sf : ContDiff ℝ ∞ f)
    {s : Simplex 1 (HSpace n)} (hs : IsSmoothSimplex s) :
    simplexPeriod (extDeriv (asZero f)) s =
      f (s (_root_.stdSimplex.vertex 1)) - f (s (_root_.stdSimplex.vertex 0)) := by
  rw [← stokes_simplex (contDiff_infty.mp (asZero_sm sf) 1) hs,Fin.sum_univ_two]
  simp [period_point,first_face,second_face,sub_eq_add_neg]

lemma on_smooth {q : ℕ} {s : Simplex q (HSpace n)} (hs : IsSmoothSimplex s)
    {K : Set (HSpace n)} (e : ∀ t, s t ∈ K)
    {α β : AmbientForm (HSpace n) q}
    (h : ∀ (g : Param q → HSpace n), ContDiff ℝ ∞ g → ∀ x,
      (∀ᶠ w in 𝓝 x, g w ∈ K) → back g α x = back g β x) :
    simplexPeriod α s = simplexPeriod β s := by
  classical
  have sm : IsSmoothChain (Finsupp.single s 1) := by
    intro t ht
    by_cases eq : t = s
    · exact eq.symm ▸ hs
    · exact (ht (Finsupp.single_eq_of_ne eq)).elim
  have hu : ChainIn K (Finsupp.single s 1) := by
    intro t ht
    by_cases eq : t = s
    · exact eq.symm ▸ e
    · exact (ht (Finsupp.single_eq_of_ne eq)).elim
  have calc' := period_tangent hu sm h
  rw [← periods_eq,← periods_eq] at calc'
  simpa [periods,Finsupp.linearCombination_single] using calc'

lemma period_sub {q : ℕ} {s : Simplex q (HSpace n)} (hs : IsSmoothSimplex s)
    {P Q : AmbientForm (HSpace n) q} (sp : ContDiff ℝ ∞ P) (sq : ContDiff ℝ ∞ Q) :
    simplexPeriod (P - Q) s = simplexPeriod P s - simplexPeriod Q s := by
  obtain ⟨g,hg,eg⟩ := hs
  have dg := contDiff_infty.mpr hg
  have it {A : AmbientForm (HSpace n) q} (sa : ContDiff ℝ ∞ A) :
      IntegrableOn (fun x => A (g x) (fun i => fderiv ℝ g x (basisVec i))) (Domain q) := by
    have c := (ContinuousAlternatingMap.apply ℝ (Param q) ℂ basisVec).continuous.comp
      (back_smooth dg sa).continuous
    exact c.continuousOn.integrableOn_compact (VerifiedStokes.W863SimplexSlice.compact_domain q)
  rw [period_formula _ _ _ dg eg,period_formula _ _ _ dg eg,period_formula _ _ _ dg eg]
  exact integral_sub (it sp) (it sq)

end
end LocalPotential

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

open Set Filter Function
open scoped ContDiff Topology
open OMA.S_wp_hodge_conjecture FiberPiece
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

open OMA.S_wp_hodge_conjecture FiberPiece
open LocalPotential GraphTransfer Set Filter Function
open scoped Topology BigOperators ContDiff
open VerifiedStokes.SimplexStokes

namespace ExactReading
noncomputable section

variable {n d q : ℕ} {X : Set (HSpace n)}
  {A : AmbientForm (HSpace n) q} {P Q : AmbientForm (HSpace n) (q+1)}

theorem tangent (hx : SmoothProj n d X)
    (h : ∀ (V : Set (HChartSpace d)) g, HolLiftInto X V g → ∀ u ∈ V,
      let f := fun t => projPt (g t)
      ∀ v : Fin (q+1) → HChartSpace d,
        extDeriv A (f u) (fun i => fderiv ℝ f u (v i)) =
          (P - Q) (f u) (fun i => fderiv ℝ f u (v i)))
    {b : Chain (q+1) (HSpace n)} (xb : ChainIn X b) (sb : IsSmoothChain b) :
    period (extDeriv A) b = period (P-Q) b := by
  apply period_tangent xb sb
  intro p sp u hp
  obtain ⟨C,hv⟩ := charts hx _ hp.self_of_nhds
  have eq : C.P ∘ (C.Q ∘ p) =ᶠ[𝓝 u] p := by
    filter_upwards [hp,sp.continuous.continuousAt.preimage_mem_nhds (C.op.mem_nhds hv)] with y hy hvy
    exact (C.right _ ⟨hy,hvy⟩).2
  have mem := (C.right _ ⟨hp.self_of_nhds,hv⟩).1
  have t : back C.P (extDeriv A) (C.Q (p u)) = back C.P (P-Q) (C.Q (p u)) := by
    rw [back_eq _ (C.agrees mem),back_eq (P-Q) (C.agrees mem)]
    apply ContinuousAlternatingMap.ext
    intro v
    exact h _ _ C.hol _ mem v
  have dq := (C.sq.comp sp).differentiable (by simp) u
  have dp := C.sm.differentiable (by simp) (C.Q (p u))
  rw [← back_eq (extDeriv A) eq,← back_eq (P-Q) eq,back_comp _ dq dp,back_comp (P-Q) dq dp]
  change (back C.P (extDeriv A) (C.Q (p u))).compContinuousLinearMap _ =
    (back C.P (P-Q) (C.Q (p u))).compContinuousLinearMap _
  rw [t]

lemma difference (sp : ContDiff ℝ ∞ P) (sq : ContDiff ℝ ∞ Q)
    {b : Chain (q+1) (HSpace n)} (sb : IsSmoothChain b) :
    period P b - period Q b = period (P-Q) b := by
  have e : periods (P-Q) b = (periods P - periods Q) b := by
    apply PeriodCap.on_eq
    intro s hs
    simp only [periods,LinearMap.sub_apply,Finsupp.linearCombination_single,one_smul]
    exact LocalPotential.period_sub (sb s hs) sp sq
  rw [← periods_eq (P-Q),e,LinearMap.sub_apply,periods_eq,periods_eq]

theorem stokes : ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
    ∀ (q : ℕ) (A : AmbientForm (HSpace n) q) (P Q : AmbientForm (HSpace n) (q+1)),
    ContDiff ℝ ∞ A → ContDiff ℝ ∞ P → ContDiff ℝ ∞ Q →
    (∀ (V : Set (HChartSpace d)) g, HolLiftInto X V g → ∀ u ∈ V,
      let f := fun t => projPt (g t)
      ∀ v : Fin (q+1) → HChartSpace d,
        extDeriv A (f u) (fun i => fderiv ℝ f u (v i)) =
          (P - Q) (f u) (fun i => fderiv ℝ f u (v i))) →
    ∀ b, ChainIn X b → IsSmoothChain b →
      period P b - period Q b = period A (boundary q b) := by
  intro n d X hx q A P Q sa sp sq h b xb sb
  rw [difference sp sq sb,← tangent hx h xb sb,← periods_eq,
    ← stokes_chain (contDiff_infty.mp sa 1) sb,periods_eq]

end
end ExactReading

end

end TransportForms

end

end

section

section

namespace TransportForms
open OMA.S_wp_hodge_conjecture Set Filter GraphTransfer
open scoped BigOperators ContDiff Topology
namespace CechReading
noncomputable section
variable {n j k : ℕ} {I : Type}
def lives (Y : Set (HSpace n)) (s : Simplex k (HSpace n)) := ∀ t, s t ∈ Y

def point (s : Simplex k (HSpace n)) (i : Fin (k+1)) := s (_root_.stdSimplex.vertex i)

lemma coord (s : Simplex (k+1) (HSpace n)) (i : Fin (k+2)) (a : Fin (k+1)) :
    point (simplexFace s i) a = point s (i.succAbove a) := by
  simp [point,simplexFace]

lemma lives_face {Y : Set (HSpace n)} {s : Simplex (k+1) (HSpace n)}
    (hs : lives Y s) (i : Fin (k+2)) : lives Y (simplexFace s i) :=
  fun t => hs (_root_.stdSimplex.map i.succAbove t)

lemma lives_point {Y : Set (HSpace n)} {s : Simplex k (HSpace n)}
    (hs : lives Y s) (i : Fin (k+1)) : point s i ∈ Y := hs _
lemma integrals {P Q : AmbientForm (HSpace n) k} {s : Simplex k (HSpace n)}
    (ss : IsSmoothSimplex s) (h : ∀ t, P (s t) = Q (s t)) :
    simplexPeriod P s = simplexPeriod Q s := by
  apply LocalPotential.on_smooth ss (K:=range s) (fun t => mem_range_self _)
  intro g dg u hu
  obtain ⟨t,e⟩ := hu.self_of_nhds
  rw [back,back,← e,h]
def first (k : ℕ) : C(BarySimplex 2, BarySimplex (k+2)) :=
  ⟨_root_.stdSimplex.map (fun i : Fin 3 => (⟨i.val,by omega⟩ : Fin (k+3))),
    _root_.stdSimplex.continuous_map _⟩

def last (k : ℕ) : C(BarySimplex k, BarySimplex (k+2)) :=
  ⟨_root_.stdSimplex.map (fun i : Fin (k+1) => (⟨2+i.val,by omega⟩ : Fin (k+3))),
    _root_.stdSimplex.continuous_map _⟩

def sample (d : I → I → I → ℂ) (l : HSpace n → I)
    (s : Simplex (k+2) (HSpace n)) :=
  d (l (point s 0)) (l (point s 1)) (l (point s 2))
end
end CechReading
section

open OMA.S_wp_hodge_conjecture
open Set Filter Function ScalarDisk GraphTransfer ContinuousAlternatingMap
open scoped Topology BigOperators ContDiff
namespace CupForms
noncomputable section

variable {n j k q : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : E → ℂ} {B : AmbientForm E q} {x : E} {A : AmbientForm E 1}

abbrev Alt (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (q : ℕ) :=
  E [⋀^Fin q]→L[ℝ] ℂ

def linear : Alt E 1 →L[ℝ] E →L[ℝ] ℂ :=
  (ContinuousLinearMap.compL ℝ E (Alt E 0) ℂ
    (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E ℂ (Fin 0)).symm.toContinuousLinearEquiv.toContinuousLinearMap)
    ∘L (ContinuousAlternatingMap.curryLeftLI (n:=0) (𝕜:=ℝ) (E:=E) (F:=ℂ)).toContinuousLinearMap

lemma linear_apply (a : Alt E 1) (v : E) : linear a v = a ![v] := by
  change a (Fin.cons v (0 : Fin 0 → E)) = _
  congr 1
  ext i
  fin_cases i
  rfl

def times : Alt E q →L[ℝ] ℂ →L[ℝ] Alt E q :=
  (ContinuousLinearMap.lsmul ℝ ℂ).flip

def pair (a : Alt E 1) (b : Alt E q) : E →L[ℝ] Alt E q :=
  times b ∘L linear a

lemma pair_apply (a : Alt E 1) (b : Alt E q) (u : E) :
    pair a b u = a ![u] • b := by
  rw [pair,ContinuousLinearMap.comp_apply,linear_apply]
  rfl

def wedge (A : AmbientForm E 1) (B : AmbientForm E q) : AmbientForm E (q+1) :=
  fun x => alternatizeUncurryFin (pair (A x) (B x))

lemma smooth_linear {S T : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup T] [NormedSpace ℝ T] (g : S →L[ℝ] T) : ContDiff ℝ ∞ g :=
  g.contDiff

lemma scalar_times {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
    [IsScalarTower ℝ ℂ V] {b : E → V} (sb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (fun y => (ContinuousLinearMap.lsmul ℝ ℂ).flip (b y)) :=
  ((ContinuousLinearMap.lsmul ℝ ℂ (E:=V)).flip.contDiff).comp sb

lemma clm_at {D V : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {S : E → D →L[ℝ] V}
    (h : DifferentiableAt ℝ S x) (w : D) :
    HasFDerivAt (fun y => S y w) ((fderiv ℝ S x).flip w) x := by
  exact (ContinuousLinearMap.apply ℝ V w).hasFDerivAt.comp x h.hasFDerivAt

lemma pair_sm (sa : ContDiff ℝ ∞ A) (sb : ContDiff ℝ ∞ B) :
    ContDiff ℝ ∞ (fun x => pair (A x) (B x)) :=
  by
    have h : ContDiff ℝ ∞ (fun y => times (B y)) :=
      scalar_times sb
    have g : ContDiff ℝ ∞ (fun y => linear (A y)) :=
      (smooth_linear (S:=Alt E 1) (T:=E →L[ℝ] ℂ) linear).comp sa
    exact h.clm_comp g

lemma wedge_sm (sa : ContDiff ℝ ∞ A) (sb : ContDiff ℝ ∞ B) :
    ContDiff ℝ ∞ (wedge A B) :=
  by
    let T : (E →L[ℝ] Alt E q) →L[ℝ] Alt E (q+1) := alternatizeUncurryFinCLM ℝ E ℂ
    have d : ContDiff ℝ ∞ T := smooth_linear (S:=E →L[ℝ] Alt E q) (T:=Alt E (q+1)) T
    exact d.comp (pair_sm sa sb)

lemma wedge_apply (A : AmbientForm E 1) (B : AmbientForm E q) (x : E) (v : Fin (q+1) → E) :
    wedge A B x v = ∑ i : Fin (q+1), (-1 : ℤ)^i.val •
      (A x ![v i] * B x (i.removeNth v)) := by
  simp only [wedge,alternatizeUncurryFin_apply,pair_apply,ContinuousAlternatingMap.smul_apply,
    smul_eq_mul]

lemma scalar_rule (sf : ContDiff ℝ ∞ f) (sb : ContDiff ℝ ∞ B) (x : E) :
    extDeriv (f • B) x =
      f x • extDeriv B x + wedge (extDeriv (asZero f)) B x := by
  have e : pair (extDeriv (asZero f) x) (B x) = (fderiv ℝ f x).smulRight (B x) := by
    apply ContinuousLinearMap.ext
    intro v
    rw [pair_apply,asZero_d]
    rfl
  rw [wedge,e,extDeriv,extDeriv,fderiv_smul (sf.differentiable (by simp) x)
    (sb.differentiable (by simp) x),alternatizeUncurryFin_add,alternatizeUncurryFin_smul]

def layer (A : AmbientForm E 1) (B : AmbientForm E q) (x : E) :
    E →L[ℝ] E →L[ℝ] Alt E q := fderiv ℝ (fun y => pair (A y) (B y)) x

lemma deriv_layer (sa : ContDiff ℝ ∞ A) (sb : ContDiff ℝ ∞ B) (x v w : E) :
    layer A B x v w = (fderiv ℝ A x v) ![w] • B x + A x ![w] • fderiv ℝ B x v := by
  let S := fun y => pair (A y) (B y)
  have h : DifferentiableAt ℝ S x := (pair_sm sa sb).differentiable (by simp) x
  have d := clm_at h w
  have t := (((ContinuousAlternatingMap.apply ℝ E ℂ ![w]).hasFDerivAt.comp x
    ((sa.differentiable (by simp) x).hasFDerivAt)).smul
    (sb.differentiable (by simp) x).hasFDerivAt)
  have e : (fun y => S y w) =
      fun y => (ContinuousAlternatingMap.apply ℝ E ℂ ![w] ∘ A) y • B y := by
    funext y
    exact pair_apply _ _ _
  rw [e] at d
  have eq := DFunLike.congr_fun (d.unique t) v
  rw [add_comm]
  exact eq

lemma deriv_wedge (sa : ContDiff ℝ ∞ A) (sb : ContDiff ℝ ∞ B) (x : E) :
    extDeriv (wedge A B) x =
      alternatizeUncurryFin (alternatizeUncurryFinCLM ℝ E ℂ ∘L layer A B x) := by
  have h : DifferentiableAt ℝ (fun y => pair (A y) (B y)) x :=
    (pair_sm sa sb).differentiable (by simp) x
  have e : wedge A B =
      (alternatizeUncurryFinCLM ℝ E ℂ) ∘ (fun y => pair (A y) (B y)) := rfl
  rw [e,extDeriv,((alternatizeUncurryFinCLM ℝ E ℂ).hasFDerivAt.comp x h.hasFDerivAt).fderiv]
  rfl

end
end CupForms

end
section

open OMA.S_wp_hodge_conjecture FiberPiece
open Set Filter Function CechReading
open scoped Topology BigOperators ContDiff
namespace CupDescent
noncomputable section

variable {n j q : ℕ} {I : Type} {X : Set (HSpace n)} {U : I → Set (HSpace n)}
  {l : HSpace n → I} {d : I → I → I → ℂ}

def label (l : HSpace n → I) (s : Simplex j (HSpace n)) := l (point s 0)

def rem (s : Simplex (j+1) (HSpace n)) := simplexFace s 0

lemma lab_succ (l : HSpace n → I) (s : Simplex (j+1) (HSpace n)) (i : Fin (j+1)) :
    label l (simplexFace s i.succ) = label l s := by
  simp only [label,coord,Fin.succ_succAbove_zero]

lemma rem_succ (s : Simplex (j+2) (HSpace n)) (i : Fin (j+2)) :
    rem (simplexFace s i.succ) = simplexFace (rem s) i := by
  apply ContinuousMap.ext
  intro x
  simp only [rem,simplexFace,ContinuousMap.comp_apply,ContinuousMap.coe_mk,
    Fin.succAbove_zero,_root_.stdSimplex.map_comp_apply]
  congr 2
  exact funext (Fin.succ_succAbove_succ i)

lemma rem_rear (s : Simplex (j+2) (HSpace n)) : rem (rem s) = s.comp (last j) := by
  apply ContinuousMap.ext
  intro x
  simp only [rem,simplexFace,last,ContinuousMap.comp_apply,ContinuousMap.coe_mk,
    Fin.succAbove_zero,_root_.stdSimplex.map_comp_apply]
  congr 2
  funext i
  exact Fin.ext (by simp; omega)

lemma lab_drop (l : HSpace n → I) (s : Simplex (j+1) (HSpace n)) :
    label l (rem s) = l (point s 1) := by
  simp only [label,rem,coord,Fin.succAbove_zero,Fin.succ_zero_eq_one]

lemma lab_twice (l : HSpace n → I) (s : Simplex (j+2) (HSpace n)) :
    label l (rem (rem s)) = l (point s 2) := by
  rw [lab_drop,rem,coord,Fin.succAbove_zero,Fin.succ_one_eq_two]

def delta (F : Simplex j (HSpace n) → ℂ) (s : Simplex (j+1) (HSpace n)) :=
  ∑ i : Fin (j+2), (-1 : ℂ)^i.val * F (simplexFace s i)

lemma delta_succ (F : Simplex j (HSpace n) → ℂ) (s : Simplex (j+1) (HSpace n)) :
    delta F s = F (rem s) -
      ∑ i : Fin (j+1), (-1 : ℂ)^i.val * F (simplexFace s i.succ) := by
  rw [delta,Fin.sum_univ_succ]
  simp [rem,pow_succ,neg_mul,sub_eq_add_neg,Finset.sum_neg_distrib]

def select (l : HSpace n → I) (A : I → Simplex j (HSpace n) → ℂ)
    (s : Simplex j (HSpace n)) := A (label l s) s

lemma delta_select (l : HSpace n → I) (A : I → Simplex j (HSpace n) → ℂ)
    (s : Simplex (j+1) (HSpace n)) :
    delta (select l A) s = delta (A (label l s)) s +
      (A (label l (rem s)) (rem s) - A (label l s) (rem s)) := by
  rw [delta_succ,delta_succ]
  simp only [select,lab_succ]
  abel

def lift (l : HSpace n → I) (F : I → I → Simplex j (HSpace n) → ℂ)
    (s : Simplex (j+1) (HSpace n)) := select l (F (label l s)) (rem s)

lemma delta_lift (l : HSpace n → I) (F : I → I → Simplex j (HSpace n) → ℂ)
    (s : Simplex (j+2) (HSpace n)) :
    delta (lift l F) s =
      F (label l (rem s)) (label l (rem (rem s))) (rem (rem s)) -
      delta (select l (F (label l s))) (rem s) := by
  rw [delta_succ]
  simp only [lift,lab_succ,rem_succ,delta,select]

lemma account (l : HSpace n → I) (d : I → I → I → ℂ)
    (T : Simplex (j+2) (HSpace n) → ℂ) (K : Simplex j (HSpace n) → ℂ)
    (A : I → Simplex (j+1) (HSpace n) → ℂ)
    (F : I → I → Simplex j (HSpace n) → ℂ)
    (s : Simplex (j+2) (HSpace n))
    (hA : T s = delta (A (label l s)) s)
    (hF : A (label l (rem s)) (rem s) - A (label l s) (rem s) =
      delta (F (label l s) (label l (rem s))) (rem s))
    (hK : F (label l (rem s)) (label l (rem (rem s))) (rem (rem s)) -
      F (label l s) (label l (rem (rem s))) (rem (rem s)) +
      F (label l s) (label l (rem s)) (rem (rem s)) =
      -(sample d l s:ℂ) * K (rem (rem s))) :
    T s = delta (select l A) s + delta (lift l F) s +
      (sample d l s:ℂ) * K (s.comp (last j)) := by
  rw [delta_select,delta_lift,delta_select,← rem_rear]
  linear_combination hA - hF - hK

def chainRead (F : Simplex j (HSpace n) → ℂ) := Finsupp.linearCombination ℚ F

lemma delta_chain (F : Simplex j (HSpace n) → ℂ) (s : Simplex (j+1) (HSpace n)) :
    chainRead F (boundary j (Finsupp.single s 1)) = delta F s := by
  simp only [boundary,Finsupp.linearCombination_single,one_smul,map_sum,chainRead,delta,
    Rat.smul_def,Rat.cast_pow,Rat.cast_neg,Rat.cast_one]

end
end CupDescent

end
section

open OMA.S_wp_hodge_conjecture
open Set Filter Function ScalarDisk GraphTransfer ContinuousAlternatingMap
open scoped Topology BigOperators ContDiff
namespace CupForms
noncomputable section

variable {n j k q : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : E → ℂ} {B : AmbientForm E q} {x : E} {A : AmbientForm E 1}

/-- Evaluation of the product of a two-form and a q-form. The second index
is indexed in the tuple left after deletion of the first index. -/
def product (θ : AmbientForm E 2) (B : AmbientForm E q) (x : E) (v : Fin (q+2) → E) : ℂ :=
  ∑ i : Fin (q+1), ∑ j ≥ i, (-1 : ℤ)^(i.val + j.val) •
    (θ x ![v i.castSucc,v j.succ] * B x (j.removeNth (i.castSucc.removeNth v)))

lemma two (A : AmbientForm E 1) (x u v : E) :
    extDeriv A x ![u,v] = (fderiv ℝ A x u) ![v] - (fderiv ℝ A x v) ![u] := by
  have e : (0:Fin 2).removeNth ![u,v] = ![v] := by ext i; fin_cases i; rfl
  have h : (1:Fin 2).removeNth ![u,v] = ![u] := by ext i; fin_cases i; rfl
  rw [extDeriv,alternatizeUncurryFin_apply,Fin.sum_univ_two,e,h]
  simp [sub_eq_add_neg]

def cross (A : AmbientForm E 1) (B : AmbientForm E q) (x : E) :
    E →L[ℝ] E →L[ℝ] Alt E q := 
  ((ContinuousLinearMap.compL ℝ E (Alt E q) (Alt E q)).flip (fderiv ℝ B x)) ∘L
    ((ContinuousLinearMap.lsmul ℝ ℂ (E:=Alt E q)) ∘L linear (A x))

lemma cross_apply (A : AmbientForm E 1) (B : AmbientForm E q) (x u v : E) :
    cross A B x u v = A x ![u] • fderiv ℝ B x v := by
  rw [cross,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,linear_apply]
  rfl

lemma wedge_deriv (A : AmbientForm E 1) (B : AmbientForm E q) (x : E) :
    wedge A (extDeriv B) x =
      alternatizeUncurryFin (alternatizeUncurryFinCLM ℝ E ℂ ∘L cross A B x) := by
  have eq : pair (A x) (extDeriv B x) =
      alternatizeUncurryFinCLM ℝ E ℂ ∘L cross A B x := by
    apply ContinuousLinearMap.ext
    intro u
    rw [pair_apply,ContinuousLinearMap.comp_apply,alternatizeUncurryFinCLM_apply,
      cross,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,linear_apply]
    exact (alternatizeUncurryFin_smul (A x ![u]) (fderiv ℝ B x)).symm
  rw [wedge,eq]

lemma deriv_rule (sa : ContDiff ℝ ∞ A) (sb : ContDiff ℝ ∞ B) (x : E)
    (v : Fin (q+2) → E) :
    extDeriv (wedge A B) x v + wedge A (extDeriv B) x v =
      product (extDeriv A) B x v := by
  rw [deriv_wedge sa sb,wedge_deriv,
    alternatizeUncurryFin_alternatizeUncurryFinCLM_comp_apply,
    alternatizeUncurryFin_alternatizeUncurryFinCLM_comp_apply,product,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← smul_add,deriv_layer sa sb,deriv_layer sa sb,cross_apply,cross_apply,
    ContinuousAlternatingMap.add_apply,ContinuousAlternatingMap.add_apply,
    two]
  simp only [ContinuousAlternatingMap.smul_apply,smul_eq_mul,sub_mul]
  congr 1
  abel

end
end CupForms

end

section

open OMA.S_wp_hodge_conjecture
open Set Filter Function ScalarDisk GraphTransfer LocalPotential
open scoped Topology BigOperators ContDiff
open VerifiedStokes.SimplexStokes
namespace CupForms
noncomputable section

variable {n d q k : ℕ} {X : Set (HSpace n)}
  {η : AmbientForm (HSpace n) q}

/-- The restriction of the differential vanishes on all smooth plots in X. -/
def Flat (X : Set (HSpace n)) (η : AmbientForm (HSpace n) q) : Prop :=
  ∀ m : ℕ, ∀ (p : Param m → HSpace n), ContDiff ℝ ∞ p → ∀ u,
    (∀ᶠ y in 𝓝 u, p y ∈ X) → back p (extDeriv η) u = 0

lemma flat_lift (hx : SmoothProj n d X)
    (e : ∀ (U : Set (HChartSpace d)) g, HolLiftInto X U g → ∀ u ∈ U,
      ∀ v : Fin (q+1) → HChartSpace d, extDeriv η (plot g u)
        (fun i => fderiv ℝ (plot g) u (v i)) = 0) :
    Flat X η := by
  intro m p sp u h
  obtain ⟨C,hv⟩ := charts hx _ h.self_of_nhds
  have eq : C.P ∘ (C.Q ∘ p) =ᶠ[𝓝 u] p := by
    filter_upwards [h,sp.continuous.continuousAt.preimage_mem_nhds (C.op.mem_nhds hv)] with y hy hvy
    exact (C.right _ ⟨hy,hvy⟩).2
  have mem := (C.right _ ⟨h.self_of_nhds,hv⟩).1
  have t : back C.P (extDeriv η) (C.Q (p u)) = 0 := by
    rw [back_eq _ (C.agrees mem)]
    apply ContinuousAlternatingMap.ext
    intro v
    exact e _ _ C.hol _ mem v
  rw [← back_eq (extDeriv η) eq,back_comp _ ((C.sq.comp sp).differentiable (by simp) u)
    (C.sm.differentiable (by simp) _)]
  change (back C.P (extDeriv η) (C.Q (p u))).compContinuousLinearMap _ = _
  rw [t]
  rfl

lemma off_flat (hx : SmoothProj n d X) {γ : AmbientForm (HSpace n) (2*k)}
    (hγ : OffDiagonalTest X d k γ) : Flat X γ := by
  obtain ⟨_,a,b,_,_,h⟩ := hγ
  exact flat_lift hx fun U g hg u hu => (h U g hg u hu).1

lemma flat_zero (dη : Flat X η)
    {b : Chain (q+1) (HSpace n)} (ib : ChainIn X b) (sb : IsSmoothChain b) :
    periods (extDeriv η) b = 0 := by
  have e : period (extDeriv η) b = period 0 b := by
    apply period_tangent ib sb
    intro p sp u h
    rw [dη _ _ sp _ h]
    rfl
  rw [periods_eq,e]
  simp [period,Finsupp.sum,simplexPeriod]

lemma periods_diff (sη : ContDiff ℝ ∞ η) (dη : Flat X η)
    {c v : Chain q (HSpace n)} {b : Chain (q+1) (HSpace n)}
    (ib : ChainIn X b) (sb : IsSmoothChain b) (eb : boundary q b = c-v) :
    period η c = period η v := by
  have h := flat_zero dη ib sb
  rw [← stokes_chain (contDiff_infty.mp sη 1) sb,eb,map_sub,sub_eq_zero,periods_eq,periods_eq] at h
  exact h

end
end CupForms

end

section

open OMA.S_wp_hodge_conjecture
open Set Filter Function ScalarDisk GraphTransfer ContinuousAlternatingMap
open scoped Topology BigOperators ContDiff
namespace CupForms
noncomputable section

variable {n j k q : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : E → ℂ} {B : AmbientForm E q} {x : E} {A : AmbientForm E 1}
  {θ : AmbientForm E 2} {X : Set (HSpace n)}

/-- The first factor has degree two, so the two inserted slots give a
factor of two under alternation. -/
def doubleInsertion (a : Alt E 2) (b : Alt E q) : E →L[ℝ] E →L[ℝ] Alt E q :=
  (ContinuousLinearMap.compL ℝ E ℂ (Alt E q) (times b)) ∘L
    (linear ∘L a.curryLeft)

lemma doubleInsertion_apply (a : Alt E 2) (b : Alt E q) (u v : E) :
    doubleInsertion a b u v = a ![u,v] • b := by
  change times b (linear (a.curryLeft u) v) = _
  rw [linear_apply]
  have ev : a.curryLeft u ![v] = a ![u,v] := by
    change a (Fin.cons u ![v]) = _
    congr 1
  rw [ev]
  rfl

lemma exchange (a : Alt E 2) (u v : E) : a ![v,u] = -a ![u,v] := by
  have e : ![v,u] = ![u,v] ∘ Equiv.swap (0:Fin 2) 1 := by
    ext i
    fin_cases i <;> simp
  rw [e]
  exact a.toAlternatingMap.map_swap _ (by decide : (0:Fin 2) ≠ 1)

def cup (θ : AmbientForm E 2) (B : AmbientForm E q) : AmbientForm E (q+2) :=
  fun x => (2:ℂ)⁻¹ • alternatizeUncurryFin
    (alternatizeUncurryFinCLM ℝ E ℂ ∘L doubleInsertion (θ x) (B x))

lemma cup_apply (θ : AmbientForm E 2) (B : AmbientForm E q) (x : E) (v : Fin (q+2) → E) :
    cup θ B x v = product θ B x v := by
  rw [cup,ContinuousAlternatingMap.smul_apply,
    alternatizeUncurryFin_alternatizeUncurryFinCLM_comp_apply,product,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [doubleInsertion_apply,doubleInsertion_apply,ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.smul_apply,exchange _ (v i.castSucc) (v j.succ),
    smul_comm (2:ℂ)⁻¹]
  congr 1
  simp only [smul_eq_mul]
  ring

lemma differential (sa : ContDiff ℝ ∞ A) (sb : ContDiff ℝ ∞ B) (x : E) :
    extDeriv (wedge A B) x + wedge A (extDeriv B) x = cup (extDeriv A) B x := by
  ext v
  rw [ContinuousAlternatingMap.add_apply,cup_apply,deriv_rule sa sb]

end
end CupForms

end

section

open OMA.S_wp_hodge_conjecture
open Set Filter Function ScalarDisk GraphTransfer LocalPotential CechReading MeasureTheory
open scoped Topology BigOperators ContDiff
open VerifiedStokes.SimplexStokes
namespace CupForms
noncomputable section

variable {n k q r : ℕ} {X : Set (HSpace n)} {U : Fin r → Set (HSpace n)}
  {d : Fin r → Fin r → Fin r → ℚ}
  {f : HSpace n → ℂ} {η : AmbientForm (HSpace n) q}
  {A : AmbientForm (HSpace n) 1} {θ : AmbientForm (HSpace n) 2}

lemma wedge_zero (A : AmbientForm (HSpace n) 1) (dη : Flat X η)
    {m : ℕ} {p : Param m → HSpace n} (sp : ContDiff ℝ ∞ p) {x}
    (h : ∀ᶠ y in 𝓝 x, p y ∈ X) (v : Fin (q+2) → Param m) :
    wedge A (extDeriv η) (p x) (fun a => fderiv ℝ p x (v a)) = 0 := by
  rw [wedge_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  have e : extDeriv η (p x) (i.removeNth fun a => fderiv ℝ p x (v a)) = 0 :=
    DFunLike.congr_fun (dη _ _ sp _ h) (i.removeNth v)
  rw [e,mul_zero,smul_zero]

lemma local_wedge (sη : ContDiff ℝ ∞ η) (dη : Flat X η) (sa : ContDiff ℝ ∞ A)
    {s : Simplex (q+2) (HSpace n)} (ss : IsSmoothSimplex s) (xs : lives X s)
    (eq : ∀ t, θ (s t) = extDeriv A (s t)) :
    simplexPeriod (cup θ η) s = CupDescent.delta (simplexPeriod (wedge A η)) s := by
  have h : simplexPeriod (cup θ η) s = simplexPeriod (cup (extDeriv A) η) s :=
    integrals ss fun t => by rw [cup,cup,eq]
  rw [h,CupDescent.delta,stokes_simplex (contDiff_infty.mp (wedge_sm sa sη) 1) ss]
  apply on_smooth ss xs
  intro p sp x hx
  apply ContinuousAlternatingMap.ext
  intro v
  rw [back_apply,back_apply,← differential sa sη,ContinuousAlternatingMap.add_apply,
    wedge_zero A dη sp hx,add_zero]

lemma wedge_minus (P Q : AmbientForm (HSpace n) 1) (η : AmbientForm (HSpace n) q)
    (x : HSpace n) :
    wedge P η x - wedge Q η x = wedge (P-Q) η x := by
  apply ContinuousAlternatingMap.ext
  intro v
  simp only [ContinuousAlternatingMap.sub_apply,wedge_apply,Pi.sub_apply,
    ← Finset.sum_sub_distrib,sub_mul,smul_sub]

lemma local_scalar (sη : ContDiff ℝ ∞ η) (dη : Flat X η)
    (sf : ContDiff ℝ ∞ f) {s : Simplex (q+1) (HSpace n)}
    (ss : IsSmoothSimplex s) (xs : lives X s) :
    simplexPeriod (wedge (extDeriv (asZero f)) η) s =
      CupDescent.delta (simplexPeriod (f • η)) s := by
  rw [CupDescent.delta,stokes_simplex (contDiff_infty.mp
    (show ContDiff ℝ ∞ (f • η) from sf.smul sη) 1) ss]
  apply on_smooth ss xs
  intro p sp x hx
  apply ContinuousAlternatingMap.ext
  intro v
  have e : extDeriv η (p x) (fun a => fderiv ℝ p x (v a)) = 0 :=
    DFunLike.congr_fun (dη _ _ sp _ hx) v
  rw [back_apply,back_apply,scalar_rule sf sη,ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply,e,smul_zero,zero_add]

lemma scale_period (b : ℂ) (η : AmbientForm (HSpace n) q)
    (s : Simplex q (HSpace n)) :
    simplexPeriod (b • η) s = b * simplexPeriod η s := by
  simp only [simplexPeriod,Pi.smul_apply,ContinuousAlternatingMap.smul_apply,
    smul_eq_mul,integral_const_mul]

end
end CupForms

end

end TransportForms

end

section

section

open MeasureTheory Set Filter Metric
open scoped Topology ContDiff
namespace BoundedSegment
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

omit [CompleteSpace F] in
lemma total_d {g : E → ℝ → F} (sm : ContDiff ℝ ∞ (Function.uncurry g)) (le : a ≤ b) (x : E) :
    fderiv ℝ (fun y => ∫ t in a..b, g y t) x =
      ∫ t in a..b, fderiv ℝ (fun y => g y t) x := by
  simp_rw [int_as le]
  exact (param_d sm (continuous_subtype_val (p:=fun z => z ∈ Icc a b))
    (measureSeg a b) x).fderiv
end
end BoundedSegment
end

open OMA.S_wp_hodge_conjecture ContinuousAlternatingMap
open Set Filter Function MeasureTheory
open scoped ContDiff Topology BigOperators
namespace RadialPrimitive
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {q : ℕ}

abbrev Space (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ) :=
  E [⋀^Fin k]→L[ℝ] ℂ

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

def ins (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ) [FiniteDimensional ℝ E] :
    Space (E × ℝ) (k+1) →L[ℝ] Space E k :=
  let := finite_forms (E:=E × ℝ) (k+1)
  LinearMap.toContinuousLinearMap {
    toFun := fun f => (f.curryLeft (0,1)).compContinuousLinearMap (ContinuousLinearMap.inl ℝ E ℝ)
    map_add' := fun f g => by ext v; rfl
    map_smul' := fun a f => by ext v; rfl }

def plane (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ) [FiniteDimensional ℝ E] :
    Space (E × ℝ) k →L[ℝ] Space E k :=
  let := finite_forms (E:=E × ℝ) k
  LinearMap.toContinuousLinearMap {
    toFun := fun f => f.compContinuousLinearMap (ContinuousLinearMap.inl ℝ E ℝ)
    map_add' := fun f g => by ext v; rfl
    map_smul' := fun a f => by ext v; rfl }

lemma ins_at (f : Space (E × ℝ) (q+1)) (v : Fin q → E) :
    ins E q f v = f (Matrix.vecCons (0,1) fun i => (v i,0)) := rfl

lemma plane_at (f : Space (E × ℝ) q) (v : Fin q → E) :
    plane E q f v = f (fun i => (v i,0)) := rfl

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] in
lemma delete (v : Fin (q+1) → E) (i : Fin (q+1)) :
    i.succ.removeNth (Matrix.vecCons ((0,1): E × ℝ) (fun j => (v j,0))) =
      Matrix.vecCons (0,1) fun j => (i.removeNth v j,0) := by
  funext j
  cases j using Fin.cases with
  | zero => simp [Fin.removeNth]
  | succ j => simp [Fin.removeNth,Fin.succ_succAbove_succ]

lemma cylinder_rule (D : E × ℝ →L[ℝ] Space (E × ℝ) (q+1)) :
    ins E (q+1) (alternatizeUncurryFin D) =
      plane E (q+1) (D (0,1)) -
      alternatizeUncurryFin (ins E q ∘L D ∘L ContinuousLinearMap.inl ℝ E ℝ) := by
  apply ContinuousAlternatingMap.ext
  intro v
  rw [ins_at,alternatizeUncurryFin_apply,Fin.sum_univ_succ,
    ContinuousAlternatingMap.sub_apply,plane_at,alternatizeUncurryFin_apply]
  simp only [Fin.val_zero,pow_zero,one_smul,Fin.removeNth_zero,Matrix.cons_val_zero,
    Fin.val_succ,pow_succ,mul_neg_one,neg_smul,Finset.sum_neg_distrib,sub_eq_add_neg]
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [delete]
  rfl

end
end RadialPrimitive

end

section

open OMA.S_wp_hodge_conjecture ContinuousAlternatingMap
open Set Filter Function MeasureTheory
open scoped ContDiff Topology BigOperators
namespace RadialPrimitive
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {q : ℕ}

def horizontal (H : AmbientForm (E × ℝ) (q+1)) (x : E) (t : ℝ) :=
  ins E q (H (x,t))

def transgress (H : AmbientForm (E × ℝ) (q+1)) : AmbientForm E q :=
  fun x => ∫ t in (0:ℝ)..1, horizontal H x t

variable {H : AmbientForm (E × ℝ) (q+1)}

lemma horizontal_smooth (h : ContDiff ℝ ∞ H) :
    ContDiff ℝ ∞ (Function.uncurry (horizontal H)) :=
  (ins E q).contDiff.comp h

lemma smooth_transgress (h : ContDiff ℝ ∞ H) :
    ContDiff ℝ ∞ (transgress H) :=
  BoundedSegment.smooth_int (horizontal_smooth h) zero_le_one

lemma space_d (h : ContDiff ℝ ∞ H) (x : E) (t : ℝ) :
    fderiv ℝ (fun y => horizontal H y t) x =
      (ins E q ∘L fderiv ℝ H (x,t) ∘L ContinuousLinearMap.inl ℝ E ℝ) := by
  have e : HasFDerivAt (fun y : E => (y,t)) (ContinuousLinearMap.inl ℝ E ℝ) x :=
    (hasFDerivAt_id (𝕜:=ℝ) x).prodMk (hasFDerivAt_const t x)
  exact ((ins E q).hasFDerivAt.comp x (((h.differentiable (by simp) (x,t)).hasFDerivAt).comp x e)).fderiv

lemma time_d (h : ContDiff ℝ ∞ H) (x : E) (t : ℝ) :
    HasDerivAt (fun z => plane E (q+1) (H (x,z)))
      (plane E (q+1) (fderiv ℝ H (x,t) (0,1))) t := by
  have e : HasDerivAt (fun z : ℝ => (x,z)) ((0,1) : E × ℝ) t :=
    (hasDerivAt_const t x).prodMk (hasDerivAt_id' t)
  exact (plane E (q+1)).hasFDerivAt.comp_hasDerivAt t
    ((h.differentiable (by simp) (x,t)).hasFDerivAt.comp_hasDerivAt t e)

lemma commuted {U V : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (L : U →L[ℝ] V) {f : ℝ → U} (c : Continuous f) (g : ℝ → V)
    (d : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt g (L (f t)) t) :
    L (∫ t in (0:ℝ)..1, f t) = g 1 - g 0 := by
  rw [← L.intervalIntegral_comp_comm (c.intervalIntegrable ..)]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=g) ?_
    ((L.continuous.comp c).intervalIntegrable ..)
  simpa [uIcc_of_le zero_le_one] using d

lemma transgress_eq (h : ContDiff ℝ ∞ H) {x : E}
    (flat : ∀ t ∈ Icc (0:ℝ) 1, extDeriv H (x,t) = 0) :
    extDeriv (transgress H) x = plane E (q+1) (H (x,1)) - plane E (q+1) (H (x,0)) := by
  let B := fun t : ℝ => fderiv ℝ (fun y => horizontal H y t) x
  let L := alternatizeUncurryFinCLM (n:=q) ℝ E ℂ
  have c : Continuous B := by
    change Continuous (fun t : ℝ => BoundedSegment.firstD (Function.uncurry (horizontal H)) (x,t))
    exact (BoundedSegment.smooth_firstD (horizontal_smooth h)).continuous.comp
      ((continuous_const (y:=x)).prodMk (continuous_id (X:=ℝ)))
  have e : fderiv ℝ (transgress H) x = ∫ t in (0:ℝ)..1, B t :=
    BoundedSegment.total_d (g:=horizontal H) (horizontal_smooth h) zero_le_one x
  change L (fderiv ℝ (transgress H) x) = _
  rw [e]
  refine commuted (U:=E →L[ℝ] Space E q) (V:=Space E (q+1)) (f:=B) L c (fun t => plane E (q+1) (H (x,t))) ?_
  intro t ht
  have z := cylinder_rule (fderiv ℝ H (x,t))
  change ins E (q+1) (extDeriv H (x,t)) = _ at z
  rw [flat t ht,_root_.map_zero] at z
  change HasDerivAt _ (alternatizeUncurryFin (fderiv ℝ (fun y => horizontal H y t) x)) _
  rw [space_d h,← sub_eq_zero.mp z.symm]
  exact time_d h x t

end
end RadialPrimitive

end

section

open OMA.S_wp_hodge_conjecture ContinuousAlternatingMap
open Set Filter Function MeasureTheory
open scoped ContDiff Topology BigOperators
namespace RadialPrimitive
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {q : ℕ}

open TransportForms.GraphTransfer

def radial (c : E) (p : E × ℝ) := c + p.2 • (p.1 - c)
omit [FiniteDimensional ℝ E] in
lemma radial_sm (c : E) : ContDiff ℝ ∞ (radial c) := by
  unfold radial
  fun_prop

def potential (c : E) (W : AmbientForm E (q+1)) :=
  transgress (back (radial c) W)

variable {W : AmbientForm E (q+1)}

lemma potential_sm (c : E) (sw : ContDiff ℝ ∞ W) : ContDiff ℝ ∞ (potential c W) :=
  smooth_transgress (back_smooth (radial_sm c) sw)

lemma slice (c x : E) (t : ℝ) (W : AmbientForm E (q+1)) :
    plane E (q+1) (back (radial c) W (x,t)) = back (fun y => radial c (y,t)) W x := by
  let i : E → E × ℝ := fun y => (y,t)
  have e : HasFDerivAt i (ContinuousLinearMap.inl ℝ E ℝ) x :=
    (hasFDerivAt_id (𝕜:=ℝ) x).prodMk (hasFDerivAt_const t x)
  change _ = back (radial c ∘ i) W x
  rw [back_comp W e.differentiableAt ((radial_sm c).differentiable (by simp) _)]
  unfold back
  rw [e.fderiv]
  rfl

lemma potential_d (c x : E) (sw : ContDiff ℝ ∞ W)
    (h : ∀ t ∈ Icc (0:ℝ) 1, extDeriv W (radial c (x,t)) = 0) :
    extDeriv (potential c W) x = W x := by
  have f : ∀ t ∈ Icc (0:ℝ) 1, extDeriv (back (radial c) W) (x,t) = 0 := by
    intro t ht
    unfold back
    rw [extDeriv_pullback (sw.differentiable (by simp) (radial c (x,t)))
      ((radial_sm c).contDiffAt (x:=(x,t))) (by simp;decide),h t ht]
    rfl
  rw [potential,transgress_eq (back_smooth (radial_sm c) sw) f,slice,slice]
  have e : (fun y => radial c (y,1)) = id := by funext y; simp [radial]
  have z : (fun y => radial c (y,0)) = fun _ => c := by funext y; simp [radial]
  rw [e,z]
  apply ContinuousAlternatingMap.ext
  intro v
  rw [ContinuousAlternatingMap.sub_apply,back_apply,back_apply,fderiv_id,show fderiv ℝ (fun _ : E => c) x = 0 from (hasFDerivAt_const c x).fderiv]
  have g : W c (fun _ => 0) = 0 := (W c).map_zero
  change W x v - W c (fun _ => 0) = W x v
  rw [g,sub_zero]

lemma potential_on {U : Set E} (conv : Convex ℝ U) {c x : E} (hc : c ∈ U) (hx : x ∈ U)
    (sw : ContDiff ℝ ∞ W) (flat : ∀ y ∈ U, extDeriv W y = 0) :
    extDeriv (potential c W) x = W x := by
  apply potential_d c x sw
  intro t ht
  apply flat
  have e : radial c (x,t) = (1-t) • c + t • x := by
    simp [radial,sub_smul,smul_sub]
    abel
  rw [e]
  exact conv hc hx (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)

end
end RadialPrimitive

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function Metric
open TransportForms TransportForms.GraphTransfer TransportForms.ScalarDisk
open TransportForms.CechReading TransportForms.CupForms TransportForms.CupDescent
open TransportForms.VerifiedStokes.SimplexStokes RadialPrimitive
open scoped ContDiff Topology BigOperators
namespace ProductCalculation
noncomputable section
variable {n j q : ℕ} {X : Set (HSpace n)} {ρ : ℝ}
  {W : AmbientForm (HSpace n) 2} {A : AmbientForm (HSpace n) q}

def P (W : AmbientForm (HSpace n) 2) (i : HSpace n) := potential i W
def R (W : AmbientForm (HSpace n) 2) (i j : HSpace n) (x : HSpace n) : ℂ :=
  potential i (P W j - P W i) x ![]
def table (W : AmbientForm (HSpace n) 2) (i j k : HSpace n) : ℂ :=
  -(R W j k k - R W i k k + R W i j k)

lemma smP (sw : ContDiff ℝ ∞ W) (i : HSpace n) : ContDiff ℝ ∞ (P W i) := potential_sm i sw

lemma smR (sw : ContDiff ℝ ∞ W) (i j : HSpace n) : ContDiff ℝ ∞ (R W i j) :=
  (ContinuousAlternatingMap.apply ℝ (HSpace n) ℂ (ι:=Fin 0) ![]).contDiff.comp
    (potential_sm i ((smP sw j).sub (smP sw i)))

lemma R_eq (W : AmbientForm (HSpace n) 2) (i j : HSpace n) :
    asZero (R W i j) = potential i (P W j - P W i) := by
  funext x
  apply ContinuousAlternatingMap.ext
  intro v
  rw [Subsingleton.elim v ![]]
  rfl

def Tube (X : Set (HSpace n)) (ρ : ℝ) (W : AmbientForm (HSpace n) 2) :=
  ∀ i ∈ X, ∀ x ∈ ball i ρ, extDeriv W x = 0

lemma dP (pρ : 0 < ρ) (sw : ContDiff ℝ ∞ W) (h : Tube X ρ W)
    {i x : HSpace n} (hi : i ∈ X) (hx : x ∈ ball i ρ) :
    extDeriv (P W i) x = W x :=
  potential_on (convex_ball i ρ) (mem_ball_self pρ) hx sw (h i hi)

lemma dR (pρ : 0 < ρ) (sw : ContDiff ℝ ∞ W) (h : Tube X ρ W)
    {i j x : HSpace n} (hi : i ∈ X) (hj : j ∈ X) (hij : i ∈ ball j ρ)
    (hxi : x ∈ ball i ρ) (hxj : x ∈ ball j ρ) :
    extDeriv (asZero (R W i j)) x = (P W j - P W i) x := by
  rw [R_eq]
  apply potential_on (W:=P W j - P W i) ((convex_ball i ρ).inter (convex_ball j ρ)) ⟨mem_ball_self pρ,hij⟩
    ⟨hxi,hxj⟩ ((smP sw j).sub (smP sw i))
  intro y hy
  rw [ext_sub (smP sw j) (smP sw i),dP pρ sw h hj hy.2,dP pρ sw h hi hy.1,sub_self]

lemma table_eq (pρ : 0 < ρ) (sw : ContDiff ℝ ∞ W) (h : Tube X ρ W)
    {i j k x : HSpace n} (hi : i ∈ X) (hj : j ∈ X) (hk : k ∈ X)
    (hij : i ∈ ball j ρ) (hik : i ∈ ball k ρ) (hjk : j ∈ ball k ρ)
    (hxi : x ∈ ball i ρ) (hxj : x ∈ ball j ρ) (hxk : x ∈ ball k ρ) :
    R W j k x - R W i k x + R W i j x = - table W i j k := by
  let S := (ball i ρ ∩ ball j ρ) ∩ ball k ρ
  have cs : Convex ℝ S := ((convex_ball _ _).inter (convex_ball _ _)).inter (convex_ball _ _)
  have os : IsOpen S := (isOpen_ball.inter isOpen_ball).inter isOpen_ball
  have sk : k ∈ S := ⟨⟨mem_ball'.mpr (mem_ball.mp hik),
    mem_ball'.mpr (mem_ball.mp hjk)⟩,mem_ball_self pρ⟩
  let D := R W j k - R W i k + R W i j
  have f (u v : HSpace n) := (smR sw u v).differentiable (by simp)
  have d : Differentiable ℝ D := ((f j k).sub (f i k)).add (f i j)
  rw [table,neg_neg]
  change D x = D k
  apply cs.is_const_of_fderivWithin_eq_zero d.differentiableOn _ ⟨⟨hxi,hxj⟩,hxk⟩ sk
  intro y hy
  rw [fderivWithin_of_isOpen os hy]
  unfold D
  rw [fderiv_add ((f j k y).sub (f i k y)) (f i j y), fderiv_sub (f j k y) (f i k y)]
  apply ContinuousLinearMap.ext
  intro v
  simp only [_root_.add_apply,_root_.sub_apply,_root_.zero_apply,← asZero_d]
  rw [dR pρ sw h hj hk hjk hy.1.2 hy.2,dR pρ sw h hi hk hik hy.1.1 hy.2,
    dR pρ sw h hi hj hij hy.1.1 hy.1.2]
  simp only [Pi.sub_apply,ContinuousAlternatingMap.sub_apply]
  abel

end
end ProductCalculation

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function Metric
open TransportForms TransportForms.GraphTransfer TransportForms.ScalarDisk
open TransportForms.CechReading TransportForms.CupForms TransportForms.CupDescent
open TransportForms.VerifiedStokes.SimplexStokes RadialPrimitive
open scoped ContDiff Topology BigOperators
namespace ProductCalculation
noncomputable section
variable {n j q : ℕ} {X : Set (HSpace n)} {ρ : ℝ}
  {W : AmbientForm (HSpace n) 2} {A : AmbientForm (HSpace n) q}

open TransportForms.LocalPotential
def onOne (W : AmbientForm (HSpace n) 2) (A : AmbientForm (HSpace n) q) (i : HSpace n) :=
  simplexPeriod (wedge (P W i) A)

def onPair (W : AmbientForm (HSpace n) 2) (A : AmbientForm (HSpace n) q)
    (i j : HSpace n) := simplexPeriod (R W i j • A)

lemma change_pair (pρ : 0 < ρ) (sw : ContDiff ℝ ∞ W) (h : Tube X ρ W)
    (sm : ContDiff ℝ ∞ A) (da : Flat X A)
    {i j : HSpace n} (hi : i ∈ X) (hj : j ∈ X) (hij : i ∈ ball j ρ)
    {s : Simplex (q+1) (HSpace n)} (ss : IsSmoothSimplex s) (xs : lives X s)
    (li : lives (ball i ρ) s) (lj : lives (ball j ρ) s) :
    onOne W A j s - onOne W A i s = delta (onPair W A i j) s := by
  rw [onOne,onOne,← LocalPotential.period_sub ss (wedge_sm (smP sw j) sm)
    (wedge_sm (smP sw i) sm),onPair,← local_scalar sm da (smR sw i j) ss xs]
  apply integrals ss
  intro t
  rw [Pi.sub_apply,wedge_minus,wedge,wedge,dR pρ sw h hi hj hij (li t) (lj t)]

lemma sum_three (pρ : 0 < ρ) (sw : ContDiff ℝ ∞ W) (h : Tube X ρ W)
    (sm : ContDiff ℝ ∞ A)
    {i j k : HSpace n} (hi : i ∈ X) (hj : j ∈ X) (hk : k ∈ X)
    (hij : i ∈ ball j ρ) (hik : i ∈ ball k ρ) (hjk : j ∈ ball k ρ)
    {s : Simplex q (HSpace n)} (ss : IsSmoothSimplex s)
    (li : lives (ball i ρ) s) (lj : lives (ball j ρ) s) (lk : lives (ball k ρ) s) :
    onPair W A j k s - onPair W A i k s + onPair W A i j s =
      -(table W i j k) * simplexPeriod A s := by
  have sm' (a b : HSpace n) : ContDiff ℝ ∞ (R W a b • A) := (smR sw _ _).smul sm
  have ce : ContDiff ℝ ∞ (-(table W i j k) • A) := sm.const_smul (-table W i j k)
  rw [onPair,onPair,onPair,← LocalPotential.period_sub ss (sm' j k) (sm' i k),
    ← scale_period,← eq_sub_iff_add_eq,← LocalPotential.period_sub ss ce (sm' i j)]
  apply integrals ss
  intro t
  have e := table_eq pρ sw h hi hj hk hij hik hjk (li t) (lj t) (lk t)
  apply ContinuousAlternatingMap.ext
  intro v
  change (R W j k (s t) • A (s t) - R W i k (s t) • A (s t)) v =
    (-table W i j k • A (s t) - R W i j (s t) • A (s t)) v
  simp only [ContinuousAlternatingMap.sub_apply,ContinuousAlternatingMap.smul_apply,smul_eq_mul]
  rw [← sub_mul,← sub_mul,eq_sub_iff_add_eq.mpr e]

def Narrow (ρ : ℝ) (s : Simplex j (HSpace n)) := ∀ t u, dist (s t) (s u) < ρ

def correction (W : AmbientForm (HSpace n) 2) (A : AmbientForm (HSpace n) q) :=
  chainRead (select id (onOne W A)) + chainRead (lift id (onPair W A))

lemma small (pρ : 0 < ρ) (sw : ContDiff ℝ ∞ W) (h : Tube X ρ W)
    (sm : ContDiff ℝ ∞ A) (da : Flat X A)
    {s : Simplex (q+2) (HSpace n)} (ss : IsSmoothSimplex s) (xs : lives X s)
    (fine : Narrow ρ s) :
    simplexPeriod (cup W A) s =
      correction W A (boundary (q+1) (Finsupp.single s 1)) +
        sample (table W) id s * simplexPeriod A (s.comp (last q)) := by
  rw [correction,LinearMap.add_apply,delta_chain,delta_chain]
  have ma (i : Fin (q+3)) : lives (ball (point s i) ρ) s := fun t => fine t _
  have face {Y : Set (HSpace n)} (hy : lives Y s) : lives Y (rem s) := lives_face hy _
  have both {Y : Set (HSpace n)} (hy : lives Y s) : lives Y (rem (rem s)) :=
    lives_face (face hy) _
  have t : IsSmoothSimplex (rem s) := OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1.presmooth ss _
  have u : IsSmoothSimplex (rem (rem s)) := OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1.presmooth t _
  refine account id (table W) (simplexPeriod (cup W A)) (simplexPeriod A)
    (onOne W A) (onPair W A) s ?_ ?_ ?_
  · exact local_wedge sm da (smP sw _) ss xs (fun x => (dP pρ sw h (xs _) (ma 0 x)).symm)
  · rw [lab_drop]
    exact change_pair pρ sw h sm da (xs _) (xs _) (fine _ _) t (face xs)
      (face (ma 0)) (face (ma 1))
  · rw [lab_twice,lab_drop]
    exact sum_three pρ sw h sm (xs _) (xs _) (xs _) (fine _ _) (fine _ _) (fine _ _) u
      (both (ma 0)) (both (ma 1)) (both (ma 2))

end
end ProductCalculation

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function Metric
open TransportForms TransportForms.GraphTransfer TransportForms.ScalarDisk
open TransportForms.CechReading TransportForms.CupForms TransportForms.CupDescent
open TransportForms.VerifiedStokes.SimplexStokes RadialPrimitive
open scoped ContDiff Topology BigOperators
namespace ProductCalculation
noncomputable section
variable {n j q : ℕ} {X : Set (HSpace n)} {ρ : ℝ}
  {W : AmbientForm (HSpace n) 2} {A : AmbientForm (HSpace n) q}

open TransportForms.LocalPotential OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1 OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1
variable {L : Chain 2 (HSpace n) →ₗ[ℚ] ℚ} {a : ℂ}

def constantOne (n : ℕ) : AmbientForm (HSpace n) 0 := asZero (fun _ => 1)

lemma one_flat : Flat X (constantOne n) := by
  intro m p _ t _
  have h (x : HSpace n) : extDeriv (constantOne n) x = 0 := by
    apply ContinuousAlternatingMap.ext
    intro v
    have e : v = ![v 0] := by funext i; fin_cases i; rfl
    rw [e,constantOne,asZero_d]
    simp
  apply ContinuousAlternatingMap.ext
  intro v
  rw [back,h]
  rfl

lemma one_cup : cup W (constantOne n) = W := by
  funext x
  apply ContinuousAlternatingMap.ext
  intro v
  rw [cup_apply,product]
  have e : ![v (Fin.castSucc (0 : Fin 1)),v (Fin.succ (0 : Fin 1))] = v := by
    funext i
    fin_cases i <;> rfl
  simp only [Nat.reduceAdd]
  simp [constantOne,asZero]
  exact congrArg (W x) e


lemma triangle (pρ : 0 < ρ) (sw : ContDiff ℝ ∞ W) (h : Tube X ρ W)
    {s : Simplex 2 (HSpace n)} (ss : IsSmoothSimplex s) (xs : lives X s)
    (fine : Narrow ρ s) :
    simplexPeriod W s = correction W (constantOne n) (boundary 1 (Finsupp.single s 1)) +
      sample (table W) id s := by
  have e := small pρ sw h (A:=constantOne n) (asZero_sm contDiff_const) one_flat ss xs fine
  rwa [one_cup,constantOne,period_point,mul_one] at e

end
end ProductCalculation

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function Metric
open TransportForms TransportForms.GraphTransfer TransportForms.ScalarDisk
open TransportForms.CechReading TransportForms.CupForms TransportForms.CupDescent
open TransportForms.VerifiedStokes.SimplexStokes RadialPrimitive
open scoped ContDiff Topology BigOperators
namespace ProductCalculation
noncomputable section
variable {n j q : ℕ} {X : Set (HSpace n)} {ρ : ℝ}
  {W : AmbientForm (HSpace n) 2} {A : AmbientForm (HSpace n) q}

open TransportForms.LocalPotential OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1 OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1
variable {L : Chain 2 (HSpace n) →ₗ[ℚ] ℚ} {a : ℂ}
lemma factor {V W : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    (f : V →ₗ[ℚ] W) (L : V →ₗ[ℚ] ℂ) (h : ∀ v, f v = 0 → L v = 0) :
    ∃ M : W →ₗ[ℚ] ℂ, ∀ v, L v = M (f v) := by
  obtain ⟨g,hg⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨M,e⟩ := (L.comp g).exists_extend
  refine ⟨M,fun v => ?_⟩
  have inv : f (g (f.rangeRestrict v)) = f v := by
    exact congrArg Subtype.val (DFunLike.congr_fun hg (f.rangeRestrict v))
  have z := h (v - g (f.rangeRestrict v)) (by rw [map_sub,inv,sub_self])
  rw [map_sub,sub_eq_zero] at z
  exact z.trans (DFunLike.congr_fun e (f.rangeRestrict v)).symm

end
end ProductCalculation

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function Metric
open TransportForms TransportForms.GraphTransfer TransportForms.ScalarDisk
open TransportForms.CechReading TransportForms.CupForms TransportForms.CupDescent
open TransportForms.VerifiedStokes.SimplexStokes RadialPrimitive
open scoped ContDiff Topology BigOperators
namespace ProductCalculation
noncomputable section
variable {n j q : ℕ} {X : Set (HSpace n)} {ρ : ℝ}
  {W : AmbientForm (HSpace n) 2} {A : AmbientForm (HSpace n) q}

open TransportForms.LocalPotential OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1 OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1
variable {L : Chain 2 (HSpace n) →ₗ[ℚ] ℚ} {a : ℂ}

open PeriodCap
variable {D : Chain 1 (HSpace n) →ₗ[ℚ] ℂ}

def fr : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ},
  t+p = j → Simplex j V → Simplex p V :=
  fun {V} [_] p t {j} d s => s.comp ⟨_root_.stdSimplex.map
    (fun i : Fin (p+1) => (⟨i.val, by omega⟩ : Fin (j+1))),
    _root_.stdSimplex.continuous_map _⟩
def bk : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ},
  t+p = j → Simplex j V → Simplex t V :=
  fun {V} [_] p t {j} d s => s.comp ⟨_root_.stdSimplex.map
    (fun i : Fin (t+1) => (⟨p+i.val, by omega⟩ : Fin (j+1))),
    _root_.stdSimplex.continuous_map _⟩
lemma hf : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
  (d : t+p = j) (s : Simplex j V), fr p t d s =
  s.comp ⟨_root_.stdSimplex.map
    (fun i : Fin (p+1) => (⟨i.val, by omega⟩ : Fin (j+1))),
    _root_.stdSimplex.continuous_map _⟩ := by
  intros
  rfl
lemma hb : ∀ {V : Type} [TopologicalSpace V] (p t : ℕ) {j : ℕ}
  (d : t+p = j) (s : Simplex j V), bk p t d s =
  s.comp ⟨_root_.stdSimplex.map
    (fun i : Fin (t+1) => (⟨p+i.val, by omega⟩ : Fin (j+1))),
    _root_.stdSimplex.continuous_map _⟩ := by
  intros
  rfl
lemma zero_delta (sm : ContDiff ℝ ∞ A) (da : Flat X A)
    {s : Simplex (q+1) (HSpace n)} (ss : IsSmoothSimplex s) (xs : lives X s) :
    delta (simplexPeriod A) s = 0 := by
  have t := flat_zero da (single_in s xs) (on_single IsSmoothSimplex s ss 1)
  rw [← stokes_chain (contDiff_infty.mp sm 1) (on_single IsSmoothSimplex s ss 1)] at t
  exact (delta_chain (simplexPeriod A) s).symm.trans t

end
end ProductCalculation

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function Metric
open TransportForms TransportForms.GraphTransfer TransportForms.ScalarDisk
open TransportForms.CechReading TransportForms.CupForms TransportForms.CupDescent
open TransportForms.VerifiedStokes.SimplexStokes RadialPrimitive
open scoped ContDiff Topology BigOperators
namespace ProductCalculation
noncomputable section
variable {n j q : ℕ} {X : Set (HSpace n)} {ρ : ℝ}
  {W : AmbientForm (HSpace n) 2} {A : AmbientForm (HSpace n) q}

open TransportForms.LocalPotential OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1 OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1
variable {L : Chain 2 (HSpace n) →ₗ[ℚ] ℚ} {a : ℂ}

open PeriodCap
variable {D : Chain 1 (HSpace n) →ₗ[ℚ] ℂ}


lemma sample_front (s : Simplex (q+2) (HSpace n)) :
    sample (table W) id s = sample (table W) id (fr 2 q rfl s) := by
  simp only [sample,point,fr,ContinuousMap.comp_apply,ContinuousMap.coe_mk,
    _root_.stdSimplex.map_vertex]
  rfl

end
end ProductCalculation

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function Metric
open TransportForms TransportForms.GraphTransfer TransportForms.ScalarDisk
open TransportForms.CechReading TransportForms.CupForms TransportForms.CupDescent
open TransportForms.VerifiedStokes.SimplexStokes RadialPrimitive
open scoped ContDiff Topology BigOperators
namespace ProductCalculation
noncomputable section
variable {n j q : ℕ} {X : Set (HSpace n)} {ρ : ℝ}
  {W : AmbientForm (HSpace n) 2} {A : AmbientForm (HSpace n) q}

open TransportForms.LocalPotential OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1 OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1
variable {L : Chain 2 (HSpace n) →ₗ[ℚ] ℚ} {a : ℂ}

open PeriodCap
variable {D : Chain 1 (HSpace n) →ₗ[ℚ] ℂ}


def Thick (X : Set (HSpace n)) (ρ : ℝ) (A : AmbientForm (HSpace n) q) :=
  ∀ i ∈ X, ∀ x ∈ ball i ρ, extDeriv A x = 0

lemma flat_of_thick (pρ : 0 < ρ) (ha : Thick X ρ A) : Flat X A := by
  intro m p _ t et
  rw [back,ha (p t) et.self_of_nhds _ (mem_ball_self pρ)]
  rfl

lemma smooth_product (sw : ContDiff ℝ ∞ W) (sm : ContDiff ℝ ∞ A) :
    ContDiff ℝ ∞ (cup W A) := by
  apply from_evaluations
  intro v
  simp only [cup_apply,product,zsmul_eq_mul]
  apply ContDiff.sum
  intro i _
  apply ContDiff.sum
  intro j _
  apply ContDiff.mul contDiff_const
  exact ((ContinuousAlternatingMap.apply ℝ (HSpace n) ℂ ![v i.castSucc,v j.succ]).contDiff.comp
    sw).mul ((ContinuousAlternatingMap.apply ℝ (HSpace n) ℂ
      (j.removeNth (i.castSucc.removeNth v))).contDiff.comp sm)

lemma thick_product (pρ : 0 < ρ) (sw : ContDiff ℝ ∞ W) (h : Tube X ρ W)
    (sm : ContDiff ℝ ∞ A) (ha : Thick X ρ A) : Thick X ρ (cup W A) := by
  intro i hi x hx
  have eq : cup W A =ᶠ[𝓝 x] extDeriv (wedge (P W i) A) := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    have e := differential (smP sw i) sm y
    have z : wedge (P W i) (extDeriv A) y = 0 := by
      apply ContinuousAlternatingMap.ext
      intro v
      simp [wedge_apply,ha i hi y hy]
    rw [z,add_zero] at e
    rw [e]
    apply ContinuousAlternatingMap.ext
    intro v
    simp only [cup_apply,product,dP pρ sw h hi hy]
  rw [extDeriv,eq.fderiv_eq]
  change extDeriv (extDeriv (wedge (P W i) A)) x = 0
  rw [extDeriv_extDeriv (contDiff_infty.mp (wedge_sm (smP sw i) sm) 2) (by simp),Pi.zero_apply]

end
end ProductCalculation

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function Metric
open TransportForms TransportForms.GraphTransfer TransportForms.ScalarDisk
open TransportForms.CechReading TransportForms.CupForms TransportForms.CupDescent
open TransportForms.VerifiedStokes.SimplexStokes RadialPrimitive
open scoped ContDiff Topology BigOperators
namespace ProductCalculation
noncomputable section
variable {n j q : ℕ} {X : Set (HSpace n)} {ρ : ℝ}
  {W : AmbientForm (HSpace n) 2} {A : AmbientForm (HSpace n) q}

open TransportForms.LocalPotential OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1 OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1
variable {L : Chain 2 (HSpace n) →ₗ[ℚ] ℚ} {a : ℂ}

open PeriodCap
variable {D : Chain 1 (HSpace n) →ₗ[ℚ] ℂ}

variable {d : ℕ} {g : HSpace n → HSpace n}

lemma closed_pull (hx : SmoothProj n d X)
    (e : ∀ (U : Set (HChartSpace d)) g, HolLiftInto X U g → ∀ u ∈ U,
      ∀ v : Fin (q+1) → HChartSpace d, extDeriv A (plot g u)
        (fun i => fderiv ℝ (plot g) u (v i)) = 0)
    (p : HSpace n → HSpace n) (sp : ContDiff ℝ ∞ p)
    (u : HSpace n) (h : ∀ᶠ y in 𝓝 u, p y ∈ X) :
    back p (extDeriv A) u = 0 := by
  obtain ⟨C,hv⟩ := charts hx _ h.self_of_nhds
  have eq : C.P ∘ (C.Q ∘ p) =ᶠ[𝓝 u] p := by
    filter_upwards [h,sp.continuous.continuousAt.preimage_mem_nhds (C.op.mem_nhds hv)] with y hy hvy
    exact (C.right _ ⟨hy,hvy⟩).2
  have mem := (C.right _ ⟨h.self_of_nhds,hv⟩).1
  have t : back C.P (extDeriv A) (C.Q (p u)) = 0 := by
    rw [back_eq _ (C.agrees mem)]
    apply ContinuousAlternatingMap.ext
    intro v
    exact e _ _ C.hol _ mem v
  rw [← back_eq (extDeriv A) eq,back_comp _ ((C.sq.comp sp).differentiable (by simp) u)
    (C.sm.differentiable (by simp) _)]
  change (back C.P (extDeriv A) (C.Q (p u))).compContinuousLinearMap _ = _
  rw [t]
  rfl

lemma closed_tube (hx : SmoothProj n d X) (sp : ContDiff ℝ ∞ g)
    (nb : Metric.thickening ρ X ⊆ interior (g ⁻¹' X))
    (sm : ContDiff ℝ ∞ A)
    (e : ∀ (U : Set (HChartSpace d)) f, HolLiftInto X U f → ∀ u ∈ U,
      ∀ v : Fin (q+1) → HChartSpace d, extDeriv A (plot f u)
        (fun i => fderiv ℝ (plot f) u (v i)) = 0) :
    Thick X ρ (back g A) := by
  intro i hi x hy
  have h := nb (Metric.mem_thickening_iff.mpr ⟨i,hi,mem_ball.mp hy⟩)
  unfold back
  rw [extDeriv_pullback (sm.differentiable (by simp) (g x))
    (sp.contDiffAt (x:=x)) (by simp; decide)]
  exact closed_pull hx e g sp x (mem_interior_iff_mem_nhds.mp h)

lemma pulled (sp : ContDiff ℝ ∞ g) (idX : ∀ y ∈ X, g y = y)
    {z : Chain q (HSpace n)} (iz : ChainIn X z) (sz : IsSmoothChain z) :
    period (back g A) z = period A z := by
  apply period_tangent iz sz
  intro p sm u h
  have e : g ∘ p =ᶠ[𝓝 u] p := h.mono fun y hy => idX _ hy
  rw [← back_comp A (sm.differentiable (by simp) u) (sp.differentiable (by simp) _),
    back_eq A e]

lemma product_pull (W : AmbientForm (HSpace n) 2) (A : AmbientForm (HSpace n) q) :
    back g (cup W A) = cup (back g W) (back g A) := by
  funext x
  apply ContinuousAlternatingMap.ext
  intro v
  simp only [back_apply,cup_apply,product]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  congr 3
  funext b
  fin_cases b <;> rfl

end
end ProductCalculation

end

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function Metric
open TransportForms TransportForms.GraphTransfer TransportForms.ScalarDisk
open TransportForms.CechReading TransportForms.CupForms TransportForms.CupDescent
open TransportForms.VerifiedStokes.SimplexStokes RadialPrimitive
open scoped ContDiff Topology BigOperators
namespace ProductCalculation
noncomputable section
variable {n j q : ℕ} {X : Set (HSpace n)} {ρ : ℝ}
  {W : AmbientForm (HSpace n) 2} {A : AmbientForm (HSpace n) q}

open TransportForms.LocalPotential OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1 OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1
variable {L : Chain 2 (HSpace n) →ₗ[ℚ] ℚ} {a : ℂ}

open PeriodCap
variable {D : Chain 1 (HSpace n) →ₗ[ℚ] ℂ}


def scalarCup (f : Simplex 2 (HSpace n) → ℂ) (g : Simplex q (HSpace n) → ℂ)
    (s : Simplex (q+2) (HSpace n)) := f (fr 2 q rfl s) * g (bk 2 q rfl s)

lemma scalar_boundary (f : Simplex 2 (HSpace n) → ℂ) (g : Simplex q (HSpace n) → ℂ)
    (s : Simplex (q+3) (HSpace n)) :
    delta (scalarCup f g) s = delta f (fr 3 q rfl s) * g (bk 3 q rfl s) +
      f (fr 2 (q+1) rfl s) * delta g (bk 2 (q+1) rfl s) := by
  obtain ⟨hl,hr,hf',hb'⟩ := cut_faces hf hb (t:=q) (p:=2) rfl s
  rw [delta,split_faces (t:=q) (p:=2) rfl,delta,delta_succ,
    Fin.sum_univ_castSucc (n:=3),add_mul,mul_sub]
  simp only [hf',Fin.val_last,Fin.val_castSucc,rem,hb',
    show (-1:ℂ)^3 = -1 by norm_num,neg_mul,one_mul,Finset.sum_mul,Finset.mul_sum]
  have cancel (x y z : ℂ) : x + -y + (y - z) = x + -z := by ring
  rw [cancel]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by rw [scalarCup,(hl i).1,(hl i).2,mul_assoc]
  · rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [scalarCup,(hr i).1,(hr i).2]
    change (-1 : ℂ) ^ (2+i.val+1) * _ = _
    rw [show 2+i.val+1 = i.val+3 by omega,pow_add]
    ring

def faceNumber (W : AmbientForm (HSpace n) 2) (s : Simplex 2 (HSpace n)) :=
  sample (table W) id s

lemma number_closed (pρ : 0 < ρ) (sw : ContDiff ℝ ∞ W) (h : Tube X ρ W)
    {s : Simplex 3 (HSpace n)} (ss : IsSmoothSimplex s) (xs : lives X s) (fs : Narrow ρ s) :
    delta (faceNumber W) s = 0 := by
  have eq : ∀ i : Fin 4, faceNumber W (simplexFace s i) =
      simplexPeriod W (simplexFace s i) -
        correction W (constantOne n) (boundary 1 (Finsupp.single (simplexFace s i) 1)) := by
    intro i
    rw [triangle pρ sw h (s:=simplexFace s i) (presmooth ss _) (lives_face xs i) (fun _ _ => fs _ _),
      add_sub_cancel_left]
    rfl
  have z : boundary 1 (boundary 2 (Finsupp.single s 1)) = 0 :=
    TransportFill.WordPrism.edge_cycle 2 _
  let d := correction W (constantOne n)
  rw [delta]
  simp only [eq,mul_sub,Finset.sum_sub_distrib]
  rw [show (∑ i : Fin 4, (-1:ℂ)^i.val * simplexPeriod W (simplexFace s i)) = 0 from
    zero_delta sw (flat_of_thick pρ h) ss xs]
  have u := congrArg d z
  rw [boundary_atom,map_zero] at u
  simp only [map_sum,map_smul,Rat.smul_def,Rat.cast_pow,Rat.cast_neg,Rat.cast_one] at u
  exact sub_eq_zero.mpr u.symm

end
end ProductCalculation

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function Metric
open TransportForms TransportForms.GraphTransfer TransportForms.ScalarDisk
open TransportForms.CechReading TransportForms.CupForms TransportForms.CupDescent
open TransportForms.VerifiedStokes.SimplexStokes RadialPrimitive
open scoped ContDiff Topology BigOperators
namespace ProductCalculation
noncomputable section
variable {n j q : ℕ} {X : Set (HSpace n)} {ρ : ℝ}
  {W : AmbientForm (HSpace n) 2} {A : AmbientForm (HSpace n) q}

open TransportForms.LocalPotential OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1 OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1
variable {L : Chain 2 (HSpace n) →ₗ[ℚ] ℚ} {a : ℂ}

open PeriodCap
variable {D : Chain 1 (HSpace n) →ₗ[ℚ] ℂ}


def PeriodNull (X : Set (HSpace n)) (A : AmbientForm (HSpace n) q) :=
  ∀ z, ChainIn X z ∧ IsSmoothChain z ∧ IsCycle z → period A z = 0

lemma primitive {B : AmbientForm (HSpace n) (q+1)} (null : PeriodNull X B) :
    ∃ b : Simplex q (HSpace n) → ℂ,
    ∀ s : Simplex (q+1) (HSpace n), IsSmoothSimplex s → lives X s →
      simplexPeriod B s = delta b s := by
  let S : Submodule ℚ (Chain (q+1) (HSpace n)) := {
    carrier := {c | ChainIn X c ∧ IsSmoothChain c}
    zero_mem' := ⟨fun _ h => (h rfl).elim,fun _ h => (h rfl).elim⟩
    add_mem' := by
      rintro x y ⟨px,sx⟩ ⟨py,sy⟩
      exact ⟨on_add px py,sm_add sx sy⟩
    smul_mem' := by
      rintro r c ⟨p,s⟩
      exact ⟨on_scale r p,sm_scale r s⟩ }
  obtain ⟨M,hm⟩ := ProductCalculation.factor ((boundary q).comp S.subtype)
    ((periods B).comp S.subtype) (by
      intro c hc
      have hs : ChainIn X c.val ∧ IsSmoothChain c.val := c.property
      exact (periods_eq _ _).trans (null _ ⟨hs.1,hs.2,hc⟩))
  let b := fun s => M (Finsupp.single s 1)
  have em : chainRead b = M := by
    apply PeriodCap.map_ext
    intro s
    simp only [chainRead,Finsupp.linearCombination_single,one_smul,b]
  refine ⟨b,?_⟩
  intro s ss xs
  have inS : Finsupp.single s (1 : ℚ) ∈ S :=
    ⟨PeriodCap.single_in s xs,on_single IsSmoothSimplex s ss _⟩
  have e := hm ⟨_,inS⟩
  change periods B (Finsupp.single s 1) = M (boundary q (Finsupp.single s 1)) at e
  rwa [periods,Finsupp.linearCombination_single,one_smul,← em,delta_chain] at e

lemma exact_right (pρ : 0 < ρ) (sw : ContDiff ℝ ∞ W) (h : Tube X ρ W)
    (null : PeriodNull X A) :
    ∃ b : Simplex (q+1) (HSpace n) → ℂ,
      ∀ s : Simplex (q+2) (HSpace n), IsSmoothSimplex s → lives X s → Narrow ρ s →
        sample (table W) id s * simplexPeriod A (s.comp (last q)) = delta b s := by
  cases q with
  | zero =>
    refine ⟨fun _ => 0,?_⟩
    intro s ss xs _
    let u := s.comp (last 0)
    have su : IsSmoothSimplex u := presmooth ss _
    have xu : lives X u := fun _ => xs _
    have e := null _ ⟨single_in u xu,on_single IsSmoothSimplex u su _,trivial⟩
    rw [← periods_eq,periods,Finsupp.linearCombination_single,one_smul] at e
    rw [show simplexPeriod A (s.comp (last 0)) = 0 from e,mul_zero]
    simp [delta]
  | succ q =>
    obtain ⟨b,eb⟩ := primitive null
    refine ⟨scalarCup (faceNumber W) b,?_⟩
    intro s ss xs fs
    rw [scalar_boundary,number_closed pρ sw h (s:=fr 3 q rfl s)
      (presmooth ss _) (fun _ => xs _) (fun _ _ => fs _ _),zero_mul,zero_add,
      sample_front,eb (s.comp (last (q+1))) (presmooth ss _) (fun _ => xs _)]
    rfl

end
end ProductCalculation

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function Metric
open TransportForms TransportForms.GraphTransfer TransportForms.ScalarDisk
open TransportForms.CechReading TransportForms.CupForms TransportForms.CupDescent
open TransportForms.VerifiedStokes.SimplexStokes RadialPrimitive
open scoped ContDiff Topology BigOperators
namespace ProductCalculation
noncomputable section
variable {n j q : ℕ} {X : Set (HSpace n)} {ρ : ℝ}
  {W : AmbientForm (HSpace n) 2} {A : AmbientForm (HSpace n) q}

open TransportForms.LocalPotential OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1 OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1
variable {L : Chain 2 (HSpace n) →ₗ[ℚ] ℚ} {a : ℂ}

open PeriodCap
variable {D : Chain 1 (HSpace n) →ₗ[ℚ] ℂ}


open TransportFill.SmallChainsProof.W863RegisteredSubdivision

lemma null_fine (pρ : 0 < ρ) (sw : ContDiff ℝ ∞ W) (h : Tube X ρ W)
    (sm : ContDiff ℝ ∞ A) (da : Flat X A) (null : PeriodNull X A)
    {z : Chain (q+2) (HSpace n)} (iz : ChainIn X z) (sz : IsSmoothChain z)
    (cz : IsCycle z) (fine : ∀ s, z s ≠ 0 → Narrow ρ s) : period (cup W A) z = 0 := by
  obtain ⟨b,eb⟩ := exact_right pρ sw h null
  have eq : periods (cup W A) z =
      ((correction W A + chainRead b).comp (boundary (q+1))) z := by
    apply PeriodCap.on_eq
    intro s hs
    rw [LinearMap.comp_apply,LinearMap.add_apply,delta_chain,periods,
      Finsupp.linearCombination_single,one_smul,
      small pρ sw h sm da (sz _ hs) (iz _ hs) (fine _ hs),eb s (sz _ hs) (iz _ hs) (fine _ hs)]
  change boundary (q+1) z = 0 at cz
  rwa [periods_eq,LinearMap.comp_apply,cz,map_zero] at eq

lemma null_coarse (pρ : 0 < ρ) (sw : ContDiff ℝ ∞ W) (h : Tube X ρ W)
    (sm : ContDiff ℝ ∞ A) (ha : Thick X ρ A) (null : PeriodNull X A) :
    PeriodNull X (cup W A) := by
  rintro z ⟨iz,sz,cz⟩
  obtain ⟨N,dia⟩ := TransportFill.SmallChainsProof.W863SmallChains.eventually_diameter z pρ
  obtain ⟨b,ib,sb,eb⟩ := TransportFill.SmoothCap.smooth_iterate N z iz sz cz
  have da := flat_of_thick pρ ha
  have db := flat_of_thick pρ (thick_product pρ sw h sm ha)
  rw [periods_diff (smooth_product sw sm) db ib sb eb]
  apply null_fine pρ sw h sm da null (iterate_inside N z iz)
    (TransportFill.CechReading.iterate_sm N sz) (iterate_cycle N z cz)
  exact fun s hs => dia N le_rfl s (Finsupp.mem_support_iff.mpr hs)

theorem right_kernel : OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro n d X hx Z q A hA zero W hW
  refine ⟨cup W A,fun x v => cup_apply _ _ x v,?_⟩
  obtain ⟨g,sp,idX,nb⟩ := TransportFill.SoftCarrier.smooth_retraction hx
  obtain ⟨ρ,pρ,tube⟩ := (FiberPiece.projective_compact hx.1).exists_thickening_subset_open
    isOpen_interior nb
  have tw := closed_tube hx sp tube hW.1 hW.2
  have ta := closed_tube hx sp tube hA.1 hA.2
  have z : PeriodNull X (back g A) := by
    intro c hc
    rw [pulled sp idX hc.1 hc.2.1,zero _ hc]
  intro v hv
  rw [← pulled sp idX hv.1 hv.2.1,product_pull]
  exact null_coarse pρ (back_smooth sp hW.1) tw (back_smooth sp hA.1) ta z _ hv

end
end ProductCalculation

end

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function Metric
open TransportForms TransportForms.GraphTransfer TransportForms.ScalarDisk
open TransportForms.CechReading TransportForms.CupForms TransportForms.CupDescent
open TransportForms.VerifiedStokes.SimplexStokes RadialPrimitive
open scoped ContDiff Topology BigOperators
namespace ProductCalculation
noncomputable section
variable {n j q : ℕ} {X : Set (HSpace n)} {ρ : ℝ}
  {W : AmbientForm (HSpace n) 2} {A : AmbientForm (HSpace n) q}

open TransportForms.LocalPotential OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1 OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1
variable {L : Chain 2 (HSpace n) →ₗ[ℚ] ℚ} {a : ℂ}

open PeriodCap
variable {D : Chain 1 (HSpace n) →ₗ[ℚ] ℂ}


lemma restored {d : ℕ} {g : HSpace n → HSpace n}
    (sp : ContDiff ℝ ∞ g) (fx : ∀ y ∈ X, g y = y)
    (pρ : 0 < ρ) (sm : ContDiff ℝ ∞ A) (ta : Thick X ρ (back g A))
    {U : Set (HChartSpace d)} {f : HChartSpace d → (Fin (n+1) → ℂ)}
    (hf : HolLiftInto X U f) {u : HChartSpace d} (hu : u ∈ U)
    (v : Fin (q+1) → HChartSpace d) :
    extDeriv A (plot f u) (fun i => fderiv ℝ (plot f) u (v i)) = 0 := by
  have h := (hf.2.2 _ hu).2
  have z := ta _ h _ (mem_ball_self pρ)
  have e : g ∘ plot f =ᶠ[𝓝 u] plot f := by
    filter_upwards [hf.1.mem_nhds hu] with y hy
    exact fx _ (hf.2.2 _ hy).2
  change extDeriv (back g A) (plot f u) = 0 at z
  unfold back at z
  rw [extDeriv_pullback (sm.differentiable (by simp) _) (sp.contDiffAt (x:=plot f u))
    (by simp; decide)] at z
  have y : back g (extDeriv A) (plot f u) = 0 := z
  change back (plot f) (extDeriv A) u v = 0
  rw [← back_eq (extDeriv A) e,back_comp _ ((plot_smooth hf _ hu).differentiableAt (by simp))
    (sp.differentiable (by simp) _),back_apply,y]
  rfl

lemma closed_product {d : ℕ} (hx : SmoothProj n d X)
    (sw : ContDiff ℝ ∞ W)
    (dw : ∀ (U : Set (HChartSpace d)) f, HolLiftInto X U f → ∀ u ∈ U,
      ∀ v : Fin 3 → HChartSpace d, extDeriv W (plot f u)
        (fun i => fderiv ℝ (plot f) u (v i)) = 0)
    (sm : ContDiff ℝ ∞ A)
    (da : ∀ (U : Set (HChartSpace d)) f, HolLiftInto X U f → ∀ u ∈ U,
      ∀ v : Fin (q+1) → HChartSpace d, extDeriv A (plot f u)
        (fun i => fderiv ℝ (plot f) u (v i)) = 0)
    (U : Set (HChartSpace d)) (f) (hf : HolLiftInto X U f) (u) (hu : u ∈ U)
    (v : Fin (q+2+1) → HChartSpace d) :
    extDeriv (cup W A) (plot f u) (fun i => fderiv ℝ (plot f) u (v i)) = 0 := by
  obtain ⟨g,sp,fx,nb⟩ := TransportFill.SoftCarrier.smooth_retraction hx
  obtain ⟨ρ,pρ,tube⟩ := (FiberPiece.projective_compact hx.1).exists_thickening_subset_open
    isOpen_interior nb
  have tw := closed_tube hx sp tube sw dw
  have ta := closed_tube hx sp tube sm da
  refine restored sp fx pρ (smooth_product sw sm) ?_ hf hu v
  rw [product_pull]
  exact thick_product pρ (back_smooth sp sw) tw (back_smooth sp sm) ta

end
end ProductCalculation

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function Metric
open TransportForms TransportForms.GraphTransfer TransportForms.ScalarDisk
open TransportForms.CechReading TransportForms.CupForms TransportForms.CupDescent
open TransportForms.VerifiedStokes.SimplexStokes RadialPrimitive
open scoped ContDiff Topology BigOperators
namespace ProductCalculation
noncomputable section
variable {n j q : ℕ} {X : Set (HSpace n)} {ρ : ℝ}
  {W : AmbientForm (HSpace n) 2} {A : AmbientForm (HSpace n) q}

open TransportForms.LocalPotential OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1 OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1
variable {L : Chain 2 (HSpace n) →ₗ[ℚ] ℚ} {a : ℂ}

open PeriodCap
variable {D : Chain 1 (HSpace n) →ₗ[ℚ] ℂ}



lemma comparable (P Q : AmbientForm (HSpace n) q) (sp : ContDiff ℝ ∞ P)
    (sq : ContDiff ℝ ∞ Q) {b : Chain q (HSpace n)} (sb : IsSmoothChain b) :
    period P b - period Q b = period (P-Q) b := by
  have e : periods (P-Q) b = (periods P - periods Q) b := by
    apply PeriodCap.on_eq
    intro s hs
    simp only [periods,LinearMap.sub_apply,Finsupp.linearCombination_single,one_smul]
    exact LocalPotential.period_sub (sb s hs) sp sq
  rw [← periods_eq (P-Q),e,LinearMap.sub_apply,periods_eq,periods_eq]

theorem compatible : OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1.H2 := by
  intro n d X hx Z q A B ha hb equal W hw
  have sub : Z (A-B) := by
    have h : ContDiff ℝ ∞ (A-B) := ha.1.sub hb.1
    refine ⟨h,?_⟩
    intro U g hg u hu f v
    have e := extDeriv_add (h.differentiable (by simp) (f u))
      (hb.1.differentiable (by simp) (f u))
    rw [sub_add_cancel] at e
    have z := ha.2 U g hg u hu v
    change extDeriv A (f u) _ = 0 at z
    rw [e,ContinuousAlternatingMap.add_apply,hb.2 U g hg u hu v,add_zero] at z
    exact z
  have null : PeriodNull X (A-B) := by
    intro b ib
    rw [← comparable A B ha.1 hb.1 ib.2.1, equal b ib, sub_self]
  obtain ⟨M,me,zero⟩ := right_kernel n d X hx q (A-B) sub null W hw
  refine ⟨cup W B,⟨smooth_product hw.1 hb.1,
    closed_product hx hw.1 hw.2 hb.1 hb.2⟩,fun x v => cup_apply _ _ x v,?_⟩
  intro R pr u hu
  have er : R = cup W A := by
    funext x
    exact ContinuousAlternatingMap.ext fun v => (pr x v).trans (cup_apply W A x v).symm
  have em : cup W A - cup W B = M := by
    funext x
    apply ContinuousAlternatingMap.ext
    intro v
    rw [Pi.sub_apply,ContinuousAlternatingMap.sub_apply,cup_apply,cup_apply,product,product,me]
    simp only [Pi.sub_apply,ContinuousAlternatingMap.sub_apply,mul_sub,
      smul_sub,Finset.sum_sub_distrib]
  rw [er,← sub_eq_zero,comparable _ _ (smooth_product hw.1 ha.1)
    (smooth_product hw.1 hb.1) hu.2.1,em,zero u hu]

end
end ProductCalculation

end

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1.H2 := by
  exact ProductCalculation.compatible
