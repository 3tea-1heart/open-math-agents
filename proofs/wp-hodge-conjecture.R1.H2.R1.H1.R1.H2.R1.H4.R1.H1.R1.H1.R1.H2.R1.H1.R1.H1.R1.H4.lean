import OMAReductions.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.InnerProductSpace.Dual

section

/-!
# Smooth representatives for a weak system on projected two-forms

Proof of wp-hodge-conjecture.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H4 by @William7743.
The original statement is by @Hennyrick, R1 by @AnilAlapati and
R1.H2.R1 by @jimmyvosika. The remaining reductions on this path are mine.

We use the principal second derivative identity only at a point
where the field and its first tangential derivatives vanish.
Subtract a coordinate Taylor polynomial through degree one.
A product rule for this remainder determines the principal term
on any product of a section with a scalar coordinate function.
The coefficients of the first derivatives are commutators with
coordinate multiplication, corrected by column divergence.

In a normalized chart freeze the resulting matrix near zero.
Take as unknowns the functionals evaluated on all smooth
horizontal sections multiplied by localized tests. They are
bounded on L2 by change of variables and compactness. The
adjoint system for this family involves only its own members,
their first derivatives and smooth densities apart from the
common scalar principal operator. Dual estimates for the
localized resolvent give a smooth density for each member.
This part reuses my scalar regularity proof.

For reconstruction the real and imaginary coefficient readings
are total, though they need not be independent. Their duals
with respect to the coefficient pairing give a reconstruction
formula. Use projected constant sections and test each component
against a coordinate cutoff times the chart weight times a
coefficient of the requested field. This realizes the functional
locally with a smooth multiplier nonzero at the center. A finite
cover and a smooth reciprocal of the sum of squared multipliers
on the compact set then give one global smooth horizontal field.

The analytic method is classical elliptic regularity. Background
on freezing coefficients and Sobolev estimates appears in
L. C. Evans, Partial Differential Equations, Chapters 5-6.
I reuse my earlier local estimates, frame, integration and
projection calculations. The projective chart arguments draw
on @AnilAlapati, @matthewalbert-tech, @tharunekam and @Baseball6438.

https://github.com/William7743/open-math-agents/commit/f6e0c2380beef21e3d314e4ef788c1d15b4bcd12
https://github.com/William7743/open-math-agents/commit/7acfb9e32d5a0aa4698399c8419d6d9207be8c79
https://github.com/William7743/open-math-agents/commit/780febf4dd980dafb19a6c370ffbe9265477aabc
-/

end

section

section

open OMA.S_wp_hodge_conjecture Set Filter Function
open scoped ContDiff Topology BigOperators InnerProductSpace
namespace ProjectiveFrame
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)}

abbrev Ax (n : ℕ) := Fin (n+1)
abbrev Vec (n : ℕ) := Ax n → ℂ
abbrev Hil (n : ℕ) := EuclideanSpace ℂ (Ax n)
def mass (z : Vec n) : ℝ := ∑ i, Complex.normSq (z i)

lemma mass_pos {z : Vec n} (nz : z ≠ 0) : 0 < mass z := by
  obtain ⟨i,hi⟩ : ∃ i, z i ≠ 0 := by
    by_contra! h
    exact nz (funext h)
  exact Finset.sum_pos' (fun _ _ => Complex.normSq_nonneg _)
    ⟨i,Finset.mem_univ _,Complex.normSq_pos.mpr hi⟩

lemma mass_eq (z : Vec n) : (mass z : ℂ) = ∑ j, z j * star (z j) := by
  simp [mass,Complex.mul_conj]

lemma proj (z : Vec n) (i j : Ax n) : projPt z (i,j) = z i * star (z j) / (mass z:ℂ) := by
  rw [mass_eq]
  rfl

def action (P : HSpace n) (z : Vec n) : Vec n := fun i => ∑ j, P (i,j) * z j

def SelfAdj (U : HSpace n) : Prop := ∀ i j, star (U (i,j)) = U (j,i)

lemma projector (z : Vec n) : SelfAdj (projPt z) := by
  intro i j
  rw [proj,proj,star_div₀,star_mul,star_star,Complex.star_def,Complex.conj_ofReal]

lemma fixed {z : Vec n} (nz : z ≠ 0) : action (projPt z) z = z := by
  have ne : (mass z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mass_pos nz).ne'
  funext i
  have e : ∑ j, projPt z (i,j) * z j =
      (z i / (mass z:ℂ)) * ∑ j, z j * star (z j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [proj]
    ring
  exact e.trans (by rw [← mass_eq,div_mul_cancel₀ _ ne])

lemma project_pair {z : Vec n} (nz : z ≠ 0) (i j : Ax n) :
    ∑ k, projPt z (i,k) * projPt z (k,j) = projPt z (i,j) := by
  have e (k) : projPt z (i,k) * projPt z (k,j) =
      projPt z (i,k) * z k * (star (z j) / (mass z:ℂ)) := by rw [proj z k j]; ring
  simp_rw [e]
  rw [← Finset.sum_mul,show ∑ k, projPt z (i,k) * z k = z i from congrFun (fixed nz) i,
    proj,mul_div_assoc]

lemma trace_prod (z : Vec n) {U : HSpace n} (hu : SelfAdj U) (V : HSpace n) :
    (∑ i, ∑ j, ∑ k, projPt z (i,j) * (U (j,k) * V (k,i))) =
    (∑ k, action V z k * star (action U z k)) / (mass z : ℂ) := by
  rw [Finset.sum_div]
  conv_lhs =>
    enter [2,i]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [action,action,star_sum,Finset.sum_mul,Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum,Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [proj,star_mul,hu k j]
  ring

end
end ProjectiveFrame

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function
open scoped ContDiff Topology BigOperators InnerProductSpace
namespace ProjectiveFrame
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)}

variable {U : Set (HChartSpace d)} {g : HChartSpace d → Vec n} {t : HChartSpace d}

def plot (g : HChartSpace d → Vec n) := fun t => projPt (g t)

lemma smooth_at (h : HolLiftInto X U g) (ht : t ∈ U) : DifferentiableAt ℝ (plot g) t := by
  have dg := ((h.2.1 t ht).differentiableAt (h.1.mem_nhds ht)).restrictScalars ℝ
  have coord := differentiableAt_pi.mp dg
  have bar (i : Ax n) : DifferentiableAt ℝ (fun v => star (g v i)) t :=
    Complex.conjCLE.differentiableAt.comp t (coord i)
  apply differentiableAt_pi.mpr
  intro ij
  have ne : ∑ i, g t i * star (g t i) ≠ 0 := by
    rw [← mass_eq]
    exact Complex.ofReal_ne_zero.mpr (mass_pos (h.2.2 t ht).1).ne'
  simp only [plot,projPt,div_eq_mul_inv]
  exact ((coord ij.1).mul (bar ij.2)).mul ((DifferentiableAt.fun_sum
    (u:=Finset.univ) (A:=fun i u => g u i * star (g u i))
    (fun i _ => (coord i).mul (bar i))).inv ne)

lemma diff_self (dg : DifferentiableAt ℝ (plot g) t) (v : HChartSpace d) :
    SelfAdj (fderiv ℝ (plot g) t v) := by
  intro i j
  let b (i j : Ax n) : HChartSpace d →L[ℝ] ℂ :=
    (ContinuousLinearMap.proj (i,j)).comp (fderiv ℝ (plot g) t)
  have e (i j : Ax n) : HasFDerivAt (fun y => plot g y (i,j)) (b i j) t :=
    (ContinuousLinearMap.proj (i,j) : HSpace n →L[ℝ] ℂ).hasFDerivAt.comp t dg.hasFDerivAt
  have f : HasFDerivAt (fun y => star (plot g y (i,j)))
      (Complex.conjCLE.toContinuousLinearMap.comp (b i j)) t :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp t (e i j)
  have eq : (fun y => star (plot g y (i,j))) = fun y => plot g y (j,i) :=
    funext fun y => projector (g y) i j
  rw [eq] at f
  exact DFunLike.congr_fun (f.unique (e j i)) v

lemma tangent (h : HolLiftInto X U g) (ht : t ∈ U) (v : HChartSpace d) (i j : Ax n) :
    let P := plot g t
    let V := fderiv ℝ (plot g) t v
    (∑ k, P (i,k) * V (k,j)) + (∑ k, P (k,j) * V (i,k)) = V (i,j) := by
  have dg := smooth_at h ht
  let b (i j : Ax n) : HChartSpace d →L[ℝ] ℂ :=
    (ContinuousLinearMap.proj (i,j)).comp (fderiv ℝ (plot g) t)
  have e (i j : Ax n) : HasFDerivAt (fun y => plot g y (i,j)) (b i j) t :=
    (ContinuousLinearMap.proj (i,j) : HSpace n →L[ℝ] ℂ).hasFDerivAt.comp t dg.hasFDerivAt
  have f := HasFDerivAt.fun_sum (u:=Finset.univ)
    (A:=fun k : Ax n => (fun y => plot g y (i,k)) * (fun y => plot g y (k,j)))
    (A':=fun k => (plot g t (i,k)) • b k j + (plot g t (k,j)) • b i k)
    (fun k _ => (e i k).mul (e k j))
  have eq : (fun y => plot g y (i,j)) =ᶠ[𝓝 t]
      fun y => ∑ k, ((fun y => plot g y (i,k)) * (fun y => plot g y (k,j))) y := by
    filter_upwards [h.1.mem_nhds ht] with y hy
    exact (project_pair (h.2.2 y hy).1 i j).symm
  have q := DFunLike.congr_fun ((f.congr_of_eventuallyEq eq).unique (e i j)) v
  simp only [_root_.sum_apply,_root_.add_apply,_root_.smul_apply,smul_eq_mul,
    Finset.sum_add_distrib] at q
  exact q

lemma line_diff (h : HolLiftInto X U g) (ht : t ∈ U) (v : HChartSpace d) :
    action (fderiv ℝ (plot g) t v) (g t) =
      fderiv ℂ g t v - action (plot g t) (fderiv ℂ g t v) := by
  have ds := smooth_at h ht
  have dc := (h.2.1 t ht).differentiableAt (h.1.mem_nhds ht)
  have dg := dc.restrictScalars ℝ
  let b (i j : Ax n) : HChartSpace d →L[ℝ] ℂ :=
    (ContinuousLinearMap.proj (i,j)).comp (fderiv ℝ (plot g) t)
  let p (j : Ax n) : HChartSpace d →L[ℝ] ℂ :=
    (ContinuousLinearMap.proj j).comp (fderiv ℝ g t)
  have e (i j : Ax n) : HasFDerivAt (fun y => plot g y (i,j)) (b i j) t :=
    (ContinuousLinearMap.proj (i,j) : HSpace n →L[ℝ] ℂ).hasFDerivAt.comp t ds.hasFDerivAt
  have l (j : Ax n) : HasFDerivAt (fun y => g y j) (p j) t :=
    (ContinuousLinearMap.proj j : Vec n →L[ℝ] ℂ).hasFDerivAt.comp t dg.hasFDerivAt
  funext i
  have f := HasFDerivAt.fun_sum (u:=Finset.univ)
    (A:=fun k : Ax n => (fun y => plot g y (i,k)) * (fun y => g y k))
    (A':=fun k => (plot g t (i,k)) • p k + (g t k) • b i k)
    (fun k _ => (e i k).mul (l k))
  have eq : (fun y => g y i) =ᶠ[𝓝 t]
      fun y => ∑ k, ((fun y => plot g y (i,k)) * (fun y => g y k)) y := by
    filter_upwards [h.1.mem_nhds ht] with y hy
    exact congrFun (fixed (h.2.2 y hy).1).symm i
  have q := DFunLike.congr_fun ((f.congr_of_eventuallyEq eq).unique (l i)) v
  simp only [_root_.sum_apply,_root_.add_apply,_root_.smul_apply,smul_eq_mul,
    Finset.sum_add_distrib,p,b,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply,dc.fderiv_restrictScalars ℝ] at q
  rw [Pi.sub_apply,eq_sub_iff_add_eq,add_comm]
  refine Eq.trans ?_ q
  congr 1
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

end
end ProjectiveFrame

end

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function
open scoped ContDiff Topology BigOperators InnerProductSpace
namespace ProjectiveFrame
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)}

variable {U : Set (HChartSpace d)} {g : HChartSpace d → Vec n} {t : HChartSpace d}

def removeLine (P : HSpace n) : Vec n →ₗ[ℂ] Vec n where
  toFun w := w - action P w
  map_add' u v := by
    funext i
    simp only [action,Pi.sub_apply,Pi.add_apply,mul_add,Finset.sum_add_distrib]
    abel
  map_smul' c u := by
    funext i
    simp only [action,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sub,
      Finset.mul_sum]
    exact congrArg (_ - ·) (Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _)

def horizontal (g : HChartSpace d → Vec n) (t : HChartSpace d) :
    HChartSpace d →ₗ[ℂ] Vec n :=
  (removeLine (plot g t)).comp (fderiv ℂ g t).toLinearMap

lemma horizontal_eq (h : HolLiftInto X U g) (ht : t ∈ U) (v : HChartSpace d) :
    action (fderiv ℝ (plot g) t v) (g t) = horizontal g t v := line_diff h ht v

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
    (by rw [←mass_eq]; exact Complex.ofReal_ne_zero.mpr (mass_pos (h.2.2 x hx).1).ne'))
def right (P V : HSpace n) (i j : Ax n) := ∑ k, P (k,j) * V (i,k)

lemma right_eq (V : HSpace n) (z : Vec n) (i j : Ax n) :
    right (projPt z) V i j = action V z i * (star (z j) / (mass z : ℂ)) := by
  unfold right action
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl (fun k _ => by rw [proj]; ring)

lemma right_rotates (h : HolLiftInto X U g) (ht : t ∈ U) (v : HChartSpace d)
    (i j : Ax n) :
    right (plot g t) (fderiv ℝ (plot g) t (Complex.I • v)) i j =
      Complex.I * right (plot g t) (fderiv ℝ (plot g) t v) i j := by
  change right (projPt (g t)) _ i j = _ * right (projPt (g t)) _ i j
  rw [right_eq,right_eq,horizontal_eq h ht,horizontal_eq h ht,map_smul,
    Pi.smul_apply,smul_eq_mul,mul_assoc]

lemma joined (h : HolLiftInto X U g) (ht : t ∈ U) (v : HChartSpace d) (i j : Ax n) :
    let V := fderiv ℝ (plot g) t v
    star (right (plot g t) V j i) + right (plot g t) V i j = V (i,j) := by
  let V := fderiv ℝ (plot g) t v
  have eq : star (right (plot g t) V j i) = ∑ k, plot g t (i,k) * V (k,j) := by
    rw [right,star_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have pv := diff_self (smooth_at h ht) v j k
    change star (V (j,k)) = V (k,j) at pv
    have pp := projector (g t) k i
    change star (plot g t (k,i)) = plot g t (i,k) at pp
    rw [star_mul,pv,pp,mul_comm]
  change star (right (plot g t) V j i) + _ = _
  rw [eq]
  exact tangent h ht _ _ _

def turnAux (P V : HSpace n) : HSpace n := fun ij =>
  Complex.I * (right P V ij.1 ij.2 - star (right P V ij.2 ij.1))

lemma turned (h : HolLiftInto X U g) (ht : t ∈ U) (v : HChartSpace d) :
    turnAux (plot g t) (fderiv ℝ (plot g) t v) = fderiv ℝ (plot g) t (Complex.I • v) := by
  funext ij
  rw [←joined h ht (Complex.I • v) ij.1 ij.2,right_rotates h ht,right_rotates h ht]
  simp only [turnAux,star_mul,Complex.star_def,Complex.conj_I]
  ring
end
end ProjectiveFrame

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function
open scoped ContDiff Topology BigOperators InnerProductSpace
namespace ProjectiveFrame
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)}

def turn (n : ℕ) : HSpace n →L[ℝ] HSpace n →L[ℝ] HSpace n :=
  LinearMap.toContinuousLinearMap {
    toFun P := LinearMap.toContinuousLinearMap {
      toFun V := turnAux P V
      map_add' U V := by
        funext ij
        simp only [turnAux,right,Pi.add_apply,mul_add,Finset.sum_add_distrib,star_add]
        ring
      map_smul' c U := by
        funext ij
        simp only [turnAux,right,Pi.smul_apply,Complex.real_smul,RingHom.id_apply]
        simp_rw [mul_left_comm (P _) (c:ℂ) _,←Finset.mul_sum,star_mul,
          Complex.star_def,Complex.conj_ofReal]
        ring }
    map_add' P Q := by
      ext V ij
      change turnAux (P+Q) V ij = turnAux P V ij + turnAux Q V ij
      simp only [turnAux,right,Pi.add_apply,add_mul,Finset.sum_add_distrib,star_add]
      ring
    map_smul' c P := by
      ext V ij
      change turnAux (c • P) V ij = c • turnAux P V ij
      simp only [turnAux,right,Pi.smul_apply,Complex.real_smul,mul_assoc,
        ←Finset.mul_sum,star_mul,Complex.star_def,Complex.conj_ofReal]
      ring }


end
end ProjectiveFrame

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

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function LocalPotential
open scoped ContDiff Topology BigOperators Matrix
namespace CoordinateTrace
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)}

abbrev Ind (d : ℕ) := Fin d ⊕ Fin d
abbrev ChartD (n d : ℕ) := HChartSpace d →L[ℝ] HSpace n
abbrev Square (d : ℕ) := Matrix (Ind d) (Ind d) ℂ

def v (i : Fin d) : HChartSpace d := Pi.single i (1 : ℂ)
def basis : Ind d → HChartSpace d := Sum.elim v (fun i => Complex.I • v i)
def coord (x : HChartSpace d) : Ind d → ℝ :=
  Sum.elim (fun i => (x i).re) (fun i => (x i).im)

lemma resolution (x : HChartSpace d) : ∑ i, coord x i • basis i = x := by
  rw [Fintype.sum_sum_type]
  funext j
  simp [basis,v,coord,Finset.sum_apply,Pi.single_apply,Complex.real_smul,
    mul_ite,Complex.re_add_im]

def localD (C : Chart X d) (x : HSpace n) : ChartD n d := fderiv ℝ C.P (C.Q x)

lemma through (C : Chart X d) {U : Set (HChartSpace d)} {g} (h : HolLiftInto X U g)
    {t} (ht : t ∈ U) (hit : plot g t ∈ C.V) (z : HChartSpace d) :
    let D := fderiv ℝ (plot g) t
    localD C (plot g t) (fderiv ℝ C.Q (plot g t) (D z)) = D z := by
  have hs := plot_smooth h t ht
  have hh : C.P ∘ (C.Q ∘ plot g) =ᶠ[𝓝 t] plot g := by
    filter_upwards [h.1.mem_nhds ht,hs.continuousAt.preimage_mem_nhds (C.op.mem_nhds hit)]
      with y hy hv
    exact (C.right _ ⟨(h.2.2 _ hy).2,hv⟩).2
  have dd := hs.differentiableAt (by simp)
  have dh := (C.sq.differentiable (by simp) _).hasFDerivAt.comp t dd.hasFDerivAt
  have ee := (C.sm.differentiable (by simp) _).hasFDerivAt.comp t dh
  exact DFunLike.congr_fun ((ee.congr_of_eventuallyEq hh.symm).unique dd.hasFDerivAt) z


end
end CoordinateTrace

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function LocalPotential
open scoped ContDiff Topology BigOperators Matrix
namespace CoordinateTrace
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)}

open scoped Manifold

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma multiply_smooth {b : E → ℝ} {f : E → F} (hb : ContDiff ℝ ∞ b)
    (hf : ∀ x ∈ tsupport b, ContDiffAt ℝ ∞ f x) : ContDiff ℝ ∞ (fun x => b x • f x) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases h : x ∈ tsupport b
  · exact hb.contDiffAt.smul (hf x h)
  · have e : (fun y => b y • f y) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h] with y hy
      simp [show b y = 0 from hy]
    exact contDiffAt_const.congr_of_eventuallyEq e

theorem extend_local {S : Set (HSpace n)} (cp : IsCompact S) (T : HSpace n → F → Prop)
    (loc : ∀ x ∈ S, ∃ (U : Set (HSpace n)) (f : HSpace n → F), IsOpen U ∧ x ∈ U ∧
      (∀ y ∈ U, ContDiffAt ℝ ∞ f y) ∧ (∀ y ∈ S ∩ U, ∀ c, T y c → c = f y)) :
    ∃ f : HSpace n → F, ContDiff ℝ ∞ f ∧ ∀ y ∈ S, ∀ c, T y c → c = f y := by
  classical
  choose U f ho hm hs he using fun x : ↥S => loc x x.property
  have cover : S ⊆ ⋃ x, U x := fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hm _⟩
  obtain ⟨s,h⟩ := cp.elim_finite_subcover U ho cover
  have ev : S ⊆ ⋃ i : ↥s, U i.val := by
    intro x hx
    obtain ⟨i,hi,q⟩ := mem_iUnion₂.mp (h hx)
    exact mem_iUnion.mpr ⟨⟨i,hi⟩,q⟩
  obtain ⟨P,hP⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    𝓘(ℝ,HSpace n) cp.isClosed (fun i : ↥s => U i.val) (fun i => ho _) ev
  refine ⟨fun y => ∑ i : ↥s, P i y • f i.val y,?_,?_⟩
  · exact ContDiff.sum fun i _ => multiply_smooth (contMDiff_iff_contDiff.mp (P i).contMDiff)
      (fun y hy => hs _ y (hP i hy))
  intro y hy c hc
  have z : ∑ i : ↥s, P i y = 1 := by
    simpa only [finsum_eq_sum_of_fintype] using P.sum_eq_one hy
  calc
    c = ∑ i : ↥s, P i y • c := by rw [←Finset.sum_smul,z,one_smul]
    _ = _ := Finset.sum_congr rfl fun i _ => by
      by_cases h₀ : P i y = 0
      · rw [h₀,zero_smul,zero_smul]
      · rw [he i.val y ⟨hy,hP i (subset_tsupport _ h₀)⟩ c hc]


end
end CoordinateTrace

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function LocalPotential CoordinateTrace
open scoped ContDiff Topology BigOperators Matrix
namespace OrthFrame
noncomputable section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {b : F →L[ℝ] F →L[ℝ] ℝ} {D : E →L[ℝ] F}

def readDual (b : F →L[ℝ] F →L[ℝ] ℝ) (D : E →L[ℝ] F) :
    F →L[ℝ] E →L[ℝ] ℝ := (b.comp D).flip

def gram (b : F →L[ℝ] F →L[ℝ] ℝ) (D : E →L[ℝ] F) : E →L[ℝ] E →L[ℝ] ℝ :=
  (readDual b D).comp D

def ortho (b : F →L[ℝ] F →L[ℝ] ℝ) (D : E →L[ℝ] F) : F →L[ℝ] F :=
  D.comp ((gram b D).inverse.comp (readDual b D))

lemma invertible (pos : ∀ v, b v v = 0 → v = 0) (inj : Injective D) :
    (gram b D).IsInvertible := by
  let L := (gram b D).toLinearMap
  have h : LinearMap.ker L = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro u hu
    apply inj
    rw [map_zero]
    exact pos _ (show L u u = 0 by rw [hu];rfl)
  have dim : Module.finrank ℝ E = Module.finrank ℝ (E →L[ℝ] ℝ) := by
    let r : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (E →L[ℝ] ℝ) := LinearMap.toContinuousLinearMap
    rw [← r.finrank_eq,Module.finrank_linearMap_self]
  have q : Surjective L := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp
    (LinearMap.ker_eq_bot.mp h)
  let r := LinearEquiv.ofBijective L ⟨LinearMap.ker_eq_bot.mp h,q⟩
  exact ⟨r.toContinuousLinearEquiv,rfl⟩

lemma fixed (g : (gram b D).IsInvertible) (u : E) : ortho b D (D u) = D u :=
  congrArg D (g.inverse_apply_eq.mpr rfl)

lemma projects (g : (gram b D).IsInvertible) (u : E) (v : F) :
    b (D u) (ortho b D v) = b (D u) v := by
  have q := (g.inverse_apply_eq (y:= readDual b D v)).mp rfl
  exact (DFunLike.congr_fun q u).symm

lemma symmetric (g : (gram b D).IsInvertible) (sym : ∀ u v, b u v = b v u)
    (u v : F) : b (ortho b D u) v = b u (ortho b D v) := by
  let Q := (gram b D).inverse.comp (readDual b D)
  change b (D (Q u)) v = b u (D (Q v))
  rw [←projects g (Q u) v,sym]
  exact (projects g (Q v) u).trans (sym _ _)

end
end OrthFrame

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function LocalPotential CoordinateTrace
open scoped ContDiff Topology BigOperators Matrix
namespace OrthFrame
noncomputable section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {b : F →L[ℝ] F →L[ℝ] ℝ} {D : E →L[ℝ] F}

lemma post {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {g : E → F}
    (s : ContDiff ℝ ∞ g) (u : F →L[ℝ] G) : ContDiff ℝ ∞ (fun y => u (g y)) :=
  u.contDiff.comp s

lemma inverse_sm {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : G → E →L[ℝ] F} (s : ContDiff ℝ ∞ f) {x : G} (i : (f x).IsInvertible) :
    ContDiffAt ℝ ∞ (fun y => (f y).inverse) x := by
  letI := FiniteDimensional.complete ℝ E
  exact i.contDiffAt_map_inverse.comp x s.contDiffAt

lemma smooth (pos : ∀ v, b v v = 0 → v = 0) {D : F → E →L[ℝ] F}
    (s : ContDiff ℝ ∞ D) {x : F} (inj : Injective (D x)) :
    ContDiffAt ℝ ∞ (fun y => ortho b (D y)) x := by
  let r := (ContinuousLinearMap.flipₗᵢ ℝ E F ℝ).toContinuousLinearEquiv
  have sp : ContDiff ℝ ∞ (fun y => b.comp (D y)) := contDiff_const.clm_comp s
  have sr : ContDiff ℝ ∞ (fun y => readDual b (D y)) :=
    post (G:=F →L[ℝ] E →L[ℝ] ℝ) sp r.toContinuousLinearMap
  have sg : ContDiff ℝ ∞ (fun y => gram b (D y)) := sr.clm_comp s
  have si : ContDiffAt ℝ ∞ (fun y => (gram b (D y)).inverse) x :=
    inverse_sm sg (invertible pos inj)
  exact s.contDiffAt.clm_comp (si.clm_comp sr.contDiffAt)

variable {n d : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
  {g : HChartSpace d → (Fin (n+1) → ℂ)} {t : HChartSpace d} {x : HSpace n}


def dot (n : ℕ) : HSpace n →L[ℝ] HSpace n →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun u := LinearMap.toContinuousLinearMap {
      toFun v := ∑ i, (u i * star (v i)).re
      map_add' v w := by simp [mul_add,Finset.sum_add_distrib]
      map_smul' c v := by
        simp [Complex.real_smul,mul_left_comm _ (c:ℂ) _,Finset.mul_sum] }
    map_add' u v := by
      ext w
      change (∑ i, ((u+v) i * star (w i)).re) = (∑ i, (u i * star (w i)).re) +
        ∑ i, (v i * star (w i)).re
      simp [add_mul,Finset.sum_add_distrib]
    map_smul' c u := by
      ext v
      change (∑ i, ((c • u) i * star (v i)).re) = c * ∑ i, (u i * star (v i)).re
      simp [Complex.real_smul,mul_assoc,Finset.mul_sum] }

lemma dot_def (u v : HSpace n) : dot n u v = ∑ i, (u i * star (v i)).re := rfl

lemma dot_sym (u v : HSpace n) : dot n u v = dot n v u := by
  rw [dot_def,dot_def]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Complex.mul_re,mul_comm]

lemma dot_eq (v : HSpace n) : dot n v v = ∑ i, Complex.normSq (v i) := by
  rw [dot_def]
  exact Finset.sum_congr rfl fun i _ => by simp [Complex.mul_conj]

lemma positive (v : HSpace n) (h : dot n v v = 0) : v = 0 := by
  rw [dot_eq,Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _)] at h
  exact funext fun i => Complex.normSq_eq_zero.mp (h i (Finset.mem_univ _))

end
end OrthFrame

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function LocalPotential CoordinateTrace
open scoped ContDiff Topology BigOperators Matrix
namespace OrthFrame
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
  {g : HChartSpace d → (Fin (n+1) → ℂ)} {t : HChartSpace d} {x : HSpace n}

def At (X : Set (HSpace n)) (d : ℕ) (x : HSpace n) (T : HSpace n →L[ℝ] HSpace n) :=
  (∀ u v, dot n (T u) v = dot n u (T v)) ∧
    ∃ U : Set (HChartSpace d), ∃ g, HolLiftInto X U g ∧ ∃ t ∈ U,
      let D := fderiv ℝ (plot g) t
      plot g t = x ∧ Injective D ∧ (∀ u, T (D u) = D u) ∧ ∀ v, ∃ u, T v = D u

def Tangent (X : Set (HSpace n)) (d : ℕ) (x u : HSpace n) : Prop :=
  ∃ U : Set (HChartSpace d), ∃ g, HolLiftInto X U g ∧ ∃ t ∈ U,
    plot g t = x ∧ ∃ v, fderiv ℝ (plot g) t v = u

lemma within (C : Chart X d) (hit : x ∈ C.V) {v} (m : Tangent X d x v) :
    localD C x (fderiv ℝ C.Q x v) = v := by
  obtain ⟨U,g,h,t,ht,rfl,w,rfl⟩ := m
  exact through C h ht hit w

lemma chart_regular (C : Chart X d) (h : C.Q x ∈ C.U) : Injective (localD C x) := by
  rw [localD,(C.agrees h).fderiv_eq]
  exact C.reg _ h

lemma point (C : Chart X d) (m : x ∈ X ∩ C.V) :
    At X d x (ortho (dot n) (localD C x)) := by
  obtain ⟨h,r⟩ := C.right x m
  have a := chart_regular C h
  have e : localD C x = fderiv ℝ (plot C.g) (C.Q x) := (C.agrees h).fderiv_eq
  have g := invertible positive a
  refine ⟨symmetric g dot_sym,C.U,C.g,C.hol,C.Q x,h,?_⟩
  dsimp only
  rw [←e]
  exact ⟨(C.rep _ h).symm.trans r,a,fixed g,fun v =>
    ⟨(gram (dot n) (localD C x)).inverse (readDual (dot n) (localD C x) v),rfl⟩⟩

variable {T : HSpace n →L[ℝ] HSpace n}

lemma At.inside (e : At X d x T) (v) : Tangent X d x (T v) := by
  obtain ⟨_,U,g,h,t,ht,p,_,_,c⟩ := e
  obtain ⟨a,r⟩ := c v
  exact ⟨U,g,h,t,ht,p,a,r.symm⟩

lemma At.holds (hx : SmoothProj n d X) (e : At X d x T) {v} (m : Tangent X d x v) :
    T v = v := by
  obtain ⟨_,U,g,h,t,ht,rfl,inj,f,_⟩ := e
  obtain ⟨C,c⟩ := charts hx _ (h.2.2 t ht).2
  let D := fderiv ℝ (plot g) t
  let K := (fderiv ℝ C.Q (plot g t)).comp D
  have ki : Injective K := by
    intro u v a
    apply inj
    exact (through C h ht c u).symm.trans ((congrArg (localD C (plot g t)) a).trans (through C h ht c v))
  have ks := LinearMap.surjective_of_injective (f:=K.toLinearMap) ki
  obtain ⟨u,hu⟩ := ks (fderiv ℝ C.Q (plot g t) v)
  have ve : D u = v := (through C h ht c u).symm.trans
    ((congrArg (localD C (plot g t)) hu).trans (within C c m))
  rw [←ve]
  exact f u

end
end OrthFrame

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function LocalPotential CoordinateTrace
open scoped ContDiff Topology BigOperators Matrix
namespace OrthFrame
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
  {g : HChartSpace d → (Fin (n+1) → ℂ)} {t : HChartSpace d} {x : HSpace n}

lemma At.unique {P T : HSpace n →L[ℝ] HSpace n} (hx : SmoothProj n d X)
    (p : At X d x P) (a : At X d x T) : P = T := by
  ext u : 1
  apply sub_eq_zero.mp
  apply positive
  have e (v) : dot n (P u - T u) v = dot n u (P v) - dot n u (T v) := by
    rw [map_sub,_root_.sub_apply,p.1,a.1]
  rw [map_sub,e,e,p.holds hx (p.inside u),a.holds hx (p.inside u),
    p.holds hx (a.inside u),a.holds hx (a.inside u),sub_self,sub_self,sub_self]

def family (X : Set (HSpace n)) (d : ℕ)
    (P : HSpace n → HSpace n →L[ℝ] HSpace n) :=
  ContDiff ℝ ∞ P ∧ ∀ x ∈ X, At X d x (P x)

theorem projection (hx : SmoothProj n d X) :
    ∃ P : HSpace n → HSpace n →L[ℝ] HSpace n, family X d P := by
  have loc : ∀ x ∈ X, ∃ (V : Set (HSpace n)) (p : HSpace n → HSpace n →L[ℝ] HSpace n),
      IsOpen V ∧ x ∈ V ∧ (∀ y ∈ V, ContDiffAt ℝ ∞ p y) ∧
      ∀ y ∈ X ∩ V, ∀ c, At X d y c → c = p y := by
    intro x xm
    obtain ⟨C,c⟩ := charts hx x xm
    have sm : ContDiff ℝ ∞ (localD C) := (C.sm.fderiv_right (by simp)).comp C.sq
    refine ⟨C.V ∩ C.Q ⁻¹' C.U,fun y => ortho (dot n) (localD C y),
      C.op.inter (C.hol.1.preimage C.sq.continuous),⟨c,(C.right _ ⟨xm,c⟩).1⟩,?_,?_⟩
    · exact fun _ h => smooth positive sm (chart_regular C h.2)
    · exact fun _ h _ a => a.unique hx (point C ⟨h.1,h.2.1⟩)
  obtain ⟨P,hp,e⟩ := extend_local (FiberPiece.projective_compact hx.1) (At X d) loc
  refine ⟨P,hp,fun x mx => ?_⟩
  obtain ⟨C,c⟩ := charts hx x mx
  have a := point C (x:=x) ⟨mx,c⟩
  rw [←e x mx _ a]
  exact a

end
end OrthFrame

end

section

open Set Filter Function MeasureTheory
open scoped ContDiff Topology InnerProductSpace BigOperators ENNReal
namespace WeakGraph
noncomputable section
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [MeasurableSpace Z] [BorelSpace Z] {μ : Measure Z}
variable [IsFiniteMeasure μ] {S : Set Z} {I : (Z → ℝ) → ℝ}
  {a b : (Z → ℝ) → ℝ} {U V : Set Z}

structure Full (μ : Measure Z) (S : Set Z) : Prop where
  compact : IsCompact S
  carried : ∀ᵐ x ∂μ, x ∈ S
  positive : ∀ {U : Set Z}, IsOpen U → (S ∩ U).Nonempty → 0 < μ.real U

lemma Full.inL (h : Full μ S) {f : Z → ℝ} (df : Continuous f) : MemLp f 2 μ := by
  obtain ⟨C,m⟩ := h.compact.exists_bound_of_continuousOn df.continuousOn
  exact MemLp.of_bound df.aestronglyMeasurable C (h.carried.mono m)

lemma Full.integrable (h : Full μ S) {f : Z → ℝ} (df : Continuous f) : Integrable f μ :=
  (h.inL df).integrable (by norm_num)


end
end WeakGraph
namespace OrthFrame
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {z : Z}
lemma dprod {f g : Z → ℝ} (df : DifferentiableAt ℝ f z) (dg : DifferentiableAt ℝ g z)
    (v : Z) :
    fderiv ℝ (fun x => f x * g x) z v =
      f z * fderiv ℝ g z v + g z * fderiv ℝ f z v := by
  change fderiv ℝ (f * g) z v = _
  rw [fderiv_mul df dg]
  rfl


end OrthFrame

open OMA.S_wp_hodge_conjecture Set Filter Function MeasureTheory LocalPotential
open scoped ContDiff Topology BigOperators Matrix
namespace OrthFrame
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
  {g : HChartSpace d → (Fin (n+1) → ℂ)} {t : HChartSpace d} {x : HSpace n}

abbrev IJ (n : ℕ) := Fin (n+1) × Fin (n+1)
abbrev Idx (n : ℕ) := IJ n ⊕ IJ n

def axis : Idx n → HSpace n := Sum.elim (fun i => Pi.single i 1) (fun i => Pi.single i Complex.I)

lemma axis_r (i : IJ n) (v : HSpace n) : dot n (axis (.inl i)) v = (v i).re := by
  rw [dot_def,Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · simp [axis]
  · intro j _ h
    simp [axis,Pi.single_apply,h]

lemma axis_i (i : IJ n) (v : HSpace n) : dot n (axis (.inr i)) v = (v i).im := by
  rw [dot_def,Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · simp [axis]
  · intro j _ h
    simp [axis,Pi.single_apply,h]

lemma resolve (v : HSpace n) : ∑ i : Idx n, dot n (axis i) v • axis i = v := by
  rw [Fintype.sum_sum_type]
  simp only [axis_r,axis_i]
  funext i
  simp [axis,Finset.sum_apply,Pi.single_apply,Complex.real_smul,mul_ite,Complex.re_add_im]

lemma resolve_at {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : HSpace n →L[ℝ] F) (v : HSpace n) :
    ∑ i : Idx n, dot n (axis i) v • L (axis i) = L v := by
  conv_rhs => rw [←resolve v,map_sum]
  simp only [map_smul]

lemma resolve_dot (u v : HSpace n) :
    ∑ i : Idx n, dot n (axis i) u * dot n (axis i) v = dot n u v := by
  have a := resolve_at (dot n v) u
  have r (i : Idx n) := dot_sym v (axis i)
  simpa only [r,dot_sym v u,smul_eq_mul] using a


end
end OrthFrame

open OMA.S_wp_hodge_conjecture Set Filter Function MeasureTheory LocalPotential
open scoped ContDiff Topology BigOperators Matrix
namespace OrthFrame
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
  {g : HChartSpace d → (Fin (n+1) → ℂ)} {t : HChartSpace d} {x : HSpace n}

variable {P J : HSpace n → HSpace n →L[ℝ] HSpace n}
  {B : AmbientForm (HSpace n) 2} {C : AmbientForm (HSpace n) 3}
  {u v w : HSpace n}

def Res (f : HSpace n → ℝ) : Prop :=
  ∀ v, ∑ i : Idx n, dot n (axis i) v * f (axis i) = f v

lemma expands (L : HSpace n →L[ℝ] ℝ) : Res L := fun v => resolve_at L v

variable {Q : HSpace n →L[ℝ] HSpace n} {A : HSpace n → HSpace n → ℝ}

lemma pass (p : At X d x Q) (l : ∀ v, Res (fun u => A u v)) (r : ∀ u, Res (A u)) :
    ∑ i : Idx n, A (axis i) (Q (axis i)) =
      ∑ i : Idx n, A (Q (axis i)) (axis i) := by
  simp_rw [fun i : Idx n => (r (axis i) (Q (axis i))).symm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have eq := l (axis i) (Q (axis i))
  dsimp only at eq
  rw [←eq]
  exact Finset.sum_congr rfl fun j _ => by rw [←p.1,dot_sym (Q _)]

lemma transfer (p : At X d x Q) {f g : HSpace n → ℝ}
    (a : Res f) (b : Res g) (h : ∀ u, g (Q u) = g u) :
    ∑ i : Idx n, f (axis i) * g (axis i) =
      ∑ i : Idx n, f (Q (axis i)) * g (axis i) := by
  let L (u v : HSpace n) := f u * g v
  have l (v : HSpace n) : Res (fun u => L u v) := by
    intro u
    simp only [L,←mul_assoc,←Finset.sum_mul,a u]
  have r (u : HSpace n) : Res (L u) := by
    intro v
    simp only [L,mul_left_comm _ (f u) _,←Finset.mul_sum,b v]
  exact (show (∑ i : Idx n, f (axis i) * g (axis i)) =
    ∑ i : Idx n, L (axis i) (Q (axis i)) from
      Finset.sum_congr rfl fun i _ => by simp [L,h]).trans
    (pass p l r)


end
end OrthFrame


open OMA.S_wp_hodge_conjecture Set Filter Function MeasureTheory LocalPotential
open scoped ContDiff Topology BigOperators Matrix
namespace OrthFrame
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
  {g : HChartSpace d → (Fin (n+1) → ℂ)} {t : HChartSpace d} {x : HSpace n}

variable {P J : HSpace n → HSpace n →L[ℝ] HSpace n}
  {B : AmbientForm (HSpace n) 2} {C : AmbientForm (HSpace n) 3}
  {u v w : HSpace n}

open OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1
open ContinuousAlternatingMap

lemma Res.lin {f : HSpace n → ℝ} (h : Res f) :
    ∃ L : HSpace n →L[ℝ] ℝ, ∀ v, L v = f v := by
  refine ⟨∑ i : Idx n, f (axis i) • dot n (axis i),fun v => ?_⟩
  simp only [_root_.sum_apply,_root_.smul_apply,smul_eq_mul]
  exact (Finset.sum_congr rfl fun i _ => mul_comm _ _).trans (h v)

lemma Res.comp {f : HSpace n → ℝ} (h : Res f) (L : HSpace n →L[ℝ] HSpace n) :
    Res (fun u => f (L u)) := by
  obtain ⟨M,hM⟩ := h.lin
  simp_rw [←hM]
  exact expands (M.comp L)

lemma Res.minus {f : HSpace n → ℝ} (h : Res f) : Res (fun u => - f u) := by
  intro u
  simp only [mul_neg,Finset.sum_neg_distrib,h u]

lemma Res.scale {f : HSpace n → ℝ} (h : Res f) (a : ℝ) : Res (fun u => f u * a) := by
  intro u
  simp only [←mul_assoc,←Finset.sum_mul,h u]

lemma swap2 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E [⋀^Fin 2]→L[ℝ] ℂ) (u v : E) : B ![v,u] = -B ![u,v] := by
  have a : ![v,u] = ![u,v] ∘ Equiv.swap (0:Fin 2) 1 := by
    ext i
    fin_cases i <;> simp <;> rfl
  rw [a]
  exact B.toAlternatingMap.map_swap _ (by decide : (0:Fin 2) ≠ 1)

lemma swap3 (C : HSpace n [⋀^Fin 3]→L[ℝ] ℂ) (u v w : HSpace n) :
    C ![v,u,w] = -C ![u,v,w] := by
  have a : ![v,u,w] = ![u,v,w] ∘ Equiv.swap (0:Fin 3) 1 := by
    funext i
    fin_cases i <;> simp <;> rfl
  rw [a]
  exact C.toAlternatingMap.map_swap _ (by decide : (0:Fin 3) ≠ 1)

lemma roll (C : HSpace n [⋀^Fin 3]→L[ℝ] ℂ) (u v w : HSpace n) :
    C ![v,w,u] = C ![u,v,w] := by
  have a : ![v,w,u] = ![v,u,w] ∘ Equiv.swap (1:Fin 3) 2 := by
    funext i
    fin_cases i <;> simp <;> rfl
  rw [a,show C _ = -C ![v,u,w] from
    C.toAlternatingMap.map_swap _ (by decide : (1:Fin 3) ≠ 2),swap3,neg_neg]

variable (r : ℂ →L[ℝ] ℝ)

lemma res2 (B : HSpace n [⋀^Fin 2]→L[ℝ] ℂ) (v : HSpace n) :
    Res (fun u => r (B ![u,v])) := by
  let L := (r.comp (ContinuousAlternatingMap.apply ℝ _ ℂ ![v])).comp B.curryLeft
  have h : (fun u => r (B ![u,v])) = L := by
    funext u
    change _ = r (B (Fin.cons u ![v]))
    rfl
  rw [h]
  exact expands L

lemma res3 (C : HSpace n [⋀^Fin 3]→L[ℝ] ℂ) (v w : HSpace n) :
    Res (fun u => r (C ![u,v,w])) := by
  let L := (r.comp (ContinuousAlternatingMap.apply ℝ _ ℂ ![v,w])).comp C.curryLeft
  have h : (fun u => r (C ![u,v,w])) = L := by
    funext u
    change _ = r (C (Fin.cons u ![v,w]))
    rfl
  rw [h]
  exact expands L

lemma res2r (B : HSpace n [⋀^Fin 2]→L[ℝ] ℂ) (v : HSpace n) :
    Res (fun u => r (B ![v,u])) := by
  simp_rw [fun u => swap2 B u v,map_neg]
  exact (res2 r B v).minus

lemma res3m (C : HSpace n [⋀^Fin 3]→L[ℝ] ℂ) (v w : HSpace n) :
    Res (fun u => r (C ![v,u,w])) := by
  simp_rw [fun u => swap3 C u v w,map_neg]
  exact (res3 r C v w).minus

lemma res3r (C : HSpace n [⋀^Fin 3]→L[ℝ] ℂ) (v w : HSpace n) :
    Res (fun u => r (C ![v,w,u])) := by
  simp_rw [fun u => roll C u v w]
  exact res3 r C v w

end
end OrthFrame



open OMA.S_wp_hodge_conjecture Set Filter Function MeasureTheory LocalPotential
open scoped ContDiff Topology BigOperators Matrix
namespace OrthFrame
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
  {g : HChartSpace d → (Fin (n+1) → ℂ)} {t : HChartSpace d} {x : HSpace n}

variable {P J : HSpace n → HSpace n →L[ℝ] HSpace n}
  {B : AmbientForm (HSpace n) 2} {C : AmbientForm (HSpace n) 3}
  {u v w : HSpace n}

open OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1
open ContinuousAlternatingMap

def LiftClosed (X : Set (HSpace n)) (d : ℕ) {q : ℕ} (A : AmbientForm (HSpace n) q) :=
  ∀ (U : Set (HChartSpace d)) g, HolLiftInto X U g → ∀ t ∈ U,
    let x := plot g t
    let D := fderiv ℝ (plot g) t
    ∀ v : Fin (q+1) → HChartSpace d, extDeriv A x (fun i => D (v i)) = 0

def OnTangent (X : Set (HSpace n)) (d : ℕ) {q : ℕ} (A : AmbientForm (HSpace n) q) :=
  ∀ x ∈ X, ∀ v : Fin (q+1) → HSpace n,
    (∀ i, Tangent X d x (v i)) → extDeriv A x v = 0

lemma LiftClosed.on_tangent {q : ℕ} {A : AmbientForm (HSpace n) q}
    (c : LiftClosed X d A) (hx : SmoothProj n d X) (p : family X d P) :
    OnTangent X d A := by
  intro x mx v a
  have y := p.2 _ mx
  obtain ⟨U,g,h,t,ht,pt,_,_,r⟩ := y.2
  choose w e using fun i => r (v i)
  have b := c U g h t ht w
  have eq : (fun i => fderiv ℝ (plot g) t (w i)) = v :=
    funext fun i => (e i).symm.trans (y.holds hx (a i))
  rwa [pt,eq] at b

structure Harm (X : Set (HSpace n)) (d : ℕ) (P : HSpace n → HSpace n →L[ℝ] HSpace n)
    (B : AmbientForm (HSpace n) 2) : Prop where
  sm : ContDiff ℝ ∞ B
  hor : ∀ x ∈ X, ∀ u v, B x ![P x u,P x v] = B x ![u,v]
  cod : ∀ x ∈ X, ∀ v,
    ∑ i : Idx n, fderiv ℝ B x (P x (axis i)) ![P x (axis i),P x v] = 0
  cl : OnTangent X d B

structure ClosedThree (X : Set (HSpace n)) (d : ℕ) (P : HSpace n → HSpace n →L[ℝ] HSpace n)
    (C : AmbientForm (HSpace n) 3) : Prop where
  sm : ContDiff ℝ ∞ C
  hor : ∀ x ∈ X, ∀ u v w, C x ![P x u,P x v,P x w] = C x ![u,v,w]
  cl : OnTangent X d C

lemma idem (hx : SmoothProj n d X) (p : family X d P) (mx : x ∈ X) (y) :
    P x (P x y) = P x y := (p.2 _ mx).holds hx ((p.2 _ mx).inside y)

lemma first_zero (B : HSpace n [⋀^Fin 2]→L[ℝ] ℂ) (v) : B ![0,v] = 0 := by
  have e : ![(0:HSpace n),v] = update ![v,v] 0 0 := by funext i; fin_cases i <;> simp
  rw [e,map_update_zero]

lemma Harm.normal (a : Harm X d P B) (mx : x ∈ X) (v) (z : P x u = 0) :
    B x ![u,v] = 0 ∧ B x ![v,u] = 0 := by
  have h : B x ![u,v] = 0 := by rw [←a.hor x mx,z,first_zero]
  exact ⟨h,by rw [swap2,h,neg_zero]⟩

lemma Harm.cyclic (a : Harm X d P B) (mx : x ∈ X)
    (i : Tangent X d x u) (j : Tangent X d x v) (k : Tangent X d x w) :
    fderiv ℝ B x u ![v,w] + fderiv ℝ B x v ![w,u] + fderiv ℝ B x w ![u,v] = 0 := by
  rw [←three]
  apply a.cl x mx
  intro m
  fin_cases m
  · exact i
  · exact j
  · exact k

end
end OrthFrame



open OMA.S_wp_hodge_conjecture Set Filter Function MeasureTheory LocalPotential
open scoped ContDiff Topology BigOperators Matrix
namespace OrthFrame
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
  {g : HChartSpace d → (Fin (n+1) → ℂ)} {t : HChartSpace d} {x : HSpace n}

variable {P J : HSpace n → HSpace n →L[ℝ] HSpace n}
  {B : AmbientForm (HSpace n) 2} {C : AmbientForm (HSpace n) 3}
  {u v w : HSpace n}

open OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1
open ContinuousAlternatingMap

variable {q : ℕ} {A : AmbientForm (HSpace n) q}

def restrictForm (P : HSpace n → HSpace n →L[ℝ] HSpace n)
    (A : AmbientForm (HSpace n) q) (x : HSpace n) :=
  (A x).compContinuousLinearMap (P x)

lemma restricted_sm (p : ContDiff ℝ ∞ P) (s : ContDiff ℝ ∞ A) :
    ContDiff ℝ ∞ (restrictForm P A) := by
  apply from_evaluations
  intro v
  exact OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1.eval_smooth
    (v:=fun x i => P x (v i)) s (fun i => p.clm_apply contDiff_const)

lemma deriv_sm (s : ContDiff ℝ ∞ A) : ContDiff ℝ ∞ (extDeriv A) :=
  (ContinuousAlternatingMap.alternatizeUncurryFinCLM (n:=q) ℝ (HSpace n) ℂ).contDiff.comp
    (s.fderiv_right (by simp))

lemma same_ext (hx : SmoothProj n d X) (p : family X d P) (s : ContDiff ℝ ∞ A)
    (h : HolLiftInto X U g) (ht : t ∈ U) (v : Fin (q+1) → HChartSpace d) :
    let D := fderiv ℝ (plot g) t
    extDeriv (restrictForm P A) (plot g t) (fun i => D (v i)) =
      extDeriv A (plot g t) (fun i => D (v i)) := by
  intro D
  let back := fun B : AmbientForm (HSpace n) q => fun y =>
    (B (plot g y)).compContinuousLinearMap (fderiv ℝ (plot g) y)
  have ev : back (restrictForm P A) =ᶠ[𝓝 t] back A := by
    filter_upwards [h.1.mem_nhds ht] with y hy
    apply ContinuousAlternatingMap.ext
    intro f
    change A (plot g y) (fun i => P (plot g y) (fderiv ℝ (plot g) y (f i))) =
      A (plot g y) (fun i => fderiv ℝ (plot g) y (f i))
    congr 1
    funext i
    exact (p.2 _ (h.2.2 y hy).2).holds hx ⟨U,g,h,y,hy,rfl,f i,rfl⟩
  have e : extDeriv (back (restrictForm P A)) t = extDeriv (back A) t := by
    unfold extDeriv
    rw [ev.fderiv_eq]
  have a {B : AmbientForm (HSpace n) q} (b : ContDiff ℝ ∞ B) :
      extDeriv (back B) t = (extDeriv B (plot g t)).compContinuousLinearMap D :=
    extDeriv_pullback (b.differentiable (by simp) _) (plot_smooth h t ht) (by simp;decide)
  rw [a (restricted_sm p.1 s),a s] at e
  exact congrArg (fun F => F v) e

lemma closed_project (hx : SmoothProj n d X) (p : family X d P)
    (s : ContDiff ℝ ∞ A) :
    OnTangent X d (restrictForm P (extDeriv A)) := by
  apply LiftClosed.on_tangent _ hx p
  intro U g h t ht x D v
  refine (same_ext hx p (deriv_sm s) h ht v).trans ?_
  rw [extDeriv_extDeriv (contDiff_infty.mp s 2) (by simp),Pi.zero_apply]
  rfl

lemma restrict3 (C : AmbientForm (HSpace n) 3) (x u v w : HSpace n) :
    restrictForm P C x ![u,v,w] = C x ![P x u,P x v,P x w] := by
  rw [restrictForm,compContinuousLinearMap_apply]
  congr 1
  funext i
  fin_cases i <;> rfl

end
end OrthFrame




open OMA.S_wp_hodge_conjecture Set Filter Function MeasureTheory LocalPotential
open scoped ContDiff Topology BigOperators Matrix
namespace OrthFrame
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
  {g : HChartSpace d → (Fin (n+1) → ℂ)} {t : HChartSpace d} {x : HSpace n}

variable {P J : HSpace n → HSpace n →L[ℝ] HSpace n}
  {B : AmbientForm (HSpace n) 2} {C : AmbientForm (HSpace n) 3}
  {u v w : HSpace n}

open OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1
open ContinuousAlternatingMap

variable {r : ℂ →L[ℝ] ℝ}

lemma d_post {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℂ} {x : E} (s : DifferentiableAt ℝ g x) (v : E) (r : ℂ →L[ℝ] ℝ) :
    fderiv ℝ (fun y => r (g y)) x v = r (fderiv ℝ g x v) :=
  DFunLike.congr_fun (OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1.post_linear s.hasFDerivAt r).fderiv v

lemma d_calm {m : ℕ} {A : AmbientForm (HSpace n) m} (s : ContDiff ℝ ∞ A)
    (x v : HSpace n) (t : Fin m → HSpace n) (r : ℂ →L[ℝ] ℝ) :
    fderiv ℝ (fun y => r (A y t)) x v = r (fderiv ℝ A x v t) := by
  let L := r.comp (ContinuousAlternatingMap.apply ℝ _ ℂ t)
  exact DFunLike.congr_fun (OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1.post_linear
    (s.differentiable (by simp) x).hasFDerivAt L).fderiv v

lemma sm_calm {m : ℕ} {A : AmbientForm (HSpace n) m} (s : ContDiff ℝ ∞ A)
    (t : Fin m → HSpace n) (r : ℂ →L[ℝ] ℝ) :
    ContDiff ℝ ∞ (fun y => r (A y t)) :=
  r.contDiff.comp ((ContinuousAlternatingMap.apply ℝ _ ℂ t).contDiff.comp s)


end
end OrthFrame


open OMA.S_wp_hodge_conjecture Set Filter Function MeasureTheory LocalPotential
open scoped ContDiff Topology BigOperators Matrix
namespace OrthFrame
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
  {g : HChartSpace d → (Fin (n+1) → ℂ)} {t : HChartSpace d} {x : HSpace n}

variable {P J : HSpace n → HSpace n →L[ℝ] HSpace n}
  {B : AmbientForm (HSpace n) 2} {C : AmbientForm (HSpace n) 3}
  {u v w : HSpace n}

variable {μ : Measure (HSpace n)} [IsFiniteMeasure μ] {m : ℕ}

def Vanish (μ : Measure (HSpace n)) (f : HSpace n → ℝ) : Prop :=
  Integrable f μ ∧ (∫ x, f x ∂μ) = 0

lemma Vanish.sum {ι : Type} [Fintype ι] (f : ι → HSpace n → ℝ)
    (a : ∀ i, Vanish μ (f i)) : Vanish μ (fun x => ∑ i, f i x) := by
  have h (i : ι) (_ : i ∈ Finset.univ) := (a i).1
  refine ⟨integrable_finsetSum _ h,?_⟩
  rw [integral_finsetSum _ h]
  exact Finset.sum_eq_zero fun i _ => (a i).2


end
end OrthFrame

open OMA.S_wp_hodge_conjecture Set Filter Function MeasureTheory LocalPotential
open scoped ContDiff Topology BigOperators Matrix
namespace OrthFrame
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
  {g : HChartSpace d → (Fin (n+1) → ℂ)} {t : HChartSpace d} {x : HSpace n}

variable {P J : HSpace n → HSpace n →L[ℝ] HSpace n}
  {B : AmbientForm (HSpace n) 2} {C : AmbientForm (HSpace n) 3}
  {u v w : HSpace n}

lemma project_pairs {Q : HSpace n →L[ℝ] HSpace n} (p : At X d x Q)
    (f g : HSpace n → HSpace n → ℝ) (fl : ∀ v, Res fun u => f u v)
    (fr : ∀ u, Res (f u)) (gl : ∀ v, Res fun u => g u v)
    (gr : ∀ u, Res (g u)) (hl : ∀ u v, g (Q u) v = g u v) (hr : ∀ u v, g u (Q v) = g u v) :
    ∑ j : Idx n, ∑ k : Idx n, f (axis j) (axis k) * g (axis j) (axis k) =
      ∑ j : Idx n, ∑ k : Idx n, f (Q (axis j)) (Q (axis k)) * g (axis j) (axis k) := by
  trans ∑ j : Idx n, ∑ k : Idx n, f (axis j) (Q (axis k)) * g (axis j) (axis k)
  · exact Finset.sum_congr rfl fun _ _ => transfer p (fr _) (gr _) (hr _)
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => transfer p (fl _) (gl _) (fun u => hl u _)


end
end OrthFrame


open OMA.S_wp_hodge_conjecture Set Filter Function MeasureTheory LocalPotential
open scoped ContDiff Topology BigOperators Matrix
namespace OrthFrame
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
  {g : HChartSpace d → (Fin (n+1) → ℂ)} {t : HChartSpace d} {x : HSpace n}

variable {P J : HSpace n → HSpace n →L[ℝ] HSpace n}
  {B : AmbientForm (HSpace n) 2} {C : AmbientForm (HSpace n) 3}
  {u v w : HSpace n}

lemma rotate_three {ι : Type} [Fintype ι] (f : ι → ι → ι → ℝ) :
    ∑ i, ∑ j, ∑ k, f j k i = ∑ i, ∑ j, ∑ k, f i j k := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm


end
end OrthFrame


open OMA.S_wp_hodge_conjecture Set Filter Function MeasureTheory LocalPotential
open scoped ContDiff Topology BigOperators Matrix
namespace OrthFrame
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
  {g : HChartSpace d → (Fin (n+1) → ℂ)} {t : HChartSpace d} {x : HSpace n}

variable {P J : HSpace n → HSpace n →L[ℝ] HSpace n}
  {B : AmbientForm (HSpace n) 2} {C : AmbientForm (HSpace n) 3}
  {u v w : HSpace n}

lemma zero_pointwise {μ : Measure (HSpace n)} [IsFiniteMeasure μ] (h : WeakGraph.Full μ X)
    {f : HSpace n → ℝ} (c : Continuous f) (p : 0 ≤ f) (e : Vanish μ f) (mx : x ∈ X) :
    f x = 0 := by
  have b : μ {y | f y ≠ 0} = 0 :=
    ae_iff.mp ((integral_eq_zero_iff_of_nonneg p e.1).mp e.2)
  by_contra m
  exact (h.positive (isOpen_ne_fun c (continuous_const (y:=(0:ℝ)))) ⟨x,mx,m⟩).ne'
    ((measureReal_eq_zero_iff).mpr b)

lemma Res.kill {f : HSpace n → ℝ} (a : Res f) (b : ∀ i, f (axis i) = 0) (v : HSpace n) :
    f v = 0 := by
  rw [←a v]
  simp only [b,mul_zero,Finset.sum_const_zero]


end
end OrthFrame


open OMA.S_wp_hodge_conjecture Set Filter Function MeasureTheory LocalPotential
open scoped ContDiff Topology BigOperators Matrix
namespace OrthFrame
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
  {g : HChartSpace d → (Fin (n+1) → ℂ)} {t : HChartSpace d} {x : HSpace n}

variable {P J : HSpace n → HSpace n →L[ℝ] HSpace n}
  {B : AmbientForm (HSpace n) 2} {C : AmbientForm (HSpace n) 3}
  {u v w : HSpace n}

open ContinuousAlternatingMap
variable {q : ℕ} {A : AmbientForm (HSpace n) (q+1)} {F : AmbientForm (HSpace n) 1}

def contract (P : HSpace n → HSpace n →L[ℝ] HSpace n)
    (A : AmbientForm (HSpace n) (q+1)) : AmbientForm (HSpace n) q :=
  fun y => ∑ i : Idx n, (fderiv ℝ A y (P y (axis i))).curryLeft (P y (axis i))

def co (P : HSpace n → HSpace n →L[ℝ] HSpace n)
    (A : AmbientForm (HSpace n) (q+1)) : AmbientForm (HSpace n) q :=
  restrictForm P (contract P A)

lemma contract_sm (p : ContDiff ℝ ∞ P) (s : ContDiff ℝ ∞ A) :
    ContDiff ℝ ∞ (contract P A) := by
  apply ContDiff.sum
  intro i _
  let l := (curryLeftLI (𝕜:=ℝ) (E:=HSpace n) (F:=ℂ) (n:=q)).toContinuousLinearMap
  have d : ContDiff ℝ ∞ (fun y => P y (axis i)) := p.clm_apply contDiff_const
  exact (l.contDiff.comp ((s.fderiv_right (by simp)).clm_apply d)).clm_apply d

lemma co_sm (p : ContDiff ℝ ∞ P) (s : ContDiff ℝ ∞ A) :
    ContDiff ℝ ∞ (co P A) := restricted_sm p (contract_sm p s)

lemma co_eq (P : HSpace n → HSpace n →L[ℝ] HSpace n)
    (A : AmbientForm (HSpace n) (q+1)) (x : HSpace n) (t : Fin q → HSpace n) :
    co P A x t = ∑ i : Idx n, fderiv ℝ A x (P x (axis i))
      (Matrix.vecCons (P x (axis i)) (P x ∘ t)) := by
  rw [co,restrictForm,compContinuousLinearMap_apply,contract,ContinuousAlternatingMap.sum_apply]
  rfl

lemma co_two (P : HSpace n → HSpace n →L[ℝ] HSpace n)
    (B : AmbientForm (HSpace n) 2) (x v : HSpace n) :
    co P B x ![v] = ∑ i : Idx n,
      fderiv ℝ B x (P x (axis i)) ![P x (axis i),P x v] := by
  rw [co_eq,show P x ∘ ![v] = ![P x v] from by funext i; fin_cases i; rfl]

lemma co_three (P : HSpace n → HSpace n →L[ℝ] HSpace n)
    (C : AmbientForm (HSpace n) 3) (x v w : HSpace n) :
    co P C x ![v,w] = ∑ i : Idx n,
      fderiv ℝ C x (P x (axis i)) ![P x (axis i),P x v,P x w] := by
  rw [co_eq,show P x ∘ ![v,w] = ![P x v,P x w] from by funext i; fin_cases i <;> rfl]

lemma restrict2 (B : AmbientForm (HSpace n) 2) (x u v : HSpace n) :
    restrictForm P B x ![u,v] = B x ![P x u,P x v] := by
  rw [restrictForm,compContinuousLinearMap_apply]
  congr 1
  funext i; fin_cases i <;> rfl

lemma co_one_hor (hx : SmoothProj n d X) (p : family X d P) (mx : x ∈ X)
    (B : AmbientForm (HSpace n) 2) (v) :
    co P B x ![P x v] = co P B x ![v] := by rw [co_two,co_two,idem hx p mx]

lemma co_two_hor (hx : SmoothProj n d X) (p : family X d P) (mx : x ∈ X)
    (C : AmbientForm (HSpace n) 3) (u v) :
    co P C x ![P x u,P x v] = co P C x ![u,v] := by rw [co_three,co_three,idem hx p mx,idem hx p mx]

end
end OrthFrame



open OMA.S_wp_hodge_conjecture Set Filter Function MeasureTheory LocalPotential
open scoped ContDiff Topology BigOperators Matrix
namespace OrthFrame
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
  {g : HChartSpace d → (Fin (n+1) → ℂ)} {t : HChartSpace d} {x : HSpace n}

variable {P J : HSpace n → HSpace n →L[ℝ] HSpace n}
  {B : AmbientForm (HSpace n) 2} {C : AmbientForm (HSpace n) 3}
  {u v w : HSpace n}

open ContinuousAlternatingMap
variable {q : ℕ} {F : AmbientForm (HSpace n) 1}
  {μ : Measure (HSpace n)} {m : ℕ}

def Hor (X : Set (HSpace n)) (P : HSpace n → HSpace n →L[ℝ] HSpace n)
    (A : AmbientForm (HSpace n) q) : Prop :=
  ∀ x ∈ X, ∀ t, A x (P x ∘ t) = A x t

lemma restrict_hor (hx : SmoothProj n d X) (p : family X d P)
    (A : AmbientForm (HSpace n) q) : Hor X P (restrictForm P A) := by
  intro y my t
  simp only [restrictForm,compContinuousLinearMap_apply]
  congr 1
  exact funext fun i => idem hx p my (t i)

lemma co_hor (hx : SmoothProj n d X) (p : family X d P)
    (A : AmbientForm (HSpace n) (q+1)) : Hor X P (co P A) :=
  restrict_hor hx p _

lemma hor2 {B : AmbientForm (HSpace n) 2}
    (h : ∀ x ∈ X, ∀ v w, B x ![P x v,P x w] = B x ![v,w]) : Hor X P B := by
  intro y my t
  have b : t = ![t 0,t 1] := by funext i; fin_cases i <;> rfl
  rw [b]
  exact (restrict2 (P:=P) B y _ _).trans (h y my _ _)

lemma hor3 {C : AmbientForm (HSpace n) 3}
    (h : ∀ x ∈ X, ∀ u v w, C x ![P x u,P x v,P x w] = C x ![u,v,w]) : Hor X P C := by
  intro y my t
  have b : t = ![t 0,t 1,t 2] := by funext i; fin_cases i <;> rfl
  rw [b]
  exact (restrict3 (P:=P) C y _ _ _).trans (h y my _ _ _)

lemma Hor.one (h : Hor X P F) (mx : x ∈ X) (w) : F x ![P x w] = F x ![w] := by
  have a := h x mx ![w]
  rwa [show P x ∘ ![w] = ![P x w] from by funext i; fin_cases i; rfl] at a

lemma Hor.two (h : Hor X P B) (mx : x ∈ X) (v w) :
    B x ![P x v,P x w] = B x ![v,w] := (restrict2 B x _ _).symm.trans (h x mx _)

lemma Hor.three (h : Hor X P C) (mx : x ∈ X) (u v w) :
    C x ![P x u,P x v,P x w] = C x ![u,v,w] := (restrict3 C x _ _ _).symm.trans (h x mx _)

lemma Hor.left (h : Hor X P B) (hx : SmoothProj n d X) (p : family X d P)
    (mx : x ∈ X) (v w) : B x ![P x v,w] = B x ![v,w] := by
  rw [←h.two mx (P x v),idem hx p mx,h.two mx]

lemma Hor.right (h : Hor X P B) (hx : SmoothProj n d X) (p : family X d P)
    (mx : x ∈ X) (v w) : B x ![v,P x w] = B x ![v,w] := by
  rw [←h.two mx v (P x w),idem hx p mx,h.two mx]

lemma Hor.head {A : AmbientForm (HSpace n) (q+1)} (h : Hor X P A)
    (hx : SmoothProj n d X) (p : family X d P) (mx : x ∈ X) (v) (t : Fin q → HSpace n) :
    A x (Matrix.vecCons (P x v) t) = A x (Matrix.vecCons v t) := by
  rw [←h _ mx,←h x mx (Matrix.vecCons v t)]
  congr 1
  funext i
  cases i using Fin.cases with
  | zero => exact idem hx p mx v
  | succ i => rfl

lemma res_head (r : ℂ →L[ℝ] ℝ) (A : HSpace n [⋀^Fin (q+1)]→L[ℝ] ℂ)
    (t : Fin q → HSpace n) : Res (fun u => r (A (Matrix.vecCons u t))) :=
  expands (r.comp ((ContinuousAlternatingMap.apply ℝ _ ℂ t).comp A.curryLeft))

lemma res_d (r : ℂ →L[ℝ] ℝ) (A : AmbientForm (HSpace n) q)
    (x : HSpace n) (t : Fin q → HSpace n) :
    Res (fun u => r (fderiv ℝ A x u t)) :=
  expands (r.comp ((ContinuousAlternatingMap.apply ℝ _ ℂ t).comp (fderiv ℝ A x)))

end
end OrthFrame



open OMA.S_wp_hodge_conjecture Set Filter Function MeasureTheory LocalPotential
open scoped ContDiff Topology BigOperators Matrix
namespace OrthFrame
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
  {g : HChartSpace d → (Fin (n+1) → ℂ)} {t : HChartSpace d} {x : HSpace n}

variable {P J : HSpace n → HSpace n →L[ℝ] HSpace n}
  {B : AmbientForm (HSpace n) 2} {C : AmbientForm (HSpace n) 3}
  {u v w : HSpace n}

open ContinuousAlternatingMap
variable {q : ℕ} {F : AmbientForm (HSpace n) 1}
  {μ : Measure (HSpace n)} {m : ℕ}

lemma Vanish.congr {f g : HSpace n → ℝ} (h : Vanish μ f) (e : f =ᵐ[μ] g) :
    Vanish μ g := ⟨h.1.congr e,(integral_congr_ae e).symm.trans h.2⟩

lemma Vanish.plus {f g : HSpace n → ℝ} (h : Vanish μ f) (k : Vanish μ g) :
    Vanish μ (fun x => f x + g x) :=
  ⟨h.1.add k.1,by rw [integral_add h.1 k.1,h.2,k.2,add_zero]⟩

lemma Vanish.scale {f : HSpace n → ℝ} (h : Vanish μ f) (c : ℝ) :
    Vanish μ (fun x => c * f x) :=
  ⟨h.1.const_mul _,by rw [integral_const_mul,h.2,mul_zero]⟩

variable {A : AmbientForm (HSpace n) (q+1)} {G : AmbientForm (HSpace n) q}
  (r : ℂ →L[ℝ] ℝ) (hx : SmoothProj n d X) (p : family X d P)

include hx p in
lemma contract_fixed (mx : x ∈ X) (A : AmbientForm (HSpace n) (q+1))
    (t : Fin q → HSpace n) :
    (∑ i : Idx n, r (fderiv ℝ A x (P x (axis i)) (Matrix.vecCons (axis i) t))) =
      r (contract P A x t) := by
  let U (a b : HSpace n) := r (fderiv ℝ A x (P x a) (Matrix.vecCons b t))
  have l (v) : Res (fun u => U u v) := (res_d r A x _).comp (P x)
  have h (u) : Res (U u) := res_head r _ _
  have e := (pass (p.2 _ mx) l h).symm
  simp only [U,idem hx p mx] at e
  rw [e,contract,ContinuousAlternatingMap.sum_apply,_root_.map_sum] <;> rfl


end
end OrthFrame

open OMA.S_wp_hodge_conjecture Set Filter Function MeasureTheory LocalPotential
open scoped ContDiff Topology BigOperators Matrix
namespace OrthFrame
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
  {g : HChartSpace d → (Fin (n+1) → ℂ)} {t : HChartSpace d} {x : HSpace n}

variable {P J : HSpace n → HSpace n →L[ℝ] HSpace n}
  {B : AmbientForm (HSpace n) 2} {C : AmbientForm (HSpace n) 3}
  {u v w : HSpace n}

open ContinuousAlternatingMap
variable {q : ℕ} {F : AmbientForm (HSpace n) 1}
  {μ : Measure (HSpace n)} {m : ℕ}

def pair₁ (r : ℂ →L[ℝ] ℝ) (A B : AmbientForm (HSpace n) 1) (x : HSpace n) : ℝ :=
  ∑ i : Idx n, r (A x ![axis i]) * r (B x ![axis i])

def pair₂ (r : ℂ →L[ℝ] ℝ) (A B : AmbientForm (HSpace n) 2) (x : HSpace n) : ℝ :=
  ∑ j : Idx n, ∑ k : Idx n, r (A x ![axis j,axis k]) * r (B x ![axis j,axis k])

def pair₃ (r : ℂ →L[ℝ] ℝ) (A B : AmbientForm (HSpace n) 3) (x : HSpace n) : ℝ :=
  ∑ i : Idx n, ∑ j : Idx n, ∑ k : Idx n,
    r (A x ![axis i,axis j,axis k]) * r (B x ![axis i,axis j,axis k])

variable (r : ℂ →L[ℝ] ℝ) (hx : SmoothProj n d X) (p : family X d P) (mx : x ∈ X)

lemma res1 (A : HSpace n [⋀^Fin 1]→L[ℝ] ℂ) : Res (fun v => r (A ![v])) :=
  res_head r A ![]

include hx p mx in
lemma pair₁_project (A : AmbientForm (HSpace n) 1) (h : Hor X P F) :
    pair₁ r A F x = pair₁ r (restrictForm P A) F x := by
  unfold pair₁
  rw [transfer (p.2 _ mx) (res1 r (A x)) (res1 r (F x)) (fun v => congrArg r (h.one mx v))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [restrictForm,compContinuousLinearMap_apply,show P x ∘ ![axis i] = ![P x (axis i)]
    from by funext j; fin_cases j; rfl]

include hx p mx in
lemma pair₂_project (A : AmbientForm (HSpace n) 2) (h : Hor X P B) :
    pair₂ r A B x = pair₂ r (restrictForm P A) B x := by
  simp only [pair₂,restrict2]
  exact project_pairs (p.2 _ mx) (fun u v => r (A x ![u,v])) (fun u v => r (B x ![u,v]))
    (res2 r (A x)) (res2r r (A x)) (res2 r (B x)) (res2r r (B x))
    (fun u v => congrArg r (h.left hx p mx u v)) (fun u v => congrArg r (h.right hx p mx u v))

include hx p mx in
lemma pair₃_project (A : AmbientForm (HSpace n) 3) (h : Hor X P C) :
    pair₃ r A C x = pair₃ r (restrictForm P A) C x := by
  simp only [pair₃,restrict3]
  have e (u v w) : C x ![u,P x v,w] = C x ![u,v,w] := by
    rw [←h.three mx u (P x v),idem hx p mx,h.three mx]
  have f (u v w) : C x ![u,v,P x w] = C x ![u,v,w] := by
    rw [←h.three mx u v (P x w),idem hx p mx,h.three mx]
  trans ∑ i : Idx n, ∑ j : Idx n, ∑ k : Idx n,
    r (A x ![axis i,P x (axis j),P x (axis k)]) * r (C x ![axis i,axis j,axis k])
  · refine Finset.sum_congr rfl fun i _ => ?_
    exact project_pairs (p.2 _ mx) (fun v w => r (A x ![axis i,v,w]))
      (fun v w => r (C x ![axis i,v,w]))
      (res3m r (A x) _) (res3r r (A x) _) (res3m r (C x) _) (res3r r (C x) _)
      (fun u v => congrArg r (e _ u v)) (fun u v => congrArg r (f _ u v))
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ =>
    transfer (p.2 _ mx) (res3 r (A x) _ _) (res3 r (C x) _ _)
      (fun v => congrArg r (h.head hx p mx v ![axis j,axis k]))

end
end OrthFrame



open OMA.S_wp_hodge_conjecture Set Filter Function MeasureTheory LocalPotential
open scoped ContDiff Topology BigOperators Matrix
namespace OrthFrame
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
  {g : HChartSpace d → (Fin (n+1) → ℂ)} {t : HChartSpace d} {x : HSpace n}

variable {P J : HSpace n → HSpace n →L[ℝ] HSpace n}
  {B : AmbientForm (HSpace n) 2} {C : AmbientForm (HSpace n) 3}
  {u v w : HSpace n}

open ContinuousAlternatingMap
variable {q : ℕ} {F : AmbientForm (HSpace n) 1}
  {μ : Measure (HSpace n)} {m : ℕ}

def high (P : HSpace n → HSpace n →L[ℝ] HSpace n) (A : AmbientForm (HSpace n) 2) :=
  restrictForm P (extDeriv A)

def hodge (P : HSpace n → HSpace n →L[ℝ] HSpace n) (A : AmbientForm (HSpace n) 2) :=
  restrictForm P (extDeriv (co P A)) + co P (high P A)

lemma high_sm {A : AmbientForm (HSpace n) 2} (p : ContDiff ℝ ∞ P) (s : ContDiff ℝ ∞ A) :
    ContDiff ℝ ∞ (high P A) := restricted_sm p (deriv_sm s)

lemma hodge_sm {A : AmbientForm (HSpace n) 2} (p : ContDiff ℝ ∞ P) (s : ContDiff ℝ ∞ A) :
    ContDiff ℝ ∞ (hodge P A) :=
  (restricted_sm p (deriv_sm (co_sm p s))).add (co_sm p (high_sm p s))

lemma hodge_hor (hx : SmoothProj n d X) (p : family X d P)
    (A : AmbientForm (HSpace n) 2) : Hor X P (hodge P A) := by
  intro y my t
  unfold hodge
  simp only [Pi.add_apply,ContinuousAlternatingMap.add_apply,restrict_hor hx p _ y my,co_hor hx p _ y my]

lemma hor_from_eq {A : AmbientForm (HSpace n) q}
    (a : ∀ x ∈ X, (A x).compContinuousLinearMap (P x) = A x) : Hor X P A :=
  fun x mx t => congrArg (fun M => M t) (a x mx)

lemma hor_to_eq {A : AmbientForm (HSpace n) q} (a : Hor X P A) (x) (mx : x ∈ X) :
    (A x).compContinuousLinearMap (P x) = A x := ContinuousAlternatingMap.ext (a x mx)

def bil (A B : AmbientForm (HSpace n) 2) (x : HSpace n) : ℝ :=
  ∑ i : Idx n, ∑ j : Idx n, (A x ![axis i,axis j] * star (B x ![axis i,axis j])).re

variable (r : ℂ →L[ℝ] ℝ) (A D : AmbientForm (HSpace n) 2) (x : HSpace n)

lemma bil_pair : bil A D x = pair₂ Complex.reCLM A D x + pair₂ Complex.imCLM A D x := by
  simp only [bil,pair₂,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
    simp [Complex.star_def,Complex.mul_re,sub_eq_add_neg]


end
end OrthFrame

open OMA.S_wp_hodge_conjecture Set Filter Function MeasureTheory LocalPotential
open scoped ContDiff Topology BigOperators Matrix
namespace OrthFrame
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
  {g : HChartSpace d → (Fin (n+1) → ℂ)} {t : HChartSpace d} {x : HSpace n}

variable {P J : HSpace n → HSpace n →L[ℝ] HSpace n}
  {B : AmbientForm (HSpace n) 2} {C : AmbientForm (HSpace n) 3}
  {u v w : HSpace n}

open ContinuousAlternatingMap
variable {q : ℕ} {F : AmbientForm (HSpace n) 1}
  {μ : Measure (HSpace n)} {m : ℕ}

open scoped InnerProductSpace

lemma all_slots {v : HSpace n [⋀^Fin 2]→L[ℝ] ℂ}
    (e : ∀ i j, v ![axis i,axis j] = 0) : v = 0 := by
  have z (r : ℂ →L[ℝ] ℝ) (u w) : r (v ![u,w]) = 0 := by
    apply (res2 r v w).kill
    intro i
    apply (res2r r v (axis i)).kill
    intro j
    rw [e,_root_.map_zero]
  apply ContinuousAlternatingMap.ext
  intro t
  rw [show t = ![t 0,t 1] from by funext j; fin_cases j <;> rfl]
  exact Complex.ext (z Complex.reCLM _ _) (z Complex.imCLM _ _)

lemma restrict_affine (P : HSpace n → HSpace n →L[ℝ] HSpace n)
    (A D : AmbientForm (HSpace n) q) (c : ℝ) :
    restrictForm P (A + c • D) = restrictForm P A + c • restrictForm P D := by
  funext x
  apply ContinuousAlternatingMap.ext
  intro v
  rfl


end
end OrthFrame

end

section

open MeasureTheory Set Function Filter
open scoped ContDiff Topology BigOperators ENNReal
namespace ScalarMoments
noncomputable section
variable {m : ℕ}

abbrev Domain (m : ℕ) := Fin m → ℝ
abbrev Probe (E : Type) := (E → ℝ) →ₗ[ℝ] ℝ
variable {K : Set (Domain m)} {f : Domain m → ℝ} {r : ℝ}


end
end ScalarMoments

open MeasureTheory Set Function Filter
open scoped ContDiff Topology BigOperators ENNReal
namespace ScalarMoments
noncomputable section
variable {m : ℕ}
variable {K : Set (Domain m)} {f : Domain m → ℝ} {r : ℝ}
variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Fintype I] {e : I → E} {g : Domain m → E} {w : Domain m → ℝ} {P : E → E →L[ℝ] E}
  {X V : Set E} {U : Set (Domain m)} {u : E → ℝ}
variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  {inv : E → Domain m}

structure Chart (μ : Measure E) (X : Set E) (P : E → E →L[ℝ] E) (m : ℕ) where
  U : Set (Domain m)
  V : Set E
  g : Domain m → E
  r : E → Domain m
  w : Domain m → ℝ
  op : IsOpen U
  ov : IsOpen V
  z : 0 ∈ U
  dg : ContDiff ℝ ∞ g
  dr : ContDiff ℝ ∞ r
  dw : ContDiff ℝ ∞ w
  pos : ∀ y ∈ U, 0 < w y
  inside : ∀ y ∈ U, g y ∈ X ∩ V
  left : ∀ y ∈ U, r (g y) = y
  fix : ∀ y ∈ U, ∀ v, P (g y) (fderiv ℝ g y v) = fderiv ℝ g y v
  right : ∀ x ∈ X ∩ V, r x ∈ U ∧ g (r x) = x
  vol : μ.restrict V = ((volume.restrict U).withDensity
    (fun y => ENNReal.ofReal (w y))).map g

namespace Chart
variable (C : Chart μ X P m)

def window (C : Chart μ X P m) (K : Set (Domain m)) := C.V ∩ C.r ⁻¹' K

lemma window_meas (a : MeasurableSet K) : MeasurableSet (C.window K) :=
  C.ov.measurableSet.inter (C.dr.continuous.measurable a)

lemma change (a : MeasurableSet K) (s : K ⊆ C.U) (hu : Integrable u μ) :
    (∫ x in C.window K, u x ∂μ) = ∫ y in K, C.w y * u (C.g y) := by
  let T := C.window K
  have ht : MeasurableSet T := C.window_meas a
  have mp := C.dg.continuous.measurable
  have eq : C.g ⁻¹' T ∩ C.U = K := by
    ext y
    constructor
    · rintro ⟨⟨_,hy⟩,h⟩
      exact C.left y h ▸ (show C.r (C.g y) ∈ K from hy)
    · intro hy
      exact ⟨⟨(C.inside y (s hy)).2,show C.r (C.g y) ∈ K by rw [C.left y (s hy)]; exact hy⟩,s hy⟩
  have map := congrArg (fun ν : Measure E => ν.restrict T) C.vol
  rw [Measure.restrict_restrict ht,inter_eq_self_of_subset_left (show T ⊆ C.V from inter_subset_left),
    Measure.restrict_map mp ht,restrict_withDensity (mp ht),Measure.restrict_restrict (mp ht),eq] at map
  have mf : Integrable u (μ.restrict T) := hu.integrableOn
  change (∫ x in T, u x ∂μ) = _
  rw [map] at mf ⊢
  rw [integral_map C.dg.continuous.aemeasurable mf.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (C.dw.continuous.measurable.ennreal_ofReal)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun a (fun y hy => ?_)
  rw [ENNReal.toReal_ofReal (C.pos y (s hy)).le,smul_eq_mul]

end Chart

lemma int_of_compact [IsFiniteMeasure μ] (cp : IsCompact X) (car : ∀ᵐ x ∂μ, x ∈ X)
    (d : Continuous u) : Integrable u μ := by
  obtain ⟨C,b⟩ := cp.exists_bound_of_continuousOn d.continuousOn
  exact (MemLp.of_bound (p:=2) d.aestronglyMeasurable C (car.mono b)).integrable (by norm_num)

end
end ScalarMoments



open MeasureTheory Set Function Filter
open scoped ContDiff Topology BigOperators ENNReal
namespace JetEstimate
noncomputable section
variable {V E I J : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I] [Fintype J]
variable {X : Set E} {P : E → E →L[ℝ] E} {f g : E → V} {e : I → E}
  {T : (E → V) → (E → V)} {b : J → V →L[ℝ] ℝ}

def pairing (b : J → V →L[ℝ] ℝ) (u v : V) := ∑ j, b j u * b j v
def size (b : J → V →L[ℝ] ℝ) (u : V) := pairing b u u

def Total (b : J → V →L[ℝ] ℝ) : Prop := ∀ v, (∀ j, b j v = 0) → v = 0

lemma Total.fd (h : Total b) : FiniteDimensional ℝ V := by
  let A := LinearMap.pi (fun j => (b j).toLinearMap)
  refine FiniteDimensional.of_injective A (LinearMap.ker_eq_bot.mp ?_)
  exact LinearMap.ker_eq_bot'.mpr (fun v hv => h v (fun j => congrFun hv j))

lemma size_eq (b : J → V →L[ℝ] ℝ) (v : V) : size b v = ∑ j, (b j v)^2 := by
  simp only [size,pairing,sq]

lemma nn (b : J → V →L[ℝ] ℝ) (v) : 0 ≤ size b v :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

lemma Total.zero (h : Total b) (v : V) (z : size b v = 0) : v = 0 := by
  rw [size_eq] at z
  exact h v (fun j => sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp z j (Finset.mem_univ _)))

lemma size_smul (b : J → V →L[ℝ] ℝ) (c : ℝ) (v) : size b (c • v) = c^2 * size b v := by
  simp only [size_eq,map_smul,smul_eq_mul,mul_pow,Finset.mul_sum]

lemma cont_pair (b : J → V →L[ℝ] ℝ) {Z : Type} [TopologicalSpace Z] {f g : Z → V}
    (df : Continuous f) (dg : Continuous g) : Continuous fun x => pairing b (f x) (g x) :=
  continuous_finsetSum _ fun j _ => ((b j).continuous.comp df).mul ((b j).continuous.comp dg)

lemma cont_size (b : J → V →L[ℝ] ℝ) {Z : Type} [TopologicalSpace Z] {f : Z → V}
    (df : Continuous f) : Continuous fun x => size b (f x) := cont_pair b df df

lemma young (b : J → V →L[ℝ] ℝ) (u v : V) (c : ℝ) :
    2 * c * pairing b u v ≤ size b u + c^2 * size b v := by
  unfold size pairing
  rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by nlinarith only [sq_nonneg (b i u - c * b i v)]

lemma subtract (b : J → V →L[ℝ] ℝ) (u v w : V) :
    pairing b (u-v) w = pairing b u w - pairing b v w := by
  simp only [pairing,map_sub,sub_mul,Finset.sum_sub_distrib]

def D (P : E → E →L[ℝ] E) (f : E → V) (v : E) (x : E) := fderiv ℝ f x (P x v)
def lap (e : I → E) (P : E → E →L[ℝ] E) (f : E → V) (x : E) :=
  ∑ i, D P (D P f (e i)) (e i) x

def grad (b : J → V →L[ℝ] ℝ) (e : I → E) (P : E → E →L[ℝ] E)
    (f : E → V) (x : E) := ∑ i, size b (D P f (e i) x)

lemma d_smooth (p : ContDiff ℝ ∞ P) (a : ContDiff ℝ ∞ f) (v) : ContDiff ℝ ∞ (D P f v) :=
  (a.fderiv_right (by simp)).clm_apply (p.clm_apply contDiff_const)

lemma lap_smooth (e : I → E) (p : ContDiff ℝ ∞ P) (a : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (lap e P f) := ContDiff.sum fun i _ => d_smooth p (d_smooth p a _) _

lemma grad_cont (b : J → V →L[ℝ] ℝ) (e : I → E) (p : ContDiff ℝ ∞ P)
    (a : ContDiff ℝ ∞ f) : Continuous (grad b e P f) :=
  continuous_finsetSum _ fun _ _ => cont_size b (d_smooth p a _).continuous

end
end JetEstimate



open MeasureTheory Set Function Filter
open scoped ContDiff Topology BigOperators ENNReal
namespace JetEstimate
noncomputable section
variable {V E I J : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I] [Fintype J]
variable {X : Set E} {P : E → E →L[ℝ] E} {f g : E → V} {e : I → E}
  {T : (E → V) → (E → V)} {b : J → V →L[ℝ] ℝ}

def SmoothLinear (T : (E → V) → (E → V)) : Prop :=
  ∀ f g, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g → ∀ c : ℝ, T (f+c • g) = T f + c • T g

lemma SmoothLinear.zero (lin : SmoothLinear T) : T 0 = 0 := by
  have e := lin 0 0 contDiff_const contDiff_const 1
  simpa using e.symm

lemma SmoothLinear.smul (lin : SmoothLinear T) (a : ContDiff ℝ ∞ f) (c : ℝ) :
    T (c • f) = c • T f := by simpa [lin.zero] using lin 0 _ contDiff_const a c

lemma SmoothLinear.sub (lin : SmoothLinear T) (a : ContDiff ℝ ∞ f) (d : ContDiff ℝ ∞ g) :
    T (f-g) = T f - T g := by simpa [sub_eq_add_neg] using lin _ _ a d (-1)

lemma d_lin (P : E → E →L[ℝ] E) (v : E) (f g : E → V)
    (a : ContDiff ℝ ∞ f) (d : ContDiff ℝ ∞ g) (c : ℝ) :
    D P (f + c • g) v = D P f v + c • D P g v := by
  funext x
  unfold D
  rw [fderiv_add (a.differentiable (by simp) _) ((d.differentiable (by simp) _).const_smul c),
    fderiv_const_smul (d.differentiable (by simp) _)]
  rfl


end
end JetEstimate

end

section

open Set Filter Function MeasureTheory TestFunctionClass
open scoped ContDiff Topology Distributions InnerProductSpace BigOperators
namespace LocalResolvent
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] 
  {ι : Type} [Fintype ι]

abbrev T (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  𝓓((⊤ : TopologicalSpace.Opens E), ℝ)

def D (v : E) : T E →ₗ[ℝ] T E :=
  (TestFunction.lineDerivCLM ℝ v : T E →L[ℝ] T E).toLinearMap

lemma D_apply (v : E) (f : T E) (x : E) : D v f x = fderiv ℝ f x v := by
  change (TestFunction.fderivCLM ℝ ⊤ ⊤ f) x v = _
  rw [TestFunction.fderivCLM_apply_of_le _ le_top]

lemma smooth (f : T E) : ContDiff ℝ ∞ f := f.contDiff

lemma diff (f : T E) : Differentiable ℝ f := (smooth f).differentiable (by simp)

lemma DD_apply (u v : E) (f : T E) (x : E) :
    D u (D v f) x = fderiv ℝ (fderiv ℝ f) x u v := by
  rw [D_apply, show ⇑(D v f) = fun y => fderiv ℝ f y v from funext (D_apply _ _)]
  have h : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((smooth f).fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  rw [fderiv_clm_apply h (differentiableAt_const v)]
  simp

lemma commute (u v : E) (f : T E) : D u (D v f) = D v (D u f) := by
  apply TestFunction.ext
  intro x
  rw [DD_apply,DD_apply]
  exact (smooth f).contDiffAt.isSymmSndFDerivAt (by simp; decide) u v

def Q (e : ι → E) : T E →ₗ[ℝ] T E :=
  LinearMap.id - ∑ i, (D (e i)).comp (D (e i))

lemma Q_apply (e : ι → E) (f : T E) :
    Q e f = f - ∑ i, D (e i) (D (e i) f) := by
  simp [Q, LinearMap.sum_apply]

lemma Q_commute (e : ι → E) (v : E) (f : T E) : Q e (D v f) = D v (Q e f) := by
  rw [Q_apply,Q_apply,map_sub,map_sum]
  exact congrArg (f := fun z => D v f - z) (Finset.sum_congr rfl (fun i _ => by
    rw [commute (e i) v,commute (e i) v]))
variable [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

lemma test_mem (f : T E) : MemLp f 2 (volume : Measure E) :=
  (smooth f).continuous.memLp_of_hasCompactSupport f.hasCompactSupport

def embed : T E →ₗ[ℝ] Lp ℝ 2 (volume : Measure E) where
  toFun f := (test_mem f).toLp f
  map_add' f g := (test_mem f).toLp_add (test_mem g)
  map_smul' c f := (test_mem f).toLp_const_smul c

lemma inner_test (f g : T E) :
    ⟪embed f,embed g⟫_ℝ = ∫ x, f x * g x := by
  rw [L2.inner_def]
  apply integral_congr_ae
  have hf : ⇑(embed f) =ᵐ[volume] f := (test_mem f).coeFn_toLp
  have hg : ⇑(embed g) =ᵐ[volume] g := (test_mem g).coeFn_toLp
  filter_upwards [hf,hg] with x hx hy
  rw [hx,hy,Real.inner_apply,mul_comm]

lemma prod_int (f g : T E) : Integrable (fun x => f x * g x) (volume : Measure E) :=
  ((smooth f).continuous.mul (smooth g).continuous).integrable_of_hasCompactSupport
    (f.hasCompactSupport.mul_right)

lemma ibp (v : E) (f g : T E) :
    ⟪embed f,embed (D v g)⟫_ℝ = -⟪embed (D v f),embed g⟫_ℝ := by
  rw [inner_test,inner_test]
  have a := prod_int (D v f) g
  have b := prod_int f (D v g)
  simp only [D_apply] at a b ⊢
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable a b (prod_int f g)
    (fun x _ => diff f x) (fun x _ => diff g x)

end
end LocalResolvent

end

section

open Set Filter Function MeasureTheory TestFunctionClass
open scoped ContDiff Topology Distributions InnerProductSpace BigOperators
namespace LocalResolvent
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type} [Fintype ι]
variable [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

lemma energy (e : ι → E) (f g : T E) :
    ⟪embed f,embed (Q e g)⟫_ℝ =
      ⟪embed f,embed g⟫_ℝ + ∑ i, ⟪embed (D (e i) f),embed (D (e i) g)⟫_ℝ := by
  rw [Q_apply,map_sub,map_sum,inner_sub_right,inner_sum]
  simp only [ibp,Finset.sum_neg_distrib,sub_neg_eq_add]

def energySq (e : ι → E) (f : T E) :=
  ‖embed f‖^2 + ∑ i, ‖embed (D (e i) f)‖^2

lemma diagonal (e : ι → E) (f : T E) :
    ⟪embed f,embed (Q e f)⟫_ℝ = energySq e f := by
  simp only [energy, energySq,real_inner_self_eq_norm_sq]

lemma twice (e : ι → E) (f : T E) :
    ‖embed (Q e f)‖^2 = energySq e f + ∑ i, energySq e (D (e i) f) := by
  rw [←real_inner_self_eq_norm_sq,energy,real_inner_comm (embed f),diagonal]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← Q_commute,real_inner_comm,diagonal]

lemma in_energy (e : ι → E) (f : T E) :
    ‖embed f‖^2 ≤ energySq e f := le_add_of_nonneg_right (Finset.sum_nonneg
      (fun _ _ => sq_nonneg _))

lemma energy_nonneg (e : ι → E) (f : T E) : 0 ≤ energySq e f :=
  (sq_nonneg _).trans (in_energy e f)

lemma grad_in_energy (e : ι → E) (i : ι) (f : T E) :
    ‖embed (D (e i) f)‖^2 ≤ energySq e f := by
  refine le_add_of_nonneg_of_le (sq_nonneg _) ?_
  exact Finset.single_le_sum (f := fun j => ‖embed (D (e j) f)‖^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

lemma energy_le (e : ι → E) (f : T E) :
    energySq e f ≤ ‖embed (Q e f)‖^2 := by
  rw [twice]
  exact le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ => energy_nonneg _ _))

lemma grad_energy_le (e : ι → E) (i : ι) (f : T E) :
    energySq e (D (e i) f) ≤ ‖embed (Q e f)‖^2 := by
  rw [twice]
  refine le_add_of_nonneg_of_le (energy_nonneg e f) ?_
  exact Finset.single_le_sum (f := fun j => energySq e (D (e j) f))
    (fun _ _ => energy_nonneg _ _) (Finset.mem_univ i)

lemma base_le (e : ι → E) (f : T E) : ‖embed f‖ ≤ ‖embed (Q e f)‖ :=
  le_of_sq_le_sq ((in_energy e f).trans (energy_le e f)) (norm_nonneg _)

lemma grad_le (e : ι → E) (i : ι) (f : T E) :
    ‖embed (D (e i) f)‖ ≤ ‖embed (Q e f)‖ :=
  le_of_sq_le_sq ((grad_in_energy e i f).trans (energy_le e f)) (norm_nonneg _)

lemma hess_le (e : ι → E) (i j : ι) (f : T E) :
    ‖embed (D (e i) (D (e j) f))‖ ≤ ‖embed (Q e f)‖ :=
  le_of_sq_le_sq ((grad_in_energy e i _).trans (grad_energy_le e j f)) (norm_nonneg _)

end
end LocalResolvent

end

section

open Set Filter Function MeasureTheory TestFunctionClass
open scoped ContDiff Topology Distributions InnerProductSpace BigOperators
namespace LocalResolvent
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type} [Fintype ι]

def shift (a : E) : T E →ₗ[ℝ] T E where
  toFun f := ⟨fun x => f (x+a), (smooth f).comp (contDiff_id.add contDiff_const),
    f.hasCompactSupport.comp_homeomorph (Homeomorph.addRight a), Set.subset_univ _⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma shift_apply (a : E) (f : T E) (x : E) : shift a f x = f (x+a) := rfl

lemma shift_shift (a b : E) (f : T E) : shift a (shift b f) = shift (a+b) f := by
  exact TestFunction.ext (fun x => by simp [add_assoc])

@[simp] lemma shift_zero (f : T E) : shift (0 : E) f = f := by
  exact TestFunction.ext (fun x => by simp)

lemma D_shift (v a : E) (f : T E) : D v (shift a f) = shift a (D v f) := by
  apply TestFunction.ext
  intro x
  rw [D_apply,shift_apply,D_apply]
  have h := (diff f (x+a)).hasFDerivAt.comp x ((hasFDerivAt_id x).add_const a)
  change (fderiv ℝ (f ∘ fun y => id y+a) x) v = _
  rw [h.fderiv]
  rfl

lemma Q_shift (e : ι → E) (a : E) (f : T E) : Q e (shift a f) = shift a (Q e f) := by
  simp only [Q_apply,D_shift,map_sub,map_sum]

def err (v : E) (t : ℝ) : T E →ₗ[ℝ] T E :=
  (t^2)⁻¹ • (shift (t • v) + shift ((-t) • v) - (2 : ℝ) • LinearMap.id) -
    (D v).comp (D v)

lemma err_apply (v : E) (t : ℝ) (f : T E) :
    err v t f = (t^2)⁻¹ • (shift (t • v) f + shift ((-t) • v) f - (2 : ℝ) • f) -
      D v (D v f) := rfl

lemma D_err (u v : E) (t : ℝ) (f : T E) : D u (err v t f) = err v t (D u f) := by
  simp only [err_apply,map_sub,map_add,map_smul,D_shift]
  rw [commute u v,commute u v]

lemma line (f : T E) (x v : E) (s : ℝ) :
    HasDerivAt (fun t : ℝ => f (x + t • v)) (D v f (x + s • v)) s := by
  rw [D_apply]
  have h : HasDerivAt (fun t : ℝ => x + t • v) v s := by
    simpa using (((hasDerivAt_id' s).smul_const v).const_add x)
  exact (diff f _).hasFDerivAt.comp_hasDerivAt s h

lemma mean_diff (f : T E) (x v : E) {t : ℝ} (ht : 0 < t) :
    ∃ s : ℝ, |s| ≤ t ∧ err v t f x = D v (D v f) (x + s • v) - D v (D v f) x := by
  let F := fun s : ℝ => f (x + s • v)
  let G := fun s : ℝ => D v f (x + s • v)
  let H := fun s : ℝ => D v (D v f) (x + s • v)
  have d₁ : ∀ s, HasDerivAt F (G s) s := line f x v
  have d₂ : ∀ s, HasDerivAt G (H s) s := line (D v f) x v
  have d₃ : ∀ s, HasDerivAt (fun r => F (r+t) - F r) (G (s+t) - G s) s := by
    intro s
    have h := (d₁ (s+t)).comp s ((hasDerivAt_id' s).add_const t)
    rw [mul_one] at h
    exact h.sub (d₁ s)
  obtain ⟨c,hc,dc⟩ := exists_hasDerivAt_eq_slope _ _ (neg_lt_zero.mpr ht)
    (continuous_iff_continuousAt.mpr (fun x => (d₃ x).continuousAt)).continuousOn
    (fun x _ => d₃ x)
  obtain ⟨s,hs,ds⟩ := exists_hasDerivAt_eq_slope G H (show c < c+t by linarith)
    (continuous_iff_continuousAt.mpr (fun x => (d₂ x).continuousAt)).continuousOn
    (fun x _ => d₂ x)
  refine ⟨s,abs_le.mpr ⟨by linarith [hs.1,hc.1],by linarith [hs.2,hc.2]⟩,?_⟩
  change (t^2)⁻¹ * (F t + F (-t) - 2 * f x) - D v (D v f) x = H s - _
  have h0 : F 0 = f x := by simp [F]
  simp only [zero_add,neg_add_cancel,sub_neg_eq_add,h0] at dc
  rw [ds,dc,show c+t-c=t by ring]
  field_simp
  ring
variable [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

lemma shift_norm (a : E) (f : T E) : ‖embed (shift a f)‖ = ‖embed f‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,inner_test,inner_test]
  exact integral_add_right_eq_self (fun x => f x * f x) a

end
end LocalResolvent

end

section

open Set Filter Function MeasureTheory TestFunctionClass
open scoped ContDiff Topology Distributions InnerProductSpace BigOperators
namespace LocalResolvent
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type} [Fintype ι]
variable [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

open Metric

lemma err_tendsto (v : E) (f : T E) (x : E) :
    Tendsto (fun t : ℝ => err v t f x) (𝓝[>] 0) (𝓝 0) := by
  have h := (line (D v (D v f)) x v 0).continuousAt
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ,hδ,q⟩ := Metric.continuousAt_iff.mp h ε hε
  refine ⟨δ,hδ,?_⟩
  intro t ht ht'
  change 0 < t at ht
  obtain ⟨s,hs,eq⟩ := mean_diff f x v ht
  rw [Real.dist_eq,sub_zero,abs_of_pos ht] at ht'
  have z := q (show dist s 0 < δ by rw [Real.dist_eq,sub_zero]; exact hs.trans_lt ht')
  simpa [eq,Real.dist_eq] using z

lemma small_shift_support (F : T E) (v : E) :
    ∃ K : Set E, IsCompact K ∧ ∀ x ∉ K, ∀ s : ℝ, |s| ≤ 1 → F (x + s • v) = 0 := by
  obtain ⟨r,hr⟩ := F.hasCompactSupport.isCompact.isBounded.subset_closedBall 0
  refine ⟨closedBall 0 (r + ‖v‖), isCompact_closedBall _ _, ?_⟩
  intro x hx s hs
  by_contra hn
  have q := hr (subset_tsupport _ (show x+s • v ∈ support F from hn))
  rw [mem_closedBall,dist_zero_right] at q
  apply hx
  rw [mem_closedBall,dist_zero_right]
  calc
    ‖x‖ = ‖(x + s • v) - s • v‖ := by simp
    _ ≤ _ := (norm_sub_le _ _).trans (add_le_add q (by
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) hs))

lemma err_dominated (v : E) (f : T E) :
    ∃ g : E → ℝ, Integrable g ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
      ∀ x, ‖err v t f x * err v t f x‖ ≤ g x := by
  let F := D v (D v f)
  obtain ⟨K,hK,h⟩ := small_shift_support F v
  obtain ⟨M,hM⟩ := (smooth F).continuous.bounded_above_of_compact_support F.hasCompactSupport
  refine ⟨K.indicator (fun _ => (M+M)^2),
    (integrable_indicator_iff hK.measurableSet).mpr (integrableOn_const hK.measure_lt_top.ne),?_⟩
  intro t ht h₁ x
  obtain ⟨s,hs,z⟩ := mean_diff f x v ht
  change err v t f x = F (x+s • v) - F x at z
  by_cases hx : x ∈ K
  · rw [indicator_of_mem hx,norm_mul,z,← sq]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add (hM _) (hM _))) _
  · have q : F x = 0 := by simpa using h x hx 0 (by simp)
    simp [z,q,h x hx s (hs.trans h₁),indicator_of_notMem hx]

lemma error_norm (v : E) (f : T E) :
    Tendsto (fun t : ℝ => ‖embed (err v t f)‖) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨g,hg,h⟩ := err_dominated v f
  have ht : Tendsto (fun t : ℝ => ∫ x, err v t f x * err v t f x)
      (𝓝[>] 0) (𝓝 (∫ _x : E, (0 : ℝ))) := by
    apply tendsto_integral_filter_of_dominated_convergence (f := fun _ => 0) g
    · exact Eventually.of_forall (fun t => (prod_int _ _).aestronglyMeasurable)
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (zero_lt_one : (0:ℝ)<1))] with t ht ht'
      exact Eventually.of_forall (h t ht (le_of_lt ht'))
    · exact hg
    · exact Eventually.of_forall (fun x => by
        simpa using (err_tendsto v f x).mul (err_tendsto v f x))
  simp only [integral_zero, ← inner_test, real_inner_self_eq_norm_sq] at ht
  simpa using ht.sqrt

end
end LocalResolvent

end

section

open Set Filter Function MeasureTheory TestFunctionClass
open scoped ContDiff Topology Distributions InnerProductSpace BigOperators
namespace LocalResolvent
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type} [Fintype ι]

/-- Translation invariance and convergence of symmetric differences. -/
structure Regular (p : Seminorm ℝ (T E)) : Prop where
  isometry : ∀ a f, p (shift a f) = p f
  limit : ∀ v f, Tendsto (fun t : ℝ => p (err v t f)) (𝓝[>] 0) (𝓝 0)

lemma sup_trick {E' : Type} [Nonempty E'] (F : E' → ℝ) (_b : BddAbove (range F))
    {a r : ℝ} (hr : 0 ≤ r) (h : ∀ x, F x ≤ r * (sSup (range F) - F x) + a) :
    sSup (range F) ≤ a := by
  have hp : 0 < r + 1 := by linarith
  have h₀ : sSup (range F) ≤ (r * sSup (range F) + a)/(r+1) := by
    apply csSup_le (range_nonempty F)
    rintro _ ⟨x,rfl⟩
    apply (le_div_iff₀ hp).2
    linarith [h x]
  linarith [(le_div_iff₀ hp).1 h₀]

lemma test_sup {p : Seminorm ℝ (T E)} (hp : Regular p)
    (L : T E →ₗ[ℝ] ℝ) (bound : ∀ f, |L f| ≤ p f)
    (e : ι → E) (ann : ∀ f, L (Q e f) = 0)
    (f : T E) {t : ℝ} (ht : 0 < t) :
    L f ≤ ∑ i, p (err (e i) t f) := by
  let F := fun x => L (shift x f)
  let s := sSup (range F)
  have b : BddAbove (range F) := by
    refine ⟨p f, ?_⟩
    rintro _ ⟨x,rfl⟩
    exact (le_abs_self _).trans ((bound _).trans_eq (hp.isometry x f))
  have up : ∀ x, F x ≤ s := fun x => le_csSup b (mem_range_self x)
  have h0 : L f ≤ s := by simpa [F] using up 0
  refine h0.trans (sup_trick F b (r := (Fintype.card ι : ℝ) * ((t^2)⁻¹ * 2)) (by positivity) ?_)
  intro x
  have hQ := ann (shift x f)
  rw [Q_shift,Q_apply,map_sub,map_sum,map_sub,map_sum,sub_eq_zero] at hQ
  have hs (i : ι) : L (shift x (D (e i) (D (e i) f))) ≤
      (t^2)⁻¹ * 2 * (s - F x) + p (err (e i) t f) := by
    have hd := (abs_le.mp (bound (shift x (err (e i) t f)))).1
    rw [hp.isometry] at hd
    have de : L (shift x (err (e i) t f)) =
        (t^2)⁻¹ * (F (x+t • e i) + F (x+(-t) • e i) - 2 * F x) -
          L (shift x (D (e i) (D (e i) f))) := by
      simp only [err_apply,map_sub,map_smul,map_add,shift_shift,smul_eq_mul,F]
    rw [de] at hd
    have ha := mul_le_mul_of_nonneg_left
      (add_le_add (up (x+t • e i)) (up (x+(-t) • e i))) (show 0 ≤ (t^2)⁻¹ by positivity)
    dsimp only [F] at ha hd ⊢
    linarith only [ha,hd]
  have he := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hs i)
  rw [← hQ,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    ← mul_assoc] at he
  exact he

lemma homogeneous {p : Seminorm ℝ (T E)} (hp : Regular p)
    (L : T E →ₗ[ℝ] ℝ) (bound : ∀ f, |L f| ≤ p f)
    (e : ι → E) (ann : ∀ f, L (Q e f) = 0) (f : T E) :
    L f = 0 := by
  have h (g : T E) : L g ≤ 0 := by
    have z : Tendsto (fun t : ℝ => ∑ i, p (err (e i) t g)) (𝓝[>] 0) (𝓝 0) := by
      simpa using tendsto_finset_sum Finset.univ (fun i _ => hp.limit (e i) g)
    exact ge_of_tendsto z (Eventually.mono self_mem_nhdsWithin (fun _ ht =>
      test_sup hp L bound e ann g ht))
  have z := h (-f)
  rw [map_neg] at z
  exact le_antisymm (h f) (neg_nonpos.mp z)

end
end LocalResolvent

end

section

open Set Filter Function MeasureTheory TestFunctionClass
open scoped ContDiff Topology Distributions InnerProductSpace BigOperators
namespace LocalResolvent
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type} [Fintype ι]

lemma Regular.add {p q : Seminorm ℝ (T E)} (hp : Regular p) (hq : Regular q) :
    Regular (p + q) where
  isometry a f := by simp only [Seminorm.add_apply,hp.isometry,hq.isometry]
  limit v f := by simpa only [add_zero,Seminorm.add_apply] using (hp.limit v f).add (hq.limit v f)

lemma dense_estimate {p q : Seminorm ℝ (T E)} (hp : Regular p) (hq : Regular q)
    (L : T E →ₗ[ℝ] ℝ) (hl : ∀ f, |L f| ≤ p f)
    (e : ι → E) (im : ∀ f, |L (Q e f)| ≤ q (Q e f)) (g : T E) : |L g| ≤ q g := by
  let S := LinearMap.range (Q e)
  have h : ∀ x : S, (L.domRestrict S) x ≤ q x := by
    rintro ⟨y,⟨f,rfl⟩⟩
    exact (le_abs_self _).trans (im f)
  obtain ⟨G,hG,hb⟩ := Module.Dual.exists_extension_of_le_seminorm_real S (L.domRestrict S) h
  have h₁ (f : T E) : |(L-G) f| ≤ (p+q) f :=
    (abs_sub _ _).trans (add_le_add (hl f) (hb f))
  have h₂ (f : T E) : (L-G) (Q e f) = 0 := by
    change L (Q e f) - G (Q e f) = 0
    exact sub_eq_zero.mpr (hG ⟨Q e f,LinearMap.mem_range_self _ _⟩).symm
  have z := homogeneous (hp.add hq) (L-G) h₁ e h₂ g
  rw [LinearMap.sub_apply,sub_eq_zero] at z
  exact z.symm ▸ hb g

lemma eval_sum (s : Finset ι) (p : ι → Seminorm ℝ (T E)) (f : T E) :
    (∑ i ∈ s, p i) f = ∑ i ∈ s, p i f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

variable [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

def weight (e : ι → E) (ε : ℝ) (f : T E) : ℝ :=
  ‖embed f‖ + ε * ∑ i, ‖embed (D (e i) f)‖

def lp : Seminorm ℝ (T E) := (normSeminorm ℝ _).comp embed

def wnorm (e : ι → E) (ε C : ℝ) : Seminorm ℝ (T E) :=
  C.toNNReal • (lp + ε.toNNReal • ∑ i, lp.comp (D (e i)))

lemma wnorm_apply (e : ι → E) {ε C : ℝ} (hε : 0 ≤ ε) (hC : 0 ≤ C) (f : T E) :
    wnorm e ε C f = C * weight e ε f := by
  simp only [wnorm,Seminorm.smul_apply,Seminorm.add_apply,eval_sum,Seminorm.comp_apply,
    NNReal.smul_def,smul_eq_mul,Real.coe_toNNReal _ hε,Real.coe_toNNReal _ hC]
  rfl

lemma weight_reg (e : ι → E) {ε C : ℝ} (hε : 0 ≤ ε) (hC : 0 ≤ C) :
    Regular (wnorm e ε C) where
  isometry a f := by simp only [wnorm_apply e hε hC,weight,D_shift,shift_norm]
  limit v f := by
    have h : Tendsto (fun t : ℝ => ∑ i, ‖embed (err v t (D (e i) f))‖)
        (𝓝[>] 0) (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ (fun i _ => error_norm v (D (e i) f))
    simp only [wnorm_apply e hε hC,weight,D_err]
    simpa using ((error_norm v f).add (h.const_mul ε)).const_mul C

lemma lift_estimate (e : ι → E) (L : T E →ₗ[ℝ] ℝ)
    {ε C M : ℝ} (hε : 0 ≤ ε) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (old : ∀ f, |L f| ≤ M * weight e ε f)
    (im : ∀ f, |L (Q e f)| ≤ C * weight e ε (Q e f)) (g : T E) :
    |L g| ≤ C * weight e ε g := by
  simp_rw [← wnorm_apply e hε hC] at im ⊢
  simp_rw [← wnorm_apply e hε hM] at old
  exact dense_estimate (weight_reg e hε hM) (weight_reg e hε hC) L old e im g

end
end LocalResolvent

end

section

open Set Filter Function MeasureTheory TestFunctionClass
open scoped ContDiff Topology Distributions InnerProductSpace BigOperators
namespace LocalResolvent
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type} [Fintype ι]
variable [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

def prod (a : T E) : T E →ₗ[ℝ] T E where
  toFun f := ⟨fun x => a x * f x,(smooth a).mul (smooth f),
    f.hasCompactSupport.mul_left,Set.subset_univ _⟩
  map_add' f g := TestFunction.ext (fun x => mul_add (a x) (f x) (g x))
  map_smul' c f := TestFunction.ext (fun x => mul_left_comm (a x) c (f x))

@[simp] lemma prod_apply (a f : T E) (x : E) : prod a f x = a x * f x := rfl

lemma leibniz (a f : T E) (v : E) :
    D v (prod a f) = prod (D v a) f + prod a (D v f) := by
  apply TestFunction.ext
  intro x
  rw [D_apply]
  change fderiv ℝ (⇑a * ⇑f) x v = D v a x * f x + a x * D v f x
  rw [D_apply,D_apply,fderiv_mul (diff a x) (diff f x)]
  simp [mul_comm,add_comm]

lemma weight_nonneg (e : ι → E) {ε : ℝ} (hε : 0 ≤ ε) (f : T E) : 0 ≤ weight e ε f :=
  add_nonneg (norm_nonneg _) (mul_nonneg hε (Finset.sum_nonneg (fun _ _ => norm_nonneg _)))

lemma weight_base (e : ι → E) {ε : ℝ} (hε : 0 ≤ ε) (f : T E) : ‖embed f‖ ≤ weight e ε f :=
  le_add_of_nonneg_right (mul_nonneg hε (Finset.sum_nonneg (fun _ _ => norm_nonneg _)))

lemma weight_grad (e : ι → E) {ε : ℝ} (hε : 0 ≤ ε) (i : ι) (f : T E) :
    ε * ‖embed (D (e i) f)‖ ≤ weight e ε f := by
  refine le_add_of_nonneg_of_le (norm_nonneg _) (mul_le_mul_of_nonneg_left ?_ hε)
  exact Finset.single_le_sum (f := fun j => ‖embed (D (e j) f)‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ i)

lemma prod_le (a : T E) {B : ℝ} (hB : 0 ≤ B) (ha : ∀ x, ‖a x‖ ≤ B) (f : T E) :
    ‖embed (prod a f)‖ ≤ B * ‖embed f‖ := by
  apply le_of_sq_le_sq _ (mul_nonneg hB (norm_nonneg _))
  rw [mul_pow, ←real_inner_self_eq_norm_sq,←real_inner_self_eq_norm_sq,inner_test,
    inner_test,←integral_const_mul]
  apply integral_mono (prod_int _ _) ((prod_int f f).const_mul _)
  intro x
  simp only [prod_apply]
  have h : (a x)^2 ≤ B^2 := by
    simpa [Real.norm_eq_abs] using pow_le_pow_left₀ (norm_nonneg _) (ha x) 2
  nlinarith only [mul_le_mul_of_nonneg_right h (sq_nonneg (f x))]

lemma prod_weight (e : ι → E) (a : T E) {B K ε : ℝ} (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hε : 0 ≤ ε) (ha : ∀ x, ‖a x‖ ≤ B) (hd : ∀ i x, ‖D (e i) a x‖ ≤ K) (f : T E) :
    weight e ε (prod a f) ≤ B * weight e ε f +
      ε * (Fintype.card ι : ℝ) * K * ‖embed f‖ := by
  have h (i : ι) : ‖embed (D (e i) (prod a f))‖ ≤ K * ‖embed f‖ + B * ‖embed (D (e i) f)‖ := by
    rw [leibniz,map_add]
    exact (norm_add_le _ _).trans (add_le_add (prod_le _ hK (hd i) f) (prod_le _ hB ha _))
  have z := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←Finset.mul_sum] at z
  unfold weight
  exact (add_le_add (prod_le _ hB ha f) (mul_le_mul_of_nonneg_left z hε)).trans_eq (by ring)

lemma hess_weight (e : ι → E) {ε : ℝ} (hε : 0 ≤ ε) (i j : ι) (f : T E) :
    weight e ε (D (e i) (D (e j) f)) ≤ weight e ε (Q e f) := by
  refine add_le_add (hess_le e i j f) (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (s := Finset.univ) ?_) hε)
  intro k _
  rw [commute (e k) (e i),commute (e k) (e j),←Q_commute]
  exact hess_le _ _ _ _

lemma basic_weight (e : ι → E) (i : ι) (f : T E) :
    weight e 1 (D (e i) f) ≤ (1 + (Fintype.card ι : ℝ)) * ‖embed (Q e f)‖ := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hess_le e j i f)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
  rw [weight,one_mul,add_mul,one_mul]
  exact add_le_add (grad_le _ _ _) h

end
end LocalResolvent

end

section

open Set Filter Function MeasureTheory TestFunctionClass
open scoped ContDiff Topology Distributions InnerProductSpace BigOperators
namespace LocalResolvent
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type} [Fintype ι]
variable [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

def perturb (e : ι → E) (a : ι → ι → T E) : T E →ₗ[ℝ] T E :=
  ∑ i, ∑ j, (D (e i)).comp ((prod (a i j)).comp (D (e j)))

def P (e : ι → E) (a : ι → ι → T E) : T E →ₗ[ℝ] T E :=
  Q e + perturb e a

lemma perturb_apply (e : ι → E) (a : ι → ι → T E) (f : T E) :
    perturb e a f = ∑ i, ∑ j, D (e i) (prod (a i j) (D (e j) f)) := by
  simp only [perturb,LinearMap.sum_apply,LinearMap.comp_apply]

lemma uniform_const {R : ι → ℝ → Prop} (ex : ∀ i, ∃ c : ℝ, R i c)
    (mono : ∀ i c d, R i c → c ≤ d → R i d) : ∃ C : ℝ, 0 ≤ C ∧ ∀ i, R i C := by
  choose c hc using ex
  obtain ⟨b,hb⟩ := (Set.finite_range c).bddAbove
  exact ⟨max 0 b,le_max_left _ _,fun i => mono i _ _ (hc i)
    ((hb (mem_range_self i)).trans (le_max_right _ _))⟩

lemma deriv_bounds (e : ι → E) (a : ι → ι → T E) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ i j k x, ‖D (e k) (a i j) x‖ ≤ K := by
  obtain ⟨K,hK,h⟩ := uniform_const (ι := ι × ι × ι)
    (R := fun p c => ∀ x, ‖D (e p.2.2) (a p.1 p.2.1) x‖ ≤ c)
    (fun p => (smooth _).continuous.bounded_above_of_compact_support
      (D (e p.2.2) (a p.1 p.2.1)).hasCompactSupport)
    (fun _ _ _ h hd x => (h x).trans hd)
  exact ⟨K,hK,fun i j k x => h (i,j,k) x⟩

def controls (e : ι → E) (L : T E →ₗ[ℝ] ℝ) (ε M : ℝ) : Prop :=
  ∀ i f, |L (D (e i) f)| ≤ M * weight e ε f

lemma contribution (e : ι → E) (a : ι → ι → T E) (L : T E →ₗ[ℝ] ℝ)
    {B K ε M : ℝ} (hB : 0 ≤ B) (hK : 0 ≤ K) (hε : 0 ≤ ε) (hM : 0 ≤ M)
    (ha : ∀ i j x, ‖a i j x‖ ≤ B) (hd : ∀ i j k x, ‖D (e k) (a i j) x‖ ≤ K)
    (he : ε * (Fintype.card ι : ℝ) * K ≤ B)
    (small : (Fintype.card ι : ℝ) ^ 2 * (2 * B) ≤ 1/2)
    (old : controls e L ε M) (k : ι) (f : T E) :
    |L (perturb e a (D (e k) f))| ≤ M/2 * weight e ε (Q e f) := by
  let W := weight e ε (Q e f)
  have hW := weight_nonneg e hε (Q e f)
  have hb (i j : ι) : weight e ε (prod (a i j) (D (e j) (D (e k) f))) ≤ 2 * B * W := by
    have z := hess_weight e hε j k f
    have z' := (weight_base e hε _).trans z
    refine (prod_weight e (a i j) hB hK hε (ha i j) (hd i j) _).trans ?_
    exact (add_le_add (mul_le_mul_of_nonneg_left z hB)
      (mul_le_mul he z' (norm_nonneg _) hB)).trans_eq (by dsimp [W];ring)
  rw [perturb_apply,map_sum]
  have row (i : ι) : |L (∑ j, D (e i) (prod (a i j) (D (e j) (D (e k) f))))| ≤
      ∑ _j : ι, M * (2 * B * W) := by
    rw [map_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
    exact fun j _ => (old i _).trans (mul_le_mul_of_nonneg_left (hb i j) hM)
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum (fun i _ => row i)).trans ?_)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  dsimp only [W]
  nlinarith only [mul_le_mul_of_nonneg_right small (mul_nonneg hM hW)]

end
end LocalResolvent

end

section

open Set Filter Function MeasureTheory TestFunctionClass
open scoped ContDiff Topology Distributions InnerProductSpace BigOperators
namespace LocalResolvent
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type} [Fintype ι]
variable [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

def LBound (L : T E →ₗ[ℝ] ℝ) : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ f, |L f| ≤ A * ‖embed f‖

def weakBound (e : ι → E) (L : T E →ₗ[ℝ] ℝ) : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ f, |L f| ≤ A * weight e 1 f

lemma absorb (e : ι → E) (L : T E →ₗ[ℝ] ℝ) {ε C : ℝ} (hε : 0 < ε) (hC : 0 ≤ C)
    (hl : LBound L)
    (step : ∀ M, 0 ≤ M → controls e L ε M → controls e L ε (C+M/2)) :
    controls e L ε (2*C) := by
  let S := {M : ℝ | 0 ≤ M ∧ controls e L ε M}
  obtain ⟨A,hA,h⟩ := hl
  have ha : A/ε ∈ S := by
    refine ⟨by positivity,fun i f => (h _).trans ?_⟩
    rw [div_mul_eq_mul_div,le_div_iff₀ hε,mul_assoc,mul_comm _ ε]
    exact mul_le_mul_of_nonneg_left (weight_grad e hε.le i f) hA
  have ne : S.Nonempty := ⟨_,ha⟩
  have low : BddBelow S := ⟨0,fun _ h => h.1⟩
  have hM : 0 ≤ sInf S := le_csInf ne (fun _ h => h.1)
  have best : controls e L ε (sInf S) := by
    intro i f
    rcases (weight_nonneg e hε.le f).eq_or_lt with he | hw
    · simpa [←he] using ha.2 i f
    · apply (div_le_iff₀ hw).mp
      exact le_csInf ne (fun _ h => (div_le_iff₀ hw).mpr (h.2 i f))
  have z : sInf S ≤ C+sInf S/2 := csInf_le low ⟨by positivity,step _ hM best⟩
  exact fun i f => (best i f).trans
    (mul_le_mul_of_nonneg_right (by linarith) (weight_nonneg e hε.le f))

lemma improve (e : ι → E) (a : ι → ι → T E) (L : T E →ₗ[ℝ] ℝ)
    {A ε : ℝ} (hA : 0 ≤ A) (hε : 0 ≤ ε)
    (rhs : ∀ f, |L (P e a f)| ≤ A * weight e 1 f)
    {M : ℝ} (hM : 0 ≤ M) (old : controls e L ε M)
    (est : ∀ i f, |L (perturb e a (D (e i) f))| ≤ M/2 * weight e ε (Q e f)) :
    controls e L ε (A*(1+Fintype.card ι)+M/2) := by
  intro i f
  refine lift_estimate e (L.comp (D (e i))) hε (by positivity) hM (old i) ?_ f
  intro g
  rw [LinearMap.comp_apply,←Q_commute]
  have z : Q e (D (e i) g) = P e a (D (e i) g) - perturb e a (D (e i) g) :=
    (add_sub_cancel_right _ _).symm
  rw [z,map_sub,add_mul]
  refine (abs_sub _ _).trans (add_le_add ((rhs _).trans ?_) (est i g))
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((basic_weight e i g).trans
    (mul_le_mul_of_nonneg_left (weight_base e hε _) (by positivity))) hA

theorem gain (e : ι → E) (a : ι → ι → T E)
    {B : ℝ} (hB : 0 < B) (ha : ∀ i j x, ‖a i j x‖ ≤ B)
    (small : (Fintype.card ι : ℝ) ^ 2 * (2 * B) ≤ 1/2)
    (L : T E →ₗ[ℝ] ℝ) (hl : LBound L) (hr : weakBound e (L.comp (P e a))) (i : ι) :
    LBound (L.comp (D (e i))) := by
  obtain ⟨A,hA,rhs⟩ := hr
  obtain ⟨K,hK,hd⟩ := deriv_bounds e a
  let C := A*(1+(Fintype.card ι : ℝ))
  have hC : 0 ≤ C := by unfold C; positivity
  have ev : ∀ᶠ ε : ℝ in 𝓝[>] 0, controls e L ε (2*C) := by
    have ht : Tendsto (fun ε : ℝ => ε * (Fintype.card ι : ℝ) * K) (𝓝[>] 0) (𝓝 0) := by
      have p : Continuous (fun ε : ℝ => ε * (Fintype.card ι : ℝ) * K) := by fun_prop
      simpa using (p.continuousAt.tendsto (x := 0)).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
    filter_upwards [self_mem_nhdsWithin,ht.eventually (gt_mem_nhds hB)] with ε hε h
    exact absorb e L hε hC hl (fun M hM old =>
      improve e a L hA (le_of_lt hε) rhs hM old
        (contribution e a L hB.le hK (le_of_lt hε) hM ha hd h.le small old))
  refine ⟨2*C,by positivity,fun f => ?_⟩
  have t : Tendsto (fun ε : ℝ => 2*C * weight e ε f) (𝓝[>] 0) (𝓝 (2*C * ‖embed f‖)) := by
    have h : Continuous (fun ε : ℝ => 2*C * weight e ε f) := by unfold weight; fun_prop
    simpa [weight] using (h.continuousAt.tendsto (x := 0)).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  exact ge_of_tendsto t (ev.mono (fun _ h => h i f))

end
end LocalResolvent

end

section

open Set Filter Function MeasureTheory TestFunctionClass
open scoped ContDiff Topology Distributions InnerProductSpace BigOperators
namespace LocalResolvent
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type} [Fintype ι]

variable [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

abbrev DualTest (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := T E →ₗ[ℝ] ℝ

inductive Step (e : ι → E) (S : DualTest E → Prop) : DualTest E → Prop
| zero : Step e S 0
| atom {L} : S L → Step e S L
| grad (i : ι) {L} : S L → Step e S (L.comp (D (e i)))
| add {L G} : Step e S L → Step e S G → Step e S (L + G)
| sub {L G} : Step e S L → Step e S G → Step e S (L - G)

def Multipliers (S : DualTest E → Prop) : Prop :=
  ∀ L, S L → ∀ b : T E, S (L.comp (prod b))

def System (e : ι → E) (a : ι → ι → T E) (S : DualTest E → Prop) : Prop :=
  ∀ L, S L → Step e S (L.comp (P e a))

variable {e : ι → E} {a : ι → ι → T E} {S : DualTest E → Prop}

lemma Step.sum {J : Type} (s : Finset J) {L : J → DualTest E}
    (h : ∀ j, Step e S (L j)) : Step e S (∑ j ∈ s, L j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Step.zero (e := e) (S := S))
  | insert j s hj ih => rw [Finset.sum_insert hj]; exact (h j).add ih

lemma mult_step (mul : Multipliers S) : Multipliers (Step e S) := by
  intro L h b
  induction h with
  | zero => exact Step.zero
  | atom h => exact Step.atom (mul _ h b)
  | grad i h =>
    rename_i L
    have hz : (L.comp (D (e i))).comp (prod b) =
        L.comp (prod (D (e i) b)) + (L.comp (prod b)).comp (D (e i)) := by
      ext f
      simp only [LinearMap.comp_apply,leibniz,map_add,LinearMap.add_apply]
    rw [hz]
    exact (Step.atom (mul _ h _)).add (Step.grad i (mul _ h _))
  | add _ _ ih jh => exact ih.add jh
  | sub _ _ ih jh => exact ih.sub jh

lemma commute_P (v : E) (e : ι → E) (a : ι → ι → T E) (f : T E) :
    D v (P e a f) = P e a (D v f) + perturb e (fun i j => D v (a i j)) f := by
  simp only [P, LinearMap.add_apply, perturb_apply,map_add,map_sum,← Q_commute]
  rw [add_assoc]
  congr 1
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [commute v (e i),leibniz,map_add,commute v (e j),add_comm]

lemma pert_step (mul : Multipliers S) (b : ι → ι → T E) (L : DualTest E) (h : S L) :
    Step e (Step e S) (L.comp (perturb e b)) := by
  have z : L.comp (perturb e b) =
      ∑ i, ∑ j, (((L.comp (D (e i))).comp (prod (b i j))).comp (D (e j))) := by
    ext f
    simp only [LinearMap.comp_apply,perturb_apply,map_sum,LinearMap.sum_apply]
  rw [z]
  exact Step.sum _ (fun i => Step.sum _ (fun j =>
    Step.grad j (mult_step mul _ (Step.grad i h) (b i j))))

lemma system_step (mul : Multipliers S) (sys : System e a S) : System e a (Step e S) := by
  intro L h
  induction h with
  | zero => exact Step.zero
  | atom h => exact Step.atom (sys _ h)
  | grad i h =>
    rename_i L
    have z : (L.comp (D (e i))).comp (P e a) =
        (L.comp (P e a)).comp (D (e i)) +
          L.comp (perturb e (fun j k => D (e i) (a j k))) := by
      ext f
      simp only [LinearMap.comp_apply,commute_P,map_add,LinearMap.add_apply]
    rw [z]
    exact (Step.grad i (sys _ h)).add (pert_step mul _ _ h)
  | add _ _ ih jh => exact ih.add jh
  | sub _ _ ih jh => exact ih.sub jh

end
end LocalResolvent

end

section

open Set Filter Function MeasureTheory TestFunctionClass
open scoped ContDiff Topology Distributions InnerProductSpace BigOperators
namespace LocalResolvent
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type} [Fintype ι]
variable [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

variable {e : ι → E} {a : ι → ι → T E} {S : DualTest E → Prop}

def boundedBy (w : T E → ℝ) (L : DualTest E) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ f, |L f| ≤ C * w f

lemma boundedBy.zero (w : T E → ℝ) : boundedBy w 0 :=
  ⟨0,le_rfl,by simp⟩

lemma boundedBy.add {w : T E → ℝ} {L G : DualTest E}
    (h : boundedBy w L) (j : boundedBy w G) : boundedBy w (L+G) := by
  obtain ⟨C,hC,u⟩ := h
  obtain ⟨K,hK,v⟩ := j
  exact ⟨C+K,add_nonneg hC hK,fun f =>
    (abs_add_le _ _).trans ((add_le_add (u f) (v f)).trans_eq (add_mul _ _ _).symm)⟩

lemma boundedBy.sub {w : T E → ℝ} {L G : DualTest E}
    (h : boundedBy w L) (j : boundedBy w G) : boundedBy w (L-G) := by
  obtain ⟨C,hC,u⟩ := h
  obtain ⟨K,hK,v⟩ := j
  exact ⟨C+K,add_nonneg hC hK,fun f =>
    (abs_sub _ _).trans ((add_le_add (u f) (v f)).trans_eq (add_mul _ _ _).symm)⟩

lemma step_weak (hl : ∀ L, S L → LBound L) (G : DualTest E) (h : Step e S G) :
    weakBound e G := by
  change boundedBy (weight e 1) G
  induction h with
  | zero => exact boundedBy.zero _
  | atom h =>
    obtain ⟨C,hC,g⟩ := hl _ h
    exact ⟨C,hC,fun f => (g _).trans
      (mul_le_mul_of_nonneg_left (weight_base e zero_le_one f) hC)⟩
  | grad i h =>
    obtain ⟨C,hC,g⟩ := hl _ h
    exact ⟨C,hC,fun f => (g _).trans
      (mul_le_mul_of_nonneg_left (by simpa only [one_mul] using weight_grad e zero_le_one i f) hC)⟩
  | add _ _ ih jh => exact ih.add jh
  | sub _ _ ih jh => exact ih.sub jh

def Small (a : ι → ι → T E) : Prop :=
  ∃ B : ℝ, 0 < B ∧ (∀ i j x, ‖a i j x‖ ≤ B) ∧ (Fintype.card ι : ℝ)^2 * (2*B) ≤ 1/2

lemma step_bound (ha : Small a) (sys : System e a S)
    (hl : ∀ L, S L → LBound L) (G : DualTest E) (h : Step e S G) : LBound G := by
  change boundedBy (fun f => ‖embed f‖) G
  induction h with
  | zero => exact boundedBy.zero _
  | atom h => exact hl _ h
  | grad i h =>
    obtain ⟨B,hB,hb,small⟩ := ha
    exact gain e a hB hb small _ (hl _ h) (step_weak hl _ (sys _ h)) i
  | add _ _ ih jh => exact ih.add jh
  | sub _ _ ih jh => exact ih.sub jh

lemma step_Q (e : ι → E) {L : DualTest E} (h : S L) :
    Step e (Step e S) (L.comp (Q e)) := by
  have z : L.comp (Q e) = L - ∑ i, (L.comp (D (e i))).comp (D (e i)) := by
    ext f
    simp only [LinearMap.comp_apply,Q_apply,LinearMap.sub_apply,LinearMap.sum_apply,map_sum,map_sub]
  rw [z]
  exact (Step.atom (Step.atom h)).sub (Step.sum _ (fun i => Step.grad i (Step.grad i h)))

def Elliptic (e : ι → E) (a : ι → ι → T E) (L : DualTest E) : Prop :=
  Small a ∧ ∃ S, Multipliers S ∧ System e a S ∧ (∀ G, S G → LBound G) ∧ S L

lemma Elliptic.bound {L : DualTest E} (h : Elliptic e a L) : LBound L := by
  obtain ⟨_,_,_,_,hl,h⟩ := h
  exact hl _ h

lemma Elliptic.derive {L : DualTest E} (h : Elliptic e a L) (i : ι) :
    Elliptic e a (L.comp (D (e i))) := by
  obtain ⟨ha,S,m,s,hb,u⟩ := h
  exact ⟨ha,Step e S,mult_step m,system_step m s,step_bound ha s hb,Step.grad i u⟩

lemma Elliptic.iterate {L : DualTest E} (h : Elliptic e a L) :
    Elliptic e a (L.comp (Q e)) := by
  obtain ⟨ha,S,m,s,hb,u⟩ := h
  have t := system_step m s
  exact ⟨ha,Step e (Step e S),mult_step (mult_step m),system_step (mult_step m) t,
    step_bound ha t (step_bound ha s hb),step_Q e u⟩

end
end LocalResolvent

end

section

open Set Filter Function MeasureTheory TestFunctionClass
open scoped ContDiff Topology Distributions InnerProductSpace BigOperators
namespace LocalResolvent
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type} [Fintype ι]

variable {V H : Type} [AddCommGroup V] [Module ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

lemma approx_dual (A : V →ₗ[ℝ] H) (L : V →ₗ[ℝ] ℝ)
    {C : ℝ} (h : ∀ f, |L f| ≤ C * ‖A f‖) {ε : ℝ} (hε : 0 < ε) :
    ∃ u : V, ∀ f, |L f - ⟪A u,A f⟫_ℝ| ≤ ε * ‖A f‖ := by
  let J := fun f => 2 * L f - ‖A f‖^2
  have hb : BddAbove (range J) := by
    refine ⟨C^2,?_⟩
    rintro _ ⟨f,rfl⟩
    change 2 * L f - ‖A f‖^2 ≤ C^2
    nlinarith [(le_abs_self _).trans (h f),sq_nonneg (C - ‖A f‖)]
  obtain ⟨_,⟨u,rfl⟩,hu⟩ := exists_lt_of_lt_csSup (range_nonempty J)
    (sub_lt_self (sSup (range J)) (sq_pos_of_pos hε))
  refine ⟨u,fun f => ?_⟩
  by_cases hz : A f = 0
  · have p : |L f| ≤ 0 := by simpa [hz] using h f
    simpa [hz] using p
  let r := L f - ⟪A u,A f⟫_ℝ
  let t := r / ‖A f‖^2
  have ht : t * ‖A f‖^2 = r := div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz))
  have hs : J (u + t • f) ≤ sSup (range J) := le_csSup hb (mem_range_self (u+t • f))
  dsimp only [J] at hu hs
  rw [map_add,map_smul,smul_eq_mul,map_add,map_smul,norm_add_sq_real,real_inner_smul_right,
    norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at hs
  have p : 2 * t * r - t^2 * ‖A f‖^2 ≤ ε^2 := by
    dsimp only [r]
    linarith only [hu,hs]
  have p' : t * r ≤ ε^2 := by linarith only [p,congrArg (fun a => t*a) ht]
  apply le_of_sq_le_sq _ (mul_nonneg hε.le (norm_nonneg _))
  rw [sq_abs,mul_pow]
  change r^2 ≤ _
  calc
    r^2 = t * r * ‖A f‖^2 := by rw [mul_right_comm,ht,sq]
    _ ≤ _ := mul_le_mul_of_nonneg_right p' (sq_nonneg _)

lemma Regular.compQ {p : Seminorm ℝ (T E)} (hp : Regular p) (e : ι → E) :
    Regular (p.comp (Q e)) where
  isometry a f := by simp only [Seminorm.comp_apply,Q_shift,hp.isometry]
  limit v f := by
    have c (t : ℝ) : Q e (err v t f) = err v t (Q e f) := by
      simp only [err_apply,map_sub,map_add,map_smul,Q_shift,Q_commute]
    simp only [Seminorm.comp_apply,c]
    exact hp.limit v _

def powers (e : ι → E) : ℕ → T E →ₗ[ℝ] T E
  | 0 => LinearMap.id
  | m+1 => (Q e).comp (powers e m)

lemma powers_last (e : ι → E) (m : ℕ) (f : T E) : powers e m (Q e f) = powers e (m+1) f := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change Q e (powers e m (Q e f)) = Q e (powers e (m+1) f)
    rw [ih]

lemma dense_powers {p q : Seminorm ℝ (T E)} (hp : Regular p) (hq : Regular q)
    (e : ι → E) (m : ℕ) (L : DualTest E) (hl : ∀ f, |L f| ≤ p f)
    (im : ∀ f, |L (powers e m f)| ≤ q (powers e m f)) (g : T E) : |L g| ≤ q g := by
  induction m generalizing p q L g with
  | zero => exact im g
  | succ m ih =>
    exact dense_estimate hp hq L hl e (fun f =>
      ih (hp.compQ e) (hq.compQ e) (L.comp (Q e)) (fun a => hl _) im f) g

end
end LocalResolvent

end

section

open Set Filter Function MeasureTheory TestFunctionClass
open scoped ContDiff Topology Distributions InnerProductSpace BigOperators
namespace LocalResolvent
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type} [Fintype ι]
variable [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

variable {e : ι → E} {a : ι → ι → T E} {L : DualTest E} {m : ℕ} {ε : ℝ} {u : T E}

lemma Elliptic.power (h : Elliptic e a L) (k : ℕ) : Elliptic e a (L.comp (powers e k)) := by
  induction k generalizing L with
  | zero => exact h
  | succ k ih => exact ih h.iterate

lemma symmetry (e : ι → E) (f g : T E) :
    ⟪embed (Q e f), embed g⟫_ℝ = ⟪embed f,embed (Q e g)⟫_ℝ := by
  rw [real_inner_comm,energy,energy,real_inner_comm (embed f) (embed g)]
  congr 1
  exact Finset.sum_congr rfl (fun _ _ => real_inner_comm _ _)

def against (u : T E) : DualTest E where
  toFun f := ⟪embed u,embed f⟫_ℝ
  map_add' f g := by rw [map_add,inner_add_right]
  map_smul' c f := by rw [map_smul,real_inner_smul_right];rfl

def Approximates (L : DualTest E) (u : T E) (ε : ℝ) : Prop :=
  ∀ f, |L f - ⟪embed u,embed f⟫_ℝ| ≤ ε * ‖embed f‖

lemma approx_extend (h : LBound L) (e : ι → E) (m : ℕ) (hε : 0 ≤ ε)
    (im : ∀ f, |L (powers e m f) - ⟪embed u,embed (powers e m f)⟫_ℝ| ≤
      ε * ‖embed (powers e m f)‖) : Approximates L u ε := by
  obtain ⟨C,hC,hb⟩ := h
  let p := wnorm e 0 (C+‖embed u‖)
  let q := wnorm e 0 ε
  have p0 (f : T E) : p f = (C+‖embed u‖)*‖embed f‖ := by
    simp [p,wnorm_apply e le_rfl (add_nonneg hC (norm_nonneg _)),weight]
  have q0 (f : T E) : q f = ε * ‖embed f‖ := by
    simp [q,wnorm_apply e le_rfl hε,weight]
  have old (f : T E) : |(L-against u) f| ≤ p f := by
    rw [p0,add_mul]
    exact (abs_sub _ _).trans (add_le_add (hb f) (abs_real_inner_le_norm (embed u) (embed f)))
  have patch (f : T E) : |(L-against u) (powers e m f)| ≤ q (powers e m f) := by
    rw [q0]
    exact im f
  intro f
  rw [←q0]
  exact dense_powers (weight_reg e le_rfl (add_nonneg hC (norm_nonneg _)))
    (weight_reg e le_rfl hε) e m (L-against u) old patch f

lemma approx_exists (h : LBound L) (e : ι → E) (m : ℕ) (hε : 0 < ε) :
    ∃ f, Approximates L (powers e m f) ε := by
  obtain ⟨C,hC,hb⟩ := h
  obtain ⟨u,hu⟩ := approx_dual (embed.comp (powers e m)) (L.comp (powers e m))
    (C := C) (fun f => hb _) hε
  exact ⟨u,approx_extend ⟨C,hC,hb⟩ e m hε.le hu⟩

lemma approx_lower (h : LBound L) (e : ι → E) (hε : 0 ≤ ε)
    (high : Approximates (L.comp (Q e)) (Q e u) ε) : Approximates L u ε := by
  apply approx_extend h e 1 hε
  intro f
  change |L (Q e f) - ⟪embed u,embed (Q e f)⟫_ℝ| ≤ ε * ‖embed (Q e f)‖
  rw [← symmetry]
  exact (high f).trans (mul_le_mul_of_nonneg_left (base_le e f) hε)

lemma approx_all (h : Elliptic e a L) (m : ℕ) (hε : 0 < ε) :
    ∃ f, ∀ k ≤ m, Approximates (L.comp (powers e k)) (powers e k f) ε := by
  obtain ⟨u,hu⟩ := approx_exists (h.power m).bound e m hε
  refine ⟨u,?_⟩
  intro k hk
  induction m, hk using Nat.le_induction with
  | base => exact hu
  | succ m _ ih =>
    apply ih
    apply approx_lower (h.power m).bound e hε.le
    intro f
    rw [LinearMap.comp_apply,LinearMap.comp_apply,powers_last]
    exact hu f

lemma approx_dist {v : T E} {δ : ℝ} (hu : Approximates L u ε) (hv : Approximates L v δ) (hp : 0 ≤ ε+δ) :
    ‖embed (u-v)‖ ≤ ε+δ := by
  have h := (abs_sub _ _).trans (add_le_add (hv (u-v)) (hu (u-v)))
  rw [sub_sub_sub_cancel_left,←inner_sub_left,←map_sub,real_inner_self_eq_norm_sq,
    abs_of_nonneg (sq_nonneg _),←add_mul,add_comm δ] at h
  rcases (norm_nonneg (embed (u-v))).eq_or_lt with p | p
  · exact p ▸ hp
  · rw [sq] at h
    exact le_of_mul_le_mul_right h p

end
end LocalResolvent

end

section

open Set Filter Function MeasureTheory TestFunctionClass
open scoped ContDiff Topology Distributions InnerProductSpace BigOperators
namespace LocalResolvent
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type} [Fintype ι]
variable [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

lemma D_power (v : E) (e : ι → E) (k : ℕ) (f : T E) :
    D v (powers e k f) = powers e k (D v f) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change D v (Q e (powers e k f)) = Q e (powers e k (D v f))
    rw [←Q_commute,ih]

lemma int_test (f : T E) : Integrable f :=
  (smooth f).continuous.integrable_of_hasCompactSupport f.hasCompactSupport

def squares (e : ι → E) : List ι → T E → T E
  | [], f => prod f f
  | i::l, f => squares e l f + squares e l (D (e i) f)

lemma square_integral (e : ι → E) (l : List ι) (f : T E) :
    ∫ x, squares e l f x ≤ 2^l.length * ‖embed (powers e l.length f)‖^2 := by
  induction l generalizing f with
  | nil =>
    change ∫ x, f x * f x ≤ (2:ℝ)^0 * ‖embed f‖^2
    rw [←inner_test,real_inner_self_eq_norm_sq,pow_zero,one_mul]
  | cons i l ih =>
    simp only [squares, List.length_cons,add_apply]
    rw [integral_add (int_test _) (int_test _)]
    have a := ih f
    have b := ih (D (e i) f)
    rw [←D_power] at b
    have h₁ := a.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (base_le e (powers e l.length f)) 2) (by positivity))
    have h₂ := b.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (grad_le e i (powers e l.length f)) 2) (by positivity))
    refine (add_le_add h₁ h₂).trans_eq ?_
    rw [pow_succ,powers,LinearMap.comp_apply]
    ring

lemma line_sobolev (f g : T ℝ) (h : ∀ s, HasDerivAt f (g s) s) (t : ℝ) :
    f t * f t ≤ ∫ s, f s * f s + g s * g s := by
  let F := prod f f
  have k : ContDiff ℝ 1 F := (smooth F).of_le (by decide)
  have d : deriv F = fun s => g s * f s + f s * g s :=
    funext (fun s => ((h s).mul (h s)).deriv)
  have p := HasCompactSupport.integral_Ioi_deriv_eq k F.hasCompactSupport t
  rw [d,← neg_eq_iff_eq_neg,←integral_neg] at p
  have m := (prod_int f f).add (prod_int g g)
  calc
    f t * f t = ∫ s in Ioi t, -(g s * f s + f s * g s) := p.symm
    _ ≤ ∫ s in Ioi t, f s * f s + g s * g s := by
      apply integral_mono ((prod_int g f).add (prod_int f g)).neg.integrableOn m.integrableOn
      intro x
      change -(g x * f x + f x * g x) ≤ f x * f x + g x * g x
      nlinarith [sq_nonneg (f x + g x)]
    _ ≤ _ := integral_mono_measure Measure.restrict_le_self
      (Eventually.of_forall (fun x => by
        change 0 ≤ f x * f x + g x * g x
        nlinarith [sq_nonneg (f x),sq_nonneg (g x)])) m

end
end LocalResolvent

end

section

open Set Filter Function MeasureTheory TestFunctionClass
open scoped ContDiff Topology Distributions InnerProductSpace BigOperators
namespace LocalResolvent
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type} [Fintype ι]

abbrev Rn (n : ℕ) := Fin n → ℝ
def axis {n : ℕ} (i : Fin n) : Rn n := Pi.single i (1 : ℝ)
def order : (n : ℕ) → List (Fin n)
  | 0 => []
  | n+1 => 0 :: (order n).map Fin.succ

lemma length_order (n : ℕ) : (order n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [order,ih]

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

def pull (A : F →L[ℝ] E) (hi : Injective A) (b : E) (f : T E) : T F :=
  ⟨fun x => f (A x + b),(smooth f).comp (A.contDiff.add contDiff_const),
    (shift b f).hasCompactSupport.comp_isClosedEmbedding
      (LinearMap.isClosedEmbedding_of_injective
        (LinearMap.ker_eq_bot.mpr (show Injective A.toLinearMap from hi))),
    Set.subset_univ _⟩

lemma pull_D (A : F →L[ℝ] E) (hi : Injective A) (b : E) (v : F) (f : T E) :
    D v (pull A hi b f) = pull A hi b (D (A v) f) := by
  apply TestFunction.ext
  intro x
  rw [D_apply]
  have h := (diff f (A x + b)).hasFDerivAt.comp x (A.hasFDerivAt.add_const b)
  change fderiv ℝ (f ∘ fun y => A y + b) x v = D (A v) f (A x+b)
  rw [h.fderiv,D_apply]
  rfl

variable {n : ℕ}

def pack (n : ℕ) : (ℝ × Rn n) ≃L[ℝ] Rn (n+1) :=
  (Fin.consLinearEquiv ℝ (fun _ : Fin (n+1) => ℝ)).toContinuousLinearEquiv

def headLin (n : ℕ) : ℝ →L[ℝ] Rn (n+1) :=
  (pack n).toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ ℝ (Rn n))
def tailLin (n : ℕ) : Rn n →L[ℝ] Rn (n+1) :=
  (pack n).toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ ℝ (Rn n))

lemma head_inj (n : ℕ) : Injective (headLin n) :=
  fun _ _ h => congrArg Prod.fst ((pack n).injective h)

lemma tail_inj (n : ℕ) : Injective (tailLin n) :=
  fun _ _ h => congrArg Prod.snd ((pack n).injective h)

lemma pack_eq (t : ℝ) (x : Rn n) : headLin n t + tailLin n x = pack n (t,x) := by
  change pack n (t,0) + pack n (0,x) = _
  rw [←map_add]
  simp

lemma head_one (n : ℕ) : headLin n 1 = axis 0 := by
  change Fin.cons (α := fun _ : Fin (n+1) => ℝ) (1:ℝ) (0 : Rn n) = _
  funext i
  cases i using Fin.cases with
  | zero => simp [axis]
  | succ i => simp [axis]

lemma tail_axis (i : Fin n) : tailLin n (axis i) = axis i.succ := by
  change Fin.cons (α := fun _ : Fin (n+1) => ℝ) (0:ℝ) (axis i) = _
  funext j
  cases j using Fin.cases with
  | zero => simp [axis]
  | succ j => simp [axis,Pi.single_apply]

def row (t : ℝ) (f : T (Rn (n+1))) : T (Rn n) :=
  pull _ (tail_inj n) (headLin n t) f

def col (x : Rn n) (f : T (Rn (n+1))) : T ℝ :=
  pull _ (head_inj n) (tailLin n x) f

lemma row_val (t : ℝ) (f : T (Rn (n+1))) (x : Rn n) : row t f x = f (pack n (t,x)) := by
  change f (tailLin n x + headLin n t) = _
  rw [add_comm (tailLin n x),pack_eq]

lemma col_val (x : Rn n) (f : T (Rn (n+1))) (t : ℝ) : col x f t = f (pack n (t,x)) := by
  change f (headLin n t + tailLin n x) = _
  rw [pack_eq]

lemma row_squares (t : ℝ) (f : T (Rn (n+1))) (l : List (Fin n)) (x : Rn n) :
    squares axis l (row t f) x = squares axis (l.map Fin.succ) f (pack n (t,x)) := by
  induction l generalizing f with
  | nil => simp [squares,row_val]
  | cons i l ih =>
    have h : D (axis i) (row t f) = row t (D (axis i.succ) f) := by
      simp only [row,pull_D,tail_axis]
    simp only [squares,List.map_cons,add_apply,h,ih]

lemma col_deriv (x : Rn n) (f : T (Rn (n+1))) (s : ℝ) :
    HasDerivAt (col x f) (col x (D (axis 0) f) s) s := by
  have h : D 1 (col x f) = col x (D (axis 0) f) := by
    simp only [col,pull_D,head_one]
  rw [←h,D_apply]
  exact (diff _ _).hasFDerivAt.hasDerivAt

end
end LocalResolvent

end

section

open Set Filter Function MeasureTheory TestFunctionClass
open scoped ContDiff Topology Distributions InnerProductSpace BigOperators
namespace LocalResolvent
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type} [Fintype ι]

variable {n : ℕ}

lemma pack_pres (n : ℕ) : MeasurePreserving (pack n)
    ((volume : Measure ℝ).prod (volume : Measure (Rn n))) volume := by
  have q : ⇑(pack n) = ⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm := by
    funext x
    simp only [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,
      Fin.insertNth_zero,Equiv.coe_fn_mk,Fin.zero_succAbove,cast_eq]
    rfl
  rw [q]
  exact (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm

lemma columns (f : T (Rn (n+1))) (x : Rn n) (t : ℝ) :
    f (pack n (t,x)) * f (pack n (t,x)) ≤
      ∫ s, f (pack n (s,x))*f (pack n (s,x)) +
        D (axis 0) f (pack n (s,x)) * D (axis 0) f (pack n (s,x)) := by
  simpa only [col_val] using line_sobolev _ _ (col_deriv x f) t

lemma sobolev_square (f : T (Rn n)) (x : Rn n) :
    f x * f x ≤ ∫ y, squares axis (order n) f y := by
  induction n with
  | zero =>
    rw [volume_pi,Measure.pi_of_empty _ x,integral_dirac]
    exact le_rfl
  | succ n ih =>
    obtain ⟨⟨t,z⟩,rfl⟩ := (pack n).surjective x
    let S := squares axis (order (n+1)) f
    have h := int_test S
    have k := ((pack_pres n).integrable_comp h.aestronglyMeasurable).mpr h
    have p := (pack_pres n).integral_comp (pack n).toHomeomorph.measurableEmbedding S
    change f (pack n (t,z))*f (pack n (t,z)) ≤ ∫ y, S y
    rw [←p]
    refine (columns f z t).trans ?_
    rw [integral_prod (fun p => S (pack n p)) k]
    have a := prod_int (col z f) (col z f)
    have b := prod_int (col z (D (axis 0) f)) (col z (D (axis 0) f))
    simp only [col_val] at a b
    apply integral_mono (a.add b) k.integral_prod_left
    intro s
    have c := add_le_add (ih (row s f) z) (ih (row s (D (axis 0) f)) z)
    rw [←integral_add (int_test _) (int_test _)] at c
    simp only [row_val,row_squares] at c
    exact c

theorem sup_bound (f : T (Rn n)) (x : Rn n) :
    ‖f x‖ ≤ (2:ℝ)^n * ‖embed (powers axis n f)‖ := by
  have h := (sobolev_square f x).trans (square_integral axis (order n) f)
  rw [length_order,←sq] at h
  apply le_of_sq_le_sq _ (by positivity)
  rw [Real.norm_eq_abs,sq_abs,mul_pow]
  exact h.trans (mul_le_mul_of_nonneg_right (by
    exact le_self_pow₀ (one_le_pow₀ (by norm_num)) (by decide)) (sq_nonneg _))

end
end LocalResolvent

end

section

open Set Filter Function MeasureTheory TestFunctionClass
open scoped ContDiff Topology Distributions InnerProductSpace BigOperators
namespace LocalResolvent
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type} [Fintype ι]

variable {n : ℕ}

def Good (u : ℕ → T (Rn n)) : Prop :=
  ∀ k : ℕ, CauchySeq (fun j => embed (powers axis k (u j)))

def eps (j : ℕ) : ℝ := 1 / ((j:ℝ)+1)

lemma eps_pos (j : ℕ) : 0 < eps j := by unfold eps;positivity

lemma eps_lim : Tendsto eps atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

theorem approximate {a : Fin n → Fin n → T (Rn n)} {L : DualTest (Rn n)}
    (h : Elliptic axis a L) :
    ∃ u : ℕ → T (Rn n), Good u ∧ ∀ j, Approximates L (u j) (eps j) := by
  choose u hu using fun m => approx_all h m (eps_pos m)
  refine ⟨u,?_,fun j => hu j 0 (Nat.zero_le _)⟩
  intro k
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.1 (eps_lim.eventually
    (gt_mem_nhds (half_pos hε)))
  refine ⟨max k N,?_⟩
  intro i hi j hj
  have pi := hu i k ((le_max_left _ _).trans hi)
  have pj := hu j k ((le_max_left _ _).trans hj)
  rw [dist_eq_norm,←map_sub]
  exact (approx_dist pi pj (add_nonneg (eps_pos i).le (eps_pos j).le)).trans_lt
    (by linarith [hN i ((le_max_right _ _).trans hi),hN j ((le_max_right _ _).trans hj)])

variable {u : ℕ → T (Rn n)}

lemma Good.derive (h : Good u) (i : Fin n) : Good (fun j => D (axis i) (u j)) := by
  intro k
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp (h (k+1)) ε hε
  refine ⟨N,fun r hr s hs => ?_⟩
  have p := hN r hr s hs
  rw [dist_eq_norm,←map_sub,←map_sub,powers,LinearMap.comp_apply] at p
  rw [dist_eq_norm,←map_sub,←map_sub,←map_sub,←D_power]
  exact (grad_le _ _ _).trans_lt p

lemma Good.uniform (h : Good u) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ r ≥ N, ∀ s ≥ N, ∀ x, dist (u r x) (u s x) < ε := by
  intro ε hε
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp (h n) (ε/2^n) (by positivity)
  refine ⟨N,fun r hr s hs x => ?_⟩
  have p := hN r hr s hs
  rw [dist_eq_norm,←map_sub,←map_sub] at p
  rw [dist_eq_norm]
  exact (sup_bound (u r - u s) x).trans_lt
    (by rw [mul_comm];exact (lt_div_iff₀ (by positivity)).mp p)

lemma Good.converges (h : Good u) :
    ∃ f : Rn n → ℝ, TendstoUniformly (fun j => ⇑(u j)) f atTop := by
  have hc (x : Rn n) : CauchySeq (fun j => u j x) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := h.uniform ε hε
    exact ⟨N,fun r hr s hs => hN r hr s hs x⟩
  choose f hf using fun x => cauchySeq_tendsto_of_complete (hc x)
  refine ⟨f, Metric.tendstoUniformly_iff.mpr ?_⟩
  intro ε hε
  obtain ⟨N,hN⟩ := h.uniform (ε/2) (half_pos hε)
  filter_upwards [eventually_ge_atTop N] with r hr
  intro x
  have z := (hf x).dist (tendsto_const_nhds (x := u r x))
  exact lt_of_le_of_lt (le_of_tendsto z
    ((eventually_ge_atTop N).mono (fun s hs => (hN s hs r hr x).le))) (half_lt_self hε)

end
end LocalResolvent

end

section

open Set Filter Function MeasureTheory TestFunctionClass
open scoped ContDiff Topology Distributions InnerProductSpace BigOperators
namespace LocalResolvent
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type} [Fintype ι]

variable {n : ℕ} {u : ℕ → T (Rn n)} {f : Rn n → ℝ}

def rebuild (n : ℕ) : Rn n →L[ℝ] (Rn n →L[ℝ] ℝ) :=
  LinearMap.toContinuousLinearMap {
    toFun v := ∑ i, v i • (ContinuousLinearMap.proj i : Rn n →L[ℝ] ℝ)
    map_add' v w := by simp [add_smul,Finset.sum_add_distrib]
    map_smul' c v := by simp [Finset.smul_sum,smul_smul] }

lemma basis_directions (v : Rn n) : ∑ i, v i • axis i = v := by
  funext j
  simp [Finset.sum_apply,axis,Pi.single_apply]

lemma rebuild_D (w : T (Rn n)) (x : Rn n) :
    rebuild n (fun i => D (axis i) w x) = fderiv ℝ w x := by
  ext v
  change (∑ i, D (axis i) w x • (ContinuousLinearMap.proj i : Rn n →L[ℝ] ℝ)) v = _
  have q := congrArg (fderiv ℝ w x) (basis_directions v)
  rw [map_sum] at q
  simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.proj_apply,D_apply,smul_eq_mul]
  simpa only [map_smul,smul_eq_mul,mul_comm] using q

lemma vector_uniform {g : Fin n → Rn n → ℝ}
    (h : ∀ i, TendstoUniformly (fun j => ⇑(D (axis i) (u j))) (g i) atTop) :
    TendstoUniformly (fun j x i => D (axis i) (u j) x) (fun x i => g i x) atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  have p : ∀ᶠ j in atTop, ∀ i : Fin n, ∀ x, dist (g i x) (D (axis i) (u j) x) < ε :=
    eventually_all.mpr (fun i => Metric.tendstoUniformly_iff.mp (h i) ε hε)
  exact p.mono (fun j hj x => (dist_pi_lt_iff hε).mpr (fun i => hj i x))

lemma Good.smooth_limit (h : Good u) (hf : TendstoUniformly (fun j => ⇑(u j)) f atTop) :
    ContDiff ℝ ∞ f := by
  rw [contDiff_infty]
  intro m
  induction m generalizing u f with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    exact hf.continuous (Eventually.of_forall (fun j => (smooth (u j)).continuous)).frequently
  | succ m ih =>
    choose g hg using fun i => (h.derive i).converges
    have a := (rebuild n).uniformContinuous.comp_tendstoUniformly (vector_uniform hg)
    let G := fun x => rebuild n (fun i => g i x)
    have b : TendstoUniformly (fun j => fderiv ℝ (u j)) G atTop := by
      simpa only [Function.comp_def,rebuild_D,G] using a
    have p : ∀ x, HasFDerivAt f (G x) x :=
      hasFDerivAt_of_tendstoUniformly b (fun j x => (diff (u j) x).hasFDerivAt)
        hf.tendsto_at
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
    refine ⟨fun x => (p x).differentiableAt,by simp,?_⟩
    rw [show fderiv ℝ f = G from funext fun x => (p x).fderiv]
    exact (rebuild n).contDiff.comp (contDiff_pi.mpr (fun i => ih (h.derive i) (hg i)))

end
end LocalResolvent

end

section

open Set Filter Function MeasureTheory TestFunctionClass
open scoped ContDiff Topology Distributions InnerProductSpace BigOperators
namespace LocalResolvent
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type} [Fintype ι]

variable {n : ℕ}

lemma against_limit {u : ℕ → T (Rn n)} {f : Rn n → ℝ}
    (hf : ContDiff ℝ ∞ f) (p : TendstoUniformly (fun j => ⇑(u j)) f atTop)
    (g : T (Rn n)) :
    Tendsto (fun j => ⟪embed (u j),embed g⟫_ℝ) atTop (𝓝 (∫ x, f x * g x)) := by
  simp_rw [inner_test]
  have a : Integrable (fun x => f x * g x) :=
    (hf.continuous.mul (smooth g).continuous).integrable_of_hasCompactSupport
      g.hasCompactSupport.mul_left
  apply tendsto_integral_filter_of_dominated_convergence
    (fun x => ‖f x * g x‖ + ‖g x‖)
  · exact Eventually.of_forall fun _ => (prod_int _ _).aestronglyMeasurable
  · filter_upwards [Metric.tendstoUniformly_iff.mp p 1 zero_lt_one] with j hj
    exact Eventually.of_forall (fun x => by
      have z := hj x
      rw [dist_eq_norm] at z
      refine (norm_le_norm_add_norm_sub (f x * g x) (u j x * g x)).trans
        (add_le_add le_rfl ?_)
      rw [←sub_mul,norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) z.le)
  · exact a.norm.add (int_test g).norm
  · exact Eventually.of_forall fun x => (p.tendsto_at x).mul_const (g x)

/-- Smoothness of a weak scalar component in a system with a common divergence principal part. -/
theorem smooth_density {a : Fin n → Fin n → T (Rn n)} {L : DualTest (Rn n)}
    (h : Elliptic axis a L) :
    ∃ f : Rn n → ℝ, ContDiff ℝ ∞ f ∧ ∀ g : T (Rn n), L g = ∫ x, f x * g x := by
  obtain ⟨u,hu,hap⟩ := approximate h
  obtain ⟨f,hf⟩ := hu.converges
  have df := hu.smooth_limit hf
  refine ⟨f,df,fun g => ?_⟩
  have t := ((tendsto_const_nhds (x := L g)).sub (against_limit df hf g)).abs
  have p := eps_lim.mul_const ‖embed g‖
  have q := le_of_tendsto_of_tendsto t p (Eventually.of_forall (fun j => hap j g))
  rw [zero_mul,abs_nonpos_iff,sub_eq_zero] at q
  exact q

end
end LocalResolvent

end

section

section
open Set Filter Function MeasureTheory TestFunctionClass
open scoped ContDiff Topology Distributions InnerProductSpace BigOperators
namespace LocalResolvent
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type} [Fintype ι]
variable [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

def mass (u : E → ℝ) (h : MemLp u 2 (volume : Measure E)) : DualTest E where
  toFun f := ⟪h.toLp u,embed f⟫_ℝ
  map_add' f g := by rw [map_add,inner_add_right]
  map_smul' c f := by rw [map_smul,real_inner_smul_right];rfl

lemma mass_apply {u : E → ℝ} (h : MemLp u 2 (volume : Measure E)) (f : T E) :
    mass u h f = ∫ x, u x * f x := by
  change ⟪h.toLp u,embed f⟫_ℝ = _
  rw [L2.inner_def]
  apply integral_congr_ae
  have hf : ⇑(embed f) =ᵐ[volume] f := (test_mem f).coeFn_toLp
  filter_upwards [hf,h.coeFn_toLp] with x hx hy
  rw [hx,hy,Real.inner_apply,mul_comm]

lemma mass_bound {u : E → ℝ} (h : MemLp u 2 (volume : Measure E)) :
    LBound (mass u h) :=
  ⟨‖h.toLp u‖,norm_nonneg _,fun f => abs_real_inner_le_norm _ (embed f)⟩

lemma against_bound (b : T E) : LBound (against b) :=
  ⟨‖embed b‖,norm_nonneg _,fun f => abs_real_inner_le_norm (embed b) (embed f)⟩

lemma product_assoc (a b c : T E) : prod a (prod b c) = prod (prod a b) c := by
  exact TestFunction.ext (fun x => (mul_assoc (a x) (b x) (c x)).symm)

lemma mult_against (b d : T E) : (against b).comp (prod d) = against (prod b d) := by
  ext f
  change ⟪embed b,embed (prod d f)⟫_ℝ = ⟪embed (prod b d),embed f⟫_ℝ
  simp only [inner_test,prod_apply,mul_assoc]

lemma transpose_P (e : ι → E) (a : ι → ι → T E) (b : T E) :
    (against b).comp (P e a) = against (P e (fun i j => a j i) b) := by
  ext f
  change ⟪embed b,embed (P e a f)⟫_ℝ =
    ⟪embed (P e (fun i j => a j i) b),embed f⟫_ℝ
  simp only [P,LinearMap.add_apply,perturb_apply,map_add,inner_add_left,inner_add_right,
    symmetry e b f,map_sum,inner_sum,sum_inner]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [ibp, ←neg_inj, neg_neg, real_inner_comm (embed f) _, ibp,neg_neg]
  simp only [inner_test,prod_apply,mul_comm,mul_left_comm,mul_assoc]

end
end LocalResolvent

end


section
open Set Filter Function MeasureTheory TestFunctionClass
open scoped ContDiff Topology Distributions InnerProductSpace BigOperators
namespace LocalResolvent
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type} [Fintype ι]
variable [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

def Localized (S : DualTest E → Prop) (V : Set E)
    (L : DualTest E) : Prop :=
  (∃ b : T E, L = against b) ∨
  ∃ G, S G ∧ ∃ b : T E, tsupport ⇑b ⊆ V ∧ L = G.comp (prod b)

lemma D_sub (b : T E) (v : E) : tsupport ⇑(D v b) ⊆ tsupport ⇑b := by
  rw [show ⇑(D v b) = fun y => fderiv ℝ b y v from funext (D_apply _ _)]
  exact tsupport_fderiv_apply_subset ℝ v

lemma prod_sub (b d : T E) : tsupport ⇑(prod b d) ⊆ tsupport ⇑b :=
  tsupport_mul_subset_left (f := ⇑b) (g := ⇑d)

lemma localization_mult (S : DualTest E → Prop) (V : Set E) :
    Multipliers (Localized S V) := by
  intro L h d
  rcases h with ⟨b,rfl⟩ | ⟨G,hG,b,s,rfl⟩
  · exact Or.inl ⟨_,mult_against b d⟩
  · refine Or.inr ⟨G,hG,prod b d,(prod_sub _ _).trans s,?_⟩
    ext f
    exact congrArg G (product_assoc _ _ _)

lemma local_bound (S : DualTest E → Prop) (V : Set E) (h : ∀ L, S L → LBound L)
    (L : DualTest E) (hL : Localized S V L) : LBound L := by
  rcases hL with ⟨b,rfl⟩ | ⟨G,hG,b,s,rfl⟩
  · exact against_bound b
  obtain ⟨A,hA,bA⟩ := h _ hG
  obtain ⟨B,bB⟩ := (smooth b).continuous.bounded_above_of_compact_support b.hasCompactSupport
  have hB := (norm_nonneg _).trans (bB 0)
  refine ⟨A*B,mul_nonneg hA hB,fun f => ?_⟩
  rw [mul_assoc]
  exact (bA (prod b f)).trans (mul_le_mul_of_nonneg_left (prod_le b hB bB f) hA)

end
end LocalResolvent

end


section
open Set Filter Function MeasureTheory TestFunctionClass
open scoped ContDiff Topology Distributions InnerProductSpace BigOperators
namespace LocalResolvent
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type} [Fintype ι]

def bracket (L : DualTest E) (b : T E) :
    (T E →ₗ[ℝ] T E) →ₗ[ℝ] DualTest E where
  toFun H := L.comp (H.comp (prod b)) - (L.comp (prod b)).comp H
  map_add' H J := by
    ext f
    simp only [LinearMap.sub_apply,LinearMap.add_apply,LinearMap.comp_apply,map_add]; abel
  map_smul' c H := by
    ext f
    simp only [LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.comp_apply,map_smul,
      RingHom.id_apply,smul_sub]

lemma bracket_apply (L : DualTest E) (b : T E) (H : T E →ₗ[ℝ] T E) (f : T E) :
    bracket L b H f = L (H (prod b f)) - L (prod b (H f)) := rfl

lemma prod_swap (b f : T E) : prod b f = prod f b :=
  TestFunction.ext (fun _ => mul_comm _ _)

variable [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

lemma bracket_term (e : ι → E) {S : DualTest E → Prop} {L : DualTest E} (h : S L)
    {b : T E} {V : Set E} (s : tsupport ⇑b ⊆ V) (i j : ι) (M : T E →ₗ[ℝ] T E)
    (p : ∀ u v, M (prod u v) = prod (M u) v)
    (d : ∀ u : T E, tsupport ⇑(M u) ⊆ tsupport ⇑u) :
    Step e (Localized S V) (bracket L b ((D (e i)).comp (M.comp (D (e j))))) := by
  have r (u v) : M (prod u v) = prod u (M v) := by
    rw [prod_swap u v,p,prod_swap (M v) u]
  let a := M (D (e j) b)
  let c := M (D (e i) b)
  have ca : tsupport ⇑a ⊆ V := (d _).trans ((D_sub _ _).trans s)
  have cc : tsupport ⇑c ⊆ V := (d _).trans ((D_sub _ _).trans s)
  have eq : bracket L b ((D (e i)).comp (M.comp (D (e j)))) =
      L.comp (prod (D (e i) a)) + (L.comp (prod a)).comp (D (e i)) +
        (L.comp (prod c)).comp (D (e j)) := by
    ext f
    simp only [bracket_apply,LinearMap.comp_apply,LinearMap.add_apply]
    rw [leibniz,map_add,p,r b,map_add,leibniz,leibniz,←r (D (e i) b),p]
    simp only [a,c,map_add]; abel
  rw [eq]
  exact ((Step.atom (S := Localized S V)
    (Or.inr ⟨L,h,_,(D_sub _ _).trans ca,rfl⟩)).add
      (Step.grad i (Or.inr ⟨L,h,_,ca,rfl⟩))).add (Step.grad j (Or.inr ⟨L,h,_,cc,rfl⟩))

lemma bracket_step (e : ι → E) (a : ι → ι → T E) {S : DualTest E → Prop}
    {L : DualTest E} (h : S L) {b : T E} {V : Set E} (s : tsupport ⇑b ⊆ V) :
    Step e (Localized S V) (bracket L b (P e a)) := by
  have z : bracket L b LinearMap.id = 0 := by ext f; exact sub_self _
  simp only [P,Q,perturb,map_add,map_sub,map_sum,z]
  refine (Step.zero.sub (Step.sum _ (fun i => ?_))).add
    (Step.sum _ (fun i => Step.sum _ (fun j => ?_)))
  · exact bracket_term e h s i i LinearMap.id (by intros;rfl) (fun _ => Subset.rfl)
  · exact bracket_term e h s i j (prod (a i j)) (product_assoc _) (fun u => by
      rw [prod_swap]; exact prod_sub _ _)

end
end LocalResolvent

end


section
open Set Filter Function MeasureTheory TestFunctionClass
open scoped ContDiff Topology Distributions InnerProductSpace BigOperators
namespace LocalResolvent
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type} [Fintype ι]
variable [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

lemma local_elliptic (e : ι → E) {a : ι → ι → T E} {S : DualTest E → Prop}
    {L : DualTest E} {V : Set E} (ha : Small a) (hl : ∀ G, S G → LBound G)
    (p : ∀ G, S G → ∀ b : T E, tsupport ⇑b ⊆ V →
      Step e (Localized S V) ((G.comp (P e a)).comp (prod b)))
    (h : S L) {b : T E} (s : tsupport ⇑b ⊆ V) :
    Elliptic e a (L.comp (prod b)) := by
  refine ⟨ha,Localized S V,localization_mult _ _,?_,local_bound _ _ hl,Or.inr ⟨L,h,b,s,rfl⟩⟩
  intro G hG
  rcases hG with ⟨c,rfl⟩ | ⟨G,hG,c,sc,rfl⟩
  · exact Step.atom (Or.inl ⟨_,transpose_P _ _ _⟩)
  have eq : (G.comp (prod c)).comp (P e a) =
      (G.comp (P e a)).comp (prod c) - bracket G c (P e a) := by
    ext f
    simp only [LinearMap.comp_apply,LinearMap.sub_apply,bracket_apply,sub_sub_cancel]
  rw [eq]
  exact (p G hG c sc).sub (bracket_step e a hG sc)

lemma cutoff {V : Set E} (s : V ∈ 𝓝 0) :
    ∃ b : T E, tsupport ⇑b ⊆ V ∧ (∀ x, ‖b x‖ ≤ 1) ∧
      ∀ᶠ x in 𝓝 (0:E), b x = 1 := by
  obtain ⟨f,hf,cf,df,_,f0⟩ := exists_contDiff_tsupport_subset (n:=⊤) s
  let b := fun x => Real.smoothTransition (2 * f x)
  have db : ContDiff ℝ ∞ b :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul df)
  have sb : tsupport b ⊆ tsupport f := by
    refine closure_mono (fun x hx => ?_)
    by_contra h
    exact hx (by simp [b,notMem_support.mp h,Real.smoothTransition.zero])
  have cb : HasCompactSupport b := cf.of_isClosed_subset (isClosed_tsupport _) sb
  refine ⟨⟨b,db,cb,Set.subset_univ _⟩,sb.trans hf,fun x => ?_,?_⟩
  · change ‖Real.smoothTransition (2 * f x)‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  · have ev : ∀ᶠ x in 𝓝 (0:E), 1 < 2 * f x :=
      (isOpen_lt continuous_const (continuous_const.mul df.continuous)).eventually_mem (by
        change 1 < 2 * f 0
        rw [f0]; norm_num)
    exact ev.mono fun x h => Real.smoothTransition.one_of_one_le h.le

end
end LocalResolvent

end


section
open Set Filter Function MeasureTheory TestFunctionClass
open scoped ContDiff Topology Distributions InnerProductSpace BigOperators
namespace LocalResolvent
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type} [Fintype ι]

variable [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
variable [DecidableEq ι]

lemma freeze (A : ι → ι → E → ℝ) (dA : ∀ i j, ContDiff ℝ ∞ (A i j))
    (hA : ∀ i j, A i j 0 = if i = j then 1 else 0) {O : Set E} (hO : O ∈ 𝓝 0) :
    ∃ (a : ι → ι → T E) (V : Set E), Small a ∧ V ∈ 𝓝 0 ∧ V ⊆ O ∧
      ∀ i j x, x ∈ V → a j i x = (if i = j then 1 else 0) - A i j x := by
  let n : ℝ := Fintype.card ι
  let B : ℝ := 1 / (4*(n^2+1))
  have pos : 0 < B := by unfold B; positivity
  have bd : n^2 * (2*B) ≤ 1/2 := by
    unfold B
    field_simp
    nlinarith
  let r := fun (i j : ι) x => (if i = j then 1 else 0) - A i j x
  have dr (i j) : ContDiff ℝ ∞ (r i j) := contDiff_const.sub (dA _ _)
  have near : ∀ᶠ x in 𝓝 (0:E), ∀ i j, ‖r i j x‖ < B := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    refine (isOpen_lt (dr i j).continuous.norm continuous_const).mem_nhds ?_
    change ‖r i j 0‖ < B
    simpa [r,hA] using pos
  obtain ⟨b,s,h,ev⟩ := cutoff near
  let a : ι → ι → T E := fun j i =>
    ⟨⇑b * r i j,(smooth b).mul (dr i j),b.hasCompactSupport.mul_right,Set.subset_univ _⟩
  refine ⟨a,O ∩ {x | b x = 1},⟨B,pos,?_,bd⟩,inter_mem hO ev,inter_subset_left,?_⟩
  · intro i j x
    change ‖b x * r j i x‖ ≤ B
    by_cases hx : b x = 0
    · rw [hx,zero_mul,norm_zero]; exact pos.le
    have hb : ‖r j i x‖ < B := s (subset_tsupport _ hx) j i
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (h x)).trans hb.le
  · intro i j x hx
    change b x * r i j x = r i j x
    rw [show b x = 1 from hx.2,one_mul]

end
end LocalResolvent

end


section
open Set Filter Function MeasureTheory TestFunctionClass
open scoped ContDiff Topology Distributions InnerProductSpace BigOperators
namespace LocalResolvent
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type} [Fintype ι]
variable [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

variable [DecidableEq ι]

def flux (e : ι → E) (a : ι → ι → T E) (f : T E) (i j : ι) : T E :=
  (if i = j then D (e i) f else 0) - prod (a j i) (D (e i) f)

lemma flux_sum (e : ι → E) (a : ι → ι → T E) (f : T E) :
    f - P e a f = ∑ i, ∑ j, D (e j) (flux e a f i j) := by
  simp only [flux,map_sub,apply_ite,map_zero,Finset.sum_sub_distrib,Finset.sum_ite_eq,
    Finset.mem_univ,if_true,P,LinearMap.add_apply,Q_apply,perturb_apply]
  rw [Finset.sum_comm (f := fun i j => D (e j) (prod (a j i) (D (e i) f)))]
  abel

lemma operator (e : ι → E) (A : ι → ι → E → ℝ) (a : ι → ι → T E)
    {V : Set E} (ha : ∀ i j x, x ∈ V → a j i x = (if i = j then 1 else 0) - A i j x)
    (f : T E) (hs : tsupport ⇑f ⊆ V) (x : E) :
    let d := fun (i : ι) (g : E → ℝ) (y : E) => fderiv ℝ g y (e i)
    (f - P e a f) x = ∑ i, ∑ j, d j (A i j * d i f) x := by
  intro d
  let ev : T E →+ ℝ := ⟨⟨fun g => g x,rfl⟩,fun _ _ => rfl⟩
  change ev (f - P e a f) = _
  rw [flux_sum,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have eq : ⇑(flux e a f i j) = A i j * d i f := by
    funext y
    have dd : d i f y = D (e i) f y := (D_apply _ _ _).symm
    rw [Pi.mul_apply,dd]
    change (if i = j then D (e i) f else (0:T E)) y - a j i y * D (e i) f y = _
    by_cases h : y ∈ V
    · rw [ha _ _ _ h]
      by_cases ne : i = j
      · rw [if_pos ne,if_pos ne]; ring
      · rw [if_neg ne,if_neg ne]
        change (0:ℝ) - _ = _
        ring
    · have z : D (e i) f y = 0 := notMem_support.mp fun hn =>
        h (hs (D_sub _ _ (subset_tsupport _ hn)))
      by_cases ne : i = j
      · rw [if_pos ne,z]; ring
      · rw [if_neg ne,z]
        change (0:ℝ) - _ = _
        ring
  change D (e j) (flux e a f i j) x = _
  rw [D_apply,eq]

end
end LocalResolvent

end

end

section

open MeasureTheory Set Function Filter TestFunctionClass LocalResolvent
open scoped ContDiff Topology BigOperators ENNReal InnerProductSpace Distributions
namespace SystemRegularity
noncomputable section

variable {n : ℕ} {S : DualTest (Rn n) → Prop} {V : Set (Rn n)}
  {a : Fin n → Fin n → T (Rn n)}

lemma system_step {L K : DualTest (Rn n)} {H : Fin n → DualTest (Rn n)}
    (l : S L) (k : S K) (h : ∀ i, S (H i)) {G : Rn n → ℝ} (dG : ContDiff ℝ ∞ G)
    (eq : ∀ f : T (Rn n), tsupport ⇑f ⊆ V →
      L (f - P axis a f) + K f + ∑ i, H i (D (axis i) f) = ∫ x, G x * f x)
    (b : T (Rn n)) (s : tsupport ⇑b ⊆ V) :
    Step axis (Localized S V) ((L.comp (P axis a)).comp (prod b)) := by
  let c : T (Rn n) := ⟨G * ⇑b,dG.mul (smooth b),b.hasCompactSupport.mul_left,Set.subset_univ _⟩
  let R (i : Fin n) := (H i).comp (prod (D (axis i) b)) +
    ((H i).comp (prod b)).comp (D (axis i))
  have z : (L.comp (P axis a)).comp (prod b) = L.comp (prod b) + K.comp (prod b) +
      (∑ i, R i) - against c := by
    ext f
    have t := eq (prod b f) ((prod_sub _ _).trans s)
    have a' : against c f = ∫ x, G x * prod b f x := by
      change ⟪embed c,embed f⟫_ℝ = _
      rw [inner_test]
      exact integral_congr_ae (Eventually.of_forall fun x => mul_assoc (G x) (b x) (f x))
    rw [map_sub] at t
    simp only [LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.sum_apply,
      a',←t]
    have e (i : Fin n) : R i f = H i (D (axis i) (prod b f)) := by
      rw [leibniz,map_add]
      rfl
    simp_rw [e]
    abel
  rw [z]
  have m (i) : Step axis (Localized S V) (R i) :=
    (Step.atom (Or.inr ⟨_,h i,_,(D_sub _ _).trans s,rfl⟩)).add
      (Step.grad i (Or.inr ⟨_,h i,b,s,rfl⟩))
  exact (((Step.atom (Or.inr ⟨_,l,b,s,rfl⟩)).add (Step.atom (Or.inr ⟨_,k,b,s,rfl⟩))).add
    (Step.sum _ m)).sub (Step.atom (Or.inl ⟨c,rfl⟩))

theorem local_system (ha : Small a) (hl : ∀ G, S G → LBound G)
    (p : ∀ L, S L → ∃ K, S K ∧ ∃ H : Fin n → DualTest (Rn n), (∀ i, S (H i)) ∧
      ∃ G : Rn n → ℝ, ContDiff ℝ ∞ G ∧ ∀ f : T (Rn n), tsupport ⇑f ⊆ V →
      L (f - P axis a f) + K f + ∑ i, H i (D (axis i) f) = ∫ x, G x * f x)
    {b : T (Rn n)} (s : tsupport ⇑b ⊆ V) (L) (h : S L) :
    ∃ g : Rn n → ℝ, ContDiff ℝ ∞ g ∧ ∀ f : T (Rn n), L (prod b f) = ∫ x, g x * f x := by
  apply smooth_density (L:=L.comp (prod b)) (a:=a)
  refine local_elliptic axis ha hl ?_ h s
  intro M m u du
  obtain ⟨K,k,H,d,G,dG,e⟩ := p M m
  exact system_step m k d dG e u du

end
end SystemRegularity

end

section

open MeasureTheory Set Function Filter TestFunctionClass LocalResolvent
open scoped ContDiff Topology BigOperators ENNReal InnerProductSpace Distributions
namespace SystemRegularity
noncomputable section
variable {E V I J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype I] [Fintype J]
  {n : ℕ} {x : E} {X : Set E} {a : E → V} {p : E → E →L[ℝ] E}
  {e : I → E} {r : E → Rn n} {φ : E → ℝ} {b : J → V →L[ℝ] ℝ}
  {L : (E → V) → (E → V)} {Q : E → V →ₗ[ℝ] V}
open JetEstimate

def scaled (φ : E → ℝ) (a : E → V) (x : E) := φ x • a x

lemma scale_sm (d : ContDiff ℝ ∞ φ) (s : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ (scaled φ a) := d.smul s

lemma deriv_scaled (p : E → E →L[ℝ] E) (d : ContDiff ℝ ∞ φ) (s : ContDiff ℝ ∞ a) (v : E) :
    JetEstimate.D p (scaled φ a) v =
      scaled φ (JetEstimate.D p a v) + scaled (JetEstimate.D p φ v) a := by
  funext x
  have h := ((d.differentiable (by simp) x).hasFDerivAt.smul
    (s.differentiable (by simp) x).hasFDerivAt).fderiv
  exact DFunLike.congr_fun h (p x v)

lemma flat_scale (dp : ContDiff ℝ ∞ p) (d : ContDiff ℝ ∞ φ)
    (s : ContDiff ℝ ∞ a) (z : φ x = 0) (dz : fderiv ℝ φ x = 0) (e : I → E) :
    (∀ v, fderiv ℝ (scaled φ a) x (p x v) = 0) ∧
    lap e p (scaled φ a) x = lap e p φ x • a x := by
  have k (v) : JetEstimate.D p φ v x = 0 := by rw [JetEstimate.D,dz];rfl
  constructor
  · intro v
    change JetEstimate.D p (scaled φ a) v x = 0
    rw [deriv_scaled p d s]
    simp only [Pi.add_apply,scaled,z,k,zero_smul,add_zero]
  · unfold lap
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [deriv_scaled p d s]
    have ad {u v : E → V} (du : ContDiff ℝ ∞ u) (dv : ContDiff ℝ ∞ v) :
        JetEstimate.D p (u + v) (e i) = JetEstimate.D p u (e i) + JetEstimate.D p v (e i) := by
      simpa only [one_smul] using d_lin p (e i) _ _ du dv 1
    rw [ad (scale_sm d (d_smooth dp s _)) (scale_sm (d_smooth dp d _) s),
      deriv_scaled p d (d_smooth dp s _),deriv_scaled p (d_smooth dp d _) s]
    simp only [Pi.add_apply,scaled,z,k,zero_smul,zero_add]

def rem (f : T (Rn n)) (y z : Rn n) :=
  f z - fderiv ℝ f y z - (f y - fderiv ℝ f y y)

lemma rem_sm (f : T (Rn n)) (y : Rn n) : ContDiff ℝ ∞ (rem f y) :=
  ((smooth f).sub (fderiv ℝ f y).contDiff).sub contDiff_const

lemma rem_diff (f : T (Rn n)) (y : Rn n) :
    fderiv ℝ (rem f y) = fun z => fderiv ℝ f z - fderiv ℝ f y := by
  funext z
  exact ((((diff f z).hasFDerivAt.sub (fderiv ℝ f y).hasFDerivAt).sub_const _).fderiv)

lemma rem_diff2 (f : T (Rn n)) (y : Rn n) :
    fderiv ℝ (fderiv ℝ (rem f y)) y = fderiv ℝ (fderiv ℝ f) y := by
  rw [rem_diff]
  exact ((((smooth f).fderiv_right (m:=∞) (by simp)).differentiable (by simp)
    y).hasFDerivAt.sub_const _).fderiv

end
end SystemRegularity

end

section

open MeasureTheory Set Function Filter TestFunctionClass LocalResolvent
open scoped ContDiff Topology BigOperators ENNReal InnerProductSpace Distributions
namespace SystemRegularity
noncomputable section
variable {E V I J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype I] [Fintype J]
  {n : ℕ} {x : E} {X : Set E} {a : E → V} {p : E → E →L[ℝ] E}
  {e : I → E} {r : E → Rn n} {φ : E → ℝ} {b : J → V →L[ℝ] ℝ}
  {L : (E → V) → (E → V)} {Q : E → V →ₗ[ℝ] V}
open JetEstimate

lemma pull_zero (f : T (Rn n)) (dr : ContDiff ℝ ∞ r) (x : E) :
    fderiv ℝ (rem f (r x) ∘ r) x = 0 := by
  rw [fderiv_comp x ((rem_sm _ _).differentiable (by simp) _) (dr.differentiable (by simp) _)]
  simp only [rem_diff,sub_self]
  rfl

lemma pull_jet (dp : ContDiff ℝ ∞ p) (dr : ContDiff ℝ ∞ r)
    (f : T (Rn n)) (x v : E) :
    let q := rem f (r x) ∘ r
    let y := JetEstimate.D p r v x
    JetEstimate.D p (JetEstimate.D p q v) v x = fderiv ℝ (fderiv ℝ f) (r x) y y := by
  intro q y
  let h := rem f (r x)
  have sh := rem_sm f (r x)
  have dh : fderiv ℝ (rem f (r x)) (r x) = 0 := by simp only [rem_diff,sub_self]
  have cl : JetEstimate.D p q v = fun z => fderiv ℝ h (r z) (JetEstimate.D p r v z) := by
    funext z
    change fderiv ℝ (h ∘ r) z (p z v) = _
    rw [fderiv_comp z (sh.differentiable (by simp) _) (dr.differentiable (by simp) _)]
    rfl
  have a := (sh.fderiv_right (m:=∞) (by simp)).differentiable (by simp) (r x)
  have c := dr.differentiable (by simp) x
  rw [cl]
  change fderiv ℝ (fun z => ((fderiv ℝ h) ∘ r) z (JetEstimate.D p r v z)) x (p x v) = _
  rw [fderiv_clm_apply (a.comp x c) ((d_smooth dp dr _).differentiable (by simp) x),
    fderiv_comp x a c]
  simp only [_root_.add_apply,comp_apply,dh,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply,_root_.zero_apply,zero_add]
  change fderiv ℝ (fderiv ℝ (rem f (r x))) (r x) y y = _
  rw [rem_diff2]

lemma two_sum (f : T (Rn n)) (y v : Rn n) :
    fderiv ℝ (fderiv ℝ f) y v v =
      ∑ i, ∑ j, (v i * v j) * LocalResolvent.D (axis j) (LocalResolvent.D (axis i) f) y := by
  let A := fderiv ℝ (fderiv ℝ f) y
  have s (x) : A x v = ∑ i, v i * A x (axis i) := by
    conv_lhs => rw [←basis_directions v,map_sum]
    simp only [map_smul,smul_eq_mul]
  change A v v = _
  rw [s]
  refine Finset.sum_congr rfl fun i _ => ?_
  have t : A v (axis i) = ∑ j, v j * A (axis j) (axis i) := by
    conv_lhs => rw [←basis_directions v,map_sum]
    simp only [map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul]
  rw [t,Finset.mul_sum]
  simp only [DD_apply,mul_assoc,A]

def matrix (p : E → E →L[ℝ] E) (e : I → E) (r : E → Rn n) (i j : Fin n) (x : E) :=
  ∑ k, JetEstimate.D p r (e k) x i * JetEstimate.D p r (e k) x j

lemma lap_rem (dp : ContDiff ℝ ∞ p) (dr : ContDiff ℝ ∞ r)
    (e : I → E) (f : T (Rn n)) (x : E) :
    lap e p (rem f (r x) ∘ r) x =
      ∑ i, ∑ j, matrix p e r i j x *
        LocalResolvent.D (axis j) (LocalResolvent.D (axis i) f) (r x) := by
  unfold lap
  simp_rw [pull_jet dp dr f x,two_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  simp only [matrix,Finset.sum_mul]

end
end SystemRegularity

end

section

open MeasureTheory Set Function Filter TestFunctionClass LocalResolvent
open scoped ContDiff Topology BigOperators ENNReal InnerProductSpace Distributions
namespace SystemRegularity
noncomputable section
variable {E V I J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype I] [Fintype J]
  {n : ℕ} {x : E} {X : Set E} {a : E → V} {p : E → E →L[ℝ] E}
  {e : I → E} {r : E → Rn n} {φ : E → ℝ} {b : J → V →L[ℝ] ℝ}
  {L : (E → V) → (E → V)} {Q : E → V →ₗ[ℝ] V}
open JetEstimate

def Section (X : Set E) (Q : E → V →ₗ[ℝ] V) (a : E → V) :=
  ContDiff ℝ ∞ a ∧ ∀ x ∈ X, Q x (a x) = a x

lemma Section.scale (s : Section X Q a) (d : ContDiff ℝ ∞ φ) : Section X Q (scaled φ a) :=
  ⟨scale_sm d s.1,fun x mx => by rw [scaled,map_smul,s.2 x mx]⟩

lemma Section.sub {c : E → V} (s : Section X Q a) (t : Section X Q c) : Section X Q (a-c) :=
  ⟨s.1.sub t.1,fun x mx => by rw [Pi.sub_apply,map_sub,s.2 x mx,t.2 x mx]⟩

lemma Section.add {c : E → V} (s : Section X Q a) (t : Section X Q c) : Section X Q (a+c) :=
  ⟨s.1.add t.1,fun x mx => by rw [Pi.add_apply,map_add,s.2 x mx,t.2 x mx]⟩

lemma Section.sum {α : Type} {z : α → E → V} (t : Finset α)
    (s : ∀ i, Section X Q (z i)) : Section X Q (∑ i ∈ t, z i) := by
  refine ⟨?_,fun x mx => ?_⟩
  · simp only [← show (fun x => ∑ i ∈ t, z i x) = ∑ i ∈ t, z i from
      funext fun x => (Finset.sum_apply x t z).symm]
    exact ContDiff.sum fun i _ => (s i).1
  · simp only [Finset.sum_apply,map_sum,fun i => (s i).2 x mx]

structure Acts (X : Set E) (Q : E → V →ₗ[ℝ] V) (p : E → E →L[ℝ] E) (e : I → E)
    (L : (E → V) → (E → V)) : Prop where
  dp : ContDiff ℝ ∞ p
  lin : SmoothLinear L
  pres : ∀ a, Section X Q a → Section X Q (L a)
  jet : ∀ f, ContDiff ℝ ∞ f → ∀ x ∈ X, f x = 0 → (∀ v, fderiv ℝ f x (p x v) = 0) →
    L f x = Q x (lap e p f x)

variable {A : Acts X Q p e L}

lemma scale_add {c : E → V} (lin : SmoothLinear L) (d : ContDiff ℝ ∞ a)
    (u : ContDiff ℝ ∞ c) : L (a+c) = L a + L c := by
  simpa using lin _ _ d u 1

lemma smooth_sum {α : Type} {z : α → E → V} (t : Finset α)
    (s : ∀ i, ContDiff ℝ ∞ (z i)) : ContDiff ℝ ∞ (∑ i ∈ t, z i) := by
  rw [show (∑ i ∈ t, z i) = fun x => ∑ i ∈ t, z i x from funext fun x => Finset.sum_apply x t z]
  exact ContDiff.sum fun i _ => s i

lemma sum_lin {α : Type} {z : α → E → V} (lin : SmoothLinear L) (t : Finset α)
    (s : ∀ i, ContDiff ℝ ∞ (z i)) : L (∑ i ∈ t, z i) = ∑ i ∈ t, L (z i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [lin.zero]
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,scale_add lin (s _) (smooth_sum t s),ih]

lemma Acts.flat (A : Acts X Q p e L) (s : Section X Q a) (mx : x ∈ X)
    (d : ContDiff ℝ ∞ φ) (h : φ x = 0) (k : fderiv ℝ φ x = 0) :
    L (scaled φ a) x = lap e p φ x • a x := by
  obtain ⟨z,l⟩ := flat_scale A.dp d s.1 h k e
  rw [A.jet _ (scale_sm d s.1) _ mx (by rw [scaled,h,zero_smul]) z,l,map_smul,s.2 x mx]

end
end SystemRegularity

end

section

open MeasureTheory Set Function Filter TestFunctionClass LocalResolvent
open scoped ContDiff Topology BigOperators ENNReal InnerProductSpace Distributions
namespace SystemRegularity
noncomputable section
variable {E V I J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype I] [Fintype J]
  {n : ℕ} {x : E} {X : Set E} {a : E → V} {p : E → E →L[ℝ] E}
  {e : I → E} {r : E → Rn n} {φ : E → ℝ} {b : J → V →L[ℝ] ℝ}
  {L : (E → V) → (E → V)} {Q : E → V →ₗ[ℝ] V}
open JetEstimate

def part (i : Fin n) := LocalResolvent.D (axis i)
def coord (r : E → Rn n) (i : Fin n) (x : E) := r x i

lemma dcoord (dr : ContDiff ℝ ∞ r) (i : Fin n) : ContDiff ℝ ∞ (coord r i) :=
  (contDiff_apply ℝ ℝ i).comp dr

lemma eval_deriv (f : T (Rn n)) (y v : Rn n) :
    fderiv ℝ f y v = ∑ i, part i f y * v i := by
  conv_lhs => rw [←basis_directions v,map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul,part,D_apply,smul_eq_mul,mul_comm]

lemma expand (r : E → Rn n) (a : E → V) (f : T (Rn n)) (y : Rn n) :
    scaled (⇑f ∘ r) a =
      scaled (rem f y ∘ r) a + (f y - fderiv ℝ f y y) • a +
        ∑ i, part i f y • scaled (coord r i) a := by
  funext x
  simp only [scaled,comp_apply,rem,Pi.add_apply,Pi.smul_apply,Finset.sum_apply,coord,
    smul_smul,←Finset.sum_smul,←eval_deriv]
  simp only [sub_smul]
  abel

def comm (L : (E → V) → E → V) (r : E → Rn n) (a : E → V) (i : Fin n) :=
  L (scaled (coord r i) a) - scaled (coord r i) (L a)

def second (A : Fin n → Fin n → ℝ) (f : T (Rn n)) (y : Rn n) :=
  ∑ i, ∑ j, A i j * part j (part i f) y

lemma Acts.apply_product (H : Acts X Q p e L) (s : Section X Q a) (dr : ContDiff ℝ ∞ r)
    (f : T (Rn n)) (mx : x ∈ X) :
    L (scaled (⇑f ∘ r) a) x =
      second (fun i j => matrix p e r i j x) f (r x) • a x +
        f (r x) • L a x + ∑ i, part i f (r x) • comm L r a i x := by
  let y := r x
  let z := rem f y ∘ r
  let c := f y - fderiv ℝ f y y
  have dz : ContDiff ℝ ∞ z := (rem_sm _ _).comp dr
  have w := H.flat s mx dz (show z x = 0 from sub_self _) (pull_zero f dr x)
  have dp (i : Fin n) := scale_sm (dcoord dr i) s.1
  have dc (i : Fin n) : ContDiff ℝ ∞ (part i f y • scaled (coord r i) a) :=
    (dp i).const_smul _
  rw [expand _ _ _ y]
  change L (scaled z a + c • a + ∑ i, part i f y • scaled (coord r i) a) x = _
  rw [scale_add (a:=scaled z a + c • a) H.lin ((scale_sm dz s.1).add (s.1.const_smul c)) (smooth_sum _ dc),
    scale_add (c:=c • a) H.lin (scale_sm dz s.1) (s.1.const_smul c),H.lin.smul s.1,sum_lin H.lin _ dc]
  simp only [Pi.add_apply,Pi.smul_apply,Finset.sum_apply,H.lin.smul (dp _),w]
  have l : lap e p z x = second (fun i j => matrix p e r i j x) f (r x) :=
    lap_rem H.dp dr e f x
  rw [l]
  simp only [c,y,eval_deriv,comm,Pi.sub_apply,scaled,coord,smul_sub,sub_smul,smul_smul,
    Finset.sum_smul,Finset.sum_sub_distrib]
  abel

end
end SystemRegularity

end

section

open MeasureTheory Set Function Filter TestFunctionClass LocalResolvent
open scoped ContDiff Topology BigOperators ENNReal InnerProductSpace Distributions
namespace SystemRegularity
noncomputable section
variable {E V I J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype I] [Fintype J]
  {n : ℕ} {x : E} {X : Set E} {a : E → V} {p : E → E →L[ℝ] E}
  {e : I → E} {r : E → Rn n} {φ : E → ℝ} {b : J → V →L[ℝ] ℝ}
  {L : (E → V) → (E → V)} {Q : E → V →ₗ[ℝ] V}
open JetEstimate

variable {B : Fin n → Fin n → Rn n → ℝ} {O : Set (Rn n)}
  {F : Fin n → Fin n → T (Rn n)}

def drift (B : Fin n → Fin n → Rn n → ℝ) (i : Fin n) (y : Rn n) :=
  ∑ j, fderiv ℝ (B i j) y (axis j)

lemma drift_sm (d : ∀ i j, ContDiff ℝ ∞ (B i j)) (i) : ContDiff ℝ ∞ (drift B i) :=
  ContDiff.sum fun _ _ => ((d _ _).fderiv_right (by simp)).clm_apply contDiff_const

lemma matrix_sm (dp : ContDiff ℝ ∞ p) (e : I → E) (dr : ContDiff ℝ ∞ r) (i j : Fin n) :
    ContDiff ℝ ∞ (matrix p e r i j) :=
  ContDiff.sum fun _ _ => (dcoord (d_smooth dp dr _) i).mul (dcoord (d_smooth dp dr _) j)

lemma div_split (d : ∀ i j, ContDiff ℝ ∞ (B i j))
    (ha : ∀ i j y, y ∈ O → F j i y = (if i = j then 1 else 0) - B i j y)
    (f : T (Rn n)) (sf : tsupport ⇑f ⊆ O) (y : Rn n) :
    (f - LocalResolvent.P axis F f) y = second (fun i j => B i j y) f y +
      ∑ i, part i f y * drift B i y := by
  rw [operator axis B F ha f sf y]
  unfold second drift
  simp only [←Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  have r : (fun z => fderiv ℝ f z (axis i)) = ⇑(part i f) := (funext (D_apply _ _)).symm
  rw [r,fderiv_mul ((d i j).differentiable (by simp) _) (diff (part i f) _)]
  change B i j y * fderiv ℝ (part i f) y (axis j) + _ = _
  exact congrArg (fun v => B i j y * v + part i f y * fderiv ℝ (B i j) y (axis j))
    (D_apply (axis j) (part i f) y).symm

def err (L : (E → V) → (E → V)) (r : E → Rn n) (B : Fin n → Fin n → Rn n → ℝ)
    (a : E → V) (i : Fin n) :=
  comm L r a i - scaled (drift B i ∘ r) a

lemma Acts.err_mem (H : Acts X Q p e L) (s : Section X Q a) (dr : ContDiff ℝ ∞ r)
    (d : ∀ i j, ContDiff ℝ ∞ (B i j)) (i : Fin n) :
    Section X Q (err L r B a i) :=
  ((H.pres _ (s.scale (dcoord dr i))).sub ((H.pres _ s).scale (dcoord dr i))).sub
    (s.scale ((drift_sm d i).comp dr))

lemma Acts.div_product (H : Acts X Q p e L) (s : Section X Q a) (dr : ContDiff ℝ ∞ r)
    (d : ∀ i j, ContDiff ℝ ∞ (B i j))
    (ha : ∀ i j y, y ∈ O → F j i y = (if i = j then 1 else 0) - B i j y)
    (f : T (Rn n)) (sf : tsupport ⇑f ⊆ O) (mx : x ∈ X)
    (val : ∀ i j, matrix p e r i j x = B i j (r x)) :
    L (scaled (⇑f ∘ r) a) x = (f - LocalResolvent.P axis F f) (r x) • a x +
      f (r x) • L a x + ∑ i, part i f (r x) • err L r B a i x := by
  rw [H.apply_product s dr f mx,div_split d ha f sf]
  simp only [val,err,Pi.sub_apply,scaled,comp_apply,add_smul,Finset.sum_smul,
    smul_sub,smul_smul,Finset.sum_sub_distrib]
  abel

end
end SystemRegularity

end

section

open MeasureTheory Set Function Filter TestFunctionClass LocalResolvent
open scoped ContDiff Topology BigOperators ENNReal InnerProductSpace Distributions
namespace SystemRegularity
noncomputable section
variable {E V I J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype I] [Fintype J]
  {n : ℕ} {x : E} {X : Set E} {a : E → V} {p : E → E →L[ℝ] E}
  {e : I → E} {r : E → Rn n} {φ : E → ℝ} {b : J → V →L[ℝ] ℝ}
  {L : (E → V) → (E → V)} {Q : E → V →ₗ[ℝ] V}
open JetEstimate
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [IsFiniteMeasure μ] {l : (E → V) →ₗ[ℝ] ℝ}
  {U : ScalarMoments.Chart μ X p n} {u : E → V}

structure Weak (μ : Measure E) (X : Set E) (Q : E → V →ₗ[ℝ] V) (p : E → E →L[ℝ] E)
    (e : I → E) (L : (E → V) → (E → V)) (b : J → V →L[ℝ] ℝ)
    (l : (E → V) →ₗ[ℝ] ℝ) (u : E → V) : Prop extends Acts X Q p e L where
  cp : IsCompact X
  car : ∀ᵐ x ∂μ, x ∈ X
  bound : ∃ C : ℝ, ∀ f, Section X Q f → (l f)^2 ≤ C * ∫ x, size b (f x) ∂μ
  src : Section X Q u
  test : ∀ f, Section X Q f → l (L f) = ∫ x, pairing b (u x) (f x) ∂μ

lemma Weak.equal (H : Weak μ X Q p e L b l u) {c : E → V}
    (s : Section X Q a) (t : Section X Q c) (h : EqOn a c X) : l a = l c := by
  obtain ⟨C,est⟩ := H.bound
  have z : (∫ x, size b ((a-c) x) ∂μ) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [H.car] with x hx
    simp only [Pi.sub_apply,h hx,sub_self,size_eq,map_zero,zero_pow (by decide : 2 ≠ 0),
      Finset.sum_const_zero,Pi.zero_apply]
  have f := est _ (s.sub t)
  rw [z,mul_zero,map_sub] at f
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm f (sq_nonneg _)))

lemma focus (U : ScalarMoments.Chart μ X p n) (cp : IsCompact X) (car : ∀ᵐ x ∂μ, x ∈ X)
    {g : E → ℝ} (dg : Continuous g) (h : ∀ x ∈ X, x ∉ U.V → g x = 0) :
    (∫ x, g x ∂μ) = ∫ y in U.U, U.w y * g (U.g y) := by
  rw [←U.change U.op.measurableSet Subset.rfl (ScalarMoments.int_of_compact cp car dg),
    ←integral_indicator (U.window_meas U.op.measurableSet)]
  apply integral_congr_ae
  filter_upwards [car] with x hx
  by_cases m : x ∈ U.V
  · exact (indicator_of_mem (show x ∈ U.window U.U from ⟨m,(U.right _ ⟨hx,m⟩).1⟩) g).symm
  · rw [indicator_of_notMem (show x ∉ U.window U.U from fun z => m z.1),h x hx m]

structure Shield (U : ScalarMoments.Chart μ X p n) where
  χ : E → ℝ
  smooth : ContDiff ℝ ∞ χ
  sub : tsupport χ ⊆ U.V
  one : ∀ᶠ z in 𝓝 (U.g 0), χ z = 1

def localize (U : ScalarMoments.Chart μ X p n) (B : Shield U)
    (a : E → V) (f : T (Rn n)) :=
  scaled (fun x => B.χ x * f (U.r x)) a

lemma localize_mem (B : Shield U) (s : Section X Q a) (f : T (Rn n)) :
    Section X Q (localize U B a f) :=
  s.scale (B.smooth.mul ((smooth f).comp U.dr))

def component (l : (E → V) →ₗ[ℝ] ℝ) (B : Shield U) (a : E → V) : DualTest (Rn n) where
  toFun f := l (localize U B a f)
  map_add' f g := by
    rw [←map_add]
    congr 1
    funext x
    change (B.χ x * (f (U.r x) + g (U.r x))) • a x = _
    rw [mul_add,add_smul]
    rfl
  map_smul' c f := by
    rw [RingHom.id_apply,←map_smul]
    congr 1
    funext x
    change (B.χ x * (c * f (U.r x))) • a x = c • (B.χ x * f (U.r x)) • a x
    rw [mul_left_comm,smul_smul]

lemma local_zero (B : Shield U) (a : E → V) (f : T (Rn n)) (h : x ∉ U.V) :
    localize U B a f x = 0 := by
  have z : B.χ x = 0 := notMem_support.mp (fun t => h (B.sub (subset_tsupport _ t)))
  simp only [localize,scaled,z,zero_mul,zero_smul]

end
end SystemRegularity

end

section

open MeasureTheory Set Function Filter TestFunctionClass LocalResolvent
open scoped ContDiff Topology BigOperators ENNReal InnerProductSpace Distributions
namespace SystemRegularity
noncomputable section
variable {E V I J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype I] [Fintype J]
  {n : ℕ} {x : E} {X : Set E} {a : E → V} {p : E → E →L[ℝ] E}
  {e : I → E} {r : E → Rn n} {φ : E → ℝ} {b : J → V →L[ℝ] ℝ}
  {L : (E → V) → (E → V)} {Q : E → V →ₗ[ℝ] V}
open JetEstimate
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [IsFiniteMeasure μ] {l : (E → V) →ₗ[ℝ] ℝ}
  {U : ScalarMoments.Chart μ X p n} {u : E → V}

lemma Weak.component_bound (H : Weak μ X Q p e L b l u) (B : Shield U)
    (s : Section X Q a) : LBound (component l B a) := by
  obtain ⟨C,est⟩ := H.bound
  let d := fun x => U.w (U.r x) * B.χ x ^ 2 * size b (a x)
  have dd : Continuous d :=
    ((U.dw.continuous.comp U.dr.continuous).mul (B.smooth.continuous.pow 2)).mul
      (cont_size b s.1.continuous)
  obtain ⟨A,hA⟩ := H.cp.exists_bound_of_continuousOn dd.continuousOn
  refine ⟨Real.sqrt (|C| * |A|),Real.sqrt_nonneg _,fun f => ?_⟩
  have loc := localize_mem B s f
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [sq_abs,mul_pow,Real.sq_sqrt (by positivity),mul_assoc]
  refine (est _ loc).trans ((mul_le_mul_of_nonneg_right (le_abs_self C)
    (integral_nonneg (fun x => nn _ _))).trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)))
  rw [focus U H.cp H.car (cont_size b loc.1.continuous) (by
    intro x _ h
    simp [local_zero B a f h,size_eq]),←real_inner_self_eq_norm_sq,inner_test,
    ←integral_const_mul]
  refine le_trans ?_ (setIntegral_le_integral (s:=U.U) ((prod_int f f).const_mul |A|)
    (Eventually.of_forall fun y => mul_nonneg (abs_nonneg _) (mul_self_nonneg _)))
  refine integral_mono_of_nonneg ?_ ((prod_int f f).const_mul |A|).integrableOn ?_
  · filter_upwards [ae_restrict_mem U.op.measurableSet] with y hy
    exact mul_nonneg (U.pos _ hy).le (nn b (localize U B a f (U.g y)))
  · filter_upwards [ae_restrict_mem U.op.measurableSet] with y hy
    have k : d (U.g y) ≤ |A| := (le_abs_self _).trans (by
      rw [←Real.norm_eq_abs]
      exact (hA _ (U.inside y hy).1).trans (le_abs_self _))
    simp only [d,U.left y hy] at k
    simp only [localize,scaled,size_smul,U.left y hy]
    convert mul_le_mul_of_nonneg_right k (mul_self_nonneg (f y)) using 1
    ring

end
end SystemRegularity

end

section

open MeasureTheory Set Function Filter TestFunctionClass LocalResolvent
open scoped ContDiff Topology BigOperators ENNReal InnerProductSpace Distributions
namespace SystemRegularity
noncomputable section
variable {E V I J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype I] [Fintype J]
  {n : ℕ} {x : E} {X : Set E} {a : E → V} {p : E → E →L[ℝ] E}
  {e : I → E} {r : E → Rn n} {φ : E → ℝ} {b : J → V →L[ℝ] ℝ}
  {L : (E → V) → (E → V)} {Q : E → V →ₗ[ℝ] V}
open JetEstimate
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [IsFiniteMeasure μ] {l : (E → V) →ₗ[ℝ] ℝ}
  {U : ScalarMoments.Chart μ X p n} {u : E → V}
variable {F : Fin n → Fin n → T (Rn n)} {O : Set (Rn n)}
  {B : Shield U}

lemma Acts.support_zero (H : Acts X Q p e L) (d : ContDiff ℝ ∞ a) (m : x ∈ X)
    (h : a =ᶠ[𝓝 x] 0) : L a x = 0 := by
  have z {f : E → V} (k : f =ᶠ[𝓝 x] 0) : fderiv ℝ f x = 0 := by
    rw [k.fderiv_eq]
    exact fderiv_const_apply (𝕜:=ℝ) (0:V)
  rw [H.jet a d x m h.eq_of_nhds (fun v => by rw [z h]; rfl)]
  have r (i : I) : JetEstimate.D p a (e i) =ᶠ[𝓝 x] 0 := by
    filter_upwards [h.fderiv (𝕜:=ℝ)] with y hy
    rw [JetEstimate.D,hy]
    change fderiv ℝ (fun _ : E => (0:V)) y _ = 0
    rw [fderiv_const_apply]
    rfl
  have w : lap e p a x = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [JetEstimate.D,z (r i)]; rfl
  rw [w,map_zero]

lemma Acts.eqAt (H : Acts X Q p e L) {c : E → V} (d : ContDiff ℝ ∞ a)
    (u : ContDiff ℝ ∞ c) (m : x ∈ X) (h : a =ᶠ[𝓝 x] c) : L a x = L c x := by
  have y := H.support_zero (a:=a-c) (d.sub u) m (by
    filter_upwards [h] with y hy
    rw [Pi.sub_apply,hy,sub_self]; rfl)
  rw [H.lin.sub d u,Pi.sub_apply] at y
  exact sub_eq_zero.mp y

lemma shield_exists (U : ScalarMoments.Chart μ X p n) : Nonempty (Shield U) := by
  obtain ⟨f,hf,_,df,_,f0⟩ := exists_contDiff_tsupport_subset (n:=⊤)
    (U.ov.mem_nhds (U.inside _ U.z).2)
  let b := fun x => Real.smoothTransition (2 * f x)
  have db : ContDiff ℝ ∞ b :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul df)
  have sb : tsupport b ⊆ tsupport f := by
    refine closure_mono (fun x hx => ?_)
    by_contra h
    exact hx (by simp [b,notMem_support.mp h,Real.smoothTransition.zero])
  refine ⟨b,db,sb.trans hf,?_⟩
  have ev : ∀ᶠ x in 𝓝 (U.g 0), 1 < 2 * f x :=
    (isOpen_lt continuous_const (continuous_const.mul df.continuous)).eventually_mem (by
      change 1 < 2 * f (U.g 0)
      rw [f0]; norm_num)
  exact ev.mono fun x h => Real.smoothTransition.one_of_one_le h.le

end
end SystemRegularity

end

section

open MeasureTheory Set Function Filter TestFunctionClass LocalResolvent
open scoped ContDiff Topology BigOperators ENNReal InnerProductSpace Distributions
namespace SystemRegularity
noncomputable section
variable {E V I J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype I] [Fintype J]
  {n : ℕ} {x : E} {X : Set E} {a : E → V} {p : E → E →L[ℝ] E}
  {e : I → E} {r : E → Rn n} {φ : E → ℝ} {b : J → V →L[ℝ] ℝ}
  {L : (E → V) → (E → V)} {Q : E → V →ₗ[ℝ] V}
open JetEstimate
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [IsFiniteMeasure μ] {l : (E → V) →ₗ[ℝ] ℝ}
  {U : ScalarMoments.Chart μ X p n} {u : E → V}
variable {F : Fin n → Fin n → T (Rn n)} {O : Set (Rn n)}
  {B : Shield U}

def symbol (U : ScalarMoments.Chart μ X p n) (e : I → E) (i j : Fin n) :=
  matrix p e U.r i j ∘ U.g

def Ready (U : ScalarMoments.Chart μ X p n) (e : I → E) :=
  ∀ i j, symbol U e i j 0 = if i = j then 1 else 0

lemma symbol_sm (dp : ContDiff ℝ ∞ p) (U : ScalarMoments.Chart μ X p n)
    (e : I → E) (i j) : ContDiff ℝ ∞ (symbol U e i j) :=
  (matrix_sm dp e U.dr i j).comp U.dg

structure Frozen (B : Shield U) (e : I → E) (F : Fin n → Fin n → T (Rn n))
    (O : Set (Rn n)) : Prop where
  sm : Small F
  nh : O ∈ 𝓝 0
  sub : O ⊆ U.U
  onO : ∀ y ∈ O, ∀ᶠ z in 𝓝 (U.g y), B.χ z = 1
  val : ∀ i j y, y ∈ O → F j i y = (if i = j then 1 else 0) - symbol U e i j y

lemma ready_freeze (dp : ContDiff ℝ ∞ p) (rdy : Ready U e) (B : Shield U) :
    ∃ F O, Frozen B e F O := by
  let W := {y | ∀ᶠ z in 𝓝 (U.g y), B.χ z = 1}
  have nh : W ∈ 𝓝 (0 : Rn n) :=
    (U.dg.continuous.tendsto 0).eventually (eventually_eventually_nhds.mpr B.one)
  obtain ⟨F,O,sm,no,sub,v⟩ := freeze _ (symbol_sm dp U e) rdy
    (inter_mem (U.op.mem_nhds U.z) nh)
  exact ⟨F,O,sm,no,fun _ h => (sub h).1,fun _ h => (sub h).2,v⟩

lemma Frozen.replace (h : Frozen B e F O) (f : T (Rn n)) (sf : tsupport ⇑f ⊆ O)
    (a : E → V) (mx : x ∈ X) :
    localize U B a f =ᶠ[𝓝 x] B.χ x • scaled (⇑f ∘ U.r) a := by
  by_cases v : x ∈ U.V
  · by_cases r : U.r x ∈ O
    · have z := h.onO _ r
      rw [(U.right _ ⟨mx,v⟩).2] at z
      filter_upwards [z] with y hy
      simp only [localize,scaled,Pi.smul_apply,comp_apply,hy,z.self_of_nhds,one_mul,one_smul]
    · have z := notMem_tsupport_iff_eventuallyEq.mp (mt (@sf (U.r x)) r)
      filter_upwards [(U.dr.continuous.tendsto x).eventually z] with y hy
      simp only [localize,scaled,Pi.smul_apply,comp_apply,hy,Pi.zero_apply,mul_zero,zero_smul,smul_zero]
  · have z := notMem_tsupport_iff_eventuallyEq.mp (mt (@B.sub x) v)
    filter_upwards [z] with y hy
    simp only [localize,scaled,Pi.smul_apply,hy,z.eq_of_nhds,Pi.zero_apply,zero_mul,zero_smul]

end
end SystemRegularity

end

section

open MeasureTheory Set Function Filter TestFunctionClass LocalResolvent
open scoped ContDiff Topology BigOperators ENNReal InnerProductSpace Distributions
namespace SystemRegularity
noncomputable section
variable {E V I J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype I] [Fintype J]
  {n : ℕ} {x : E} {X : Set E} {a : E → V} {p : E → E →L[ℝ] E}
  {e : I → E} {r : E → Rn n} {φ : E → ℝ} {b : J → V →L[ℝ] ℝ}
  {L : (E → V) → (E → V)} {Q : E → V →ₗ[ℝ] V}
open JetEstimate
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [IsFiniteMeasure μ] {l : (E → V) →ₗ[ℝ] ℝ}
  {U : ScalarMoments.Chart μ X p n} {u : E → V}
variable {F : Fin n → Fin n → T (Rn n)} {O : Set (Rn n)}
  {B : Shield U}

lemma Acts.split (H : Acts X Q p e L) (h : Frozen B e F O)
    (s : Section X Q a) (f : T (Rn n)) (sf : tsupport ⇑f ⊆ O) :
    EqOn (L (localize U B a f))
      (localize U B a (f - LocalResolvent.P axis F f) + localize U B (L a) f +
       ∑ i, localize U B (err L U.r (symbol U e) a i) (part i f)) X := by
  intro x mx
  have da : ContDiff ℝ ∞ (scaled (⇑f ∘ U.r) a) := scale_sm ((smooth f).comp U.dr) s.1
  rw [H.eqAt (localize_mem B s f).1 (contDiff_const.smul da) mx (h.replace f sf a mx)]
  change L (B.χ x • scaled (⇑f ∘ U.r) a) x = _
  rw [H.lin.smul da,Pi.smul_apply,Pi.add_apply,Pi.add_apply,Finset.sum_apply]
  by_cases v : x ∈ U.V
  · have val (i j) : matrix p e U.r i j x = symbol U e i j (U.r x) := by
      rw [symbol,comp_apply,(U.right x ⟨mx,v⟩).2]
    rw [H.div_product s U.dr (symbol_sm H.dp U e) h.val f sf mx val]
    simp only [localize,scaled,smul_add,Finset.smul_sum,smul_smul]
  · have z : B.χ x = 0 := notMem_support.mp (fun t => v (B.sub (subset_tsupport _ t)))
    simp [localize,scaled,z]

lemma Weak.component_split (H : Weak μ X Q p e L b l u) (h : Frozen B e F O)
    (s : Section X Q a) (f : T (Rn n)) (sf : tsupport ⇑f ⊆ O) :
    component l B a (f - LocalResolvent.P axis F f) + component l B (L a) f +
    ∑ i, component l B (err L U.r (symbol U e) a i) (part i f) =
    ∫ x, pairing b (u x) (localize U B a f x) ∂μ := by
  have d := H.toActs.split h s f sf
  have m := H.equal (H.pres _ (localize_mem B s f)) (((localize_mem B s _).add
    (localize_mem B (H.pres _ s) _)).add (Section.sum _ (fun i =>
      localize_mem B (H.toActs.err_mem s U.dr (symbol_sm H.dp U e) i) (part i f)))) d
  rw [map_add,map_add,map_sum,H.test _ (localize_mem B s f)] at m
  exact m.symm

end
end SystemRegularity

end

section

open MeasureTheory Set Function Filter TestFunctionClass LocalResolvent
open scoped ContDiff Topology BigOperators ENNReal InnerProductSpace Distributions
namespace SystemRegularity
noncomputable section
variable {E V I J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype I] [Fintype J]
  {n : ℕ} {x : E} {X : Set E} {a : E → V} {p : E → E →L[ℝ] E}
  {e : I → E} {r : E → Rn n} {φ : E → ℝ} {b : J → V →L[ℝ] ℝ}
  {L : (E → V) → (E → V)} {Q : E → V →ₗ[ℝ] V}
open JetEstimate
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [IsFiniteMeasure μ] {l : (E → V) →ₗ[ℝ] ℝ}
  {U : ScalarMoments.Chart μ X p n} {u : E → V}
variable {F : Fin n → Fin n → T (Rn n)} {O : Set (Rn n)}
  {B : Shield U}

lemma pair_scale (b : J → V →L[ℝ] ℝ) (c : ℝ) (u v : V) :
    pairing b u (c • v) = c * pairing b u v := by
  simp only [pairing,map_smul,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma pair_sym (b : J → V →L[ℝ] ℝ) (u v : V) :
    pairing b u v = pairing b v u :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

def density (b : J → V →L[ℝ] ℝ) (B : Shield U) (u a : E → V) (y : Rn n) :=
  U.w y * B.χ (U.g y) * pairing b (u (U.g y)) (a (U.g y))

lemma density_sm (b : J → V →L[ℝ] ℝ) (B : Shield U) (du : ContDiff ℝ ∞ u)
    (da : ContDiff ℝ ∞ a) : ContDiff ℝ ∞ (density b B u a) := by
  refine (U.dw.mul (B.smooth.comp U.dg)).mul (ContDiff.sum fun j _ => ?_)
  exact ((b j).contDiff.comp (du.comp U.dg)).mul ((b j).contDiff.comp (da.comp U.dg))

lemma Weak.rhs (H : Weak μ X Q p e L b l u) (s : Section X Q a)
    (B : Shield U) (f : T (Rn n)) (sf : tsupport ⇑f ⊆ U.U) :
    (∫ x, pairing b (u x) (localize U B a f x) ∂μ) = ∫ y, density b B u a y * f y := by
  rw [focus U H.cp H.car (cont_pair b H.src.1.continuous (localize_mem B s f).1.continuous)
    (by intro x _ v; simp [local_zero B a f v,pairing]),
    ←setIntegral_eq_integral_of_forall_compl_eq_zero (s:=U.U) (f:=fun y => density b B u a y * f y)
      (by intro y hy; rw [notMem_support.mp (fun t : y ∈ support ⇑f => hy (sf (subset_tsupport _ t))),mul_zero])]
  refine setIntegral_congr_fun U.op.measurableSet (fun y hy => ?_)
  simp only [localize,scaled,U.left y hy,density,pair_scale]
  ring

end
end SystemRegularity

end

section

open MeasureTheory Set Function Filter TestFunctionClass LocalResolvent
open scoped ContDiff Topology BigOperators ENNReal InnerProductSpace Distributions
namespace SystemRegularity
noncomputable section
variable {E V I J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype I] [Fintype J]
  {n : ℕ} {x : E} {X : Set E} {a : E → V} {p : E → E →L[ℝ] E}
  {e : I → E} {r : E → Rn n} {φ : E → ℝ} {b : J → V →L[ℝ] ℝ}
  {L : (E → V) → (E → V)} {Q : E → V →ₗ[ℝ] V}
open JetEstimate
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [IsFiniteMeasure μ] {l : (E → V) →ₗ[ℝ] ℝ}
  {U : ScalarMoments.Chart μ X p n} {u : E → V}
variable {F : Fin n → Fin n → T (Rn n)} {O : Set (Rn n)}
  {B : Shield U}

lemma Weak.represent (H : Weak μ X Q p e L b l u) (h : Frozen B e F O)
    {d : T (Rn n)} (sd : tsupport ⇑d ⊆ O) (s : Section X Q a) :
    ∃ g : Rn n → ℝ, ContDiff ℝ ∞ g ∧
      ∀ f : T (Rn n), l (localize U B a (prod d f)) = ∫ y, g y * f y := by
  let S := fun K : DualTest (Rn n) => ∃ c, Section X Q c ∧ K = component l B c
  have hl : ∀ G, S G → LBound G := by
    rintro G ⟨c,t,rfl⟩
    exact H.component_bound B t
  refine local_system h.sm hl ?_ sd _ (show S (component l B a) from ⟨a,s,rfl⟩)
  rintro M ⟨c,t,rfl⟩
  refine ⟨_,⟨L c,H.pres _ t,rfl⟩,fun i => component l B (err L U.r (symbol U e) c i),
    fun i => ⟨_,H.toActs.err_mem t U.dr (symbol_sm H.dp U e) i,rfl⟩,
    _,density_sm b B H.src.1 t.1,fun f sf => ?_⟩
  exact (H.component_split h t f sf).trans (H.rhs t B f (sf.trans h.sub))

end
end SystemRegularity

end

section

open MeasureTheory Set Function Filter TestFunctionClass LocalResolvent
open scoped ContDiff Topology BigOperators ENNReal InnerProductSpace Distributions
namespace SystemRegularity
noncomputable section
variable {E V I J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype I] [Fintype J]
  {n : ℕ} {x : E} {X : Set E} {a : E → V} {p : E → E →L[ℝ] E}
  {e : I → E} {r : E → Rn n} {φ : E → ℝ} {b : J → V →L[ℝ] ℝ}
  {L : (E → V) → (E → V)} {Q : E → V →ₗ[ℝ] V}
open JetEstimate

def form (b : J → V →L[ℝ] ℝ) : V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  ∑ j, (b j).toLinearMap.smulRight (b j).toLinearMap

lemma apply_form (b : J → V →L[ℝ] ℝ) (v w : V) :
    form b v w = pairing b v w := by
  simp only [form,LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.smul_apply,
    ContinuousLinearMap.coe_coe,smul_eq_mul,pairing]

lemma duals (h : Total b) : ∃ w : J → V,
    (∀ j v, pairing b (w j) v = b j v) ∧ ∀ v, ∑ j, b j v • w j = v := by
  let := h.fd
  have inj : Injective (form b) := by
    refine LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr (fun v hv => h.zero _ ?_))
    change pairing b v v = 0
    rw [←apply_form,hv]
    rfl
  have dim : Module.finrank ℝ V = Module.finrank ℝ (V →ₗ[ℝ] ℝ) := by
    rw [Module.finrank_linearMap_self]
  have su : Surjective (form b) := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp
    inj
  choose w hw using fun j => su (b j).toLinearMap
  refine ⟨w,fun j v => ?_,fun v => inj ?_⟩
  · rw [←apply_form,hw]
    rfl
  rw [map_sum]
  ext y
  simp only [LinearMap.sum_apply,map_smul,hw,LinearMap.smul_apply,smul_eq_mul,apply_form]
  rfl

structure Projection (X : Set E) (Q : E → V →ₗ[ℝ] V) (b : J → V →L[ℝ] ℝ) : Prop where
  mem : ∀ v, Section X Q (fun x => Q x v)
  adj : ∀ x ∈ X, ∀ v w, Q x w = w → pairing b (Q x v) w = pairing b v w

end
end SystemRegularity

end

section

open MeasureTheory Set Function Filter TestFunctionClass LocalResolvent
open scoped ContDiff Topology BigOperators ENNReal InnerProductSpace Distributions
namespace SystemRegularity
noncomputable section
variable {E V I J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype I] [Fintype J]
  {n : ℕ} {x : E} {X : Set E} {a : E → V} {p : E → E →L[ℝ] E}
  {e : I → E} {r : E → Rn n} {φ : E → ℝ} {b : J → V →L[ℝ] ℝ}
  {L : (E → V) → (E → V)} {Q : E → V →ₗ[ℝ] V}
open JetEstimate
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [IsFiniteMeasure μ] {l : (E → V) →ₗ[ℝ] ℝ}
  {U : ScalarMoments.Chart μ X p n} {u : E → V}
variable {F : Fin n → Fin n → T (Rn n)} {O : Set (Rn n)}
  {B : Shield U}

def multiplier (B : Shield U) (d : T (Rn n)) (x : E) :=
  B.χ x * d (U.r x) ^ 2 * U.w (U.r x)

lemma mult_sm (B : Shield U) (d : T (Rn n)) : ContDiff ℝ ∞ (multiplier B d) :=
  (B.smooth.mul (((smooth d).comp U.dr).pow 2)).mul (U.dw.comp U.dr)

def sample (U : ScalarMoments.Chart μ X p n) (d : T (Rn n)) (c : V →L[ℝ] ℝ)
    {a : E → V} (da : ContDiff ℝ ∞ a) : T (Rn n) :=
  ⟨⇑d * fun y => U.w y * c (a (U.g y)),
    (smooth d).mul (U.dw.mul (c.contDiff.comp (da.comp U.dg))),
    d.hasCompactSupport.mul_right, Set.subset_univ _⟩

lemma reassemble (m : Section X Q a) (B : Shield U) (d : T (Rn n))
    (w : J → V) (hw : ∀ v, ∑ j, b j v • w j = v) :
    EqOn (scaled (multiplier B d) a)
      (∑ j, localize U B (fun x => Q x (w j)) (prod d (sample U d (b j) m.1))) X := by
  intro x mx
  rw [Finset.sum_apply]
  by_cases v : x ∈ U.V
  · have z := congrArg (fun t => multiplier B d x • Q x t) (hw (a x)).symm
    simp only [m.2 x mx,map_sum,map_smul,Finset.smul_sum] at z
    refine z.trans (Finset.sum_congr rfl (fun j _ => ?_))
    simp only [localize,scaled,prod_apply,smul_smul,multiplier]
    change _ = (B.χ x * (d (U.r x) * (d (U.r x) * (U.w (U.r x) *
      b j (a (U.g (U.r x))))))) • Q x (w j)
    rw [(U.right _ ⟨mx,v⟩).2]
    congr 1
    ring
  · have z : B.χ x = 0 := notMem_support.mp (fun t => v (B.sub (subset_tsupport _ t)))
    simp [localize,scaled,multiplier,z]

def liftCoef (Q : E → V →ₗ[ℝ] V) (B : Shield U) (d : T (Rn n)) (w : V)
    (g : Rn n → ℝ) :=
  scaled (fun x => B.χ x * d (U.r x) * g (U.r x)) (fun x => Q x w)

lemma lift_mem (m : Projection X Q b) (B : Shield U) (d : T (Rn n)) (w : V)
    {g : Rn n → ℝ} (dg : ContDiff ℝ ∞ g) : Section X Q (liftCoef Q B d w g) :=
  (m.mem w).scale ((B.smooth.mul ((smooth d).comp U.dr)).mul (dg.comp U.dr))

end
end SystemRegularity

end

section

open MeasureTheory Set Function Filter TestFunctionClass LocalResolvent
open scoped ContDiff Topology BigOperators ENNReal InnerProductSpace Distributions
namespace SystemRegularity
noncomputable section
variable {E V I J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype I] [Fintype J]
  {n : ℕ} {x : E} {X : Set E} {a : E → V} {p : E → E →L[ℝ] E}
  {e : I → E} {r : E → Rn n} {φ : E → ℝ} {b : J → V →L[ℝ] ℝ}
  {L : (E → V) → (E → V)} {Q : E → V →ₗ[ℝ] V}
open JetEstimate
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [IsFiniteMeasure μ] {l : (E → V) →ₗ[ℝ] ℝ}
  {U : ScalarMoments.Chart μ X p n} {u : E → V}
variable {F : Fin n → Fin n → T (Rn n)} {O : Set (Rn n)}
  {B : Shield U}

lemma pair_left (b : J → V →L[ℝ] ℝ) (c : ℝ) (u v : V) :
    pairing b (c • u) v = c * pairing b u v := by
  rw [pair_sym,pair_scale,pair_sym b v u]

lemma Weak.sample_integral (H : Weak μ X Q p e L b l u)
    (m : Projection X Q b) (h : Frozen B e F O)
    {d : T (Rn n)} (sd : tsupport ⇑d ⊆ O) {j : J} {w : V}
    (hw : ∀ v, pairing b w v = b j v) {g : Rn n → ℝ}
    (dg : ContDiff ℝ ∞ g) (s : Section X Q a) :
    (∫ x, pairing b (liftCoef Q B d w g x) (a x) ∂μ) =
      ∫ y, g y * sample U d (b j) s.1 y := by
  have z : ∀ y ∉ O, d y = 0 := fun y hy =>
    notMem_support.mp (fun t => hy (sd (subset_tsupport _ t)))
  have c := cont_pair b (lift_mem m B d w dg).1.continuous s.1.continuous
  rw [focus U H.cp H.car c (by
    intro x _ nx
    have q : B.χ x = 0 := notMem_support.mp (fun t => nx (B.sub (subset_tsupport _ t)))
    simp [liftCoef,scaled,q,pairing]),
    ←setIntegral_eq_integral_of_forall_compl_eq_zero (s:=U.U)
      (f:=fun y => g y * sample U d (b j) s.1 y) (by
        intro y hy
        change g y * (d y * _) = _
        rw [z y (fun t => hy (h.sub t)),zero_mul,mul_zero])]
  refine setIntegral_congr_fun U.op.measurableSet (fun y hy => ?_)
  have mx := (U.inside _ hy).1
  simp only [liftCoef,scaled,U.left _ hy,pair_left,m.adj _ mx _ _ (s.2 _ mx),hw]
  change _ = g y * (d y * (U.w y * b j (a (U.g y))))
  by_cases t : y ∈ O
  · rw [(h.onO _ t).self_of_nhds]
    ring
  · simp [z y t]

lemma sum_integral (cp : IsCompact X) (car : ∀ᵐ x ∂μ, x ∈ X) (b : J → V →L[ℝ] ℝ)
    {α : Type} (t : Finset α) {g : α → E → V} (dg : ∀ i, Section X Q (g i))
    (s : Section X Q a) :
    (∫ x, pairing b ((∑ i ∈ t, g i) x) (a x) ∂μ) =
      ∑ i ∈ t, ∫ x, pairing b (g i x) (a x) ∂μ := by
  rw [←integral_finsetSum _ (fun i _ => ScalarMoments.int_of_compact cp car
    (cont_pair b (dg i).1.continuous s.1.continuous))]
  apply integral_congr_ae
  filter_upwards with x
  simp only [Finset.sum_apply,←apply_form,map_sum,LinearMap.sum_apply]

end
end SystemRegularity

end

section

open MeasureTheory Set Function Filter TestFunctionClass LocalResolvent
open scoped ContDiff Topology BigOperators ENNReal InnerProductSpace Distributions
namespace SystemRegularity
noncomputable section
variable {E V I J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype I] [Fintype J]
  {n : ℕ} {x : E} {X : Set E} {a : E → V} {p : E → E →L[ℝ] E}
  {e : I → E} {r : E → Rn n} {φ : E → ℝ} {b : J → V →L[ℝ] ℝ}
  {L : (E → V) → (E → V)} {Q : E → V →ₗ[ℝ] V}
open JetEstimate
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [IsFiniteMeasure μ] {l : (E → V) →ₗ[ℝ] ℝ}
  {U : ScalarMoments.Chart μ X p n} {u : E → V}
variable {F : Fin n → Fin n → T (Rn n)} {O : Set (Rn n)}
  {B : Shield U}

structure Rep (μ : Measure E) (X : Set E) (Q : E → V →ₗ[ℝ] V)
    (b : J → V →L[ℝ] ℝ) (l : (E → V) →ₗ[ℝ] ℝ)
    (φ : E → ℝ) (a : E → V) : Prop where
  sm : ContDiff ℝ ∞ φ
  mem : Section X Q a
  eq : ∀ f, Section X Q f → l (scaled φ f) = ∫ x, pairing b (a x) (f x) ∂μ

lemma Weak.local_rep (H : Weak μ X Q p e L b l u)
    (m : Projection X Q b) (tot : Total b) (rdy : Ready U e) :
    ∃ φ a, Rep μ X Q b l φ a ∧ φ (U.g 0) ≠ 0 := by
  obtain ⟨B⟩ := shield_exists U
  obtain ⟨F,O,h⟩ := ready_freeze H.dp rdy B
  obtain ⟨d,sd,_,d0⟩ := cutoff h.nh
  obtain ⟨w,hw,recov⟩ := duals tot
  choose g dg rg using fun j => H.represent h sd (m.mem (w j))
  have mm (j) := lift_mem m B d (w j) (dg j)
  refine ⟨multiplier B d,_,⟨mult_sm B d,Section.sum Finset.univ mm,?_⟩,?_⟩
  · intro f s
    have eq := reassemble s B d w recov
    have t := H.equal (s.scale (mult_sm B d))
      (Section.sum Finset.univ (fun j => localize_mem B (m.mem (w j))
        (prod d (sample U d (b j) s.1)))) eq
    rw [t,map_sum,sum_integral H.cp H.car b _ mm s]
    exact Finset.sum_congr rfl fun j _ =>
      (rg j _).trans (H.sample_integral m h sd (hw j) (dg j) s).symm
  · rw [multiplier,B.one.self_of_nhds,U.left _ U.z,d0.self_of_nhds,one_pow,one_mul,one_mul]
    exact (U.pos _ U.z).ne'

end
end SystemRegularity

end

section

open MeasureTheory Set Function Filter TestFunctionClass LocalResolvent
open scoped ContDiff Topology BigOperators ENNReal InnerProductSpace Distributions
namespace SystemRegularity
noncomputable section
variable {E V I J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype I] [Fintype J]
  {n : ℕ} {x : E} {X : Set E} {a : E → V} {p : E → E →L[ℝ] E}
  {e : I → E} {r : E → Rn n} {φ : E → ℝ} {b : J → V →L[ℝ] ℝ}
  {L : (E → V) → (E → V)} {Q : E → V →ₗ[ℝ] V}
open JetEstimate
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [IsFiniteMeasure μ] {l : (E → V) →ₗ[ℝ] ℝ}
  {U : ScalarMoments.Chart μ X p n} {u : E → V}

lemma smooth_recip (cp : IsCompact X) (d : ContDiff ℝ ∞ φ) (nn : ∀ x, 0 ≤ φ x)
    (pos : ∀ x ∈ X, 0 < φ x) :
    ∃ ψ : E → ℝ, ContDiff ℝ ∞ ψ ∧ ∀ x ∈ X, ψ x * φ x = 1 := by
  rcases X.eq_empty_or_nonempty with z | ne
  · exact ⟨fun _ => 1,contDiff_const,by simp [z]⟩
  obtain ⟨y,hy,ms⟩ := cp.exists_isMinOn ne d.continuous.continuousOn
  let f := fun x => φ x + Real.smoothTransition (φ y - φ x)
  have df : ContDiff ℝ ∞ f := d.add (Real.smoothTransition.contDiff.comp (contDiff_const.sub d))
  have nz (x) : f x ≠ 0 := by
    apply ne_of_gt
    rcases (nn x).eq_or_lt with m | m
    · exact add_pos_of_nonneg_of_pos (nn x)
        (Real.smoothTransition.pos_of_pos (sub_pos.mpr (m ▸ pos _ hy)))
    · exact add_pos_of_pos_of_nonneg m (Real.smoothTransition.nonneg _)
  refine ⟨_,df.inv nz,fun x hx => ?_⟩
  change (φ x + Real.smoothTransition (φ y - φ x))⁻¹ * φ x = 1
  rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr (ms hx)),add_zero,
    inv_mul_cancel₀ (pos _ hx).ne']

lemma Rep.scale (h : Rep μ X Q b l φ a) {ψ : E → ℝ} (d : ContDiff ℝ ∞ ψ) :
    Rep μ X Q b l (φ * ψ) (scaled ψ a) := by
  refine ⟨h.sm.mul d,h.mem.scale d,fun f s => ?_⟩
  have z : scaled (φ*ψ) f = scaled φ (scaled ψ f) := by
    funext x
    rw [scaled,Pi.mul_apply,mul_smul]
    rfl
  rw [z,h.eq _ (s.scale d)]
  simp only [scaled,pair_scale,pair_left]

lemma Rep.sum (cp : IsCompact X) (car : ∀ᵐ x ∂μ, x ∈ X)
    {α : Type} (t : Finset α) {r : α → E → ℝ} {g : α → E → V}
    (h : ∀ i, Rep μ X Q b l (r i) (g i)) :
    Rep μ X Q b l (∑ i ∈ t, r i) (∑ i ∈ t, g i) := by
  refine ⟨smooth_sum t (fun i => (h i).sm), Section.sum t (fun i => (h i).mem),fun f s => ?_⟩
  have z : scaled (∑ i ∈ t, r i) f = ∑ i ∈ t, scaled (r i) f := by
    funext x
    simp only [scaled,Finset.sum_apply,Finset.sum_smul]
  rw [z,map_sum,sum_integral cp car b t (fun i => (h i).mem) s]
  exact Finset.sum_congr rfl fun i _ => (h i).eq f s

end
end SystemRegularity

end

section

open MeasureTheory Set Function Filter TestFunctionClass LocalResolvent
open scoped ContDiff Topology BigOperators ENNReal InnerProductSpace Distributions
namespace SystemRegularity
noncomputable section
variable {E V I J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype I] [Fintype J]
  {n : ℕ} {x : E} {X : Set E} {a : E → V} {p : E → E →L[ℝ] E}
  {e : I → E} {r : E → Rn n} {φ : E → ℝ} {b : J → V →L[ℝ] ℝ}
  {L : (E → V) → (E → V)} {Q : E → V →ₗ[ℝ] V}
open JetEstimate
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [IsFiniteMeasure μ] {l : (E → V) →ₗ[ℝ] ℝ}
  {U : ScalarMoments.Chart μ X p n} {u : E → V}

lemma Weak.combine (H : Weak μ X Q p e L b l u)
    (h : ∀ x ∈ X, ∃ φ a, Rep μ X Q b l φ a ∧ φ x ≠ 0) :
    ∃ g, Section X Q g ∧ ∀ f, Section X Q f → l f = ∫ x, pairing b (g x) (f x) ∂μ := by
  choose r g m v using fun x : X => h x x.2
  have cov : X ⊆ ⋃ i, {z | r i z ≠ 0} := fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,v _⟩
  obtain ⟨t,ct⟩ := H.cp.elim_finite_subcover _ (fun i =>
    isOpen_ne_fun (m i).sm.continuous continuous_const) cov
  let k := ∑ i ∈ t, r i * r i
  have eq (x : E) : k x = ∑ i ∈ t, r i x * r i x := by simp only [k,Finset.sum_apply,Pi.mul_apply]
  have nn (x) : 0 ≤ k x := by
    rw [eq]; exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have pos (x) (hx : x ∈ X) : 0 < k x := by
    obtain ⟨i,hi,ne⟩ := mem_iUnion₂.mp (ct hx)
    rw [eq]
    exact Finset.sum_pos' (fun _ _ => mul_self_nonneg _) ⟨i,hi,mul_self_pos.mpr ne⟩
  have res := Rep.sum H.cp H.car t (fun i => (m i).scale (m i).sm)
  obtain ⟨ψ,dψ,hψ⟩ := smooth_recip H.cp res.sm nn pos
  have R := res.scale dψ
  refine ⟨_,R.mem,fun f s => ?_⟩
  rw [←R.eq f s]
  apply H.equal s (s.scale R.sm)
  intro x mx
  change f x = (k x * ψ x) • f x
  rw [mul_comm,hψ _ mx,one_smul]

theorem Weak.solve (H : Weak μ X Q p e L b l u) (tot : Total b)
    (m : Projection X Q b)
    (ch : ∀ x ∈ X, ∃ n : ℕ, ∃ U : ScalarMoments.Chart μ X p n, U.g 0 = x ∧ Ready U e) :
    ∃ g, Section X Q g ∧ ∀ f, Section X Q f → l f = ∫ x, pairing b (g x) (f x) ∂μ := by
  refine H.combine (fun x mx => ?_)
  obtain ⟨n,U,rfl,rdy⟩ := ch _ mx
  exact H.local_rep m tot rdy

end
end SystemRegularity

end

section

open OMA.S_wp_hodge_conjecture Set Filter Function MeasureTheory LocalPotential
open scoped ContDiff Topology BigOperators Matrix
namespace OrthFrame
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
  {g : HChartSpace d → (Fin (n+1) → ℂ)} {t : HChartSpace d} {x : HSpace n}

variable {P J : HSpace n → HSpace n →L[ℝ] HSpace n}
  {B : AmbientForm (HSpace n) 2} {C : AmbientForm (HSpace n) 3}
  {u v w : HSpace n}

open ContinuousAlternatingMap
variable {q : ℕ} {F : AmbientForm (HSpace n) 1}
  {μ : Measure (HSpace n)} {m : ℕ}


abbrev Frame₂ (n : ℕ) := Bool × Idx n × Idx n
abbrev Alt₂ (n : ℕ) := HSpace n [⋀^Fin 2]→L[ℝ] ℂ
def read₂ (k : Frame₂ n) : Alt₂ n →L[ℝ] ℝ :=
  (if k.1 then Complex.reCLM else Complex.imCLM).comp
    (ContinuousAlternatingMap.apply ℝ _ ℂ ![axis k.2.1,axis k.2.2])

lemma total_read : JetEstimate.Total (read₂ (n:=n)) := by
  intro v h
  exact all_slots (fun i j => Complex.ext (h (true,i,j)) (h (false,i,j)))

lemma pairing_read (A D : AmbientForm (HSpace n) 2) (x) :
    JetEstimate.pairing read₂ (A x) (D x) = bil A D x := by
  rw [bil_pair,JetEstimate.pairing,Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [Fintype.sum_prod_type]
  rfl


end
end OrthFrame

open OMA.S_wp_hodge_conjecture Set Filter Function MeasureTheory LocalPotential
open scoped ContDiff Topology BigOperators Matrix
namespace OrthFrame
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
  {g : HChartSpace d → (Fin (n+1) → ℂ)} {t : HChartSpace d} {x : HSpace n}

variable {P J : HSpace n → HSpace n →L[ℝ] HSpace n}
  {B : AmbientForm (HSpace n) 2} {C : AmbientForm (HSpace n) 3}
  {u v w : HSpace n}

open ContinuousAlternatingMap
variable {q : ℕ} {F : AmbientForm (HSpace n) 1}
  {μ : Measure (HSpace n)} {m : ℕ}

variable {Q : HSpace n →L[ℝ] HSpace n} {A : HSpace n → HSpace n → ℝ}

lemma symPass (p : ∀ u v, dot n (Q u) v = dot n u (Q v)) (l : ∀ v, Res (fun u => A u v)) (r : ∀ u, Res (A u)) :
    ∑ i : Idx n, A (axis i) (Q (axis i)) =
      ∑ i : Idx n, A (Q (axis i)) (axis i) := by
  simp_rw [fun i : Idx n => (r (axis i) (Q (axis i))).symm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have eq := l (axis i) (Q (axis i))
  dsimp only at eq
  rw [←eq]
  exact Finset.sum_congr rfl fun j _ => by rw [←p,dot_sym (Q _)]

lemma symTransfer (p : ∀ u v, dot n (Q u) v = dot n u (Q v)) {f g : HSpace n → ℝ}
    (a : Res f) (b : Res g) (h : ∀ u, g (Q u) = g u) :
    ∑ i : Idx n, f (axis i) * g (axis i) =
      ∑ i : Idx n, f (Q (axis i)) * g (axis i) := by
  let L (u v : HSpace n) := f u * g v
  have l (v : HSpace n) : Res (fun u => L u v) := by
    intro u
    simp only [L,←mul_assoc,←Finset.sum_mul,a u]
  have r (u : HSpace n) : Res (L u) := by
    intro v
    simp only [L,mul_left_comm _ (f u) _,←Finset.mul_sum,b v]
  exact (show (∑ i : Idx n, f (axis i) * g (axis i)) =
    ∑ i : Idx n, L (axis i) (Q (axis i)) from
      Finset.sum_congr rfl fun i _ => by simp [L,h]).trans
    (symPass p l r)

lemma symPairs {Q : HSpace n →L[ℝ] HSpace n} (p : ∀ u v, dot n (Q u) v = dot n u (Q v))
    (f g : HSpace n → HSpace n → ℝ) (fl : ∀ v, Res fun u => f u v)
    (fr : ∀ u, Res (f u)) (gl : ∀ v, Res fun u => g u v)
    (gr : ∀ u, Res (g u)) (hl : ∀ u v, g (Q u) v = g u v) (hr : ∀ u v, g u (Q v) = g u v) :
    ∑ j : Idx n, ∑ k : Idx n, f (axis j) (axis k) * g (axis j) (axis k) =
      ∑ j : Idx n, ∑ k : Idx n, f (Q (axis j)) (Q (axis k)) * g (axis j) (axis k) := by
  trans ∑ j : Idx n, ∑ k : Idx n, f (axis j) (Q (axis k)) * g (axis j) (axis k)
  · exact Finset.sum_congr rfl fun _ _ => symTransfer p (fr _) (gr _) (hr _)
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => symTransfer p (fl _) (gl _) (fun u => hl u _)


def project₂ (P : HSpace n → HSpace n →L[ℝ] HSpace n) (x : HSpace n) :
    Alt₂ n →ₗ[ℝ] Alt₂ n where
  toFun v := v.compContinuousLinearMap (P x)
  map_add' f g := by ext; rfl
  map_smul' c f := by ext; rfl

lemma project₂_idem (id : ∀ v, P x (P x v) = P x v) (v : Alt₂ n) :
    project₂ P x (project₂ P x v) = project₂ P x v := by
  apply ContinuousAlternatingMap.ext
  intro t
  change v (P x ∘ P x ∘ t) = v (P x ∘ t)
  congr 1
  exact funext fun _ => id _

lemma project₂_test (id : ∀ v, P x (P x v) = P x v)
    (p : ∀ u v, dot n (P x u) v = dot n u (P x v))
    (r : ℂ →L[ℝ] ℝ) (D : AmbientForm (HSpace n) 2) (z : project₂ P x (B x) = B x) :
    pair₂ r D B x = pair₂ r (restrictForm P D) B x := by
  have fix (u v) : B x ![P x u,P x v] = B x ![u,v] :=
    (restrict2 (P:=P) B x u v).symm.trans (congrArg (fun t : Alt₂ n => t ![u,v]) z)
  simp only [pair₂,restrict2]
  refine symPairs p (fun u v => r (D x ![u,v])) (fun u v => r (B x ![u,v]))
    (res2 r (D x)) (res2r r (D x)) (res2 r (B x)) (res2r r (B x)) ?_ ?_
  · intro u v
    rw [←fix (P x u) v,id,fix]
  · intro u v
    rw [←fix u (P x v),id,fix]

end
end OrthFrame



open OMA.S_wp_hodge_conjecture Set Filter Function MeasureTheory LocalPotential
open scoped ContDiff Topology BigOperators Matrix
namespace OrthFrame
noncomputable section
variable {n d : ℕ} {X : Set (HSpace n)} {U : Set (HChartSpace d)}
  {g : HChartSpace d → (Fin (n+1) → ℂ)} {t : HChartSpace d} {x : HSpace n}

variable {P J : HSpace n → HSpace n →L[ℝ] HSpace n}
  {B : AmbientForm (HSpace n) 2} {C : AmbientForm (HSpace n) 3}
  {u v w : HSpace n}

open ContinuousAlternatingMap
variable {q : ℕ} {F : AmbientForm (HSpace n) 1}
  {μ : Measure (HSpace n)} {m : ℕ}


lemma projected (dp : ContDiff ℝ ∞ P) (ok : ∀ x ∈ X, (∀ v, P x (P x v) = P x v) ∧
    ∀ u v, dot n (P x u) v = dot n u (P x v)) :
    SystemRegularity.Projection X (project₂ P) read₂ := by
  constructor
  · intro v
    refine ⟨restricted_sm (A:=fun _ => v) dp contDiff_const,fun x mx => ?_⟩
    exact project₂_idem (ok _ mx).1 v
  intro x mx v w z
  change JetEstimate.pairing read₂ (restrictForm P (fun _ => v) x) ((fun _ => w) x) =
    JetEstimate.pairing read₂ ((fun _ => v) x) ((fun _ => w) x)
  have eq (r) := project₂_test (B:=fun _ => w) (ok x mx).1 (ok x mx).2 r (fun _ => v) z
  refine (pairing_read (restrictForm P (fun _ => v)) (fun _ => w) x).trans
    (Eq.trans ?_ (pairing_read (fun _ => v) (fun _ => w) x).symm)
  rw [bil_pair,bil_pair,eq,eq Complex.imCLM]

set_option maxHeartbeats 1100000 in
theorem weak_solution : OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H4 := by
  intro n X cp E P dp I e V S W M b L μ fin car ok chart T smooth lin jet keep l bound u su test
  have hpair (f g : E → V) :
      (∫ x, JetEstimate.pairing read₂ (f x) (g x) ∂μ) = ∫ x, b f g x ∂μ :=
    integral_congr_ae (Eventually.of_forall (pairing_read f g))
  have H : SystemRegularity.Weak μ X (project₂ P) P axis T read₂ l u := by
    refine ⟨⟨dp,lin,keep,jet⟩,cp,car,?_,su,fun f s => (test f s).trans (hpair _ _).symm⟩
    obtain ⟨C,h⟩ := bound
    exact ⟨C,fun f s => (h f s).trans_eq (congrArg (C * ·) (hpair _ _).symm)⟩
  have charts : ∀ x ∈ X, ∃ m : ℕ, ∃ U : ScalarMoments.Chart μ X P m,
      U.g 0 = x ∧ SystemRegularity.Ready U axis := by
    intro x mx
    obtain ⟨m,_,U,W,g,r,w,o,v,z,g0,dg,dr,dw,inside,right,vol,gram⟩ := chart x mx
    let C : ScalarMoments.Chart μ X P m := ⟨U,W,g,r,w,o,v,z,dg,dr,dw,
      fun y hy => (inside y hy).1,fun y hy => (inside y hy).2.1,fun y hy => (inside y hy).2.2.1,
      fun y hy => (inside y hy).2.2.2,right,vol⟩
    refine ⟨m,C,g0,fun i j => ?_⟩
    change SystemRegularity.matrix P axis r i j (g 0) = _
    rw [g0]
    exact gram i j
  obtain ⟨g,s,h⟩ := H.solve total_read (projected dp ok) charts
  exact ⟨g,s,fun f t => (h f t).trans (hpair _ _)⟩

end
end OrthFrame

end

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H4 := by
  exact OrthFrame.weak_solution
