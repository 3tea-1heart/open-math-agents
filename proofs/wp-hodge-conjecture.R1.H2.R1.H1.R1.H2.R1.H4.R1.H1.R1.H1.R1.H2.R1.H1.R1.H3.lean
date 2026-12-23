import OMAReductions.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1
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

section

/-!
# The scalar principal part of the projected Hodge operator

Proof of wp-hodge-conjecture.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3 by @William7743.
The original statement is by @Hennyrick, R1 by @AnilAlapati and
R1.H2.R1 by @jimmyvosika. The remaining reductions on this path are mine.

Let J(u,v) be the derivative along P u of the derivative of the
two-form along the moving field P v. Under the given vanishing
of first tangential derivatives, J is symmetric and takes the
same value if either input is projected.

To see this, differentiate the identity fixing the differential
of a local lift. Symmetry of its second derivative gives symmetry
of the derivative of P on projected inputs. Differentiating the
idempotence relation disposes of the remaining normal input.
The calculation uses the actual field P from the problem.

At the specified point, terms with a differentiated form argument
vanish since the field of first tangential derivatives itself is
zero. In m d c and c m d, the mixed terms now cancel by symmetry
of J and alternation of the form. Exactly the projected trace
of J remains. I also prove smoothness, real linearity, the image
condition and the action of P along possibly singular lifts.
No Fredholm statement is assumed in this proof.

The chart arguments also draw on @AnilAlapati, @matthewalbert-tech,
@tharunekam and @Baseball6438. The frame and contraction conventions
follow these earlier submissions.

https://github.com/William7743/open-math-agents/commit/e1b48ad5dcddd25915bd58ce86199268836b2500
https://github.com/William7743/open-math-agents/commit/7e6eb5fb82f890e8520084ea0e6bc9132cd07a06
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

open OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1

lemma exterior_two (F : AmbientForm (HSpace n) 1) (x u v : HSpace n) :
    extDeriv F x ![u,v] = fderiv ℝ F x u ![v] - fderiv ℝ F x v ![u] := by
  have e₀ : (0:Fin 2).removeNth ![u,v] = ![v] := by funext i; fin_cases i; rfl
  have e₁ : (1:Fin 2).removeNth ![u,v] = ![u] := by funext i; fin_cases i; rfl
  rw [extDeriv,alternatizeUncurryFin_apply,Fin.sum_univ_two,e₀,e₁]
  simp [sub_eq_add_neg]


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

lemma tangent_same {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f h : HSpace n → F} (s : ContDiff ℝ ∞ f) (r : ContDiff ℝ ∞ h)
    (eq : EqOn f h X) (m : Tangent X d x v) :
    fderiv ℝ f x v = fderiv ℝ h x v := by
  obtain ⟨U,g,b,t,ht,rfl,w,rfl⟩ := m
  have a : f ∘ plot g =ᶠ[𝓝 t] h ∘ plot g := by
    filter_upwards [b.1.mem_nhds ht] with y hy using eq (b.2.2 _ hy).2
  have q := DFunLike.congr_fun (a.fderiv_eq (𝕜:=ℝ)) w
  have k := (plot_smooth b _ ht).differentiableAt (by simp)
  rw [fderiv_comp _ (s.differentiable (by simp) _) k,
    fderiv_comp _ (r.differentiable (by simp) _) k] at q
  exact q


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


end
end OrthFrame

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

lemma lift_deriv_proj (hx : SmoothProj n d X) (p : family X d P) (h : HolLiftInto X U g)
    (ht : t ∈ U) (a b : HChartSpace d) :
    let y := plot g t
    let L := fderiv ℝ (plot g)
    fderiv ℝ P y (L t a) (L t b) + P y (fderiv ℝ L t a b) =
      fderiv ℝ L t a b := by
  intro y L
  have e : (fun z => P (plot g z) (L z b)) =ᶠ[𝓝 t] (fun z => L z b) := by
    filter_upwards [h.1.mem_nhds ht] with z hz
    exact (p.2 _ (h.2.2 z hz).2).holds hx ⟨U,g,h,z,hz,rfl,b,rfl⟩
  have d := plot_smooth h _ ht
  have ds : DifferentiableAt ℝ L t := (d.fderiv_right (m:=∞) (by simp)).differentiableAt (by simp)
  have z := DFunLike.congr_fun (e.fderiv_eq (𝕜:=ℝ)) a
  have k : DifferentiableAt ℝ (P ∘ plot g) t :=
    (p.1.differentiable (by simp) _).comp _ (d.differentiableAt (by simp))
  change fderiv ℝ (fun z => (P ∘ plot g) z (L z b)) t a =
    fderiv ℝ (fun z => L z b) t a at z
  rw [fderiv_clm_apply k (ds.clm_apply (differentiableAt_const _)),
    fderiv_clm_apply ds (differentiableAt_const _),
    fderiv_comp _ (p.1.differentiable (by simp) _) (d.differentiableAt (by simp))] at z
  simp only [fderiv_fun_const,_root_.add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply,comp_apply,Pi.zero_apply,_root_.zero_apply,_root_.map_zero,zero_add] at z
  rw [add_comm]
  exact z

lemma proj_symm (hx : SmoothProj n d X) (p : family X d P) (mx : x ∈ X)
    (u v : HSpace n) :
    fderiv ℝ P x (P x u) (P x v) = fderiv ℝ P x (P x v) (P x u) := by
  obtain ⟨U,g,h,t,ht,rfl,_,_,e⟩ := (p.2 x mx).2
  obtain ⟨a,m⟩ := e u
  obtain ⟨b,k⟩ := e v
  rw [m,k]
  have l := lift_deriv_proj hx p h ht a b
  have r := lift_deriv_proj hx p h ht b a
  dsimp only at l r
  rw [(plot_smooth h t ht).isSymmSndFDerivAt (by simp;decide) b a] at r
  exact add_right_cancel (l.trans r.symm)

lemma proj_delta (hx : SmoothProj n d X) (p : family X d P) (mx : x ∈ X)
    (u v : HSpace n) :
    P x (fderiv ℝ P x (P x u) v) + fderiv ℝ P x (P x u) (P x v) =
      fderiv ℝ P x (P x u) v := by
  let f := fun y => P y (P y v)
  let j := fun y => P y v
  have dj : ContDiff ℝ ∞ j := p.1.clm_apply contDiff_const
  have e : EqOn f j X := fun y hy => idem hx p hy v
  have a := tangent_same (p.1.clm_apply dj) dj e ((p.2 _ mx).inside u)
  rw [fderiv_clm_apply (p.1.differentiable (by simp) _) (dj.differentiable (by simp) _)] at a
  unfold j at a
  rw [fderiv_clm_apply (p.1.differentiable (by simp) _) (differentiableAt_const _)] at a
  simp only [fderiv_fun_const,_root_.add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply,Pi.zero_apply,_root_.zero_apply,_root_.map_zero,zero_add] at a
  exact a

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

def along (P : HSpace n → HSpace n →L[ℝ] HSpace n) (B : AmbientForm (HSpace n) 2)
    (v y : HSpace n) := fderiv ℝ B y (P y v)

def jet (P : HSpace n → HSpace n →L[ℝ] HSpace n) (B : AmbientForm (HSpace n) 2)
    (x u v : HSpace n) := fderiv ℝ (along P B v) x (P x u)

lemma along_sm (p : ContDiff ℝ ∞ P) (s : ContDiff ℝ ∞ B) (v) :
    ContDiff ℝ ∞ (along P B v) :=
  (s.fderiv_right (by simp)).clm_apply (p.clm_apply contDiff_const)

variable (hx : SmoothProj n d X) (p : family X d P) (s : ContDiff ℝ ∞ B)
  (mx : x ∈ X) (z : ∀ v, fderiv ℝ B x (P x v) = 0)

include hx p s mx z in
lemma jet_eq (u v) :
    jet P B x u v =
      fderiv ℝ B x (fderiv ℝ P x (P x u) (P x v)) +
      fderiv ℝ (fderiv ℝ B) x (P x u) (P x v) := by
  unfold jet along
  rw [fderiv_clm_apply ((s.fderiv_right (m:=∞) (by simp)).differentiable (by simp) _)
    ((p.1.differentiable (by simp) _).clm_apply (differentiableAt_const _)),
    fderiv_clm_apply (p.1.differentiable (by simp) _) (differentiableAt_const _)]
  simp only [fderiv_fun_const,Pi.zero_apply,_root_.zero_apply,_root_.add_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,_root_.map_zero,zero_add]
  have b := congrArg (fderiv ℝ B x) (proj_delta hx p mx u v)
  rw [map_add,z,zero_add] at b
  rw [b]

include hx p s mx z in
lemma jet_symm (u v) : jet P B x u v = jet P B x v u := by
  rw [jet_eq hx p s mx z,jet_eq hx p s mx z,proj_symm hx p mx u v,
    s.contDiffAt.isSymmSndFDerivAt (x:=x) (by simp;decide) (P x u) (P x v)]

include hx p s mx z in
lemma jet_right (u v) : jet P B x u (P x v) = jet P B x u v := by
  rw [jet_eq hx p s mx z,jet_eq hx p s mx z,idem hx p mx]

include hx p mx in
lemma jet_left (B : AmbientForm (HSpace n) 2) (u v) :
    jet P B x (P x u) v = jet P B x u v := by rw [jet,jet,idem hx p mx]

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

lemma freeze_pair (p : ContDiff ℝ ∞ P) (s : ContDiff ℝ ∞ B)
    (z : B x = 0) (u v w : HSpace n) :
    fderiv ℝ (fun y => B y ![P y v,P y w]) x u = fderiv ℝ B x u ![P x v,P x w] := by
  let E := HSpace n
  let F := E [⋀^Fin 1]→L[ℝ] ℂ
  let N := (ofSubsingletonLIE (𝕜:=ℝ) (E:=E) (F:=ℂ)
    (0:Fin 1)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let K := (curryLeftLI (𝕜:=ℝ) (E:=E) (F:=ℂ) (n:=1)).toContinuousLinearMap
  let L := ((ContinuousLinearMap.compL ℝ E F (E →L[ℝ] ℂ)) N).comp K
  have useL (A : HSpace n [⋀^Fin 2]→L[ℝ] ℂ) (p q : HSpace n) :
      L A p q = A ![p,q] := by
    change A (Fin.cons p (fun _ : Fin 1 => q)) = _
    congr 1
    funext i; fin_cases i <;> rfl
  have eq : (fun y => B y ![P y v,P y w]) = fun y => (L ∘ B) y (P y v) (P y w) :=
    funext fun y => (useL _ _ _).symm
  have lin : HasFDerivAt (⇑L ∘ B) (L.comp (fderiv ℝ B x)) x :=
    OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1.post_linear (G:= HSpace n →L[ℝ] HSpace n →L[ℝ] ℂ)
      (s.differentiable (by simp) x).hasFDerivAt L
  have m := lin.differentiableAt
  have dp := p.differentiable (by simp) x
  have k := dp.clm_apply (differentiableAt_const v)
  rw [eq,fderiv_clm_apply (m.clm_apply k) (dp.clm_apply (differentiableAt_const w)),
    fderiv_clm_apply m k,lin.fderiv]
  simp only [_root_.add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
    comp_apply,z,_root_.map_zero,_root_.zero_apply,zero_add,useL]

lemma fixed_calm {A : AmbientForm (HSpace n) q} (s : ContDiff ℝ ∞ A)
    (x v : HSpace n) (t : Fin q → HSpace n) :
    fderiv ℝ (fun y => A y t) x v = fderiv ℝ A x v t :=
  DFunLike.congr_fun (OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1.post_linear
    (s.differentiable (by simp) x).hasFDerivAt (ContinuousAlternatingMap.apply ℝ _ ℂ t)).fderiv v

lemma pair_smooth (p : ContDiff ℝ ∞ P) (s : ContDiff ℝ ∞ B) (v w) :
    ContDiff ℝ ∞ (fun y => B y ![P y v,P y w]) := by
  apply OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1.eval_smooth
    (v:=fun y => ![P y v,P y w]) s
  intro j
  fin_cases j <;> exact p.clm_apply contDiff_const

variable (hx : SmoothProj n d X) (p : family X d P) (s : ContDiff ℝ ∞ B)
  (mx : x ∈ X) (z : ∀ v, fderiv ℝ B x (P x v) = 0)

include p s z in
lemma co_d (u v : HSpace n) :
    fderiv ℝ (co P B) x (P x u) ![v] = ∑ i : Idx n, jet P B x u (axis i) ![P x (axis i),P x v] := by
  rw [← fixed_calm (co_sm p.1 s)]
  let f (i : Idx n) (y : HSpace n) := along P B (axis i) y ![P y (axis i),P y v]
  have e : (fun y => co P B y ![v]) = fun y => ∑ i, f i y :=
    funext fun y => co_two P B y v
  have d (i) (_ : i ∈ Finset.univ) : DifferentiableAt ℝ (f i) x :=
    (pair_smooth p.1 (along_sm p.1 s (axis i)) _ v).differentiable (by simp) _
  rw [e,fderiv_fun_sum d,_root_.sum_apply]
  exact Finset.sum_congr rfl fun i _ =>
    freeze_pair p.1 (along_sm p.1 s (axis i)) (z (axis i)) (P x u) (axis i) v

include p s z in
lemma high_d (a u v w : HSpace n) :
    fderiv ℝ (high P B) x (P x a) ![u,v,w] =
      jet P B x a u ![P x v,P x w] + jet P B x a v ![P x w,P x u] +
      jet P B x a w ![P x u,P x v] := by
  rw [← fixed_calm (high_sm p.1 s)]
  let f := fun u v w (y : HSpace n) => along P B u y ![P y v,P y w]
  have e : (fun y => high P B y ![u,v,w]) = (f u v w + f v w u) + f w u v := by
    funext y
    rw [high,restrict3,OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1.three]
    rfl
  have d (u v w) : DifferentiableAt ℝ (f u v w) x :=
    (pair_smooth p.1 (along_sm p.1 s u) _ _).differentiable (by simp) _
  have g (u v w) : fderiv ℝ (f u v w) x (P x a) = jet P B x a u ![P x v,P x w] :=
    freeze_pair p.1 (along_sm p.1 s u) (z u) _ v w
  rw [e,fderiv_add ((d _ _ _).add (d _ _ _)) (d _ _ _),fderiv_add (d _ _ _) (d _ _ _)]
  simp only [_root_.add_apply,g]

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

def lap (P : HSpace n → HSpace n →L[ℝ] HSpace n) (B : AmbientForm (HSpace n) 2) :
    AmbientForm (HSpace n) 2 :=
  fun x => ∑ i : Idx n, jet P B x (axis i) (axis i)

variable (hx : SmoothProj n d X) (p : family X d P) (s : ContDiff ℝ ∞ B)
  (mx : x ∈ X) (z : ∀ v, fderiv ℝ B x (P x v) = 0)

include hx p s mx z in
lemma symbol_pair (u v : HSpace n) :
    hodge P B x ![u,v] = lap P B x ![P x u,P x v] := by
  change restrictForm P (extDeriv (co P B)) x ![u,v] +
    co P (high P B) x ![u,v] = _
  rw [restrict2,exterior_two,co_d p s z,co_d p s z,co_three,
    ←Finset.sum_sub_distrib,←Finset.sum_add_distrib,lap,ContinuousAlternatingMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [high_d p s z]
  simp only [idem hx p mx,jet_right hx p s mx z]
  rw [jet_symm hx p s mx z u (axis i),jet_symm hx p s mx z v (axis i),
    swap2 (jet P B x (axis i) u) (P x (axis i)) (P x v)]
  abel

include hx p s mx z in
theorem scalar_symbol : hodge P B x = restrictForm P (lap P B) x := by
  apply ContinuousAlternatingMap.ext
  intro v
  rw [show v = ![v 0,v 1] from by funext i; fin_cases i <;> rfl,
    restrict2,symbol_pair hx p s mx z]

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

lemma form_affine {A D : AmbientForm (HSpace n) q} (s : ContDiff ℝ ∞ A) (t : ContDiff ℝ ∞ D)
    (c : ℝ) : extDeriv (A + c • D) = extDeriv A + c • extDeriv D := by
  funext x
  rw [extDeriv_add (s.differentiable (by simp) x) ((t.differentiable (by simp) x).const_smul c),
    extDeriv_smul]
  rfl

lemma restrict_affine (P : HSpace n → HSpace n →L[ℝ] HSpace n)
    (A D : AmbientForm (HSpace n) q) (c : ℝ) :
    restrictForm P (A + c • D) = restrictForm P A + c • restrictForm P D := by
  funext x
  apply ContinuousAlternatingMap.ext
  intro v
  rfl

lemma co_affine (P : HSpace n → HSpace n →L[ℝ] HSpace n)
    {A D : AmbientForm (HSpace n) (q+1)} (s : ContDiff ℝ ∞ A) (t : ContDiff ℝ ∞ D)
    (c : ℝ) : co P (A + c • D) = co P A + c • co P D := by
  funext x
  apply ContinuousAlternatingMap.ext
  intro v
  rw [co_eq,Pi.add_apply,Pi.smul_apply,ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply,co_eq,co_eq,
    fderiv_add (s.differentiable (by simp) x) ((t.differentiable (by simp) x).const_smul c),
    fderiv_const_smul (t.differentiable (by simp) x)]
  simp only [_root_.add_apply,_root_.smul_apply,ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply,Finset.sum_add_distrib,Finset.smul_sum]

theorem hodge_affine (p : ContDiff ℝ ∞ P) {A : AmbientForm (HSpace n) 2}
    (s : ContDiff ℝ ∞ A) (t : ContDiff ℝ ∞ B) (c : ℝ) :
    hodge P (A + c • B) = hodge P A + c • hodge P B := by
  unfold hodge high
  rw [co_affine P s t,form_affine (co_sm p s) (co_sm p t),restrict_affine,form_affine s t,
    restrict_affine,co_affine P (restricted_sm p (deriv_sm s)) (restricted_sm p (deriv_sm t)),
    smul_add,add_add_add_comm]

set_option maxHeartbeats 700000 in
theorem principal : OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro n d X hx hd E h P p I e V S W M L m c T
  change family X d P at p
  refine ⟨fun _ s => hodge_sm p.1 s,fun _ _ s r => hodge_affine p.1 s r,?_,?_,?_⟩
  · intro f s x mx _ z
    exact scalar_symbol hx p s mx z
  · intro f s
    exact ⟨hodge_sm p.1 s.1,hor_to_eq (hodge_hor hx p f)⟩
  · intro U g a t ht x D v
    exact (p.2 x (a.2.2 t ht).2).holds hx ⟨U,g,a,t,ht,rfl,v,rfl⟩

end
end OrthFrame

end

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
  exact OrthFrame.principal
