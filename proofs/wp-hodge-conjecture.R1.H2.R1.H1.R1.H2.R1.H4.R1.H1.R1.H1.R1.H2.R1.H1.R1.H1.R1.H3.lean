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

section

/-!
# Finite constraints from the first order remainder

Proof of wp-hodge-conjecture.R1.H2.R1.H1.R1.H2.R1.H4.R1.H1.R1.H1.R1.H2.R1.H1.R1.H1.R1.H3 by @William7743.
The original statement is by @Hennyrick, R1 by @AnilAlapati and
R1.H2.R1 by @jimmyvosika. The remaining reductions on this path are mine.

Subtract the projected sum of second directional derivatives from
the given operator. The difference vanishes on fields whose value
and first tangential derivatives vanish at the point. Hence its
value can be computed on a single affine field centered at that
point. To get a uniform estimate, use linearity on the finite
dimensional space of affine fields. The responses are jointly
continuous in the point and the affine coefficients, by expansion
in a fixed basis. Compactness on the unit sphere of first jets
bounds the squared response by C times the sum of squares of the
value and projected first derivatives.

Integration by parts for each real coefficient gives a Green
identity. On horizontal inputs the output projection in the
principal term can be dropped inside the pairing. Young's
inequality absorbs half the derivative term. The resulting
integral gradient estimate has right side equal to the squared
norm of the operator output plus (2 + C) times the squared norm
of the input. Apply the assumed scalar estimate to all coefficients
with parameter 1 / (3 + C). A single finite family of constraints
then gives the requested estimate with constant one.

This uses my earlier matrix projection and moment calculations.
The underlying projective chart arguments also draw on @AnilAlapati,
@matthewalbert-tech, @tharunekam and @Baseball6438.

https://github.com/William7743/open-math-agents/commit/77a1d56c1fd20cff3a976cd5690a842f761db559
https://github.com/William7743/open-math-agents/commit/ccb2c8fab9fc59e7a87cc9614303baefc342f964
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

lemma quadratic_ratio {E Y : Type} [TopologicalSpace E] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] {X : Set E} (cp : IsCompact X)
    {F G : E → Y → ℝ} (df : Continuous (uncurry F)) (dg : Continuous (uncurry G))
    (pos : ∀ x ∈ X, ∀ y ≠ 0, 0 < G x y)
    (fm : ∀ x c y, F x (c • y) = (c:ℝ)^2 * F x y)
    (gm : ∀ x c y, G x (c • y) = (c:ℝ)^2 * G x y) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ X, ∀ y, F x y ≤ C * G x y := by
  let S := Metric.sphere (0:Y) 1
  have nz (y : Y) (hy : y ∈ S) : y ≠ 0 := by
    intro h
    simpa [S,h] using hy
  have d : ContinuousOn (fun z : E × Y => F z.1 z.2 / G z.1 z.2) (X ×ˢ S) :=
    df.continuousOn.div dg.continuousOn (fun z hz => (pos z.1 hz.1 _ (nz _ hz.2)).ne')
  obtain ⟨C,b⟩ := (cp.prod (isCompact_sphere _ _)).exists_bound_of_continuousOn d
  refine ⟨max C 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),fun x hx y => ?_⟩
  by_cases z : y = 0
  · have a := fm x 0 y
    have q := gm x 0 y
    simp only [zero_smul,zero_pow (by decide : 2 ≠ 0),zero_mul] at a q
    rw [z,a,q,mul_zero]
  let c := ‖y‖⁻¹
  have c₀ : 0 < c := inv_pos.mpr (norm_pos_iff.mpr z)
  have m : c • y ∈ S := by
    rw [show S = Metric.sphere (0:Y) 1 from rfl,Metric.mem_sphere,dist_zero_right,norm_smul,
      Real.norm_eq_abs,abs_of_pos c₀]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr z)
  have e := b (x,c • y) ⟨hx,m⟩
  rw [Real.norm_eq_abs] at e
  have k := (div_le_iff₀ (pos x hx _ (nz _ m))).mp ((le_abs_self _).trans
    (e.trans (le_max_left C 1)))
  rw [fm,gm,mul_left_comm (max C 1)] at k
  exact le_of_mul_le_mul_left k (sq_pos_of_pos c₀)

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

def grad (e : I → E) (P : E → E →L[ℝ] E) (u : E → ℝ) (x : E) : ℝ :=
  ∑ i, (fderiv ℝ u x (P x (e i)))^2

lemma grad_nonneg (e : I → E) (P : E → E →L[ℝ] E) (u : E → ℝ) (x) : 0 ≤ grad e P u x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma grad_cont (e : I → E) (p : ContDiff ℝ ∞ P) (d : ContDiff ℝ ∞ u) :
    Continuous (grad e P u) :=
  continuous_finsetSum _ fun _ _ => ((d.continuous_fderiv (by simp)).clm_apply
    (p.continuous.clm_apply continuous_const)).pow 2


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

lemma int_of_compact [IsFiniteMeasure μ] (cp : IsCompact X) (car : ∀ᵐ x ∂μ, x ∈ X)
    (d : Continuous u) : Integrable u μ := by
  obtain ⟨C,b⟩ := cp.exists_bound_of_continuousOn d.continuousOn
  exact (MemLp.of_bound (p:=2) d.aestronglyMeasurable C (car.mono b)).integrable (by norm_num)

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

lemma pack {D : Type} [AddCommGroup D] [Module ℝ D] (s : Finset (D →ₗ[ℝ] ℝ)) :
    ∃ q : D →ₗ[ℝ] (Fin s.card → ℝ), ∀ u, q u = 0 → ∀ l ∈ s, l u = 0 := by
  let j : ↥s ≃ Fin s.card := s.equivFin
  refine ⟨LinearMap.pi (fun i => (j.symm i).val),fun u eq l hl => ?_⟩
  have k : (j.symm (j ⟨l,hl⟩)).val u = 0 := congrFun eq (j ⟨l,hl⟩)
  simpa only [Equiv.symm_apply_apply] using k


end
end ScalarMoments

end

section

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

end

section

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

lemma lap_lin (e : I → E) (p : ContDiff ℝ ∞ P) : SmoothLinear (lap (V:=V) e P) := by
  intro f g a d c
  funext x
  simp only [lap,d_lin P _ _ _ a d c,d_lin P _ _ _ (d_smooth p a _) (d_smooth p d _) c,
    Pi.add_apply,Pi.smul_apply,Finset.sum_add_distrib,Finset.smul_sum]

abbrev Jet (E V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] := V × (E →L[ℝ] V)

def affine (z : Jet E V) (x : E) := z.1 + z.2 x
def shift (x : E) (z : Jet E V) : Jet E V := (z.1 - z.2 x,z.2)

lemma affine_smooth (z : Jet E V) : ContDiff ℝ ∞ (affine z) :=
  contDiff_const.add z.2.contDiff

lemma response (lin : SmoothLinear T) :
    ∃ A : Jet E V →ₗ[ℝ] (E → V), ∀ z, A z = T (affine z) := by
  refine ⟨{ toFun := fun z => T (affine z)
            map_add' := ?_
            map_smul' := ?_ },fun _ => rfl⟩
  · intro a b
    have e : affine (a+b) = affine a + affine b := by
      funext x
      simp only [affine,Prod.fst_add,Prod.snd_add,_root_.add_apply,Pi.add_apply]
      abel
    rw [e]
    simpa using lin _ _ (affine_smooth a) (affine_smooth b) 1
  · intro c a
    have e : affine (c • a) = c • affine a := by
      funext x
      simp only [affine,Prod.smul_fst,Prod.smul_snd,_root_.smul_apply,Pi.smul_apply,smul_add]
    rw [e,lin.smul (affine_smooth a)]
    rfl

lemma joint {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    (A : Y →ₗ[ℝ] (E → V)) (s : ∀ v, Continuous (A v)) :
    Continuous fun p : E × Y => A p.2 p.1 := by
  let b := Module.finBasis ℝ Y
  have e (p : E × Y) : A p.2 p.1 = ∑ i, b.coord i p.2 • A (b i) p.1 := by
    conv_lhs => rw [←b.sum_repr p.2,map_sum]
    simp only [map_smul,Finset.sum_apply,Pi.smul_apply,Module.Basis.coord_apply]
  simp_rw [e]
  exact continuous_finsetSum _ fun i _ =>
    ((b.coord i).continuous_of_finiteDimensional.comp continuous_snd).smul
      ((s (b i)).comp continuous_fst)

end
end JetEstimate

end

section

open MeasureTheory Set Function Filter
open scoped ContDiff Topology BigOperators ENNReal
namespace JetEstimate
noncomputable section
variable {V E I J : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I] [Fintype J]
variable {X : Set E} {P : E → E →L[ℝ] E} {f g : E → V} {e : I → E}
  {T : (E → V) → (E → V)} {b : J → V →L[ℝ] ℝ}

def Senses (e : I → E) : Prop :=
  ∀ (L : E →L[ℝ] ℝ), (∀ i, L (e i) = 0) → L = 0

def jetSize (b : J → V →L[ℝ] ℝ) (e : I → E) (y : Jet E V) :=
  size b y.1 + ∑ i, size b (y.2 (e i))

lemma jet_pos (s : Senses e) (h : Total b) {y : Jet E V} (m : y ≠ 0) : 0 < jetSize b e y := by
  have a := nn b y.1
  have c : 0 ≤ ∑ i, size b (y.2 (e i)) := Finset.sum_nonneg fun _ _ => nn _ _
  by_contra! z
  unfold jetSize at z
  have h₁ := h.zero y.1 (by linarith only [a,c,z])
  have h₂ : ∀ i, y.2 (e i) = 0 := by
    have k : ∑ i, size b (y.2 (e i)) = 0 := by linarith only [a,c,z]
    exact fun i => h.zero _ ((Finset.sum_eq_zero_iff_of_nonneg
      (fun _ _ => nn _ _)).mp k i (Finset.mem_univ _))
  apply m
  refine Prod.ext h₁ (ContinuousLinearMap.ext (fun v => h _ (fun j => ?_)))
  have eq := s ((b j).comp y.2) (fun i => by rw [ContinuousLinearMap.comp_apply,h₂,map_zero])
  exact DFunLike.congr_fun eq v

def First (X : Set E) (P : E → E →L[ℝ] E) (T : (E → V) → (E → V)) : Prop :=
  ∀ f, ContDiff ℝ ∞ f → ∀ x ∈ X, f x = 0 → (∀ v, fderiv ℝ f x (P x v) = 0) → T f x = 0

lemma First.val (j : First X P T) (lin : SmoothLinear T) (a : ContDiff ℝ ∞ f)
    {x : E} (mx : x ∈ X) (idem : ∀ v, P x (P x v) = P x v) :
    T f x = T (affine (shift x (f x, (fderiv ℝ f x).comp (P x)))) x := by
  let M := (fderiv ℝ f x).comp (P x)
  let z := shift x (f x,M)
  have v : (f - affine z) x = 0 := by
    change f x - (f x - M x + M x) = 0
    rw [sub_add_cancel,sub_self]
  have d (u : E) : fderiv ℝ (f - affine z) x (P x u) = 0 := by
    have r : HasFDerivAt (affine z) M x := M.hasFDerivAt.const_add z.1
    rw [fderiv_sub (a.differentiable (by simp) _) r.differentiableAt,r.fderiv,_root_.sub_apply]
    simp only [M,ContinuousLinearMap.comp_apply,idem,sub_self]
  have eq := j (f - affine z) (a.sub (affine_smooth z)) x mx v d
  rw [lin.sub a (affine_smooth _),Pi.sub_apply,sub_eq_zero] at eq
  exact eq

theorem first_bound [FiniteDimensional ℝ E] (cp : IsCompact X)
    (idem : ∀ x ∈ X, ∀ v, P x (P x v) = P x v) (s : Senses e) (h : Total b)
    (lin : SmoothLinear T) (sm : ∀ f, ContDiff ℝ ∞ f → Continuous (T f)) (j : First X P T) :
    ∃ C : ℝ, 0 < C ∧ ∀ f, ContDiff ℝ ∞ f → ∀ x ∈ X,
      size b (T f x) ≤ C * (size b (f x) + grad b e P f x) := by
  let : FiniteDimensional ℝ V := h.fd
  obtain ⟨A,hA⟩ := response lin
  let F (x : E) (z : Jet E V) := size b (A (shift x z) x)
  let G (_ : E) (z : Jet E V) := jetSize b e z
  have a : Continuous (uncurry F) := by
    have c := joint A (fun y => by rw [hA]; exact sm _ (affine_smooth _))
    have d : Continuous (fun t : E × Jet E V => shift t.1 t.2) := by
      unfold shift
      exact (continuous_snd.fst.sub (continuous_snd.snd.clm_apply continuous_fst)).prodMk
        continuous_snd.snd
    exact cont_size b (c.comp (continuous_fst.prodMk d))
  have d : Continuous (uncurry G) :=
    (cont_size b continuous_snd.fst).add (continuous_finsetSum _ fun _ _ =>
      cont_size b (continuous_snd.snd.clm_apply continuous_const))
  have fm (x) (c : ℝ) (z) : F x (c • z) = c^2 * F x z := by
    have eq : shift x (c • z) = c • shift x z := by
      simp only [shift,Prod.smul_fst,Prod.smul_snd,_root_.smul_apply,smul_sub,Prod.smul_mk]
    unfold F
    rw [eq,map_smul,Pi.smul_apply,size_smul]
  have gm (x) (c : ℝ) (z) : G x (c • z) = c^2 * G x z := by
    simp only [G,jetSize,Prod.smul_fst,Prod.smul_snd,_root_.smul_apply,
      size_smul,mul_add,Finset.mul_sum]
  obtain ⟨C,hc,m⟩ := ScalarMoments.quadratic_ratio (F:=F) (G:=G) cp a d
    (fun _ _ _ n => jet_pos s h n) fm gm
  refine ⟨C,hc,fun f df x hx => ?_⟩
  rw [j.val lin df hx (idem _ hx),←hA]
  exact m x hx (f x,(fderiv ℝ f x).comp (P x))

end
end JetEstimate

end

section

open MeasureTheory Set Function Filter
open scoped ContDiff Topology BigOperators ENNReal
namespace JetEstimate
noncomputable section
variable {V E I J : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I] [Fintype J]
variable {X : Set E} {P : E → E →L[ℝ] E} {f g : E → V} {e : I → E}
  {T : (E → V) → (E → V)} {b : J → V →L[ℝ] ℝ}
variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsFiniteMeasure μ]
  [FiniteDimensional ℝ E]

def Integrates (μ : Measure E) (X : Set E) (P : E → E →L[ℝ] E) (e : I → E) :=
  ∀ A : E → E →L[ℝ] ℝ, ContDiff ℝ ∞ A → (∀ x ∈ X, ∀ v, A x (P x v) = A x v) →
    (∫ x, ∑ i, D P (fun y => A y (e i)) (e i) x ∂μ) = 0

lemma scalar_green (p : ContDiff ℝ ∞ P) (idem : ∀ x ∈ X, ∀ v, P x (P x v) = P x v)
    (div : Integrates μ X P e) {u : E → ℝ} (d : ContDiff ℝ ∞ u) :
    (∫ x, ScalarMoments.grad e P u x + lap e P u x * u x ∂μ) = 0 := by
  let A (x) := u x • (fderiv ℝ u x).comp (P x)
  have c : ContDiff ℝ ∞ A := d.smul ((d.fderiv_right (by simp)).clm_comp p)
  have r (x) (mx : x ∈ X) (v) : A x (P x v) = A x v := by
    simp only [A,_root_.smul_apply,ContinuousLinearMap.comp_apply,idem x mx]
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun x => ?_)) (div A c r)
  dsimp only [ScalarMoments.grad,lap]
  rw [Finset.sum_mul,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  let v := e i
  have t : (fun y => A y (e i)) = u * D P u v := rfl
  rw [t]
  change (D P u v x)^2 + D P (D P u v) v x * u x = fderiv ℝ (u * D P u v) x (P x v)
  rw [fderiv_mul (d.differentiable (by simp) _) ((d_smooth p d _).differentiable (by simp) _)]
  change _ = u x * D P (D P u v) v x + D P u v x * D P u v x
  ring

lemma D_comp (P : E → E →L[ℝ] E) (r : V →L[ℝ] ℝ) (a : ContDiff ℝ ∞ f) (v) :
    D P (r ∘ f) v = r ∘ D P f v := by
  funext x
  unfold D
  rw [fderiv_comp x (r.differentiable _) (a.differentiable (by simp) _),r.fderiv]
  rfl

lemma lap_comp (e : I → E) (p : ContDiff ℝ ∞ P) (r : V →L[ℝ] ℝ) (a : ContDiff ℝ ∞ f) (x) :
    lap e P (r ∘ f) x = r (lap e P f x) := by
  simp only [lap,D_comp P r a,D_comp P r (d_smooth p a _),comp_apply,map_sum]

lemma grad_sum (e : I → E) (P : E → E →L[ℝ] E) (b : J → V →L[ℝ] ℝ)
    (a : ContDiff ℝ ∞ f) (x) :
    grad b e P f x = ∑ j, ScalarMoments.grad e P (b j ∘ f) x := by
  have t (i j) : b j (D P f (e i) x) = fderiv ℝ (b j ∘ f) x (P x (e i)) :=
    congrFun (D_comp P (b j) a (e i)).symm x
  simp only [grad,size_eq,t,ScalarMoments.grad]
  rw [Finset.sum_comm]

end
end JetEstimate

end

section

open MeasureTheory Set Function Filter
open scoped ContDiff Topology BigOperators ENNReal
namespace JetEstimate
noncomputable section
variable {V E I J : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I] [Fintype J]
variable {X : Set E} {P : E → E →L[ℝ] E} {f g : E → V} {e : I → E}
  {T : (E → V) → (E → V)} {b : J → V →L[ℝ] ℝ}
variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsFiniteMeasure μ]
  [FiniteDimensional ℝ E]

lemma green (cp : IsCompact X) (car : ∀ᵐ x ∂μ, x ∈ X)
    (p : ContDiff ℝ ∞ P) (idem : ∀ x ∈ X, ∀ v, P x (P x v) = P x v)
    (div : Integrates μ X P e) (b : J → V →L[ℝ] ℝ) (a : ContDiff ℝ ∞ f) :
    (∫ x, grad b e P f x + pairing b (lap e P f x) (f x) ∂μ) = 0 := by
  let u (j) := b j ∘ f
  have d (j) : ContDiff ℝ ∞ (u j) := (b j).contDiff.comp a
  have g (j) (_ : j ∈ Finset.univ) : Integrable (fun x => ScalarMoments.grad e P (u j) x +
      lap e P (u j) x * u j x) μ :=
    ScalarMoments.int_of_compact cp car ((ScalarMoments.grad_cont e p (d j)).add
      ((lap_smooth e p (d j)).continuous.mul (d j).continuous))
  have r (x) : grad b e P f x + pairing b (lap e P f x) (f x) =
      ∑ j, (ScalarMoments.grad e P (u j) x + lap e P (u j) x * u j x) := by
    rw [grad_sum e P b a]
    simp only [Finset.sum_add_distrib,u,lap_comp e p _ a,pairing,comp_apply]
  simp_rw [r]
  rw [integral_finsetSum _ g]
  exact Finset.sum_eq_zero fun j _ => scalar_green p idem div (d j)

def SmallMoments (μ : Measure E) (e : I → E) (P : E → E →L[ℝ] E) :=
  ∀ ε : ℝ, 0 < ε → ∃ m : ℕ, ∃ p : (E → ℝ) →ₗ[ℝ] (Fin m → ℝ),
    ∀ u, ContDiff ℝ ∞ u → p u = 0 →
    (∫ x, (u x)^2 ∂μ) ≤ ε * ∫ x, ScalarMoments.grad e P u x ∂μ

lemma lift_moments (cp : IsCompact X) (car : ∀ᵐ x ∂μ, x ∈ X)
    (p : ContDiff ℝ ∞ P) (small : SmallMoments μ e P)
    (b : J → V →L[ℝ] ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ m : ℕ, ∃ q : (E → V) →ₗ[ℝ] (Fin m → ℝ), ∀ f, ContDiff ℝ ∞ f → q f = 0 →
      (∫ x, size b (f x) ∂μ) ≤ ε * ∫ x, grad b e P f x ∂μ := by
  classical
  obtain ⟨m,q,h⟩ := small ε he
  let read (j : J) : (E → V) →ₗ[ℝ] (E → ℝ) :=
    { toFun := fun f => b j ∘ f
      map_add' := fun f g => by funext x; simp
      map_smul' := fun c f => by funext x; simp }
  let A (z : J × Fin m) := (LinearMap.proj z.2).comp (q.comp (read z.1))
  obtain ⟨L,t⟩ := ScalarMoments.pack (Finset.univ.image A)
  refine ⟨_,L,fun f a z => ?_⟩
  let u (j) := b j ∘ f
  have d (j) : ContDiff ℝ ∞ (u j) := (b j).contDiff.comp a
  have nil (j) : q (u j) = 0 := funext fun i =>
    t f z _ (Finset.mem_image_of_mem A (Finset.mem_univ (j,i)))
  have i (j) (_ : j ∈ Finset.univ) : Integrable (fun x => (b j (f x))^2) μ :=
    ScalarMoments.int_of_compact cp car ((d j).continuous.pow 2)
  have l (j) (_ : j ∈ Finset.univ) : Integrable (ScalarMoments.grad e P (b j ∘ f)) μ :=
    ScalarMoments.int_of_compact cp car (ScalarMoments.grad_cont _ p (d j))
  simp_rw [size_eq,grad_sum e P b a]
  rw [integral_finsetSum _ i,integral_finsetSum _ l,Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => h _ (d j) (nil j)

end
end JetEstimate

end

section

open MeasureTheory Set Function Filter
open scoped ContDiff Topology BigOperators ENNReal
namespace JetEstimate
noncomputable section
variable {V E I J : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I] [Fintype J]
variable {X : Set E} {P : E → E →L[ℝ] E} {f g : E → V} {e : I → E}
  {T : (E → V) → (E → V)} {b : J → V →L[ℝ] ℝ}
variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsFiniteMeasure μ]
  [FiniteDimensional ℝ E]

lemma algebra (b : J → V →L[ℝ] ℝ) (u v w : V) {C a : ℝ} (hc : 0 < C)
    (r : size b (v-w) ≤ C * (size b u + a)) :
    a ≤ size b v + (2+C) * size b u + 2 * (a + pairing b w u) := by
  have z := young b (v-w) u C
  rw [subtract] at z
  have t : 2 * pairing b v u - 2 * pairing b w u ≤ (1+C) * size b u + a := by
    apply le_of_mul_le_mul_left _ hc
    linarith only [z,r]
  linarith only [t,young b v u (-1)]

theorem graph_estimate (cp : IsCompact X) (car : ∀ᵐ x ∂μ, x ∈ X)
    (p : ContDiff ℝ ∞ P) (idem : ∀ x ∈ X, ∀ v, P x (P x v) = P x v)
    (div : Integrates μ X P e) (small : SmallMoments μ e P) (s : Senses e) (h : Total b)
    (lin : SmoothLinear T) (sm : ∀ f, ContDiff ℝ ∞ f → ContDiff ℝ ∞ (T f))
    (M : (E → V) → (E → V)) (ml : SmoothLinear M)
    (ms : ∀ f, ContDiff ℝ ∞ f → ContDiff ℝ ∞ (M f))
    (sym : ∀ f, ContDiff ℝ ∞ f → ∀ x ∈ X, f x = 0 → (∀ v, fderiv ℝ f x (P x v) = 0) →
      T f x = M (lap e P f) x) :
    ∃ m : ℕ, ∃ q : (E → V) →ₗ[ℝ] (Fin m → ℝ), ∀ f, ContDiff ℝ ∞ f → q f = 0 →
      (∀ x ∈ X, pairing b (M (lap e P f) x) (f x) = pairing b (lap e P f x) (f x)) →
      (∫ x, size b (f x) ∂μ) ≤ ∫ x, size b (T f x) ∂μ := by
  let R (f : E → V) := T f - M (lap e P f)
  have rl : SmoothLinear R := by
    intro f g a d c
    unfold R
    rw [lin _ _ a d,lap_lin e p _ _ a d c,ml _ _ (lap_smooth e p a) (lap_smooth e p d),smul_sub]
    abel
  have rc (f) (a : ContDiff ℝ ∞ f) : Continuous (R f) :=
    (sm _ a).continuous.sub (ms _ (lap_smooth e p a)).continuous
  have rj : First X P R := fun f a x m z d => sub_eq_zero.mpr (sym _ a x m z d)
  obtain ⟨C,hc,hR⟩ := first_bound cp idem s h rl rc rj
  have l : 0 < 3 + C := by linarith
  obtain ⟨m,q,bd⟩ := lift_moments cp car p small b (inv_pos.mpr l)
  refine ⟨m,q,fun f df z match₀ => ?_⟩
  let a := grad b e P f
  let t (x : E) := pairing b (lap e P f x) (f x)
  let w (x : E) := size b (f x)
  let k (x : E) := size b (T f x)
  have ia : Integrable a μ := ScalarMoments.int_of_compact cp car (grad_cont b e p df)
  have it : Integrable t μ := ScalarMoments.int_of_compact cp car
    (cont_pair b (lap_smooth e p df).continuous df.continuous)
  have iw : Integrable w μ := ScalarMoments.int_of_compact cp car (cont_size b df.continuous)
  have ik : Integrable k μ := ScalarMoments.int_of_compact cp car (cont_size b (sm f df).continuous)
  have j : Integrable (fun x => a x + t x) μ := ia.add it
  have u : Integrable (fun x => k x + (2+C)*w x) μ := ik.add (iw.const_mul _)
  have y : (∫ x, a x ∂μ) ≤ ∫ x, (k x + (2+C)*w x) + 2 * (a x + t x) ∂μ := by
    apply integral_mono_ae ia (u.add (j.const_mul 2))
    filter_upwards [car] with x hx
    have g := algebra b (f x) (T f x) (M (lap e P f) x) hc (hR _ df x hx)
    rw [match₀ x hx] at g
    exact g
  have eq : (∫ x, a x + t x ∂μ) = 0 := green cp car p idem div b df
  rw [integral_add u (j.const_mul 2),integral_add ik (iw.const_mul _),integral_const_mul,
    integral_const_mul,eq,mul_zero,add_zero] at y
  have t' : (3+C) * (∫ x, w x ∂μ) ≤ (∫ x, a x ∂μ) :=
    (le_inv_mul_iff₀ l).mp (bd _ df z)
  change (∫ x, w x ∂μ) ≤ (∫ x, k x ∂μ)
  linarith only [y,t']

end
end JetEstimate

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

lemma total_axis : JetEstimate.Senses (axis (n:=n)) :=
  fun L h => ContinuousLinearMap.ext fun v => (expands L).kill h v

lemma pairing_read (A D : AmbientForm (HSpace n) 2) (x) :
    JetEstimate.pairing read₂ (A x) (D x) = bil A D x := by
  rw [bil_pair,JetEstimate.pairing,Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [Fintype.sum_prod_type]
  rfl

lemma restrict_pair (hx : SmoothProj n d X) (p : family X d P) (mx : x ∈ X)
    (f : AmbientForm (HSpace n) 2) (a : Hor X P B) :
    JetEstimate.pairing read₂ (restrictForm P f x) (B x) =
      JetEstimate.pairing read₂ (f x) (B x) := by
  rw [pairing_read,pairing_read,bil_pair,bil_pair,pair₂_project _ hx p mx f a,
    pair₂_project Complex.imCLM hx p mx f a]

lemma size_read (A : AmbientForm (HSpace n) 2) (x) :
    JetEstimate.size read₂ (A x) = bil A A x := pairing_read A A x

set_option maxHeartbeats 1500000 in
theorem constrained : OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro n d X hx hd E h P p I e V S W M b L μ fin car pos div small T sm lin sym
  change family X d P at p
  have s : JetEstimate.Integrates μ X P axis :=
    fun a da ha => div (fun x => a x) (fun v => da.clm_apply contDiff_const) ha
      (fun x _ => expands (a x))
  obtain ⟨m,q,bound⟩ := JetEstimate.graph_estimate
    (FiberPiece.projective_compact hx.1) car p.1 (fun _ mx => idem hx p mx)
    s small total_axis total_read (T:=T) lin sm M
    (fun f g _ _ => restrict_affine P f g) (fun _ a => restricted_sm p.1 a) sym
  refine ⟨m,q,1,zero_le_one,fun f hf z => ?_⟩
  rw [one_pow,one_mul]
  have t := bound f hf.1 z (fun x mx => restrict_pair hx p mx _ (hor_from_eq hf.2))
  have z' (a : AmbientForm (HSpace n) 2) :
      (∫ x, JetEstimate.size read₂ (a x) ∂μ) = ∫ x, b a a x ∂μ :=
    integral_congr_ae (Eventually.of_forall (size_read a))
  exact (z' f).symm.le.trans (t.trans_eq (z' (T f)))

end
end OrthFrame

end

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
  exact OrthFrame.constrained
