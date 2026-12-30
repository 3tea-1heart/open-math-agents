import OMAReductions.R_wp_hodge_conjecture_R2_H1_R1_H2_R1
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Analysis.Calculus.LagrangeMultipliers
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Order.LocalExtr
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.RingTheory.Smooth.Field
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.CharP.IntermediateField
import Mathlib.Order.Filter.FilterProduct
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.LinearAlgebra.AffineSpace.Simplex.Basic
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel

/-!
# Vanishing and Mayer–Vietoris near countably many thin compacta

Step wp-hodge-conjecture.R2.H1.R1.H2.R1.H3. Credit: @William7743.
Original statement by @Hennyrick.

The stronger lemma WordPrism.thin_fill gives one ambient open set O
containing every S j. Inclusion from X ∩ O to X ∩ (U ∩ V) kills the
entire rational homology in degree m+1. The conclusion does not require
any estimate on the dimension of the closure of the union.

Choose weights on finitely many nearby sites so that at most m+1 sites
minimize the weighted distance at a point in the union. This is possible
by the Baire theorem and the Lipschitz bound on distance differences.
On a possibly tiny patch around each such point, every minimizer is
among those same sites. After subdividing to those patches, replace
only the vertices, and interpolate their values before retracting.
There is no continuity assumption on the nearest-site choice.
A subdivision of vertex words with one centre per vertex set kills
each word containing a repeated vertex. Its homotopy has local support,
so the resulting filling can be realized inside the larger overlap.
Finally subdivide over two opens, fill the common boundary, and split
the input into two cycles modulo a boundary in X.

Reused components from the author's checked proofs:
* Retraction of a possibly singular projective locus, and prism chains:
  https://github.com/William7743/open-math-agents/blob/d0b625a92e6a4466567fa6303a31a1431f455634/proofs/wp-hodge-conjecture.R2.H1.R1.H2.R1.H4.lean
* Interpolation by affine vertex words:
  https://github.com/William7743/open-math-agents/blob/1b0bfad9cfc4075a5fba086e01a8e0991da9ec85/proofs/wp-hodge-conjecture.R1.H3.R1.H2.R1.H1.lean
* Subdivision adapted from @tharunekam:
  https://github.com/lefttosolve2/open-math-agents/blob/076d4e34604bfb386f38f62706b7ad88852ce350/proofs/wp-hodge-conjecture.R2.H2.lean
  via https://github.com/William7743/open-math-agents/blob/ca452a0b778804ae504a0b99c38501fc0995f135/proofs/wp-hodge-conjecture.R1.H3.R1.H1.R1.H2.lean
* Square-zero lift and other calculations:
  https://github.com/William7743/open-math-agents/blob/76a27a3fd1b934b4a3dabf73f756a68946ffb3df/proofs/wp-hodge-conjecture.R2.H3.R1.H1.R1.H2.lean
  https://github.com/William7743/open-math-agents/blob/013063e58e9bf4e17e662a02f3453ebe5f044e76/proofs/wp-hodge-conjecture.R3.H2.R1.H2.lean
-/

/-!
# A real polynomial gradient inequality on compact sets

By @William7743 for the Hodge neighbourhood and chain steps at LeftToSolve.

The result is a version of the classical Łojasiewicz gradient inequality.
Compare D'Acunto and Kurdyka, Effective Łojasiewicz gradient inequality
for polynomials. No claim of an effective exponent is made here.

The proof uses an algebraic perturbation at fixed parameter, a logarithmic
derivation on the field of real germs, and an exponential barrier on
plane curves. The square-zero lift is adapted from the same author's
proof of wp-hodge-conjecture.R2.H3.R1.H1.R1.H2. No smoothness of the
real zero locus is required.
-/

/-!
Polynomial neighbourhoods, part 1. Elimination above one transcendental
parameter by cancelling leading terms. Avoid any algebraic exceptional
condition which does not hold at the generic point of the chosen curve.
-/
namespace TameCurve
open Polynomial Filter Set
open scoped Topology
noncomputable section

section Division
variable {S : Type} [CommRing S] [IsDomain S]

def Least (I : Ideal (Polynomial S)) (Q : Polynomial S) : Prop :=
  Q ∈ I ∧ Q ≠ 0 ∧ ∀ P ∈ I, P ≠ 0 → Q.natDegree ≤ P.natDegree

omit [IsDomain S] in
lemma choose_least (I : Ideal (Polynomial S)) (hI : ∃ P ∈ I, P ≠ 0) :
    ∃ Q, Least I Q := by
  classical
  have h : ∃ n : ℕ, ∃ P ∈ I, P ≠ 0 ∧ P.natDegree = n := by
    obtain ⟨P,hp,np⟩ := hI
    exact ⟨_,P,hp,np,rfl⟩
  obtain ⟨q,hq,nq,e⟩ := Nat.find_spec h
  refine ⟨q,hq,nq,?_⟩
  intro p hp np
  rw [e]
  exact Nat.find_min' h ⟨p,hp,np,rfl⟩

lemma clear_divides {I : Ideal (Polynomial S)} (Q : Polynomial S) (hQ : Least I Q)
    (P : Polynomial S) (hP : P ∈ I) :
    ∃ a : S, a ≠ 0 ∧ Q ∣ C a * P := by
  classical
  induction P using WellFounded.induction (measure (fun f : Polynomial S => f.natDegree)).wf with
  | h P ih =>
    by_cases np : P = 0
    · exact ⟨1,one_ne_zero,by simp [np]⟩
    obtain ⟨inQ,nq,mini⟩ := hQ
    have le := mini P hP np
    let z := C P.leadingCoeff * X^(P.natDegree-Q.natDegree)
    let r := C Q.leadingCoeff * P - z * Q
    have lcq := leadingCoeff_ne_zero.mpr nq
    have lcp := leadingCoeff_ne_zero.mpr np
    have nz : z ≠ 0 := mul_ne_zero (C_ne_zero.mpr lcp) (pow_ne_zero _ X_ne_zero)
    have left : C Q.leadingCoeff * P ≠ 0 := mul_ne_zero (C_ne_zero.mpr lcq) np
    have deg : (C Q.leadingCoeff * P).degree = (z * Q).degree := by
      rw [degree_eq_natDegree left,degree_eq_natDegree (mul_ne_zero nz nq),
        natDegree_C_mul lcq,natDegree_mul nz nq]
      unfold z
      rw [natDegree_C_mul lcp,natDegree_X_pow,Nat.sub_add_cancel le]
    have top : (C Q.leadingCoeff * P).leadingCoeff = (z*Q).leadingCoeff := by
      simp only [z,leadingCoeff_mul,leadingCoeff_C,leadingCoeff_X_pow,mul_one]
      exact mul_comm _ _
    have left_r : r ∈ I :=
      I.sub_mem (I.mul_mem_left _ hP) (I.mul_mem_left _ inQ)
    have dr : ∃ b : S, b ≠ 0 ∧ Q ∣ C b * r := by
      by_cases nr : r = 0
      · exact ⟨1,one_ne_zero,by simp [nr]⟩
      have lt : r.natDegree < (C Q.leadingCoeff * P).natDegree :=
        natDegree_lt_natDegree nr (degree_sub_lt_left deg left top)
      rw [natDegree_C_mul lcq] at lt
      exact ih r lt left_r
    obtain ⟨b,nb,hb⟩ := dr
    refine ⟨b*Q.leadingCoeff,mul_ne_zero nb lcq,?_⟩
    rw [map_mul,mul_assoc,show C Q.leadingCoeff * P = r + z * Q from (sub_add_cancel _ _).symm,
      mul_add]
    exact dvd_add hb (dvd_mul_of_dvd_right (dvd_mul_left Q z) _)

section
variable {L : Type} [Field L] (u : Polynomial S →+* L)

/-- Multiplying by a coefficient does not change vanishing at the
generic point. An auxiliary polynomial nonzero there separates all
fibres away from finitely many parameter values. -/
lemma exclude {P : Polynomial S} (hP : Least (RingHom.ker u) P)
    (base : ∀ a : S, a ≠ 0 → u (C a) ≠ 0)
    (B : Polynomial S) (hb : u B ≠ 0) :
    ∃ c : S, c ≠ 0 ∧ C c ∈ Ideal.span ({P,B} : Set (Polynomial S)) := by
  let I := Ideal.span ({P,B} : Set (Polynomial S))
  have ip : P ∈ I := Ideal.subset_span (by simp)
  have ib : B ∈ I := Ideal.subset_span (by simp)
  obtain ⟨Q,hQ⟩ := choose_least I ⟨P,ip,hP.2.1⟩
  obtain ⟨a,na,hb'⟩ := clear_divides Q hQ B ib
  have nq : u Q ≠ 0 := by
    intro bad
    obtain ⟨w,hw⟩ := hb'
    have h := congrArg u hw
    rw [map_mul,map_mul,bad,zero_mul] at h
    exact mul_ne_zero (base _ na) hb h
  obtain ⟨b,nb,w,eq⟩ := clear_divides Q hQ P ip
  have nw : w ≠ 0 := by
    intro bad
    rw [bad,mul_zero] at eq
    exact mul_ne_zero (C_ne_zero.mpr nb) hP.2.1 eq
  have uw : u w = 0 := by
    have e := congrArg u eq
    rw [map_mul,map_mul,show u P = 0 from hP.1,mul_zero] at e
    exact (mul_eq_zero.mp e.symm).resolve_left nq
  have low := hP.2.2 w uw nw
  have hd := congrArg Polynomial.natDegree eq
  rw [natDegree_C_mul nb,natDegree_mul hQ.2.1 nw] at hd
  have zero : Q.natDegree = 0 := by omega
  refine ⟨Q.coeff 0,?_,?_⟩
  · intro h
    exact hQ.2.1 (by rw [eq_C_of_natDegree_eq_zero zero,h,map_zero])
  · rw [← eq_C_of_natDegree_eq_zero zero]
    exact hQ.1
end
end Division

abbrev Bi := Polynomial (Polynomial ℝ)

def atPair (s y : ℝ) : Bi →+* ℝ := Polynomial.eval₂RingHom (Polynomial.evalRingHom s) y

lemma away_zero {q : Polynomial ℝ} (nq : q ≠ 0) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), q.eval s ≠ 0 := by
  have le : 𝓝[>] (0:ℝ) ≤ Filter.cofinite :=
    (nhdsWithin_mono 0 (show Ioi (0:ℝ) ⊆ {0}ᶜ from fun _ h => (ne_of_gt h))).trans
      (nhdsNE_le_cofinite _)
  exact (Polynomial.eventually_cofinite_not_isRoot nq).filter_mono le

lemma away {L : Type} [Field L] (u : Bi →+* L) {P : Bi} (hP : Least (RingHom.ker u) P)
    (base : ∀ a : Polynomial ℝ, a ≠ 0 → u (C a) ≠ 0) (B : Bi) (hb : u B ≠ 0) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ y : ℝ, atPair s y P = 0 → atPair s y B ≠ 0 := by
  obtain ⟨c,nc,hc⟩ := exclude u hP base B hb
  filter_upwards [away_zero nc] with s hs
  intro y hp hy
  have sub : Ideal.span ({P,B} : Set Bi) ≤ RingHom.ker (atPair s y) := by
    apply Ideal.span_le.mpr
    rintro q (rfl | h)
    · exact hp
    · rw [Set.mem_singleton_iff] at h
      exact h.symm ▸ hy
  apply hs
  have h : atPair s y (C c) = 0 := sub hc
  simpa [atPair] using h

end
end TameCurve

namespace TameCurve
open Polynomial Filter Set
open scoped Topology
noncomputable section

abbrev Plane := ℝ × ℝ

def dParam (P : Bi) : Bi :=
  Bivariate.swap (derivative (Bivariate.swap P))

def D (P : Bi) : Bi := -(C X * dParam P)

def excess (P : Bi) (k : ℝ) : Bi :=
  (C (C k) * D P - derivative P) * derivative P

def value (P : Bi) (p : Plane) := atPair p.1 p.2 P

@[simp] lemma atPair_C (x y : ℝ) (a : Polynomial ℝ) : atPair x y (C a) = a.eval x := by
  simp [atPair]

@[simp] lemma atPair_X (x y : ℝ) : atPair x y X = y := by simp [atPair]

lemma atPair_swap (x y : ℝ) (P : Bi) :
    atPair x y (Bivariate.swap P) = atPair y x P := by
  change eval₂ (evalRingHom x) y _ = eval₂ (evalRingHom y) x _
  rw [eval₂_evalRingHom,eval₂_evalRingHom,← coe_aevalAeval_eq_evalEval,
    ← coe_aevalAeval_eq_evalEval,Bivariate.aevalAeval_swap]

lemma dParam_C (a : Polynomial ℝ) : dParam (C a) = C (derivative a) := by
  simp only [dParam,Bivariate.swap_C,derivative_map,Bivariate.swap_map_C]

lemma dParam_add (P Q : Bi) : dParam (P+Q) = dParam P + dParam Q := by
  simp only [dParam,map_add]

lemma dParam_mul_X (P : Bi) : dParam (P*X) = dParam P * X := by
  simp only [dParam,map_mul,derivative_mul,Bivariate.swap_Y,derivative_C,mul_zero,
    add_zero,Bivariate.swap_X]

lemma smooth_value (P : Bi) : ContDiff ℝ 1 (value P) := by
  unfold value
  induction P using Polynomial.induction_on with
  | C a =>
    simp only [atPair_C]
    exact (a.contDiff_aeval (𝕜 := ℝ) 1).comp contDiff_fst
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc]
    simp only [map_mul,atPair_X]
    simpa only [map_mul] using ih.mul (contDiff_snd (𝕜 := ℝ) (n := 1) (E := ℝ) (F := ℝ))

lemma deriv_y (P : Bi) (s y : ℝ) :
    HasDerivAt (fun r => atPair s r P) (atPair s y (derivative P)) y := by
  have h := (P.map (evalRingHom s)).hasDerivAt y
  simpa only [atPair,coe_eval₂RingHom,eval₂_eq_eval_map,derivative_map] using h

lemma deriv_x (P : Bi) (s y : ℝ) :
    HasDerivAt (fun r => atPair r y P) (atPair s y (dParam P)) s := by
  simpa only [dParam,atPair_swap] using deriv_y (Bivariate.swap P) y s

lemma partial_x {f : Plane → ℝ} (hf : ContDiff ℝ 1 f) (p : Plane) (a : ℝ)
    (h : HasDerivAt (fun s => f (s,p.2)) a p.1) : fderiv ℝ f p (1,0) = a := by
  have path : HasDerivAt (fun s : ℝ => (s,p.2)) (1,0) p.1 :=
    (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
  have df := (hf.differentiable one_ne_zero p).hasFDerivAt
  exact (df.comp_hasDerivAt p.1 path).unique h

lemma partial_y {f : Plane → ℝ} (hf : ContDiff ℝ 1 f) (p : Plane) (a : ℝ)
    (h : HasDerivAt (fun y => f (p.1,y)) a p.2) : fderiv ℝ f p (0,1) = a := by
  have path : HasDerivAt (fun y : ℝ => (p.1,y)) (0,1) p.2 :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
  have df := (hf.differentiable one_ne_zero p).hasFDerivAt
  exact (df.comp_hasDerivAt p.2 path).unique h

lemma stationary {f g : Plane → ℝ} {p : Plane} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (maximum : IsLocalMaxOn g {x | f x = f p} p) (E : fderiv ℝ f p (0,1) ≠ 0) :
    fderiv ℝ f p (0,1) * fderiv ℝ g p (1,0) =
    fderiv ℝ f p (1,0) * fderiv ℝ g p (0,1) := by
  have ext : IsLocalExtrOn g {x | f x = f p} p := .inr maximum
  obtain ⟨a,b,ne,h⟩ := ext.exists_multipliers_of_hasStrictFDerivAt_1d
    (hf.hasStrictFDerivAt one_ne_zero) (hg.hasStrictFDerivAt one_ne_zero)
  have ev (v : Plane) : a * fderiv ℝ f p v + b * fderiv ℝ g p v = 0 := by
    exact DFunLike.congr_fun h v
  have bn : b ≠ 0 := by
    intro z
    have e := ev (0,1)
    rw [z,zero_mul,add_zero] at e
    exact ne (Prod.ext ((mul_eq_zero.mp e).resolve_right E) z)
  apply mul_left_cancel₀ bn
  linear_combination fderiv ℝ f p (0,1) * ev (1,0) - fderiv ℝ f p (1,0) * ev (0,1)

end
end TameCurve

namespace TameCurve
open Polynomial Filter Set
open scoped Topology
noncomputable section

def peak (b k : ℝ) (p : Plane) := p.1 * (b - p.1) * Real.exp (-k * p.2)

lemma smooth_peak (b k : ℝ) : ContDiff ℝ 1 (peak b k) := by
  unfold peak
  fun_prop

lemma peak_x (b k : ℝ) (p : Plane) :
    fderiv ℝ (peak b k) p (1,0) = (b-2*p.1) * Real.exp (-k*p.2) := by
  apply partial_x (smooth_peak _ _)
  unfold peak
  have hx := hasDerivAt_id' p.1
  rw [show b - 2*p.1 = 1*(b-p.1) + p.1*(0-1) by ring]
  exact (hx.mul ((hasDerivAt_const p.1 b).sub hx)).mul_const (Real.exp (-k*p.2))

lemma peak_y (b k : ℝ) (p : Plane) :
    fderiv ℝ (peak b k) p (0,1) = p.1 * (b-p.1) * (Real.exp (-k*p.2) * -k) := by
  apply partial_y (smooth_peak _ _)
  unfold peak
  simpa only [mul_one] using
    (((hasDerivAt_id' p.2).const_mul (-k)).exp).const_mul (p.1 * (b - p.1))

/-- The barrier vanishes at both ends. A positive local maximum along
a regular branch forces the signed logarithmic slope to be below one. -/
lemma peak_test {P : Bi} {b k : ℝ} {p : Plane} (pos : 0 < p.1) (lt : p.1 < b)
    (ne : value (derivative P) p ≠ 0)
    (maximum : IsLocalMaxOn (peak b k) {u | value P u = value P p} p) :
    value (excess P k) p < 0 := by
  have ex : fderiv ℝ (value P) p (1,0) = value (dParam P) p :=
    partial_x (smooth_value P) p _ (deriv_x P _ _)
  have ey : fderiv ℝ (value P) p (0,1) = value (derivative P) p :=
    partial_y (smooth_value P) p _ (deriv_y P _ _)
  have eq := stationary (smooth_value P) (smooth_peak b k) maximum (by rw [ey]; exact ne)
  rw [ex,ey,peak_x,peak_y] at eq
  have stat : value (derivative P) p * (b - 2*p.1) =
      value (dParam P) p * (p.1 * (b-p.1) * -k) := by
    apply mul_right_cancel₀ (Real.exp_pos (-k*p.2)).ne'
    linear_combination eq
  have E : value (excess P k) p =
      (k * (-(p.1 * value (dParam P) p)) - value (derivative P) p) * value (derivative P) p := by
    simp [excess,D,value]
  have id : (b-p.1) * value (excess P k) p = -(p.1 * (value (derivative P) p)^2) := by
    rw [E]
    linear_combination -(value (derivative P) p) * stat
  apply neg_of_mul_neg_right _ (sub_nonneg.mpr lt.le)
  rw [id]
  exact neg_neg_of_pos (mul_pos pos (sq_pos_of_ne_zero ne))

/-- A regular algebraic curve inside a bounded strip cannot have a
logarithmic velocity bounded away from zero on a whole branch ending
at the zero parameter. No global parametrisation is chosen. -/
lemma strip {P : Bi} {b k M : ℝ}
    (exclude : ∀ s ∈ Ioc 0 b, ∀ y : ℝ, atPair s y P = 0 →
      atPair s y (derivative P) ≠ 0 ∧ atPair s y (excess P k) ≠ 0 ∧ y ≠ M ∧ y ≠ -M)
    {s y : ℝ} (hs : 0 < s) (lt : s < b) (hy : |y| ≤ M)
    (zero : atPair s y P = 0) : atPair s y (excess P k) < 0 := by
  by_contra! bad
  let A := (Icc 0 b ×ˢ Icc (-M) M) ∩
    ({p | value P p = 0} ∩ {p | 0 ≤ value (excess P k) p})
  have compact : IsCompact A := by
    exact (isCompact_Icc.prod isCompact_Icc).inter_right
      ((isClosed_eq (smooth_value _).continuous continuous_const).inter
        (isClosed_le continuous_const (smooth_value _).continuous))
  have init : (s,y) ∈ A := ⟨⟨⟨hs.le,lt.le⟩,abs_le.mp hy⟩,zero,bad⟩
  obtain ⟨p,hp,best⟩ := compact.exists_isMaxOn ⟨_,init⟩ (smooth_peak b k).continuous.continuousOn
  have pos : 0 < peak b k p :=
    (mul_pos (mul_pos hs (sub_pos.mpr lt)) (Real.exp_pos (-k*y))).trans_le (best init)
  obtain ⟨⟨⟨a0,a1⟩,⟨lo,hi⟩⟩,hP,he⟩ := hp
  have ps : 0 < p.1 := a0.lt_of_ne fun e => by
    simp [peak,← e] at pos
  have pb : p.1 < b := a1.lt_of_ne fun e => by
    simp [peak,e] at pos
  obtain ⟨nz,nx,nu,nl⟩ := exclude p.1 ⟨ps,pb.le⟩ p.2 hP
  have m : IsLocalMaxOn (peak b k) {u | value P u = value P p} p := by
    have around : Ioo 0 b ×ˢ Ioo (-M) M ∈ 𝓝 p :=
      (isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨⟨ps,pb⟩,lo.lt_of_ne nl.symm,hi.lt_of_ne nu⟩
    have npos : 0 < value (excess P k) p := lt_of_le_of_ne he (Ne.symm nx)
    have nearby := ((smooth_value (excess P k)).continuous.continuousAt).eventually
      (lt_mem_nhds npos)
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds around, mem_nhdsWithin_of_mem_nhds nearby] with q hq hbox g
    apply best
    exact ⟨⟨Ioo_subset_Icc_self hbox.1,Ioo_subset_Icc_self hbox.2⟩,
      (show value P q = value P p from hq).trans hP, le_of_lt g⟩
  exact (not_lt_of_ge he) (peak_test ps pb nz m)

end
end TameCurve

namespace TameCurve
open Polynomial Filter Set
open scoped Topology
noncomputable section

variable {L : Type} [Field L] (u : Bi →+* L) {P : Bi}

lemma regular (hP : Least (RingHom.ker u) P)
    (base : ∀ a : Polynomial ℝ, a ≠ 0 → u (C a) ≠ 0) :
    u (derivative P) ≠ 0 := by
  have pos : P.natDegree ≠ 0 := by
    intro h
    have h0 := eq_C_of_natDegree_eq_zero h
    have nz : P.coeff 0 ≠ 0 := by
      intro z
      rw [z,map_zero] at h0
      exact hP.2.1 h0
    apply base _ nz
    rw [← h0]
    exact hP.1
  intro h
  exact (natDegree_derivative_lt pos).not_ge
    (hP.2.2 _ h (derivative_ne_zero.mpr pos))

lemma slope (hP : Least (RingHom.ker u) P)
    (base : ∀ a : Polynomial ℝ, a ≠ 0 → u (C a) ≠ 0)
    {k M : ℝ} (nz : u (excess P k) ≠ 0)
    (na : u (X - C (C M)) ≠ 0) (nb : u (X - C (C (-M))) ≠ 0) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ y : ℝ, |y| ≤ M → atPair s y P = 0 →
      atPair s y (excess P k) < 0 := by
  have all : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ y : ℝ, atPair s y P = 0 →
      atPair s y (derivative P) ≠ 0 ∧ atPair s y (excess P k) ≠ 0 ∧ y ≠ M ∧ y ≠ -M := by
    filter_upwards [away u hP base _ (regular u hP base), away u hP base _ nz,
      away u hP base _ na, away u hP base _ nb] with s hq hk ha hb
    intro y h
    exact ⟨hq _ h,hk _ h,by simpa only [map_sub,atPair_X,atPair_C,eval_C,Ne,sub_eq_zero] using ha _ h,
      by simpa only [map_sub,atPair_X,atPair_C,eval_C,Ne,sub_eq_zero] using hb _ h⟩
  obtain ⟨b,hb,avoid⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp all
  filter_upwards [Ioo_mem_nhdsGT hb] with s hs
  intro y hy h
  exact strip (fun _ hh => avoid hh) hs.1 hs.2 hy h

end
end TameCurve

/-! A univariate real version of the lift in the proof of
wp-hodge-conjecture.R2.H3.R1.H1.R1.H2 by @William7743. -/
namespace TameCurve
open Polynomial Filter Set
open scoped Topology
noncomputable section

open Algebra

lemma smooth_fields (F K : Type) [Field F] [Field K] [Algebra F K] [CharZero F] :
    FormallySmooth F K := by
  obtain ⟨s,h⟩ := exists_isTranscendenceBasis F K
  let : Algebra.IsAlgebraic (IntermediateField.adjoin F (Set.range ((↑) : s → K))) K :=
    h.isAlgebraic_field
  exact FormallySmooth.of_algebraicIndependent_of_isSeparable h.1

lemma smooth_domain (R K : Type) [CommRing R] [IsDomain R] [CharZero R]
    [Field K] [Algebra R K] [FaithfulSMul R K] :
    FormallySmooth R K := by
  let : Algebra (FractionRing R) K := FractionRing.liftAlgebra R K
  let : IsScalarTower R (FractionRing R) K := FractionRing.isScalarTower_liftAlgebra R K
  let : CharZero (FractionRing R) :=
    charZero_of_injective_algebraMap (IsFractionRing.injective R (FractionRing R))
  let : FormallySmooth R (FractionRing R) := .of_isLocalization (nonZeroDivisors R)
  let : FormallySmooth (FractionRing R) K := smooth_fields _ _
  exact FormallySmooth.comp R (FractionRing R) K

open TrivSqZeroExt

lemma square_zero (K : Type) [Field K] (a b : TrivSqZeroExt K K)
    (ha : a.fst = 0) (hb : b.fst = 0) : a * b = 0 := by
  apply TrivSqZeroExt.ext
  · simp [ha]
  · simp [ha,hb]

theorem lift_log {K : Type} [Field K] [Algebra ℝ K] (x : K)
    (hx : Function.Injective (Polynomial.aeval x : Polynomial ℝ →ₐ[ℝ] K)) :
    ∃ d : K →ₐ[ℝ] TrivSqZeroExt K K, (∀ u, (d u).fst = u) ∧ (d x).snd = x := by
  let f : (Polynomial ℝ) →ₐ[ℝ] K := Polynomial.aeval x
  let t : TrivSqZeroExt K K := (x,x)
  let g : Polynomial ℝ →ₐ[ℝ] TrivSqZeroExt K K := Polynomial.aeval t
  let p : (TrivSqZeroExt K K) →ₐ[ℝ] K := TrivSqZeroExt.fstHom ℝ K K
  have gx : g Polynomial.X = t := Polynomial.aeval_X (R := ℝ) t
  have fx : f Polynomial.X = x := Polynomial.aeval_X (R := ℝ) x
  have h : p.comp g = f := by
    apply Polynomial.algHom_ext
    rw [AlgHom.comp_apply]
    rw [gx,fx]
    rfl
  let : Algebra (Polynomial ℝ) K := f.toAlgebra
  let : Algebra (Polynomial ℝ) (TrivSqZeroExt K K) := g.toAlgebra
  let : FaithfulSMul (Polynomial ℝ) K := (faithfulSMul_iff_algebraMap_injective (Polynomial ℝ) K).2 hx
  let : Algebra.FormallySmooth (Polynomial ℝ) K := smooth_domain (Polynomial ℝ) K
  let q : (TrivSqZeroExt K K) →ₐ[(Polynomial ℝ)] K :=
    { p.toRingHom with
      commutes' := fun r => DFunLike.congr_fun h r }
  have sur : Function.Surjective q := fun y => ⟨TrivSqZeroExt.inl y,rfl⟩
  have nil : IsNilpotent (RingHom.ker q.toRingHom) := by
    refine ⟨2, ?_⟩
    refine (_root_.pow_two (RingHom.ker q.toRingHom)).trans ?_
    change _ = (⊥ : Ideal (TrivSqZeroExt K K))
    apply le_bot_iff.mp
    apply Ideal.mul_le.mpr
    intro a ha b' hb
    exact (Ideal.mem_bot).mpr (square_zero K a b' ha hb)
  let e := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id (Polynomial ℝ) K) q sur nil
  have he (r : (Polynomial ℝ)) : e (f r) = g r := e.commutes r
  let D : K →ₐ[ℝ] (TrivSqZeroExt K K) :=
    { e.toRingHom with
      commutes' := fun c => by
        have eq := he (algebraMap ℝ (Polynomial ℝ) c)
        rw [f.commutes, g.commutes] at eq
        exact eq }
  refine ⟨D,?_,?_⟩
  · exact fun u => Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id (Polynomial ℝ) K) q sur nil u
  · have v := he Polynomial.X
    rw [fx, gx] at v
    exact congrArg TrivSqZeroExt.snd v

end
end TameCurve

namespace TameCurve
open Polynomial Filter Set
open scoped Topology
noncomputable section

structure Arc {ι : Type} (l : Filter ι) (t : ι → ℝ)
    (K : Type) [Field K] [Algebra ℝ K] [Algebra (Polynomial ℝ) K] where
  g : (ι → ℝ) →ₐ[ℝ] K
  onto : Function.Surjective g
  ker : ∀ f h, g f = g h ↔ f =ᶠ[l] h
  small : Tendsto t l (𝓝[>] 0)
  base : ∀ p : Polynomial ℝ, algebraMap (Polynomial ℝ) K p = aeval (g t) p
  d : K →ₐ[ℝ] TrivSqZeroExt K K
  fst : ∀ x, (d x).fst = x
  log : (d (g t)).snd = g t

lemma const_alg {ι : Type} (u : Ultrafilter ι) :
    ∃ F : Algebra ℝ (Germ (u : Filter ι) ℝ),
      ∀ z : ℝ, @algebraMap ℝ _ _ _ F z = Germ.const z := by
  let f : ℝ →+* Germ (u : Filter ι) ℝ :=
    { toFun := fun z => Germ.const z
      map_one' := rfl
      map_zero' := rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  exact ⟨f.toAlgebra,fun _ => rfl⟩

lemma g_eval {ι K : Type} [Field K] [Algebra ℝ K]
    (g : (ι → ℝ) →ₐ[ℝ] K) (t : ι → ℝ) (p : Polynomial ℝ) :
    g (fun i => p.eval (t i)) = (aeval (g t) p : K) := by
  have m_add (f h : ι → ℝ) : g (fun i => f i + h i) = g f + g h := map_add g f h
  have m_mul (f h : ι → ℝ) : g (fun i => f i * h i) = g f * g h := map_mul g f h
  induction p using Polynomial.induction_on with
  | C a =>
    simp only [eval_C,aeval_C]
    exact g.commutes a
  | add p q hp hq => simp only [eval_add,map_add,m_add,hp,hq]
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc]
    simp only [eval_mul,eval_X,map_mul,aeval_X,m_mul] at ih ⊢
    rw [ih]

lemma makeArc {ι : Type} (u : Ultrafilter ι) {t : ι → ℝ}
    (ht : Tendsto t (u : Filter ι) (𝓝[>] 0)) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra ℝ K) (_ : Algebra (Polynomial ℝ) K)
      (_ : FaithfulSMul (Polynomial ℝ) K), Nonempty (Arc (u : Filter ι) t K) := by
  obtain ⟨alg,hc⟩ := const_alg u
  let G := Germ (u : Filter ι) ℝ
  let g : (ι → ℝ) →ₐ[ℝ] G :=
    { toFun := fun f => Germ.ofFun f
      map_zero' := rfl
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun z => (hc z).symm }
  have onto : Function.Surjective g := fun y =>
    Germ.inductionOn y (fun f => ⟨f,rfl⟩)
  have ker (f h) : g f = g h ↔ f =ᶠ[(u : Filter ι)] h := Germ.coe_eq
  have inj : Function.Injective (aeval (g t) : Polynomial ℝ →ₐ[ℝ] G) := by
    intro p q e
    by_contra hn
    have he : g (fun i => (p-q).eval (t i)) = g 0 := by
      rw [g_eval,map_sub,e,sub_self,map_zero]
    obtain ⟨i,eq,nz⟩ := (((ker _ _).mp he).and
      (ht.eventually (away_zero (sub_ne_zero.mpr hn)))).exists
    exact nz eq
  obtain ⟨d,fst,log⟩ := lift_log _ inj
  let : Algebra (Polynomial ℝ) G := (aeval (g t) : Polynomial ℝ →ₐ[ℝ] G).toAlgebra
  let : FaithfulSMul (Polynomial ℝ) G :=
    (faithfulSMul_iff_algebraMap_injective (Polynomial ℝ) G).2 inj
  exact ⟨G,inferInstance,alg,inferInstance,inferInstance,⟨⟨g,onto,ker,ht,fun _ => rfl,d,fst,log⟩⟩⟩

end
end TameCurve

namespace TameCurve
open Polynomial Filter Set
open scoped Topology
noncomputable section

lemma strip_powers {R : Type} [CommRing R] {p : Polynomial R} (hp : p ≠ 0) :
    ∃ n : ℕ, ∃ q : Polynomial R, p = X^n * q ∧ q.coeff 0 ≠ 0 := by
  obtain ⟨q,e,h⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp 0
  rw [map_zero,sub_zero] at e h
  exact ⟨_,q,e,mt X_dvd_iff.mpr h⟩

lemma power_gap {ι : Type} {l : Filter ι} {t w : ι → ℝ}
    (ht : Tendsto t l (𝓝[>] 0)) (hw : Tendsto w l (𝓝 0)) {P : Bi} (np : P ≠ 0)
    (rel : ∀ᶠ i in l, atPair (t i) (w i) P = 0) :
    ∃ n : ℕ, 0 < n ∧ ∀ᶠ i in l, |w i|^n ≤ t i := by
  have ns : Bivariate.swap P ≠ 0 := by
    intro h
    apply np
    rw [← Bivariate.swap_swap_apply P,h,map_zero]
  obtain ⟨m,Q,eq,nq⟩ := strip_powers ns
  obtain ⟨a,r,er,nr⟩ := strip_powers nq
  have rp : 0 < |r.eval 0| := abs_pos.mpr (by rwa [← coeff_zero_eq_eval_zero])
  let R := Q.divX
  have lim := (((smooth_value R).continuous.tendsto (0,0)).comp
    (hw.prodMk_nhds (ht.mono_right nhdsWithin_le_nhds)))
  have small : ∀ᶠ i in l, |w i * atPair (w i) (t i) R| < |r.eval (w i)| := by
    exact (hw.mul lim).abs.eventually_lt ((r.continuous.tendsto _).comp hw).abs (by simpa using rp)
  refine ⟨a+1,Nat.succ_pos _,?_⟩
  filter_upwards [small,ht.eventually self_mem_nhdsWithin,rel] with i h pos hz
  change 0 < t i at pos
  rw [← atPair_swap,eq,map_mul,map_pow,atPair_X] at hz
  have hq := (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ pos.ne')
  have he : t i * atPair (w i) (t i) R + (w i)^a * r.eval (w i) = 0 := by
    have e : atPair (w i) (t i) (X * R + C (Q.coeff 0)) = 0 := by
      rw [show X * R + C (Q.coeff 0) = Q from X_mul_divX_add Q,hq]
    rwa [map_add,map_mul,atPair_X,atPair_C,er,eval_mul,eval_pow,eval_X] at e
  have ha : (w i)^(a+1) * r.eval (w i) = -(t i * (w i * atPair (w i) (t i) R)) := by
    rw [pow_succ]
    linear_combination w i * he
  apply le_of_mul_le_mul_right _ ((abs_nonneg _).trans_lt h)
  rw [← abs_pow,← abs_mul,ha,abs_neg,abs_mul,abs_of_pos pos]
  exact mul_le_mul_of_nonneg_left h.le pos.le

end
end TameCurve

namespace TameCurve
open Polynomial Filter Set
open scoped Topology
noncomputable section

namespace Arc
variable {ι K : Type} {l : Filter ι} {t : ι → ℝ}
  [Field K] [Algebra ℝ K] [Algebra (Polynomial ℝ) K]
variable (A : Arc l t K)

def vel (x : K) : K := (A.d x).snd

lemma vel_add (x y : K) : A.vel (x+y) = A.vel x + A.vel y := by
  rw [vel,map_add]
  rfl

lemma vel_mul (x y : K) : A.vel (x*y) = x * A.vel y + A.vel x * y := by
  have h (a b : TrivSqZeroExt K K) : (a*b).snd = a.fst*b.snd + a.snd*b.fst := rfl
  rw [vel,map_mul,h,A.fst,A.fst]
  rfl

lemma vel_zero : A.vel 0 = 0 := by rw [vel,map_zero]; rfl

lemma vel_const (c : ℝ) : A.vel (algebraMap ℝ K c) = 0 := by
  rw [vel,A.d.commutes]
  rfl

lemma vel_t : A.vel (A.g t) = A.g t := A.log

lemma vel_param (p : Polynomial ℝ) :
    A.vel (aeval (A.g t) p) = A.g t * aeval (A.g t) (derivative p) := by
  induction p using Polynomial.induction_on with
  | C a => rw [aeval_C,vel_const,derivative_C,map_zero,mul_zero]
  | add p q hp hq => rw [map_add,vel_add,hp,hq,map_add,map_add,mul_add]
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc,map_mul,vel_mul,ih,derivative_mul (g := X),derivative_X]
    simp only [map_add,map_mul,map_one,aeval_X,vel_t]
    ring

def pair (a : ι → ℝ) : Bi →+* K := (aeval (A.g a) : Bi →ₐ[Polynomial ℝ] K).toRingHom

lemma pair_C (a : ι → ℝ) (p : Polynomial ℝ) :
    A.pair a (C p) = aeval (A.g t) p :=
  (aeval_C _ _).trans (A.base _)

lemma pair_X (a : ι → ℝ) : A.pair a X = A.g a := aeval_X _

lemma pair_eval (a : ι → ℝ) (P : Bi) :
    A.g (fun i => atPair (t i) (a i) P) = A.pair a P := by
  have m_add (f h : ι → ℝ) : A.g (fun i => f i + h i) = A.g f + A.g h := map_add A.g f h
  have m_mul (f h : ι → ℝ) : A.g (fun i => f i * h i) = A.g f * A.g h := map_mul A.g f h
  induction P using Polynomial.induction_on with
  | C p =>
    simp only [atPair_C,pair_C,g_eval]
  | add p q hp hq => simp only [map_add,m_add,hp,hq]
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc]
    simp only [map_mul,atPair_X,m_mul,pair_X] at ih ⊢
    rw [ih]

lemma vel_pair (a : ι → ℝ) (P : Bi) :
    A.vel (A.pair a P) = A.g t * A.pair a (dParam P) +
        A.vel (A.g a) * A.pair a (derivative P) := by
  induction P using Polynomial.induction_on with
  | C p => rw [pair_C,vel_param,dParam_C,pair_C,derivative_C,map_zero,mul_zero,add_zero]
  | add p q hp hq =>
    rw [map_add,vel_add,hp,hq,dParam_add,map_add,map_add,map_add]
    ring
  | monomial n c ih =>
    rw [pow_succ,← mul_assoc,map_mul,vel_mul,ih,dParam_mul_X,derivative_mul (g := X),derivative_X]
    simp only [map_mul,map_add,map_one,pair_X]
    ring

lemma implicit (a : ι → ℝ) {P : Bi} (eq : A.pair a P = 0) :
    A.vel (A.g a) * A.pair a (derivative P) = A.pair a (D P) := by
  have h := A.vel_pair a P
  rw [eq,vel_zero] at h
  rw [D,map_neg,map_mul,pair_C,aeval_X]
  exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans h.symm)


end Arc

end
end TameCurve

namespace TameCurve
open Polynomial Filter Set
open scoped Topology
noncomputable section

namespace Arc
variable {ι K : Type} {l : Filter ι} {t : ι → ℝ}
  [Field K] [Algebra ℝ K] [Algebra (Polynomial ℝ) K]
variable (A : Arc l t K)

lemma pair_zero {a : ι → ℝ} {P : Bi} (h : A.pair a P = 0) :
    ∀ᶠ i in l, atPair (t i) (a i) P = 0 := by
  exact (A.ker _ 0).mp ((A.pair_eval a P).trans (h.trans (map_zero A.g).symm))

lemma pair_alg {a : ι → ℝ} (ha : IsAlgebraic (Polynomial ℝ) (A.g a)) (P : Bi) :
    IsAlgebraic (Polynomial ℝ) (A.pair a P) := by
  induction P using Polynomial.induction_on with
  | C p =>
    rw [pair_C,← A.base]
    exact isAlgebraic_algebraMap _
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | monomial n c ih =>
    rw [pow_succ,← mul_assoc,map_mul,pair_X]
    exact ih.mul ha

lemma get_least {a : ι → ℝ} (ha : IsAlgebraic (Polynomial ℝ) (A.g a)) :
    ∃ P, Least (RingHom.ker (A.pair a)) P := by
  obtain ⟨P,np,hp⟩ := ha
  exact choose_least _ ⟨P,hp,np⟩

variable [FaithfulSMul (Polynomial ℝ) K]

lemma on_param (a : ι → ℝ) (p : Polynomial ℝ) (np : p ≠ 0) :
    A.pair a (C p) ≠ 0 := by
  rw [pair_C,← A.base]
  exact (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective ..)).2 np

lemma vel_alg {a : ι → ℝ} (ha : IsAlgebraic (Polynomial ℝ) (A.g a)) :
    IsAlgebraic (Polynomial ℝ) (A.vel (A.g a)) := by
  obtain ⟨P,hP⟩ := A.get_least ha
  have reg := regular _ hP (A.on_param a)
  rw [(eq_div_iff reg).mpr (A.implicit a (show A.pair a P = 0 from hP.1))]
  rw [div_eq_mul_inv]
  exact (A.pair_alg ha _).mul (A.pair_alg ha _).inv

variable [l.NeBot]

omit [FaithfulSMul (Polynomial ℝ) K] in
lemma avoid_constant {a : ι → ℝ} {c : ℝ} (avoid : ∀ᶠ i in l, a i ≠ c) :
    A.pair a (X - C (C c)) ≠ 0 := by
  intro h
  obtain ⟨i,bad,ne⟩ := ((A.pair_zero h).and avoid).exists
  exact ne (by simpa only [map_sub,atPair_X,atPair_C,eval_C,sub_eq_zero] using bad)

lemma scale_vel {a w : ι → ℝ} {M : ℝ} (bound : ∀ᶠ i in l, |a i| < M)
    (ha : IsAlgebraic (Polynomial ℝ) (A.g a)) (hw : A.g w = A.vel (A.g a)) (k : ℝ) :
    ∀ᶠ i in l, k * w i ≤ 1 := by
  obtain ⟨P,hP⟩ := A.get_least ha
  have hz : A.pair a P = 0 := hP.1
  have ha' := A.pair_zero hz
  have reg := regular _ hP (A.on_param a)
  have ne := A.small.eventually (away _ hP (A.on_param a) _ reg)
  have bad : ∀ᶠ i in l, atPair (t i) (a i) (excess P k) ≤ 0 := by
    by_cases e : A.pair a (excess P k) = 0
    · exact (A.pair_zero e).mono fun _ h => h.le
    have avoid₁ : ∀ᶠ i in l, a i ≠ M := bound.mono fun _ h => (abs_lt.mp h).2.ne
    have avoid₂ : ∀ᶠ i in l, a i ≠ -M := bound.mono fun _ h => (abs_lt.mp h).1.ne'
    have sl := A.small.eventually (slope _ hP (A.on_param a) e
      (A.avoid_constant avoid₁) (A.avoid_constant avoid₂))
    filter_upwards [sl,ha',bound] with i hs hi hb using (hs _ hb.le hi).le
  have v : ∀ᶠ i in l, w i * atPair (t i) (a i) (derivative P) = atPair (t i) (a i) (D P) := by
    let f := fun i => atPair (t i) (a i) (derivative P)
    let h := fun i => atPair (t i) (a i) (D P)
    apply (A.ker (w*f) h).mp
    unfold h f
    rw [map_mul,hw,A.pair_eval,A.pair_eval,A.implicit a hz]
  filter_upwards [bad,ne,v,ha'] with i hb hn hv hi
  have nz := sq_pos_of_ne_zero (hn _ hi)
  rw [excess,map_mul,map_sub,map_mul,atPair_C,eval_C,← hv] at hb
  apply le_of_mul_le_mul_right _ nz
  linear_combination hb

end Arc

end
end TameCurve

namespace TameCurve
open Polynomial Filter Set
open scoped Topology
noncomputable section

namespace Arc
variable {ι K : Type} {l : Filter ι} {t : ι → ℝ}
  [Field K] [Algebra ℝ K] [Algebra (Polynomial ℝ) K]
variable (A : Arc l t K)


variable [FaithfulSMul (Polynomial ℝ) K] [l.NeBot]

lemma vel_small {a w : ι → ℝ} {M : ℝ} (bound : ∀ᶠ i in l, |a i| < M)
    (ha : IsAlgebraic (Polynomial ℝ) (A.g a)) (hw : A.g w = A.vel (A.g a)) :
    Tendsto w l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [A.scale_vel bound ha hw (2/ε), A.scale_vel bound ha hw (-2/ε)]
    with i pos neg
  rw [div_mul_eq_mul_div,div_le_iff₀ hε] at pos neg
  rw [Real.dist_eq,sub_zero,abs_lt]
  constructor <;> linarith

/-- Every bounded real algebraic coordinate gains a positive power of t
under a logarithmic derivation. The coordinate may select different
real roots at different points of the index set. -/
lemma gain {a w : ι → ℝ} {M : ℝ} (bound : ∀ᶠ i in l, |a i| < M)
    (ha : IsAlgebraic (Polynomial ℝ) (A.g a)) (hw : A.g w = A.vel (A.g a)) :
    ∃ n : ℕ, 0 < n ∧ ∀ᶠ i in l, |w i|^n ≤ t i := by
  have alg : IsAlgebraic (Polynomial ℝ) (A.g w) := hw.symm ▸ A.vel_alg ha
  obtain ⟨P,hP⟩ := A.get_least alg
  exact power_gap A.small (A.vel_small bound ha hw) hP.2.1 (A.pair_zero hP.1)

end Arc

end
end TameCurve

namespace TameCurve
open MvPolynomial Filter Set
open scoped Topology
noncomputable section

variable {σ : Type} [Fintype σ]

/-- One more polynomial than variables forces a relation. -/
lemma dependent (x : Option σ → MvPolynomial σ ℝ) :
    ∃ p : MvPolynomial (Option σ) ℝ, p ≠ 0 ∧ aeval x p = 0 := by
  by_contra! bad
  have h : AlgebraicIndependent ℝ x :=
    algebraicIndependent_iff.mpr fun p e => Classical.byContradiction fun np => bad p np e
  have c := h.cardinalMk_le_trdeg
  rw [MvPolynomial.trdeg_of_isDomain,Cardinal.lift_id,Cardinal.mk_fintype,
    Cardinal.mk_fintype,Fintype.card_option] at c
  exact Nat.not_succ_le_self _ (Nat.cast_le.mp c)

lemma common_point (P : σ → MvPolynomial (Option (Option σ)) ℝ) (nz : ∀ i, P i ≠ 0) :
    ∃ w : Option (Option σ) → ℝ, w (some none) ≠ 0 ∧ ∀ i, eval w (P i) ≠ 0 := by
  let Q := X (some none) * ∏ i, P i
  have hQ : Q ≠ 0 := mul_ne_zero (X_ne_zero _) (Finset.prod_ne_zero_iff.mpr fun i _ => nz i)
  by_contra no
  apply hQ
  apply MvPolynomial.funext
  intro w
  rw [map_zero]
  by_contra nw
  unfold Q at nw
  rw [map_mul,eval_X,map_prod] at nw
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp nw
  exact no ⟨w,h₁,fun i => Finset.prod_ne_zero_iff.mp h₂ i (Finset.mem_univ i)⟩

def append {R : Type} (t : R) (x : σ → R) : Option σ → R
  | none => t
  | some i => x i

def specialize (v : σ → ℝ) : Option (Option σ) → Bi :=
  append Polynomial.X (append (Polynomial.C Polynomial.X)
    (fun i => (Polynomial.C Polynomial.X)^8 * Polynomial.C (Polynomial.C (v i))))

def paired (s y : ℝ) : Bi →ₐ[ℝ] ℝ :=
  { atPair s y with
    commutes' := fun c => by
      change atPair s y (Polynomial.C (Polynomial.C c)) = c
      simp }

omit [Fintype σ] in
lemma specialized (v : σ → ℝ) (s y : ℝ) (P : MvPolynomial (Option (Option σ)) ℝ) :
    atPair s y (aeval (specialize v) P) = eval (append y (append s (fun i => s^8*v i))) P := by
  change paired s y (aeval (specialize v) P) = _
  rw [comp_aeval_apply,aeval_eq_eval]
  congr 2
  funext j
  change atPair s y (specialize v j) = _
  rcases j with _ | (_ | i) <;> simp [specialize,append]

/-- A single real coefficient vector works for every parameter.
No isolatedness or continuity of the chosen solutions is assumed. -/
lemma select_perturbation (U : σ → MvPolynomial (Option σ) ℝ) :
    ∃ v : σ → ℝ, ∀ j : σ, ∃ P : Bi, P ≠ 0 ∧
      ∀ (s : ℝ) (x : σ → ℝ), (∀ i, eval (append s x) (U i) = s^8*v i) →
        atPair s (x j) P = 0 := by
  classical
  choose R nr hr using fun j : σ => dependent (append (X (some j))
    (append (X none) U))
  obtain ⟨w,nt,nw⟩ := common_point R nr
  let v (i : σ) := w (some (some i)) / w (some none)^8
  have e : append (w none) (append (w (some none)) (fun i => w (some none)^8 * v i)) = w := by
    funext j
    rcases j with _ | (_ | i)
    · rfl
    · rfl
    · exact mul_div_cancel₀ _ (pow_ne_zero 8 nt)
  refine ⟨v,fun j => ⟨aeval (specialize v) (R j),?_,?_⟩⟩
  · intro z
    have h := specialized v (w (some none)) (w none) (R j)
    rw [z,map_zero,e] at h
    exact nw j h.symm
  · intro s x eq
    have h := congrArg (aeval (append s x) : MvPolynomial (Option σ) ℝ →ₐ[ℝ] ℝ) (hr j)
    rw [comp_aeval_apply,map_zero] at h
    rw [specialized]
    have a : (fun k => (aeval (append s x) : MvPolynomial (Option σ) ℝ →ₐ[ℝ] ℝ)
        (append (X (some j)) (append (X none) U) k)) =
        append (x j) (append s (fun i => s^8*v i)) := by
      funext k
      rcases k with _ | (_ | i)
      · exact aeval_X _ _
      · exact aeval_X _ _
      · exact eq i
    rw [a] at h
    exact h

end
end TameCurve

namespace TameCurve
open MvPolynomial Filter Set
open scoped Topology
noncomputable section

variable {σ : Type} [Fintype σ]

abbrev Pol (σ : Type) := MvPolynomial σ ℝ

section Taylor
variable {K : Type} [Field K] [Algebra ℝ K] (x v : σ → K)

def tangent (f : Pol σ) : K := ∑ i, aeval x (pderiv i f) * v i

lemma tan_const (a : ℝ) : tangent x v (C a) = 0 := by simp [tangent]

lemma tan_add (f g : Pol σ) : tangent x v (f+g) = tangent x v f + tangent x v g := by
  simp only [tangent,map_add,add_mul,Finset.sum_add_distrib]

lemma tan_X (j : σ) : tangent x v (X j) = v j := by
  unfold tangent
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
  · rw [pderiv_X_self,map_one,one_mul]
  · intro i _ ne
    rw [pderiv_X_of_ne ne.symm,map_zero,zero_mul]

lemma tan_mul (f g : Pol σ) :
    tangent x v (f*g) = tangent x v f * aeval x g + aeval x f * tangent x v g := by
  unfold tangent
  rw [Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [pderiv_mul,map_add,map_mul,map_mul]
  ring

end Taylor

lemma smooth_poly (f : Pol σ) : ContDiff ℝ 1 (fun x => eval x f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp only [eval_C]; exact contDiff_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul,eval_X]; exact hp.mul (contDiff_apply ℝ ℝ i)

lemma path_deriv (f : Pol σ) {p : ℝ → σ → ℝ} {s : ℝ} {v : σ → ℝ}
    (hp : ∀ i, HasDerivAt (fun t => p t i) (v i) s) :
    HasDerivAt (fun t => eval (p t) f) (tangent (p s) v f) s := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp only [eval_C,tan_const]
    exact hasDerivAt_const _ _
  | add f g hf hg => simp only [map_add,tan_add]; exact hf.add hg
  | mul_X f i hf =>
    simp only [map_mul,eval_X,tan_mul,tan_X,aeval_X]
    exact hf.mul (hp i)

lemma at_min (f : Pol σ) {x : σ → ℝ} (m : IsLocalMin (fun y => eval y f) x) (i : σ) :
    eval x (pderiv i f) = 0 := by
  classical
  let v : σ → ℝ := Pi.single i 1
  let p : ℝ → σ → ℝ := fun t => x + t • v
  have ep : p 0 = x := by simp [p]
  have dp (j) : HasDerivAt (fun t => p t j) (v j) 0 := by
    simp only [p,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    simpa only [one_mul] using (((hasDerivAt_id' (0:ℝ)).mul_const (v j)).const_add (x j))
  have localmin : IsLocalMin (fun t => eval (p t) f) 0 := by
    have c : Continuous p := by unfold p; fun_prop
    have h := c.tendsto 0
    rw [ep] at h
    simpa only [IsLocalMin,IsMinFilter,ep] using (h.eventually m)
  have h := localmin.hasDerivAt_eq_zero (path_deriv f dp)
  rw [ep,tangent,Finset.sum_eq_single_of_mem i (Finset.mem_univ i)] at h
  · simpa [v] using h
  · intro j _ ne
    simp [v,ne]

def energy (f : Pol σ) : Pol σ := ∑ i, (pderiv i f)^2

lemma energy_eval (f : Pol σ) (x : σ → ℝ) :
    eval x (energy f) = ∑ i, (eval x (pderiv i f))^2 := by
  rw [energy,map_sum]
  simp only [map_pow]

lemma energy_ge (f : Pol σ) (x : σ → ℝ) (i : σ) :
    (eval x (pderiv i f))^2 ≤ eval x (energy f) := by
  rw [energy_eval]
  exact Finset.single_le_sum (f := fun j => (eval x (pderiv j f))^2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)

lemma energy_nonneg (f : Pol σ) (x : σ → ℝ) : 0 ≤ eval x (energy f) := by
  rw [energy_eval]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

end
end TameCurve

namespace TameCurve
open Polynomial Filter Set
open scoped Topology
noncomputable section

lemma tendsto_zero_sq {ι : Type} {l : Filter ι} {x y : ι → ℝ}
    (hy : Tendsto y l (𝓝 0)) (bound : ∀ᶠ i in l, (x i)^2 ≤ y i) :
    Tendsto x l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hy.eventually (gt_mem_nhds (sq_pos_of_pos hε)),bound] with i hi hb
  rw [Real.dist_eq,sub_zero]
  by_contra! bad
  have h := pow_le_pow_left₀ hε.le bad 2
  rw [sq_abs] at h
  exact (lt_irrefl _) ((h.trans hb).trans_lt hi)

lemma scaled_sq {r n : ℕ} {p b w t : ℝ}
    (hn : 0 < n) (hr : n ≤ r) (ht : 0 < t) (ts : t ≤ 1)
    (hb : 0 ≤ b) (bad : b^r * t < 1)
    (lower : |w|^n ≤ t) (upper : p^2 ≤ (b+1)*t^2) :
    (p*w/t)^2 ≤ |w| + w^2 := by
  have le : b^n * t ≤ 1 := by
    by_cases big : 1 ≤ b
    · exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ big hr) ht.le).trans bad.le
    · exact mul_le_one₀ (pow_le_one₀ hb (le_of_not_ge big)) ht.le ts
  have key : b * |w| ≤ 1 := by
    apply le_of_pow_le_pow_left₀ hn.ne' zero_le_one
    rw [one_pow,mul_pow]
    exact (mul_le_mul_of_nonneg_left lower (pow_nonneg hb _)).trans le
  have small := mul_le_mul_of_nonneg_right key (abs_nonneg w)
  rw [mul_assoc,← sq,sq_abs,one_mul] at small
  rw [div_pow,mul_pow,div_le_iff₀ (sq_pos_of_pos ht)]
  calc
    _ ≤ (b+1)*t^2*w^2 := mul_le_mul_of_nonneg_right upper (sq_nonneg _)
    _ = (b*w^2 + w^2)*t^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (add_le_add_left small _) (sq_nonneg _)

lemma scaled_zero {ι : Type} {l : Filter ι} {t b w p : ι → ℝ} {r : ι → ℕ}
    (ht : Tendsto t l (𝓝[>] 0)) (hr : Tendsto r l atTop)
    (nonneg : ∀ᶠ i in l, 0 ≤ b i) (bad : ∀ᶠ i in l, b i ^ r i * t i < 1)
    (hw : Tendsto w l (𝓝 0)) (gain : ∃ n : ℕ, 0 < n ∧ ∀ᶠ i in l, |w i|^n ≤ t i)
    (upper : ∀ᶠ i in l, (p i)^2 ≤ (b i + 1)*(t i)^2) :
    Tendsto (fun i => p i * w i / t i) l (𝓝 0) := by
  obtain ⟨n,hn,hg⟩ := gain
  have h : Tendsto (fun i => |w i| + (w i)^2) l (𝓝 0) := by
    simpa using hw.abs.add (hw.pow 2)
  apply tendsto_zero_sq h
  filter_upwards [ht.eventually (Ioo_mem_nhdsGT zero_lt_one),
    hr.eventually (eventually_ge_atTop n),nonneg,bad,hg,upper] with i hi hi' hb hbad lo up
  exact scaled_sq hn hi' hi.1 hi.2.le hb hbad lo up

end
end TameCurve

namespace TameCurve
open Polynomial Filter Set
open scoped Topology
noncomputable section

/-- Comparing a minimum with the original point controls both the
cost of the residual and the perturbed gradient. Here b = g(x)/t². -/
lemma comparison {r : ℕ} {t b u y g v w : ℝ}
    (hr : 1 ≤ r) (ht : 0 < t) (ht' : t ≤ 1) (_hb : 0 ≤ b)
    (bad : b^r*t < 1) (eq : b*t^2 = u) (ng : 0 ≤ g)
    (error : t^2 * (v-w) ≤ 1)
    (opt : (y-t)^2 + t^4*g + t^8*w ≤ t^4*u + t^8*v) :
    (y/t-1)^2 ≤ 2*t^2 ∧ g ≤ (b+1)*t^2 := by
  have e : (y-t)^2 + t^4*g ≤ t^4*((b+1)*t^2) := by
    rw [← eq] at opt
    linear_combination opt + t^6 * error
  have bnd : b*t ≤ 1 := by
    by_cases big : 1 ≤ b
    · exact (mul_le_mul_of_nonneg_right (le_self_pow₀ big (Nat.one_le_iff_ne_zero.mp hr)) ht.le).trans bad.le
    · exact mul_le_one₀ (le_of_not_ge big) ht.le ht'
  have ub : (b+1)*t^2 ≤ 2 := by
    have a := mul_le_mul_of_nonneg_right bnd ht.le
    have c := pow_le_one₀ (n := 2) ht.le ht'
    nlinarith
  constructor
  · rw [div_sub_one ht.ne',div_pow,div_le_iff₀ (sq_pos_of_pos ht)]
    have q := (le_add_of_nonneg_right (mul_nonneg (pow_nonneg ht.le 4) ng)).trans e
    apply (q.trans (mul_le_mul_of_nonneg_left ub (pow_nonneg ht.le 4))).trans
    exact le_of_eq (by ring)
  · apply le_of_mul_le_mul_left _ (pow_pos ht 4)
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans e

lemma small_penalty {E ι : Type} [TopologicalSpace E] {s : Set E} (hs : IsCompact s)
    {l : Filter ι} {t : ι → ℝ} (ht : Tendsto t l (𝓝 0)) (v : E → ℝ) (hv : Continuous v) :
    ∀ᶠ i in l, ∀ x ∈ s, ∀ y ∈ s, (t i)^2 * (v x - v y) ≤ 1 := by
  obtain ⟨M,hM⟩ := hs.exists_bound_of_continuousOn hv.continuousOn
  have h : Tendsto (fun i => (t i)^2 * (M+M)) l (𝓝 0) := by
    simpa using (ht.pow 2).mul_const (M+M)
  filter_upwards [h.eventually (gt_mem_nhds zero_lt_one)] with i hi
  intro x hx y hy
  have hx' := (abs_le.mp (show |v x| ≤ M from hM _ hx)).2
  have hy' := (abs_le.mp (show |v y| ≤ M from hM _ hy)).1
  exact (mul_le_mul_of_nonneg_left (by linarith : v x-v y ≤ M+M) (sq_nonneg _)).trans hi.le

end
end TameCurve

namespace TameCurve
open MvPolynomial Filter Set
open scoped Topology
noncomputable section

variable {σ : Type} [Fintype σ]

def linear (v : σ → ℝ) : Pol σ := ∑ i, C (v i) * X i

lemma pderiv_linear (v : σ → ℝ) (i : σ) : pderiv i (linear v) = C (v i) := by
  unfold linear
  rw [map_sum,Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [pderiv_C_mul,pderiv_X_self,mul_one]
  · intro j _ ne
    rw [pderiv_C_mul,pderiv_X_of_ne ne,mul_zero]

def objective (f : Pol σ) (v : σ → ℝ) (s : ℝ) : Pol σ :=
  (f - C s)^2 + C (s^4) * energy f + C (s^8) * linear v

lemma objective_eval (f : Pol σ) (v x : σ → ℝ) (s : ℝ) :
    eval x (objective f v s) =
      (eval x f-s)^2 + s^4 * eval x (energy f) + s^8 * eval x (linear v) := by
  simp only [objective,map_add,map_sub,map_mul,map_pow,eval_C]

def critical (f : Pol σ) (i : σ) : Pol (Option σ) :=
  -(2 * (rename some f - X none) * rename some (pderiv i f)) -
    X none^4 * rename some (pderiv i (energy f))

lemma critical_eq (f : Pol σ) (v x : σ → ℝ) (s : ℝ)
    (m : IsLocalMin (fun y => eval y (objective f v s)) x) (i : σ) :
    eval (append s x) (critical f i) = s^8*v i := by
  have h := at_min _ m i
  simp only [objective,map_add] at h
  rw [pderiv_C_mul,pderiv_C_mul,pderiv_linear] at h
  simp only [pderiv_pow,map_sub,pderiv_C,
    sub_zero,map_pow,map_mul,eval_C,map_natCast] at h
  simp only [critical,map_sub,map_neg,map_mul,map_pow,eval_X,eval_rename,
    show append s x ∘ some = x from rfl,show append s x none = s from rfl,map_ofNat]
  norm_num at h
  linear_combination -h

lemma force_relations (f : Pol σ) :
    ∃ v : σ → ℝ, ∀ i : σ, ∃ P : Bi, P ≠ 0 ∧
      ∀ (s : ℝ) (x : σ → ℝ), IsLocalMin (fun y => eval y (objective f v s)) x →
        atPair s (x i) P = 0 := by
  obtain ⟨v,hv⟩ := select_perturbation (critical f)
  refine ⟨v,fun i => ?_⟩
  obtain ⟨P,hP,sol⟩ := hv i
  exact ⟨P,hP,fun s x m => sol s x (critical_eq f v x s m)⟩

end
end TameCurve

namespace TameCurve
open MvPolynomial Filter Set
open scoped Topology
noncomputable section

variable {σ : Type} [Fintype σ]

namespace Arc
variable {ι K : Type} {l : Filter ι} {t : ι → ℝ}
  [Field K] [Algebra ℝ K] [Algebra (Polynomial ℝ) K]
variable (A : Arc l t K)

open scoped BigOperators

def coords (x : ι → σ → ℝ) : σ → K := fun j => A.g (fun i => x i j)

omit [Fintype σ] in
lemma evaluate (x : ι → σ → ℝ) (p : Pol σ) :
    A.g (fun i => eval (x i) p) = aeval (A.coords x) p := by
  have m_add (f h : ι → ℝ) : A.g (fun i => f i + h i) = A.g f + A.g h := map_add A.g f h
  have m_mul (f h : ι → ℝ) : A.g (fun i => f i * h i) = A.g f * A.g h := map_mul A.g f h
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp only [eval_C,aeval_C]
    exact A.g.commutes c
  | add p q hp hq => simp only [map_add,m_add,hp,hq]
  | mul_X p j hp => simp only [map_mul,m_mul,eval_X,aeval_X,hp,coords]

lemma vel_poly (x : σ → K) (f : Pol σ) :
    A.vel (aeval x f) = tangent x (fun j => A.vel (x j)) f := by
  induction f using MvPolynomial.induction_on with
  | C c => rw [aeval_C,vel_const,tan_const]
  | add p q hp hq => rw [map_add,vel_add,hp,hq,tan_add]
  | mul_X p j hp => rw [map_mul,vel_mul,hp,tan_mul,tan_X,aeval_X,add_comm]

omit [Fintype σ] in
include A in
lemma alg_poly (x : σ → K) (hx : ∀ j, IsAlgebraic (Polynomial ℝ) (x j)) (f : Pol σ) :
    IsAlgebraic (Polynomial ℝ) (aeval x f) := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    rw [aeval_C,← Polynomial.aeval_C (A.g t) c,← A.base]
    exact isAlgebraic_algebraMap _
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | mul_X p j hp => rw [map_mul,aeval_X]; exact hp.mul (hx j)

omit [Fintype σ] in
lemma coords_alg {x : ι → σ → ℝ}
    (hx : ∀ j, ∃ P : Bi, P ≠ 0 ∧ ∀ᶠ i in l, atPair (t i) (x i j) P = 0) :
    ∀ j, IsAlgebraic (Polynomial ℝ) (A.coords x j) := by
  intro j
  obtain ⟨P,np,h⟩ := hx j
  refine ⟨P,np,?_⟩
  change A.pair (fun i => x i j) P = 0
  rw [← A.pair_eval,← map_zero A.g]
  exact (A.ker _ _).mpr h

omit [Fintype σ] in
lemma ratio_alg [FaithfulSMul (Polynomial ℝ) K] {x : ι → σ → ℝ} {F : ι → ℝ}
    (hx : ∀ j, IsAlgebraic (Polynomial ℝ) (A.coords x j)) (f : Pol σ)
    (e : ∀ᶠ i in l, t i * F i = eval (x i) f) :
    IsAlgebraic (Polynomial ℝ) (A.g F) := by
  have eq := (A.ker (t*F) _).mpr (show (t*F) =ᶠ[l] fun i => eval (x i) f from e)
  rw [map_mul,A.evaluate,mul_comm] at eq
  have hg : algebraMap (Polynomial ℝ) K Polynomial.X = A.g t := by
    rw [A.base,Polynomial.aeval_X]
  have nz : A.g t ≠ 0 := by
    rw [← hg]
    exact (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective ..)).2 Polynomial.X_ne_zero
  rw [(eq_div_iff nz).mpr eq,div_eq_mul_inv,← hg]
  exact (A.alg_poly _ hx _).mul (isAlgebraic_algebraMap _).inv

lemma tangent_eq {x : ι → σ → ℝ} {F dF : ι → ℝ} {w : σ → ι → ℝ}
    (f : Pol σ) (e : ∀ᶠ i in l, t i * F i = eval (x i) f)
    (hd : A.g dF = A.vel (A.g F))
    (hw : ∀ j, A.g (w j) = A.vel (A.coords x j)) :
    ∀ᶠ i in l, F i + dF i = ∑ j, eval (x i) (pderiv j f) * w j i / t i := by
  have eq := (A.ker (t*F) _).mpr (show (t*F) =ᶠ[l] fun i => eval (x i) f from e)
  rw [map_mul,A.evaluate] at eq
  have derivative := congrArg A.vel eq
  rw [vel_mul,vel_t,← hd,vel_poly,tangent] at derivative
  let h (j : σ) (i : ι) := eval (x i) (pderiv j f) * w j i
  have left : A.g ((F+dF)*t) = A.g (∑ j, h j) := by
    rw [map_mul,map_add,map_sum]
    have q (j) : A.g (h j) = aeval (A.coords x) (pderiv j f) * A.vel (A.coords x j) := by
      change A.g ((fun i => eval (x i) (pderiv j f)) * w j) = _
      rw [map_mul,A.evaluate,hw]
    simp_rw [q]
    rw [← derivative]
    ring
  filter_upwards [(A.ker _ _).mp left,A.small.eventually self_mem_nhdsWithin] with i hi pos
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul,← div_eq_mul_inv,eq_div_iff (ne_of_gt pos)]
  rw [Finset.sum_apply] at hi
  exact hi

end Arc

end
end TameCurve

namespace TameCurve
open MvPolynomial Filter Set
open scoped Topology
noncomputable section

variable {σ : Type} [Fintype σ]

namespace Arc
variable {ι K : Type} {l : Filter ι} {t : ι → ℝ}
  [Field K] [Algebra ℝ K] [Algebra (Polynomial ℝ) K]
variable (A : Arc l t K)

open scoped BigOperators

variable [FaithfulSMul (Polynomial ℝ) K] [l.NeBot]

include A in
/-- The left hand side of the tangent equation tends to one.
The right hand side tends to zero if the gradient estimate fails. -/
lemma no_bad {r : ι → ℕ} (hr : Tendsto r l atTop) (f : Pol σ)
    {b : ι → ℝ} (nonneg : ∀ᶠ i in l, 0 ≤ b i)
    (bad : ∀ᶠ i in l, b i ^ r i * t i < 1)
    {x : ι → σ → ℝ} {M : ℝ} (bound : ∀ i j, |x i j| < M)
    (relations : ∀ j, ∃ P : Bi, P ≠ 0 ∧ ∀ᶠ i in l, atPair (t i) (x i j) P = 0)
    (upper : ∀ᶠ i in l, eval (x i) (energy f) ≤ (b i + 1)*(t i)^2)
    {F : ι → ℝ} (hF : Tendsto F l (𝓝 1))
    (e : ∀ᶠ i in l, t i * F i = eval (x i) f) : False := by
  have alg := A.coords_alg (x := x) relations
  obtain ⟨dF,hd⟩ := A.onto (A.vel (A.g F))
  have Fb : ∀ᶠ i in l, |F i| < 2 := hF.abs.eventually (gt_mem_nhds (by norm_num))
  have limd := A.vel_small Fb (A.ratio_alg alg f e) hd
  choose w hw using fun j => A.onto (A.vel (A.coords x j))
  have eq := A.tangent_eq f e hd hw
  have part (j : σ) : Tendsto (fun i => eval (x i) (pderiv j f) * w j i / t i) l (𝓝 0) := by
    have hj : ∀ᶠ i in l, |x i j| < M := Eventually.of_forall fun i => bound i j
    exact scaled_zero A.small hr nonneg bad
      (A.vel_small hj (alg j) (hw j)) (A.gain hj (alg j) (hw j))
      (upper.mono fun i hi => (energy_ge f (x i) j).trans hi)
  have rhs : Tendsto (fun i => ∑ j, eval (x i) (pderiv j f) * w j i / t i) l (𝓝 0) := by
    simpa using (tendsto_finsetSum Finset.univ fun j _ => part j)
  have lhs : Tendsto (fun i => F i + dF i) l (𝓝 1) := by simpa using hF.add limd
  exact one_ne_zero (tendsto_nhds_unique (lhs.congr' eq) rhs)

end Arc

end
end TameCurve

namespace TameCurve
open MvPolynomial Filter Set
open scoped Topology
noncomputable section

variable {σ : Type} [Fintype σ]

variable {ι : Type} {l : Filter ι} {t : ι → ℝ}

lemma eventually_inside {S : Set (σ → ℝ)} (hs : IsCompact S)
    (f : Pol σ) (inside : ∀ y ∈ S, eval y f = 0 → y ∈ interior S)
    {x : ι → σ → ℝ} (hx : ∀ i, x i ∈ S) (lim : Tendsto (fun i => eval (x i) f) l (𝓝 0)) :
    ∀ᶠ i in l, S ∈ 𝓝 (x i) := by
  have cl := ((hs.diff (isOpen_interior (s := S))).image (smooth_poly f).continuous).isClosed
  have ne : (0:ℝ) ∈ ((fun y => eval y f) '' (S \ interior S))ᶜ := by
    rintro ⟨y,⟨hy,ho⟩,he⟩
    exact ho (inside y hy he)
  filter_upwards [lim.eventually (cl.isOpen_compl.mem_nhds ne)] with i hi
  apply mem_interior_iff_mem_nhds.mp
  by_contra hn
  exact hi ⟨_,⟨hx i,hn⟩,rfl⟩

lemma move_to_curve {S : Set (σ → ℝ)} (hs : IsCompact S)
    (f : Pol σ) (inside : ∀ y ∈ S, eval y f = 0 → y ∈ interior S)
    {z : ι → σ → ℝ} (hz : ∀ i, z i ∈ S) (hz' : ∀ i, t i = eval (z i) f)
    {r : ι → ℕ} (hr : Tendsto r l atTop) (ht : Tendsto t l (𝓝[>] 0))
    {b : ι → ℝ} (hb : ∀ᶠ i in l, 0 ≤ b i)
    (beq : ∀ᶠ i in l, b i * (t i)^2 = eval (z i) (energy f))
    (bad : ∀ᶠ i in l, b i ^ r i * t i < 1) :
    ∃ (x : ι → σ → ℝ) (M : ℝ) (F : ι → ℝ),
      (∀ i j, |x i j| < M) ∧
      (∀ j, ∃ P : Bi, P ≠ 0 ∧ ∀ᶠ i in l, atPair (t i) (x i j) P = 0) ∧
      (∀ᶠ i in l, eval (x i) (energy f) ≤ (b i + 1)*(t i)^2) ∧
      Tendsto F l (𝓝 1) ∧ (∀ᶠ i in l, t i * F i = eval (x i) f) := by
  obtain ⟨v,hv⟩ := force_relations f
  choose x hx best using fun i => hs.exists_isMinOn (show S.Nonempty from ⟨_,hz i⟩)
    (smooth_poly (objective f v (t i))).continuous.continuousOn
  obtain ⟨B,hB⟩ := hs.exists_bound_of_continuousOn (continuousOn_id' (s := S))
  let F (i : ι) := eval (x i) f / t i
  have tt := ht.mono_right nhdsWithin_le_nhds
  have small := small_penalty hs tt _ (smooth_poly (linear v)).continuous
  have cmp : ∀ᶠ i in l, (F i - 1)^2 ≤ 2*(t i)^2 ∧
      eval (x i) (energy f) ≤ (b i + 1)*(t i)^2 := by
    filter_upwards [small,hb,beq,bad,hr.eventually (eventually_ge_atTop 1),
      ht.eventually (Ioo_mem_nhdsGT zero_lt_one)] with i h hi e o ni ti
    have hbest : eval (x i) (objective f v (t i)) ≤ eval (z i) (objective f v (t i)) :=
      best i (hz i)
    rw [objective_eval,objective_eval,← hz' i,sub_self,zero_pow (by decide : 2 ≠ 0),zero_add] at hbest
    exact comparison ni ti.1 ti.2.le hi o e (energy_nonneg f _) (h _ (hz i) _ (hx i)) hbest
  have hF : Tendsto F l (𝓝 1) := by
    have lim : Tendsto (fun i => 2*(t i)^2) l (𝓝 0) := by simpa using (tt.pow 2).const_mul 2
    have diff : Tendsto (fun i => F i-1) l (𝓝 0) := tendsto_zero_sq lim (cmp.mono fun _ h => h.1)
    simpa using diff.add_const 1
  have eq : ∀ᶠ i in l, t i * F i = eval (x i) f := by
    filter_upwards [ht.eventually self_mem_nhdsWithin] with i hi
    exact mul_div_cancel₀ _ (ne_of_gt hi)
  have lim : Tendsto (fun i => eval (x i) f) l (𝓝 0) := by
    have q : Tendsto (fun i => t i * F i) l (𝓝 0) := by simpa using tt.mul hF
    exact q.congr' eq
  have int := eventually_inside hs f inside hx lim
  refine ⟨x,B+1,F,?_,?_,cmp.mono fun _ h => h.2,hF,eq⟩
  · intro i j
    have h := (norm_le_pi_norm (x i) j).trans (hB _ (hx i))
    exact h.trans_lt (lt_add_one B)
  · intro j
    obtain ⟨P,hn,kill⟩ := hv j
    exact ⟨P,hn,int.mono fun i hi => kill _ _ ((best i).isLocalMin hi)⟩

end
end TameCurve

namespace TameCurve
open MvPolynomial Filter Set
open scoped Topology
noncomputable section

variable {σ : Type} [Fintype σ]

/-- A power form of the polynomial gradient inequality on a compact
set with no boundary zeros. Equivalently, with g the squared length
of the gradient, g^(n) ≥ f^(2n−1) for small positive f. -/
theorem polynomial_gradient {S : Set (σ → ℝ)} (hs : IsCompact S)
    (f : Pol σ) (inside : ∀ y ∈ S, eval y f = 0 → y ∈ interior S) :
    ∃ n : ℕ, 0 < n ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ x ∈ S, 0 < eval x f → eval x f < ε →
        1 ≤ (eval x (energy f) / (eval x f)^2)^n * eval x f := by
  by_contra! h
  choose z hz pos lt bad using fun i : ℕ =>
    h (i+1) (Nat.succ_pos _) (1/((i:ℝ)+1)) (by positivity)
  let t (i : ℕ) := eval (z i) f
  let b (i : ℕ) := eval (z i) (energy f) / (t i)^2
  let r : ℕ → ℕ := fun i => i+1
  let u := Ultrafilter.of (atTop : Filter ℕ)
  let l := (u : Filter ℕ)
  have le : l ≤ atTop := Ultrafilter.of_le _
  have tt : Tendsto t atTop (𝓝 0) := by
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun i => (pos i).le) (fun i => (lt i).le)
  have ht : Tendsto t l (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tt.mono_left le,Eventually.of_forall pos⟩
  have hr : Tendsto r l atTop := (tendsto_add_atTop_nat 1).mono_left le
  have hb : ∀ᶠ i in l, 0 ≤ b i :=
    Eventually.of_forall fun _ => div_nonneg (energy_nonneg f _) (sq_nonneg _)
  have eq : ∀ᶠ i in l, b i*(t i)^2 = eval (z i) (energy f) :=
    Eventually.of_forall fun i => div_mul_cancel₀ _ (pow_ne_zero _ (pos i).ne')
  have fail : ∀ᶠ i in l, b i ^ r i * t i < 1 := Eventually.of_forall bad
  obtain ⟨x,M,F,bound,rels,upper,lim,prod⟩ :=
    move_to_curve hs f inside hz (fun _ => rfl) hr ht hb eq fail
  obtain ⟨K,k,al,ap,fa,⟨A⟩⟩ := makeArc u ht
  exact A.no_bad hr f hb fail bound rels upper lim prod

end
end TameCurve

namespace TameCurve
open Filter Set
open scoped Topology
noncomputable section

/-- A continuous descent scheme retracts onto its fixed points when
a nonnegative potential controls path length and vanishes at every
fixed point. No uniform rate of convergence is needed. -/
lemma descent_limit {E : Type} [MetricSpace E] [CompleteSpace E]
    (F : E → E) (V : E → ℝ) (hF : Continuous F) (hV : Continuous V)
    (nonneg : ∀ x, 0 ≤ V x)
    (decr : ∀ x, dist x (F x) ≤ V x - V (F x))
    (zero : ∀ x, F x = x → V x = 0) :
    ∃ R : E → E, Continuous R ∧ (∀ x, F (R x) = R x) ∧ ∀ x, F x = x → R x = x := by
  let a (x : E) (n : ℕ) := F^[n] x
  have step (x n) : a x (n+1) = F (a x n) := Function.iterate_succ_apply' _ _ _
  have along (x : E) (n m : ℕ) (h : n ≤ m) :
      dist (a x n) (a x m) ≤ V (a x n) - V (a x m) := by
    induction m, h using Nat.le_induction with
    | base => simp
    | succ m _ ih =>
      rw [step]
      exact (dist_triangle _ (a x m) _).trans (by linarith [decr (a x m)])
  have converges (x : E) : ∃ y, Tendsto (a x) atTop (𝓝 y) := by
    let d (n : ℕ) := V (a x n)
    have anti : Antitone d := fun n m h =>
      sub_nonneg.mp (dist_nonneg.trans (along x n m h))
    have lo : BddBelow (range d) := ⟨0,by rintro _ ⟨n,rfl⟩; exact nonneg _⟩
    have lim := tendsto_atTop_ciInf anti lo
    apply cauchySeq_tendsto_of_complete
    apply cauchySeq_of_le_tendsto_0' (fun n => d n - ⨅ i, d i)
    · intro n m h
      exact (along x n m h).trans (sub_le_sub_left (ciInf_le lo m) _)
    · simpa using lim.sub_const (⨅ i, d i)
  choose R lim using converges
  have fix (x : E) : F (R x) = R x := by
    have h := (hF.tendsto _).comp (lim x)
    have h' : Tendsto (fun n => F (a x n)) atTop (𝓝 (R x)) := by
      simpa only [Function.comp_def,step] using (lim x).comp (tendsto_add_atTop_nat 1)
    exact tendsto_nhds_unique h h'
  have bound (x : E) (n : ℕ) : dist (a x n) (R x) ≤ V (a x n) := by
    apply le_of_tendsto (tendsto_const_nhds.dist (lim x))
    filter_upwards [eventually_ge_atTop n] with m h
    exact (along x n _ h).trans (sub_le_self _ (nonneg _))
  refine ⟨R,?_,fix,?_⟩
  · refine continuous_iff_continuousAt.mpr fun x => ?_
    apply Metric.tendsto_nhds.mpr
    intro ε e
    have q := (hV.tendsto _).comp (lim x)
    rw [zero _ (fix x)] at q
    obtain ⟨n,h⟩ := (q.eventually (gt_mem_nhds (by linarith : 0 < ε/3))).exists
    change V (a x n) < ε/3 at h
    have c : Continuous (fun z => a z n) := hF.iterate n
    filter_upwards [((hV.comp c).tendsto x).eventually (gt_mem_nhds h),
      (c.tendsto x).eventually (Metric.ball_mem_nhds _ (by linarith : 0 < ε/3))] with y hy hm
    change V (a y n) < ε/3 at hy
    change dist (a y n) (a x n) < ε/3 at hm
    have yb := (bound y n).trans_lt hy
    rw [dist_comm] at yb
    exact (dist_triangle4 (R y) (a y n) (a x n) (R x)).trans_lt
      (by linarith [(bound x n).trans_lt h])
  · intro x hx
    have h := bound x 0
    change dist x (R x) ≤ V x at h
    rw [zero x hx] at h
    exact (dist_eq_zero.mp (le_antisymm h dist_nonneg)).symm

end
end TameCurve

namespace TameCurve
open Filter Set
open scoped Topology
noncomputable section

def NeighbourhoodRetract {E : Type} [TopologicalSpace E] (Z : Set E) :=
  ∃ (U : Set E) (R : E → E), IsOpen U ∧ Z ⊆ U ∧ ContinuousOn R U ∧ MapsTo R U Z ∧
    ∀ x ∈ Z, R x = x

lemma descent_on {E : Type} [MetricSpace E] {K Z : Set E} (compact : IsCompact K)
    (start : Z ⊆ interior K) (F : E → E) (V : E → ℝ)
    (hF : Continuous F) (hV : Continuous V) (step : MapsTo F K K)
    (nonneg : ∀ x ∈ K, 0 ≤ V x) (decr : ∀ x ∈ K, dist x (F x) ≤ V x - V (F x))
    (stop : ∀ x ∈ K, F x = x → x ∈ Z) (zero : ∀ x ∈ Z, V x = 0) :
    NeighbourhoodRetract Z := by
  classical
  let : CompactSpace K := isCompact_iff_compactSpace.mp compact
  let g : K → K := fun x => ⟨F x,step x.property⟩
  have hg : Continuous g := (hF.comp continuous_subtype_val).subtype_mk _
  have stop' (x : K) (e : g x = x) : x.val ∈ Z := stop _ x.property (congrArg Subtype.val e)
  obtain ⟨r,hr,hrfix,hrid⟩ := descent_limit g (fun x => V x.val) hg
    (hV.comp continuous_subtype_val) (fun x => nonneg _ x.property)
    (fun x => decr _ x.property) (fun x h => zero _ (stop' x h))
  let R : E → E := fun x => if h : x ∈ K then (r ⟨x,h⟩).val else x
  have hit (x) (h : x ∈ K) : R x = (r ⟨x,h⟩).val := dif_pos h
  have cr : ContinuousOn R K := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have eq : K.domRestrict R = fun x => (r x).val := funext fun x => hit _ x.property
    rw [eq]
    exact continuous_subtype_val.comp hr
  refine ⟨interior K,R,isOpen_interior,start,cr.mono interior_subset,?_,?_⟩
  · intro x h
    rw [hit _ (interior_subset h)]
    exact stop' _ (hrfix _)
  · intro x hx
    have hk := interior_subset (start hx)
    have d := decr _ hk
    rw [zero _ hx] at d
    have a : F x = x := (dist_eq_zero.mp (le_antisymm
      (d.trans (by linarith [nonneg _ (step hk)])) dist_nonneg)).symm
    have fix : g ⟨x,hk⟩ = ⟨x,hk⟩ := Subtype.ext a
    rw [hit x hk,hrid _ fix]

end
end TameCurve

namespace TameCurve
open Filter Set
open scoped Topology
noncomputable section

/-- Find a compact region at distance one from the zero set on
the outside, then shrink the sublevel to leave room for one step. -/
lemma compact_core {E : Type} [NormedAddCommGroup E] [ProperSpace E]
    {f : E → ℝ} (hf : Continuous f) (nn : ∀ x, 0 ≤ f x)
    (compact : IsCompact {x | f x = 0}) :
    ∃ S : Set E, IsCompact S ∧ {x | f x = 0} ⊆ interior S ∧
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ δ < ε ∧
        ∀ x ∈ S, f x ≤ δ → ∀ y, ‖y-x‖ ≤ 1 → y ∈ S := by
  obtain ⟨B,bound⟩ := compact.exists_bound_of_continuousOn
    (continuousOn_id' (s := {x | f x = 0}))
  let S := Metric.closedBall (0:E) (B+2)
  let V := Metric.ball (0:E) (B+1)
  have hs : IsCompact S := isCompact_closedBall _ _
  have hv : IsOpen V := Metric.isOpen_ball
  have start : {x | f x = 0} ⊆ V := by
    intro x hx
    simp only [V,Metric.mem_ball,dist_zero_right]
    exact (bound _ hx).trans_lt (lt_add_one _)
  have sub : V ⊆ S := by
    intro x hx
    exact Metric.mem_closedBall.mpr ((Metric.mem_ball.mp hx).le.trans (by linarith))
  refine ⟨S,hs,start.trans (interior_maximal sub hv),?_⟩
  intro ε he
  have cl := ((hs.diff hv).image hf).isClosed
  have ne : (0:ℝ) ∈ (f '' (S \ V))ᶜ := by
    rintro ⟨x,⟨_,ho⟩,eq⟩
    exact ho (start eq)
  obtain ⟨d,hd,out⟩ := Metric.mem_nhds_iff.mp (cl.isOpen_compl.mem_nhds ne)
  refine ⟨min (d/2) (ε/2),by positivity,(min_le_right _ _).trans_lt (by linarith),?_⟩
  intro x hx le y hy
  have xin : x ∈ V := by
    by_contra bad
    have small : f x ∈ Metric.ball (0:ℝ) d := by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg (nn x)]
      exact (le.trans (min_le_left _ _)).trans_lt (by linarith)
    exact out small ⟨_,⟨hx,bad⟩,rfl⟩
  simp only [V,Metric.mem_ball,dist_zero_right] at xin
  simp only [S,Metric.mem_closedBall,dist_zero_right]
  have a := norm_add_le (y-x) x
  rw [sub_add_cancel] at a
  linarith

lemma sublevel_start {E : Type} [TopologicalSpace E] {f : E → ℝ} (hf : Continuous f)
    {S : Set E} (hs : {x | f x = 0} ⊆ interior S) {δ : ℝ} (hd : 0 < δ) :
    {x | f x = 0} ⊆ interior (S ∩ {x | f x ≤ δ}) := by
  intro x hx
  rw [interior_inter]
  refine ⟨hs hx,mem_interior_iff_mem_nhds.mpr ?_⟩
  exact (hf.tendsto x).eventually (ge_mem_nhds (lt_of_eq_of_lt (show f x = 0 from hx) hd))

end
end TameCurve

namespace TameCurve
open MvPolynomial Filter Set
open scoped Topology
noncomputable section

variable {σ : Type} [Fintype σ]

/-- Elementary uniform Taylor estimate between any two points of
a compact set. The proof simultaneously bounds first differences. -/
lemma compact_taylor {S : Set (σ → ℝ)} (hs : IsCompact S) (f : Pol σ) :
    ∃ L Q : ℝ, 0 ≤ L ∧ 0 ≤ Q ∧
      ∀ x ∈ S, ∀ y ∈ S, |eval y f - eval x f| ≤ L * ‖y-x‖ ∧
        |eval y f - eval x f - tangent x (y-x) f| ≤ Q * ‖y-x‖^2 := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    refine ⟨0,0,le_rfl,le_rfl,?_⟩
    intro x _ y _
    simp [tan_const]
  | add p q hp hq =>
    obtain ⟨L,Q,hl,hu,bp⟩ := hp
    obtain ⟨M,R,hm,hr,bq⟩ := hq
    refine ⟨L+M,Q+R,add_nonneg hl hm,add_nonneg hu hr,?_⟩
    intro x hx y hy
    obtain ⟨a,b⟩ := bp x hx y hy
    obtain ⟨c,d⟩ := bq x hx y hy
    rw [map_add,map_add,tan_add,add_sub_add_comm,add_sub_add_comm,add_mul,add_mul]
    exact ⟨(abs_add_le _ _).trans (add_le_add a c),(abs_add_le _ _).trans (add_le_add b d)⟩
  | mul_X p i hp =>
    obtain ⟨L,Q,hl,hu,bp⟩ := hp
    obtain ⟨M,hm⟩ := hs.exists_bound_of_continuousOn (smooth_poly p).continuous.continuousOn
    obtain ⟨B,hb⟩ := hs.exists_bound_of_continuousOn (continuous_apply i).continuousOn
    refine ⟨L*|B|+|M|,Q*|B|+L,by positivity,by positivity,?_⟩
    intro x hx y hy
    obtain ⟨a,b⟩ := bp x hx y hy
    have c : |x i| ≤ |B| := (show |x i| ≤ B from hb x hx).trans (le_abs_self _)
    have d : |eval y p| ≤ |M| := (show |eval y p| ≤ M from hm y hy).trans (le_abs_self _)
    have e : |y i - x i| ≤ ‖y-x‖ := norm_le_pi_norm (y-x) i
    have z : eval y (p * X i) - eval x (p * X i) =
        (eval y p - eval x p) * x i + eval y p * (y i - x i) := by
      rw [map_mul,map_mul,eval_X,eval_X]
      ring
    have r : eval y (p * X i) - eval x (p * X i) - tangent x (y-x) (p * X i) =
        (eval y p - eval x p - tangent x (y-x) p)*x i +
          (eval y p-eval x p)*(y i-x i) := by
      rw [z,tan_mul,tan_X,aeval_X,Pi.sub_apply,aeval_eq_eval]
      ring
    constructor
    · rw [z]
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul]
      exact (add_le_add (mul_le_mul a c (abs_nonneg _) (by positivity))
        (mul_le_mul d e (abs_nonneg _) (by positivity))).trans_eq (by ring)
    · rw [r]
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul]
      exact (add_le_add (mul_le_mul b c (abs_nonneg _) (by positivity))
        (mul_le_mul a e (abs_nonneg _) (by positivity))).trans_eq (by ring)

end
end TameCurve

namespace TameCurve
open MvPolynomial Filter Set
open scoped Topology
noncomputable section

variable {σ : Type} [Fintype σ]

def downhill (f : Pol σ) (x : σ → ℝ) (i : σ) := -eval x (pderiv i f)

lemma downhill_cont (f : Pol σ) : Continuous (downhill f) := by
  exact continuous_pi fun i => (smooth_poly (pderiv i f)).continuous.neg

lemma downhill_norm (f : Pol σ) (x : σ → ℝ) :
    ‖downhill f x‖^2 ≤ eval x (energy f) := by
  have le : ‖downhill f x‖ ≤ Real.sqrt (eval x (energy f)) := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro j
    apply Real.le_sqrt_of_sq_le
    rw [downhill,norm_neg,Real.norm_eq_abs,sq_abs]
    exact energy_ge f x j
  exact (pow_le_pow_left₀ (norm_nonneg _) le 2).trans_eq (Real.sq_sqrt (energy_nonneg f x))

def update (f : Pol σ) (s : ℝ) (x : σ → ℝ) := x + s • downhill f x

lemma update_cont (f : Pol σ) (s : ℝ) : Continuous (update f s) :=
  continuous_id.add ((downhill_cont f).const_smul s)

lemma update_len (f : Pol σ) {s : ℝ} (hs : 0 < s) (x : σ → ℝ) :
    ‖update f s x - x‖ = s * ‖downhill f x‖ := by
  rw [update,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hs]

lemma update_cost (f : Pol σ) (s : ℝ) (x : σ → ℝ) :
    tangent x (update f s x - x) f = -(s * eval x (energy f)) := by
  rw [update,add_sub_cancel_left,tangent,energy_eval,Finset.mul_sum,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Pi.smul_apply,downhill,aeval_eq_eval,smul_eq_mul]
  ring

/-- Take one common step small enough for all starting points in S.
When the endpoint also belongs to S the Taylor bound applies. -/
lemma step_size {S : Set (σ → ℝ)} (hs : IsCompact S) (f : Pol σ) :
    ∃ s : ℝ, 0 < s ∧ ∀ x ∈ S, ‖update f s x - x‖ ≤ 1 ∧
      (update f s x ∈ S → s * eval x (energy f) ≤ 2*(eval x f - eval (update f s x) f)) := by
  obtain ⟨_,Q,_,hq,err⟩ := compact_taylor hs f
  obtain ⟨B,bound⟩ := hs.exists_bound_of_continuousOn (downhill_cont f).continuousOn
  let s := 1/(1+|B|+2*Q)
  have h : 0 < s := by unfold s; positivity
  have sml : 2*Q*s ≤ 1 := by
    unfold s
    rw [mul_one_div,div_le_iff₀ (by positivity)]
    linarith [abs_nonneg B]
  refine ⟨s,h,fun x hx => ⟨?_,?_⟩⟩
  · rw [update_len f h]
    apply (mul_le_mul_of_nonneg_left (bound x hx) h.le).trans
    unfold s
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith [le_abs_self B]
  · intro hy
    have e := (abs_le.mp (err x hx _ hy).2).2
    rw [update_cost,update_len f h,mul_pow] at e
    have a := downhill_norm f x
    have b := energy_nonneg f x
    linear_combination 2 * e + 2 * Q * s^2 * a + s * eval x (energy f) * sml

end
end TameCurve

namespace TameCurve
open Filter Set
open scoped Topology
noncomputable section

def radius (n : ℕ) (y : ℝ) := y ^ (((2*n : ℕ) : ℝ)⁻¹)

def budget (n : ℕ) (y : ℝ) := 2 * ((2*n : ℕ) : ℝ) * radius n y

lemma budget_cont (n : ℕ) : Continuous (budget n) := by
  exact continuous_const.mul (Real.continuous_rpow_const (by positivity))

lemma budget_nonneg (n : ℕ) {y : ℝ} (hy : 0 ≤ y) : 0 ≤ budget n y := by
  unfold budget radius
  positivity

lemma budget_zero {n : ℕ} (hn : 0 < n) : budget n 0 = 0 := by
  have h : 0 < (((2*n : ℕ) : ℝ)⁻¹) := by positivity
  rw [budget,radius,Real.zero_rpow h.ne',mul_zero]

lemma radius_pow {n : ℕ} (hn : 0 < n) {y : ℝ} (hy : 0 ≤ y) :
    (radius n y)^(2*n) = y := Real.rpow_inv_natCast_pow hy (by positivity)

lemma power_drop {A B : ℝ} (b : 0 ≤ B) (h : B ≤ A) (m : ℕ) :
    (A^m-B^m)*A ≤ (m:ℝ)*(A-B)*A^m := by
  have a := b.trans h
  induction m with
  | zero => simp
  | succ m ih =>
    have e := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ b h m)
      (mul_nonneg (sub_nonneg.mpr h) a)
    rw [pow_succ,pow_succ,Nat.cast_succ]
    linear_combination A * ih + e

lemma reach {n : ℕ} (hn : 0 < n) {y g w : ℝ}
    (hy : 0 < y) (hg : 0 ≤ g) (hw : w^2 ≤ g)
    (grad : 1 ≤ (g/y^2)^n * y) :
    w*y ≤ radius n y * g := by
  have sq : y^2 ≤ (radius n y)^2 * g := by
    apply le_of_pow_le_pow_left₀ hn.ne' (mul_nonneg (sq_nonneg _) hg)
    rw [mul_pow,← pow_mul (radius n y),radius_pow hn hy.le,mul_comm y]
    rw [div_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity),one_mul] at grad
    exact grad
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide)
    (mul_nonneg (show 0 ≤ radius n y from Real.rpow_nonneg hy.le _) hg)
  rw [mul_pow,mul_pow]
  exact (mul_le_mul hw sq (sq_nonneg _) hg).trans_eq (by ring)

/-- The same fixed step controls both descent and distance. -/
lemma budget_drop {n : ℕ} (hn : 0 < n) {y z g w s : ℝ}
    (hs : 0 < s) (hy : 0 ≤ y) (hz : 0 ≤ z) (hg : 0 ≤ g) (hw : w^2 ≤ g)
    (grad : 0 < y → 1 ≤ (g/y^2)^n * y)
    (drop : s*g ≤ 2*(y-z)) :
    s*w ≤ budget n y - budget n z := by
  have h : z ≤ y := by linarith [mul_nonneg hs.le hg]
  rcases hy.eq_or_lt with e | pos
  · have z0 := hz.antisymm (h.trans e.ge)
    have g0 : g = 0 := by
      apply le_antisymm _ hg
      apply le_of_mul_le_mul_left _ hs
      linarith
    have w0 : w = 0 := by nlinarith
    rw [← e,← z0,w0,mul_zero,sub_self]
  have ab : radius n z ≤ radius n y := Real.rpow_le_rpow hz h (by positivity)
  have d := power_drop (show 0 ≤ radius n z from Real.rpow_nonneg hz _) ab (2*n)
  rw [radius_pow hn hz,radius_pow hn hy] at d
  have a : 0 ≤ radius n y := Real.rpow_nonneg hy _
  apply le_of_mul_le_mul_right _ pos
  unfold budget
  linear_combination s * reach hn pos hg hw (grad pos) + radius n y * drop + 2*d

end
end TameCurve

namespace TameCurve
open MvPolynomial Filter Set
open scoped Topology
noncomputable section

variable {σ : Type} [Fintype σ]

/-- Neighbourhood retraction of any compact zero locus of a
nonnegative real polynomial in finitely many real coordinates. -/
theorem polynomial_retract (f : Pol σ) (nn : ∀ x, 0 ≤ eval x f)
    (compact : IsCompact {x | eval x f = 0}) :
    NeighbourhoodRetract {x | eval x f = 0} := by
  have cf := (smooth_poly f).continuous
  obtain ⟨S,hs,start,room⟩ := compact_core cf nn compact
  obtain ⟨n,hn,ε,he,grad⟩ := polynomial_gradient hs f (fun _ _ h => start h)
  obtain ⟨δ,hd,de,inner⟩ := room ε he
  obtain ⟨s,h,step⟩ := step_size hs f
  let K := S ∩ {x | eval x f ≤ δ}
  have hk : IsCompact K := hs.inter_right (isClosed_le cf continuous_const)
  have loss (x : σ → ℝ) (hx : x ∈ K) : update f s x ∈ K ∧
      s * eval x (energy f) ≤ 2*(eval x f - eval (update f s x) f) := by
    have hy := inner x hx.1 hx.2 (update f s x) (step x hx.1).1
    have e := (step x hx.1).2 hy
    have le : eval x f ≤ δ := hx.2
    exact ⟨⟨hy,by show eval (update f s x) f ≤ δ; linarith [mul_nonneg h.le (energy_nonneg f x)]⟩,e⟩
  have power (x) (hx : x ∈ K) (pos : 0 < eval x f) :
      1 ≤ (eval x (energy f) / (eval x f)^2)^n * eval x f :=
    grad x hx.1 pos (lt_of_le_of_lt hx.2 de)
  refine descent_on hk (sublevel_start cf start hd) (update f s) (fun x => budget n (eval x f))
    (update_cont f s) ((budget_cont n).comp cf) (fun x hx => (loss x hx).1)
    (fun x _ => budget_nonneg _ (nn x)) ?_ ?_ ?_
  · intro x hx
    rw [dist_comm,dist_eq_norm,update_len f h]
    exact budget_drop hn h (nn _) (nn _) (energy_nonneg _ _) (downhill_norm _ _)
      (power x hx) (loss x hx).2
  · intro x hx fixed
    have d := (loss x hx).2
    rw [fixed,sub_self,mul_zero] at d
    have g0 : eval x (energy f) = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right d h) (energy_nonneg _ _)
    change eval x f = 0
    by_contra ne
    have p := power x hx (lt_of_le_of_ne (nn x) (Ne.symm ne))
    rw [g0,zero_div,zero_pow hn.ne',zero_mul] at p
    exact zero_lt_one.not_ge p
  · intro x hx
    change eval x f = 0 at hx
    rw [hx,budget_zero hn]

end
end TameCurve

namespace TameCurve
open MvPolynomial Filter Set
open scoped Topology
noncomputable section

variable {σ : Type} [Fintype σ]

/-- The real ideal of all polynomials vanishing on Z. -/
def vanishes (Z : Set (σ → ℝ)) : Ideal (Pol σ) :=
  ⨅ z : Z, RingHom.ker (eval z.val)

omit [Fintype σ] in
lemma mem_vanishes {Z : Set (σ → ℝ)} {p : Pol σ} :
    p ∈ vanishes Z ↔ ∀ z ∈ Z, eval z p = 0 := by
  simp only [vanishes,Ideal.mem_iInf,RingHom.mem_ker,Subtype.forall]

/-- Real polynomial separation suffices. A finite set of generators
is combined into one nonnegative polynomial. -/
lemma algebraic_retract {Z : Set (σ → ℝ)} (compact : IsCompact Z)
    (sep : ∀ x, (∀ p ∈ vanishes Z, eval x p = 0) → x ∈ Z) :
    NeighbourhoodRetract Z := by
  classical
  obtain ⟨s,hs⟩ := (vanishes Z).fg_of_isNoetherianRing
  let f := ∑ p ∈ s, p^2
  have e (x) : eval x f = ∑ p ∈ s, (eval x p)^2 := by
    simp only [f,map_sum,map_pow]
  have he : Z = {x | eval x f = 0} := by
    ext x
    rw [mem_ofPred_eq,e]
    constructor
    · intro hx
      refine Finset.sum_eq_zero fun p hp => ?_
      have h : p ∈ vanishes Z := hs ▸ Ideal.subset_span (show p ∈ (s : Set (Pol σ)) from hp)
      rw [mem_vanishes.mp h x hx,sq,zero_mul]
    · intro h
      have zero := (Finset.sum_eq_zero_iff_of_nonneg
        (fun p _ => sq_nonneg (eval x p))).mp h
      have sub : vanishes Z ≤ RingHom.ker (eval x) := by
        rw [← hs]
        apply Ideal.span_le.mpr
        intro p hp
        exact sq_eq_zero_iff.mp (zero p hp)
      exact sep x (fun p hp => sub hp)
  rw [he] at compact ⊢
  exact polynomial_retract f (fun x => by
    rw [e]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _) compact

end
end TameCurve

namespace TameCurve
open MvPolynomial Filter Set
open scoped Topology
noncomputable section

variable {σ : Type} 

def RealPoly (f : (σ → ℝ) → ℝ) : Prop := ∃ p : Pol σ, ∀ x, eval x p = f x

def ComplexPoly (f : (σ → ℝ) → ℂ) : Prop :=
  RealPoly (fun x => (f x).re) ∧ RealPoly (fun x => (f x).im)

namespace RealPoly

lemma const (c : ℝ) : RealPoly (σ := σ) (fun _ => c) := ⟨C c,fun _ => eval_C c⟩

lemma coord (i : σ) : RealPoly (fun x => x i) := ⟨X i,fun _ => eval_X _⟩

variable {f g : (σ → ℝ) → ℝ}

lemma add (h : RealPoly f) (k : RealPoly g) : RealPoly (fun x => f x + g x) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := k
  exact ⟨p+q,fun x => by rw [map_add,hp,hq]⟩

lemma sub (h : RealPoly f) (k : RealPoly g) : RealPoly (fun x => f x - g x) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := k
  exact ⟨p-q,fun x => by rw [map_sub,hp,hq]⟩

lemma mul (h : RealPoly f) (k : RealPoly g) : RealPoly (fun x => f x * g x) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := k
  exact ⟨p*q,fun x => by rw [map_mul,hp,hq]⟩

lemma neg (h : RealPoly f) : RealPoly (fun x => -f x) := by
  obtain ⟨p,hp⟩ := h
  exact ⟨-p,fun x => by rw [map_neg,hp]⟩

end RealPoly

namespace ComplexPoly
variable {f g : (σ → ℝ) → ℂ}

lemma const (c : ℂ) : ComplexPoly (σ := σ) (fun _ => c) :=
  ⟨RealPoly.const c.re,RealPoly.const c.im⟩

lemma add (h : ComplexPoly f) (k : ComplexPoly g) : ComplexPoly (fun x => f x + g x) :=
  ⟨h.1.add k.1,h.2.add k.2⟩

lemma sub (h : ComplexPoly f) (k : ComplexPoly g) : ComplexPoly (fun x => f x - g x) :=
  ⟨h.1.sub k.1,h.2.sub k.2⟩

lemma conj (h : ComplexPoly f) : ComplexPoly (fun x => star (f x)) :=
  ⟨h.1,h.2.neg⟩

lemma mul (h : ComplexPoly f) (k : ComplexPoly g) : ComplexPoly (fun x => f x * g x) :=
  ⟨(h.1.mul k.1).sub (h.2.mul k.2),(h.1.mul k.2).add (h.2.mul k.1)⟩

lemma sum {ι : Type} [Fintype ι] {f : ι → (σ → ℝ) → ℂ} (h : ∀ i, ComplexPoly (f i)) :
    ComplexPoly (fun x => ∑ i, f i x) := by
  classical
  suffices ∀ s : Finset ι, ComplexPoly (fun x => ∑ i ∈ s, f i x) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact const _
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

lemma compose {ι : Type} {z : (σ → ℝ) → ι → ℂ}
    (h : ∀ i, ComplexPoly (fun x => z x i)) (p : MvPolynomial ι ℂ) :
    ComplexPoly (fun x => eval (z x) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp only [eval_C]; exact const _
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul,eval_X]; exact hp.mul (h i)
end ComplexPoly

/-- Real coordinates for all complex entries, independently. -/
def flatten (z : σ → ℂ) : σ ⊕ σ → ℝ :=
  Sum.elim (fun i => (z i).re) (fun i => (z i).im)

def unpack (x : σ ⊕ σ → ℝ) (i : σ) : ℂ := ⟨x (.inl i),x (.inr i)⟩

@[simp] lemma unpack_flatten (z : σ → ℂ) : unpack (flatten z) = z := rfl

@[simp] lemma flatten_unpack (x : σ ⊕ σ → ℝ) : flatten (unpack x) = x := by
  funext i
  cases i <;> rfl

lemma unpack_poly (i : σ) : ComplexPoly (fun x => unpack x i) :=
  ⟨RealPoly.coord (σ := σ ⊕ σ) (.inl i),RealPoly.coord (σ := σ ⊕ σ) (.inr i)⟩

lemma flatten_cont : Continuous (flatten (σ := σ)) := by
  apply continuous_pi
  rintro (i|i)
  · exact Complex.continuous_re.comp (continuous_apply i)
  · exact Complex.continuous_im.comp (continuous_apply i)

lemma unpack_cont : Continuous (unpack (σ := σ)) := by
  apply continuous_pi
  intro i
  have e : (fun x : σ ⊕ σ → ℝ => unpack x i) =
      (fun x : σ ⊕ σ → ℝ => (x (.inl i) : ℂ) + (x (.inr i) : ℂ) * Complex.I) := by
    funext x
    exact (Complex.re_add_im (unpack x i)).symm
  rw [e]
  fun_prop

end
end TameCurve

namespace TameCurve
open MvPolynomial Filter Set
open scoped Topology
noncomputable section

variable {σ : Type} [Fintype σ]

lemma complex_retract {Z : Set (σ → ℂ)} (compact : IsCompact Z)
    (sep : ∀ x : σ ⊕ σ → ℝ, (∀ F, ComplexPoly F →
      (∀ z ∈ Z, F (flatten z) = 0) → F x = 0) → unpack x ∈ Z) :
    NeighbourhoodRetract Z := by
  have real : NeighbourhoodRetract (flatten '' Z) := by
    apply algebraic_retract (compact.image flatten_cont)
    intro x hx
    refine ⟨unpack x,sep x ?_,flatten_unpack x⟩
    rintro F ⟨⟨p,hp⟩,⟨q,hq⟩⟩ z
    have vp : p ∈ vanishes (flatten '' Z) := by
      apply mem_vanishes.mpr
      rintro _ ⟨a,ha,rfl⟩
      simp only [hp,z a ha,Complex.zero_re]
    have vq : q ∈ vanishes (flatten '' Z) := by
      apply mem_vanishes.mpr
      rintro _ ⟨a,ha,rfl⟩
      simp only [hq,z a ha,Complex.zero_im]
    exact Complex.ext ((hp x).symm.trans (hx p vp)) ((hq x).symm.trans (hx q vq))
  obtain ⟨U,r,op,start,cont,hit,fix⟩ := real
  refine ⟨flatten ⁻¹' U,fun x => unpack (r (flatten x)),op.preimage flatten_cont,
    fun x hx => start ⟨x,hx,rfl⟩,?_,?_,?_⟩
  · exact unpack_cont.comp_continuousOn (cont.comp flatten_cont.continuousOn (fun _ h => h))
  · intro x hx
    obtain ⟨a,ha,e⟩ := hit (show flatten x ∈ U from hx)
    simp only [← e,unpack_flatten]
    exact ha
  · intro x hx
    simp only [fix _ ⟨x,hx,rfl⟩,unpack_flatten]

end
end TameCurve

/-!
The compactness argument below is from my proof of R3.H2.R1.H2,
adapting @tharunekam, @AnilAlapati and @matthewalbert-tech.
-/

namespace TameCurve
open Filter Set
open scoped Topology
noncomputable section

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

end PairCompact

open PairCompact OMA.S_wp_hodge_conjecture

variable {n : ℕ}

def column (x : HSpace n) (k i : Fin (n+1)) := x (i,k)

lemma col_proj (z : Fin (n+1) → ℂ) (k : Fin (n+1)) :
    column (projPt z) k = (star (z k) / (∑ i, z i * star (z i))) • z := by
  funext i
  simp only [column,projPt,Pi.smul_apply,smul_eq_mul]
  ring

lemma trace_proj {z : Fin (n+1) → ℂ} (hz : z ≠ 0) :
    ∑ i, projPt z (i,i) = 1 := by
  simp only [projPt,div_eq_mul_inv]
  rw [← Finset.sum_mul,mul_inv_cancel₀ (normSum_ne_zero' hz)]

lemma col_identity (z : Fin (n+1) → ℂ) (i j k : Fin (n+1)) :
    projPt z (i,k) * star (projPt z (j,k)) = projPt z (i,j)*projPt z (k,k) := by
  have e : star (∑ i, z i * star (z i)) = ∑ i, z i * star (z i) := by
    rw [star_sum]
    simp only [star_mul,star_star]
  simp only [projPt,star_div₀,e,star_mul,star_star]
  ring

lemma recover_column {x : HSpace n} (tr : ∑ i, x (i,i) = 1)
    (eq : ∀ i j k, x (i,k)*star (x (j,k)) = x (i,j)*x (k,k)) :
    ∃ k, column x k ≠ 0 ∧ projPt (column x k) = x := by
  obtain ⟨k,nk⟩ : ∃ k, x (k,k) ≠ 0 := by
    by_contra! h
    simp [h] at tr
  have den : ∑ i, column x k i * star (column x k i) = x (k,k) := by
    simp only [column,eq,← Finset.sum_mul,tr,one_mul]
  refine ⟨k,fun h => nk (congrFun h k),?_⟩
  funext ij
  rw [projPt,den,column,column,eq,mul_div_cancel_right₀ _ nk]

end
end TameCurve

namespace TameCurve
open Filter Set
open scoped Topology
noncomputable section

open OMA.S_wp_hodge_conjecture PairCompact MvPolynomial

/-- All projective algebraic sets in the statement's projector model
admit an ordinary open neighbourhood retraction, including singular,
reducible and empty ones. -/
theorem projective_retract {n : ℕ} {Z : Set (HSpace n)} (h : ProjAlg n Z) :
    NeighbourhoodRetract Z := by
  apply complex_retract (projective_compact h)
  intro x pass
  obtain ⟨S,hom,eq⟩ := h
  have tr : ∑ i, unpack x (i,i) = 1 := by
    apply sub_eq_zero.mp
    apply pass (fun y => (∑ i, unpack y (i,i)) - (1:ℂ))
    · exact (ComplexPoly.sum (f := fun i y => unpack y (i,i))
        (fun i => unpack_poly _)).sub (ComplexPoly.const _)
    · intro z hz
      obtain ⟨w,hw,rfl,_⟩ := (eq z).mp hz
      exact sub_eq_zero.mpr (trace_proj hw)
  have quadratic (i j k) : unpack x (i,k) * star (unpack x (j,k)) =
      unpack x (i,j) * unpack x (k,k) := by
    apply sub_eq_zero.mp
    apply pass (fun y => unpack y (i,k) * star (unpack y (j,k)) -
      unpack y (i,j) * unpack y (k,k))
    · exact ((unpack_poly _).mul (unpack_poly _).conj).sub ((unpack_poly _).mul (unpack_poly _))
    · intro z hz
      obtain ⟨w,_,rfl,_⟩ := (eq z).mp hz
      exact sub_eq_zero.mpr (col_identity w i j k)
  obtain ⟨k,nk,hk⟩ := recover_column tr quadratic
  apply (eq _).mpr
  refine ⟨_,nk,hk,?_⟩
  intro p hp
  apply pass (fun y => eval (column (unpack y) k) p)
  · exact ComplexPoly.compose (z := fun y => column (unpack y) k)
      (fun i => unpack_poly (i,k)) _
  · intro z hz
    obtain ⟨w,_,rfl,kill⟩ := (eq z).mp hz
    obtain ⟨d,hd⟩ := hom p hp
    rw [unpack_flatten,col_proj,eval_smul hd,kill p hp,mul_zero]

end
end TameCurve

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

end
end WordPrism

namespace WordPrism
open scoped BigOperators
noncomputable section
open OMA.S_wp_hodge_conjecture hiding boundary
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {j k : ℕ}
open TameCurve Set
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

omit [NormedSpace ℝ E] in
lemma vertices_face (s : Simplex (j+1) E) (i : Fin (j+2)) :
    vertices (simplexFace s i) = drop (vertices s) i := by
  funext l
  exact congrArg s (_root_.stdSimplex.map_vertex _ l)

def vertexChain (j : ℕ) : Chain j E →ₗ[ℚ] Words j E :=
  Finsupp.linearCombination ℚ (fun s => Finsupp.single (vertices s) 1)

omit [NormedSpace ℝ E] in
lemma vertex_unit (s : Simplex j E) :
    vertexChain j (Finsupp.single s 1) = Finsupp.single (vertices s) 1 := by
  rw [vertexChain,Finsupp.linearCombination_single,one_smul]

end
end WordPrism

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

/-!
Choose generic real weights on finitely many sites. An (m+2)-fold tie
would require a prescribed vector of m+1 weight differences to lie in
a Lipschitz image of a thin compactum. No uniform gap along the union
of compacta is needed.
-/
open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal
noncomputable section
namespace TieControl
variable {I E J : Type} [Fintype I] [MetricSpace E] {m : ℕ}

def difference (e : Fin (m+2) ↪ I) : (I → ℝ) →L[ℝ] Fin (m+1) → ℝ :=
  ContinuousLinearMap.pi fun i =>
    (ContinuousLinearMap.proj (e i.succ) : (I → ℝ) →L[ℝ] ℝ) -
      (ContinuousLinearMap.proj (e 0) : (I → ℝ) →L[ℝ] ℝ)

omit [Fintype I] in
theorem onto (e : Fin (m+2) ↪ I) : Function.Surjective (difference e) := by
  intro a
  let b : Fin (m+2) → ℝ := Fin.cons 0 a
  refine ⟨Function.extend e b 0,?_⟩
  funext i
  change Function.extend e b (0 : I → ℝ) (e i.succ) -
    Function.extend e b (0 : I → ℝ) (e 0) = a i
  rw [e.injective.extend_apply,e.injective.extend_apply]
  simp [b]

def gaps (p : I → E) (e : Fin (m+2) ↪ I) (x : E) : Fin (m+1) → ℝ :=
  fun i => dist x (p (e 0)) - dist x (p (e i.succ))

omit [Fintype I] in
lemma gaps_lipschitz (p : I → E) (e : Fin (m+2) ↪ I) :
    LipschitzWith 2 (gaps p e) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_ofNat]
  apply (dist_pi_le_iff (by positivity)).mpr
  intro i
  rw [Real.dist_eq]
  unfold gaps
  have h (z : E) : dist x z ≤ dist x y + dist y z := dist_triangle _ _ _
  have g (z : E) : dist y z ≤ dist x y + dist x z :=
    (dist_triangle y x z).trans_eq (by rw [dist_comm y x])
  apply abs_le.mpr
  constructor
  · linarith only [g (p (e 0)), h (p (e i.succ))]
  · linarith only [h (p (e 0)), g (p (e i.succ))]

def win (p : I → E) (a : I → ℝ) (x : E) (i : I) : Prop :=
  ∀ j, dist x (p i) + a i ≤ dist x (p j) + a j

theorem choose_weights [Countable J] (p : I → E)
    (S : J → Set E) (hc : ∀ j, IsCompact (S j))
    (hs : ∀ j, dimH (S j) < ((m+1 : ℕ) : ℝ≥0∞)) {δ : ℝ} (hp : 0 < δ) :
    ∃ a : I → ℝ, (∀ i, |a i| < δ) ∧
      ∀ j, ∀ x ∈ S j, ∀ e : Fin (m+2) ↪ I, ¬ (∀ i, win p a x (e i)) := by
  classical
  let T (w : J × (Fin (m+2) ↪ I)) :=
    difference w.2 ⁻¹' (gaps p w.2 '' S w.1)ᶜ
  have op (w) : IsOpen (T w) :=
    ((hc _).image (gaps_lipschitz p w.2).continuous).isClosed.isOpen_compl.preimage
      (difference w.2).continuous
  have dense (w) : Dense (T w) := by
    apply Dense.preimage _ ((difference w.2).isOpenMap (onto _))
    apply dense_compl_of_dimH_lt_finrank
    apply ((gaps_lipschitz p _).dimH_image_le _).trans_lt
    simpa using hs w.1
  obtain ⟨a,ha,small⟩ := (dense_iInter_of_isOpen op dense).exists_mem_open
    Metric.isOpen_ball (Metric.nonempty_ball.mpr hp : (Metric.ball (0 : I → ℝ) δ).Nonempty)
  refine ⟨a,fun i => ?_,?_⟩
  · have b := (dist_le_pi_dist a (0 : I → ℝ) i).trans_lt (Metric.mem_ball.mp small)
    simpa [Real.dist_eq] using b
  intro j x hx e h
  have miss := mem_iInter.mp ha (j,e)
  apply miss
  refine ⟨x,hx,?_⟩
  funext i
  change dist x (p (e 0)) - dist x (p (e i.succ)) = a (e i.succ) - a (e 0)
  linarith only [h 0 (e i.succ),h i.succ (e 0)]

lemma stable (p : I → E) (a : I → ℝ) (x : E) :
    ∀ᶠ y in 𝓝 x, ∀ i, win p a y i → win p a x i := by
  apply eventually_all.mpr
  intro i
  by_cases hi : win p a x i
  · exact Eventually.of_forall (fun _ _ => hi)
  unfold win at hi
  push Not at hi
  obtain ⟨j,hj⟩ := hi
  have ct (k : I) : ContinuousAt (fun y : E => dist y (p k) + a k) x :=
    (continuousAt_id.dist continuousAt_const).add continuousAt_const
  filter_upwards [(ct j).eventually_lt (ct i) hj] with y hy
  intro h
  exact (hy.not_ge (h j)).elim

theorem local_choices [Countable J] [Nonempty E] {D : Set E} (hd : IsCompact D)
    (S : J → Set E) (hc : ∀ j, IsCompact (S j)) (sub : ∀ j, S j ⊆ D)
    (hs : ∀ j, dimH (S j) < ((m+1 : ℕ) : ℝ≥0∞)) {r : ℝ} (hr : 0 < r) :
    ∃ f : E → E, ∀ j, ∀ x ∈ S j, ∃ t : Finset E, t.card ≤ m+1 ∧
      ∀ᶠ y in 𝓝 x, dist y x < r ∧ dist (f y) x < r ∧ f y ∈ t := by
  classical
  let δ := r/4
  have pos : 0 < δ := by unfold δ; positivity
  obtain ⟨s,hfin,hcov⟩ := Metric.totallyBounded_iff.mp hd.totallyBounded δ pos
  let t := insert (Classical.arbitrary E) hfin.toFinset
  have : Nonempty (↥t) := ⟨⟨_,Finset.mem_insert_self _ _⟩⟩
  let p : t → E := Subtype.val
  have cover : ∀ x ∈ D, ∃ i, dist x (p i) < δ := by
    intro x hx
    obtain ⟨y,hy,h⟩ := mem_iUnion₂.mp (hcov hx)
    exact ⟨⟨y,Finset.mem_insert_of_mem (hfin.mem_toFinset.mpr hy)⟩,h⟩
  obtain ⟨a,ha,good⟩ := choose_weights p S hc hs pos
  have choose_min (x : E) : ∃ i, win p a x i := by
    obtain ⟨i,_,hi⟩ := Finset.univ.exists_min_image (fun i => dist x (p i) + a i)
      Finset.univ_nonempty
    exact ⟨i,fun j => hi j (Finset.mem_univ _)⟩
  choose g hg using choose_min
  refine ⟨p ∘ g,?_⟩
  intro j x hx
  let W := Finset.univ.filter (win p a x)
  have hw (i : ↥W) := (Finset.mem_filter.mp i.property).2
  have few : W.card ≤ m+1 := by
    by_contra! lt
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (α := Fin (m+2)) (β := ↥W)
      (by simpa only [Fintype.card_fin,Fintype.card_coe] using Nat.succ_le_of_lt lt)
    exact good j x hx (e.trans (Function.Embedding.subtype _)) (fun i => hw (e i))
  refine ⟨W.image p,Finset.card_image_le.trans few,?_⟩
  obtain ⟨i,hi⟩ := cover x (sub j hx)
  filter_upwards [stable p a x,Metric.ball_mem_nhds x hr] with y hy hy'
  have h := hy (g y) (hg y)
  refine ⟨hy',?_,Finset.mem_image.mpr ⟨g y,Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,h⟩,rfl⟩⟩
  change dist (p (g y)) x < r
  rw [dist_comm]
  have lo := (abs_lt.mp (ha (g y))).1
  have up := (abs_lt.mp (ha i)).2
  dsimp [δ] at *
  linarith only [h i,hi,lo,up,hr]

end TieControl
end

namespace WordPrism
open scoped BigOperators
open SmallChainsProof
open SmallChainsProof.W863WordSubdivision (subdivide Centers subdivide_zero
  subdivide_single_succ boundary_subdivide mem_subdivide_single_succ)
open SmallChainsProof.W863WordHomotopy (homotopy boundary_homotopy_succ)
noncomputable section
variable {E : Type} {j : ℕ}

open Classical in
def letters (v : Word j E) : Finset E := Finset.univ.image v

lemma mem_letters (v : Word j E) (x : E) : x ∈ letters v ↔ ∃ i, v i = x := by
  classical
  simp [letters]

lemma letters_drop (v : Word (j+1) E) (i : Fin (j+2)) :
    letters (drop v i) ⊆ letters v := by
  intro x hx
  obtain ⟨l,rfl⟩ := (mem_letters _ _).mp hx
  exact (mem_letters _ _).mpr ⟨_,rfl⟩

def pick (s : Finset E) (h : s.Nonempty) := Classical.choose h

def middle : Centers E :=
  fun _ v => pick (letters v) ⟨v 0,(mem_letters v _).mpr ⟨0,rfl⟩⟩

lemma middle_mem (v : Word j E) : middle j v ∈ letters v :=
  Classical.choose_spec (show (letters v).Nonempty from ⟨v 0,(mem_letters v _).mpr ⟨0,rfl⟩⟩)

lemma middle_eq {v : Word j E} {k : ℕ} {w : Word k E} (h : letters v = letters w) :
    middle j v = middle k w := by
  unfold middle
  congr 1

/-- A symmetric choice of centre annihilates repeated-letter words.
For a maximal face its centre agrees with the centre of the whole word.
For any shorter face its subdivided chain vanishes by induction.
Thus all faces can be coned from the same point and cancel by d² = 0. -/
lemma repeated (v : Word (j+1) E) (h : (letters v).card ≤ j+1) :
    subdivide middle (j+1) (Finsupp.single v 1) = 0 := by
  classical
  induction j with
  | zero =>
    have eq : v 0 = v 1 :=
      (Finset.card_le_one.mp h) _ ((mem_letters v _).mpr ⟨0,rfl⟩)
        _ ((mem_letters v _).mpr ⟨1,rfl⟩)
    have e : drop v 0 = drop v 1 := by
      funext i
      fin_cases i
      exact eq.symm
    rw [subdivide_single_succ,boundary_single,Fin.sum_univ_two,e]
    simp
  | succ j ih =>
    let a := middle (j+2) v
    have face (i : Fin (j+3)) :
        subdivide middle (j+1) (Finsupp.single (drop v i) 1) =
          cone a j (subdivide middle j
            (boundary j (Finsupp.single (drop v i) 1))) := by
      obtain hs | hs := le_or_gt (letters (drop v i)).card (j+1)
      · rw [← boundary_subdivide,ih _ hs,map_zero,map_zero]
      · have eq := Finset.eq_of_subset_of_card_le (letters_drop v i)
          (h.trans (Nat.succ_le_of_lt hs))
        rw [subdivide_single_succ,middle_eq eq]
    let c := boundary (j+1) (Finsupp.single v (1:ℚ))
    have cancel : subdivide middle (j+1) c =
        cone a j (subdivide middle j (boundary j c)) := by
      unfold c
      rw [boundary_single,map_sum,map_sum,map_sum,map_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [map_zsmul,face]
    rw [show boundary j c = 0 from boundary_boundary j _, map_zero, map_zero] at cancel
    rw [subdivide_single_succ,cancel,map_zero]

def withinLetters (P : E → Prop) (c : Words j E) : Prop :=
  ∀ v, c v ≠ 0 → ∀ i, P (v i)

variable {P : E → Prop} {c d : Words j E}

lemma one_word {v : Word j E} (h : ∀ i, P (v i)) :
    withinLetters P (Finsupp.single v 1) :=
  on_single (fun w : Word j E => ∀ i, P (w i)) v h 1

lemma withinLetters.sub (hc : withinLetters P c) (hd : withinLetters P d) :
    withinLetters P (c-d) := by
  intro v h
  by_cases e : c v = 0
  · apply hd
    intro eq
    exact h (by rw [Finsupp.sub_apply,e,eq,sub_zero])
  · exact hc v e

lemma withinLetters.put (hc : withinLetters P c) {x : E} (hx : P x) :
    withinLetters P (cone x j c) := by
  refine carry _ _ (fun w : Word (j+1) E => ∀ i, P (w i)) ?_
  intro v hv
  rw [cone_single]
  apply one_word
  intro i
  cases i using Fin.cases with
  | zero => exact hx
  | succ i => exact hc v hv i

lemma withinLetters.bound {c : Words (j+1) E} (hc : withinLetters P c) :
    withinLetters P (boundary j c) := by
  refine carry _ _ (fun w : Word j E => ∀ i, P (w i)) ?_
  intro v hv w hw
  rw [boundary_single] at hw
  obtain ⟨i,_,hi⟩ := Finsupp.mem_support_finsetSum _ (Finsupp.mem_support_iff.mpr hw)
  apply one_word (v := drop v i) (fun l => hc v hv (i.succAbove l)) w
  intro ez
  exact (Finsupp.mem_support_iff.mp hi) (by rw [Finsupp.smul_apply,ez,smul_zero])

lemma withinLetters.cut (hc : withinLetters P c) :
    withinLetters P (subdivide middle j c) := by
  induction j with
  | zero => exact hc
  | succ j ih =>
    refine carry _ _ (fun w : Word (j+1) E => ∀ i, P (w i)) ?_
    intro v hv
    rw [subdivide_single_succ]
    obtain ⟨i,e⟩ := (mem_letters v _).mp (middle_mem v)
    exact (ih (one_word (hc v hv)).bound).put (e ▸ hc v hv i)

lemma withinLetters.move (hc : withinLetters P c) :
    withinLetters P (homotopy middle j c) := by
  induction j with
  | zero =>
    intro v hv
    simp [homotopy] at hv
  | succ j ih =>
    refine carry _ _ (fun w : Word (j+2) E => ∀ i, P (w i)) ?_
    intro v hv
    rw [homotopy,Finsupp.linearCombination_single,one_smul]
    have h := one_word (hc v hv)
    exact ((h.sub h.cut).sub (ih h.bound)).put (hc v hv 0)

lemma discrete_filling {c : Words (j+1) E} (cyc : boundary j c = 0)
    (few : ∀ v, c v ≠ 0 → (letters v).card ≤ j+1)
    {J : Type} (A : J → Set E) (sub : ∀ v, c v ≠ 0 → ∃ a, ∀ i, v i ∈ A a) :
    ∃ d : Words (j+2) E, (∀ w, d w ≠ 0 → ∃ a, ∀ i, w i ∈ A a) ∧ boundary (j+1) d = c := by
  have van : subdivide middle (j+1) c = 0 := by
    refine agree _ (0 : Words (j+1) E →ₗ[ℚ] Words (j+1) E) c ?_
    exact fun v hv => repeated v (few v hv)
  refine ⟨homotopy middle (j+1) c,?_,by
    rw [boundary_homotopy_succ,cyc,map_zero,van,sub_zero,sub_zero]⟩
  refine carry _ _ (fun w : Word (j+2) E => ∃ a, ∀ i, w i ∈ A a) ?_
  intro v hv w hw
  obtain ⟨a,ha⟩ := sub v hv
  exact ⟨a,(one_word (P := fun x => x ∈ A a) ha).move w hw⟩

end
end WordPrism

namespace WordPrism
open scoped BigOperators
noncomputable section
open OMA.S_wp_hodge_conjecture hiding boundary
open Set
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {j : ℕ}

lemma local_push {X U : Set E} {R : E → E} (cont : ContinuousOn R U)
    (hit : Set.MapsTo R U X) (fix : ∀ x ∈ X, R x = x)
    (G : (n : ℕ) → Simplex n E → Prop)
    (q : (n : ℕ) → Simplex n E → BarySimplex n → E)
    (f : (n : ℕ) → Simplex n E → Simplex n E)
    (inside : ∀ n s, G n s → ∀ x, s x ∈ X)
    (cq : ∀ n s, G n s → Continuous (q n s))
    (ok : ∀ n s, G n s → ∀ p, segment s (q n s) p ∈ U)
    (faces : ∀ n s, G (n+1) s → ∀ i, G n (simplexFace s i) ∧
      ∀ x, q (n+1) s (_root_.stdSimplex.map i.succAbove x) = q n (simplexFace s i) x)
    (last : ∀ n s, G n s → ∀ x, R (q n s x) = f n s x)
    {j : ℕ} (c : Chain j E) (hc : IsCycle c) (good : ∀ s, c s ≠ 0 → G j s) :
    ∃ b, ChainIn X b ∧ edge j b = c - push f j c := by
  classical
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

/-- Singular cycles in a small union of patches will be filled in X.
Only a tube around the compact set D is required, even if X is open
in a projective locus. -/
structure LocalModel (X D : Set E) (r : ℝ) where
  U : Set E
  R : E → E
  pos : 0 < r
  tube : Metric.thickening (4*r) D ⊆ U
  cont : ContinuousOn R U
  hit : MapsTo R U X
  fix : ∀ x ∈ X, R x = x

def clustered (D : Set E) (r : ℝ) (z : Word j E) : Prop :=
  ∃ x ∈ D, ∀ i, dist (z i) x < r

omit [NormedSpace ℝ E] in
lemma clustered_drop {D : Set E} {r : ℝ} {z : Word (j+1) E}
    (h : clustered D r z) (i : Fin (j+2)) : clustered D r (drop z i) := by
  obtain ⟨x,hx,b⟩ := h
  exact ⟨x,hx,fun _ => b _⟩

def snap (g : E → E) (j : ℕ) := (mapVertices g j).comp (vertexChain j)

lemma snap_unit (g : E → E) (s : Simplex j E) :
    snap g j (Finsupp.single s 1) = Finsupp.single (g ∘ vertices s) 1 := by
  rw [snap,LinearMap.comp_apply,vertex_unit,mapVertices_single]

lemma snap_closed (g : E → E) {u : Chain (j+1) E} (hu : IsCycle u) :
    boundary j (snap g (j+1) u) = 0 := by
  have eq : boundary j (snap g (j+1) u) = snap g j (edge j u) := by
    refine agree ((boundary j).comp (snap g (j+1))) ((snap g j).comp (edge j)) u ?_
    intro s _
    rw [LinearMap.comp_apply,LinearMap.comp_apply,edge_unit,snap_unit,boundary_single,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_zsmul,snap_unit,vertices_face]
    rfl
  change edge j u = 0 at hu
  rw [eq,hu,map_zero]

namespace LocalModel
variable {X D : Set E} {r : ℝ} (A : LocalModel X D r)

lemma near {z : Word j E} (h : clustered D r z) (t : BarySimplex j) :
    mix z t ∈ A.U := by
  obtain ⟨x,hx,b⟩ := h
  apply A.tube
  exact Metric.mem_thickening_iff.mpr ⟨x,hx,
    (mix_close z t x (fun i => (b i).le)).trans_lt (by linarith [A.pos])⟩

def render (j : ℕ) (z : Word j E) : Simplex j E := by
  classical
  exact if h : clustered D r z then
    ⟨A.R ∘ mix z,A.cont.comp_continuous (mix_cont _) (A.near h)⟩
    else ContinuousMap.const _ (z 0)

lemma run {z : Word j E} (h : clustered D r z) (t : BarySimplex j) :
    A.render j z t = A.R (mix z t) := by
  classical
  simp only [render,dif_pos h,ContinuousMap.coe_mk,Function.comp_apply]

lemma face {z : Word (j+1) E} (h : clustered D r z) (i : Fin (j+2)) :
    simplexFace (A.render (j+1) z) i = A.render j (drop z i) := by
  apply ContinuousMap.ext
  intro t
  change A.render (j+1) z (_root_.stdSimplex.map i.succAbove t) = _
  rw [A.run h,A.run (clustered_drop h i),mix_map]
  rfl

def chain (j : ℕ) := readWords A.render j

lemma unit (z : Word j E) :
    A.chain j (Finsupp.single z 1) = Finsupp.single (A.render j z) 1 := read_unit _ _

lemma supported {b : Words j E} (hb : ∀ z, b z ≠ 0 → clustered D r z) :
    ChainIn X (A.chain j b) := by
  refine carry (A.chain j) b (fun s : Simplex j E => ∀ t, s t ∈ X) ?_
  intro z hz
  rw [A.unit]
  apply on_single (fun s : Simplex j E => ∀ t, s t ∈ X)
  intro t
  rw [A.run (hb z hz)]
  exact A.hit (A.near (hb z hz) t)

lemma commutes {b : Words (j+1) E} (hb : ∀ z, b z ≠ 0 → clustered D r z) :
    edge j (A.chain (j+1) b) = A.chain j (boundary j b) := by
  refine agree ((edge j).comp (A.chain (j+1))) ((A.chain j).comp (boundary j)) b ?_
  intro z hz
  rw [LinearMap.comp_apply,LinearMap.comp_apply,A.unit,edge_unit,boundary_single,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul,A.unit,A.face (hb z hz)]


def inside (X D : Set E) (r : ℝ) (g : E → E) (j : ℕ) (s : Simplex j E) : Prop :=
  (∀ t, s t ∈ X) ∧ ∃ x ∈ D, ∀ t, dist (s t) x < r ∧ dist (g (s t)) x < r

omit [NormedSpace ℝ E] in
lemma projected {s : Simplex j E} {g : E → E} (h : inside X D r g j s) :
    clustered D r (g ∘ vertices s) := by
  obtain ⟨_,x,hx,h⟩ := h
  exact ⟨x,hx,fun i => (h (_root_.stdSimplex.vertex i)).2⟩

lemma compare {g : E → E} {u : Chain j E}
    (good : ∀ s, u s ≠ 0 → inside X D r g j s) (cyc : IsCycle u) :
    ∃ b, ChainIn X b ∧ edge j b = u - A.chain j (snap g j u) := by
  let f (n) (s : Simplex n E) := A.render n (g ∘ vertices s)
  have same : A.chain j (snap g j u) = push f j u := by
    refine agree ((A.chain j).comp (snap g j)) (push f j) u ?_
    intro s _
    rw [LinearMap.comp_apply,snap_unit,A.unit,push_one]
  rw [same]
  refine local_push A.cont A.hit A.fix (inside X D r g)
    (fun _ s => mix (g ∘ vertices s)) f (fun _ _ h => h.1) (fun _ _ _ => mix_cont _)
      ?_ ?_ ?_ u cyc good
  · intro n s h p
    obtain ⟨_,x,hx,h⟩ := h
    let q := mix (g ∘ vertices s)
    have hq : dist (q p.1) x ≤ r :=
      mix_close _ _ x (fun i => (h (_root_.stdSimplex.vertex i)).2.le)
    apply A.tube
    refine Metric.mem_thickening_iff.mpr ⟨x,hx,?_⟩
    have hi := (h p.1).1
    apply (dist_triangle _ (s p.1) _).trans_lt
    apply (add_le_add_left (segment_near s q p) _).trans_lt
    have tr := dist_triangle (q p.1) x (s p.1)
    rw [dist_comm x] at tr
    linarith only [tr,hq,hi,A.pos]
  · intro n s h i
    obtain ⟨hc,x,hx,h⟩ := h
    refine ⟨⟨fun _ => hc _,x,hx,fun _ => h _⟩,fun t => ?_⟩
    rw [vertices_face,mix_map]
    rfl
  · intro n s h t
    exact (A.run (projected h) t).symm

end LocalModel
end
end WordPrism

noncomputable section
namespace WordPrism
open OMA.S_wp_hodge_conjecture hiding boundary
open Set SmallChainsProof SmallChainsProof.W863SupportClasses

variable {E : Type} [TopologicalSpace E] {j m : ℕ} {X Y : Set E}

lemma wider {c : Chain j E} (h : ChainIn X c) (s : X ⊆ Y) : ChainIn Y c :=
  fun a ha t => s (h a ha t)

lemma in_sum {c d : Chain j E} (h : ChainIn X c) (g : ChainIn X d) : ChainIn X (c+d) :=
  (mem_supportedChains X _).mp ((supportedChains j X).add_mem
    ((mem_supportedChains X _).mpr h) ((mem_supportedChains X _).mpr g))

lemma in_diff {c d : Chain j E} (h : ChainIn X c) (g : ChainIn X d) : ChainIn X (c-d) :=
  (mem_supportedChains X _).mp ((supportedChains j X).sub_mem
    ((mem_supportedChains X _).mpr h) ((mem_supportedChains X _).mpr g))

lemma edge_in {c : Chain (j+1) E} (h : ChainIn X c) : ChainIn X (edge j c) := by
  refine carry (edge j) c (fun s : Simplex j E => ∀ t, s t ∈ X) ?_
  intro s hs w hw
  rw [edge_unit] at hw
  obtain ⟨i,_,hi⟩ := Finsupp.mem_support_finsetSum _ (Finsupp.mem_support_iff.mpr hw)
  apply on_single (fun v : Simplex j E => ∀ t, v t ∈ X)
    (simplexFace s i) (fun _ => h s hs _) (1 : ℚ) w
  intro z
  exact (Finsupp.mem_support_iff.mp hi) (by rw [Finsupp.smul_apply,z,smul_zero])

lemma divide {A B : Set E} {c : Chain j E} (h : ChainIn X c)
    (small : ∀ s, c s ≠ 0 → (∀ t, s t ∈ A) ∨ (∀ t, s t ∈ B)) :
    ∃ a b : Chain j E, ChainIn (X ∩ A) a ∧ ChainIn (X ∩ B) b ∧ a+b = c := by
  classical
  let a := c.filter (fun s => ∀ t, s t ∈ A)
  refine ⟨a,c-a,?_,?_,by abel⟩
  · intro s hs t
    have p : ∀ t, s t ∈ A := by
      by_contra e
      exact hs (by simp only [a,Finsupp.filter_apply,if_neg e])
    exact ⟨h s (by simpa only [a,Finsupp.filter_apply,if_pos p] using hs) t,p t⟩
  · intro s hs t
    have p : ¬ ∀ t, s t ∈ A := by
      intro e
      exact hs (by simp only [Finsupp.sub_apply,a,Finsupp.filter_apply,if_pos e,sub_self])
    have ne : c s ≠ 0 := by simpa only [Finsupp.sub_apply,a,Finsupp.filter_apply,if_neg p,sub_zero] using hs
    exact ⟨h s ne t,(small s ne).resolve_left p t⟩

theorem two_open_glue {U V O : Set E}
    (fills : ∀ c : Chain (m+1) E, ChainIn (X ∩ O) c → IsCycle c →
      ∃ b, ChainIn (X ∩ (U ∩ V)) b ∧ edge (m+1) b = c)
    (L : Chain (m+2) E →ₗ[ℚ] ℚ) (closed : ∀ b, ChainIn X b → L (edge (m+2) b) = 0)
    (ku : ¬∃ c, ChainIn (X ∩ U) c ∧ IsCycle c ∧ L c ≠ 0)
    (kv : ¬∃ c, ChainIn (X ∩ V) c ∧ IsCycle c ∧ L c ≠ 0)
    {A B : Set E} (oa : IsOpen A) (ob : IsOpen B)
    (au : A ⊆ U) (bv : B ⊆ V) (ov : A ∩ B ⊆ O) :
    ¬∃ c, ChainIn (X ∩ (A ∪ B)) c ∧ IsCycle c ∧ L c ≠ 0 := by
  rintro ⟨c,hc,zc,nc⟩
  obtain ⟨w,hw,zw,small,p,hp,ep⟩ :=
    two_opens E (X ∩ (A ∪ B)) A B oa ob inter_subset_right _ c hc zc
  obtain ⟨a,b,ha,hb,add⟩ := divide (wider hw inter_subset_left) small
  change edge (m+1) w = 0 at zw
  rw [← add,map_add] at zw
  have he : edge (m+1) a = -edge (m+1) b := eq_neg_of_add_eq_zero_left zw
  have near : ChainIn (X ∩ O) (edge (m+1) a) := by
    intro s hs t
    have ne : edge (m+1) b s ≠ 0 := by
      intro hz
      exact hs (by rw [he,Finsupp.neg_apply,hz,neg_zero])
    have aa := edge_in ha s hs t
    exact ⟨aa.1,ov ⟨aa.2,(edge_in hb s ne t).2⟩⟩
  obtain ⟨q,hq,eq⟩ := fills _ near (edge_cycle _ _)
  have za : IsCycle (a-q) := by
    change edge (m+1) (a-q) = 0
    rw [map_sub,eq,sub_self]
  have zb : IsCycle (b+q) := by
    change edge (m+1) (b+q) = 0
    rw [map_add,eq,he,add_neg_cancel]
  have ua := in_diff (wider ha (show X ∩ A ⊆ X ∩ U from fun _ h => ⟨h.1,au h.2⟩))
    (wider hq (show X ∩ (U ∩ V) ⊆ X ∩ U from fun _ h => ⟨h.1,h.2.1⟩))
  have vb := in_sum (wider hb (show X ∩ B ⊆ X ∩ V from fun _ h => ⟨h.1,bv h.2⟩))
    (wider hq (show X ∩ (U ∩ V) ⊆ X ∩ V from fun _ h => ⟨h.1,h.2.2⟩))
  have ka : L (a-q) = 0 := by
    by_contra ne
    exact ku ⟨_,ua,za,ne⟩
  have kb : L (b+q) = 0 := by
    by_contra ne
    exact kv ⟨_,vb,zb,ne⟩
  have e := closed p (wider hp inter_subset_left)
  change edge (m+2) p = c-w at ep
  have ew : w = (a-q)+(b+q) := by rw [← add]; abel
  exact nc (by simpa only [ep,map_sub,ew,map_add,ka,kb,add_zero,sub_zero] using e)

end WordPrism
end

noncomputable section
namespace WordPrism
open OMA.S_wp_hodge_conjecture hiding boundary
open Set Filter TameCurve MeasureTheory
open scoped ENNReal Topology
open SmallChainsProof.W863SmallChains SmallChainsProof.W863RegisteredSubdivision

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {m : ℕ} {X D W : Set E} {r : ℝ}

namespace LocalModel

lemma fill (A : LocalModel X D r) {g : E → E} {u : Chain (m+1) E}
    (cyc : IsCycle u) (good : ∀ s, u s ≠ 0 → inside X D r g (m+1) s)
    (few : ∀ s, u s ≠ 0 → (letters (g ∘ vertices s)).card ≤ m+1) :
    ∃ b, ChainIn X b ∧ edge (m+1) b = u := by
  let B (x : ↥D) := Metric.ball x.val r
  have size : ∀ v, snap g (m+1) u v ≠ 0 → (letters v).card ≤ m+1 := by
    refine carry _ _ (fun v : Word (m+1) E => (letters v).card ≤ m+1) ?_
    intro s hs
    rw [snap_unit]
    apply on_single
    exact few s hs
  have boxes : ∀ v, snap g (m+1) u v ≠ 0 → ∃ x, ∀ i, v i ∈ B x := by
    refine carry _ _ (fun v : Word (m+1) E => ∃ x, ∀ i, v i ∈ B x) ?_
    intro s hs
    rw [snap_unit]
    apply on_single
    obtain ⟨x,hx,h⟩ := projected (good s hs)
    exact ⟨⟨x,hx⟩,h⟩
  obtain ⟨d,hd,ed⟩ := discrete_filling (snap_closed g cyc) size B boxes
  have cl : ∀ z, d z ≠ 0 → clustered D r z := by
    intro z hz
    obtain ⟨x,hx⟩ := hd z hz
    exact ⟨x,x.property,hx⟩
  obtain ⟨b,hb,eb⟩ := A.compare good cyc
  exact ⟨b + A.chain _ d,in_sum hb (A.supported cl),by
    rw [map_add,eb,A.commutes cl,ed,sub_add_cancel]⟩

omit [NormedSpace ℝ E] in
lemma from_retraction (rx : NeighbourhoodRetract X) (ow : IsOpen W) (hd : IsCompact D)
    (sub : D ⊆ X ∩ W) : ∃ r : ℝ, Nonempty (LocalModel (X ∩ W) D r) := by
  obtain ⟨U,R,op,xu,rc,rh,rf⟩ := rx
  let T := U ∩ interior (R ⁻¹' W)
  have dt : D ⊆ T := by
    intro x hx
    obtain ⟨xx,xw⟩ := sub hx
    have cu := rc.continuousAt (op.mem_nhds (xu xx))
    exact ⟨xu xx,mem_interior_iff_mem_nhds.mpr
      (cu.preimage_mem_nhds (ow.mem_nhds (by rw [rf _ xx]; exact xw)))⟩
  obtain ⟨ρ,hρ,tube⟩ := hd.exists_thickening_subset_open (op.inter isOpen_interior) dt
  refine ⟨ρ/4,⟨T,R,by positivity,?_,rc.mono inter_subset_left,?_,fun x hx => rf x hx.1⟩⟩
  · rw [show 4*(ρ/4)=ρ by ring]
    exact tube
  · exact fun _ hx => ⟨rh hx.1,show _ ∈ R ⁻¹' W from interior_subset hx.2⟩

end LocalModel

/-- The inclusion of a single open neighbourhood of the entire countable
union in the prescribed larger relative open set kills homology in degree
m+1. An input cycle is subdivided after choosing that neighbourhood. -/
theorem thin_fill {J : Type} [Countable J]
    (rx : NeighbourhoodRetract X) (ow : IsOpen W) (hd : IsCompact D)
    (sub : D ⊆ X ∩ W) (S : J → Set E) (hc : ∀ j, IsCompact (S j))
    (sd : ∀ j, S j ⊆ D) (hs : ∀ j, dimH (S j) < ((m+1 : ℕ) : ℝ≥0∞)) :
    ∃ O, IsOpen O ∧ (∀ j, S j ⊆ O) ∧ O ⊆ W ∧
      ∀ c : Chain (m+1) E, ChainIn (X ∩ O) c → IsCycle c →
        ∃ b, ChainIn (X ∩ W) b ∧ edge (m+1) b = c := by
  classical
  obtain ⟨r,⟨A⟩⟩ := LocalModel.from_retraction rx ow hd sub
  obtain ⟨g,hg⟩ := TieControl.local_choices hd S hc sd hs A.pos
  let I := ↥D × {t : Finset E // t.card ≤ m+1}
  let B (i : I) := interior {y | y ∈ W ∧ dist y i.1.val < r ∧
    dist (g y) i.1.val < r ∧ g y ∈ i.2.val}
  have readPatch (i : I) {y} (hy : y ∈ B i) :
      y ∈ W ∧ dist y i.1.val < r ∧ dist (g y) i.1.val < r ∧ g y ∈ i.2.val :=
    show y ∈ {v | v ∈ W ∧ dist v i.1.val < r ∧ dist (g v) i.1.val < r ∧
      g v ∈ i.2.val} from interior_subset hy
  have ov : (⋃ i, B i) ⊆ W := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact (readPatch i hi).1
  refine ⟨⋃ i, B i,isOpen_iUnion (fun _ => isOpen_interior),?_,ov,?_⟩
  · intro j x hx
    obtain ⟨t,ht,h⟩ := hg j x hx
    exact mem_iUnion.mpr ⟨(⟨x,sd j hx⟩,⟨t,ht⟩),mem_interior_iff_mem_nhds.mpr
      (inter_mem (ow.mem_nhds (sub (sd j hx)).2) h)⟩
  intro c h z
  have cover (s : Simplex (m+1) E) (h' : s ∈ c.support) (x : BarySimplex (m+1)) :
      ∃ i, s x ∈ B i := mem_iUnion.mp (h s (Finsupp.mem_support_iff.mp h') x).2
  obtain ⟨N,hn⟩ := eventually_subordinate c B (fun _ => isOpen_interior) cover
  let u := ((subdivision (m+1))^[N]) c
  have h' : ChainIn (X ∩ W) c := wider h (fun _ hx => ⟨hx.1,ov hx.2⟩)
  obtain ⟨hu,zu,p,hp,ep⟩ := iterate_representative N c h' z
  have ok (s) (h' : u s ≠ 0) : LocalModel.inside (X ∩ W) D r g (m+1) s ∧
      (letters (g ∘ vertices s)).card ≤ m+1 := by
    obtain ⟨i,hi⟩ := (mem_small B _).mp (hn N le_rfl) s (Finsupp.mem_support_iff.mpr h')
    refine ⟨⟨hu s h',i.1,i.1.property,fun t => ?_⟩,?_⟩
    · have r' := readPatch i (hi t)
      exact ⟨r'.2.1,r'.2.2.1⟩
    · apply le_trans _ i.2.property
      apply Finset.card_le_card
      intro x hx
      obtain ⟨l,rfl⟩ := (mem_letters _ _).mp hx
      exact (readPatch i (hi (_root_.stdSimplex.vertex l))).2.2.2
  obtain ⟨b,hb,eb⟩ := A.fill (g := g) zu (fun s h => (ok s h).1) (fun s h => (ok s h).2)
  change edge (m+1) p = c - u at ep
  exact ⟨p+b,in_sum hp hb,by rw [map_add,ep,eb,sub_add_cancel]⟩

end WordPrism
end

open OMA.S_wp_hodge_conjecture

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R2_H1_R1_H2_R1.H3 := by
  intro n d X hx m U V D u v hd sub J ct S hc sd hs
  obtain ⟨O,op,cov,_,fill⟩ := WordPrism.thin_fill
    (TameCurve.projective_retract hx.1) (u.inter v) hd sub S hc sd hs
  refine ⟨O,op,cov,?_⟩
  intro L closed sees ku kv A B oa ob au bv ov
  exact WordPrism.two_open_glue fill L closed ku kv oa ob au bv ov
