import OMAReductions.R_wp_hodge_conjecture_R1_H2_R1_H2_R1_H1_R1
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Topology.ContinuousMap.Compact

section

/-!
# Banach separation and regularization for the type correction

Reduction of wp-hodge-conjecture.R1.H2.R1.H2.R1.H1.R1.H4 by @William7743.
The statement is by @Hennyrick, R1 by @AnilAlapati and R1.H2.R1 by
@jimmyvosika. The next two reductions are by @William7743.
This is one step in the classical divisor case. It leaves the full
rational Hodge conjecture open.

H1 asks for a local trace of a nonbounding smooth top cycle.
H2 detects a smooth form one degree below the top by wedge testing
against all smooth one-forms, assuming the local trace property.
H3 is an integration by parts formula in the prescribed simplex model.
H4 asks for regularizing operators on continuous two-forms along X.
Their sum R maps the unit ball into a compact set. It represents the
identity modulo smooth corrections on closed inputs, and is idempotent
modulo corrections on the closure of the correction space. The operators
preserve that space separately. Each transpose is represented after
integration by a smooth form of a pure off-diagonal type. The form need
not be closed. There is no annihilator or vanishing-period hypothesis in H4.
The empty family is allowed in complex dimension one.

The proof first constructs the complex subspace I of continuous
two-forms along X correctable by a smooth ambient one-form. It does
not assume I is closed. A functional annihilating I annihilates the
regularization of every exact two-form, component by component. H3 and
H2 therefore make each representing form closed on tangent vectors.
The given periods now kill the regularized input. Hahn-Banach on the
quotient by the closure implies membership of the input in that closure.

The last upgrade to actual membership uses no spectral theorem. Inside
the closure, approximate the image of the unit ball by a half-net in I.
The span N of the net is closed and contained in I. Sum the geometrically
decreasing remainders after removing vectors in N. This gives
  x = y - R y + a,    y in the closure of I,   a in N.
Applying R and using the two correction properties gives x in I.

For classical background on harmonic representatives and the duality
pairing see J.-P. Demailly, Complex Analytic and Differential Geometry,
chapter VI, sections 6 and 7, especially Theorem 7.3.
https://people.math.harvard.edu/~demarco/Math274/Demailly_ComplexAnalyticDiffGeom.pdf
The regularization premise is left as an explicit mathematical task.
No analytic duality or Hodge theorem is imported as an axiom.
-/

end

section

open Set Filter Metric Topology
open scoped BigOperators
noncomputable section
namespace CompactCorrection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem finite_net (I : Submodule ℂ E) (R : E →L[ℂ] E)
    (hc : IsCompact (closure (R '' closedBall 0 1)))
    (hi : ∀ x ∈ I, R x ∈ I) :
    ∃ N : Submodule ℂ E, N ≤ I ∧ IsClosed (N : Set E) ∧
      ∀ x ∈ I.topologicalClosure, ∃ u ∈ N, ‖R x - u‖ ≤ 1 / 2 * ‖x‖ := by
  classical
  have hm : MapsTo R (I : Set E) (I : Set E) := fun x hx => hi x hx
  let K := closure (R '' closedBall 0 1) ∩ (I.topologicalClosure : Set E)
  have hK : IsCompact K := hc.inter_right I.isClosed_topologicalClosure
  let V := fun x : I => ball (x : E) (1/2)
  have hV : K ⊆ ⋃ x, V x := by
    intro y hy
    obtain ⟨x,hx,hd⟩ := Metric.mem_closure_iff.mp
      (show y ∈ closure (I : Set E) from hy.2) (1/2) (by norm_num)
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,hd⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover V (fun _ => isOpen_ball) hV
  let F : Set E := (fun i : I => (i : E)) '' (t : Set I)
  let N := Submodule.span ℂ F
  letI : FiniteDimensional ℂ N :=
    FiniteDimensional.span_of_finite _ (t.finite_toSet.image _)
  have hN : N ≤ I := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, _, rfl⟩
    exact i.property
  refine ⟨N,hN,N.closed_of_finiteDimensional,?_⟩
  intro x hx
  by_cases h0 : x = 0
  · exact ⟨0,N.zero_mem,by simp [h0]⟩
  let c : ℂ := ‖x‖
  have he : c ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)
  have hv : R (c⁻¹ • x) ∈ K := by
    refine ⟨subset_closure ⟨c⁻¹ • x,?_,rfl⟩,
      hm.closure R.continuous (I.topologicalClosure.smul_mem c⁻¹ hx)⟩
    rw [mem_closedBall,dist_zero_right]
    exact (norm_smul_inv_norm (𝕜 := ℂ) h0).le
  obtain ⟨j,hj,hb⟩ := mem_iUnion₂.mp (ht hv)
  have hjN : (j : E) ∈ N := Submodule.subset_span ⟨j,hj,rfl⟩
  refine ⟨c • (j : E), N.smul_mem _ hjN, ?_⟩
  have hd : ‖R (c⁻¹ • x) - (j : E)‖ < 1/2 := by
    rw [← dist_eq_norm]; exact hb
  have hn : ‖c‖ = ‖x‖ := by
    rw [show c = (‖x‖ : ℂ) from rfl,Complex.norm_real,Real.norm_eq_abs,abs_norm]
  calc
    ‖R x - c • (j : E)‖ = ‖c • (R (c⁻¹ • x) - (j : E))‖ := by
      rw [smul_sub,← map_smul,smul_inv_smul₀ he]
    _ = ‖x‖ * ‖R (c⁻¹ • x) - (j : E)‖ := by rw [norm_smul,hn]
    _ ≤ ‖x‖ * (1/2) := mul_le_mul_of_nonneg_left hd.le (norm_nonneg _)
    _ = 1/2 * ‖x‖ := mul_comm _ _

theorem in_closure (I : Submodule ℂ E) {x : E}
    (h : ∀ L : E →L[ℂ] ℂ, (∀ u ∈ I, L u = 0) → L x = 0) :
    x ∈ I.topologicalClosure := by
  let J := I.topologicalClosure
  letI : IsClosed (J : Set E) := I.isClosed_topologicalClosure
  by_contra hn
  have hq : J.mkQL x ≠ 0 := fun e => hn ((Submodule.Quotient.mk_eq_zero J).mp e)
  obtain ⟨g,_,hg⟩ := exists_dual_vector ℂ _ (norm_ne_zero_iff.mpr hq)
  have e := h (g.comp J.mkQL) (by
    intro u hu
    change g (J.mkQL u) = 0
    have eq : J.mkQL u = 0 := (Submodule.Quotient.mk_eq_zero J).mpr
      (I.le_topologicalClosure hu)
    rw [eq,map_zero])
  change g (J.mkQL x) = 0 at e
  rw [hg] at e
  exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hq) e


end CompactCorrection
end

end

section

open Set Filter Metric Topology
open scoped BigOperators
noncomputable section
namespace CompactCorrection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem split (I : Submodule ℂ E) (R : E →L[ℂ] E)
    (hc : IsCompact (closure (R '' closedBall 0 1)))
    (hi : ∀ x ∈ I, R x ∈ I) :
    ∀ x ∈ I.topologicalClosure, ∃ y ∈ I.topologicalClosure, x - (y - R y) ∈ I := by
  classical
  obtain ⟨N,hn,hclosed,hstep⟩ := finite_net I R hc hi
  have hm : MapsTo R (I : Set E) (I : Set E) := fun x hx => hi x hx
  let J := I.topologicalClosure
  have step : ∀ x : J, ∃ y : J, R x - y ∈ N ∧ ‖(y : E)‖ ≤ 1/2 * ‖(x : E)‖ := by
    intro x
    obtain ⟨u,hu,hd⟩ := hstep _ x.property
    have hR : R x ∈ J := hm.closure R.continuous x.property
    refine ⟨⟨R x - u,J.sub_mem hR (I.le_topologicalClosure (hn hu))⟩,?_,hd⟩
    change R x - (R x - u) ∈ N
    simpa using hu
  choose f hf hb using step
  intro x hx
  let r : ℕ → J := fun n => f^[n] ⟨x,hx⟩
  let a : ℕ → E := fun n => (r n : E)
  have hs (n : ℕ) : r (n+1) = f (r n) := Function.iterate_succ_apply' f n _
  have ha : a 0 = x := rfl
  have hsum : Summable a := by
    apply summable_of_ratio_norm_eventually_le (show (1:ℝ)/2 < 1 from one_half_lt_one)
    refine Eventually.of_forall fun n => ?_
    simp only [a,hs]
    exact hb _
  let y := ∑' n, a n
  have hy : Tendsto (fun n => ∑ i ∈ Finset.range n, a i) atTop (𝓝 y) :=
    hsum.hasSum.tendsto_sum_nat
  have hyJ : y ∈ J := by
    refine I.isClosed_topologicalClosure.mem_of_tendsto hy (Eventually.of_forall fun n => ?_)
    exact J.sum_mem fun i _ => (r i).property
  refine ⟨y,hyJ,hn ?_⟩
  have hl := (tendsto_const_nhds (x := x) |>.sub hsum.tendsto_atTop_zero).sub
    (hy.sub ((R.continuous.tendsto y).comp hy))
  rw [sub_zero] at hl
  refine hclosed.mem_of_tendsto hl (Eventually.of_forall fun n => ?_)
  change x - a n - ((∑ i ∈ Finset.range n, a i) - R (∑ i ∈ Finset.range n, a i)) ∈ N
  rw [← ha, ← Finset.sum_range_sub',map_sum,← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  apply N.sum_mem
  intro i _
  rw [sub_sub_sub_cancel_left]
  simp only [a,hs]
  exact hf _

theorem correct (I : Submodule ℂ E) (R : E →L[ℂ] E)
    (hc : IsCompact (closure (R '' closedBall 0 1)))
    (hi : ∀ x ∈ I, R x ∈ I)
    (hs : ∀ x ∈ I.topologicalClosure, R x - R (R x) ∈ I)
    {x : E} (hx : x - R x ∈ I)
    (hd : ∀ L : E →L[ℂ] ℂ, (∀ u ∈ I, L u = 0) → L (R x) = 0) : x ∈ I := by
  have he : x ∈ I.topologicalClosure := by
    refine in_closure I fun L hL => ?_
    have hh := hL _ hx
    rwa [map_sub,hd L hL,sub_zero] at hh
  obtain ⟨y,hy,h⟩ := split I R hc hi _ he
  have hv := hi _ h
  rw [map_sub,map_sub] at hv
  have hu := I.add_mem hv (hs y hy)
  rw [sub_add_cancel] at hu
  simpa only [sub_add_cancel] using I.add_mem hx hu

end CompactCorrection


end

end

section

open OMA.S_wp_hodge_conjecture
open Set Filter Metric Topology
open scoped BigOperators ContDiff
noncomputable section
namespace OMA.R_wp_hodge_conjecture_R1_H2_R1_H2_R1_H1_R1_H4_R1

def H1 : Prop :=
  ∀ (n k : ℕ) (X : Set (HSpace n)), SmoothProj n (k+1) X →
    ∀ z : Chain (2*k+2) (HSpace n), ChainIn X z → IsSmoothChain z → IsCycle z →
    (¬ ∃ b, ChainIn X b ∧ boundary (2*k+2) b = z) →
    ∀ x ∈ X, ∀ U : Set (HSpace n), IsOpen U → x ∈ U →
      ∃ B : AmbientForm (HSpace n) (2*k+2), ContDiff ℝ ∞ B ∧
        (∀ y ∈ X \ U, B y = 0) ∧ period B z ≠ 0

def H2 : Prop :=
  ∀ (n k : ℕ) (X : Set (HSpace n)), SmoothProj n (k+1) X →
    ∀ z : Chain (2*k+2) (HSpace n), ChainIn X z → IsSmoothChain z → IsCycle z →
    (∀ x ∈ X, ∀ U : Set (HSpace n), IsOpen U → x ∈ U →
      ∃ B : AmbientForm (HSpace n) (2*k+2), ContDiff ℝ ∞ B ∧
        (∀ y ∈ X \ U, B y = 0) ∧ period B z ≠ 0) →
    ∀ B : AmbientForm (HSpace n) (2*k+1), ContDiff ℝ ∞ B →
    (∀ A : AmbientForm (HSpace n) 1, ContDiff ℝ ∞ A →
      ∃ F : AmbientForm (HSpace n) (2*k+2),
        (∀ x v, F x v = ∑ i : Fin (2*k+2), (-1:ℤ)^i.val •
          (A x ![v i] * B x (i.removeNth v))) ∧ period F z = 0) →
    ∀ (V : Set (HChartSpace (k+1))) g, HolLiftInto X V g → ∀ u ∈ V,
      let D := fderiv ℝ (fun t => projPt (g t)) u
      ∀ v : Fin (2*k+1) → HChartSpace (k+1), B (projPt (g u)) (fun j => D (v j)) = 0

def H3 : Prop :=
  ∀ (n k : ℕ) (z : Chain (2*k+2) (HSpace n)), IsSmoothChain z → IsCycle z →
    ∀ (A : AmbientForm (HSpace n) 1) (η : AmbientForm (HSpace n) (2*k)),
    ContDiff ℝ ∞ A → ContDiff ℝ ∞ η →
    ∀ G : AmbientForm (HSpace n) (2*k+2),
    (∀ x v, G x v = ∑ i : Fin (2*k+1), ∑ j ≥ i, (-1:ℤ)^(i.val+j.val) •
          (extDeriv A x ![v i.castSucc,v j.succ] * η x (j.removeNth (i.castSucc.removeNth v)))) →
    ∃ F : AmbientForm (HSpace n) (2*k+2),
      (∀ x v, F x v = ∑ i : Fin (2*k+2), (-1:ℤ)^i.val •
          (A x ![v i] * extDeriv η x (i.removeNth v))) ∧ period F z = period G z

def H4 : Prop :=
  ∀ (n k : ℕ) (X : Set (HSpace n)), SmoothProj n (k+1) X →
    ∀ z : Chain (2*k+2) (HSpace n), ChainIn X z → IsSmoothChain z → IsCycle z →
    let W := AmbientForm (HSpace n)
    (∀ x ∈ X, ∀ U : Set (HSpace n), IsOpen U → x ∈ U →
      ∃ B : W (2*k+2), ContDiff ℝ ∞ B ∧
        (∀ y ∈ X \ U, B y = 0) ∧ period B z ≠ 0) →
    ∀ [CompactSpace ↥X],
    let E := C(↥X, HSpace n [⋀^Fin 2]→L[ℝ] ℂ)
    ∀ I : Submodule ℂ E, (∀ w : E, w ∈ I ↔ ∃ A : W 1, ContDiff ℝ ∞ A ∧
        ∀ V g (h : HolLiftInto X V g) u (hu : u ∈ V),
          let f := fun t => projPt (g t)
          let D := fderiv ℝ f u
          let B := w ⟨f u,(h.2.2 u hu).2⟩ - extDeriv A (f u)
          ∀ a : ℂ, ‖a‖ = 1 → ∀ v : Fin 2 → HChartSpace (k+1),
            B (fun i => D (a • v i)) = (a * star a) * B (fun i => D (v i))) →
    ∃ (r : ℕ) (P : Fin r → E →L[ℂ] E),
      let R := ∑ i, P i
      (∃ K : Set E, IsCompact K ∧ ∀ u : E, ‖u‖ ≤ 1 → R u ∈ K) ∧
      (∀ w ∈ I.topologicalClosure, R w - R (R w) ∈ I) ∧
      (∀ θ : W 2, ∀ s : ContDiff ℝ ∞ θ, (∀ x ∈ X, extDeriv θ x = 0) →
        let w : E := ⟨θ ∘ Subtype.val,s.continuous.comp continuous_subtype_val⟩
        w - R w ∈ I) ∧
      ∀ i, (∀ w ∈ I, P i w ∈ I) ∧
        ∀ L : E →L[ℂ] ℂ, ∃ η : W (2*k), ContDiff ℝ ∞ η ∧
        (∃ a b : ℕ, a+b = 2*k ∧ a ≠ b ∧
          ∀ (V : Set (HChartSpace (k+1))) g, HolLiftInto X V g → ∀ u ∈ V,
            let D := fderiv ℝ (fun t => projPt (g t)) u
            ∀ t : ℂ, ‖t‖ = 1 → ∀ v : Fin (2*k) → HChartSpace (k+1),
              η (projPt (g u)) (fun j => D (t • v j)) =
                (t^a * (star t)^b) * η (projPt (g u)) (fun j => D (v j))) ∧
        ∀ θ : W 2, ∀ s : ContDiff ℝ ∞ θ,
        ∃ G : W (2*k+2), (∀ x v, G x v = ∑ i : Fin (2*k+1), ∑ j ≥ i, (-1:ℤ)^(i.val+j.val) •
          (θ x ![v i.castSucc,v j.succ] * η x (j.removeNth (i.castSucc.removeNth v)))) ∧
          period G z = L (P i ⟨θ ∘ Subtype.val,s.continuous.comp continuous_subtype_val⟩)


lemma scaled_deriv {n : ℕ} (A : AmbientForm (HSpace n) 1) (s : ContDiff ℝ ∞ A)
    (x : HSpace n) (c : ℂ) : extDeriv (c • A) x = c • extDeriv A x := by
  simp only [extDeriv, fderiv_const_smul (s.differentiable (by simp) x),
    ContinuousAlternatingMap.alternatizeUncurryFin_smul]

lemma correction_space (n k : ℕ) (X : Set (HSpace n)) [CompactSpace ↥X] :
    let E := C(↥X, HSpace n [⋀^Fin 2]→L[ℝ] ℂ)
    ∃ I : Submodule ℂ E, ∀ w : E, w ∈ I ↔ ∃ A : AmbientForm (HSpace n) 1, ContDiff ℝ ∞ A ∧
        ∀ V g (h : HolLiftInto X V g) u (hu : u ∈ V),
          let f := fun t => projPt (g t)
          let D := fderiv ℝ f u
          let B := w ⟨f u,(h.2.2 u hu).2⟩ - extDeriv A (f u)
          ∀ a : ℂ, ‖a‖ = 1 → ∀ v : Fin 2 → HChartSpace (k+1),
            B (fun i => D (a • v i)) = (a * star a) * B (fun i => D (v i)) := by
  intro E
  let good := fun w : E => ∃ A : AmbientForm (HSpace n) 1, ContDiff ℝ ∞ A ∧
        ∀ V g (h : HolLiftInto X V g) u (hu : u ∈ V),
          let f := fun t => projPt (g t)
          let D := fderiv ℝ f u
          let B := w ⟨f u,(h.2.2 u hu).2⟩ - extDeriv A (f u)
          ∀ a : ℂ, ‖a‖ = 1 → ∀ v : Fin 2 → HChartSpace (k+1),
            B (fun i => D (a • v i)) = (a * star a) * B (fun i => D (v i))
  have hz : good 0 := by
    refine ⟨0,contDiff_const,?_⟩
    intro V g h u hu f D B a ha v
    have hd : extDeriv (0 : AmbientForm (HSpace n) 1) (f u) = 0 := by
      simpa only [zero_smul] using extDeriv_smul (x:=f u) (0:ℝ)
        (0 : AmbientForm (HSpace n) 1)
    have he : B = 0 := by
      change (0 : HSpace n [⋀^Fin 2]→L[ℝ] ℂ) - extDeriv 0 (f u) = 0
      rw [hd,sub_zero]
    simp [he]
  have hadd : ∀ p q : E, good p → good q → good (p+q) := by
    rintro p q ⟨A,sA,hA⟩ ⟨C,sC,hC⟩
    refine ⟨A+C,sA.add sC,?_⟩
    intro V g h u hu f D B a ha v
    let x : ↥X := ⟨f u,(h.2.2 u hu).2⟩
    have he : B = (p x - extDeriv A (f u)) + (q x - extDeriv C (f u)) := by
      change p x + q x - extDeriv (A+C) (f u) = _
      rw [extDeriv_add (sA.differentiable (by simp) _) (sC.differentiable (by simp) _)]
      abel
    rw [he, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.add_apply,
      mul_add]
    exact congrArg₂ (· + ·) (hA V g h u hu a ha v) (hC V g h u hu a ha v)
  have hsmul : ∀ (c : ℂ) (p : E), good p → good (c • p) := by
    rintro c p ⟨A,sA,hA⟩
    refine ⟨c • A,sA.const_smul c,?_⟩
    intro V g h u hu f D B a ha v
    let x : ↥X := ⟨f u,(h.2.2 u hu).2⟩
    have he : B = c • (p x - extDeriv A (f u)) := by
      change c • p x - extDeriv (c • A) (f u) = _
      rw [scaled_deriv A sA,smul_sub]
    rw [he,ContinuousAlternatingMap.smul_apply,ContinuousAlternatingMap.smul_apply,
      smul_eq_mul,smul_eq_mul,mul_left_comm (a * star a) c]
    exact congrArg (c * ·) (hA V g h u hu a ha v)
  exact ⟨{ carrier := {p | good p}
           zero_mem' := hz
           add_mem' := fun {x y} => hadd x y
           smul_mem' := hsmul },fun _ => Iff.rfl⟩

lemma form_unique {n k : ℕ} {θ : AmbientForm (HSpace n) 2}
    {η : AmbientForm (HSpace n) (2*k)} {G F : AmbientForm (HSpace n) (2*k+2)}
    (g : ∀ x v, G x v = ∑ i : Fin (2*k+1), ∑ j ≥ i, (-1:ℤ)^(i.val+j.val) •
          (θ x ![v i.castSucc,v j.succ] * η x (j.removeNth (i.castSucc.removeNth v))))
    (f : ∀ x v, F x v = ∑ i : Fin (2*k+1), ∑ j ≥ i, (-1:ℤ)^(i.val+j.val) •
          (θ x ![v i.castSucc,v j.succ] * η x (j.removeNth (i.castSucc.removeNth v)))) : G = F := by
  funext x
  apply ContinuousAlternatingMap.ext
  intro v
  exact (g x v).trans (f x v).symm

end OMA.R_wp_hodge_conjecture_R1_H2_R1_H2_R1_H1_R1_H4_R1
end


open OMA.S_wp_hodge_conjecture
open Set Filter Metric Topology
open scoped BigOperators ContDiff
noncomputable section
namespace OMA.R_wp_hodge_conjecture_R1_H2_R1_H2_R1_H1_R1_H4_R1

lemma finite_correct {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {r : ℕ} (I : Submodule ℂ E) (P : Fin r → E →L[ℂ] E)
    {x : E} (hi : ∀ i, ∀ w ∈ I, P i w ∈ I) :
    let R := ∑ i, P i
    (∃ K : Set E, IsCompact K ∧ ∀ u : E, ‖u‖ ≤ 1 → R u ∈ K) →
    (∀ w ∈ I.topologicalClosure, R w - R (R w) ∈ I) →
    x - R x ∈ I →
    (∀ i, ∀ L : E →L[ℂ] ℂ, (∀ v ∈ I, L v = 0) → L (P i x) = 0) →
    x ∈ I := by
  intro R hc hs hx he
  obtain ⟨K,hK,hsub⟩ := hc
  have hk : IsCompact (closure (R '' closedBall 0 1)) := by
    apply hK.of_isClosed_subset isClosed_closure
    refine closure_minimal ?_ hK.isClosed
    rintro y ⟨u,hu,rfl⟩
    exact hsub _ (by simpa using hu)
  apply CompactCorrection.correct I R hk _ hs hx
  · intro L hL
    dsimp only [R]
    rw [ContinuousLinearMap.sum_apply,map_sum]
    exact Finset.sum_eq_zero fun i _ => he i L hL
  · intro w hw
    dsimp only [R]
    rw [ContinuousLinearMap.sum_apply]
    exact I.sum_mem fun i _ => hi i w hw

set_option maxHeartbeats 235000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_wp_hodge_conjecture_R1_H2_R1_H2_R1_H1_R1.H4 := by
  intro trace detect ibp smooth n k X hx z xz sz cz nz θ sθ cθ vanish
  have loc := trace n k X hx z xz sz cz nz
  letI : CompactSpace ↥X := isCompact_iff_compactSpace.mp
    (OMA.R_wp_hodge_conjecture_R1_H2_R1_H2_R1.projective_compact hx.1)
  let E := C(↥X, HSpace n [⋀^Fin 2]→L[ℝ] ℂ)
  obtain ⟨I,mem⟩ := correction_space n k X
  obtain ⟨r,P,hc,hs,hom,comp⟩ := smooth n k X hx z xz sz cz loc I mem
  let w : E := ⟨θ ∘ Subtype.val,sθ.continuous.comp continuous_subtype_val⟩
  have goal : w ∈ I := by
    refine finite_correct (E:=E) (x:=w) (r:=r) I P (fun i => (comp i).1) hc hs (hom θ sθ cθ) ?_
    intro i L hL
    obtain ⟨η,sη,⟨a,b,ab,ne,typ⟩,pair⟩ := (comp i).2 L
    have weak (A : AmbientForm (HSpace n) 1) (sA : ContDiff ℝ ∞ A) :
        ∃ F : AmbientForm (HSpace n) (2*k+2),
          (∀ x v, F x v = ∑ i : Fin (2*k+2), (-1:ℤ)^i.val •
          (A x ![v i] * extDeriv η x (i.removeNth v))) ∧ period F z = 0 := by
      have sd := OMA.R_wp_hodge_conjecture_R1_H2_R1_H2_R1_H1_R1.smooth_derivative sA
      let e : E := ⟨extDeriv A ∘ Subtype.val,sd.continuous.comp continuous_subtype_val⟩
      have he : e ∈ I := by
        refine (mem e).mpr ⟨A,sA,?_⟩
        intro V g h u hu f D B t ht v
        have hB : B = 0 := sub_self _
        simp [hB]
      obtain ⟨G,g,p⟩ := pair _ sd
      obtain ⟨F,f,q⟩ := ibp n k z sz cz A η sA sη G g
      exact ⟨F,f,q.trans (p.trans (hL _ ((comp i).1 _ he)))⟩
    have closed := detect n k X hx z xz sz cz loc (extDeriv η)
      (OMA.R_wp_hodge_conjecture_R1_H2_R1_H2_R1_H1_R1.smooth_derivative sη) weak
    have test : OffDiagonalTest X (k+1) k η :=
      ⟨contDiff_infty.mp sη,a,b,ab,ne,fun V g h u hu =>
        ⟨closed V g h u hu, typ V g h u hu⟩⟩
    obtain ⟨G,g,p⟩ := pair θ sθ
    obtain ⟨F,f,q⟩ := vanish η test
    have e := form_unique (θ:=θ) (η:=η) g f
    exact p.symm.trans ((congrArg (fun T => period T z) e).trans q)
  exact (mem w).mp goal

end OMA.R_wp_hodge_conjecture_R1_H2_R1_H2_R1_H1_R1_H4_R1
end

end
