import OMAStatements.S_mo_349838
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Algebra.Ring.Periodic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Algebra.Module.Equiv
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

-- Credit: @Lavi246
noncomputable section

-- Source module ContinuityComponents
section
/-!
# Local formal components of the cyclic-barycenter proof

The cancellation lemma assumes the cyclic weighted tangent identity. Neither
lemma constructs the global correcting reparametrization.
-/

open scoped ContDiff
open Function intervalIntegral

namespace Hist27.BalancedPhase

/-- If the translates cancel pointwise, any common periodic multiplier has
zero weighted integral over a full period. -/
theorem integral_eq_zero_of_translate_sum {M : ℕ} (hM : 0 < M)
    (P : ℝ) (offset : Fin M → ℝ) (g h : ℝ → ℂ)
    (hg : Continuous g) (hh : Continuous h)
    (hfull : Periodic (fun t => g t * h t) P)
    (hshift : ∀ (i : Fin M) (t : ℝ), h (t + offset i) = h t)
    (hcancel : ∀ t : ℝ, ∑ i : Fin M, g (t + offset i) = 0) :
    (∫ t in (0 : ℝ)..P, g t * h t) = 0 := by
  let f : ℝ → ℂ := fun t => g t * h t
  have hshifts (i : Fin M) : (∫ t in (0 : ℝ)..P, f (t + offset i)) =
      ∫ t in (0 : ℝ)..P, f t := by
    rw [integral_comp_add_right]
    simpa [add_comm] using hfull.intervalIntegral_add_eq (offset i) 0
  have hzero (t : ℝ) : (∑ i : Fin M, f (t + offset i)) = 0 := by
    calc
      _ = ∑ i : Fin M, g (t + offset i) * h t := by
        apply Finset.sum_congr rfl
        intro i hi
        simp only [f, hshift i t]
      _ = 0 := by rw [← Finset.sum_mul, hcancel, zero_mul]
  have hInt (i : Fin M) :
      IntervalIntegrable (fun t => f (t + offset i)) MeasureTheory.volume 0 P :=
    ((hg.mul hh).comp (continuous_id.add continuous_const)).intervalIntegrable _ _
  have hsum : (∑ _ : Fin M, (∫ t in (0 : ℝ)..P, f t)) = 0 := by
    calc
      _ = ∑ i : Fin M, (∫ t in (0 : ℝ)..P, f (t + offset i)) := by
        simp only [hshifts]
      _ = (∫ t in (0 : ℝ)..P, ∑ i : Fin M, f (t + offset i)) :=
        (integral_finsetSum (fun i _ => hInt i)).symm
      _ = 0 := by simp only [hzero, integral_zero]
  have hcast : (M : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hM)
  have hmul : (M : ℂ) * (∫ t in (0 : ℝ)..P, f t) = 0 := by
    simpa [nsmul_eq_mul] using hsum
  exact (mul_eq_zero.mp hmul).resolve_left hcast

/-- The pinned inverse theorem retains real analyticity on the product space
for the combined parameter and correction variables. -/
theorem analytic_product_localInverse
    (F : (ℝ × (ℝ × ℝ)) → (ℝ × (ℝ × ℝ))) (a : ℝ × (ℝ × ℝ))
    (I : (ℝ × (ℝ × ℝ)) ≃L[ℝ] (ℝ × (ℝ × ℝ)))
    (hF : ContDiffAt ℝ ω F a) (hI : HasFDerivAt F I.toContinuousLinearMap a) :
    ContDiffAt ℝ ω (hF.localInverse hI (by decide)) (F a) :=
  hF.to_localInverse hI (by decide)


end Hist27.BalancedPhase
end

-- Source module AnalyticPrimitive
section
/-!
# A power-series primitive over the real line

This supplies a local regularity dependency of the cyclic-barycenter construction.
It does not construct a periodic primitive or a correcting reparametrization.
-/


open ContinuousMultilinearMap
open scoped ENNReal

namespace Hist27.BalancedPhase

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Integrating the coefficients preserves a positive radius of convergence. -/
theorem analyticAt_of_analyticAt_derivative (g G : ℝ → F) (a : ℝ)
    (hg : AnalyticAt ℝ g a) (hG : ∀ x, HasDerivAt G (g x) x) :
    AnalyticAt ℝ G a := by
  obtain ⟨p, R, hp⟩ := hg
  obtain ⟨r, hr, hrR⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
  let q : FormalMultilinearSeries ℝ ℝ F
    | 0 => ContinuousMultilinearMap.mkPiRing ℝ (Fin 0) (G a)
    | n + 1 => ContinuousMultilinearMap.mkPiRing ℝ (Fin (n + 1)) (((n : ℝ) + 1)⁻¹ • p.coeff n)
  have hcoeffNorm (n : ℕ) : ‖q (n + 1)‖ ≤ ‖p n‖ := by
    have hbound : ‖p.coeff n‖ ≤ ‖p n‖ := by
      change ‖p n (fun _ => 1)‖ ≤ ‖p n‖
      simpa only [norm_one, Finset.prod_const_one, mul_one] using
        (p n).le_opNorm (fun _ : Fin n => (1 : ℝ))
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hone : (1 : ℝ) ≤ (n : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg n)
    simp only [q, norm_mkPiRing, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hpos)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hone)).trans hbound
  have hrad : (r : ℝ≥0∞) ≤ q.radius := by
    apply q.le_radius_of_summable_norm
    apply (summable_nat_add_iff 1).mp
    have hs := (p.summable_norm_mul_pow (hrR.trans_le hp.r_le)).mul_right (r : ℝ)
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hs
    rw [pow_succ]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (hcoeffNorm n)
      (mul_nonneg (pow_nonneg r.coe_nonneg n) r.coe_nonneg)
  let Q : ℝ → F := fun x => q.sum (x - a)
  have hQ : HasFPowerSeriesOnBall Q q a r := by
    refine ⟨hrad, hr, ?_⟩
    intro y hy
    have hqsum := q.hasSum (Metric.eball_subset_eball hrad hy)
    simpa [Q] using hqsum
  let ev : (ℝ →L[ℝ] F) →L[ℝ] F := ContinuousLinearMap.apply ℝ F 1
  have hseries : ev.compFormalMultilinearSeries q.derivSeries = p := by
    funext n
    rw [← mkPiRing_apply_one_eq_self ((ev.compFormalMultilinearSeries q.derivSeries) n),
      ← mkPiRing_apply_one_eq_self (p n)]
    congr 1
    change q.derivSeries.coeff n 1 = p.coeff n
    rw [FormalMultilinearSeries.derivSeries_coeff_one]
    have hqcoeff : q.coeff (n + 1) = ((n : ℝ) + 1)⁻¹ • p.coeff n := by
      change (ContinuousMultilinearMap.mkPiRing ℝ (Fin (n + 1)) _) (fun _ => 1) = _
      rw [mkPiRing_apply, Finset.prod_const_one, one_smul]
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    rw [hqcoeff, ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_add, Nat.cast_one,
      smul_smul, mul_inv_cancel₀ hn, one_smul]
  have hD : HasFPowerSeriesOnBall (deriv Q) p a r := by
    have h := ev.comp_hasFPowerSeriesOnBall hQ.fderiv
    rw [hseries] at h
    exact h
  have hd : Set.EqOn (deriv Q) (deriv G) (Metric.eball a r) := by
    intro x hx
    rw [(hG x).deriv]
    have hy : x - a ∈ Metric.eball (0 : ℝ) r := by
      simpa [Metric.eball_coe, Metric.mem_ball, Real.dist_eq] using hx
    have h1 := hD.sum hy
    have h2 := (hp.mono hr hrR.le).sum hy
    rw [show a + (x - a) = x by ring] at h1 h2
    exact h1.trans h2.symm
  have hcenter : Q a = G a := by
    simpa [q, mkPiRing_apply] using (hQ.coeff_zero fun _ => (1 : ℝ)).symm
  have heq : Set.EqOn Q G (Metric.eball a r) :=
    Metric.isOpen_eball.eqOn_of_deriv_eq
      (by rw [Metric.eball_coe]; exact (convex_ball _ _).isPreconnected)
      hQ.differentiableOn (fun x hx => (hG x).differentiableAt.differentiableWithinAt)
      hd (Metric.mem_eball_self hr) hcenter
  exact (hQ.congr heq).analyticAt


end Hist27.BalancedPhase
end

-- Source module PeriodicRiemann
section
/-!
# Uniform control of translated periodic Riemann sums

The estimate uses a Lipschitz bound and holds for every starting point.
-/

open Function intervalIntegral

namespace Hist27.BalancedPhase

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem periodic_riemann_error (f : ℝ → F) (P K t : ℝ) (M : ℕ)
    (hM : 0 < M) (hP : 0 ≤ P) (hK : 0 ≤ K)
    (hc : Continuous f) (hp : Periodic f P)
    (hlip : ∀ x y, ‖f x - f y‖ ≤ K * |x - y|) :
    ‖(∫ x in (0 : ℝ)..P, f x) -
        (P / M) • ∑ j ∈ Finset.range M, f (t + (j : ℝ) * (P / M))‖
      ≤ K * P * (P / M) := by
  let δ : ℝ := P / M
  let a : ℕ → ℝ := fun j => t + (j : ℝ) * δ
  have hδ : 0 ≤ δ := div_nonneg hP (Nat.cast_nonneg M)
  have hMc : (M : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hM)
  have hMδ : (M : ℝ) * δ = P := by
    dsimp [δ]
    field_simp
  have ha0 : a 0 = t := by simp [a]
  have haM : a M = t + P := by simp [a, hMδ]
  have hwidth (j : ℕ) : a (j + 1) - a j = δ := by
    simp only [a, Nat.cast_add, Nat.cast_one]
    ring
  have hmono (j : ℕ) : a j ≤ a (j + 1) := by linarith [hwidth j]
  have hterm (j : ℕ) :
      ‖(∫ x in a j..a (j + 1), f x) - δ • f (a j)‖ ≤ K * δ * δ := by
    rw [← hwidth j, ← integral_const, ← integral_sub
      (hc.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _), hwidth j]
    have h := norm_integral_le_of_norm_le_const
      (a := a j) (b := a (j + 1)) (f := fun x => f x - f (a j)) (C := K * δ)
    rw [hwidth j, abs_of_nonneg hδ] at h
    apply h
    intro x hx
    have hx' : x ∈ Set.Ioc (a j) (a (j + 1)) := by
      simpa [Set.uIoc_of_le (hmono j)] using hx
    have hdiff : |x - a j| ≤ δ := by
      rw [abs_of_nonneg (sub_nonneg.mpr hx'.1.le)]
      linarith [hx'.2, hwidth j]
    exact (hlip x (a j)).trans (mul_le_mul_of_nonneg_left hdiff hK)
  have hsum :
      (∑ j ∈ Finset.range M, ∫ x in a j..a (j + 1), f x) =
        ∫ x in (0 : ℝ)..P, f x := by
    rw [sum_integral_adjacent_intervals (fun j _ => hc.intervalIntegrable (a j) (a (j + 1))),
      ha0, haM]
    simpa using hp.intervalIntegral_add_eq t 0
  change ‖(∫ x in (0 : ℝ)..P, f x) - δ • ∑ j ∈ Finset.range M, f (a j)‖ ≤ K * P * δ
  rw [← hsum, Finset.smul_sum, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j ∈ Finset.range M,
        ‖(∫ x in a j..a (j + 1), f x) - δ • f (a j)‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.range M, K * δ * δ := Finset.sum_le_sum fun j _ => hterm j
    _ = K * P * δ := by
      simp only [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ, smul_eq_mul]
      calc
        (M : ℝ) * (K * δ * δ) = K * ((M : ℝ) * δ) * δ := by ring
        _ = _ := by rw [hMδ]


end Hist27.BalancedPhase
end

-- Source module ClosedBallCorrection
section
/-!
# Uniform correction inside one ball

An invertible linear preconditioner turns a near-identity correction into a
contraction. This lemma isolates the existence, uniqueness and displacement
bound used by the cyclic-barycenter proof.
-/

open Metric
open scoped NNReal

namespace Hist27.BalancedPhase

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem closedBall_correction
    (B : F → F) (A : F ≃L[ℝ] F) (c : F) (r : ℝ) (hr : 0 ≤ r)
    (hzero : ‖A (B 0 - c)‖ ≤ r / 2)
    (hsmall : ∀ u v : F, ‖u‖ ≤ r → ‖v‖ ≤ r →
      dist (u - A (B u - c)) (v - A (B v - c)) ≤ (1 / 2 : ℝ) * dist u v) :
    ∃! u : F, ‖u‖ ≤ r ∧ B u = c ∧ ‖u‖ ≤ 2 * ‖A (B 0 - c)‖ := by
  let S := closedBall (0 : F) r
  let step : F → F := fun x => x - A (B x - c)
  have hs0 : (0 : F) ∈ S := by simp [S, hr]
  have hnormOfMem {v : F} (hv : v ∈ S) : ‖v‖ ≤ r := by
    change dist v 0 ≤ r at hv
    rwa [dist_zero_right] at hv
  have hstep0 : dist (step 0) 0 = ‖A (B 0 - c)‖ := by
    change dist ((0 : F) - A (B 0 - c)) 0 = _
    rw [dist_zero_right, zero_sub, norm_neg]
  have hmap : Set.MapsTo step S S := by
    intro x hx
    have hnorm : ‖x‖ ≤ r := hnormOfMem hx
    have hh := hsmall x 0 hnorm (by simpa using hr)
    change dist (step x) (step 0) ≤ (1 / 2 : ℝ) * dist x 0 at hh
    change dist (step x) 0 ≤ r
    calc
      _ ≤ dist (step x) (step 0) + dist (step 0) 0 := dist_triangle _ _ _
      _ ≤ r := by
        rw [hstep0]
        rw [dist_zero_right] at hh
        linarith
  let T : S → S := fun x => ⟨step x, hmap x.2⟩
  have hT : ContractingWith ((1 / 2 : ℝ≥0)) T := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    exact_mod_cast (hsmall (x : F) (y : F) (hnormOfMem x.2) (hnormOfMem y.2))
  let _ : IsClosed S := isClosed_closedBall
  let z : S := ⟨0, hs0⟩
  let _ : Nonempty S := ⟨z⟩
  let x : S := ContractingWith.fixedPoint T hT
  have hx : T x = x := hT.fixedPoint_isFixedPt
  have hx0 : B (x : F) = c := by
    have h : step (x : F) = (x : F) := congrArg Subtype.val hx
    have hh : A (B (x : F) - c) = 0 := sub_eq_self.mp h
    exact sub_eq_zero.mp (A.injective (by simpa using hh))
  have hxbound : ‖(x : F)‖ ≤ 2 * ‖A (B 0 - c)‖ := by
    have hb := hT.dist_fixedPoint_le z
    change dist (0 : F) (x : F) ≤ dist (0 : F) (step 0) / (1 - ((1 / 2 : ℝ≥0) : ℝ)) at hb
    rw [dist_comm (0 : F) (step 0), hstep0, dist_comm (0 : F) (x : F), dist_zero_right] at hb
    norm_num at hb ⊢
    linarith
  refine ⟨x, ⟨hnormOfMem x.2, hx0, hxbound⟩, ?_⟩
  intro y hy
  let w : S := ⟨y, by simpa [S] using hy.1⟩
  have hw : Function.IsFixedPt T w := by
    apply Subtype.ext
    change y - A (B y - c) = y
    rw [hy.2.1, sub_self, map_zero, sub_zero]
  exact congrArg Subtype.val (hT.fixedPoint_unique hw)


end Hist27.BalancedPhase
end

-- Source module ReparametrizationWitness
section
/-!
# Witness from a cyclic tangent cancellation

This turns a correcting periodic reparametrization into the required cosine
witness. Existence of the correcting reparametrization is a separate step.
-/

open Function intervalIntegral
open scoped ContDiff

namespace Hist27.BalancedPhase

theorem cancel_of_constant_barycenter {M : ℕ} (offset : Fin M → ℝ)
    (e D : ℝ → ℝ) (Γ g : ℝ → ℂ) (b : ℂ)
    (he : ∀ x, HasDerivAt e (D x) x)
    (hg : ∀ x, HasDerivAt Γ (g x) x)
    (hsum : ∀ t, ∑ j : Fin M, Γ (e (t + offset j)) = b) (t : ℝ) :
    ∑ j : Fin M, D (t + offset j) • g (e (t + offset j)) = 0 := by
  have hterm (j : Fin M) : HasDerivAt (fun s => Γ (e (s + offset j)))
      (D (t + offset j) • g (e (t + offset j))) t := by
    have hd : HasDerivAt (fun s => e (s + offset j)) (D (t + offset j)) t := by
      simpa [Function.comp_def] using (he (t + offset j)).comp t
        ((hasDerivAt_id t).add_const (offset j))
    exact (hg (e (t + offset j))).scomp t hd
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => hterm j)
  have heq : (fun s => ∑ j : Fin M, Γ (e (s + offset j))) = fun _ => b := funext hsum
  rw [heq] at h
  exact h.unique (hasDerivAt_const t b)

theorem contDiff_equiv_symm {n : ℕ∞ω} (hn : n ≠ 0) (e : ℝ ≃ ℝ)
    (hc : ContDiff ℝ n e)
    (hd : ∀ x, ∃ c : ℝ ≃L[ℝ] ℝ, HasFDerivAt e c.toContinuousLinearMap x) :
    ContDiff ℝ n e.symm := by
  rw [contDiff_iff_contDiffAt]
  intro y
  let x := e.symm y
  have hxy : e x = y := e.apply_symm_apply y
  rcases hd x with ⟨c, h⟩
  have hcd : ContDiffAt ℝ n e x := hc.contDiffAt
  let p := hcd.toOpenPartialHomeomorph e h hn
  have hp : y ∈ p.target := hxy ▸ hcd.image_mem_toOpenPartialHomeomorph_target h hn
  have hlocal : ContDiffAt ℝ n p.symm y := hxy ▸ hcd.to_localInverse h hn
  apply hlocal.congr_of_eventuallyEq
  filter_upwards [p.open_target.mem_nhds hp] with v hv
  apply e.injective
  exact (e.apply_symm_apply v).trans (p.right_inv hv).symm

theorem weighted_witness_of_cyclic_reparametrization {n : ℕ∞ω}
    (P : ℝ) (M : ℕ) (hP : 0 < P) (hM : 0 < M)
    (e : ℝ ≃ ℝ) (D : ℝ → ℝ) (g : ℝ → ℂ)
    (hInv : ContDiff ℝ n e.symm) (hD : Continuous D) (hg : Continuous g)
    (heD : ∀ x, HasDerivAt e (D x) x)
    (hplus : ∀ x, e (x + P) = e x + P)
    (hDper : Periodic D P) (hgper : Periodic g P)
    (hcancel : ∀ t : ℝ, ∑ j : Fin M,
      D (t + (j : ℕ) * (P / M)) • g (e (t + (j : ℕ) * (P / M))) = 0) :
    ∃ f : ℝ → ℝ, ContDiff ℝ n f ∧ Periodic f P ∧
      (∃ x y, f x ≠ f y) ∧ ∀ Φ : ℝ → ℂ, Continuous Φ →
        (∫ x in (0 : ℝ)..P, g x * Φ (f x)) = 0 := by
  have hMc : (M : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hM)
  let c : ℝ := 2 * Real.pi * (M : ℝ) / P
  let ψ : ℝ → ℝ := fun t => Real.cos (c * t)
  let f : ℝ → ℝ := ψ ∘ e.symm
  have hc0 : c ≠ 0 := by dsimp [c]; positivity
  have hcoef (k : ℕ) : c * ((k : ℝ) * (P / M)) = (k : ℝ) * (2 * Real.pi) := by
    dsimp [c]
    field_simp
  have hψ (k : ℕ) (t : ℝ) : ψ (t + (k : ℝ) * (P / M)) = ψ t := by
    simp only [ψ, mul_add, hcoef]
    exact Real.cos_add_nat_mul_two_pi _ _
  have hψP : Periodic ψ P := by
    intro t
    have hm : (M : ℝ) * (P / M) = P := by field_simp
    simpa only [hm] using hψ M t
  have hInvP (x : ℝ) : e.symm (x + P) = e.symm x + P := by
    apply e.injective
    rw [e.apply_symm_apply, hplus, e.apply_symm_apply]
  have hfP : Periodic f P := fun x => by
    simpa only [f, Function.comp_apply, hInvP] using hψP (e.symm x)
  refine ⟨f, Real.contDiff_cos.comp (contDiff_const.mul hInv), hfP, ?_, ?_⟩
  · refine ⟨e 0, e (Real.pi / c), ?_⟩
    have hπ : c * (Real.pi / c) = Real.pi := by field_simp
    norm_num [f, ψ, hπ, Real.cos_pi]
  · intro Φ hΦ
    let U : ℝ → ℂ := fun x => g x * Φ (f x)
    let w : ℝ → ℂ := fun t => D t • g (e t)
    let W : ℝ → ℂ := fun t => Φ (ψ t)
    have hfcont : Continuous f := (Real.continuous_cos.comp
      (continuous_const.mul hInv.continuous))
    have hU : Continuous U := hg.mul (hΦ.comp hfcont)
    have hUP : Periodic U P := fun x => by simp only [U, hgper x, hfP x]
    have hecont : Continuous e :=
      continuous_iff_continuousAt.mpr fun x => (heD x).continuousAt
    have hw : Continuous w := hD.smul (hg.comp hecont)
    have hW : Continuous W := hΦ.comp (Real.continuous_cos.comp (continuous_const.mul continuous_id))
    have hfull : Periodic (fun t => w t * W t) P := fun t => by
      simp only [w, W, hDper t, hplus t, hgper (e t), hψP t]
    have hWshift (i : Fin M) (t : ℝ) :
        W (t + (i : ℕ) * (P / M)) = W t := congrArg Φ (hψ i t)
    have hz := integral_eq_zero_of_translate_sum hM P
      (fun i : Fin M => (i : ℕ) * (P / M)) w W hw hW hfull hWshift hcancel
    change (∫ x in (0 : ℝ)..P, U x) = 0
    calc
      _ = ∫ x in e 0..e P, U x := by
        rw [show e P = e 0 + P by simpa using hplus 0]
        simpa using hUP.intervalIntegral_add_eq 0 (e 0)
      _ = ∫ t in (0 : ℝ)..P, D t • (U ∘ e) t :=
        (integral_deriv_smul_comp (fun x _ => heD x) hD.continuousOn hU).symm
      _ = ∫ t in (0 : ℝ)..P, w t * W t := by
        apply integral_congr
        intro t _
        simp [U, f, w, W, mul_assoc]
      _ = 0 := hz


end Hist27.BalancedPhase
end

-- Source module ImplicitCorrection
section
/-!
# Regularity of a uniquely selected correction

The local inverse of the augmented barycenter map agrees with the global
selection by uniqueness inside the ball.
-/

open scoped ContDiff Topology

namespace Hist27.BalancedPhase

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem contDiff_of_unique_corrections {n : ℕ∞ω} (hn : n ≠ 0)
    (B : ℝ × F → F) (c : F) (r : ℝ) (u : ℝ → F)
    (hu : ∀ t, ‖u t‖ < r ∧ B (t, u t) = c)
    (hu_unique : ∀ t v, ‖v‖ ≤ r → B (t, v) = c → v = u t)
    (hB : ContDiff ℝ n B)
    (hder : ∀ t, ∃ I : (ℝ × F) ≃L[ℝ] (ℝ × F),
      HasFDerivAt (fun p => (p.1, B p)) I.toContinuousLinearMap (t, u t)) :
    ContDiff ℝ n u := by
  let H : ℝ × F → ℝ × F := fun p => (p.1, B p)
  have hH : ContDiff ℝ n H := contDiff_fst.prodMk hB
  let k : ℝ → ℝ × F := fun t => (t, c)
  have hk : ContDiff ℝ n k := contDiff_id.prodMk contDiff_const
  rw [contDiff_iff_contDiffAt]
  intro t
  rcases hder t with ⟨I, hI⟩
  have hHt : ContDiffAt ℝ n H (t, u t) := hH.contDiffAt
  let e := hHt.toOpenPartialHomeomorph H hI hn
  have hval : H (t, u t) = k t := Prod.ext rfl (hu t).2
  have hkT : k t ∈ e.target := hval ▸ hHt.image_mem_toOpenPartialHomeomorph_target hI hn
  have hinv : ContDiffAt ℝ n e.symm (k t) := hval ▸ hHt.to_localInverse hI hn
  let v : ℝ → F := fun s => (e.symm (k s)).2
  have hv : ContDiffAt ℝ n v t := (hinv.comp t hk.contDiffAt).snd
  have hv0 : v t = u t := by
    have hx : e.symm (H (t, u t)) = (t, u t) := hHt.localInverse_apply_image hI hn
    rw [hval] at hx
    exact congrArg Prod.snd hx
  have near_target : ∀ᶠ s in 𝓝 t, k s ∈ e.target :=
    hk.continuous.continuousAt.tendsto (e.open_target.mem_nhds hkT)
  have hvlt : ‖v t‖ < r := by rw [hv0]; exact (hu t).1
  have near_ball : ∀ᶠ s in 𝓝 t, ‖v s‖ < r :=
    hv.continuousAt.norm <| Iio_mem_nhds hvlt
  apply hv.congr_of_eventuallyEq
  filter_upwards [near_target, near_ball] with s hs hs'
  have hpair : H (e.symm (k s)) = k s := e.right_inv hs
  have hxy : (s, v s) = e.symm (k s) :=
    Prod.ext (congrArg Prod.fst hpair).symm rfl
  have hBs : B (s, v s) = c := by
    rw [hxy]
    exact congrArg Prod.snd hpair
  exact (hu_unique s (v s) hs'.le hBs).symm


end Hist27.BalancedPhase
end

-- Source module GramInvertibility
section
/-!
# Invertibility of the integrated rank-one operator

The geometric spanning condition is the only hypothesis about the tangent curve.
-/

open InnerProductSpace intervalIntegral

namespace Hist27.BalancedPhase

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [FiniteDimensional ℝ F]

theorem exists_integrated_gram_equiv (g : ℝ → F) (P : ℝ) (hP : 0 < P)
    (hg : Continuous g)
    (hspan : ∀ u : F, u ≠ 0 → ∃ t ∈ Set.Icc (0 : ℝ) P, inner ℝ (g t) u ≠ 0) :
    ∃ e : F ≃L[ℝ] F, e.toContinuousLinearMap =
      ∫ t in (0 : ℝ)..P, rankOne ℝ (g t) (g t) := by
  let k : ℝ → F →L[ℝ] F := fun t => rankOne ℝ (g t) (g t)
  let A := ∫ t in (0 : ℝ)..P, k t
  have hk : Continuous k := ((rankOne ℝ : F →L[ℝ] F →L[ℝ] F →L[ℝ] F).continuous.comp hg).clm_apply hg
  have hpos (u : F) (hu : u ≠ 0) : 0 < inner ℝ u (A u) := by
    have hAu : A u = ∫ t in (0 : ℝ)..P, k t u :=
      ContinuousLinearMap.intervalIntegral_apply (hk.intervalIntegrable _ _) u
    have hcont : Continuous (fun t => k t u) := hk.clm_apply continuous_const
    have hEq : inner ℝ u (A u) = ∫ t in (0 : ℝ)..P, (inner ℝ (g t) u)^2 := by
      rw [hAu]
      change innerSL ℝ u (∫ t in (0 : ℝ)..P, k t u) = _
      rw [← (innerSL ℝ u).intervalIntegral_comp_comm (hcont.intervalIntegrable _ _)]
      apply integral_congr
      intro t _
      change inner ℝ u (k t u) = (inner ℝ (g t) u)^2
      simp only [k, rankOne_apply, real_inner_smul_right, real_inner_comm u (g t), pow_two]
    rw [hEq]
    refine integral_pos hP ((hg.inner continuous_const).pow 2).continuousOn
      (fun _ _ => sq_nonneg _) ?_
    obtain ⟨t, ht, htz⟩ := hspan u hu
    exact ⟨t, ht, sq_pos_of_ne_zero htz⟩
  have hinj : Function.Injective A := by
    intro x y hxy
    by_contra hne
    have Hz : A (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    simpa [Hz] using hpos (x - y) (sub_ne_zero.mpr hne)
  refine ⟨(LinearEquiv.ofInjectiveEndo A.toLinearMap hinj).toContinuousLinearEquiv, ?_⟩
  ext u
  rfl


end Hist27.BalancedPhase
end

-- Source module BarycenterDerivative
section
/-!
# The barycenter derivative and its perturbation

The derivative in the correcting vector is an average of rank-one operators.
Its departure from the unshifted Gram average is controlled by the same
Lipschitz constant as the tangent curve.
-/

open InnerProductSpace ContinuousLinearMap

namespace Hist27.BalancedPhase

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

noncomputable def sampleBarycenter {M : ℕ} (Γ g : ℝ → F) (x : Fin M → ℝ) (u : F) : F :=
  ((M : ℝ)⁻¹) • ∑ i : Fin M, Γ (x i + inner ℝ (g (x i)) u)

noncomputable def sampleBarycenterDerivative {M : ℕ} (g : ℝ → F) (x : Fin M → ℝ) (u : F) :
    F →L[ℝ] F :=
  ((M : ℝ)⁻¹) • ∑ i : Fin M,
    rankOne ℝ (g (x i + inner ℝ (g (x i)) u)) (g (x i))

theorem hasFDerivAt_sampleBarycenter {M : ℕ} (Γ g : ℝ → F) (x : Fin M → ℝ) (u : F)
    (hΓ : ∀ t, HasDerivAt Γ (g t) t) :
    HasFDerivAt (sampleBarycenter Γ g x) (sampleBarycenterDerivative g x u) u := by
  have hterm (i : Fin M) :
      HasFDerivAt (fun v => Γ (x i + inner ℝ (g (x i)) v))
        (rankOne ℝ (g (x i + inner ℝ (g (x i)) u)) (g (x i))) u := by
    have hx : HasFDerivAt (fun v => x i + inner ℝ (g (x i)) v)
        (innerSL ℝ (g (x i))) u := (innerSL ℝ (g (x i))).hasFDerivAt.const_add (x i)
    exact (hΓ (x i + inner ℝ (g (x i)) u)).hasFDerivAt.comp u hx
  exact (HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ => hterm i)).const_smul ((M : ℝ)⁻¹)

theorem norm_sampleBarycenterDerivative_sub {M : ℕ} (hM : 0 < M)
    (g : ℝ → F) (x : Fin M → ℝ) (u : F) (K : ℝ) (hK : 0 ≤ K)
    (hg : ∀ t, ‖g t‖ = 1)
    (hlip : ∀ t s, ‖g t - g s‖ ≤ K * |t - s|) :
    ‖sampleBarycenterDerivative g x u - sampleBarycenterDerivative g x 0‖ ≤ K * ‖u‖ := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hterm (i : Fin M) :
      ‖rankOne ℝ (g (x i + inner ℝ (g (x i)) u)) (g (x i)) -
        rankOne ℝ (g (x i)) (g (x i))‖ ≤ K * ‖u‖ := by
    let β := inner ℝ (g (x i)) u
    let a := g (x i + β)
    let b := g (x i)
    have hsub : rankOne ℝ a b - rankOne ℝ b b = rankOne ℝ (a - b) b := by
      ext v
      simp
    change ‖rankOne ℝ a b - rankOne ℝ b b‖ ≤ K * ‖u‖
    rw [hsub, norm_rankOne, show ‖b‖ = 1 from hg _, mul_one]
    have hβ : |β| ≤ ‖u‖ := by
      simpa [β, hg] using abs_real_inner_le_norm (g (x i)) u
    have hab : ‖a - b‖ ≤ K * |β| := by simpa [a, b] using hlip (x i + β) (x i)
    exact hab.trans (mul_le_mul_of_nonneg_left hβ hK)
  simp only [sampleBarycenterDerivative, inner_zero_right, add_zero, ← smul_sub,
    ← Finset.sum_sub_distrib, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hM')]
  calc
    _ ≤ (M : ℝ)⁻¹ * ∑ i : Fin M,
        ‖rankOne ℝ (g (x i + inner ℝ (g (x i)) u)) (g (x i)) -
          rankOne ℝ (g (x i)) (g (x i))‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hM'.le)
    _ ≤ (M : ℝ)⁻¹ * ∑ _i : Fin M, K * ‖u‖ :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hterm i) (inv_nonneg.mpr hM'.le)
    _ = K * ‖u‖ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_eq_mul]
      rw [← mul_assoc, inv_mul_cancel₀ hM'.ne', one_mul]


end Hist27.BalancedPhase
end

-- Source module PeriodicPrimitive
section
/-!
# A smooth or analytic periodic primitive

The zero integral over one period is exactly the compatibility condition.
-/

open Function intervalIntegral
open scoped ContDiff

namespace Hist27.BalancedPhase

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem exists_periodic_primitive {n : ℕ∞ω} (hn : n = ∞ ∨ n = ω)
    (g : ℝ → F) (P : ℝ) (hg : ContDiff ℝ n g) (hp : Periodic g P)
    (hz : (∫ t in (0 : ℝ)..P, g t) = 0) :
    ∃ Γ : ℝ → F, ContDiff ℝ n Γ ∧ Periodic Γ P ∧ ∀ t, HasDerivAt Γ (g t) t := by
  let Γ : ℝ → F := fun t => ∫ x in (0 : ℝ)..t, g x
  have hder (t : ℝ) : HasDerivAt Γ (g t) t :=
    (hg.continuous.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hΓper : Periodic Γ P := by
    intro t
    simpa [Γ, hz] using hp.intervalIntegral_add_eq_add
      0 t (fun a b => hg.continuous.intervalIntegrable a b)
  have hΓreg : ContDiff ℝ n Γ := by
    rcases hn with rfl | rfl
    · rw [contDiff_infty_iff_deriv]
      exact ⟨fun t => (hder t).differentiableAt, (funext fun t => (hder t).deriv).symm ▸ hg⟩
    · rw [contDiff_iff_contDiffAt]
      intro t
      exact (analyticAt_of_analyticAt_derivative g Γ t hg.contDiffAt.analyticAt hder).contDiffAt
  exact ⟨Γ, hΓreg, hΓper, hder⟩

omit [NormedSpace ℝ F] [CompleteSpace F] in
theorem sum_range_translates_periodic (g : ℝ → F) (P : ℝ) (M : ℕ) (hM : M ≠ 0)
    (h : Periodic g P) :
    Periodic (fun t => ∑ j ∈ Finset.range M, g (t + (j : ℝ) * (P / M))) (P / M) := by
  intro t
  let δ := P / (M : ℝ)
  let a : ℕ → F := fun j => g (t + (j : ℝ) * δ)
  have hMc : (M : ℝ) ≠ 0 := by exact_mod_cast hM
  have hm : (M : ℝ) * δ = P := by dsimp [δ]; field_simp
  have he : a M = a 0 := by simpa [a, hm] using h t
  have ht :
      (∑ j ∈ Finset.range M, a (j + 1)) + a 0 =
        (∑ j ∈ Finset.range M, a j) + a M := by
    rw [← Finset.sum_range_succ' a M, ← Finset.sum_range_succ a M]
  rw [he] at ht
  calc
    _ = ∑ j ∈ Finset.range M, a (j + 1) := by
      apply Finset.sum_congr rfl
      intro j _
      congr 1
      simp only [δ, Nat.cast_add, Nat.cast_one]
      ring
    _ = _ := add_right_cancel ht


end Hist27.BalancedPhase
end

-- Source module CorrectedPhase
section
/-!
# Verification of a corrected phase

An increasing real lift with bounded displacement is a global equivalence.
A constant cyclic barycenter supplies the tangent cancellation required by
the weighted-cosine construction.
-/

open Function intervalIntegral
open scoped ContDiff

namespace Hist27.BalancedPhase

theorem witness_of_constant_barycenter {n : ℕ∞ω} (hn : n ≠ 0)
    (P : ℝ) (M : ℕ) (hP : 0 < P) (hM : 0 < M) (R : ℝ) (hR : 0 ≤ R)
    (σ D : ℝ → ℝ) (Γ g : ℝ → ℂ) (b : ℂ)
    (hσ : ContDiff ℝ n σ) (hD : Continuous D) (hσD : ∀ t, HasDerivAt σ (D t) t)
    (hpos : ∀ t, 0 < D t) (hbound : ∀ t, |σ t - t| ≤ R)
    (hplus : ∀ t, σ (t + P) = σ t + P)
    (hg : Continuous g) (hgper : Periodic g P) (hΓ : ∀ t, HasDerivAt Γ (g t) t)
    (hbar : ∀ t, ∑ j : Fin M, Γ (σ (t + (j : ℕ) * (P / M))) = b) :
    ∃ f : ℝ → ℝ, ContDiff ℝ n f ∧ Periodic f P ∧
      (∃ x y, f x ≠ f y) ∧ ∀ Φ : ℝ → ℂ, Continuous Φ →
        (∫ x in (0 : ℝ)..P, g x * Φ (f x)) = 0 := by
  have hinj : Injective σ := (strictMono_of_deriv_pos fun t =>
    (hσD t).deriv.symm ▸ hpos t).injective
  have hsurj : Surjective σ := by
    intro y
    let a := y - R - 1
    let b := y + R + 1
    have hab : a ≤ b := by dsimp only [a, b]; linarith
    have ha : σ a ≤ y := by
      have h := (abs_le.mp (hbound a)).2
      dsimp only [a] at h
      linarith
    have hb : y ≤ σ b := by
      have h := (abs_le.mp (hbound b)).1
      dsimp only [b] at h
      linarith
    obtain ⟨x, _, hxy⟩ :=
      intermediate_value_Icc hab hσ.continuous.continuousOn ⟨ha, hb⟩
    exact ⟨x, hxy⟩
  let e := Equiv.ofBijective σ ⟨hinj, hsurj⟩
  have hreg : ContDiff ℝ n e.symm := by
    apply contDiff_equiv_symm hn e hσ
    intro t
    let A := ContinuousLinearMap.toSpanSingleton ℝ (D t)
    have ha : Injective A := by
      intro x y he
      change x * D t = y * D t at he
      exact (mul_right_cancel₀ (hpos t).ne') he
    let I := (LinearEquiv.ofInjectiveEndo A.toLinearMap ha).toContinuousLinearEquiv
    exact ⟨I, (hσD t).hasFDerivAt⟩
  have hDper : Periodic D P := by
    intro t
    have hh : HasDerivAt (fun x => σ (x + P)) (D (t + P)) t := by
      simpa [Function.comp_def] using (hσD (t + P)).comp t ((hasDerivAt_id t).add_const P)
    rw [funext hplus] at hh
    exact hh.unique ((hσD t).add_const P)
  exact weighted_witness_of_cyclic_reparametrization P M hP hM e D g hreg hD hg hσD
    hplus hDper hgper (cancel_of_constant_barycenter
      (fun j : Fin M => (j : ℕ) * (P / M)) σ D Γ g b hσD hΓ hbar)


end Hist27.BalancedPhase
end

-- Source module PeriodicCorrection
section
/-!
# The regular periodic correction chosen by the fixed-point construction

This combines the existence, uniqueness, periodicity and regularity of the
parameterized corrections when the quantitative hypotheses are available.
-/

open Function
open scoped ContDiff

namespace Hist27.BalancedPhase

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem exists_regular_periodic_correction {n : ℕ∞ω} (hn : n ≠ 0)
    (B : ℝ × F → F) (A : F ≃L[ℝ] F) (c : F) (r Q : ℝ) (hr : 0 < r)
    (hB : ContDiff ℝ n B) (hper : ∀ u, Periodic (fun t => B (t, u)) Q)
    (hzero : ∀ t, ‖A (B (t, 0) - c)‖ ≤ r / 4)
    (hsmall : ∀ t (u v : F), ‖u‖ ≤ r → ‖v‖ ≤ r →
      dist (u - A (B (t, u) - c)) (v - A (B (t, v) - c)) ≤ (1 / 2 : ℝ) * dist u v)
    (hder : ∀ t (u : F), ‖u‖ ≤ r → ∃ I : (ℝ × F) ≃L[ℝ] (ℝ × F),
      HasFDerivAt (fun p => (p.1, B p)) I.toContinuousLinearMap (t, u)) :
    ∃ u : ℝ → F, ContDiff ℝ n u ∧ Periodic u Q ∧
      ∀ t, B (t, u t) = c ∧ ‖u t‖ ≤ 2 * ‖A (B (t, 0) - c)‖ := by
  have hex (t : ℝ) : ∃! u : F,
      ‖u‖ ≤ r ∧ B (t, u) = c ∧ ‖u‖ ≤ 2 * ‖A (B (t, 0) - c)‖ :=
    closedBall_correction (fun u => B (t, u)) A c r hr.le (by linarith [hzero t]) (hsmall t)
  let u : ℝ → F := fun t => Classical.choose (hex t)
  have hu (t : ℝ) :
      ‖u t‖ ≤ r ∧ B (t, u t) = c ∧ ‖u t‖ ≤ 2 * ‖A (B (t, 0) - c)‖ :=
    (Classical.choose_spec (hex t)).1
  have hunique (t : ℝ) (v : F) (hv : ‖v‖ ≤ r) (hvc : B (t, v) = c) : v = u t := by
    have h := hsmall t v 0 hv (by simpa using hr.le)
    rw [hvc, sub_self, map_zero, sub_zero, zero_sub] at h
    have hdist : ‖v‖ ≤ dist v (- A (B (t, 0) - c)) + ‖A (B (t, 0) - c)‖ := by
      simpa only [dist_zero_right, norm_neg] using dist_triangle v (- A (B (t, 0) - c)) 0
    rw [dist_zero_right] at h
    exact (Classical.choose_spec (hex t)).2 _ ⟨hv, hvc, by linarith⟩
  have huper : Periodic u Q := by
    intro t
    symm
    exact hunique (t + Q) (u t) (hu t).1 ((hper (u t) t).trans (hu t).2.1)
  have hureg : ContDiff ℝ n u := contDiff_of_unique_corrections hn B c r u
    (fun t => ⟨by linarith [(hu t).2.2, hzero t], (hu t).2.1⟩) hunique hB
    (fun t => hder t (u t) (hu t).1)
  exact ⟨u, hureg, huper, fun t => (hu t).2⟩


end Hist27.BalancedPhase
end

-- Source module BalancedUnitSpan
section
/-!
# A continuous balanced unit tangent spans the real plane

If one real orthogonal direction is missing, the remaining scalar component
never vanishes. Its constant sign contradicts its zero integral.
-/

open InnerProductSpace intervalIntegral

namespace Hist27.BalancedPhase

theorem balanced_unit_span (g : ℝ → ℂ) (P : ℝ) (hP : 0 < P)
    (hg : Continuous g) (hunit : ∀ t, ‖g t‖ = 1)
    (h0 : (∫ t in (0 : ℝ)..P, g t) = 0) :
    ∀ u : ℂ, u ≠ 0 → ∃ t ∈ Set.Icc (0 : ℝ) P, inner ℝ (g t) u ≠ 0 := by
  intro u hu
  by_contra hn
  push Not at hn
  let q : ℝ → ℝ := fun t => innerSL ℝ (Complex.I * u) (g t)
  have hqC : Continuous q := (innerSL ℝ (Complex.I * u)).continuous.comp hg
  have hqint : (∫ t in (0 : ℝ)..P, q t) = 0 := by
    change (∫ t in (0 : ℝ)..P, innerSL ℝ (Complex.I * u) (g t)) = 0
    rw [(innerSL ℝ (Complex.I * u)).intervalIntegral_comp_comm
      (hg.intervalIntegrable _ _), h0, map_zero]
  have hqne (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) P) : q t ≠ 0 := by
    have hre : (g t * (starRingEnd ℂ) u).re = 0 := by
      rw [← Complex.inner, real_inner_comm (g t) u]
      exact hn t ht
    have him : q t = (g t * (starRingEnd ℂ) u).im := by
      simp [q, Complex.inner, Complex.mul_re, Complex.mul_im, map_mul]
      ring
    intro hz
    have hh : g t * (starRingEnd ℂ) u = 0 :=
      Complex.ext (by simpa using hre) (by simpa [him] using hz)
    have hg0 : g t ≠ 0 := by
      intro hgt
      have h := hunit t
      rw [hgt, norm_zero] at h
      norm_num at h
    have hcz : (starRingEnd ℂ) u = 0 := (mul_eq_zero.mp hh).resolve_left hg0
    exact hu ((starRingEnd ℂ).injective (by simpa using hcz))
  have hzmem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) P := ⟨le_rfl, hP.le⟩
  rcases lt_or_gt_of_ne (hqne 0 hzmem) with hneg | hpos
  · have hnegOn (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) P) : q t < 0 := by
      by_contra! ht'
      obtain ⟨s, hs, hsz⟩ :=
        intermediate_value_Icc ht.1 hqC.continuousOn ⟨hneg.le, ht'⟩
      exact hqne s ⟨hs.1, hs.2.trans ht.2⟩ hsz
    have hpositive : 0 < ∫ t in (0 : ℝ)..P, -q t :=
      integral_pos hP hqC.neg.continuousOn
        (fun t ht => neg_nonneg.mpr (hnegOn t ⟨ht.1.le, ht.2⟩).le)
        ⟨0, hzmem, neg_pos.mpr hneg⟩
    rw [integral_neg, hqint, neg_zero] at hpositive
    exact (lt_irrefl _ hpositive).elim
  · have hposOn (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) P) : 0 < q t := by
      by_contra! ht'
      obtain ⟨s, hs, hsz⟩ :=
        intermediate_value_Icc' ht.1 hqC.continuousOn ⟨ht', hpos.le⟩
      exact hqne s ⟨hs.1, hs.2.trans ht.2⟩ hsz
    have hpositive : 0 < ∫ t in (0 : ℝ)..P, q t :=
      integral_pos hP hqC.continuousOn
        (fun t ht => (hposOn t ⟨ht.1.le, ht.2⟩).le)
        ⟨0, hzmem, hpos⟩
    rw [hqint] at hpositive
    exact (lt_irrefl _ hpositive).elim


end Hist27.BalancedPhase
end

-- Source module AugmentedDerivative
section
/-!
# Invertibility and derivative control for the augmented barycenter map
-/

open ContinuousLinearMap

namespace Hist27.BalancedPhase

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem norm_le_preconditioned (A C : F →L[ℝ] F)
    (h : ‖ContinuousLinearMap.id ℝ F - C.comp A‖ ≤ 1 / 2) (v : F) :
    ‖v‖ ≤ 2 * ‖C (A v)‖ := by
  have hb : ‖v - C (A v)‖ ≤ (1 / 2 : ℝ) * ‖v‖ := by
    have hh := (ContinuousLinearMap.id ℝ F - C.comp A).le_opNorm v
    change ‖v - C (A v)‖ ≤ _ at hh
    exact hh.trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  have hc : ‖v‖ ≤ ‖v - C (A v)‖ + ‖C (A v)‖ := by
    simpa only [sub_add_cancel] using norm_add_le (v - C (A v)) (C (A v))
  linarith

theorem dist_le_of_preconditioned_derivative
    (B : F → F) (D : F → F →L[ℝ] F) (C : F →L[ℝ] F) (c : F) (r : ℝ)
    (hD : ∀ v, ‖v‖ ≤ r → HasFDerivAt B (D v) v)
    (hsmall : ∀ v, ‖v‖ ≤ r → ‖ContinuousLinearMap.id ℝ F - C.comp (D v)‖ ≤ 1 / 2)
    (u v : F) (hu : ‖u‖ ≤ r) (hv : ‖v‖ ≤ r) :
    dist (u - C (B u - c)) (v - C (B v - c)) ≤ (1 / 2 : ℝ) * dist u v := by
  let T : F → F := fun w => w - C (B w - c)
  have hmem {w : F} (hw : w ∈ Metric.closedBall (0 : F) r) : ‖w‖ ≤ r := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hw
  have hm (w : F) (hw : w ∈ Metric.closedBall (0 : F) r) :
      HasFDerivWithinAt T (ContinuousLinearMap.id ℝ F - C.comp (D w))
        (Metric.closedBall (0 : F) r) w :=
    ((hasFDerivAt_id w).sub (C.hasFDerivAt.comp w ((hD w (hmem hw)).sub_const c))).hasFDerivWithinAt
  simp only [dist_eq_norm]
  exact (convex_closedBall (0 : F) r).norm_image_sub_le_of_norm_hasFDerivWithin_le
    hm (fun w hw => hsmall w (hmem hw))
    (by simpa only [Metric.mem_closedBall, dist_zero_right] using hv)
    (by simpa only [Metric.mem_closedBall, dist_zero_right] using hu)

theorem augmented_derivative_equiv [FiniteDimensional ℝ F]
    (B : ℝ × F → F) (p : ℝ × F) (D : (ℝ × F) →L[ℝ] F) (C : F →L[ℝ] F)
    (hD : HasFDerivAt B D p)
    (hsmall : ‖ContinuousLinearMap.id ℝ F - C.comp (D.comp (inr ℝ ℝ F))‖ ≤ 1 / 2) :
    ∃ I : (ℝ × F) ≃L[ℝ] (ℝ × F),
      HasFDerivAt (fun q => (q.1, B q)) I.toContinuousLinearMap p := by
  let T : (ℝ × F) →L[ℝ] (ℝ × F) := (fst ℝ ℝ F).prod D
  have hinj : Function.Injective T := by
    intro x y hxy
    have hfst' := congrArg Prod.fst hxy
    have hfst : x.1 = y.1 := hfst'
    have hsnd' := congrArg Prod.snd hxy
    have hsnd : D x = D y := hsnd'
    have hdiff : (0, x.2 - y.2) = x - y := Prod.ext (by simp [hfst]) rfl
    have hZ : D (0, x.2 - y.2) = 0 := by rw [hdiff, map_sub, hsnd, sub_self]
    have h := norm_le_preconditioned (D.comp (inr ℝ ℝ F)) C hsmall (x.2 - y.2)
    change ‖x.2 - y.2‖ ≤ 2 * ‖C (D (0, x.2 - y.2))‖ at h
    rw [hZ, map_zero, norm_zero, mul_zero] at h
    exact Prod.ext hfst (sub_eq_zero.mp (norm_le_zero_iff.mp h))
  let I := (LinearEquiv.ofInjectiveEndo T.toLinearMap hinj).toContinuousLinearEquiv
  exact ⟨I, hasFDerivAt_fst.prodMk hD⟩

theorem correction_derivative_bound
    (B : ℝ × F → F) (c : F) (u : ℝ → F) (t : ℝ) (v : F)
    (D : (ℝ × F) →L[ℝ] F) (C : F →L[ℝ] F)
    (hu : HasDerivAt u v t) (hD : HasFDerivAt B D (t, u t))
    (hfix : ∀ t, B (t, u t) = c)
    (hsmall : ‖ContinuousLinearMap.id ℝ F - C.comp (D.comp (inr ℝ ℝ F))‖ ≤ 1 / 2) :
    ‖v‖ ≤ 2 * ‖C (D (1, 0))‖ := by
  have hpair : HasDerivAt (fun s => (s, u s)) (1, v) t := (hasDerivAt_id t).prodMk hu
  have hc : HasDerivAt (fun s => B (s, u s)) (D (1, v)) t := hD.comp_hasDerivAt t hpair
  rw [funext hfix] at hc
  have hzero : D (1, v) = 0 := hc.unique (hasDerivAt_const t c)
  have hv : D (0, v) = -D (1, 0) := by
    have hp : (0, v) + (1, 0) = ((1 : ℝ), v) := by simp
    have h := congrArg D hp
    rw [map_add, hzero] at h
    exact eq_neg_of_add_eq_zero_left h
  have hm := norm_le_preconditioned (D.comp (inr ℝ ℝ F)) C hsmall v
  change ‖v‖ ≤ 2 * ‖C (D (0, v))‖ at hm
  simpa only [hv, map_neg, norm_neg] using hm


end Hist27.BalancedPhase
end

-- Source module CyclicEstimates
section
/-!
# Estimates for the concrete cyclic barycenter and its two derivatives
-/

open Function InnerProductSpace ContinuousLinearMap intervalIntegral
open scoped ContDiff

namespace Hist27.BalancedPhase

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

noncomputable def cyclePoint (P : ℝ) (M : ℕ) (t : ℝ) (j : Fin M) : ℝ :=
  t + (j : ℕ) * (P / M)

noncomputable def cyclicBarycenter (Γ g : ℝ → F) (P : ℝ) (M : ℕ) (p : ℝ × F) : F :=
  P • sampleBarycenter Γ g (cyclePoint P M p.1) p.2

noncomputable def cyclicVectorDerivative (g : ℝ → F) (P : ℝ) (M : ℕ) (p : ℝ × F) :
    F →L[ℝ] F :=
  P • sampleBarycenterDerivative g (cyclePoint P M p.1) p.2

noncomputable def cyclicTimeDerivative (g g' : ℝ → F) (P : ℝ) (M : ℕ) (p : ℝ × F) : F :=
  (P / M) • ∑ j : Fin M,
    (1 + inner ℝ (g' (cyclePoint P M p.1 j)) p.2) •
      g (cyclePoint P M p.1 j + inner ℝ (g (cyclePoint P M p.1 j)) p.2)

theorem cyclicBarycenter_apply (Γ g : ℝ → F) (P : ℝ) (M : ℕ) (t : ℝ) (u : F) :
    cyclicBarycenter Γ g P M (t, u) =
      (P / M) • ∑ j : Fin M, Γ (cyclePoint P M t j + inner ℝ (g (cyclePoint P M t j)) u) := by
  simp only [cyclicBarycenter, sampleBarycenter, smul_smul, div_eq_mul_inv]

theorem cyclicBarycenter_regular {n : ℕ∞ω} (Γ g : ℝ → F) (P : ℝ) (M : ℕ)
    (hΓ : ContDiff ℝ n Γ) (hg : ContDiff ℝ n g) :
    ContDiff ℝ n (cyclicBarycenter Γ g P M) := by
  unfold cyclicBarycenter sampleBarycenter
  refine contDiff_const.smul (contDiff_const.smul (ContDiff.sum ?_))
  intro j _
  have hx : ContDiff ℝ n (fun p : ℝ × F => cyclePoint P M p.1 j) := by
    unfold cyclePoint
    fun_prop
  exact hΓ.comp (hx.add ((hg.comp hx).inner ℝ contDiff_snd))

theorem cyclicBarycenter_periodic (Γ g : ℝ → F) (P : ℝ) (M : ℕ) (hM : M ≠ 0) (u : F)
    (hΓ : Periodic Γ P) (hg : Periodic g P) :
    Periodic (fun t => cyclicBarycenter Γ g P M (t, u)) (P / M) := by
  let f : ℝ → F := fun x => Γ (x + inner ℝ (g x) u)
  have hf : Periodic f P := by
    intro x
    change Γ (x + P + inner ℝ (g (x + P)) u) = Γ (x + inner ℝ (g x) u)
    rw [hg x, add_right_comm x P, hΓ]
  have h := sum_range_translates_periodic f P M hM hf
  intro t
  simp only [cyclicBarycenter_apply, cyclePoint]
  have hFin (s : ℝ) :
      (∑ j : Fin M, f (s + (j : ℕ) * (P / M))) =
        ∑ j ∈ Finset.range M, f (s + (j : ℝ) * (P / M)) :=
    Fin.sum_univ_eq_sum_range (fun j : ℕ => f (s + (j : ℝ) * (P / M))) M
  change (P / M) • (∑ j : Fin M, f ((t + P / M) + (j : ℕ) * (P / M))) =
    (P / M) • (∑ j : Fin M, f (t + (j : ℕ) * (P / M)))
  rw [hFin, hFin]
  exact congrArg (fun z : F => (P / M) • z) (h t)

theorem hasFDerivAt_cyclicBarycenter_vector (Γ g : ℝ → F) (P : ℝ) (M : ℕ)
    (t : ℝ) (u : F) (hΓ : ∀ s, HasDerivAt Γ (g s) s) :
    HasFDerivAt (fun v => cyclicBarycenter Γ g P M (t, v))
      (cyclicVectorDerivative g P M (t, u)) u :=
  (hasFDerivAt_sampleBarycenter Γ g (cyclePoint P M t) u hΓ).const_smul P

theorem hasDerivAt_cyclicBarycenter_time (Γ g g' : ℝ → F) (P : ℝ) (M : ℕ)
    (t : ℝ) (u : F) (hΓ : ∀ s, HasDerivAt Γ (g s) s) (hg : ∀ s, HasDerivAt g (g' s) s) :
    HasDerivAt (fun s => cyclicBarycenter Γ g P M (s, u))
      (cyclicTimeDerivative g g' P M (t, u)) t := by
  have hterm (j : Fin M) :
      HasDerivAt (fun s => Γ (cyclePoint P M s j + inner ℝ (g (cyclePoint P M s j)) u))
        ((1 + inner ℝ (g' (cyclePoint P M t j)) u) •
          g (cyclePoint P M t j + inner ℝ (g (cyclePoint P M t j)) u)) t := by
    have hx : HasDerivAt (fun s => cyclePoint P M s j) 1 t :=
      (hasDerivAt_id t).add_const _
    have hshift : HasDerivAt (fun s => g (cyclePoint P M s j)) (g' (cyclePoint P M t j)) t := by
      simpa only [Function.comp_def, one_smul] using (hg (cyclePoint P M t j)).scomp t hx
    have hprod : HasDerivAt (fun s => inner ℝ (g (cyclePoint P M s j)) u)
        (inner ℝ (g' (cyclePoint P M t j)) u) t := by
      simpa only [inner_zero_right, zero_add] using hshift.inner ℝ (hasDerivAt_const t u)
    exact (hΓ _).scomp t (hx.add hprod)
  have h := (HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => hterm j)).const_smul (P / M)
  simpa only [cyclicBarycenter_apply, cyclicTimeDerivative, Pi.smul_def] using h

theorem cyclicTimeDerivative_error (g g' : ℝ → F) (P K : ℝ) (M : ℕ) (t : ℝ) (u : F)
    (hM : 0 < M) (hP : 0 ≤ P) (hK : 0 ≤ K) (hunit : ∀ s, ‖g s‖ = 1)
    (hG : ∀ s, ‖g' s‖ ≤ K) (hLip : ∀ x y, ‖g x - g y‖ ≤ K * |x - y|) :
    ‖cyclicTimeDerivative g g' P M (t, u) -
        (P / M) • ∑ j : Fin M, g (cyclePoint P M t j)‖ ≤ 2 * P * K * ‖u‖ := by
  have hMc : (M : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hM)
  have hδ : 0 ≤ P / (M : ℝ) := div_nonneg hP (Nat.cast_nonneg M)
  have hterm (j : Fin M) :
      ‖(1 + inner ℝ (g' (cyclePoint P M t j)) u) •
        g (cyclePoint P M t j + inner ℝ (g (cyclePoint P M t j)) u) -
          g (cyclePoint P M t j)‖ ≤ 2 * K * ‖u‖ := by
    let x := cyclePoint P M t j
    let y := x + inner ℝ (g x) u
    let β := inner ℝ (g' x) u
    have h1 : ‖g y - g x‖ ≤ K * ‖u‖ := by
      have hq : |inner ℝ (g x) u| ≤ ‖u‖ := by
        simpa [hunit] using abs_real_inner_le_norm (g x) u
      exact (by simpa [y] using hLip y x : ‖g y - g x‖ ≤ K * |inner ℝ (g x) u|).trans
        (mul_le_mul_of_nonneg_left hq hK)
    have h2 : ‖β • g y‖ ≤ K * ‖u‖ := by
      rw [norm_smul, Real.norm_eq_abs, hunit, mul_one]
      exact (abs_real_inner_le_norm (g' x) u).trans
        (mul_le_mul_of_nonneg_right (hG x) (norm_nonneg _))
    change ‖(1 + β) • g y - g x‖ ≤ _
    rw [show (1 + β) • g y - g x = (g y - g x) + β • g y by
      rw [add_smul, one_smul]
      abel]
    exact (norm_add_le _ _).trans (by linarith)
  simp only [cyclicTimeDerivative, ← smul_sub, ← Finset.sum_sub_distrib,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg hδ]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hδ).trans ?_
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hterm j) hδ).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_eq_mul]
  field_simp
  linarith


end Hist27.BalancedPhase
end

-- Source module UniformCyclicBounds
section
/-!
# Uniform cyclic approximation estimates and periodic derivative bounds
-/

open Function InnerProductSpace ContinuousLinearMap intervalIntegral

namespace Hist27.BalancedPhase

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

omit [CompleteSpace F] in
theorem has_bound_of_periodic_derivative (g g' : ℝ → F) (P : ℝ) (hP : P ≠ 0)
    (hg : ∀ t, HasDerivAt g (g' t) t) (hc : Continuous g') (hp : Periodic g P) :
    ∃ K : ℝ, 1 ≤ K ∧ (∀ t, ‖g' t‖ ≤ K) ∧ ∀ x y, ‖g x - g y‖ ≤ K * |x - y| := by
  have hp' : Periodic g' P := by
    intro t
    have h : HasDerivAt (fun s => g (s + P)) (g' (t + P)) t := by
      simpa only [Function.comp_def, id_eq, one_smul] using
        (hg (t + P)).scomp t ((hasDerivAt_id t).add_const P)
    rw [funext hp] at h
    exact h.unique (hg t)
  have hb := hp'.isBounded_of_continuous hP hc
  obtain ⟨K, hK⟩ := (Metric.isBounded_iff_subset_closedBall (0 : F)).mp hb
  have hnorm (t : ℝ) : ‖g' t‖ ≤ max K 1 := by
    have ht := hK (Set.mem_range_self t)
    rw [Metric.mem_closedBall, dist_zero_right] at ht
    exact ht.trans (le_max_left _ _)
  refine ⟨max K 1, le_max_right _ _, hnorm, fun x y => ?_⟩
  have h := convex_univ.norm_image_sub_le_of_norm_deriv_le
    (f := g) (fun t _ => (hg t).differentiableAt)
    (fun t _ => by rw [(hg t).deriv]; exact hnorm t)
    (Set.mem_univ y) (Set.mem_univ x)
  simpa only [Real.norm_eq_abs] using h

omit [CompleteSpace F] in
theorem norm_rankOne_of_unit_diff (g : ℝ → F) (K : ℝ) (hunit : ∀ x, ‖g x‖ = 1)
    (hlip : ∀ x y, ‖g x - g y‖ ≤ K * |x - y|) (x y : ℝ) :
    ‖rankOne ℝ (g x) (g x) - rankOne ℝ (g y) (g y)‖ ≤ (2 * K) * |x - y| := by
  have hEq : rankOne ℝ (g x) (g x) - rankOne ℝ (g y) (g y) =
      rankOne ℝ (g x - g y) (g x) + rankOne ℝ (g y) (g x - g y) := by
    ext v
    simp only [sub_apply, add_apply, rankOne_apply, inner_sub_left, sub_smul, smul_sub]
    abel
  rw [hEq]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_rankOne, hunit, mul_one, one_mul]
  linarith [hlip x y]

theorem periodic_riemann_fin_error {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (g : ℝ → E) (P K t : ℝ) (M : ℕ)
    (hM : 0 < M) (hP : 0 ≤ P) (hK : 0 ≤ K) (hg : Continuous g) (hp : Periodic g P)
    (hlip : ∀ x y, ‖g x - g y‖ ≤ K * |x - y|) :
    ‖(P / M) • ∑ j : Fin M, g (cyclePoint P M t j) -
        (∫ x in (0 : ℝ)..P, g x)‖ ≤ K * P * (P / M) := by
  rw [norm_sub_rev]
  have hFin :
      (∑ j : Fin M, g (cyclePoint P M t j)) =
        ∑ j ∈ Finset.range M, g (t + (j : ℝ) * (P / M)) :=
    Fin.sum_univ_eq_sum_range (fun j : ℕ => g (t + (j : ℝ) * (P / M))) M
  rw [hFin]
  exact periodic_riemann_error g P K t M hM hP hK hg hp hlip

theorem cyclicVectorDerivative_error (g : ℝ → F) (P K t : ℝ) (M : ℕ) (u : F)
    (hM : 0 < M) (hP : 0 ≤ P) (hK : 0 ≤ K) (hg : Continuous g) (hp : Periodic g P)
    (hunit : ∀ t, ‖g t‖ = 1) (hlip : ∀ x y, ‖g x - g y‖ ≤ K * |x - y|) :
    ‖cyclicVectorDerivative g P M (t, u) -
        (∫ x in (0 : ℝ)..P, rankOne ℝ (g x) (g x))‖ ≤
      P * K * ‖u‖ + (2 * K) * P * (P / M) := by
  let A := ∫ x in (0 : ℝ)..P, rankOne ℝ (g x) (g x)
  have h0 : ‖cyclicVectorDerivative g P M (t, 0) - A‖ ≤ (2 * K) * P * (P / M) := by
    have hc : Continuous (fun x => rankOne ℝ (g x) (g x)) :=
      ((rankOne ℝ : F →L[ℝ] F →L[ℝ] F →L[ℝ] F).continuous.comp hg).clm_apply hg
    have hper : Periodic (fun x => rankOne ℝ (g x) (g x)) P := fun x => by simp only [hp x]
    simpa only [A, cyclicVectorDerivative, sampleBarycenterDerivative, inner_zero_right,
      add_zero, smul_smul, div_eq_mul_inv] using
      periodic_riemann_fin_error _ P (2 * K) t M hM hP (by positivity) hc hper
        (norm_rankOne_of_unit_diff g K hunit hlip)
  have hdelta : ‖cyclicVectorDerivative g P M (t, u) - cyclicVectorDerivative g P M (t, 0)‖
      ≤ P * K * ‖u‖ := by
    simp only [cyclicVectorDerivative, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hP,
      mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (norm_sampleBarycenterDerivative_sub hM g (cyclePoint P M t) u K hK hunit hlip) hP
  let U := cyclicVectorDerivative g P M (t, u)
  let Z := cyclicVectorDerivative g P M (t, 0)
  calc
    ‖U - A‖ = ‖(U - Z) + (Z - A)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖U - Z‖ + ‖Z - A‖ := norm_add_le _ _
    _ ≤ _ := add_le_add hdelta h0


end Hist27.BalancedPhase
end

-- Source module BalancedPhaseConstruction
section
/-!
# Construction from a balanced unit tangent

The exact positive-period hypothesis is used for the mesh and Gram estimates.
-/

open Function InnerProductSpace ContinuousLinearMap intervalIntegral
open scoped ContDiff

namespace Hist27.BalancedPhase

set_option maxHeartbeats 1000000 in
theorem balanced_unit_witness {n : ℕ∞ω} (hn : n = ∞ ∨ n = ω)
    (g : ℝ → ℂ) (P : ℝ) (hP : 0 < P) (hg : ContDiff ℝ n g)
    (hper : Periodic g P) (hunit : ∀ t, ‖g t‖ = 1)
    (hzero : (∫ t in (0 : ℝ)..P, g t) = 0) :
    ∃ f : ℝ → ℝ, ContDiff ℝ n f ∧ Periodic f P ∧
      (∃ x y, f x ≠ f y) ∧ ∀ Φ : ℝ → ℂ, Continuous Φ →
        (∫ x in (0 : ℝ)..P, g x * Φ (f x)) = 0 := by
  have hn0 : n ≠ 0 := by rcases hn with rfl | rfl <;> decide
  have hn1 : 1 ≤ n := by rcases hn with rfl | rfl <;> decide
  let g' := deriv g
  have hgd (t : ℝ) : HasDerivAt g (g' t) t := (hg.differentiable hn0 t).hasDerivAt
  obtain ⟨K, hK, hKbound, hgLip⟩ :=
    has_bound_of_periodic_derivative g g' P hP.ne' hgd (hg.continuous_deriv hn1) hper
  have hK0 : 0 ≤ K := by linarith
  obtain ⟨Γ, hΓ, hΓp, hΓd⟩ := exists_periodic_primitive hn g P hg hper hzero
  have hΓLip (x y : ℝ) : ‖Γ x - Γ y‖ ≤ |x - y| := by
    simpa only [one_mul, Real.norm_eq_abs] using
      convex_univ.norm_image_sub_le_of_norm_deriv_le (f := Γ) (C := 1)
        (fun t _ => (hΓd t).differentiableAt)
        (fun t _ => by rw [(hΓd t).deriv, hunit])
        (Set.mem_univ y) (Set.mem_univ x)
  obtain ⟨E, hE⟩ := exists_integrated_gram_equiv g P hP hg.continuous
    (balanced_unit_span g P hP hg.continuous hunit hzero)
  let A := E.toContinuousLinearMap
  let C := E.symm.toContinuousLinearMap
  have hCA : C.comp A = ContinuousLinearMap.id ℝ ℂ := by
    ext x
    exact E.symm_apply_apply x
  let L := ‖C‖
  have hL : 0 ≤ L := norm_nonneg _
  let S := 1 + L + P + K
  have hS : 1 ≤ S := by dsimp only [S]; linarith
  have hS0 : 0 < S := by linarith
  have hSL : L ≤ S := by dsimp only [S]; linarith
  have hSP : P ≤ S := by dsimp only [S]; linarith
  have hSK : K ≤ S := by dsimp only [S]; linarith
  let r := (16 * S ^ 3)⁻¹
  have hr : 0 < r := by dsimp only [r]; positivity
  have hS3 : S ^ 3 * r = 1 / 16 := by dsimp [r]; field_simp
  have hscale (x : ℝ) (hx : x ≤ S ^ 3) : x * r ≤ 1 / 16 :=
    (mul_le_mul_of_nonneg_right hx hr.le).trans_eq hS3
  have h1S : (1 : ℝ) ≤ S ^ 3 := by
    simpa using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hS 3
  have hr1 : r ≤ 1 := by linarith [hscale 1 h1S]
  have hKr : K * r ≤ 1 / 16 := by
    apply hscale
    calc
      K ≤ S := hSK
      _ = S ^ 1 := (pow_one S).symm
      _ ≤ S ^ 3 := pow_le_pow_right₀ hS (by decide)
  have hLP : L * P ≤ S * S := mul_le_mul hSL hSP hP.le hS0.le
  have hLPr : L * P * r ≤ 1 / 16 := by
    apply hscale
    exact hLP.trans (by nlinarith [mul_nonneg (sq_nonneg S) (sub_nonneg.mpr hS)])
  have hLPKr : L * P * K * r ≤ 1 / 16 := by
    apply hscale
    simpa only [pow_succ, pow_zero, one_mul] using
      mul_le_mul hLP hSK hK0 (mul_nonneg hS0.le hS0.le)
  obtain ⟨M, hmesh⟩ := exists_nat_gt (max 1 (P / (r * r)))
  have hMc : (0 : ℝ) < M := lt_trans zero_lt_one ((le_max_left _ _).trans_lt hmesh)
  have hM : 0 < M := by exact_mod_cast hMc
  let δ := P / (M : ℝ)
  have hδ : 0 < δ := div_pos hP hMc
  have hδ2 : δ ≤ r * r := by
    have hm : P / (r * r) < (M : ℝ) := (le_max_right _ _).trans_lt hmesh
    have hm' := (div_lt_iff₀ (mul_pos hr hr)).mp hm
    exact (div_le_iff₀ hMc).mpr (by linarith)
  have hδr : δ ≤ r := hδ2.trans (mul_le_of_le_one_right hr.le hr1)
  let B := cyclicBarycenter Γ g P M
  let b := ∫ x in (0 : ℝ)..P, Γ x
  let Du := cyclicVectorDerivative g P M
  let Dt := cyclicTimeDerivative g g' P M
  have hB : ContDiff ℝ n B := cyclicBarycenter_regular Γ g P M hΓ hg
  have hB0 (t : ℝ) : ‖B (t, 0) - b‖ ≤ P * δ := by
    simpa only [B, b, cyclicBarycenter_apply, inner_zero_right, add_zero, one_mul, δ] using
      periodic_riemann_fin_error Γ P 1 t M hM hP.le zero_le_one hΓ.continuous hΓp
        (fun x y => by simpa only [one_mul] using hΓLip x y)
  have hPre0 (t : ℝ) : ‖C (B (t, 0) - b)‖ ≤ r / 4 := by
    have hone : L * P * δ ≤ (L * P * r) * r := by
      simpa only [mul_assoc] using
        mul_le_mul_of_nonneg_left hδ2 (mul_nonneg hL hP.le)
    have htwo := mul_le_mul_of_nonneg_right hLPr hr.le
    have hop := (C.le_opNorm (B (t, 0) - b)).trans
      (mul_le_mul_of_nonneg_left (hB0 t) hL)
    change ‖C (B (t, 0) - b)‖ ≤ L * (P * δ) at hop
    linarith
  have hsmall (t : ℝ) (u : ℂ) (hu : ‖u‖ ≤ r) :
      ‖ContinuousLinearMap.id ℝ ℂ - C.comp (Du (t, u))‖ ≤ 1 / 2 := by
    have hΔ : ‖Du (t, u) - A‖ ≤ P * K * ‖u‖ + (2 * K) * P * δ := by
      simpa only [Du, A, hE, δ] using
        cyclicVectorDerivative_error g P K t M u hM hP.le hK0 hg.continuous hper hunit hgLip
    have h1 := mul_le_mul_of_nonneg_left hu (mul_nonneg (mul_nonneg hL hP.le) hK0)
    have h2 := mul_le_mul_of_nonneg_left hδr (mul_nonneg (mul_nonneg hL hP.le) hK0)
    calc
      _ = ‖C.comp (A - Du (t, u))‖ := by rw [comp_sub, hCA]
      _ ≤ L * ‖A - Du (t, u)‖ := C.opNorm_comp_le _
      _ ≤ L * (P * K * ‖u‖ + (2 * K) * P * δ) := by
        rw [norm_sub_rev]
        exact mul_le_mul_of_nonneg_left hΔ hL
      _ ≤ _ := by linarith
  have hDu (t : ℝ) (u : ℂ) : HasFDerivAt (fun v => B (t, v)) (Du (t, u)) u :=
    hasFDerivAt_cyclicBarycenter_vector Γ g P M t u hΓd
  have hDt (t : ℝ) (u : ℂ) : HasDerivAt (fun s => B (s, u)) (Dt (t, u)) t :=
    hasDerivAt_cyclicBarycenter_time Γ g g' P M t u hΓd hgd
  let DB := fderiv ℝ B
  have hDB (p : ℝ × ℂ) : HasFDerivAt B (DB p) p := (hB.differentiable hn0 p).hasFDerivAt
  have hvec (t : ℝ) (u : ℂ) : (DB (t, u)).comp (inr ℝ ℝ ℂ) = Du (t, u) :=
    ((hDB (t, u)).comp u (hasFDerivAt_prodMk_right t u)).unique (hDu t u)
  have htime (t : ℝ) (u : ℂ) : DB (t, u) (1, 0) = Dt (t, u) := by
    have hpair : HasDerivAt (fun s : ℝ => (s, u)) ((1 : ℝ), (0 : ℂ)) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t u)
    have hchain : HasDerivAt (fun s => B (s, u)) (DB (t, u) (1, 0)) t := by
      simpa only [Function.comp_def] using (hDB (t, u)).comp_hasDerivAt t hpair
    exact hchain.unique (hDt t u)
  obtain ⟨u, hu, hup, huEq⟩ := exists_regular_periodic_correction
    hn0 B E.symm b r δ hr hB (fun z => cyclicBarycenter_periodic Γ g P M hM.ne' z hΓp hper)
    hPre0 (fun t x y hx hy =>
      dist_le_of_preconditioned_derivative _ _ C b r
        (fun v _ => hDu t v) (hsmall t) x y hx hy)
    (fun t z hz => augmented_derivative_equiv B (t, z) _ C (hDB (t, z))
      (by rw [hvec]; exact hsmall t z hz))
  have huR (t : ℝ) : ‖u t‖ ≤ r := by
    have hb := (huEq t).2
    change ‖u t‖ ≤ 2 * ‖C (B (t, 0) - b)‖ at hb
    linarith [hPre0 t]
  let u' := deriv u
  have hud (t : ℝ) : HasDerivAt u (u' t) t := (hu.differentiable hn0 t).hasDerivAt
  have htimeBound (t : ℝ) : ‖Dt (t, u t)‖ ≤ 2 * P * K * r + K * P * δ := by
    let y := (P / M) • ∑ j : Fin M, g (cyclePoint P M t j)
    have h1 : ‖Dt (t, u t) - y‖ ≤ 2 * P * K * ‖u t‖ :=
      cyclicTimeDerivative_error g g' P K M t (u t) hM hP.le hK0 hunit hKbound hgLip
    have h2 : ‖y‖ ≤ K * P * δ := by
      simpa only [y, δ, hzero, sub_zero] using
        periodic_riemann_fin_error g P K t M hM hP.le hK0 hg.continuous hper hgLip
    have h3 := mul_le_mul_of_nonneg_left (huR t) (show 0 ≤ 2 * P * K by positivity)
    have h4 : ‖Dt (t, u t)‖ ≤ ‖Dt (t, u t) - y‖ + ‖y‖ := by
      simpa only [sub_add_cancel] using norm_add_le (Dt (t, u t) - y) y
    linarith
  have hu' (t : ℝ) : ‖u' t‖ ≤ 3 / 8 := by
    have h := correction_derivative_bound B b u t (u' t) (DB (t, u t)) C (hud t)
      (hDB _) (fun s => (huEq s).1) (by rw [hvec]; exact hsmall t (u t) (huR t))
    rw [htime] at h
    have hh := (C.le_opNorm (Dt (t, u t))).trans
      (mul_le_mul_of_nonneg_left (htimeBound t) hL)
    change ‖C (Dt (t, u t))‖ ≤ L * (2 * P * K * r + K * P * δ) at hh
    have hmesh' := mul_le_mul_of_nonneg_left hδr (mul_nonneg (mul_nonneg hL hP.le) hK0)
    linarith
  let σ : ℝ → ℝ := fun t => t + inner ℝ (g t) (u t)
  let d : ℝ → ℝ := fun t => 1 + (inner ℝ (g t) (u' t) + inner ℝ (g' t) (u t))
  have hσ : ContDiff ℝ n σ := contDiff_id.add (hg.inner ℝ hu)
  have hσd (t : ℝ) : HasDerivAt σ (d t) t := (hasDerivAt_id t).add ((hgd t).inner ℝ (hud t))
  have hdC : Continuous d := by
    have hdc : Continuous (deriv σ) := hσ.continuous_deriv hn1
    simpa only [show deriv σ = d from funext fun t => (hσd t).deriv] using hdc
  have hσpos (t : ℝ) : 0 < d t := by
    have h1 := (abs_real_inner_le_norm (g' t) (u t)).trans
      ((mul_le_mul_of_nonneg_right (hKbound t) (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (huR t) hK0))
    have h2 : |inner ℝ (g t) (u' t)| ≤ 3 / 8 := by
      simpa only [hunit, one_mul] using (abs_real_inner_le_norm (g t) (u' t)).trans
        (by rw [hunit, one_mul]; exact hu' t)
    dsimp only [d]
    linarith [(abs_le.mp h1).1, (abs_le.mp h2).1]
  have hσdisp (t : ℝ) : |σ t - t| ≤ r := by
    simpa only [σ, add_sub_cancel_left, hunit, one_mul] using
      (abs_real_inner_le_norm (g t) (u t)).trans (by rw [hunit, one_mul]; exact huR t)
  have hMδ : (M : ℝ) * δ = P := by dsimp only [δ]; field_simp
  have huP : Periodic u P := hMδ ▸ hup.nat_mul M
  have hσP (t : ℝ) : σ (t + P) = σ t + P := by
    simp only [σ, hper t, huP t]
    ring
  have hBar (t : ℝ) : ∑ j : Fin M, Γ (σ (cyclePoint P M t j)) = (P / M)⁻¹ • b := by
    have hEq : B (t, u t) = δ • ∑ j : Fin M, Γ (σ (cyclePoint P M t j)) := by
      change cyclicBarycenter Γ g P M (t, u t) = _
      rw [cyclicBarycenter_apply]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      simp only [σ, cyclePoint, show u (t + (j : ℕ) * (P / M)) = u t from hup.nat_mul j t]
    rw [(huEq t).1] at hEq
    rw [hEq, smul_smul, inv_mul_cancel₀ hδ.ne', one_smul]
  exact witness_of_constant_barycenter hn0 P M hP hM r hr.le σ d Γ g _ hσ hdC hσd hσpos
    hσdisp hσP hg.continuous hper hΓd hBar


end Hist27.BalancedPhase
end

-- Source module ExactBalancedPhase
section
open Function
open scoped ContDiff

namespace Hist27.BalancedPhase

/-- The exact pinned MO 349838 proposition with the nonconstant witness. -/
theorem exact_balanced_phase :
    ∀ n : ℕ∞ω, (n = ∞ ∨ n = ω) →
    ∀ θ : ℝ → ℝ, ContDiff ℝ n θ → Periodic θ (2 * Real.pi) →
    ((∫ s in (0:ℝ)..2 * Real.pi, Complex.exp ((θ s : ℂ) * Complex.I)) = 0 ↔
      ∃ f : ℝ → ℝ, ContDiff ℝ n f ∧ Periodic f (2 * Real.pi) ∧
        (∃ x y, f x ≠ f y) ∧
        ∀ m : ℕ, (∫ s in (0:ℝ)..2 * Real.pi,
          Complex.exp ((θ s : ℂ) * Complex.I) * (Real.cos ((m:ℝ) * f s) : ℂ)) = 0) := by
  intro n hn θ hθ hθp
  let g : ℝ → ℂ := fun s => Complex.exp ((θ s : ℂ) * Complex.I)
  change ((∫ s in (0 : ℝ)..2 * Real.pi, g s) = 0) ↔ _
  constructor
  · intro hmean
    have hg : ContDiff ℝ n g :=
      (Complex.contDiff_exp : ContDiff ℝ n Complex.exp).comp
        ((Complex.ofRealCLM.contDiff.comp hθ).mul contDiff_const)
    have hgper : Periodic g (2 * Real.pi) := by
      intro t
      simp only [g, hθp t]
    have hunit (t : ℝ) : ‖g t‖ = 1 := by
      simp [g, Complex.norm_exp, Complex.mul_re]
    obtain ⟨f, hf, hfp, hne, hfint⟩ := balanced_unit_witness hn g (2 * Real.pi)
      (by positivity) hg hgper hunit hmean
    refine ⟨f, hf, hfp, hne, fun m => ?_⟩
    exact hfint (fun z => ↑(Real.cos ((m : ℝ) * z)))
      (Complex.continuous_ofReal.comp (Real.continuous_cos.comp
        (continuous_const.mul continuous_id)))
  · rintro ⟨f, _, _, _, h⟩
    simpa [g] using h 0


end Hist27.BalancedPhase
end

theorem OMA.solution : type_of% @OMA.S_mo_349838.main :=
  Hist27.BalancedPhase.exact_balanced_phase
