import OMAReductions.R_wp_hilbert_s_sixteenth_problem_R2
/-!
-- Source: https://github.com/agerko1729/hilbert-16-uniform (0BSD, Alex Gerko 2026)
-- Source: https://github.com/rkirov/jordan_pick (Apache-2.0, commit 7905cd4c75038b823a8204e5474996905dd50800)
-- Credit: @laurilehtinen (Lean 4.33.1 port; chunk 1/25 of wp-hilbert-s-sixteenth-problem.R2)
-/

section -- module Hilbert16.Weierstrass.Lift



/-!
# Analytic dependence of a bounded coefficient sequence

Separate the last variable in each homogeneous multilinear term.
A subset of the slots records where that variable is used. Halving
all the inputs pays for the sum over subsets and gives the same
lower bound on the convergence radius as the original series.
-/

open Filter Function
open scoped Topology

noncomputable section

namespace Hilbert16.Weierstrass

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def part {n : ℕ} (s : Finset (Fin n)) (i : Fin n) : E × ℝ →L[ℝ] E × ℝ :=
  if i ∈ s then (ContinuousLinearMap.inr ℝ E ℝ).comp (ContinuousLinearMap.snd ℝ E ℝ)
  else (ContinuousLinearMap.inl ℝ E ℝ).comp (ContinuousLinearMap.fst ℝ E ℝ)

private theorem part_apply {n : ℕ} (s : Finset (Fin n)) (i : Fin n) (x : E × ℝ) :
    part s i x = if i ∈ s then (0,x.2) else (x.1,0) := by
  simp only [part]
  split_ifs <;> rfl

private theorem norm_part {n : ℕ} (s : Finset (Fin n)) (i : Fin n) (x : E × ℝ) :
    ‖part s i x‖ ≤ ‖x‖ := by
  rw [part_apply]
  split_ifs <;> simp [Prod.norm_def]

private def term (p : FormalMultilinearSeries ℝ (E × ℝ) ℝ) (n : ℕ) (s : Finset (Fin n)) :
    ContinuousMultilinearMap ℝ (fun _ : Fin n => E × ℝ) B :=
  ((p n).compContinuousLinearMap (part s)).smulRight (basisVector s.card)

private theorem norm_term (p : FormalMultilinearSeries ℝ (E × ℝ) ℝ)
    (n : ℕ) (s : Finset (Fin n)) : ‖term p n s‖ ≤ ‖p n‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun x => ?_
  change ‖(p n (fun i => part s i (x i))) • basisVector s.card‖ ≤ _
  rw [norm_smul]
  refine (mul_le_of_le_one_right (norm_nonneg _) (norm_basisVector _)).trans ?_
  refine ((p n).le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => norm_part s i (x i)

private def liftSeries (p : FormalMultilinearSeries ℝ (E × ℝ) ℝ) :
    FormalMultilinearSeries ℝ (E × ℝ) B :=
  fun n => (2 : ℝ)⁻¹ ^ n • ∑ s, term p n s

private theorem radius_liftSeries (p : FormalMultilinearSeries ℝ (E × ℝ) ℝ) :
    p.radius ≤ (liftSeries p).radius := by
  refine FormalMultilinearSeries.radius_le_of_le fun n => ?_
  unfold liftSeries
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ (2 : ℝ)⁻¹ ^ n * ∑ s : Finset (Fin n), ‖p n‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le_of_le _ fun s _ => norm_term p n s) (by positivity)
    _ = _ := by simp [Fintype.card_finset]

private theorem eval_term (p : FormalMultilinearSeries ℝ (E × ℝ) ℝ) (n : ℕ)
    (s : Finset (Fin n)) (t : ℝ) (ht : ∀ k, ev t (basisVector k) = t ^ k) (x : E × ℝ) :
    ev t (term p n s (fun _ => x)) =
      p n (s.piecewise (fun _ => (0,t * x.2)) (fun _ => (x.1,0))) := by
  let f := fun i => part s i x
  have he : s.piecewise (fun _ => (0,t * x.2)) (fun _ => (x.1,0)) =
      s.piecewise (fun i => t • f i) f := by
    funext i
    by_cases hi : i ∈ s <;> simp [Finset.piecewise, hi, f, part_apply]
  change ev t (p n f • basisVector s.card) = _
  rw [map_smul, ht, he, (p n).map_piecewise_smul]
  simp [mul_comm]

private theorem eval_liftSeries (p : FormalMultilinearSeries ℝ (E × ℝ) ℝ) (n : ℕ)
    (t : ℝ) (ht : ∀ k, ev t (basisVector k) = t ^ k) (x : E × ℝ) :
    ev t (liftSeries p n (fun _ => (2 : ℝ) • x)) = p n (fun _ => (x.1,t * x.2)) := by
  rw [(liftSeries p n).map_smul_univ]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp only [liftSeries, _root_.smul_apply, smul_smul, ← mul_pow,
    mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow, one_smul,
    _root_.sum_apply, map_sum, eval_term p n _ t ht x]
  rw [← (p n).map_add_univ]
  congr 1
  funext i
  simp

/-- Locally, an analytic function on a product is a convergent series
in a rescaled last coordinate, with a jointly analytic family of
bounded coefficients. -/
theorem exists_lift {f : E × ℝ → ℝ} {a : E} (hf : AnalyticAt ℝ f (a,0)) :
    ∃ (r : ℝ) (b : E → B), 0 < r ∧ AnalyticAt ℝ b a ∧
      ∀ᶠ y in 𝓝 (a,0), f y = ev (y.2 / r) (b y.1) := by
  obtain ⟨p, R, hp⟩ := hf
  let q := liftSeries p
  have hq : 0 < q.radius := hp.r_pos.trans_le (hp.r_le.trans (radius_liftSeries p))
  have hs := q.hasFPowerSeriesOnBall hq
  have hsmall : ∀ᶠ r in 𝓝 (0 : ℝ), (2 : ℝ) • ((0 : E), r) ∈ Metric.eball 0 q.radius := by
    have hc : ContinuousAt (fun r : ℝ => (2 : ℝ) • ((0 : E), r)) 0 := by fun_prop
    apply hc.eventually
    change Metric.eball 0 q.radius ∈ 𝓝 ((2 : ℝ) • (0 : E × ℝ))
    rw [smul_zero]
    exact Metric.eball_mem_nhds 0 hq
  obtain ⟨r, hr, hr'⟩ := (hsmall.filter_mono nhdsWithin_le_nhds |>.and
    (show ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r from self_mem_nhdsWithin)).exists
  let w := fun x : E => (2 : ℝ) • (x - a, r)
  have hw : AnalyticAt ℝ w a := by unfold w; fun_prop
  have ha : w a ∈ Metric.eball 0 q.radius := by simpa [w] using hr
  let b := q.sum ∘ w
  refine ⟨r, b, hr', (hs.analyticAt_of_mem ha).comp hw, ?_⟩
  have hy : ∀ᶠ y : E × ℝ in 𝓝 (a,0), w y.1 ∈ Metric.eball 0 q.radius := by
    have ht : Tendsto (fun z : E × ℝ => w z.1) (𝓝 (a,0)) (𝓝 (w a)) :=
      hw.continuousAt.tendsto.comp continuousAt_fst.tendsto
    exact ht (Metric.isOpen_eball.mem_nhds ha)
  have ht : Tendsto (fun y : E × ℝ => y.2 / r) (𝓝 (a,0)) (𝓝 0) := by
    simpa [ContinuousAt] using
      (continuousAt_snd.div_const r : ContinuousAt (fun y : E × ℝ => y.2 / r) (a,0))
  filter_upwards [Metric.eball_mem_nhds (a,0) hp.r_pos, hy, ht.eventually eventually_ev]
    with y hy' hw' hev
  have hu := (ev (y.2 / r)).hasSum (hs.hasSum hw')
  rw [zero_add] at hu
  have he : (fun n => ev (y.2 / r) (q n (fun _ => w y.1))) =
      (fun n => p n (fun _ => y - (a,0))) := by
    funext n
    unfold q w
    rw [eval_liftSeries _ _ _ hev.2]
    congr 1
    funext i
    ext <;> simp [hr'.ne']
  rw [he] at hu
  exact (hp.hasSum_sub hy').unique hu

end Hilbert16.Weierstrass
end
end -- module Hilbert16.Weierstrass.Lift

section -- module Hilbert16.Weierstrass.Polynomial



/-!
# Local inversion of multiplication by a monic polynomial

At a series starting in degree `m`, the first `m` coefficients of
the derivative determine the variations of the polynomial by a
triangular system. The tail uniquely determines the variation of
the unit. This makes the Banach inverse function theorem applicable.
-/

open Function Filter
open scoped Topology

noncomputable section

namespace Hilbert16.Weierstrass

public abbrev Coeffs (m : ℕ) := Fin m → ℝ

public def combo (m : ℕ) (u : B) : Coeffs m →L[ℝ] B :=
  ∑ i : Fin m, (ContinuousLinearMap.proj i : Coeffs m →L[ℝ] ℝ).smulRight (shift i u)

theorem combo_apply (m : ℕ) (u : B) (c : Coeffs m) :
    combo m u c = ∑ i : Fin m, c i • shift i u := by simp [combo]

public def head (m : ℕ) : B →L[ℝ] Coeffs m :=
  ContinuousLinearMap.pi (fun i => BoundedContinuousFunction.evalCLM ℝ (i : ℕ))

@[simp] theorem head_shift (m : ℕ) (u : B) : head m (shift m u) = 0 := by
  ext i
  change shift m u i = 0
  simp [i.isLt.not_ge]

theorem head_combo_bijective (m : ℕ) (u : B) (hu : u 0 ≠ 0) :
    Bijective ((head m).comp (combo m u)) := by
  let H := (head m).comp (combo m u)
  have hi : Injective H := by
    refine (injective_iff_map_eq_zero _).mpr fun c hc => ?_
    ext i
    change c i = 0
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      have he := congrFun hc i
      change BoundedContinuousFunction.evalCLM ℝ (i : ℕ) (combo m u c) = 0 at he
      rw [combo_apply, map_sum, Finset.sum_eq_single i] at he
      · simpa [hu] using he
      · intro j _ hne
        rcases lt_or_gt_of_ne hne with h | h
        · simp [ih j h]
        · simp [show ¬ (j : ℕ) ≤ i from h.not_ge]
      · simp
  exact ⟨hi, (LinearMap.injective_iff_surjective (f := H.toLinearMap)).mp hi⟩

/-- Multiplication by the monic degree `m` polynomial. -/
public def multiply (m : ℕ) (z : Coeffs m × B) : B :=
  shift m z.2 + ∑ i : Fin m, z.1 i • shift i z.2

@[simp] theorem multiply_zero (m : ℕ) (u : B) : multiply m (0,u) = shift m u := by
  simp [multiply]

public def differential (m : ℕ) (u : B) : Coeffs m × B →L[ℝ] B :=
  (shift m).comp (ContinuousLinearMap.snd ℝ _ _) + (combo m u).comp (ContinuousLinearMap.fst ℝ _ _)

theorem differential_bijective (m : ℕ) (u : B) (hu : u 0 ≠ 0) :
    Bijective (differential m u) := by
  obtain ⟨hi, hs⟩ := head_combo_bijective m u hu
  constructor
  · refine (injective_iff_map_eq_zero _).mpr ?_
    rintro ⟨c,v⟩ he
    change shift m v + combo m u c = 0 at he
    have hc : c = 0 := by
      apply hi
      simpa using congrArg (head m) he
    subst c
    simp only [map_zero, add_zero] at he
    have hv : v = 0 := by simpa using congrArg (drop m) he
    rw [hv]; rfl
  · intro v
    obtain ⟨c, hc⟩ := hs (head m v)
    let b := v - combo m u c
    have hb : ∀ i < m, b i = 0 := by
      intro i hi
      exact sub_eq_zero.mpr (congrFun hc ⟨i, hi⟩).symm
    refine ⟨(c,drop m b), ?_⟩
    change shift m (drop m b) + combo m u c = v
    rw [shift_drop m b hb]; exact sub_add_cancel ..

theorem analyticAt_multiply (m : ℕ) (z : Coeffs m × B) : AnalyticAt ℝ (multiply m) z := by
  unfold multiply
  refine (((shift m).analyticAt _).comp analyticAt_snd).add
    (Finset.analyticAt_fun_sum _ fun i _ => ?_)
  exact (((ContinuousLinearMap.proj i : Coeffs m →L[ℝ] ℝ).analyticAt _).comp analyticAt_fst).smul
    (((shift i).analyticAt _).comp analyticAt_snd)

theorem hasFDerivAt_multiply (m : ℕ) (u : B) :
    HasFDerivAt (multiply m) (differential m u) (0,u) := by
  let p := fun i : Fin m => (ContinuousLinearMap.proj i : Coeffs m →L[ℝ] ℝ).comp
    (ContinuousLinearMap.fst ℝ (Coeffs m) B)
  let s := fun i : ℕ => (shift i).comp (ContinuousLinearMap.snd ℝ (Coeffs m) B)
  have ht : ∀ i : Fin m, HasFDerivAt (fun z : Coeffs m × B => z.1 i • shift i z.2)
      ((p i).smulRight (shift i u)) (0,u) := by
    intro i
    have h := ((p i).hasFDerivAt (x := (0,u))).smul ((s i).hasFDerivAt)
    rw [show p i (0,u) = 0 from rfl, zero_smul, zero_add] at h
    exact h
  have hd := ((s m).hasFDerivAt (x := (0,u))).add (HasFDerivAt.fun_sum
    (u := Finset.univ) (fun i _ => ht i))
  have he : s m + ∑ i : Fin m, (p i).smulRight (shift i u) = differential m u := by
    apply ContinuousLinearMap.ext
    intro z
    simp [s, p, differential, combo_apply]
  rw [he] at hd
  exact hd

/-- Near a nonzero coefficient sequence, solve multiplication by a
monic polynomial analytically for the coefficients and the unit. -/
theorem invert_multiply (v : B) (hv : v ≠ 0) :
    ∃ (m : ℕ) (F : B → Coeffs m × B), AnalyticAt ℝ F v ∧ (F v).1 = 0 ∧
      (F v).2 0 ≠ 0 ∧ ∀ᶠ w in 𝓝 v, multiply m (F w) = w := by
  classical
  have hex : ∃ n, v n ≠ 0 := by
    by_contra! h
    exact hv (BoundedContinuousFunction.ext h)
  let m := Nat.find hex
  let u := drop m v
  have hu : u 0 ≠ 0 := by simpa [u] using Nat.find_spec hex
  have he : multiply m (0,u) = v :=
    (multiply_zero _ _).trans (shift_drop _ _ (fun i hi => not_not.mp (Nat.find_min hex hi)))
  have hb := differential_bijective m u hu
  let d := ContinuousLinearEquiv.ofBijective (differential m u)
    (LinearMap.ker_eq_bot.mpr hb.1) (LinearMap.range_eq_top.mpr hb.2)
  have hd : HasFDerivAt (multiply m) (d : Coeffs m × B →L[ℝ] B) (0,u) :=
    hasFDerivAt_multiply m u
  have hc : ContDiffAt ℝ ⊤ (multiply m) (0,u) := (analyticAt_multiply m (0,u)).contDiffAt
  have hs := hc.hasStrictFDerivAt' hd top_ne_bot
  let F := hc.localInverse hd top_ne_bot
  have hF : F v = (0,u) := he ▸ hc.localInverse_apply_image hd top_ne_bot
  refine ⟨m, F, ?_, by rw [hF], by rw [hF]; exact hu, ?_⟩
  · rw [← he]
    exact (hc.to_localInverse hd top_ne_bot).analyticAt
  · rw [← he]
    exact hs.eventually_right_inverse

end Hilbert16.Weierstrass
end
end -- module Hilbert16.Weierstrass.Polynomial

section -- module Hilbert16.Weierstrass



/-!
# Local real analytic Weierstrass preparation

Separate the last variable in the convergent analytic series, then
factor its bounded sequence of coefficients by inverting multiplication
by a monic polynomial. Undoing the initial scaling gives the local
factorization of the original function with an analytic nonvanishing
unit and analytic coefficients vanishing at the base point.
-/

open Filter
open scoped Topology

namespace Hilbert16

open Weierstrass

private theorem ev_multiply (m : ℕ) (z : Coeffs m × B) (t : ℝ)
    (ht : ∀ n b, ev t (shift n b) = t ^ n * ev t b) :
    ev t (multiply m z) = (t ^ m + ∑ i : Fin m, z.1 i * t ^ (i : ℕ)) * ev t z.2 := by
  simp [multiply, map_add, map_sum, map_smul, ht, add_mul, Finset.sum_mul, mul_assoc]

private theorem rescale_w (m : ℕ) (r : ℝ) (hr : r ≠ 0) (c : Fin m → ℝ) (t : ℝ) :
    (t / r) ^ m + (∑ i, c i * (t / r) ^ (i : ℕ)) =
      (t ^ m + ∑ i, (c i * r ^ m / r ^ (i : ℕ)) * t ^ (i : ℕ)) / r ^ m := by
  rw [div_pow, add_div]
  congr 1
  rw [div_eq_mul_inv (∑ _, _) _, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [div_pow]
  field_simp

/-- Weierstrass preparation in the final real variable. The parameters
can range over an arbitrary real normed space. -/
theorem exists_weierstrass {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E × ℝ → ℝ} {a : E} (hf : AnalyticAt ℝ f (a,0))
    (hord : ¬ (fun t : ℝ => f (a,t)) =ᶠ[𝓝 0] 0) :
    ∃ (m : ℕ) (c : E → Fin m → ℝ) (u : E × ℝ → ℝ),
      AnalyticAt ℝ c a ∧ c a = 0 ∧ AnalyticAt ℝ u (a,0) ∧ u (a,0) ≠ 0 ∧
      ∀ᶠ z in 𝓝 (a,0), f z = (z.2 ^ m + ∑ i : Fin m, c z.1 i * z.2 ^ (i : ℕ)) * u z := by
  obtain ⟨r, b, hr, hb, he⟩ := exists_lift hf
  have hne : b a ≠ 0 := by
    intro hh
    apply hord
    have ha : Tendsto (fun t : ℝ => (a,t)) (𝓝 0) (𝓝 (a,0)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [ha.eventually he] with t ht
    simpa [hh] using ht
  obtain ⟨m, F, hF, hc, hu, hm⟩ := invert_multiply (b a) hne
  let g := F ∘ b
  have hg : AnalyticAt ℝ g a := hF.comp hb
  let c : E → Fin m → ℝ := fun x i => (g x).1 i * r ^ m / r ^ (i : ℕ)
  let u : E × ℝ → ℝ := fun z => ev (z.2 / r) (g z.1).2 / r ^ m
  have hca : AnalyticAt ℝ c a := by
    refine AnalyticAt.pi fun i => ?_
    have hp : AnalyticAt ℝ (fun x => (g x).1 i) a :=
      ((ContinuousLinearMap.proj i : Coeffs m →L[ℝ] ℝ).analyticAt _).comp (analyticAt_fst.comp hg)
    exact (hp.mul analyticAt_const).div_const
  have hta : AnalyticAt ℝ (fun z : E × ℝ => z.2 / r) (a,0) :=
    analyticAt_snd.div_const
  have hga : AnalyticAt ℝ (fun z : E × ℝ => (g z.1).2) (a,0) := by
    have hf' : AnalyticAt ℝ (Prod.fst : E × ℝ → E) (a,0) := analyticAt_fst
    have hgf := hg.comp_of_eq hf' rfl
    exact analyticAt_snd.comp hgf
  have hua : AnalyticAt ℝ u (a,0) := by
    have h' := (analyticAt_ev (g a).2).comp_of_eq (hta.prod hga) (by simp)
    exact h'.div_const
  refine ⟨m, c, u, hca, ?_, hua, ?_, ?_⟩
  · ext i; simp [c, g, hc]
  · simpa [u, g] using div_ne_zero hu (pow_ne_zero m hr.ne')
  · have ht : Tendsto (fun z : E × ℝ => z.2 / r) (𝓝 (a,0)) (𝓝 0) := by
      simpa using hta.continuousAt.tendsto
    have hba : Tendsto (fun z : E × ℝ => b z.1) (𝓝 (a,0)) (𝓝 (b a)) :=
      hb.continuousAt.tendsto.comp continuousAt_fst.tendsto
    filter_upwards [he, ht.eventually eventually_ev, hba.eventually hm] with z hez ht' hm'
    rw [hez, ← hm', ev_multiply _ _ _ ht'.1, rescale_w _ _ hr.ne', div_mul_eq_mul_div,
      mul_div_assoc]
    rfl

end Hilbert16
end -- module Hilbert16.Weierstrass

section -- module Hilbert16.WeierstrassPoly



/-!
# Persistence of real roots on analytic coefficient loci

For each degree bound we construct finitely many analytic functions of
the coefficients. At any real root, one of these functions vanishes and
the root persists locally along that zero set. Simple roots persist on
the full space. For a multiple root we use the common zeros of the
polynomial and its derivative and branch on degrees in pseudo-division.
This is the polynomial step in local finiteness of isolated analytic zeros.
-/

open Set Filter Topology

namespace Hilbert16
namespace WeierstrassPoly

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The finite analytic loci on which the indicated solutions persist.
Only a local conclusion along each locus is required. -/
public def Persists (Z : E → ℝ → Prop) : Prop :=
  ∃ S : Finset (E → ℝ), (∀ g ∈ S, ∀ c, AnalyticAt ℝ g c) ∧
    ∀ c t, Z c t → ∃ g ∈ S, g c = 0 ∧
      ∀ U ∈ 𝓝 t, ∀ᶠ d in 𝓝 c, g d = 0 → ∃ s ∈ U, Z d s

namespace Persists

variable {Z W : E → ℝ → Prop}

lemma congr (h : Persists Z) (he : ∀ c t, Z c t ↔ W c t) : Persists W := by
  have : Z = W := funext fun c => funext fun t => propext (he c t)
  rwa [← this]

lemma unconditionally (h : ∀ c t, Z c t → ∀ U ∈ 𝓝 t, ∀ᶠ d in 𝓝 c, ∃ s ∈ U, Z d s) :
    Persists Z := by
  classical
  refine ⟨{fun _ => 0}, ?_, fun c t ht => ⟨_, Finset.mem_singleton_self _, rfl, ?_⟩⟩
  · intro g hg c
    rw [Finset.mem_singleton.mp hg]
    exact analyticAt_const
  · exact fun U hU => (h c t ht U hU).mono fun d hd _ => hd

lemma union (h : Persists Z) (h' : Persists W) : Persists (fun c t => Z c t ∨ W c t) := by
  classical
  obtain ⟨S, hS, hs⟩ := h
  obtain ⟨T, hT, ht⟩ := h'
  refine ⟨S ∪ T, fun g hg => (Finset.mem_union.mp hg).elim (hS g) (hT g), ?_⟩
  rintro c t (hz | hw)
  · obtain ⟨g, hg, hg0, hnear⟩ := hs c t hz
    refine ⟨g, Finset.mem_union_left _ hg, hg0, fun U hU => ?_⟩
    filter_upwards [hnear U hU] with d hd hgd
    obtain ⟨s, hs, h⟩ := hd hgd
    exact ⟨s, hs, Or.inl h⟩
  · obtain ⟨g, hg, hg0, hnear⟩ := ht c t hw
    refine ⟨g, Finset.mem_union_right _ hg, hg0, fun U hU => ?_⟩
    filter_upwards [hnear U hU] with d hd hgd
    obtain ⟨s, hs, h⟩ := hd hgd
    exact ⟨s, hs, Or.inr h⟩

lemma restrict_zero (h : Persists Z) {f : E → ℝ} (ha : ∀ c, AnalyticAt ℝ f c) :
    Persists (fun c t => f c = 0 ∧ Z c t) := by
  classical
  obtain ⟨S, hS, hs⟩ := h
  let G := fun (g : E → ℝ) (c : E) => f c ^ 2 + g c ^ 2
  refine ⟨S.image G, ?_, ?_⟩
  · intro g hg c
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hg
    exact ((ha c).fun_pow 2).add ((hS k hk c).fun_pow 2)
  · rintro c t ⟨hf, hz⟩
    obtain ⟨g, hg, hg0, hnear⟩ := hs c t hz
    refine ⟨G g, Finset.mem_image_of_mem _ hg, by simp [G, hf, hg0], fun U hU => ?_⟩
    filter_upwards [hnear U hU] with d hd hgd
    change f d ^ 2 + g d ^ 2 = 0 at hgd
    have hf' : f d = 0 := by nlinarith [sq_nonneg (g d)]
    have hg' : g d = 0 := by simpa [hf'] using hgd
    obtain ⟨s, hs, h⟩ := hd hg'
    exact ⟨s, hs, hf', h⟩

lemma restrict_ne (h : Persists Z) {f : E → ℝ} (ha : ∀ c, AnalyticAt ℝ f c) :
    Persists (fun c t => f c ≠ 0 ∧ Z c t) := by
  obtain ⟨S, hS, hs⟩ := h
  refine ⟨S, hS, ?_⟩
  rintro c t ⟨hf, hz⟩
  obtain ⟨g, hg, hg0, hnear⟩ := hs c t hz
  refine ⟨g, hg, hg0, fun U hU => ?_⟩
  filter_upwards [hnear U hU, (ha c).continuousAt.eventually_ne hf] with d hd hfd hgd
  obtain ⟨s, hs, h⟩ := hd hgd
  exact ⟨s, hs, hfd, h⟩

end Persists

/-- The coefficient functions are truncated at the specified number of terms. -/
public structure Coeff (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  c : ℕ → E → ℝ
  analytic : ∀ k x, AnalyticAt ℝ (c k) x

namespace Coeff

variable (P Q : Coeff E)

public def eval (n : ℕ) (x : E) (t : ℝ) : ℝ := ∑ k ∈ Finset.range n, P.c k x * t ^ k

@[simp] lemma eval_zero (x : E) (t : ℝ) : P.eval 0 x t = 0 := by simp [eval]

lemma eval_succ (n : ℕ) (x : E) (t : ℝ) :
    P.eval (n + 1) x t = P.eval n x t + P.c n x * t ^ n :=
  Finset.sum_range_succ _ n

lemma analytic_eval (n : ℕ) (z : E × ℝ) :
    AnalyticAt ℝ (fun w : E × ℝ => P.eval n w.1 w.2) z :=
  (Finset.range n).analyticAt_fun_sum fun k _ =>
    ((P.analytic k z.1).comp analyticAt_fst).mul (analyticAt_snd.fun_pow k)

public def deriv : Coeff E where
  c k x := P.c (k + 1) x * ((k + 1 : ℕ) : ℝ)
  analytic k x := (P.analytic (k + 1) x).mul analyticAt_const

lemma hasDerivAt (n : ℕ) (x : E) (t : ℝ) :
    HasDerivAt (P.eval (n + 1) x) (P.deriv.eval n x t) t := by
  induction n with
  | zero =>
    have he : P.eval 1 x = fun _ => P.c 0 x := by funext s; simp [eval]
    rw [eval_zero, he]
    exact hasDerivAt_const _ _
  | succ n ih =>
    have he : P.eval (n + 1 + 1) x = fun t => P.eval (n + 1) x t + P.c (n + 1) x * t ^ (n + 1) :=
      funext (P.eval_succ _ x)
    rw [he, eval_succ]
    refine (ih.add ((hasDerivAt_pow _ t).const_mul _)).congr_deriv ?_
    simp [deriv, mul_assoc]

/-- Multiplication by the variable. -/
public def shift : Coeff E where
  c k := match k with
    | 0 => fun _ => 0
    | i + 1 => P.c i
  analytic k x := by cases k with
    | zero => exact analyticAt_const
    | succ k => exact P.analytic k x

lemma eval_shift (n : ℕ) (x : E) (t : ℝ) :
    P.shift.eval (n + 1) x t = t * P.eval n x t := by
  unfold eval
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [shift, zero_mul, add_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pow_succ]
  ring

lemma exists_shift {k n : ℕ} (h : k ≤ n) :
    ∃ R : Coeff E, R.c n = P.c k ∧
      ∀ x t, P.eval (k + 1) x t = 0 → R.eval (n + 1) x t = 0 := by
  induction n, h using Nat.le_induction with
  | base => exact ⟨P, rfl, fun _ _ h => h⟩
  | succ n h ih =>
    obtain ⟨R, hR, h0⟩ := ih
    refine ⟨R.shift, hR, fun x t ht => ?_⟩
    rw [eval_shift, h0 x t ht, mul_zero]

/-- One step of pseudo-division, with matched top degrees. -/
public def cancelTop (n : ℕ) : Coeff E where
  c k x := Q.c n x * P.c k x - P.c n x * Q.c k x
  analytic k x := ((Q.analytic n x).mul (P.analytic k x)).sub
    ((P.analytic n x).mul (Q.analytic k x))

lemma eval_cancelTop (n : ℕ) (x : E) (t : ℝ) :
    (P.cancelTop Q n).eval n x t =
      Q.c n x * P.eval (n + 1) x t - P.c n x * Q.eval (n + 1) x t := by
  rw [eval_succ, eval_succ]
  have he : (P.cancelTop Q n).eval n x t = Q.c n x * P.eval n x t - P.c n x * Q.eval n x t := by
    unfold eval
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp [cancelTop]
    ring
  rw [he]
  ring

lemma simple [FiniteDimensional ℝ E] (n : ℕ) :
    Persists (fun x t => P.deriv.eval n x t ≠ 0 ∧ P.eval (n + 1) x t = 0) := by
  let f := fun z : E × ℝ => P.eval (n + 1) z.1 z.2
  let U := {z : E × ℝ | P.deriv.eval n z.1 z.2 ≠ 0}
  have hU : IsOpen U := isOpen_ne_fun
    (continuous_iff_continuousAt.mpr fun z => (P.deriv.analytic_eval n z).continuousAt)
    continuous_const
  let Z := {z | z ∈ U ∧ f z = 0}
  let p : Z → E := fun z => z.val.1
  have hp : IsLocalHomeomorph p := by
    apply regular_isLocalHomeomorph_fst hU (fun z _ => (P.analytic_eval (n + 1) z).contDiffAt)
    intro z hz
    have h := ((P.hasDerivAt n z.1 z.2).hasFDerivAt_equiv hz.1).fderiv
    change Function.Bijective (fderiv ℝ (P.eval (n + 1) z.1) z.2)
    rw [h]
    exact ContinuousLinearEquiv.bijective _
  apply Persists.unconditionally
  intro c t hct I hI
  let z : Z := ⟨(c, t), hct⟩
  have ht : {s : Z | s.val.2 ∈ I} ∈ 𝓝 z :=
    (continuous_snd.comp continuous_subtype_val).continuousAt hI
  filter_upwards [hp.isOpenMap.image_mem_nhds ht] with d hd
  obtain ⟨s, hs, rfl⟩ := hd
  exact ⟨s.val.2, hs, s.property⟩

/-- Common roots, with the second polynomial of exact degree `k`. -/
public def common (k n : ℕ) (x : E) (t : ℝ) :=
  Q.c k x ≠ 0 ∧ Q.eval (k + 1) x t = 0 ∧ P.eval n x t = 0

/-- Reduce a pair with one known degree to single polynomials bounded
by that degree. The degree of the other polynomial is unrestricted.
Pseudo-division shortens it one term at a time. Below the known degree,
either its last coefficient vanishes or the two polynomials can be swapped. -/
lemma persists_common (k : ℕ)
    (hs : ∀ j ≤ k, ∀ R : Coeff E, Persists (fun x t => R.eval (j + 1) x t = 0))
    (n : ℕ) : Persists (P.common Q k n) := by
  induction k using Nat.strong_induction_on generalizing P Q n with
  | h k ih =>
    induction n generalizing P with
    | zero =>
      apply ((hs k le_rfl Q).restrict_ne (Q.analytic k)).congr
      simp [common]
    | succ n ihn =>
      by_cases hk : k ≤ n
      · obtain ⟨R, hr, hr'⟩ := Q.exists_shift hk
        apply (ihn (P.cancelTop R n)).congr
        intro x t
        unfold common
        by_cases hq : Q.c k x = 0
        · simp [hq]
        by_cases ht : Q.eval (k + 1) x t = 0
        · simp [eval_cancelTop, hr, hr' x t ht, hq, ht]
        · simp [ht]
      · have hn : n < k := lt_of_not_ge hk
        have h₀ := (ihn P).restrict_zero (P.analytic n)
        have h₁ := (ih n hn Q P (fun j hj => hs j (hj.trans hn.le)) (k + 1)).restrict_ne
          (Q.analytic k)
        apply (h₀.union h₁).congr
        intro x t
        by_cases hp : P.c n x = 0
        · simp [common, P.eval_succ n, hp]
        · simp only [common, hp, false_and, false_or]
          tauto

/-- Real roots persist locally along finitely many analytic coefficient
loci, including at parameter values where the degree drops. -/
theorem persists_roots [FiniteDimensional ℝ E] (n : ℕ) :
    Persists (fun x t => P.eval (n + 1) x t = 0) := by
  induction n using Nat.strong_induction_on generalizing P with
  | h n ih =>
    cases n with
    | zero =>
      have hu : Persists (fun (_ : E) (_ : ℝ) => True) :=
        Persists.unconditionally fun _ t _ U hU =>
          Eventually.of_forall fun _ => ⟨t, mem_of_mem_nhds hU, trivial⟩
      apply (hu.restrict_zero (P.analytic 0)).congr
      simp [eval]
    | succ k =>
      have h₀ := (ih k (by omega) P).restrict_zero (P.analytic (k + 1))
      have h₁ := P.simple (k + 1)
      have h₂ := P.persists_common P.deriv k (fun j hj R => ih j (by omega) R) (k + 1 + 1)
      apply (h₀.union (h₁.union h₂)).congr
      intro x t
      by_cases hc : P.c (k + 1) x = 0
      · simp only [common, P.eval_succ (k + 1), hc, zero_mul, add_zero]
        tauto
      · have hd : P.deriv.c k x ≠ 0 := mul_ne_zero hc (Nat.cast_ne_zero.mpr (by omega))
        simp only [common, hc, false_and, false_or]
        tauto

end Coeff

public def monic (m : ℕ) : Coeff (Fin m → ℝ) where
  c k := if h : k < m then fun c => c ⟨k, h⟩ else fun _ => 1
  analytic k x := by
    split_ifs with h
    · exact (ContinuousLinearMap.proj (R := ℝ) (⟨k, h⟩ : Fin m)).analyticAt x
    · exact analyticAt_const

lemma eval_monic (m : ℕ) (c : Fin m → ℝ) (t : ℝ) :
    (monic m).eval (m + 1) c t = t ^ m + ∑ i : Fin m, c i * t ^ i.val := by
  rw [Coeff.eval_succ, Coeff.eval, ← Fin.sum_univ_eq_sum_range]
  simp [monic, add_comm]

end

end WeierstrassPoly

/-- Along one of finitely many analytic coefficient loci through its
coefficient tuple, every real root of a monic polynomial persists. -/
theorem monic_root_survival (m : ℕ) :
    ∃ (n : ℕ) (g : Fin n → (Fin m → ℝ) → ℝ), (∀ i z, AnalyticAt ℝ (g i) z) ∧
      ∀ c t, t ^ m + ∑ i : Fin m, c i * t ^ i.val = 0 →
        ∃ i, g i c = 0 ∧ ∀ U ∈ 𝓝 t, ∀ᶠ d in 𝓝 c, g i d = 0 →
          ∃ s ∈ U, s ^ m + ∑ j : Fin m, d j * s ^ j.val = 0 := by
  classical
  obtain ⟨S, hS, hs⟩ := (WeierstrassPoly.monic m).persists_roots m
  simp_rw [WeierstrassPoly.eval_monic] at hs
  let e := Fintype.equivFin ↥S
  refine ⟨Fintype.card ↥S, fun j => (e.symm j).val, fun j => hS _ (e.symm j).property, ?_⟩
  intro c t hct
  obtain ⟨g, hg, hgc, hgt⟩ := hs c t hct
  refine ⟨e ⟨g, hg⟩, ?_⟩
  simpa only [Equiv.symm_apply_apply] using And.intro hgc hgt

/-- A fixed monic polynomial has finitely many real roots. -/
theorem finite_monic_roots {m : ℕ} (c : Fin m → ℝ) :
    {t : ℝ | t ^ m + ∑ i : Fin m, c i * t ^ i.val = 0}.Finite := by
  let p : Polynomial ℝ := Polynomial.X ^ m + ∑ i : Fin m, Polynomial.monomial i.val (c i)
  have hc : p.coeff m = 1 := by
    have hi (i : Fin m) : (Polynomial.monomial i.val (c i)).coeff m = 0 := by
      simp [Polynomial.coeff_monomial, i.isLt.ne]
    simp [p, Polynomial.finsetSum_coeff, hi]
  have hp : p ≠ 0 := by intro h; simp [h] at hc
  have he (t : ℝ) : p.eval t = t ^ m + ∑ i : Fin m, c i * t ^ i.val := by
    simp [p, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
  simpa only [Polynomial.IsRoot, he] using Polynomial.finite_setOfPred_isRoot hp

end Hilbert16
end -- module Hilbert16.WeierstrassPoly

section -- module Hilbert16.AnalyticZeros



/-!
# Isolated real analytic zeros in finite dimension

Choose a regular direction and use Weierstrass preparation. A real
root persists on at least one of finitely many coefficient strata.
An isolated zero therefore projects to an isolated zero of the
corresponding stratum equation. This decreases the ambient dimension.
-/

noncomputable section
open Set Filter Function
open scoped Topology

namespace Hilbert16

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

private def polynomialLift {m : ℕ} (c : E → Fin m → ℝ) (z : E × ℝ) : ℝ :=
  z.2 ^ m + ∑ i : Fin m, c z.1 i * z.2 ^ i.val

omit [FiniteDimensional ℝ E] in
private theorem finiteNear_monic {m : ℕ} {c : E → Fin m → ℝ} {a : E}
    (hc : AnalyticAt ℝ c a)
    (hind : ∀ f : E → ℝ, AnalyticAt ℝ f a → FiniteNear (isolatedZeros f) a) :
    FiniteNear (isolatedZeros (polynomialLift c)) (a,0) := by
  obtain ⟨n,g,hg,hp⟩ := monic_root_survival m
  have hx (x : E) (t : ℝ) (hcont : ContinuousAt c x)
      (hi : (x,t) ∈ isolatedZeros (polynomialLift c)) :
      ∃ i, x ∈ isolatedZeros (g i ∘ c) := by
    obtain ⟨U,hu,V,hv,hUV⟩ := mem_nhds_prod_iff.mp hi.2
    obtain ⟨i,h₀,hs⟩ := hp (c x) t hi.1
    refine ⟨i,h₀,?_⟩
    filter_upwards [hu, hcont.tendsto.eventually (hs V hv)] with y hy hy' he
    obtain ⟨s,hs',hys⟩ := hy' he
    have heq : (y,s) = (x,t) := hUV ⟨hy,hs'⟩ hys
    exact congrArg Prod.fst heq
  choose S hS hs using (show ∀ i, FiniteNear (isolatedZeros (g i ∘ c)) a from
    fun i => hind _ ((hg i _).comp hc))
  let K := ⋃ i, S i
  have hK : K.Finite := finite_iUnion hS
  let T := fun x : E => {t : ℝ | polynomialLift c (x,t) = 0}
  have hT (x : E) : (T x).Finite := finite_monic_roots (c x)
  refine ⟨⋃ x ∈ K, {x} ×ˢ T x, hK.biUnion (fun x _ => (finite_singleton x).prod (hT x)), ?_⟩
  have he : ∀ᶠ x in 𝓝 a, ∀ i, x ∈ isolatedZeros (g i ∘ c) → x ∈ S i :=
    eventually_all.mpr hs
  have hf : Tendsto (Prod.fst : E × ℝ → E) (𝓝 (a,0)) (𝓝 a) := continuous_fst.continuousAt
  filter_upwards [hf.eventually he, hf.eventually hc.eventually_analyticAt] with z hz hz' h0
  obtain ⟨i,hi⟩ := hx z.1 z.2 hz'.continuousAt h0
  exact mem_iUnion₂.mpr ⟨z.1, mem_iUnion_of_mem i (hz i hi), rfl, h0.1⟩

private theorem finiteNear_succ {f : E × ℝ → ℝ} (hf : AnalyticAt ℝ f 0)
    (hind : ∀ g : E → ℝ, AnalyticAt ℝ g 0 → FiniteNear (isolatedZeros g) 0) :
    FiniteNear (isolatedZeros f) 0 := by
  by_cases hz : f =ᶠ[𝓝 0] 0
  · exact finiteNear_zero f hz
  obtain ⟨e,he⟩ := WeierstrassCoordinates.vertical_germ hf hz
  have ha : AnalyticAt ℝ (f ∘ e) (0,0) :=
    hf.comp_of_eq (e.toContinuousLinearMap.analyticAt _) e.map_zero
  obtain ⟨m,c,u,hc,_,hu,hu',heq⟩ := exists_weierstrass ha he
  have he' : ∀ᶠ z in 𝓝 ((0,0) : E × ℝ), (f ∘ e) z = 0 ↔ polynomialLift c z = 0 := by
    filter_upwards [heq, hu.continuousAt.eventually_ne hu'] with z hz hn
    rw [hz, mul_eq_zero, or_iff_left hn]
    rfl
  have H := finiteNear_of_homeo e.toHomeomorph f 0
    (finiteNear_of_germ he' (finiteNear_monic hc hind))
  change FiniteNear _ (e 0) at H
  rwa [map_zero] at H

theorem analytic_scalar_finiteNear {f : E → ℝ} {a : E} (hf : AnalyticAt ℝ f a) :
    FiniteNear (isolatedZeros f) a := by
  generalize hn : Module.finrank ℝ E = n
  induction n generalizing E with
  | zero =>
    have : Subsingleton E := Module.finrank_zero_iff.mp hn
    exact ⟨{a}, finite_singleton _, .of_forall fun _ _ => Subsingleton.elim _ _⟩
  | succ n ih =>
    let e : ((Fin n → ℝ) × ℝ) ≃L[ℝ] E := ContinuousLinearEquiv.ofFinrankEq (by
      rw [Module.finrank_prod, hn]
      simp)
    let v := e.toHomeomorph.trans (Homeomorph.addLeft a)
    have he : v 0 = a := by change a + e 0 = a; simp
    have ha : AnalyticAt ℝ v 0 := analyticAt_const.add (e.toContinuousLinearMap.analyticAt _)
    have hg := finiteNear_succ (hf.comp_of_eq ha he) (fun _ hp => ih hp (by simp))
    exact he ▸ finiteNear_of_homeo v f 0 hg

theorem analytic_finiteNear {f : E → F} {a : E} (hf : AnalyticAt ℝ f a) :
    FiniteNear (isolatedZeros f) a := by
  have he : ∀ᶠ z in 𝓝 a, f z = 0 ↔ Domain.quad (f z) = 0 := by
    filter_upwards [] with z
    simp [Domain.quad]
  exact finiteNear_of_germ he (analytic_scalar_finiteNear ((Domain.analytic_quad _).comp hf))

end Hilbert16
end
end -- module Hilbert16.AnalyticZeros

section -- module Hilbert16.Assembly.Intersection



/-! # Simultaneous margins for finitely many admissible domains (§13.6) -/

open Set Filter Function
open scoped Topology

namespace Hilbert16.Domain

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ι : Type} [Fintype ι]

public def whole : Domain E where
  U := univ
  isOpen := isOpen_univ
  size := 0
  g := Fin.elim0
  positive i := Fin.elim0 i
  analytic i := Fin.elim0 i
  complete := by simp

public def all (D : ι → Domain E) : Domain E := by
  classical
  let B := Σ i, Fin (D i).size
  let k := (Fintype.equivFin B).symm
  let g := fun j => (D (k j).fst).g (k j).snd
  refine ⟨⋂ i, (D i).U, isOpen_iInter_of_finite fun i => (D i).isOpen,
    Fintype.card B,g,fun j x hx => (D _).positive _ x (mem_iInter.mp hx _),
    fun j x hx => (D _).analytic _ x (mem_iInter.mp hx _),?_⟩
  intro δ hδ
  have h : {x | x ∈ ⋂ i, (D i).U ∧ ∀ j, δ ≤ g j x} =
      ⋂ i, {x | x ∈ (D i).U ∧ ∀ j, δ ≤ (D i).g j x} := by
    ext x
    simp only [mem_ofPred_eq,mem_iInter]
    constructor
    · rintro ⟨hx,hg⟩ i
      refine ⟨hx i,fun j => ?_⟩
      obtain ⟨l,hl⟩ := k.surjective ⟨i,j⟩
      have hv := hg l
      unfold g at hv
      rw [hl] at hv
      exact hv
    intro hx
    exact ⟨fun i => (hx i).1,fun j => (hx _).2 _⟩
  rw [h]
  exact isClosed_iInter fun i => (D i).complete δ hδ

theorem mem_all (D : ι → Domain E) (x : E) : x ∈ (all D).U ↔ ∀ i, x ∈ (D i).U :=
  mem_iInter

end
end Hilbert16.Domain
end -- module Hilbert16.Assembly.Intersection

section -- module Hilbert16.Rank.Cyclic



/-!
# Linearization of a cyclic mismatch (Proposition 13.46)

There are k+1 cuts. This convention includes the one-link case.
Invertibility follows by transporting a kernel vector once around
the cycle, without expanding a determinant.
-/

open Set Filter Function
open scoped Topology ContDiff

namespace Hilbert16.Cyclic

noncomputable section

public abbrev Rows (k : ℕ) := Fin (k+1) → ℝ

variable {k : ℕ}

private theorem last_eq (h : Fin k → ℝ) (x : Rows k)
    (he : ∀ i : Fin k, x i.succ = h i * x i.castSucc) :
    x (Fin.last k) = (∏ i, h i) * x 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have he' := ih (fun i => h i.castSucc) (fun i => x i.castSucc) (fun i => he i.castSucc)
    have he'' := he (Fin.last k)
    rw [Fin.prod_univ_castSucc]
    change x (Fin.last (k+1)) = _ at he''
    rw [he'',he']
    change _ * (_ * x 0) = _ * _ * x 0
    ac_rfl

theorem kernel_zero (h x : Rows k) (hp : ∏ i, h i ≠ 1)
    (he : ∀ i, x (finRotate (k+1) i) = h i * x i) : x = 0 := by
  have he' (i : Fin k) : x i.succ = h i.castSucc * x i.castSucc := by
    have hh : finRotate (k+1) i.castSucc = i.succ := finRotate_of_lt i.isLt
    simpa only [hh] using he i.castSucc
  have hz : x 0 = 0 := by
    have H := he (Fin.last k)
    rw [finRotate_last,last_eq _ x he'] at H
    by_contra hn
    apply hp
    apply mul_right_cancel₀ hn
    rw [one_mul,Fin.prod_univ_castSucc,mul_comm _ (h (Fin.last k)),mul_assoc]
    exact H.symm
  funext i
  change x i = 0
  induction i using Fin.induction with
  | zero => exact hz
  | succ i ih => rw [he',ih,mul_zero]

public def mismatch (H : Fin (k+1) → ℝ → ℝ) (r : Rows k) (i : Fin (k+1)) :=
  H i (r i) - r (finRotate (k+1) i)

variable {H : Fin (k+1) → ℝ → ℝ}

theorem zero (h₀ : ∀ i, H i 0 = 0) : mismatch H 0 = 0 := by
  ext; simp [mismatch,h₀]

theorem analytic (ha : ∀ i, AnalyticAt ℝ (H i) 0) : AnalyticAt ℝ (mismatch H) 0 := by
  let pr := fun i : Fin (k+1) => (ContinuousLinearMap.proj i : Rows k →L[ℝ] ℝ)
  exact analyticAt_pi_iff.mpr fun i =>
    ((ha i).comp_of_eq ((pr i).analyticAt _) rfl).sub ((pr _).analyticAt _)

theorem derivative (ha : ∀ i, AnalyticAt ℝ (H i) 0) (x : Rows k) (i : Fin (k+1)) :
    fderiv ℝ (mismatch H) 0 x i = deriv (H i) 0 * x i - x (finRotate (k+1) i) := by
  let pr := fun i : Fin (k+1) => (ContinuousLinearMap.proj i : Rows k →L[ℝ] ℝ)
  have hl := (pr i).hasFDerivAt.comp 0 (analytic ha).differentiableAt.hasFDerivAt
  have hr := (((ha i).differentiableAt.hasDerivAt.hasFDerivAt.comp (0:Rows k)
    (pr i).hasFDerivAt).sub (pr (finRotate (k+1) i)).hasFDerivAt)
  have he := congrArg (fun L : Rows k →L[ℝ] ℝ => L x) (hl.unique hr)
  simpa [pr,mul_comm] using he

theorem bijective (ha : ∀ i, AnalyticAt ℝ (H i) 0) (hp : ∏ i, deriv (H i) 0 ≠ 1) :
    Bijective (fderiv ℝ (mismatch H) 0) := by
  let L := fderiv ℝ (mismatch H) 0
  have hi : Injective L := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    apply kernel_zero _ x hp
    intro i
    have he := derivative ha x i
    change L x i = _ at he
    rw [hx] at he
    exact (sub_eq_zero.mp he.symm).symm
  exact ⟨hi,LinearMap.surjective_of_injective (f := L.toLinearMap) hi⟩

theorem isolated (ha : ∀ i, AnalyticAt ℝ (H i) 0) (h₀ : ∀ i, H i 0 = 0)
    (hp : ∏ i, deriv (H i) 0 ≠ 1) : ∀ᶠ r in 𝓝 (0:Rows k), mismatch H r = 0 → r = 0 := by
  let L := fderiv ℝ (mismatch H) 0
  let e := (LinearEquiv.ofBijective L.toLinearMap (bijective ha hp)).toContinuousLinearEquiv
  have hf : HasFDerivAt (mismatch H) (e : Rows k →L[ℝ] Rows k) 0 :=
    (analytic ha).differentiableAt.hasFDerivAt
  have he := ((analytic ha).contDiffAt (n := 1)).hasStrictFDerivAt' hf one_ne_zero
  have h := he.eventually_left_inverse
  filter_upwards [h] with r hr hz
  rw [← hr,hz]
  simpa only [zero h₀] using h.self_of_nhds

end
end Hilbert16.Cyclic
end -- module Hilbert16.Rank.Cyclic

section -- module Hilbert16.Rotation.Basic



/-!
# Hyperbolic periodic orbits and rotated fields (§§1.1 and 3.3)

The return is witnessed by analytic trajectories from a transverse
straight section. The no-early-hit condition holds on a whole local
section, uniformly for nearby initial points.
-/

namespace Hilbert16

open Dulac Set Filter Function
open scoped Topology

noncomputable section

/-- Hyperbolicity on a section, with orbits counted by image. -/
public def IsHyperbolicOrbit (X : Plane → Plane) (C : Set Plane) : Prop :=
  IsPeriodicOrbit X C ∧
  ∃ (x v : Plane) (r : ℝ) (ψ : ℝ × ℝ → Plane) (τ ret : ℝ → ℝ),
    let σ := fun s : ℝ => x + s • v
    det (X (σ r)) v ≠ 0 ∧
    ret r = r ∧ AnalyticAt ℝ ret r ∧ deriv ret r ≠ 1 ∧
    C = (fun t => ψ (r,t)) '' Ico 0 (τ r) ∧
    (∀ᶠ a in 𝓝 r, Travels X σ ψ τ a ∧ ψ (a,τ a) = σ (ret a)) ∧
    (∀ᶠ p in 𝓝 (r,r), ∀ t ∈ Ioo 0 (τ p.1), ψ (p.1,t) ≠ σ p.2)

namespace Rotation

public def J (z : Plane) : Plane := (-z.2,z.1)

/-- Vμ = V + μJV. -/
public def rotate (X : Plane → Plane) (μ : ℝ) (z : Plane) : Plane :=
  X z + μ • J (X z)

@[simp] theorem rotate_zero (X : Plane → Plane) : rotate X 0 = X := by
  funext z
  simp [rotate]

theorem analytic_rotate {X : Plane → Plane} (ha : AnalyticOnNhd ℝ X univ)
    (p : ℝ × Plane) : AnalyticAt ℝ (fun q : ℝ × Plane => rotate X q.1 q.2) p := by
  have h : AnalyticAt ℝ (fun q : ℝ × Plane => X q.2) p :=
    (ha _ (mem_univ _)).comp analyticAt_snd
  exact h.add (analyticAt_fst.smul (((analyticAt_snd.comp h).neg).prod (analyticAt_fst.comp h)))

theorem rotate_polynomial (P Q : Poly) (μ : ℝ) :
    rotate (field P Q) μ = field (P - MvPolynomial.C μ * Q) (Q + MvPolynomial.C μ * P) := by
  funext z
  ext <;> simp [rotate,field,Dulac.eval,J,sub_eq_add_neg]

theorem rotate_degree {P Q : Poly} {d : ℕ} (hp : P.totalDegree ≤ d) (hq : Q.totalDegree ≤ d)
    (μ : ℝ) :
    (P - MvPolynomial.C μ * Q).totalDegree ≤ d ∧
      (Q + MvPolynomial.C μ * P).totalDegree ≤ d := by
  open MvPolynomial in
  have hm (R : Poly) : (C μ * R).totalDegree ≤ R.totalDegree := by
    simpa using totalDegree_mul (C μ) R
  exact ⟨(totalDegree_sub _ _).trans (max_le hp ((hm Q).trans hq)),
    (totalDegree_add _ _).trans (max_le hq ((hm P).trans hp))⟩

theorem sqnorm_pos {v : Plane} (hv : v ≠ 0) : 0 < v.1 ^ 2 + v.2 ^ 2 := by
  by_cases hx : v.1 = 0
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _)
      (sq_pos_of_ne_zero (fun hy => hv (Prod.ext hx hy)))
  exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg _)

theorem det_J_pos {u : Plane} (hu : u ≠ 0) : 0 < det u (J u) := by
  simpa [det,J,pow_two] using sqnorm_pos hu

public def point (x v : Plane) (r : ℝ) : Plane := x + r • v

@[simp] theorem point_zero (x v : Plane) : point x v 0 = x := by simp [point]

theorem point_injective {x v : Plane} (hv : v ≠ 0) : Injective (point x v) :=
  fun _ _ h => smul_left_injective ℝ hv (add_left_cancel h)

theorem point_analytic (x v : Plane) (r : ℝ) : AnalyticAt ℝ (point x v) r :=
  analyticAt_const.add (analyticAt_id.smul analyticAt_const)

public def coord (x v z : Plane) :=
  ((z.1 - x.1) * v.1 + (z.2 - x.2) * v.2) / (v.1 ^ 2 + v.2 ^ 2)

theorem coord_analytic (x v z : Plane) : AnalyticAt ℝ (coord x v) z :=
  (((analyticAt_fst.sub analyticAt_const).mul analyticAt_const).add
    ((analyticAt_snd.sub analyticAt_const).mul analyticAt_const)).mul analyticAt_const

theorem det_point (x v : Plane) (r : ℝ) : det (point x v r) v = det x v := by
  simp [det,point]
  ring

theorem point_coord {x v z : Plane} (hv : v ≠ 0) (h : det z v = det x v) :
    point x v (coord x v z) = z := by
  have hd := (sqnorm_pos hv).ne'
  unfold det at h
  apply Prod.ext <;> simp [point,coord] <;> field_simp
  · linear_combination -v.2 * h
  · linear_combination v.1 * h

theorem det_deriv {u w : ℝ → Plane} {u' w' : Plane} {t : ℝ}
    (hu : HasDerivAt u u' t) (hw : HasDerivAt w w' t) :
    HasDerivAt (fun s => det (u s) (w s)) (det u' (w t) + det (u t) w') t := by
  refine ((hu.hasFDerivAt.fst.hasDerivAt.mul hw.hasFDerivAt.snd.hasDerivAt).sub (hu.hasFDerivAt.snd.hasDerivAt.mul hw.hasFDerivAt.fst.hasDerivAt)).congr_deriv ?_
  simp [det]
  ring

end Rotation
end
end Hilbert16
end -- module Hilbert16.Rotation.Basic

section -- module Hilbert16.Rotation.Variation



/-!
# Transverse variation under rotation (§3.3, Step 1)

The signed area of the velocity and the parameter variation starts at
zero. After multiplication by the integrating factor for minus the
divergence, its derivative is strictly positive.
-/

open Dulac Set Filter Function
open scoped Topology ContDiff

namespace Hilbert16.Rotation

noncomputable section

public def trace (M : Plane →L[ℝ] Plane) : ℝ := (M (1,0)).1 + (M (0,1)).2

theorem det_trace (M : Plane →L[ℝ] Plane) (u w : Plane) :
    det (M u) w + det u (M w) = trace M * det u w := by
  have he (v : Plane) : M v = v.1 • M (1,0) + v.2 • M (0,1) := by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    ext <;> simp
  rw [he u,he w]
  simp [trace,det]
  ring

variable {X : Plane → Plane} {u : Plane × ℝ → Plane} {t : ℝ}

public def variation (u : Plane × ℝ → Plane) (t : ℝ) :=
  fderiv ℝ u (0,t) ((0,1),0)

/-- Differentiation of the equation in the parameter direction.
The two second derivatives commute by analyticity. -/
theorem variation_deriv (hX : DifferentiableAt ℝ X (u (0,t)))
    (hu : ∀ᶠ q in 𝓝 (0 : Plane), AnalyticAt ℝ u (q,t) ∧
      HasDerivAt (fun s => u (q,s)) (rotate X q.2 (u (q,t))) t) :
    HasDerivAt (variation u) (fderiv ℝ X (u (0,t)) (variation u t) + J (X (u (0,t)))) t := by
  have h := hu.self_of_nhds.1
  let K (w x : Plane × ℝ) := fderiv ℝ u x w
  have hK (w : Plane × ℝ) : HasFDerivAt (K w)
      ((ContinuousLinearMap.apply ℝ Plane w).comp (fderiv ℝ (fderiv ℝ u) (0,t))) (0,t) :=
    (ContinuousLinearMap.apply ℝ Plane w).hasFDerivAt.comp _ h.fderiv.differentiableAt.hasFDerivAt
  let c := fun μ : ℝ => ((0,μ) : Plane)
  have hc : HasDerivAt c (0,1) 0 := (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
  have hk := hc.prodMk (hasDerivAt_const 0 t)
  have he : (fun μ => K (0,1) (c μ,t)) =ᶠ[𝓝 0] (fun μ => rotate X μ (u (c μ,t))) :=
    (hc.continuousAt.tendsto.eventually hu).mono fun _ h =>
      (Dulac.Periodic.time_derivative h.1.differentiableAt).unique h.2
  have h₁ := (hK (0,1)).comp_hasDerivAt_of_eq 0 hk rfl
  have hz : HasDerivAt (fun μ => X (u (c μ,t))) (fderiv ℝ X (u (0,t)) (variation u t)) 0 :=
    (hX.hasFDerivAt.comp _ h.differentiableAt.hasFDerivAt).comp_hasDerivAt_of_eq 0 hk rfl
  have hj : DifferentiableAt ℝ (fun μ => J (X (u (c μ,t)))) 0 :=
    hz.differentiableAt.snd.neg.prodMk hz.differentiableAt.fst
  have h₂ : HasDerivAt (fun μ => rotate X μ (u (c μ,t)))
      (fderiv ℝ X (u (0,t)) (variation u t) + J (X (u (0,t)))) 0 := by
    refine (hz.add ((hasDerivAt_id' 0).smul hj.hasDerivAt)).congr_deriv ?_
    simp [c,show ((0,0) : Plane) = 0 from rfl]
  have hv := h₁.unique (h₂.congr_of_eventuallyEq he)
  have ht := (hK ((0,1),0)).comp_hasDerivAt t ((hasDerivAt_const t (0:Plane)).prodMk (hasDerivAt_id' t))
  refine ht.congr_deriv ?_
  exact ((h.contDiffAt (n := ω)).isSymmSndFDerivAt_of_omega (0,1) ((0,1),0)).trans hv

theorem det_variation_pos {γ : ℝ → Plane} {T : ℝ}
    (hT : 0 < T) (hX : AnalyticOnNhd ℝ X univ)
    (hγ : ∀ t, HasDerivAt γ (X (γ t)) t) (hn : ∀ t, X (γ t) ≠ 0)
    (href : ∀ t ∈ Icc 0 T, u (0,t) = γ t)
    (hu : ∀ t ∈ Icc 0 T, ∀ᶠ q in 𝓝 (0 : Plane), AnalyticAt ℝ u (q,t) ∧
      HasDerivAt (fun s => u (q,s)) (rotate X q.2 (u (q,t))) t)
    (h₀ : variation u 0 = 0) : 0 < det (X (γ T)) (variation u T) := by
  let v := fun t => X (γ t)
  let w := fun t => det (v t) (variation u t)
  let a := fun t => trace (fderiv ℝ X (γ t))
  have ha : Continuous a := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have hd := (hX _ (mem_univ (γ t))).fderiv.continuousAt.comp (hγ t).continuousAt
    exact (hd.clm_apply continuousAt_const).fst.add (hd.clm_apply continuousAt_const).snd
  let z := fun t => ∫ s in 0..t, a s
  have hz (t : ℝ) : HasDerivAt z (a t) t :=
    intervalIntegral.integral_hasDerivAt_right (ha.intervalIntegrable 0 t)
      ha.aestronglyMeasurable.stronglyMeasurableAtFilter ha.continuousAt
  have hw (t) (ht : t ∈ Icc 0 T) : HasDerivAt w (a t * w t + det (v t) (J (v t))) t := by
    have hd := (hX _ (mem_univ (γ t))).differentiableAt.hasFDerivAt.comp_hasDerivAt t (hγ t)
    have du := variation_deriv (hX _ (mem_univ (u (0,t)))).differentiableAt (hu t ht)
    rw [href t ht] at du
    refine (det_deriv hd du).congr_deriv ?_
    have he := det_trace (fderiv ℝ X (γ t)) (v t) (variation u t)
    simp only [v,w,a,comp_apply,det,Prod.fst_add,Prod.snd_add] at he ⊢
    linear_combination he
  let W := fun t => Real.exp (-z t) * w t
  have hW (t) (ht : t ∈ Icc 0 T) : HasDerivAt W (Real.exp (-z t) * det (v t) (J (v t))) t :=
    (((hz t).neg.exp).mul (hw t ht)).congr_deriv (by simp only [Pi.neg_apply]; ring)
  have hm : StrictMonoOn W (Icc 0 T) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun t ht => (hW t ht).continuousAt.continuousWithinAt)
      (fun t ht => by rw [(hW t (interior_subset ht)).deriv]; exact mul_pos (Real.exp_pos _) (det_J_pos (hn t)))
  have hp := hm (left_mem_Icc.mpr hT.le) (right_mem_Icc.mpr hT.le) hT
  rw [show W 0 = 0 by simp [W,w,h₀,det]] at hp
  exact pos_of_mul_pos_right hp (Real.exp_pos _).le

end
end Hilbert16.Rotation
end -- module Hilbert16.Rotation.Variation

section -- module Hilbert16.Rank.Flux



/-!
# Section multipliers on a periodic orbit

Split the primitive of the divergence into its linear drift and
a periodic potential. The potential is single-valued on the orbit.
The resulting weighted area formula works for every positive-time
passage along the orbit, in arbitrary transverse coordinates.
-/

open Dulac Set Filter Function
open scoped Topology

namespace Hilbert16.Holonomy

noncomputable section

variable {X : Plane → Plane} {C : Set Plane}

public def divg (X : Plane → Plane) (z : Plane) := Rotation.trace (fderiv ℝ X z)

public structure Density (X : Plane → Plane) (C : Set Plane) where
  mean : ℝ
  potential : Plane → ℝ
  γ : ℝ → Plane
  ode : ∀ t, HasDerivAt γ (X (γ t)) t
  covers : range γ = C
  law : ∀ t, HasDerivAt (fun s => potential (γ s)) (divg X (γ t) - mean) t

theorem density (ha : AnalyticOnNhd ℝ X univ) (hp : IsPeriodicOrbit X C) : Nonempty (Density X C) := by
  obtain ⟨γ,hγ,hper,hn,he⟩ := hp
  have hγ' := continuous_iff_continuousAt.mpr fun t => (hγ t).continuousAt
  obtain ⟨T,hT,hp⟩ := periods_eq_zmultiples hγ' hn hper
  have hper' : Periodic γ T := show T ∈ periods γ from hp.symm ▸ AddSubgroup.mem_zmultiples T
  let a := fun t => divg X (γ t)
  have hc : Continuous a := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have hd := (ha _ (mem_univ (γ t))).fderiv.continuousAt.comp (hγ t).continuousAt
    exact (hd.clm_apply continuousAt_const).fst.add (hd.clm_apply continuousAt_const).snd
  let z := fun t => ∫ s in 0..t, a s
  have hz (t) : HasDerivAt z (a t) t :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  let m := z T / T
  let b := fun t => z t - m*t
  have hb (t) : HasDerivAt b (a t - m) t := by
    exact ((hz t).sub ((hasDerivAt_id' t).const_mul m)).congr_deriv (by rw [mul_one])
  have hpb : Periodic b T := by
    let u := fun t => b (t+T) - b t
    have hu (t) : HasDerivAt u 0 t := by
      refine (((hb (t+T)).comp t ((hasDerivAt_id' t).add_const T)).sub (hb t)).congr_deriv ?_
      simp [a,hper' t]
    intro t
    have h := is_const_of_deriv_eq_zero (fun s => (hu s).differentiableAt) (fun s => (hu s).deriv) t 0
    have h₀ : u 0 = 0 := by simp [u,b,m,div_mul_cancel₀ _ hT.ne',z]
    exact sub_eq_zero.mp (h.trans h₀)
  have hd {s t : ℝ} (h : γ s = γ t) : b s = b t := by
    have h' := (solution_eq_iff_period (ha.contDiff (n := 1)).locallyLipschitz hγ s t).mp h
    rw [hp,AddSubgroup.mem_zmultiples_iff] at h'
    obtain ⟨n,hn⟩ := h'
    simpa only [hn,add_sub_cancel] using hpb.zsmul n t
  let f := fun x => b (invFun γ x)
  have hf : (fun t => f (γ t)) = b := funext fun _ => hd apply_invFun_apply
  exact ⟨⟨m,f,γ,hγ,he,fun t => by rw [hf]; exact hb t⟩⟩

namespace Density

variable (D : Density X C) {σ β : ℝ → Plane} {ψ : Plane → Plane}
  {H τ : ℝ → ℝ} {r : ℝ}

public def factor (σ : ℝ → Plane) (r : ℝ) :=
  det (X (σ r)) (deriv σ r) * Real.exp (-D.potential (σ r))

theorem factor_ne (h : det (X (σ r)) (deriv σ r) ≠ 0) : D.factor σ r ≠ 0 :=
  mul_ne_zero h (Real.exp_ne_zero _)

/-- Liouville's formula with the oriented section factors retained. -/
theorem flux (ha : AnalyticOnNhd ℝ X univ) (hm : σ r ∈ C)
    (hH : DifferentiableAt ℝ H r) (hβ : DifferentiableAt ℝ β (H r))
    (h : ∀ᶠ s in 𝓝 r, Travels X σ ψ τ s ∧ ψ (s,τ s) = β (H s)) :
    deriv H r * D.factor β (H r) = Real.exp (D.mean*τ r) * D.factor σ r := by
  obtain ⟨c,hc⟩ := D.covers.symm.subset hm
  obtain ⟨hr,he⟩ := h.self_of_nhds
  have h₀ := left_mem_Icc.mpr hr.pos.le
  have h₁ := right_mem_Icc.mpr hr.pos.le
  let γ := fun t => D.γ (t+c)
  have hd (t) : HasDerivAt γ (X (γ t)) t := solution_shift D.ode c t
  have heq (t) (ht : t ∈ Icc 0 (τ r)) : γ t = ψ (r,t) := by
    let F := fun p : ℝ × Plane => X p.2
    have ha' (z) : AnalyticAt ℝ F (0,z) := (ha _ (mem_univ z)).comp_of_eq analyticAt_snd rfl
    exact GermFlow.Solution.unique (F := F) (c := 0)
      (fun s _ => ⟨hd s,ha' _⟩) (fun s hs => ⟨hr.ode s hs,ha' _⟩)
      (by simp [γ,hc,hr.start]) ht
  let A := fun t => D.potential (γ t) + D.mean*t
  have hA (t) : HasDerivAt A (divg X (γ t)) t := by
    refine (((D.law (t+c)).comp t ((hasDerivAt_id' t).add_const c)).add
      ((hasDerivAt_id' t).const_mul D.mean)).congr_deriv ?_
    simp [γ]
  let v := fun t => X (γ t)
  let w := Dulac.Periodic.variation ψ r 1
  let f := fun t => det (v t) (w t) * Real.exp (-A t)
  have hv (t) : HasDerivAt v (fderiv ℝ X (γ t) (v t)) t :=
    (ha _ (mem_univ _)).differentiableAt.hasFDerivAt.comp_hasDerivAt t (hd t)
  have hw (t) (ht : t ∈ Ioo 0 (τ r)) : HasDerivAt w (fderiv ℝ X (γ t) (w t)) t := by
    rw [heq _ (Ioo_subset_Icc_self ht)]
    apply Dulac.Periodic.variation_derivative 1 (ha _ (mem_univ _)).differentiableAt
    filter_upwards [h,hr.time.continuousAt (Ioi_mem_nhds ht.2)] with s hs hts
    exact ⟨hs.1.analytic _ ⟨ht.1.le,hts.le⟩,hs.1.ode _ ⟨ht.1.le,hts.le⟩⟩
  have hf (t) (ht : t ∈ Ioo 0 (τ r)) : HasDerivAt f 0 t := by
    refine ((Rotation.det_deriv (hv t) (hw t ht)).mul (hA t).neg.exp).congr_deriv ?_
    rw [Rotation.det_trace]
    unfold divg
    ring
  have hcon : ContinuousOn f (Icc 0 (τ r)) := by
    intro t ht
    have hw' : ContinuousAt w t :=
      (((hr.analytic _ ht).fderiv.continuousAt.comp_of_eq
        (continuousAt_const.prodMk continuousAt_id) rfl).clm_apply continuousAt_const)
    have hv' := (hv t).continuousAt
    exact (((hv'.fst.mul hw'.snd).sub (hv'.snd.mul hw'.fst)).mul
      (hA t).continuousAt.neg.rexp).continuousWithinAt
  have hconst : f (τ r) = f 0 := by
    obtain ⟨t,ht,hh⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) hr.pos hcon hf
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp hh.symm).resolve_right (by simpa using hr.pos.ne'))
  have hw₀ : w 0 = deriv σ r := by
    have hs := (hr.analytic 0 h₀).differentiableAt.hasFDerivAt.comp_hasDerivAt r
      ((hasDerivAt_id' r).prodMk (hasDerivAt_const r (0:ℝ)))
    exact (hs.congr_of_eventuallyEq (h.mono fun _ hs => hs.1.start.symm)).deriv.symm
  have hw₁ : w (τ r) + deriv τ r • v (τ r) = deriv H r • deriv β (H r) := by
    let L := fderiv ℝ ψ (r,τ r)
    have hh := (hr.analytic _ h₁).differentiableAt
    have hL : L (0,1) = v (τ r) := by
      rw [show v (τ r) = X (ψ (r,τ r)) from congrArg X (heq _ h₁)]
      exact (Dulac.Periodic.time_derivative hh).unique (hr.ode _ h₁)
    have hl := hh.hasFDerivAt.comp_hasDerivAt r ((hasDerivAt_id' r).prodMk hr.time.differentiableAt.hasDerivAt)
    have hEnd : (fun s => ψ (s,τ s)) =ᶠ[𝓝 r] β ∘ H := h.mono fun _ h => h.2
    have he' : L (1,deriv τ r) = deriv H r • deriv β (H r) :=
      hl.unique ((hβ.hasDerivAt.scomp r hH.hasDerivAt).congr_of_eventuallyEq hEnd)
    rw [show ((1,deriv τ r):Plane) = (1,0) + deriv τ r • (0,1) by simp,map_add,map_smul,hL] at he'
    exact he'
  have det₁ : det (v (τ r)) (w (τ r)) = deriv H r * det (v (τ r)) (deriv β (H r)) := by
    have e := congrArg (fun x => det (v (τ r)) x) hw₁
    simp [det] at e ⊢
    linear_combination e
  have hstart := (heq _ h₀).trans hr.start
  have hend := (heq _ h₁).trans he
  unfold f at hconst
  rw [hw₀,det₁] at hconst
  simp only [A,v,hstart,hend,mul_zero,add_zero] at hconst
  rw [neg_add_rev,Real.exp_add,Real.exp_neg] at hconst
  unfold factor
  field_simp at hconst
  linear_combination hconst

end Density
end
end Hilbert16.Holonomy
end -- module Hilbert16.Rank.Flux

section -- module Hilbert16.Rank.Multiplier



/-!
# Hyperbolicity and cyclic holonomy (Proposition 13.46, Step 1)

The area factors telescope at the cuts. The product of the
passage derivatives is the exponential of mean divergence
times total travel time. This avoids identifying Poincaré maps
on different transverse sections. It also allows a cycle to
be traversed more than once.
-/

open Dulac Set Filter Function
open scoped Topology

namespace Hilbert16.Holonomy

noncomputable section

variable {X : Plane → Plane} {C : Set Plane}

theorem Density.mean_ne_zero (D : Density X C) (ha : AnalyticOnNhd ℝ X univ)
    (hh : IsHyperbolicOrbit X C) : D.mean ≠ 0 := by
  obtain ⟨_,x,v,r,ψ,τ,H,htr,hfix,hH,hs,he,ht,_⟩ := hh
  let σ := Rotation.point x v
  have hm : σ r ∈ C := by
    rw [he]
    exact ⟨0,⟨le_rfl,ht.self_of_nhds.1.pos⟩,ht.self_of_nhds.1.start⟩
  have hσ (t) : HasDerivAt σ v t := by
    exact (((hasDerivAt_id' t).smul_const v).const_add x).congr_deriv (one_smul _ _)
  have hn : D.factor σ r ≠ 0 := D.factor_ne (by rw [(hσ r).deriv]; exact htr)
  have heq := D.flux ha hm hH.differentiableAt (hσ _).differentiableAt ht
  intro hz
  rw [hfix,hz,zero_mul,Real.exp_zero] at heq
  exact hs (mul_right_cancel₀ hn heq)

public def Density.reverse (D : Density X C) : Density (-X) C where
  mean := -D.mean
  potential := D.potential
  γ := fun t => D.γ (-t)
  covers := by
    apply Eq.trans _ D.covers
    ext x
    constructor
    · rintro ⟨t,ht⟩; exact ⟨-t,ht⟩
    rintro ⟨t,ht⟩
    exact ⟨-t,by simpa using ht⟩
  ode t := by
    refine ((D.ode (-t)).scomp t (hasDerivAt_id' t).neg).congr_deriv ?_
    simp
  law t := by
    refine ((D.law (-t)).comp t (hasDerivAt_id' t).neg).congr_deriv ?_
    simp [divg,Rotation.trace,fderiv_neg]
    ring

/-- A cyclic chain listed along the flow. For a chain listed
against the flow, use `-X`. -/
public structure Chain (X : Plane → Plane) (C : Set Plane) {k : ℕ} (H : Fin (k+1) → ℝ → ℝ) where
  σ : Fin (k+1) → ℝ → Plane
  ψ : Fin (k+1) → Plane → Plane
  τ : Fin (k+1) → ℝ → ℝ
  cut : ∀ i, σ i 0 ∈ C
  regular : ∀ i, DifferentiableAt ℝ (σ i) 0
  transverse : ∀ i, det (X (σ i 0)) (deriv (σ i) 0) ≠ 0
  analytic : ∀ i, AnalyticAt ℝ (H i) 0
  fixes : ∀ i, H i 0 = 0
  link : ∀ i, ∀ᶠ r in 𝓝 (0:ℝ), Travels X (σ i) (ψ i) (τ i) r ∧
    ψ i (r,τ i r) = σ (finRotate (k+1) i) (H i r)

namespace Chain

variable {k : ℕ} {H : Fin (k+1) → ℝ → ℝ}

theorem product (B : Chain X C H) (D : Density X C) (ha : AnalyticOnNhd ℝ X univ) :
    ∏ i, deriv (H i) 0 = Real.exp (D.mean * ∑ i, B.τ i 0) := by
  let g := fun i => D.factor (B.σ i) 0
  let ρ := finRotate (k+1)
  have he (i) : deriv (H i) 0 * g (ρ i) = Real.exp (D.mean * B.τ i 0) * g i := by
    have hh : DifferentiableAt ℝ (B.σ (ρ i)) (H i 0) := by rw [B.fixes]; exact B.regular _
    have h := D.flux ha (B.cut i) (B.analytic i).differentiableAt hh (B.link i)
    rw [B.fixes] at h
    exact h
  have hn : ∏ i, g i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => D.factor_ne (B.transverse i)
  apply mul_right_cancel₀ hn
  rw [Finset.mul_sum,Real.exp_sum]
  have hh : (∏ i, deriv (H i) 0 * g (ρ i)) = ∏ i, Real.exp (D.mean * B.τ i 0) * g i :=
    Finset.prod_congr rfl fun i _ => he i
  simpa only [Finset.prod_mul_distrib,Equiv.prod_comp ρ g] using hh

theorem product_ne (B : Chain X C H) (D : Density X C)
    (ha : AnalyticOnNhd ℝ X univ) (h : D.mean ≠ 0) : ∏ i, deriv (H i) 0 ≠ 1 := by
  have hp : 0 < ∑ i, B.τ i 0 :=
    Finset.sum_pos (fun i _ => (B.link i).self_of_nhds.1.pos) Finset.univ_nonempty
  rw [B.product D ha,← Real.exp_zero]
  exact Real.exp_injective.ne (mul_ne_zero h hp.ne')

theorem multiplier (B : Chain X C H) (ha : AnalyticOnNhd ℝ X univ)
    (hh : IsHyperbolicOrbit X C) : ∏ i, deriv (H i) 0 ≠ 1 := by
  obtain ⟨D⟩ := density ha hh.1
  exact B.product_ne D ha (D.mean_ne_zero ha hh)

theorem multiplier_reverse (B : Chain (-X) C H) (ha : AnalyticOnNhd ℝ X univ)
    (hh : IsHyperbolicOrbit X C) : ∏ i, deriv (H i) 0 ≠ 1 := by
  obtain ⟨D⟩ := density ha hh.1
  exact B.product_ne D.reverse ha.neg (neg_ne_zero.mpr (D.mean_ne_zero ha hh))

end Chain
end
end Hilbert16.Holonomy
end -- module Hilbert16.Rank.Multiplier

section -- module Hilbert16.Assembly.Box



/-!
# Analytic transverse coordinates at a regular cut (§13.8)

Use a straight normal section and elapsed time as coordinates.
The same flow box works for both links incident at a cut.
-/

namespace Hilbert16.Holonomy

open Dulac Filter Set Function
open scoped Topology ContDiff

noncomputable section

variable {V : Plane → Plane}

public def sectionAt (V : Plane → Plane) (x : Plane) := Rotation.point x (Rotation.J (V x))

@[simp] theorem section_zero (x : Plane) : sectionAt V x 0 = x := Rotation.point_zero ..

theorem sectionD (x : Plane) (t : ℝ) : HasDerivAt (sectionAt V x) (Rotation.J (V x)) t :=
  (((hasDerivAt_id' t).smul_const _).const_add x).congr_deriv (one_smul _ _)

/-- A marked reference arc with an open time buffer on either side. -/
public structure Arc (V : Plane → Plane) (x : Plane) (T : ℝ) where
  flow : Plane → Plane
  δ : ℝ
  pos : 0 < δ
  run : ∀ᶠ r in 𝓝 (0:ℝ), flow (r,0) = sectionAt V x r ∧
    ∀ t ∈ Ioo (-δ) (T+δ), AnalyticAt ℝ flow (r,t) ∧
      HasDerivAt (fun s => flow (r,s)) (V (flow (r,t))) t

variable {x : Plane} {T : ℝ}

theorem arc (ha : AnalyticOnNhd ℝ V univ) (hT : 0 ≤ T) {γ : ℝ → Plane}
    (h₀ : γ 0 = x) (hd : ∀ t ∈ Icc 0 T, HasDerivAt γ (V (γ t)) t) :
    ∃ A : Arc V x T, ∀ t ∈ Icc 0 T, A.flow (0,t) = γ t := by
  let F := fun p : ℝ × Plane => V p.2
  have h : ∀ t ∈ Icc 0 T, GermFlow.Solution F 0 γ t :=
    fun t ht => ⟨hd _ ht,(ha _ (mem_univ _)).comp_of_eq analyticAt_snd rfl⟩
  obtain ⟨f,U,hU,δ,hδ,href,hf⟩ := GermFlow.analytic_along 0 hT h
  let k := fun r => ((0:ℝ),sectionAt V x r)
  have hk (r) : AnalyticAt ℝ k r := analyticAt_const.prod (Rotation.point_analytic ..)
  have he : k 0 = (0,γ 0) := by simp [k,h₀]
  let g := fun p : Plane => f (k p.1,p.2)
  have hrun : ∀ᶠ r in 𝓝 (0:ℝ), g (r,0) = sectionAt V x r ∧
      ∀ t ∈ Ioo (-δ) (T+δ), AnalyticAt ℝ g (r,t) ∧
        HasDerivAt (fun s => g (r,s)) (V (g (r,t))) t := by
    filter_upwards [(hk 0).continuousAt (he.symm ▸ hU)] with r hr
    refine ⟨(hf _ hr).1,fun t ht => ?_⟩
    obtain ⟨ha,hd,_⟩ := (hf _ hr).2 _ ht
    exact ⟨ha.comp_of_eq (((hk r).comp_of_eq analyticAt_fst rfl).prod analyticAt_snd) rfl,hd⟩
  exact ⟨⟨g,δ,hδ,hrun⟩,fun t ht => by simpa [g,he] using href t ht⟩

theorem Arc.interval (A : Arc V x T) : Icc 0 T ⊆ Ioo (-A.δ) (T+A.δ) :=
  fun _ h => ⟨(neg_neg_of_pos A.pos).trans_le h.1,h.2.trans_lt (lt_add_of_pos_right _ A.pos)⟩

theorem Arc.base (A : Arc V x T) : A.flow 0 = x := A.run.self_of_nhds.1.trans (section_zero x)

theorem Arc.analytic (A : Arc V x T) {t} (ht : t ∈ Icc 0 T) : AnalyticAt ℝ A.flow (0,t) :=
  (A.run.self_of_nhds.2 _ (A.interval ht)).1

theorem Arc.derivative (A : Arc V x T) (hT : 0 ≤ T) (w : Plane) :
    fderiv ℝ A.flow 0 w = w.1 • Rotation.J (V x) + w.2 • V x := by
  let L := fderiv ℝ A.flow 0
  have h₀ := left_mem_Icc.mpr hT
  have ha := (A.analytic h₀).differentiableAt
  have h₁ : L (1,0) = Rotation.J (V x) := by
    have h := ha.hasFDerivAt.comp_hasDerivAt_of_eq 0 ((hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const _ (0:ℝ))) rfl
    exact h.unique ((sectionD x 0).congr_of_eventuallyEq (A.run.mono fun _ h => h.1))
  have h₂ : L (0,1) = V x := by
    have h := (Dulac.Periodic.time_derivative ha).unique (A.run.self_of_nhds.2 _ (A.interval h₀)).2
    exact h.trans (congrArg V A.base)
  change L w = _
  rw [← h₁,← h₂,← map_smul,← map_smul,← map_add]
  congr 1
  ext <;> simp

public structure Box (V : Plane → Plane) (x : Plane) extends Arc V x 0 where
  coord : Plane → Plane
  zero : coord x = 0
  analytic : AnalyticAt ℝ coord x
  left : ∀ᶠ q in 𝓝 (0:Plane), coord (flow q) = q
  right : ∀ᶠ y in 𝓝 x, flow (coord y) = y

theorem box (ha : AnalyticOnNhd ℝ V univ) (hn : V x ≠ 0) : Nonempty (Box V x) := by
  let γ := fun t : ℝ => x+t • V x
  have h₀ : γ 0 = x := by simp [γ]
  have hd : ∀ t ∈ Icc 0 0, HasDerivAt γ (V (γ t)) t := by
    intro t ht
    have ht' := le_antisymm ht.2 ht.1
    subst t
    rw [h₀]
    exact (((hasDerivAt_id' 0).smul_const (V x)).const_add x).congr_deriv (one_smul _ _)
  obtain ⟨A,_⟩ := arc ha le_rfl h₀ hd
  let L := fderiv ℝ A.flow 0
  have hi : Injective L := by
    apply (injective_iff_map_eq_zero _).mpr
    intro w hw
    have he : w.1 • Rotation.J (V x) + w.2 • V x = 0 := (A.derivative le_rfl w).symm.trans hw
    have h := congrArg (det (V x)) he
    have h' : w.1 * det (V x) (Rotation.J (V x)) = 0 := by
      simp [det,-mul_eq_zero] at h ⊢
      linear_combination h
    have h₁ := (mul_eq_zero.mp h').resolve_right (Rotation.det_J_pos hn).ne'
    rw [h₁,zero_smul,zero_add,smul_eq_zero] at he
    exact Prod.ext h₁ (he.resolve_right hn)
  let e := (LinearEquiv.ofBijective L.toLinearMap
    ⟨hi,LinearMap.surjective_of_injective (f := L.toLinearMap) hi⟩).toContinuousLinearEquiv
  have ha' : AnalyticAt ℝ A.flow 0 := A.analytic ⟨le_rfl,le_rfl⟩
  have hd' : HasFDerivAt A.flow (e : Plane →L[ℝ] Plane) 0 := ha'.differentiableAt.hasFDerivAt
  have hc := ha'.contDiffAt (n := ω)
  have hω : (ω : WithTop ℕ∞) ≠ 0 := by simp
  have hs := hc.hasStrictFDerivAt' hd' hω
  let c := hc.localInverse hd' hω
  have hl : ∀ᶠ q in 𝓝 (0:Plane), c (A.flow q) = q := hs.eventually_left_inverse
  have hr : ∀ᶠ y in 𝓝 (A.flow 0), A.flow (c y) = y := hs.eventually_right_inverse
  have hb : AnalyticAt ℝ c (A.flow 0) := (hc.to_localInverse hd' hω).analyticAt
  have he := hl.self_of_nhds
  rw [A.base] at hr hb he
  exact ⟨⟨A,c,he,hb,hl,hr⟩⟩

theorem eq_near (ha : AnalyticOnNhd ℝ V univ) {f g : ℝ → Plane} {d : ℝ} (hd : 0 < d)
    (hf : ∀ t ∈ Icc (-d) d, HasDerivAt f (V (f t)) t)
    (hg : ∀ t ∈ Icc (-d) d, HasDerivAt g (V (g t)) t)
    (he : f 0 = g 0) : EqOn f g (Icc (-d) d) := by
  have cf : ContinuousOn f (Icc (-d) d) := fun t ht => (hf t ht).continuousAt.continuousWithinAt
  have cg : ContinuousOn g (Icc (-d) d) := fun t ht => (hg t ht).continuousAt.continuousWithinAt
  let K := f '' Icc (-d) d ∪ g '' Icc (-d) d
  have hk : IsCompact K := (isCompact_Icc.image_of_continuousOn cf).union (isCompact_Icc.image_of_continuousOn cg)
  obtain ⟨L,hL⟩ := (ha.contDiff (n := 1)).locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hk
  exact ODE_solution_unique_of_mem_Icc (v := fun _ => V) (s := fun _ => K) (fun _ _ => hL)
    ⟨neg_neg_of_pos hd,hd⟩ cf (fun _ ht => hf _ (Ioo_subset_Icc_self ht))
    (fun t ht => Or.inl ⟨t,Ioo_subset_Icc_self ht,rfl⟩)
    cg (fun _ ht => hg _ (Ioo_subset_Icc_self ht)) (fun t ht => Or.inr ⟨t,Ioo_subset_Icc_self ht,rfl⟩) he

namespace Box

variable (B : Box V x)

public def ξ (y : Plane) := (B.coord y).1

theorem analyticξ : AnalyticAt ℝ B.ξ x := analyticAt_fst.comp B.analytic

@[simp] theorem ξ₀ : B.ξ x = 0 := congrArg Prod.fst B.zero

theorem derivative : fderiv ℝ B.ξ x (Rotation.J (V x)) = 1 := by
  have h₁ : (fun r => B.ξ (sectionAt V x r)) =ᶠ[𝓝 0] (fun r => r) := by
    have hc : Tendsto (fun r : ℝ => (r,(0:ℝ))) (𝓝 0) (𝓝 (0:Plane)) :=
      (continuousAt_id.prodMk continuousAt_const).tendsto
    filter_upwards [hc.eventually B.left,B.run] with r h he
    rw [← he.1]
    exact congrArg Prod.fst h
  exact (B.analyticξ.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
    (sectionD x 0) (section_zero x).symm).unique ((hasDerivAt_id' 0).congr_of_eventuallyEq h₁)

theorem plaque (ha : AnalyticOnNhd ℝ V univ) {C : Set Plane}
    (hc : IsPeriodicOrbit V C) (hx : x ∈ C) : ∀ᶠ y in 𝓝 x, B.ξ y = 0 → y ∈ C := by
  obtain ⟨γ,hγ,_,_,rfl⟩ := hc
  obtain ⟨a,h₀⟩ := hx
  let d := B.δ/2
  have hd : 0 < d := half_pos B.pos
  have he : EqOn (fun t => B.flow (0,t)) (fun t => γ (t+a)) (Icc (-d) d) := by
    apply eq_near ha hd
    · intro t ht
      exact (B.run.self_of_nhds.2 t (by dsimp [d] at ht; constructor <;> linarith [ht.1,ht.2,B.pos])).2
    · exact fun t _ => solution_shift hγ a t
    simpa [h₀,show ((0,0):Plane) = 0 from rfl] using B.toArc.base
  have hsmall : ∀ᶠ y in 𝓝 x, (B.coord y).2 ∈ Icc (-d) d :=
    B.analytic.continuousAt.snd (by dsimp only; rw [B.zero]; exact Icc_mem_nhds (neg_neg_of_pos hd) hd)
  filter_upwards [B.right,hsmall] with y hy ht hz
  have hpair : B.coord y = (0,(B.coord y).2) := Prod.ext hz rfl
  exact ⟨_,(he ht).symm.trans ((congrArg B.flow hpair.symm).trans hy)⟩

end Box

end
end Hilbert16.Holonomy
end -- module Hilbert16.Assembly.Box

section -- module Hilbert16.Rank.Division



/-!
# Analytic division at a regular zero (Lemma 13.42)

We divide two germs by translating in one direction to the
hypersurface. The two difference quotients are analytic jointly
in the initial point and the signed translation length.
-/

open Set Filter Function
open scoped Topology

namespace Hilbert16.Holonomy

noncomputable section

private abbrev J := Icc (0:ℝ) 1

private def clip : ℝ → J := projIcc (0:ℝ) 1 zero_le_one

private def run (u : C(J,ℝ)) (t : ℝ) := u (clip t)

private theorem continuous_run (u : C(J,ℝ)) : Continuous (run u) :=
  u.continuous.comp continuous_projIcc

private def integralL : C(J,ℝ) →ₗ[ℝ] ℝ where
  toFun u := ∫ t in (0:ℝ)..1, run u t
  map_add' u v := intervalIntegral.integral_add ((continuous_run u).intervalIntegrable _ _)
    ((continuous_run v).intervalIntegrable _ _)
  map_smul' a u := intervalIntegral.integral_smul a (run u)

private def integral : C(J,ℝ) →L[ℝ] ℝ := integralL.mkContinuous 1 (by
  intro u
  have h : ‖integralL u‖ ≤ ‖u‖ * |(1:ℝ)-0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const (fun t _ => u.norm_coe_le_norm (clip t))
  simpa using h)

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  {x : X} {F G : X → ℝ}

omit [CompleteSpace X] in
theorem difference (v : X) (ha : AnalyticAt ℝ F x) :
    ∃ A : X × ℝ → ℝ, AnalyticAt ℝ A (x,0) ∧ A (x,0) = fderiv ℝ F x v ∧
      ∀ᶠ p in 𝓝 (x,(0:ℝ)), F (p.1 + p.2 • v) - F p.1 = p.2 * A p := by
  let a := fun y => fderiv ℝ F y v
  have haa : AnalyticAt ℝ a x := ((ContinuousLinearMap.apply ℝ ℝ v).analyticAt _).comp ha.fderiv
  obtain ⟨U,hu,hu'⟩ := Dulac.AnalyticCurve.local_lift (X := J) haa
  let c : C(J,X) := ⟨fun t => (t:ℝ) • v,continuous_subtype_val.smul continuous_const⟩
  let L : X →L[ℝ] C(J,X) := ContinuousLinearMap.const ℝ J
  let k := fun p : X × ℝ => L p.1 + p.2 • c
  have hk : AnalyticAt ℝ k (x,0) :=
    ((L.analyticAt _).comp analyticAt_fst).add
      (analyticAt_snd.smul analyticAt_const)
  have hk₀ : k (x,0) = ContinuousMap.const J x := by simp [k,L]; rfl
  have hU := hu.comp_of_eq hk hk₀
  let A := integral ∘ U ∘ k
  have he : ∀ᶠ p in 𝓝 (x,(0:ℝ)), ∀ t ∈ J, run (U (k p)) t = a (p.1 + t • (p.2 • v)) := by
    filter_upwards [hk.continuousAt.tendsto.eventually (hk₀.symm ▸ hu')] with p hp t ht
    rw [run,hp]
    simp [k,L,c,clip,projIcc_of_mem _ ht,smul_smul,mul_comm]
  have haf : ∀ᶠ p in 𝓝 (x,(0:ℝ)), ∀ t ∈ J, AnalyticAt ℝ F (p.1+t • (p.2 • v)) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t _
    let f := fun q : (X × ℝ) × ℝ => q.1.1 + q.2 • (q.1.2 • v)
    have hc : ContinuousAt f ((x,0),t) := by unfold f; fun_prop
    have ht : f ((x,0),t) = x := by simp [f]
    exact hc.tendsto.eventually (ht.symm ▸ ha.eventually_analyticAt)
  have hzero : A (x,0) = a x := by
    change (∫ t in (0:ℝ)..1, run (U (k (x,0))) t) = a x
    have h : EqOn (run (U (k (x,0)))) (fun _ => a x) (uIcc 0 1) := by
      rw [uIcc_of_le zero_le_one]
      intro t ht
      simpa using he.self_of_nhds t ht
    rw [intervalIntegral.integral_congr h]
    simp
  refine ⟨A,(integral.analyticAt _).comp hU,hzero,?_⟩
  filter_upwards [he,haf] with p hp hF
  let g := fun t : ℝ => F (p.1+t • (p.2 • v))
  have hd (t) (ht : t ∈ uIcc (0:ℝ) 1) : HasDerivAt g (p.2 * run (U (k p)) t) t := by
    rw [uIcc_of_le zero_le_one] at ht
    rw [hp _ ht]
    refine ((hF _ ht).differentiableAt.hasFDerivAt.comp_hasDerivAt t
      (((hasDerivAt_id' t).smul_const (p.2 • v)).const_add p.1)).congr_deriv ?_
    simp [a]
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_const.mul (continuous_run _)).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at hh
  change F (p.1 + p.2 • v) - F p.1 = p.2 * (∫ t in (0:ℝ)..1,run (U (k p)) t)
  simpa [g] using hh.symm

/-- Analytic F vanishing on the regular zero germ of G is a
multiple of G. A nonzero differential of F makes the factor a unit. -/
theorem mismatch_factor (hf : AnalyticAt ℝ F x) (hg : AnalyticAt ℝ G x)
    (h₀ : G x = 0) (hF : fderiv ℝ F x ≠ 0) (hG : fderiv ℝ G x ≠ 0)
    (h : ∀ᶠ y in 𝓝 x, G y = 0 → F y = 0) :
    ∃ W : X → ℝ, AnalyticAt ℝ W x ∧ W x ≠ 0 ∧ ∀ᶠ y in 𝓝 x, F y = W y * G y := by
  have hv : ∃ v, fderiv ℝ G x v ≠ 0 := by
    by_contra! e
    exact hG (ContinuousLinearMap.ext e)
  obtain ⟨v,hv⟩ := hv
  let k := fun q : X × ℝ => q.1 + q.2 • v
  have hk : AnalyticAt ℝ k (x,0) := analyticAt_fst.add (analyticAt_snd.smul analyticAt_const)
  have hk₀ : k (x,0) = x := by simp [k]
  have hd : deriv (fun s => G (k (x,s))) 0 ≠ 0 := by
    have hh : HasDerivAt (fun s => k (x,s)) v 0 :=
      (((hasDerivAt_id' 0).smul_const v).const_add x).congr_deriv (one_smul _ _)
    exact (hg.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hh hk₀.symm).deriv.symm ▸ hv
  obtain ⟨s,hs₀,hs,he,_⟩ := Dulac.analytic_event (hg.comp_of_eq hk hk₀) hd
  let j := fun y => (y,s y)
  have hj : AnalyticAt ℝ j x := analyticAt_id.prod hs
  have hj₀ : j x = (x,0) := Prod.ext rfl hs₀
  have hl : Tendsto j (𝓝 x) (𝓝 (x,0)) := hj₀ ▸ hj.continuousAt.tendsto
  have hl' : Tendsto (k ∘ j) (𝓝 x) (𝓝 x) := by simpa only [hk₀] using hk.continuousAt.tendsto.comp hl
  obtain ⟨A,ha,_,hA⟩ := difference v hf
  obtain ⟨B,hb,hb₀,hB⟩ := difference v hg
  let W := fun y => A (j y) / B (j y)
  have hne : B (j x) ≠ 0 := by rw [hj₀,hb₀]; exact hv
  have hw : AnalyticAt ℝ W x := (ha.comp_of_eq hj hj₀).div (hb.comp_of_eq hj hj₀) hne
  have hw' : ∀ᶠ y in 𝓝 x, F y = W y * G y := by
    filter_upwards [he,hl'.eventually h,hl.eventually hA,hl.eventually hB,
      (hb.comp_of_eq hj hj₀).continuousAt.eventually_ne hne] with y h₁ h₂ ha' hb' hn
    have hgy : G (k (j y)) = 0 := h₁.trans ((congrArg G hk₀).trans h₀)
    have hfy : F (k (j y)) = 0 := h₂ hgy
    change F (k (j y)) - F y = s y * A (j y) at ha'
    change G (k (j y)) - G y = s y * B (j y) at hb'
    rw [hfy,zero_sub] at ha'
    rw [hgy,zero_sub] at hb'
    change B (j y) ≠ 0 at hn
    unfold W
    rw [div_mul_eq_mul_div,eq_div_iff hn]
    linear_combination A (j y) * hb' - B (j y) * ha'
  refine ⟨W,hw,?_,hw'⟩
  intro hzero
  apply hF
  have he := ((hw.differentiableAt.hasFDerivAt.mul hg.differentiableAt.hasFDerivAt).congr_of_eventuallyEq hw').fderiv
  simpa [hzero,h₀] using he

end
end Hilbert16.Holonomy
end -- module Hilbert16.Rank.Division

section -- module Hilbert16.Assembly.Link



/-! # A positive-time passage between two marked cuts -/

namespace Hilbert16.Holonomy

open Dulac Filter Set Function
open scoped Topology

noncomputable section

variable {V : Plane → Plane} {x y : Plane} {T : ℝ}

theorem Arc.hit (A : Arc V x T) (hT : 0 < T) (he : A.flow (0,T) = y) (hy : V y ≠ 0) :
    ∃ (H τ : ℝ → ℝ), H 0 = 0 ∧ τ 0 = T ∧ AnalyticAt ℝ H 0 ∧ AnalyticAt ℝ τ 0 ∧
      ∀ᶠ r in 𝓝 (0:ℝ), Travels V (sectionAt V x) A.flow τ r ∧
        A.flow (r,τ r) = sectionAt V y (H r) := by
  let v := Rotation.J (V y)
  have ht := right_mem_Icc.mpr hT.le
  have hv : det (V y) v ≠ 0 := (Rotation.det_J_pos hy).ne'
  have hn : v ≠ 0 := fun h => hv (by simp [h,det])
  let g := fun p => det (A.flow p) v
  have h := A.analytic ht
  have hg : AnalyticAt ℝ g (0,T) :=
    ((analyticAt_fst.comp h).mul analyticAt_const).sub ((analyticAt_snd.comp h).mul analyticAt_const)
  have hd : deriv (fun t => g (0,t)) T ≠ 0 := by
    have hs := (A.run.self_of_nhds.2 _ (A.interval ht)).2
    have hh := (Rotation.det_deriv hs (hasDerivAt_const T v)).deriv
    simp [he,det] at hh
    exact hh.symm ▸ hv
  obtain ⟨τ,hτ,hτa,hh,_⟩ := analytic_event hg hd
  let H := fun r => Rotation.coord y v (A.flow (r,τ r))
  have hH : AnalyticAt ℝ H 0 :=
    (Rotation.coord_analytic ..).comp (h.comp_of_eq (analyticAt_id.prod hτa) (by rw [hτ]))
  have hpos : τ 0 ∈ Ioo 0 (T+A.δ) := by rw [hτ]; exact ⟨hT,lt_add_of_pos_right _ A.pos⟩
  refine ⟨H,τ,by simp [H,hτ,he,Rotation.coord],hτ,hH,hτa,?_⟩
  filter_upwards [A.run,hh,hτa.eventually_analyticAt,hτa.continuousAt (isOpen_Ioo.mem_nhds hpos)]
    with r hr hh ha hp
  have hsub : Icc 0 (τ r) ⊆ Ioo (-A.δ) (T+A.δ) :=
    fun _ h => ⟨(neg_neg_of_pos A.pos).trans_le h.1,h.2.trans_lt hp.2⟩
  refine ⟨⟨hp.1,ha,hr.1,fun t h => (hr.2 _ (hsub h)).1,fun t h => (hr.2 _ (hsub h)).2⟩,?_⟩
  exact (Rotation.point_coord hn (hh.trans (congrArg (fun z => det z v) he))).symm

/-- Flow germs that agree at the section agree on a two-sided
time buffer. The offset permits use at either end of a link. -/
theorem Arc.agree (A : Arc V x T) (B : Box V y) (ha : AnalyticOnNhd ℝ V univ)
    {H τ : ℝ → ℝ} (hH : ContinuousAt H 0) (hτ : ContinuousAt τ 0)
    (he : H 0 = 0) (ht : τ 0 ∈ Icc 0 T)
    (h : ∀ᶠ r in 𝓝 (0:ℝ), A.flow (r,τ r) = sectionAt V y (H r)) :
    ∀ᶠ q in 𝓝 (0:Plane), A.flow (q.1,q.2 + τ q.1) = B.flow (H q.1,q.2) := by
  let d := min A.δ B.δ / 2
  have hd : 0 < d := half_pos (lt_min A.pos B.pos)
  have ha' : 2*d ≤ A.δ := by dsimp [d]; linarith [min_le_left A.δ B.δ]
  have hb' : 2*d ≤ B.δ := by dsimp [d]; linarith [min_le_right A.δ B.δ]
  have hlim : Tendsto H (𝓝 0) (𝓝 0) := by simpa only [he] using hH.tendsto
  have hh : τ 0 ∈ Ioo (-d) (T+d) := by constructor <;> linarith [ht.1,ht.2]
  have hall : ∀ᶠ r in 𝓝 (0:ℝ), ∀ t ∈ Icc (-d) d, A.flow (r,t+τ r) = B.flow (H r,t) := by
    filter_upwards [A.run,hlim.eventually B.run,hτ (isOpen_Ioo.mem_nhds hh),h] with r hA hB hτ' h₀
    apply eq_near ha hd
    · intro t ht'
      have htime : t+τ r ∈ Ioo (-A.δ) (T+A.δ) := by
        constructor <;> linarith [ht'.1,ht'.2,hτ'.1,hτ'.2]
      exact (((hA.2 _ htime).2.scomp t ((hasDerivAt_id' t).add_const _))).congr_deriv (one_smul _ _)
    · intro t ht'
      exact (hB.2 t (by constructor <;> linarith [ht'.1,ht'.2])).2
    simpa only [zero_add] using h₀.trans hB.1.symm
  filter_upwards [prod_mem_nhds hall (Icc_mem_nhds (neg_neg_of_pos hd) hd)] with q hq
  exact hq.1 _ hq.2

/-- The link transports transverse coordinates. Its matching
locus near the reference endpoints consists of actual runs. -/
public structure Link (B : Box V x) (D : Box V y) (U : Set Plane) where
  H : ℝ → ℝ
  ψ : Plane → Plane
  τ : ℝ → ℝ
  analytic : AnalyticAt ℝ H 0
  zero : H 0 = 0
  travels : ∀ᶠ r in 𝓝 (0:ℝ), Travels V (sectionAt V x) ψ τ r ∧
    ψ (r,τ r) = sectionAt V y (H r)
  realizes : ∀ᶠ p in 𝓝 (x,y), H (B.ξ p.1) = D.ξ p.2 → Surface.Runs V U p.1 p.2

theorem link (B : Box V x) (D : Box V y) (ha : AnalyticOnNhd ℝ V univ) (hn : V y ≠ 0)
    {U : Set Plane} (ho : IsOpen U) (hu : Surface.Runs V U x y) : Nonempty (Link B D U) := by
  obtain ⟨T,γ,hT,h₀,hy,hγ⟩ := hu
  obtain ⟨A,hA⟩ := arc ha hT.le h₀ (fun t ht => (hγ t ht).1)
  obtain ⟨H,τ,hH,hτ,hHa,hτa,he⟩ := A.hit hT ((hA _ (right_mem_Icc.mpr hT.le)).trans hy) hn
  have hB : ∀ᶠ q in 𝓝 (0:Plane), A.flow q = B.flow q := by
    have h := A.agree B ha (H := id) (τ := fun _ => 0) continuousAt_id continuousAt_const rfl
      (left_mem_Icc.mpr hT.le) (A.run.mono fun _ h => h.1)
    simpa using h
  have hD := A.agree D ha hHa.continuousAt hτa.continuousAt hH
    (hτ.symm ▸ right_mem_Icc.mpr hT.le) (he.mono fun _ h => h.2)
  let r := fun p : Plane × Plane => B.ξ p.1
  let u := fun p : Plane × Plane => (B.coord p.1).2
  let w := fun p : Plane × Plane => (D.coord p.2).2
  let v := fun p => w p + τ (r p)
  let p₀ := (x,y)
  have hr : r p₀ = 0 := B.ξ₀
  have hu₀ : u p₀ = 0 := congrArg Prod.snd B.zero
  have hw₀ : w p₀ = 0 := congrArg Prod.snd D.zero
  have hv₀ : v p₀ = T := by simp [v,hw₀,hr,hτ]
  have cr : ContinuousAt r p₀ := B.analyticξ.continuousAt.comp_of_eq continuousAt_fst rfl
  have cu : ContinuousAt u p₀ := B.analytic.continuousAt.snd.comp_of_eq continuousAt_fst rfl
  have cw : ContinuousAt w p₀ := D.analytic.continuousAt.snd.comp_of_eq continuousAt_snd rfl
  have cv : ContinuousAt v p₀ := cw.add (hτa.continuousAt.comp_of_eq cr hr)
  have hpos := cu.eventually_lt cv (by rw [hu₀,hv₀]; exact hT)
  have hin : ∀ᶠ p in 𝓝 p₀, ∀ t ∈ Icc (u p) (v p),
      t ∈ Ioo (-A.δ) (T+A.δ) ∧ A.flow (r p,t) ∈ U := by
    let F := fun q : (Plane × Plane) × ℝ => (r q.1,u q.1+q.2*(v q.1-u q.1))
    have hh : ∀ᶠ p in 𝓝 p₀, ∀ b ∈ Icc (0:ℝ) 1,
        (F (p,b)).2 ∈ Ioo (-A.δ) (T+A.δ) ∧ A.flow (F (p,b)) ∈ U := by
      apply isCompact_Icc.eventually_forall_of_forall_eventually
      intro b hb
      have ht : b*T ∈ Icc 0 T := ⟨mul_nonneg hb.1 hT.le,mul_le_of_le_one_left hT.le hb.2⟩
      have hc : ContinuousAt F (p₀,b) :=
        (cr.comp_of_eq continuousAt_fst rfl).prodMk ((cu.comp_of_eq continuousAt_fst rfl).add
          (continuousAt_snd.mul ((cv.sub cu).comp_of_eq continuousAt_fst rfl)))
      have hF : F (p₀,b) = (0,b*T) := by simp [F,hr,hu₀,hv₀]
      have hm := (A.analytic ht).continuousAt (ho.mem_nhds ((hA _ ht).symm ▸ (hγ _ ht).2))
      have hm' : ∀ᶠ q in 𝓝 ((0:ℝ),b*T), q.2 ∈ Ioo (-A.δ) (T+A.δ) :=
        continuousAt_snd (isOpen_Ioo.mem_nhds (A.interval ht))
      exact (show Tendsto F (𝓝 (p₀,b)) (𝓝 (0,b*T)) from hF ▸ hc.tendsto).eventually
        (hm'.and hm)
    filter_upwards [hh,hpos] with p hp hp' t ht
    have hp'' : 0 < v p-u p := sub_pos.mpr hp'
    have hm := hp ((t-u p)/(v p-u p)) ⟨div_nonneg (sub_nonneg.mpr ht.1) hp''.le,
      (div_le_one hp'').mpr (sub_le_sub_right ht.2 _)⟩
    simpa [F,div_mul_cancel₀ _ hp''.ne'] using hm
  have hb : Tendsto (fun p : Plane × Plane => B.coord p.1) (𝓝 p₀) (𝓝 0) :=
    (B.zero ▸ B.analytic.continuousAt.tendsto).comp continuousAt_fst
  have hd : Tendsto (fun p => (r p,w p)) (𝓝 p₀) (𝓝 (0:Plane)) := by
    have hh := (cr.prodMk cw).tendsto
    simpa [hr,hw₀,show ((0,0):Plane) = 0 from rfl] using hh
  refine ⟨⟨H,A.flow,τ,hHa,hH,he,?_⟩⟩
  filter_upwards [hpos,hin,hb.eventually hB,hd.eventually hD,(hr ▸ cr.tendsto).eventually A.run,
    continuousAt_fst.tendsto.eventually B.right,continuousAt_snd.tendsto.eventually D.right]
    with p hp hm h₁ h₂ h₃ h₄ h₅ heq
  refine ⟨v p-u p,(fun t => A.flow (r p,t+u p)),sub_pos.mpr hp,?_,?_,?_⟩
  · simp only [zero_add]
    exact h₁.trans h₄
  · simp only [sub_add_cancel]
    have hh : (H (r p),w p) = D.coord p.2 := Prod.ext heq rfl
    exact h₂.trans ((congrArg D.flow hh).trans h₅)
  intro t ht
  obtain ⟨ht',ht''⟩ := hm (t+u p) (by constructor <;> linarith [ht.1,ht.2])
  have hsol := ((h₃.2 _ ht').2.scomp t ((hasDerivAt_id' t).add_const (u p)))
  exact ⟨hsol.congr_deriv (one_smul _ _),ht''⟩

namespace Link

variable {B : Box V x} {D : Box V y} {U : Set Plane} (L : Link B D U)

public def residual (p : Plane × Plane) := L.H (B.ξ p.1) - D.ξ p.2

theorem analytic_residual : AnalyticAt ℝ L.residual (x,y) :=
  ((L.analytic.comp_of_eq B.analyticξ B.ξ₀).comp_of_eq analyticAt_fst rfl).sub
    (D.analyticξ.comp_of_eq analyticAt_snd rfl)

theorem regular : fderiv ℝ L.residual (x,y) ≠ 0 := by
  let c := fun t => (x,sectionAt V y t)
  have hc : HasDerivAt c (0,Rotation.J (V y)) 0 := (hasDerivAt_const _ _).prodMk (sectionD y 0)
  have hc₀ : c 0 = (x,y) := Prod.ext rfl (section_zero _)
  have hd := L.analytic_residual.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hc hc₀.symm
  have hξ := D.analyticξ.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 (sectionD (V := V) y 0) (section_zero y).symm
  have he := hd.unique (hξ.const_sub (L.H (B.ξ x)))
  rw [D.derivative] at he
  intro h
  rw [h] at he
  simp at he

/-- The off-locus identity follows from a regular residual vanishing
on nearby physical passages. -/
theorem factor {F : Plane × Plane → ℝ} (ha : AnalyticAt ℝ F (x,y))
    (hn : fderiv ℝ F (x,y) ≠ 0)
    (he : ∀ᶠ p in 𝓝 (x,y), Surface.Runs V U p.1 p.2 → F p = 0) :
    ∃ w : Plane × Plane → ℝ, AnalyticAt ℝ w (x,y) ∧ w (x,y) ≠ 0 ∧
      ∀ᶠ p in 𝓝 (x,y), F p = w p * L.residual p := by
  apply mismatch_factor ha L.analytic_residual (by simp [residual,L.zero]) hn L.regular
  filter_upwards [L.realizes,he] with p hp he' h
  exact he' (hp (sub_eq_zero.mp h))

end Link

end
end Hilbert16.Holonomy
end -- module Hilbert16.Assembly.Link

section -- module Hilbert16.Counting



/-!
# The counting principle (Theorem 3.6)

Uniform boundedness is tested on an arbitrary countable sequence of
parameters. If it fails, we can choose one witness for each integer.
This lets us use the common-tilt argument of Step 6 also in Steps 3–5.
In particular the square case needs neither Fubini nor persistence on
an exceptional set. The cardinalities are extended natural numbers.
-/

noncomputable section
open Set Filter Function
open scoped Topology

namespace Hilbert16.Datum

variable {P X Y : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]

public def PointBound (D : Datum P X Y) : Prop :=
  ∃ N : ℕ, ∀ p, (D.fibre p).encard ≤ N

public def ComponentBound (D : Datum P X Y) : Prop :=
  ∃ N : ℕ, ∀ p, ENat.card (ConnectedComponents (D.fibre p)) ≤ N

theorem uniform_of_countable {A : Type*} (c : A → ℕ∞)
    (h : ∀ p : ℕ → A, ∃ N : ℕ, ∀ i, c (p i) ≤ N) : ∃ N : ℕ, ∀ a, c a ≤ N := by
  by_contra! hf
  choose p hp using hf
  obtain ⟨N, hN⟩ := h p
  exact (hp N).not_ge (hN N)

variable (D : Datum P X Y)

theorem isolated_of_no_parameters [Subsingleton P] (hr : D.RegularSquare) :
    D.solutions ⊆ D.isolated := by
  have H : IsLocalHomeomorph (fun z : D.solutions => z.val.1) := by
    apply regular_isLocalHomeomorph_fst D.dom.isOpen (fun z hz => (D.analytic z hz).contDiffAt)
    rintro ⟨p,x⟩ hx
    rw [← jac_eq (D.analytic (p,x) hx.1)]
    exact hr p x hx
  intro z hz
  obtain ⟨W, ho, hw, hi⟩ := H.isLocallyInjective ⟨z,hz⟩
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp ho
  refine ⟨hz, ?_⟩
  filter_upwards [hV.mem_nhds hw] with w hw' hsol
  exact congrArg Subtype.val (hi (x₁ := ⟨w,hsol⟩) (x₂ := ⟨z,hz⟩)
    hw' hw (Subsingleton.elim _ _))

/-- The weaker condition at the end of the proof of Theorem 3.6 (p. 32). -/
public def FiniteRegularSystems : Prop :=
  ∀ {A B C : Type}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
    [Subsingleton A] (E : Datum A B C), D.Derived E → E.RegularSquare → E.solutions.Finite

theorem HF.finiteRegularSystems {D : Datum P X Y} (h : D.HF) : D.FiniteRegularSystems :=
  fun E he hr => (h E he).subset (E.isolated_of_no_parameters hr)

theorem FiniteRegularSystems.derived {D : Datum P X Y} (h : D.FiniteRegularSystems)
    {A B C : Type}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
    {E : Datum A B C} (he : D.Derived E) : E.FiniteRegularSystems :=
  fun G hg => h G (he.trans hg)

theorem bound_no_parameters [Subsingleton P] (h : D.FiniteRegularSystems) (hr : D.RegularSquare) :
    D.PointBound := by
  have hf := h D .self hr
  refine ⟨D.solutions.encard.toNat, fun p => ?_⟩
  rw [← hf.encard_eq_coe]
  let j : D.fibre p → D.solutions := fun z => ⟨(p,z.val), z.property⟩
  have hj : Injective j := fun _ _ hxy => Subtype.ext (congrArg (fun z : D.solutions => z.val.2) hxy)
  exact ENat.card_le_card_of_injective hj

variable (e : (B × ℝ) ≃L[ℝ] P)

public def regroup : B × (ℝ × X) →L[ℝ] P × X :=
  (e.toContinuousLinearMap.comp ((ContinuousLinearMap.fst ℝ B _).prod
    ((ContinuousLinearMap.fst ℝ ℝ X).comp (ContinuousLinearMap.snd ℝ B _)))).prod
    ((ContinuousLinearMap.snd ℝ ℝ X).comp (ContinuousLinearMap.snd ℝ B _))

/-- Free the last parameter of a square system. -/
public def free : Datum B (ℝ × X) Y := D.project (regroup e)

theorem derived_free : D.Derived (D.free e) := by
  apply Derived.self.project
  rintro ⟨p,x⟩
  obtain ⟨⟨b,t⟩, rfl⟩ := e.surjective p
  exact ⟨(b,t,x), rfl⟩

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ B] [FiniteDimensional ℝ X]
  [FiniteDimensional ℝ Y] in
theorem bijective_slice_free (hr : D.RegularSquare) (b : B) (z : ℝ × X)
    (hz : z ∈ (D.free e).fibre b) :
    Bijective (fderiv ℝ (fun x => (D.free e).eqn b (z.1,x)) z.2) := by
  change Bijective (fderiv ℝ (fun x => D.f (e (b,z.1),x)) z.2)
  rw [← jac_eq (D.analytic (e (b,z.1),z.2) hz.1)]
  exact hr (e (b,z.1)) z.2 hz

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ B] [FiniteDimensional ℝ X]
  [FiniteDimensional ℝ Y] in
theorem free_fullRank (hr : D.RegularSquare) : (D.free e).FullRank := by
  intro b z hz
  rw [jac_eq ((D.free e).analytic _ hz.1)]
  have hi := (D.bijective_slice_free e hr b z hz).2
  rw [← jac_eq ((D.free e).analytic_eqn b _ hz.1)] at hi
  intro y
  obtain ⟨x, hx⟩ := hi y
  exact ⟨(0,x), hx⟩

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ B] in
/-- Equation (3.4). Each component contributes at most one point at a fixed time. -/
theorem fibre_le_free_components (hr : D.RegularSquare) (b : B) (t : ℝ) :
    (D.fibre (e (b,t))).encard ≤ ENat.card (ConnectedComponents ((D.free e).fibre b)) := by
  let j : D.fibre (e (b,t)) → (D.free e).fibre b := fun z => ⟨(t,z.val), z.property⟩
  have hi : Injective (fun z => ConnectedComponents.mk (j z)) := by
    intro z w h
    have he := regular_curve_injective ((D.free e).slice b).isOpen
      (fun x hx => ((D.free e).analytic_eqn b x hx).contDiffAt)
      (D.bijective_slice_free e hr b) (j z) (j w) h rfl
    exact Subtype.ext (congrArg (fun x : (D.free e).fibre b => x.val.2) he)
  exact ENat.card_le_card_of_injective hi

omit [FiniteDimensional ℝ P] in
theorem componentBound_of_critical (hr : D.FullRank)
    (h : ∀ t, (D.critical t).PointBound) : D.ComponentBound := by
  apply uniform_of_countable
  intro p
  obtain ⟨t, ht⟩ := D.count_components_by_critical hr p
  obtain ⟨N, hN⟩ := h t
  exact ⟨N, fun i => (ht i).trans (hN _)⟩

/-- Theorem 3.6, Steps 1–5, by induction on the number of parameters. -/
theorem square_counting (hr : D.RegularSquare) (hf : D.FiniteRegularSystems) : D.PointBound := by
  generalize hn : Module.finrank ℝ P = n
  induction n generalizing P X Y with
  | zero =>
    have : Subsingleton P := Module.finrank_zero_iff.mp hn
    exact D.bound_no_parameters hf hr
  | succ n ih =>
    let e : ((Fin n → ℝ) × ℝ) ≃L[ℝ] P := ContinuousLinearEquiv.ofFinrankEq (by
      rw [Module.finrank_prod, hn]
      simp)
    let G := D.free e
    have hg : G.FiniteRegularSystems := hf.derived (D.derived_free e)
    have hb : G.ComponentBound := by
      apply G.componentBound_of_critical (D.free_fullRank e hr)
      intro t
      exact ih (G.critical t) (G.critical_regularSquare t)
        (hg.derived (G.derived_critical t)) (by simp)
    obtain ⟨N, hN⟩ := hb
    refine ⟨N, fun p => ?_⟩
    obtain ⟨⟨b,t⟩, rfl⟩ := e.surjective p
    exact (D.fibre_le_free_components e hr b t).trans (hN b)

/-- Theorem 3.6, including rectangular systems and zero equations. -/
theorem counting_principle (hr : D.FullRank) (hf : D.FiniteRegularSystems) : D.ComponentBound :=
  D.componentBound_of_critical hr fun t =>
    (D.critical t).square_counting (D.critical_regularSquare t) (hf.derived (D.derived_critical t))

theorem counting_of_HF (hr : D.FullRank) (hf : D.HF) : D.ComponentBound :=
  D.counting_principle hr hf.finiteRegularSystems

end Hilbert16.Datum
end
end -- module Hilbert16.Counting

section -- module Hilbert16.Minor



/-!
# The finite family of maximal minors

For Definition 3.7 and Theorem 3.16 we use ordered selections of
columns. Permutations may repeat a chart. The index set depends only
on the two spaces and is empty if there are more rows than columns.
-/

open Module Function Set

namespace Hilbert16

noncomputable section

public abbrev MinorIndex (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] :=
  Fin (finrank ℝ Y) ↪ Fin (finrank ℝ X)

variable {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- Embed the fixed basis of the row space into the chosen columns. -/
public def columns (i : MinorIndex X Y) : Y →L[ℝ] X :=
  LinearMap.toContinuousLinearMap ((finBasis ℝ Y).constr ℝ (fun j => finBasis ℝ X (i j)))

@[simp] theorem columns_basis (i : MinorIndex X Y) (j : Fin (finrank ℝ Y)) :
    columns i (finBasis ℝ Y j) = finBasis ℝ X (i j) :=
  (finBasis ℝ Y).constr_basis ℝ _ j

/-- Full row rank implies invertibility on some fixed coordinate minor.
This includes the empty minor for a system with no equations. -/
theorem exists_columns_bijective {A : X →L[ℝ] Y} (hA : Surjective A) :
    ∃ i : MinorIndex X Y, Bijective (A.comp (columns i)) := by
  classical
  let b := finBasis ℝ X
  let c := finBasis ℝ Y
  have hs : ⊤ ≤ Submodule.span ℝ (range (A.toLinearMap ∘ b)) := by
    rw [range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top,
      LinearMap.range_eq_top.mpr hA]
  let d := Basis.ofSpan hs
  let e := c.indexEquiv d
  have h (j : Fin (finrank ℝ Y)) : ∃ l, A (b l) = d (e j) :=
    Basis.ofSpan_subset hs (mem_range_self (e j))
  choose i hi using h
  have hinj : Injective i := by
    intro j k hjk
    apply e.injective
    apply d.injective
    rw [← hi j, ← hi k, hjk]
  let I : MinorIndex X Y := ⟨i, hinj⟩
  refine ⟨I, ?_⟩
  have he : (A.comp (columns I)).toLinearMap = (c.equiv d e).toLinearMap := by
    apply c.ext
    intro j
    change A (columns I (finBasis ℝ Y j)) = c.equiv d e (c j)
    rw [columns_basis, c.equiv_apply]
    exact hi j
  change Bijective (A.comp (columns I)).toLinearMap
  rw [he]
  exact (c.equiv d e).bijective

end

end Hilbert16
end -- module Hilbert16.Minor

section -- module Hilbert16.Rotation.Tour



/-!
# Joint analytic return germ (§3.3)

Start at the point with section parameter r and rotate through the
parameter μ. In the return data the pair of parameters is (r,μ).
-/

open Dulac Set Filter Function
open scoped Topology

namespace Hilbert16.Rotation

noncomputable section

public structure Tour (X : Plane → Plane) (C : Set Plane) where
  x : Plane
  v : Plane
  γ : ℝ → Plane
  T : ℝ
  positive : 0 < T
  initial : γ 0 = x
  final : γ T = x
  transv : det (X x) v ≠ 0
  ode : ∀ t, HasDerivAt γ (X (γ t)) t
  regular : ∀ t, X (γ t) ≠ 0
  image : range γ = C
  first : ∀ t ∈ Ioo 0 T, γ t ≠ x
  flow : Plane × ℝ → Plane
  ref : ∀ t ∈ Icc 0 T, flow (0,t) = γ t
  δ : ℝ
  hδ : 0 < δ
  run : ∀ᶠ q in 𝓝 (0 : Plane), flow (q,0) = point x v q.1 ∧
    ∀ t ∈ Ioo (-δ) (T+δ), AnalyticAt ℝ flow (q,t) ∧
      HasDerivAt (fun s => flow (q,s)) (rotate X q.2 (flow (q,t))) t
  τ : Plane → ℝ
  τ_eq : τ 0 = T
  time : AnalyticAt ℝ τ 0
  hit : ∀ᶠ q in 𝓝 (0 : Plane), det (flow (q,τ q)) v = det x v
  start_unique : ∀ᶠ w in 𝓝 ((0 : Plane),0), det (flow w) v = det x v → w.2 = 0
  end_unique : ∀ᶠ w in 𝓝 ((0 : Plane),T), det (flow w) v = det x v → w.2 = τ w.1

variable {X : Plane → Plane} {C : Set Plane}

theorem tour (ha : AnalyticOnNhd ℝ X univ) (hc : IsPeriodicOrbit X C) : Nonempty (Tour X C) := by
  have hreg := @IsPeriodicOrbit.ne_zero _ _ _ X C hc ha.contDiff
  obtain ⟨γ,hγ,hper,hn,he⟩ := hc
  have hγ' := continuous_iff_continuousAt.mpr fun t => (hγ t).continuousAt
  obtain ⟨T,hT,hp⟩ := periods_eq_zmultiples hγ' hn hper
  have hper' : Periodic γ T := show T ∈ periods γ from hp.symm ▸ AddSubgroup.mem_zmultiples T
  let x := γ 0
  have hf : γ T = x := hper'.eq
  have hi : ∀ t ∈ Ioo 0 T, γ t ≠ x := by
    have h := solution_injOn_period (ha.contDiff (n := 1)).locallyLipschitz hγ hT hp 0
    rw [zero_add] at h
    exact fun t ht e => ht.1.ne' (h ⟨ht.1.le,ht.2⟩ ⟨le_rfl,hT⟩ e)
  have hr : ∀ t, X (γ t) ≠ 0 := fun t => hreg (he ▸ mem_range_self t)
  let v := J (X x)
  have hv : det (X x) v ≠ 0 := (det_J_pos (hr 0)).ne'
  let F := fun q : ℝ × Plane => rotate X q.1 q.2
  have hd : ∀ t ∈ Icc 0 T, GermFlow.Solution F 0 γ t := by
    intro t _
    exact ⟨by simpa [F] using hγ t,analytic_rotate ha _⟩
  obtain ⟨f,U,hU,δ,hδ,href,hrun⟩ := GermFlow.analytic_along (0 : ℝ) hT.le hd
  let u := fun q : Plane => (q.2,point x v q.1)
  have hu (q) : AnalyticAt ℝ u q := analyticAt_snd.prod ((point_analytic ..).comp analyticAt_fst)
  have h₀ : u 0 = (0,γ 0) := by simp [u,x]
  let ψ := fun p : Plane × ℝ => f (u p.1,p.2)
  have heq (t) (ht : t ∈ Icc 0 T) : ψ (0,t) = γ t := by simpa [ψ,h₀] using href t ht
  have hevent : ∀ᶠ q in 𝓝 (0 : Plane), ψ (q,0) = point x v q.1 ∧
      ∀ t ∈ Ioo (-δ) (T+δ), AnalyticAt ℝ ψ (q,t) ∧
        HasDerivAt (fun s => ψ (q,s)) (rotate X q.2 (ψ (q,t))) t := by
    filter_upwards [(hu 0).continuousAt (h₀.symm ▸ hU)] with q hq
    refine ⟨(hrun _ hq).1,fun t ht => ?_⟩
    obtain ⟨han,hs,_⟩ := (hrun _ hq).2 t ht
    exact ⟨han.comp_of_eq (((hu q).comp_of_eq analyticAt_fst rfl).prod analyticAt_snd) rfl,hs⟩
  let g := fun w => det (ψ w) v
  have event (t) (ht : t ∈ Icc 0 T) (hx : γ t = x) :
      ∃ τ : Plane → ℝ, τ 0 = t ∧ AnalyticAt ℝ τ 0 ∧
        (∀ᶠ q in 𝓝 0, det (ψ (q,τ q)) v = det x v) ∧
        (∀ᶠ w in 𝓝 ((0 : Plane),t), det (ψ w) v = det x v → w.2 = τ w.1) := by
    obtain ⟨han,hs⟩ := hevent.self_of_nhds.2 t
      ⟨(neg_neg_of_pos hδ).trans_le ht.1,ht.2.trans_lt (lt_add_of_pos_right _ hδ)⟩
    have hg : AnalyticAt ℝ g (0,t) :=
      ((analyticAt_fst.comp han).mul analyticAt_const).sub ((analyticAt_snd.comp han).mul analyticAt_const)
    have hder : deriv (fun s => g (0,s)) t ≠ 0 := by
      have h := (det_deriv hs (hasDerivAt_const t v)).deriv
      simp [heq t ht,hx,det] at h
      exact h.symm ▸ hv
    obtain ⟨τ,hτ,hτa,hτe,hτu⟩ := analytic_event hg hder
    have hgx : g (0,t) = det x v := congrArg (fun y => det y v) ((heq t ht).trans hx)
    rw [hgx] at hτe hτu
    exact ⟨τ,hτ,hτa,hτe,hτu.mono fun _ h e => (h.mp e).symm⟩
  obtain ⟨τ,hτ,hτa,hτe,hτu⟩ := event T (right_mem_Icc.mpr hT.le) hf
  obtain ⟨σ,_,_,_,hσu⟩ := event 0 (left_mem_Icc.mpr hT.le) rfl
  have hu₀ : ∀ᶠ q in 𝓝 (0 : Plane), σ q = 0 := by
    filter_upwards [(continuousAt_id.prodMk continuousAt_const).tendsto.eventually hσu,hevent] with q hq hs
    exact (hq (by rw [id_eq,hs.1,det_point])).symm
  refine ⟨⟨x,v,γ,T,hT,rfl,hf,hv,hγ,hr,he,hi,ψ,heq,δ,hδ,hevent,τ,hτ,hτa,hτe,?_,hτu⟩⟩
  filter_upwards [hσu,continuousAt_fst.tendsto.eventually hu₀] with w hw he
  exact fun e => (hw e).trans he

namespace Tour

variable (D : Tour X C)

theorem v_ne : D.v ≠ 0 := fun h => D.transv (by simp [h,det])

theorem interval : Icc 0 D.T ⊆ Ioo (-D.δ) (D.T+D.δ) :=
  fun _ ht => ⟨(neg_neg_of_pos D.hδ).trans_le ht.1,ht.2.trans_lt (lt_add_of_pos_right _ D.hδ)⟩

theorem analytic_flow {t : ℝ} (ht : t ∈ Icc 0 D.T) : AnalyticAt ℝ D.flow (0,t) :=
  (D.run.self_of_nhds.2 t (D.interval ht)).1

public def ret (q : Plane) := coord D.x D.v (D.flow (q,D.τ q))

public def disp (q : Plane) := D.ret q - q.1

theorem endpoint : ∀ᶠ q in 𝓝 (0 : Plane), D.flow (q,D.τ q) = point D.x D.v (D.ret q) :=
  D.hit.mono fun _ h => (point_coord D.v_ne h).symm

theorem ret_eq : D.ret 0 = 0 := by
  rw [ret,D.τ_eq,D.ref D.T (right_mem_Icc.mpr D.positive.le),D.final]
  simp [coord]

theorem disp_eq : D.disp 0 = 0 := by simp [disp,D.ret_eq]

theorem analytic_ret : AnalyticAt ℝ D.ret 0 := by
  have ha := D.analytic_flow (right_mem_Icc.mpr D.positive.le)
  exact (coord_analytic ..).comp (ha.comp_of_eq (analyticAt_id.prod D.time) (by rw [D.τ_eq]))

theorem analytic_disp : AnalyticAt ℝ D.disp 0 := D.analytic_ret.sub analyticAt_fst

theorem transverse (ha : AnalyticOnNhd ℝ X univ) : deriv (fun μ => D.disp (0,μ)) 0 ≠ 0 := by
  let c : ℝ → Plane := fun μ => (0,μ)
  have hc : HasDerivAt c (0,1) 0 := (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
  have hlim : Tendsto c (𝓝 0) (𝓝 0) := hc.continuousAt
  have h₀ := D.analytic_flow (left_mem_Icc.mpr D.positive.le)
  have hz : variation D.flow 0 = 0 := by
    have hu := h₀.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
      (hc.prodMk (hasDerivAt_const 0 (0 : ℝ))) rfl
    have he : (fun μ => D.flow (c μ,0)) =ᶠ[𝓝 0] (fun _ => D.x) :=
      (hlim.eventually D.run).mono fun _ h => h.1.trans (point_zero ..)
    exact (hu.congr_of_eventuallyEq he.symm).unique (hasDerivAt_const _ _)
  have hpos := det_variation_pos D.positive ha D.ode D.regular D.ref
    (fun t ht => D.run.mono fun _ h => h.2 t (D.interval ht)) hz
  rw [D.final] at hpos
  have hT := D.analytic_flow (right_mem_Icc.mpr D.positive.le)
  have ht := D.time.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hc rfl
  let k := fderiv ℝ D.τ 0 (0,1)
  let L := fderiv ℝ D.flow (0,D.T)
  have hd : L (0,1) = X D.x := by
    have h := (Dulac.Periodic.time_derivative hT.differentiableAt).unique
      (D.run.self_of_nhds.2 D.T (D.interval (right_mem_Icc.mpr D.positive.le))).2
    simpa [D.ref D.T (right_mem_Icc.mpr D.positive.le),D.final] using h
  have hEnd := hT.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hc.prodMk ht)
    (show (0,D.T) = (c 0,D.τ (c 0)) from Prod.ext rfl D.τ_eq.symm)
  intro h
  have hret : HasDerivAt (fun μ => D.ret (c μ)) 0 0 := by
    have h' := D.analytic_ret.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hc rfl
    refine h'.differentiableAt.hasDerivAt.congr_deriv ?_
    simpa only [disp,sub_zero,comp_def,c] using h
  have hp := (point_analytic D.x D.v _).differentiableAt.hasFDerivAt.comp_hasDerivAt 0 hret
  have he : (fun μ => D.flow (c μ,D.τ (c μ))) =ᶠ[𝓝 0] (fun μ => point D.x D.v (D.ret (c μ))) :=
    hlim.eventually D.endpoint
  have hL : L ((0,1),k) = 0 := (hEnd.unique (hp.congr_of_eventuallyEq he)).trans (map_zero _)
  have hk : (((0,1),k) : Plane × ℝ) = ((0,1),0) + k • (0,1) := by simp
  rw [hk,map_add,map_smul,hd] at hL
  change variation D.flow D.T + k • X D.x = 0 at hL
  rw [eq_neg_of_add_eq_zero_left hL] at hpos
  have he' : det (X D.x) (-(k • X D.x)) = 0 := by simp [det]; ring
  exact hpos.ne' he'

end Tour
end
end Hilbert16.Rotation
end -- module Hilbert16.Rotation.Tour

section -- module Hilbert16.Rotation.Arc



/-!
# First returns and simple zeros

Compactness of the elapsed-time interval and uniqueness of the two
event germs exclude earlier hits of a small local section. This
ensures that different roots give different geometric orbits.
-/

open Dulac Set Filter Function
open scoped Topology

namespace Hilbert16.Rotation.Tour

noncomputable section

variable {X : Plane → Plane} {C : Set Plane} (D : Tour X C)

private theorem uniform_arc {A : Type*} [TopologicalSpace A] {a : A} {τ : A → ℝ}
    (ha : ContinuousAt τ a) (hp : 0 < τ a) {P : A → ℝ → Prop}
    (h : ∀ t ∈ Icc 0 (τ a), ∀ᶠ w in 𝓝 (a,t), P w.1 w.2) :
    ∀ᶠ q in 𝓝 a, ∀ t ∈ Icc 0 (τ q), P q t := by
  have hu : ∀ᶠ q in 𝓝 a, ∀ b ∈ Icc (0:ℝ) 1, P q (b*τ q) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro b hb
    have ht : b*τ a ∈ Icc 0 (τ a) := ⟨mul_nonneg hb.1 hp.le, mul_le_of_le_one_left hp.le hb.2⟩
    have hh : ContinuousAt (fun w : A × ℝ => (w.1,w.2*τ w.1)) (a,b) :=
      continuousAt_fst.prodMk (continuousAt_snd.mul (ha.comp continuousAt_fst))
    exact hh.tendsto.eventually (h _ ht)
  filter_upwards [hu,ha (Ioi_mem_nhds hp)] with q hq hp'
  intro t ht
  change 0 < τ q at hp'
  simpa only [div_mul_cancel₀ _ hp'.ne'] using
    hq (t/τ q) ⟨div_nonneg ht.1 hp'.le,(div_le_one hp').mpr ht.2⟩

theorem no_early : ∀ᶠ p in 𝓝 ((0 : Plane), (0 : ℝ)),
    ∀ t ∈ Ioo 0 (D.τ p.1), D.flow (p.1,t) ≠ point D.x D.v p.2 := by
  let τ := fun p : Plane × ℝ => D.τ p.1
  have hτ : τ (0,0) = D.T := D.τ_eq
  have hc : ContinuousAt τ (0,0) := D.time.continuousAt.comp_of_eq continuousAt_fst rfl
  let P := fun (p : Plane × ℝ) t =>
    t ∈ Ioo 0 (τ p) → D.flow (p.1,t) ≠ point D.x D.v p.2
  have he : ∀ᶠ p in 𝓝 ((0 : Plane), (0 : ℝ)), ∀ t ∈ Icc 0 (τ p), P p t := by
    apply uniform_arc hc (hτ.symm ▸ D.positive)
    rw [hτ]
    intro t ht
    let f := fun w : (Plane × ℝ) × ℝ => (w.1.1,w.2)
    have hf : ContinuousAt f ((0,0),t) := continuousAt_fst.fst.prodMk continuousAt_snd
    rcases ht.1.eq_or_lt with rfl|h₀
    · filter_upwards [hf.tendsto.eventually D.start_unique] with w hw ha he
      apply ha.1.ne'
      exact hw ((congrArg (fun z => det z D.v) he).trans (det_point ..))
    rcases ht.2.eq_or_lt with rfl|hT
    · filter_upwards [hf.tendsto.eventually D.end_unique] with w hw ha he
      apply ha.2.ne
      exact hw ((congrArg (fun z => det z D.v) he).trans (det_point ..))
    let k := fun w : (Plane × ℝ) × ℝ => D.flow (f w) - point D.x D.v w.1.2
    have hk : ContinuousAt k ((0,0),t) :=
      ((D.analytic_flow ht).continuousAt.comp_of_eq hf rfl).sub
        ((point_analytic ..).continuousAt.comp continuousAt_fst.snd)
    have hn : k ((0,0),t) ≠ 0 := by
      simpa [k,f,D.ref t ht,sub_ne_zero] using D.first t ⟨h₀,hT⟩
    filter_upwards [hk.eventually_ne hn] with w hw _ h
    exact hw (sub_eq_zero.mpr h)
  exact he.mono fun _ h t ht => h t (Ioo_subset_Icc_self ht) ht

public def path (μ : ℝ) (p : Plane) := D.flow ((p.1,μ),p.2)

public def orbit (q : Plane) := (fun t => D.flow (q,t)) '' Ico 0 (D.τ q)

theorem inside {U : Set Plane} (ho : IsOpen U) (hu : C ⊆ U) :
    ∀ᶠ q in 𝓝 (0 : Plane), D.orbit q ⊆ U := by
  have he : ∀ᶠ q in 𝓝 (0 : Plane), ∀ t ∈ Icc 0 (D.τ q), D.flow (q,t) ∈ U := by
    apply uniform_arc D.time.continuousAt (D.τ_eq.symm ▸ D.positive)
    rw [D.τ_eq]
    intro t ht
    have hm : D.flow (0,t) ∈ U := by rw [D.ref t ht]; exact hu (D.image.subset (mem_range_self t))
    exact (D.analytic_flow ht).continuousAt (ho.mem_nhds hm)
  filter_upwards [he] with q hq
  rintro _ ⟨t,ht,rfl⟩
  exact hq _ (Ico_subset_Icc_self ht)

public def Runs (p : Plane) : Prop :=
  Travels (rotate X p.2) (point D.x D.v) (D.path p.2) (fun a => D.τ (a,p.2)) p.1 ∧
    D.flow (p,D.τ p) = point D.x D.v (D.ret p) ∧
    det (rotate X p.2 (point D.x D.v p.1)) D.v ≠ 0

theorem runs (ha : AnalyticOnNhd ℝ X univ) : ∀ᶠ q in 𝓝 (0 : Plane), D.Runs q := by
  let k := fun q : Plane => rotate X q.2 (point D.x D.v q.1)
  have hk : ContinuousAt k 0 := (analytic_rotate ha _).continuousAt.comp
    (continuousAt_snd.prodMk ((point_analytic ..).continuousAt.comp continuousAt_fst))
  have htr : ∀ᶠ q in 𝓝 (0 : Plane), det (k q) D.v ≠ 0 :=
    ((hk.fst.mul continuousAt_const).sub (hk.snd.mul continuousAt_const)).eventually_ne
      (by simpa [k,det] using D.transv)
  have hτ : D.τ 0 ∈ Ioo 0 (D.T+D.δ) := by
    rw [D.τ_eq]; exact ⟨D.positive,lt_add_of_pos_right _ D.hδ⟩
  filter_upwards [D.run,D.endpoint,D.time.eventually_analyticAt,htr,
    D.time.continuousAt (isOpen_Ioo.mem_nhds hτ)] with q hq he ht hn hτ'
  have hh : Icc 0 (D.τ q) ⊆ Ioo (-D.δ) (D.T+D.δ) :=
    fun _ h => ⟨(neg_neg_of_pos D.hδ).trans_le h.1,h.2.trans_lt hτ'.2⟩
  refine ⟨⟨hτ'.1,ht.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl,hq.1,?_,?_⟩,he,hn⟩
  · exact fun t h => (hq.2 _ (hh h)).1.comp_of_eq
      ((analyticAt_fst.prod analyticAt_const).prod analyticAt_snd) rfl
  exact fun t h => (hq.2 _ (hh h)).2

theorem periodic {p : Plane} (hr : D.Runs p) (hz : D.disp p = 0) :
    IsPeriodicOrbit (rotate X p.2) (D.orbit p) := by
  have he : D.ret p = p.1 := sub_eq_zero.mp hz
  exact hr.1.closed (hr.2.1.trans (congrArg _ he)) (fun h => hr.2.2 (by simp [h,det]))

theorem point_mem {p : Plane} (hr : D.Runs p) : point D.x D.v p.1 ∈ D.orbit p :=
  ⟨0,⟨le_rfl,hr.1.pos⟩,hr.1.start⟩

theorem only_point (ha : AnalyticOnNhd ℝ X univ) :
    ∀ᶠ p in 𝓝 ((0 : Plane),(0 : ℝ)), point D.x D.v p.2 ∈ D.orbit p.1 → p.2 = p.1.1 := by
  filter_upwards [D.no_early,continuousAt_fst.tendsto.eventually (D.runs ha)] with p he hr
  rintro ⟨t,ht,h⟩
  rcases ht.1.eq_or_lt with rfl|hp
  · exact point_injective D.v_ne (h.symm.trans hr.1.start)
  exact (he _ ⟨hp,ht.2⟩ h).elim

theorem isolated (ha : AnalyticOnNhd ℝ X univ) (hc : IsLimitCycle X C) :
    ∀ᶠ r in 𝓝 (0 : ℝ), D.disp (r,0) = 0 → r = 0 := by
  obtain ⟨U,ho,hu,hi⟩ := hc.2
  have hl : Tendsto (fun r : ℝ => (r,0)) (𝓝 0) (𝓝 (0 : Plane)) :=
    (continuousAt_id.prodMk continuousAt_const).tendsto
  filter_upwards [hl.eventually (D.runs ha),hl.eventually (D.inside ho hu),
    (hl.prodMk_nhds tendsto_const_nhds).eventually (D.only_point ha)] with r hr hm he hz
  have hp := D.periodic hr hz
  rw [rotate_zero] at hp
  have horb := hi _ hp hm
  symm
  apply he
  rw [point_zero,horb,← D.initial]
  exact D.image.subset (mem_range_self 0)

theorem hyperbolic (ha : AnalyticOnNhd ℝ X univ) :
    ∀ᶠ q in 𝓝 (0 : Plane), D.disp q = 0 → deriv (fun r => D.disp (r,q.2)) q.1 ≠ 0 →
      IsHyperbolicOrbit (rotate X q.2) (D.orbit q) := by
  have hl : Tendsto (fun q : Plane => (q,q.1)) (𝓝 0) (𝓝 ((0 : Plane),(0 : ℝ))) :=
    (continuousAt_id.prodMk continuousAt_fst).tendsto
  filter_upwards [eventually_eventually_nhds.mpr (D.runs ha),D.analytic_ret.eventually_analyticAt,
    hl.eventually (eventually_eventually_nhds.mpr D.no_early)] with q hr ha' he hz hder
  let R := fun r => D.ret (r,q.2)
  have hR : AnalyticAt ℝ R q.1 := ha'.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
  have hd : deriv R q.1 ≠ 1 := by
    have hh := (hR.differentiableAt.hasDerivAt.sub (hasDerivAt_id' q.1)).deriv
    exact sub_ne_zero.mp (hh ▸ hder)
  refine ⟨D.periodic hr.self_of_nhds hz,D.x,D.v,q.1,D.path q.2,(fun a => D.τ (a,q.2)),R,
    hr.self_of_nhds.2.2,sub_eq_zero.mp hz,hR,hd,rfl,?_,?_⟩
  · have hl' : Tendsto (fun a => (a,q.2)) (𝓝 q.1) (𝓝 q) :=
      (continuousAt_id.prodMk continuousAt_const).tendsto
    exact (hl'.eventually hr).mono fun _ h => ⟨h.1,h.2.1⟩
  have hh : Tendsto (fun p : Plane => ((p.1,q.2),p.2)) (𝓝 (q.1,q.1)) (𝓝 (q,q.1)) :=
    ((continuousAt_fst.prodMk continuousAt_const).prodMk continuousAt_snd).tendsto
  exact hh.eventually he

end
end Hilbert16.Rotation.Tour
end -- module Hilbert16.Rotation.Arc

section -- module Hilbert16.Rotation.Branch



/-!
# The two sides of the analytic displacement branch (§3.3, Step 2)

For the lower bound it suffices to produce one simple root from
each side of the branch, with a possibly different sign of the
parameter for each side. This avoids assigning an explicit order
of vanishing to the displacement.
-/

open Dulac Set Filter Function
open scoped Topology

namespace Hilbert16.Rotation

noncomputable section

private theorem derivative_ne {g : ℝ → ℝ} (hg : AnalyticAt ℝ g 0)
    (hz : ∀ᶠ r in 𝓝 (0:ℝ), g r = g 0 → r = 0) :
    ∀ᶠ r in 𝓝 (0:ℝ), r ≠ 0 → deriv g r ≠ 0 := by
  rcases hg.deriv.eventually_eq_zero_or_eventually_ne_zero with h|h
  · obtain ⟨ε,hε,he⟩ := Metric.eventually_nhds_iff.mp (hg.eventually_analyticAt.and (h.and hz))
    have h' {r : ℝ} (hr : r ∈ Ioo (-ε) ε) := he (show dist r 0 < ε by simpa [abs_lt] using hr)
    have hmid : ε/2 ∈ Ioo (-ε) ε := by constructor <;> linarith
    have hconst : g (ε/2) = g 0 :=
      isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
        (fun _ hx => (h' hx).1.differentiableAt.differentiableWithinAt)
        (fun _ hx => (h' hx).2.1) hmid ⟨neg_neg_of_pos hε,hε⟩
    have := (h' hmid).2.2 hconst
    linarith
  exact eventually_nhdsWithin_iff.mp h

/-- The punctured graph of the parameter function consists of
simple zeros in the section coordinate. -/
theorem simple_branch {F : Plane → ℝ} (hf : AnalyticAt ℝ F 0) (h₀ : F 0 = 0)
    (hμ : deriv (fun μ => F (0,μ)) 0 ≠ 0)
    (hi : ∀ᶠ r in 𝓝 (0:ℝ), F (r,0) = 0 → r = 0) :
    ∃ g : ℝ → ℝ, g 0 = 0 ∧ AnalyticAt ℝ g 0 ∧
      ∀ᶠ r in 𝓝 (0:ℝ), r ≠ 0 → g r ≠ 0 ∧ F (r,g r) = 0 ∧ deriv (fun s => F (s,g r)) r ≠ 0 := by
  obtain ⟨g,he,hg,hev,_⟩ := analytic_event (a := 0) (t := 0) hf hμ
  change (∀ᶠ r in 𝓝 (0:ℝ), F (r,g r) = F 0) at hev
  rw [h₀] at hev
  have hz : ∀ᶠ r in 𝓝 (0:ℝ), g r = g 0 → r = 0 := by
    filter_upwards [hi,hev] with r hr hF heq
    rw [heq,he] at hF
    exact hr hF
  have hg' := derivative_ne hg hz
  have hd : fderiv ℝ F 0 (0,1) ≠ 0 := by
    have H := hf.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
      ((hasDerivAt_const 0 (0:ℝ)).prodMk (hasDerivAt_id' 0)) rfl
    exact H.deriv ▸ hμ
  have hdf : ∀ᶠ p in 𝓝 (0:Plane), fderiv ℝ F p (0,1) ≠ 0 :=
    (hf.fderiv.continuousAt.clm_apply continuousAt_const).eventually_ne hd
  have hl : Tendsto (fun r => (r,g r)) (𝓝 0) (𝓝 (0:Plane)) := by
    have h := (continuousAt_id.prodMk hg.continuousAt).tendsto
    simpa only [id_eq,he,show ((0,0):Plane) = 0 from rfl] using h
  refine ⟨g,he,hg,?_⟩
  filter_upwards [hz,hg',hg.eventually_analyticAt,hl.eventually hdf,
    hl.eventually hf.eventually_analyticAt,eventually_eventually_nhds.mpr hev] with r hr hder ha hdf' hF hEq hne
  refine ⟨fun h => hne (hr (h.trans he.symm)),hEq.self_of_nhds,?_⟩
  let L := fderiv ℝ F (r,g r)
  have hchain := hF.differentiableAt.hasFDerivAt.comp_hasDerivAt r
    ((hasDerivAt_id' r).prodMk ha.differentiableAt.hasDerivAt)
  have hEq' : (fun s => F (s,g s)) =ᶠ[𝓝 r] (fun _ => 0) := hEq
  have hL : L (1,deriv g r) = 0 :=
    (hchain.congr_of_eventuallyEq hEq'.symm).unique (hasDerivAt_const _ _)
  have hx := hF.differentiableAt.hasFDerivAt.comp_hasDerivAt r
    ((hasDerivAt_id' r).prodMk (hasDerivAt_const r (g r)))
  intro hzero
  have hL' : L (1,0) = 0 := hx.deriv.symm.trans hzero
  have hh : ((1,deriv g r):Plane) = (1,0) + deriv g r • (0,1) := by simp
  rw [hh,map_add,map_smul,hL',zero_add,smul_eq_mul] at hL
  exact mul_ne_zero (hder hne) hdf' hL

public def signed (b : Bool) (a : ℝ) : ℝ := if b then a else -a

private theorem root {g : ℝ → ℝ} {x : ℝ} (h₀ : g 0 = 0)
    (h : ContinuousOn g (uIcc 0 x)) (hne : g x ≠ 0) :
    ∃ b : Bool, ∀ᶠ a in 𝓝[>] (0:ℝ), ∃ r ∈ uIcc 0 x, r ≠ 0 ∧ g r = signed b a := by
  have hIv := intermediate_value_uIcc h
  rw [h₀] at hIv
  rcases lt_or_gt_of_ne hne with hn|hp
  · refine ⟨false,?_⟩
    filter_upwards [Ioo_mem_nhdsGT (neg_pos.mpr hn)] with a ha
    have hm : -a ∈ uIcc 0 (g x) := by rw [uIcc_of_ge hn.le]; constructor <;> linarith [ha.1,ha.2]
    obtain ⟨r,hr,he⟩ := hIv hm
    exact ⟨r,hr,fun h => by rw [h,h₀] at he; linarith [ha.1],he⟩
  refine ⟨true,?_⟩
  filter_upwards [Ioo_mem_nhdsGT hp] with a ha
  have hm : a ∈ uIcc 0 (g x) := by rw [uIcc_of_le hp.le]; exact Ioo_subset_Icc_self ha
  obtain ⟨r,hr,he⟩ := hIv hm
  exact ⟨r,hr,fun h => by rw [h,h₀] at he; linarith [ha.1],he⟩

theorem two_sides {X : Plane → Plane} (ha : AnalyticOnNhd ℝ X univ) {C U : Set Plane}
    (hc : IsLimitCycle X C) (ho : IsOpen U) (hu : C ⊆ U) :
    ∃ sign : Bool → Bool, ∀ᶠ a in 𝓝[>] (0:ℝ), ∃ f : Bool → Set Plane, Injective f ∧
      ∀ b, IsHyperbolicOrbit (rotate X (signed (sign b) a)) (f b) ∧ f b ⊆ U := by
  obtain ⟨D⟩ := tour ha hc.1
  obtain ⟨g,he,hg,hs⟩ :=
    simple_branch D.analytic_disp D.disp_eq (D.transverse ha) (D.isolated ha hc)
  let p := fun r => (r,g r)
  have hl : Tendsto p (𝓝 0) (𝓝 (0:Plane)) := by
    have h := (continuousAt_id.prodMk hg.continuousAt).tendsto
    simpa only [id_eq,he,show ((0,0):Plane) = 0 from rfl] using h
  let f := fun r => D.orbit (p r)
  obtain ⟨A,hA,B,hB,hab⟩ := mem_nhds_prod_iff.mp (D.only_point ha)
  have hev : ∀ᶠ r in 𝓝 (0:ℝ), ContinuousAt g r ∧ point D.x D.v r ∈ f r ∧ p r ∈ A ∧ r ∈ B ∧
      (r ≠ 0 → g r ≠ 0 ∧ IsHyperbolicOrbit (rotate X (g r)) (f r) ∧ f r ⊆ U) := by
    filter_upwards [hg.eventually_analyticAt,hs,hl.eventually (D.hyperbolic ha),
      hl.eventually (D.inside ho hu),hl.eventually (D.runs ha),hl hA,hB] with r hr hs hh hi hr' hA' hB'
    refine ⟨hr.continuousAt,D.point_mem hr',hA',hB',?_⟩
    exact fun hn => ⟨(hs hn).1,hh (hs hn).2.1 (hs hn).2.2,hi⟩
  obtain ⟨ε,hε,he'⟩ := Metric.eventually_nhds_iff.mp hev
  let x := ε/2
  have hx : 0 < x := half_pos hε
  have hdata {r : ℝ} (hr : r ∈ Icc (-x) x) :=
    he' (show dist r 0 < ε by rw [Real.dist_eq,sub_zero,abs_lt]; dsimp [x] at hr; constructor <;> linarith [hr.1,hr.2])
  have hminus : uIcc 0 (-x) ⊆ Icc (-x) x := by
    rw [uIcc_of_ge (neg_nonpos.mpr hx.le)]
    exact Icc_subset_Icc le_rfl hx.le
  have hplus : uIcc 0 x ⊆ Icc (-x) x := by
    rw [uIcc_of_le hx.le]
    exact Icc_subset_Icc (neg_nonpos.mpr hx.le) le_rfl
  have H (y : ℝ) (hy : uIcc 0 y ⊆ Icc (-x) x) (hne : y ≠ 0) :=
    root he (fun r hr => (hdata (hy hr)).1.continuousWithinAt)
      ((hdata (hy right_mem_uIcc)).2.2.2.2 hne).1
  obtain ⟨s,hm⟩ := H (-x) hminus (neg_ne_zero.mpr hx.ne')
  obtain ⟨t,hp⟩ := H x hplus hx.ne'
  refine ⟨(fun b => if b then t else s),?_⟩
  filter_upwards [hm,hp] with a hm' hp'
  obtain ⟨u,hu₁,hu₂,hu₃⟩ := hm'
  obtain ⟨v,hv₁,hv₂,hv₃⟩ := hp'
  have du := hdata (hminus hu₁)
  have dv := hdata (hplus hv₁)
  have hd : f u ≠ f v := by
    intro eq
    have e : u = v := hab (a := (p v,u)) ⟨dv.2.2.1,du.2.2.2.1⟩ (eq.subset du.2.1)
    rw [uIcc_of_ge (neg_nonpos.mpr hx.le)] at hu₁
    rw [uIcc_of_le hx.le,← e] at hv₁
    exact hu₂ (le_antisymm hu₁.2 hv₁.1)
  refine ⟨(fun b => if b then f v else f u),?_,?_⟩
  · intro b c h
    cases b <;> cases c <;> simp_all
  intro b
  cases b
  · exact hu₃ ▸ (du.2.2.2.2 hu₂).2
  exact hv₃ ▸ (dv.2.2.2.2 hv₂).2

end
end Hilbert16.Rotation
end -- module Hilbert16.Rotation.Branch

section -- module Hilbert16.Rotation



/-!
# Hyperbolic realization by rotation (Lemma 3.9)

The two sides of every displacement branch each give one orbit
for a fixed sign of the rotation. At least half of these sides
work for one common sign. Thus the lower bound holds in the
union of the chosen neighbourhoods, even when some of them
contain no surviving orbit.
-/

open Dulac Set Filter Function
open scoped Topology

namespace Hilbert16
namespace Rotation

noncomputable section

private theorem majority {A : Type*} [Fintype A] (sign : A × Bool → Bool) :
    ∃ b, Fintype.card A ≤ (Finset.univ.filter fun i => sign i = b).card := by
  classical
  have h := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => sign i = true)
  have he : (Finset.univ.filter fun i => ¬ sign i = true) =
      (Finset.univ.filter fun i => sign i = false) := by ext; simp
  rw [he,Finset.card_univ,Fintype.card_prod,Fintype.card_bool] at h
  by_cases ht : Fintype.card A ≤ (Finset.univ.filter fun i => sign i = true).card
  · exact ⟨true,ht⟩
  exact ⟨false,by omega⟩

/-- Lemma 3.9 for analytic fields, with the rotation parametrized
by its sign and its positive magnitude. -/
theorem aggregate {X : Plane → Plane} (ha : AnalyticOnNhd ℝ X univ)
    (s : Finset (Set Plane)) (N : s → Set Plane)
    (hs : ∀ i : s, IsLimitCycle X i.val ∧ IsOpen (N i) ∧ i.val ⊆ N i)
    (hd : Pairwise (fun i j => Disjoint (N i) (N j))) :
    ∃ b : Bool, ∃ δ > (0:ℝ), ∀ a ∈ Ioo 0 δ, ∃ t : Finset (Set Plane),
      s.card ≤ t.card ∧ ∀ C ∈ t, IsHyperbolicOrbit (rotate X (signed b a)) C ∧ C ⊆ ⋃ i, N i := by
  classical
  choose sign h using fun i => two_sides ha (hs i).1 (hs i).2.1 (hs i).2.2
  let σ := fun z : s × Bool => sign z.1 z.2
  obtain ⟨b,hb⟩ := majority σ
  let v := Finset.univ.filter fun z => σ z = b
  have ht : s.card ≤ v.card := by simpa only [Fintype.card_coe] using hb
  have he : ∀ᶠ a in 𝓝[>] (0:ℝ), ∃ t : Finset (Set Plane), s.card ≤ t.card ∧
      ∀ C ∈ t, IsHyperbolicOrbit (rotate X (signed b a)) C ∧ C ⊆ ⋃ i, N i := by
    filter_upwards [eventually_all.mpr h] with a H
    choose f hfi hf using H
    let F := fun z : s × Bool => f z.1 z.2
    have hi : Injective F := by
      rintro ⟨i,u⟩ ⟨j,w⟩ e
      change f i u = f j w at e
      have hij : i = j := by
        by_contra hn
        obtain ⟨x,hx⟩ := (hf i u).1.1.isConnected.nonempty
        exact Set.disjoint_left.mp (hd hn) ((hf i u).2 hx) ((hf j w).2 (e.subset hx))
      subst j
      exact Prod.ext rfl (hfi i e)
    refine ⟨v.image F,?_,?_⟩
    · rwa [Finset.card_image_of_injective _ hi]
    intro C hC
    obtain ⟨⟨i,w⟩,hw,rfl⟩ := Finset.mem_image.mp hC
    have e : sign i w = b := (Finset.mem_filter.mp hw).2
    refine ⟨?_,(hf i w).2.trans (subset_iUnion N i)⟩
    rw [← e]
    exact (hf i w).1
  obtain ⟨δ,hδ,hδ'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  exact ⟨b,δ,hδ,fun _ hm => hδ' hm⟩

theorem disjoint_neighbourhoods {X : Plane → Plane} (hX : LocallyLipschitz X)
    (s : Finset (Set Plane)) (hs : ∀ C ∈ s, IsPeriodicOrbit X C) :
    ∃ N : s → Set Plane, (∀ i : s, IsOpen (N i) ∧ i.val ⊆ N i) ∧
      Pairwise (fun i j => Disjoint (N i) (N j)) := by
  have hd : Pairwise (fun i j : s => Disjoint (𝓝ˢ i.val) (𝓝ˢ j.val)) := by
    intro i j hn
    have hi := hs i.val i.property
    have hj := hs j.val j.property
    have h : Disjoint i.val j.val := Set.disjoint_left.mpr fun x hx hy =>
      hn (Subtype.ext (hi.eq_of_meet hj hX ⟨x,hx,hy⟩))
    exact (SeparatedNhds.of_isCompact_isCompact_isClosed hi.isCompact hj.isCompact
      hj.isCompact.isClosed h).disjoint_nhdsSet
  exact hd.exists_mem_filter_basis_of_disjoint (fun i : s => hasBasis_nhdsSet i.val)

end
end Rotation

/-- Lemma 3.9 in the form used in §3.5. Inside a given open set,
we can realize at least as many hyperbolic periodic orbits as any
selected finite collection of limit cycles, without raising the degree. -/
theorem realize_hyperbolic {P Q : Poly} {d : ℕ} (hp : P.totalDegree ≤ d) (hq : Q.totalDegree ≤ d)
    {U : Set Plane} (ho : IsOpen U) (s : Finset (Set Plane))
    (hs : ∀ C ∈ s, IsLimitCycle (field P Q) C ∧ C ⊆ U) :
    ∃ P' Q' : Poly, P'.totalDegree ≤ d ∧ Q'.totalDegree ≤ d ∧
      ∃ t : Finset (Set Plane), s.card ≤ t.card ∧ ∀ C ∈ t, IsHyperbolicOrbit (field P' Q') C ∧ C ⊆ U := by
  obtain ⟨N,hN,hd⟩ := Rotation.disjoint_neighbourhoods (contDiff_field P Q).locallyLipschitz
    s (fun C hC => (hs C hC).1.1)
  let M := fun i => N i ∩ U
  have hm (i : s) : IsLimitCycle (field P Q) i.val ∧ IsOpen (M i) ∧ i.val ⊆ M i :=
    ⟨(hs _ i.property).1,(hN i).1.inter ho,subset_inter (hN i).2 (hs _ i.property).2⟩
  have hdis : Pairwise (fun i j => Disjoint (M i) (M j)) :=
    fun _ _ h => (hd h).mono inter_subset_left inter_subset_left
  obtain ⟨b,δ,hδ,h⟩ := Rotation.aggregate (analytic_field P Q) s M hm hdis
  obtain ⟨t,ht,h'⟩ := h (δ/2) ⟨half_pos hδ,half_lt_self hδ⟩
  let μ := Rotation.signed b (δ/2)
  obtain ⟨hu,hv⟩ := Rotation.rotate_degree hp hq μ
  refine ⟨_,_,hu,hv,t,ht,?_⟩
  rw [← Rotation.rotate_polynomial]
  exact fun C hC => ⟨(h' C hC).1,(h' C hC).2.trans (iUnion_subset fun _ => inter_subset_right)⟩

end Hilbert16
end -- module Hilbert16.Rotation

section -- module Hilbert16.Statement



/-!
# Theorem A, §1.1

A cycle is a geometric orbit image in the whole plane. Both polynomials
are unrestricted apart from their total degrees. The extended cardinal
is infinite for an infinite set of images.
-/

namespace Hilbert16

open Dulac

/-- The Hilbert number from §1.1, including the value ∞. -/
public noncomputable def H (d : ℕ) : ℕ∞ :=
  ⨆ (P : Poly) (Q : Poly) (_ : P.totalDegree ≤ d) (_ : Q.totalDegree ≤ d),
    (limitCycles (field P Q)).encard

public def DegreeBound (d B : ℕ) : Prop :=
  ∀ P Q : Poly, P.totalDegree ≤ d → Q.totalDegree ≤ d →
    (limitCycles (field P Q)).encard ≤ B

/-- The statement to prove. The integer B is chosen before the field. -/
public def TheoremA : Prop := ∀ d : ℕ, 1 ≤ d → ∃ B : ℕ, DegreeBound d B

theorem H_le_iff (d B : ℕ) : H d ≤ B ↔ DegreeBound d B := by
  simp only [H, iSup_le_iff, DegreeBound]

theorem finite_iff_degreeBound (d : ℕ) : H d < ⊤ ↔ ∃ B : ℕ, DegreeBound d B := by
  constructor
  · intro h
    obtain ⟨B, hB⟩ := ENat.ne_top_iff_exists.mp h.ne
    exact ⟨B, (H_le_iff _ _).mp hB.ge⟩
  · rintro ⟨B, hB⟩
    exact ((H_le_iff _ _).mpr hB).trans_lt (ENat.natCast_lt_top B)

theorem theoremA_iff : TheoremA ↔ ∀ d : ℕ, 1 ≤ d → H d < ⊤ := by
  simp only [TheoremA, finite_iff_degreeBound]

theorem H_mono : Monotone H := by
  intro d e h
  unfold H
  refine iSup_le fun P => iSup_le fun Q => iSup_le fun hp => iSup_le fun hq => ?_
  exact le_iSup_of_le P (le_iSup_of_le Q (le_iSup_of_le (hp.trans h) (le_iSup_of_le (hq.trans h) le_rfl)))

theorem TheoremA.dulac (h : TheoremA) : DulacFiniteness := by
  intro P Q
  obtain ⟨B, hb⟩ := h (max 1 (max P.totalDegree Q.totalDegree)) (le_max_left _ _)
  exact Set.finite_of_encard_le_coe (hb P Q ((le_max_left _ _).trans (le_max_right _ _))
    ((le_max_right _ _).trans (le_max_right _ _)))

end Hilbert16
end -- module Hilbert16.Statement

section -- module Hilbert16.Reduction



/-!
# From the square to the whole plane (Theorem 3.16, Step 2)

We apply rescaling and one signed rotation to a *finite selection*
of arbitrary size. No fixed-field finiteness assumption is needed.
-/

namespace Hilbert16
open Dulac Set

theorem H_one : H 1 = 0 := by
  apply le_antisymm _ zero_le
  apply (H_le_iff 1 0).mpr
  intro P Q hp hq
  simp [affine_no_cycles hp hq]

public def inSquare (P Q : Poly) : Set (Set Plane) :=
  {C | IsHyperbolicOrbit (field P Q) C ∧ C ⊆ Metric.ball 0 1}

theorem encard_bound_of_finsets {α : Type*} {S : Set α} {B : ℕ}
    (h : ∀ s : Finset α, (↑s : Set α) ⊆ S → s.card ≤ B) : S.encard ≤ B := by
  classical
  by_contra! hn
  have he : (↑(B+1) : ℕ∞) ≤ S.encard := by
    simpa using (ENat.add_one_le_iff (ENat.natCast_ne_top B)).mpr hn
  obtain ⟨T, hT, ht⟩ := exists_subset_encard_eq he
  have hf := finite_of_encard_eq_coe ht
  have hb := h hf.toFinset (by simpa using hT)
  rw [← hf.coe_toFinset, encard_coe_eq_coe_finsetCard] at ht
  have : hf.toFinset.card = B+1 := by exact_mod_cast ht
  omega

theorem degreeBound_of_square {d B : ℕ}
    (h : ∀ P Q : Poly, P.totalDegree ≤ d → Q.totalDegree ≤ d →
      (inSquare P Q).encard ≤ B) : DegreeBound d B := by
  intro P Q hp hq
  apply encard_bound_of_finsets
  intro s hs
  obtain ⟨P', Q', hp', hq', t, ht, hts⟩ := rescale hp hq s hs
  obtain ⟨P'', Q'', hp'', hq'', u, hu, hus⟩ := realize_hyperbolic hp' hq' Metric.isOpen_ball t hts
  have hsub : (↑u : Set (Set Plane)) ⊆ inSquare P'' Q'' := hus
  have hb := (encard_mono hsub).trans (h P'' Q'' hp'' hq'')
  rw [encard_coe_eq_coe_finsetCard] at hb
  have hb' : u.card ≤ B := by exact_mod_cast hb
  exact ht.le.trans (hu.trans hb')

end Hilbert16
end -- module Hilbert16.Reduction

section -- module Hilbert16.Matching



/-!
# The reduction to matching systems (§3.5)

A word chooses its parameter from the field alone. The target relation
need not be single-valued. Targets in one minor chart for the same
field must separate different geometric orbits by component.
-/

noncomputable section

namespace Hilbert16
open Dulac Set Function

/-- An open analytic matching system for one word. -/
public structure Word where
  P : Type
  X : Type
  Y : Type
  [pGroup : NormedAddCommGroup P]
  [pSpace : NormedSpace ℝ P]
  [pFinite : FiniteDimensional ℝ P]
  [xGroup : NormedAddCommGroup X]
  [xSpace : NormedSpace ℝ X]
  [xFinite : FiniteDimensional ℝ X]
  [yGroup : NormedAddCommGroup Y]
  [ySpace : NormedSpace ℝ Y]
  [yFinite : FiniteDimensional ℝ Y]
  system : Datum P X Y
  param : Poly → Poly → P
  target : Poly → Poly → Set Plane → X → Prop

public instance (w : Word) : NormedAddCommGroup w.P := w.pGroup
public instance (w : Word) : NormedSpace ℝ w.P := w.pSpace
public instance (w : Word) : FiniteDimensional ℝ w.P := w.pFinite
public instance (w : Word) : NormedAddCommGroup w.X := w.xGroup
public instance (w : Word) : NormedSpace ℝ w.X := w.xSpace
public instance (w : Word) : FiniteDimensional ℝ w.X := w.xFinite
public instance (w : Word) : NormedAddCommGroup w.Y := w.yGroup
public instance (w : Word) : NormedSpace ℝ w.Y := w.ySpace
public instance (w : Word) : FiniteDimensional ℝ w.Y := w.yFinite

namespace Word

variable (w : Word)

public abbrev Index := MinorIndex w.X w.Y

public def chart (i : w.Index) : Datum w.P w.X w.Y :=
  w.system.chart (columns i)

public def represented (P Q : Poly) : Set (Set Plane) :=
  {C | C ∈ inSquare P Q ∧ ∃ x ∈ w.system.fibre (w.param P Q), w.target P Q C x}

public def inChart (P Q : Poly) (i : w.Index) : Set (Set Plane) :=
  {C | C ∈ inSquare P Q ∧ ∃ x : (w.chart i).fibre (w.param P Q), w.target P Q C x.val}

public def Rank (P Q : Poly) : Prop :=
  ∀ C ∈ inSquare P Q, ∀ x ∈ w.system.fibre (w.param P Q), w.target P Q C x →
    Surjective (jac w.system.f (w.param P Q,x))

public def Separation (P Q : Poly) : Prop :=
  ∀ (i : w.Index) (u v : (w.chart i).fibre (w.param P Q)) (C C' : Set Plane),
    C ∈ inSquare P Q → C' ∈ inSquare P Q → w.target P Q C u.val → w.target P Q C' v.val →
    ConnectedComponents.mk u = ConnectedComponents.mk v → C = C'

theorem covered_by_charts {P Q : Poly} (hr : w.Rank P Q) :
    w.represented P Q ⊆ ⋃ i, w.inChart P Q i := by
  rintro C ⟨hC, x, hx, ht⟩
  obtain ⟨i, hi⟩ := exists_columns_bijective (hr C hC x hx ht)
  exact mem_iUnion_of_mem i ⟨hC, ⟨x, (w.system.mem_chart _ _ _).mpr ⟨hx, hi⟩⟩, ht⟩

theorem inChart_encard {P Q : Poly} (hs : w.Separation P Q) (i : w.Index) :
    (w.inChart P Q i).encard ≤ ENat.card (ConnectedComponents ((w.chart i).fibre (w.param P Q))) := by
  choose x hx using (show ∀ C : w.inChart P Q i,
    ∃ x : (w.chart i).fibre (w.param P Q), w.target P Q C.val x.val from fun C => C.property.2)
  apply ENat.card_le_card_of_injective (f := fun C => ConnectedComponents.mk (x C))
  intro C C' he
  exact Subtype.ext (hs i (x C) (x C') C C' C.property.1 C'.property.1 (hx C) (hx C') he)

theorem componentBound (hf : w.system.FiniteRegularSystems) (i : w.Index) :
    (w.chart i).ComponentBound :=
  (w.chart i).counting_principle (w.system.chart_fullRank _) (hf.derived (w.system.derived_chart _))

/-- The least uniform bound for this chart, used only after existence is proved. -/
public def N (i : w.Index) : ℕ :=
  sInf {n : ℕ | ∀ p, ENat.card (ConnectedComponents ((w.chart i).fibre p)) ≤ n}

theorem N_spec (hf : w.system.FiniteRegularSystems) (i : w.Index) (p : w.P) :
    ENat.card (ConnectedComponents ((w.chart i).fibre p)) ≤ w.N i :=
  Nat.sInf_mem (w.componentBound hf i) p

public def bound : ℕ := ∑ i : w.Index, w.N i

theorem represented_le {P Q : Poly} (hf : w.system.FiniteRegularSystems)
    (hr : w.Rank P Q) (hs : w.Separation P Q) :
    (w.represented P Q).encard ≤ w.bound := by
  unfold bound
  rw [Nat.cast_sum]
  refine (encard_mono (w.covered_by_charts hr)).trans
    ((encard_iUnion_le_of_fintype _).trans (Finset.sum_le_sum ?_))
  exact fun i _ => (w.inChart_encard hs i).trans (w.N_spec hf i _)

end Word

public structure Family where
  size : ℕ
  word : Fin size → Word
  exceptions : ℕ

namespace Family
variable (F : Family)

public def represented (P Q : Poly) : Set (Set Plane) := ⋃ w, (F.word w).represented P Q

/-- M1 from Hypothesis 3.14. -/
public def Covers (d : ℕ) : Prop :=
  ∀ P Q : Poly, P.totalDegree ≤ d → Q.totalDegree ≤ d →
    (inSquare P Q \ F.represented P Q).encard ≤ F.exceptions

/-- M2 from Hypothesis 3.14. -/
public def Separates (d : ℕ) : Prop :=
  ∀ P Q : Poly, P.totalDegree ≤ d → Q.totalDegree ≤ d →
    ∀ w, (F.word w).Rank P Q ∧ (F.word w).Separation P Q

/-- M3. Positive-margin completeness is already part of the word's domain. -/
public def Hereditary : Prop := ∀ w, (F.word w).system.HF

/-- Equation (3.8), using ordered column selections. -/
public def Bstar : ℕ := F.exceptions + ∑ w, (F.word w).bound

/-- Equation (3.9). -/
theorem square_bound {d : ℕ} (h₁ : F.Covers d) (h₂ : F.Separates d)
    (h₃ : ∀ w, (F.word w).system.FiniteRegularSystems)
    (P Q : Poly) (hp : P.totalDegree ≤ d) (hq : Q.totalDegree ≤ d) :
    (inSquare P Q).encard ≤ F.Bstar := by
  have hs : inSquare P Q ⊆ (inSquare P Q \ F.represented P Q) ∪ F.represented P Q := by
    intro C hC
    by_cases h : C ∈ F.represented P Q
    · exact Or.inr h
    · exact Or.inl ⟨hC, h⟩
  unfold Bstar
  rw [Nat.cast_add, Nat.cast_sum]
  refine (encard_mono hs).trans ((encard_union_le _ _).trans (add_le_add (h₁ P Q hp hq) ?_))
  refine (encard_iUnion_le_of_fintype _).trans (Finset.sum_le_sum ?_)
  intro w _
  obtain ⟨hr, hs⟩ := h₂ P Q hp hq w
  exact (F.word w).represented_le (h₃ w) hr hs

/-- Theorem 3.16. No rank assumption is imposed at nontargets outside the charts. -/
theorem degreeBound {d : ℕ} (h₁ : F.Covers d) (h₂ : F.Separates d) (h₃ : F.Hereditary) :
    DegreeBound d F.Bstar :=
  degreeBound_of_square (F.square_bound h₁ h₂ fun w => Datum.HF.finiteRegularSystems (h₃ w))

end Family

/-- The open mathematical obligation from §14.7. -/
public def MatchingHypothesis (d : ℕ) : Prop :=
  ∃ F : Family, F.Covers d ∧ F.Separates d ∧ F.Hereditary

theorem H_lt_top_of_matching {d : ℕ} (hm : MatchingHypothesis d) : H d < ⊤ := by
  obtain ⟨F, h₁, h₂, h₃⟩ := hm
  exact (finite_iff_degreeBound d).mpr ⟨F.Bstar, F.degreeBound h₁ h₂ h₃⟩

/-- Theorem A conditional on the construction and hereditary finiteness
of the families of matching systems. -/
theorem theoremA_of_matching (h : ∀ d : ℕ, 1 ≤ d → MatchingHypothesis d) : TheoremA :=
  theoremA_iff.mpr fun d hd => H_lt_top_of_matching (h d hd)

end Hilbert16
end
end -- module Hilbert16.Matching

section -- module Hilbert16.Rank.Graph



/-!
# Eliminating graph coordinates in the rank computation

A local section for a submersion supplies transverse variations
satisfying all graph equations. It suffices to linearize the
mismatch identity along this section.
-/

open Filter Function
open scoped Topology ContDiff

namespace Hilbert16.Cyclic

noncomputable section

variable {X Y Z : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

omit [FiniteDimensional ℝ Y] [FiniteDimensional ℝ Z] in
theorem onto_prod (A : X →L[ℝ] Y) (B : X →L[ℝ] Z) (ha : Surjective A)
    (hb : ∀ z, ∃ x, A x = 0 ∧ B x = z) : Surjective (A.prod B) := by
  rintro ⟨y,z⟩
  obtain ⟨x,hx⟩ := ha y
  obtain ⟨u,hu,hv⟩ := hb (z-B x)
  exact ⟨x+u,Prod.ext (by simp [hx,hu]) (by simp [hv])⟩

theorem local_section {f : X → Y} {x : X} (hf : AnalyticAt ℝ f x)
    (hs : Surjective (fderiv ℝ f x)) :
    ∃ s : Y → X, s (f x) = x ∧ AnalyticAt ℝ s (f x) ∧ ∀ᶠ u in 𝓝 (f x), f (s u) = u := by
  let A := fderiv ℝ f x
  obtain ⟨L,hL⟩ := A.toLinearMap.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hs)
  let B := LinearMap.toContinuousLinearMap L
  let k := fun u : Y => x + B u
  have hk : k 0 = x := by simp [k]
  have hd : HasFDerivAt k B 0 := B.hasFDerivAt.const_add x
  have hk' : AnalyticAt ℝ k 0 := analyticAt_const.add (B.analyticAt 0)
  let F := f ∘ k
  have h₀ : F 0 = f x := congrArg f hk
  have ha : ContDiffAt ℝ ω F 0 := (hf.comp_of_eq hk' hk).contDiffAt
  let e := ContinuousLinearEquiv.refl ℝ Y
  have he : HasFDerivAt F (e : Y →L[ℝ] Y) 0 := by
    have h : HasFDerivAt f A (k 0) := by rw [hk]; exact hf.differentiableAt.hasFDerivAt
    refine (h.comp 0 hd).congr_fderiv ?_
    exact ContinuousLinearMap.ext fun y => LinearMap.congr_fun hL y
  have hn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  let i := ha.localInverse he hn
  have hi : AnalyticAt ℝ i (F 0) := (ha.to_localInverse he hn).analyticAt
  have hi₀ : i (F 0) = 0 := (ha.hasStrictFDerivAt' he hn).eventually_left_inverse.self_of_nhds
  have hir : ∀ᶠ u in 𝓝 (F 0), F (i u) = u := (ha.hasStrictFDerivAt' he hn).eventually_right_inverse
  rw [h₀] at hi hi₀ hir
  exact ⟨k ∘ i,(congrArg k hi₀).trans hk,hk'.comp_of_eq hi hi₀,hir⟩

variable {k : ℕ} {G : X → Z} {r : X → Rows k} {x : X}

omit [FiniteDimensional ℝ Z] in
/-- Joint submersivity of G and r follows from independent transverse
coordinates and the regular auxiliary graph block. Auxiliary variations
leave all transverse coordinates fixed. -/
theorem regular_block (A : Z →L[ℝ] X)
    (hg : Surjective ((fderiv ℝ G x).comp A)) (hr : Surjective (fderiv ℝ r x))
    (h : (fderiv ℝ r x).comp A = 0) : Surjective ((fderiv ℝ G x).prod (fderiv ℝ r x)) := by
  apply onto_prod _ _ (fun z => by obtain ⟨y,hy⟩ := hg z; exact ⟨A y,hy⟩)
  intro w
  obtain ⟨u,hu⟩ := hr w
  obtain ⟨z,hz⟩ := hg (fderiv ℝ G x u)
  have he : fderiv ℝ r x (A z) = 0 := DFunLike.congr_fun h z
  refine ⟨u-A z,?_,?_⟩
  · rw [map_sub,sub_eq_zero]; exact hz.symm
  rw [map_sub,hu,he,sub_zero]

theorem rank_on_graph {L W : X → Rows k} {H : Fin (k+1) → ℝ → ℝ}
    (ha : AnalyticAt ℝ G x) (hb : AnalyticAt ℝ r x)
    (hc : AnalyticAt ℝ L x) (hw : AnalyticAt ℝ W x)
    (hg : G x = 0) (hr : r x = 0)
    (hs : Surjective ((fderiv ℝ G x).prod (fderiv ℝ r x))) (hn : ∀ i, W x i ≠ 0)
    (hh : ∀ i, AnalyticAt ℝ (H i) 0) (hz : ∀ i, H i 0 = 0) (hp : ∏ i, deriv (H i) 0 ≠ 1)
    (he : ∀ᶠ y in 𝓝 x, G y = 0 → L y = W y * mismatch H (r y)) :
    Surjective ((fderiv ℝ G x).prod (fderiv ℝ L x)) := by
  have hG := ha.differentiableAt.hasFDerivAt
  have hR := hb.differentiableAt.hasFDerivAt
  have h₀ : (G x,r x) = (0,0) := Prod.ext hg hr
  obtain ⟨f,hf,hf',hf''⟩ := local_section (ha.prod hb) (by rw [(hG.prodMk hR).fderiv]; exact hs)
  change f (G x,r x) = x at hf
  change AnalyticAt ℝ f (G x,r x) at hf'
  change (∀ᶠ z in 𝓝 (G x,r x), (G (f z),r (f z)) = z) at hf''
  rw [h₀] at hf hf' hf''
  let s := fun u : Rows k => f (0,u)
  have hs₀ : s 0 = x := hf
  have has : AnalyticAt ℝ s 0 := hf'.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  have hs' : ∀ᶠ u in 𝓝 (0:Rows k), G (s u) = 0 ∧ r (s u) = u :=
    ((continuousAt_const.prodMk continuousAt_id).tendsto.eventually hf'').mono
      fun _ h => ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩
  have h₁ : G ∘ s =ᶠ[𝓝 0] (fun _ => 0) := hs'.mono fun _ h => h.1
  have h₂ : L ∘ s =ᶠ[𝓝 0] (fun u => W (s u) * mismatch H u) := by
    filter_upwards [hs',has.continuousAt.tendsto.eventually (hs₀.symm ▸ he)] with u hu hv
    exact (hv hu.1).trans (by rw [hu.2])
  let B := fderiv ℝ s 0
  have hd := has.differentiableAt.hasFDerivAt
  have hBG : (fderiv ℝ G x).comp B = 0 := by
    have h : HasFDerivAt G (fderiv ℝ G x) (s 0) := hs₀.symm ▸ hG
    exact (h.comp 0 hd).unique ((hasFDerivAt_const _ _).congr_of_eventuallyEq h₁)
  have hBL (u : Rows k) : fderiv ℝ L x (B u) = W x * (fderiv ℝ (mismatch H) 0 u) := by
    have h : HasFDerivAt L (fderiv ℝ L x) (s 0) := by rw [hs₀]; exact hc.differentiableAt.hasFDerivAt
    have h' := ((hw.comp_of_eq has hs₀).differentiableAt.hasFDerivAt.mul
      (analytic hh).differentiableAt.hasFDerivAt)
    have heq := (h.comp 0 hd).unique (h'.congr_of_eventuallyEq h₂)
    have e := congrArg (fun M : Rows k →L[ℝ] Rows k => M u) heq
    simpa [B,zero hz,hs₀] using e
  apply onto_prod _ _ (fun z => by obtain ⟨y,hy⟩ := hs (z,0); exact ⟨y,congrArg Prod.fst hy⟩)
  intro v
  obtain ⟨u,hu⟩ := (bijective hh hp).2 (fun i => v i / W x i)
  refine ⟨B u,DFunLike.congr_fun hBG u,?_⟩
  rw [hBL,hu]
  ext i
  exact mul_div_cancel₀ _ (hn i)

end
end Hilbert16.Cyclic
end -- module Hilbert16.Rank.Graph

section -- module Hilbert16.Rank



/-!
# Rank and local containment at a cyclic target (Proposition 13.46)

Parameters are fixed throughout. The joint coordinates are the
graph equations and the transverse coordinates at the cuts.
The criterion `regular_block` obtains their independence from
the auxiliary columns of the graph block. Tangential directions
need no choice of basis.
-/

open Set Filter Function
open scoped Topology

namespace Hilbert16

noncomputable section

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

open Cyclic

/-- Local data for the mismatch identity of Hypothesis 13.44.
The endpoint E is the one to be used in analytic continuation
along the regular component. -/
public structure CyclicMismatch (F : X → Y) (E : X → Dulac.Plane) (C : Set Dulac.Plane) (x : X) where
  k : ℕ
  n : ℕ
  split : Y ≃L[ℝ] (Fin n → ℝ) × Rows k
  r : X → Rows k
  W : X → Rows k
  H : Fin (k+1) → ℝ → ℝ
  transverse : AnalyticAt ℝ r x
  base : r x = 0
  weight : AnalyticAt ℝ W x
  weight_ne : ∀ i, W x i ≠ 0
  analytic : ∀ i, AnalyticAt ℝ (H i) 0
  fixes : ∀ i, H i 0 = 0
  multiplier : ∏ i, deriv (H i) 0 ≠ 1
  coordinates : Surjective ((fderiv ℝ (fun y => (split (F y)).1) x).prod (fderiv ℝ r x))
  identity : ∀ᶠ y in 𝓝 x, (split (F y)).1 = 0 → (split (F y)).2 = W y * mismatch H (r y)
  plaque : ∀ᶠ y in 𝓝 x, r y = 0 → E y ∈ C

namespace CyclicMismatch

variable {F : X → Y} {E : X → Dulac.Plane} {C : Set Dulac.Plane} {x : X}
  (M : CyclicMismatch F E C x)

/-- On the graph, all tangential cut positions are free and all
transverse cut coordinates vanish. -/
theorem locus : ∀ᶠ y in 𝓝 x, F y = 0 ↔ (M.split (F y)).1 = 0 ∧ M.r y = 0 := by
  have hi := isolated M.analytic M.fixes M.multiplier
  have ht : Tendsto M.r (𝓝 x) (𝓝 0) := M.base ▸ M.transverse.continuousAt.tendsto
  have hw : ∀ᶠ y in 𝓝 x, ∀ i, M.W y i ≠ 0 :=
    eventually_all.mpr fun i => (analyticAt_pi_iff.mp M.weight i).continuousAt.eventually_ne (M.weight_ne i)
  filter_upwards [M.identity,ht.eventually hi,hw] with y hy hr hw'
  constructor
  · intro h
    have h₀ : M.split (F y) = 0 := by rw [h,map_zero]
    refine ⟨congrArg Prod.fst h₀,hr ?_⟩
    have he : M.W y * mismatch M.H (M.r y) = 0 :=
      (hy (congrArg Prod.fst h₀)).symm.trans (congrArg Prod.snd h₀)
    ext i
    exact (mul_eq_zero.mp (congrFun he i)).resolve_left (hw' i)
  rintro ⟨hg,hr'⟩
  apply M.split.injective
  rw [map_zero]
  refine Prod.ext hg ?_
  rw [hy hg,hr',zero M.fixes,mul_zero]
  rfl

include M in
/-- The two conclusions of Proposition 13.46 used for counting. -/
theorem rank (ha : AnalyticAt ℝ F x) (hz : F x = 0) :
    Surjective (fderiv ℝ F x) ∧ ∀ᶠ y in 𝓝 x, F y = 0 → E y ∈ C := by
  have hae := (M.split.toContinuousLinearMap.analyticAt (F x)).comp ha
  let G := fun y => (M.split (F y)).1
  let L := fun y => (M.split (F y)).2
  have hG : AnalyticAt ℝ G x := analyticAt_fst.comp hae
  have hL : AnalyticAt ℝ L x := analyticAt_snd.comp hae
  have h := rank_on_graph hG M.transverse hL M.weight (by simp [G,hz]) M.base M.coordinates
    M.weight_ne M.analytic M.fixes M.multiplier M.identity
  have hd := (hG.differentiableAt.hasFDerivAt.prodMk hL.differentiableAt.hasFDerivAt).unique
    (M.split.hasFDerivAt.comp x ha.differentiableAt.hasFDerivAt)
  rw [hd] at h
  refine ⟨?_,?_⟩
  · intro y
    obtain ⟨z,hz'⟩ := h (M.split y)
    exact ⟨z,M.split.injective hz'⟩
  filter_upwards [M.locus,M.plaque] with y h₁ h₂ hy
  exact h₂ (h₁.mp hy).2

end CyclicMismatch
end
end Hilbert16
end -- module Hilbert16.Rank

section -- module Hilbert16.Separation



/-!
# One represented orbit per regular component

Proposition 13.47. We use a local analytic retraction to express the
identity principle on a regular level set in ambient coordinates.
-/

open Set Filter Dulac Topology

namespace Hilbert16

noncomputable section

section Orbit

variable {P Q : Poly} {γ : ℝ → Plane}

/-- An entire solution of a polynomial differential equation is real analytic
at every time. We restrict the analytic flow to a segment around that time. -/
theorem solution_analyticAt (hγ : ∀ t, HasDerivAt γ (field P Q (γ t)) t) (t : ℝ) :
    AnalyticAt ℝ γ t := by
  let F : ℝ × Plane → Plane := fun p => field P Q p.2
  let z := fun u => γ (u + (t - 1))
  have hz : ∀ u ∈ Icc (0 : ℝ) 2, GermFlow.Solution F 0 z u :=
    fun u _ => ⟨solution_shift hγ (t - 1) u,
      ((analytic_field P Q) _ (mem_univ _)).comp analyticAt_snd⟩
  obtain ⟨f, U, hU, δ, hδ, heq, hf⟩ := GermFlow.analytic_along 0 (show (0:ℝ) ≤ 2 by norm_num) hz
  have ha := ((hf _ (mem_of_mem_nhds hU)).2 1 ⟨by linarith, by linarith⟩).1
  have hz' : AnalyticAt ℝ z 1 := by
    apply (ha.comp (analyticAt_const.prod analyticAt_id)).congr
    filter_upwards [Icc_mem_nhds (show (0:ℝ) < 1 by norm_num) (show (1:ℝ) < 2 by norm_num)]
      with u hu
    exact heq u hu
  let g : ℝ → ℝ := fun u => u - (t - 1)
  have hg : AnalyticAt ℝ g t := analyticAt_id.sub analyticAt_const
  have hgt : g t = 1 := by dsimp [g]; ring
  rw [← hgt] at hz'
  simpa only [g, z, Function.comp_def, sub_add_cancel] using hz'.comp hg

/-- Every short segment through an orbit point contains all sufficiently
nearby points of the orbit. Coincident times have identical shifted solutions,
so we may work with any positive period. -/
theorem periodic_solution_local_arc (hγ : ∀ t, HasDerivAt γ (field P Q (γ t)) t)
    {T : ℝ} (hT : 0 < T) (hp : Function.Periodic γ T) {a : ℝ} {I : Set ℝ} (hI : I ∈ 𝓝 a) :
    ∀ᶠ y in 𝓝 (γ a), y ∈ range γ → y ∈ γ '' I := by
  have hc : Continuous γ := continuous_iff_continuousAt.mpr fun t => (hγ t).continuousAt
  have h : ∀ᶠ y in 𝓝 (γ a), ∀ t ∈ Icc 0 T, γ t = y → y ∈ γ '' I := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t _
    by_cases he : γ t = γ a
    · have heq : (fun u => γ (u + t)) = fun u => γ (u + a) :=
        solution_eq (contDiff_field P Q).locallyLipschitz (solution_shift hγ t)
          (solution_shift hγ a) (a := 0) (by simpa using he)
      have hv : Tendsto (fun q : Plane × ℝ => q.2 - t + a) (𝓝 (γ a, t)) (𝓝 a) := by
        have : Continuous (fun q : Plane × ℝ => q.2 - t + a) := by fun_prop
        simpa only [sub_self, zero_add] using this.tendsto (γ a, t)
      filter_upwards [hv hI] with q hq he'
      refine ⟨q.2 - t + a, hq, ?_⟩
      simpa only [sub_add_cancel, he'] using (congrFun heq (q.2 - t)).symm
    · have hn : IsOpen {q : Plane × ℝ | γ q.2 ≠ q.1} :=
        isOpen_ne_fun (hc.comp continuous_snd) continuous_fst
      filter_upwards [hn.mem_nhds he] with q hq he'
      exact (hq he').elim
  filter_upwards [h] with y hy
  rintro ⟨t, rfl⟩
  obtain ⟨u, hu, he⟩ := hp.exists_mem_Ico₀ hT t
  exact hy u (Ico_subset_Icc_self hu) he.symm

/-- Locally a polynomial periodic orbit is the zero set of an analytic
map. We invert one scalar projection of the parametrization and subtract
the point reconstructed from it. -/
theorem periodicOrbit_locally_analytic {C : Set Plane} (hC : IsPeriodicOrbit (field P Q) C)
    {x : Plane} (hx : x ∈ C) :
    ∃ φ : Plane → Plane, AnalyticAt ℝ φ x ∧ ∀ᶠ y in 𝓝 x, y ∈ C ↔ φ y = 0 := by
  have hn := hC.ne_zero (contDiff_field P Q) hx
  obtain ⟨γ, hγ, ⟨T, hT, hp⟩, _, rfl⟩ := hC
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨l, hl⟩ : ∃ l : Plane →L[ℝ] ℝ, l (field P Q (γ a)) ≠ 0 := by
    by_cases h : (field P Q (γ a)).1 = 0
    · exact ⟨ContinuousLinearMap.snd ℝ ℝ ℝ, fun h' => hn (Prod.ext h h')⟩
    · exact ⟨ContinuousLinearMap.fst ℝ ℝ ℝ, h⟩
  have ha := solution_analyticAt hγ a
  let f := l ∘ γ
  have hf : AnalyticAt ℝ f a := (l.analyticAt _).comp ha
  have hd : HasDerivAt f (l (field P Q (γ a))) a :=
    l.hasFDerivAt.comp_hasDerivAt a (hγ a)
  have hd' := ((hf.contDiffAt (n := 1)).hasStrictDerivAt' hd one_ne_zero).hasStrictFDerivAt_equiv hl
  let g := hd'.localInverse _ _ _
  have hg : AnalyticAt ℝ g (f a) :=
    ((hf.contDiffAt (n := ⊤)).to_localInverse hd'.hasFDerivAt (by simp)).analyticAt
  have hga : g (l (γ a)) = a := hd'.localInverse_apply_image
  let φ := fun y => γ (g (l y)) - y
  have ha' : AnalyticAt ℝ γ (g (l (γ a))) := hga.symm ▸ ha
  have hgl : AnalyticAt ℝ (g ∘ l) (γ a) := hg.comp (f := l) (l.analyticAt _)
  refine ⟨φ, (ha'.comp (f := g ∘ l) hgl).sub analyticAt_id, ?_⟩
  filter_upwards [periodic_solution_local_arc hγ hT hp hd'.eventually_left_inverse] with y hy
  constructor
  · intro h
    obtain ⟨t, ht, rfl⟩ := hy h
    change g (l (γ t)) = t at ht
    simp [φ, ht]
  · intro h
    exact ⟨_, sub_eq_zero.mp h⟩

end Orbit

section Regular

variable {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- Near a regular point, one can prescribe a new equation value while
retaining the projection onto the kernel of the differential. -/
theorem regular_levels {f : X → Y} {x : X}
    (hf : AnalyticAt ℝ f x) (hi : Function.Surjective (fderiv ℝ f x)) :
    ∃ R : Y × X → X, AnalyticAt ℝ R (f x, x) ∧ R (f x, x) = x ∧
      (∀ᶠ z in 𝓝 (f x, x), f (R z) = z.1) ∧ (∀ᶠ y in 𝓝 x, R (f y, y) = y) := by
  have := FiniteDimensional.complete ℝ X
  have := FiniteDimensional.complete ℝ Y
  let A := fderiv ℝ f x
  obtain ⟨p, hp⟩ := A.ker_closedComplemented_of_finiteDimensional_range
  let φ : ImplicitFunctionData ℝ X Y A.ker :=
    { leftFun := f
      leftDeriv := A
      rightFun := p
      rightDeriv := p
      pt := x
      hasStrictFDerivAt_leftFun := hf.hasStrictFDerivAt
      hasStrictFDerivAt_rightFun := p.hasStrictFDerivAt
      range_leftDeriv := LinearMap.range_eq_top.mpr hi
      range_rightDeriv := LinearMap.range_eq_of_proj hp
      isCompl_ker := LinearMap.isCompl_of_proj hp }
  let H := fun z : Y × X => (z.1, p z.2)
  have hH : AnalyticAt ℝ H (f x, x) :=
    analyticAt_fst.prod ((p.analyticAt x).comp_of_eq analyticAt_snd rfl)
  have ha := (φ.contDiffAt_implicitFunction (hf.contDiffAt (n := ⊤))
    (p.analyticAt x).contDiffAt (by simp)).analyticAt
  have hr := φ.leftFun_implicitFunction
  rw [φ.prodFun_apply] at ha hr
  exact ⟨Function.uncurry φ.implicitFunction ∘ H, ha.comp_of_eq hH rfl,
    φ.implicitFunction_apply_image.self_of_nhds, hH.continuousAt.eventually hr,
    φ.implicitFunction_apply_image⟩

/-- A real analytic submersion admits a local analytic retraction onto its
level set. We keep the kernel coordinate and set the equation coordinate
to its value at the base point. -/
theorem regular_retraction {f : X → Y} {x : X}
    (hf : AnalyticAt ℝ f x) (hi : Function.Surjective (fderiv ℝ f x)) :
    ∃ R : X → X, AnalyticAt ℝ R x ∧ R x = x ∧
      ∀ᶠ y in 𝓝 x, f (R y) = f x ∧ (f y = f x → R y = y) := by
  obtain ⟨R, hR, hx, hr, he⟩ := regular_levels hf hi
  have hg : AnalyticAt ℝ (fun y => (f x, y)) x := analyticAt_const.prod analyticAt_id
  refine ⟨fun y => R (f x, y), hR.comp_of_eq hg rfl, hx, ?_⟩
  filter_upwards [hg.continuousAt.eventually hr, he] with y h₁ h₂
  exact ⟨h₁, fun h => h ▸ h₂⟩

/-- An analytic endpoint constraint on a neighbourhood of one point
propagates along the whole regular component. Local analytic defining
equations suffice for the closed set of admissible endpoints. -/
theorem regular_propagation {U : Set X} {f : X → Y} {e : X → Plane}
    (hU : IsOpen U) (hf : AnalyticOnNhd ℝ f U)
    (hi : ∀ z ∈ {z | z ∈ U ∧ f z = 0}, Function.Surjective (fderiv ℝ f z))
    (he : AnalyticOnNhd ℝ e U) {z w : {z // z ∈ U ∧ f z = 0}}
    (hc : ConnectedComponents.mk z = ConnectedComponents.mk w)
    {C : Set Plane} (hC : IsClosed C)
    (hφ : ∀ x ∈ C, ∃ φ : Plane → Plane, AnalyticAt ℝ φ x ∧ ∀ᶠ y in 𝓝 x, y ∈ C ↔ φ y = 0)
    (hz : ∀ᶠ v in 𝓝 z, e v.val ∈ C) : e w.val ∈ C := by
  let Z := {x | x ∈ U ∧ f x = 0}
  let S := {v : Z | e v.val ∈ C}
  have hS : IsClosed S := by
    have he' : Continuous (fun v : Z => e v.val) :=
      continuous_iff_continuousAt.mpr fun v =>
        (he _ v.property.1).continuousAt.comp continuous_subtype_val.continuousAt
    exact hC.preimage he'
  have hcl : IsClopen (interior S) := by
    refine ⟨isClosed_iff_frequently.mpr fun v hv => ?_, isOpen_interior⟩
    have hvS : v ∈ S := isClosed_iff_frequently.mp hS v (hv.mono fun _ ht => interior_subset ht)
    obtain ⟨φ, ha, hφ⟩ := hφ (e v.val) hvS
    obtain ⟨R, hR, hRv, hfix⟩ := regular_retraction (hf _ v.property.1) (hi _ v.property)
    let H : X → Plane := φ ∘ e ∘ R
    have hH : AnalyticAt ℝ H v.val := by
      have heR : AnalyticAt ℝ (e ∘ R) v.val :=
        (show AnalyticAt ℝ e (R v.val) from hRv.symm ▸ he _ v.property.1).comp hR
      have ha' : AnalyticAt ℝ φ ((e ∘ R) v.val) := by simpa only [Function.comp_apply, hRv]
      exact ha'.comp heR
    have ht : Tendsto R (𝓝 v.val) (𝓝 v.val) := by
      simpa only [hRv] using hR.continuousAt.tendsto
    have hnear : ∀ᶠ x in 𝓝 v.val, AnalyticAt ℝ H x ∧ ContinuousAt R x ∧
        R x ∈ Z ∧ (x ∈ Z → R x = x) ∧ (e (R x) ∈ C ↔ H x = 0) := by
      filter_upwards [hH.eventually_analyticAt, hR.eventually_analyticAt, hfix,
        ht (hU.mem_nhds v.property.1), ht.eventually ((he _ v.property.1).continuousAt.eventually hφ)]
        with x ha hr hfix hu hC
      exact ⟨ha, hr.continuousAt, ⟨hu, hfix.1.trans v.property.2⟩,
        fun hx => hfix.2 (hx.2.trans v.property.2.symm), hC⟩
    obtain ⟨r, hr, hB⟩ := Metric.mem_nhds_iff.mp hnear
    let B := Metric.ball v.val r
    have hBn : ∀ᶠ a : Z in 𝓝 v, a.val ∈ B :=
      continuous_subtype_val.continuousAt (Metric.ball_mem_nhds _ hr)
    obtain ⟨a, haS, haB⟩ := (hv.and_eventually hBn).exists
    have hN : S ∈ 𝓝 a := mem_interior_iff_mem_nhds.mp haS
    rw [IsInducing.subtypeVal.nhds_eq_comap, mem_comap] at hN
    obtain ⟨N, hN, hNS⟩ := hN
    have hRa : R a.val = a.val := (hB haB).2.2.2.1 a.property
    have hzero : H =ᶠ[𝓝 a.val] 0 := by
      have hNa : N ∈ 𝓝 (R a.val) := by rwa [hRa]
      filter_upwards [Metric.isOpen_ball.mem_nhds haB, (hB haB).2.1 hNa] with x hx hrx
      have hRx : (⟨R x, (hB hx).2.2.1⟩ : Z) ∈ S := hNS hrx
      exact (hB hx).2.2.2.2.mp hRx
    have hHB : AnalyticOnNhd ℝ H B := fun _ hx => (hB hx).1
    have hBzero := hHB.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball _ _).isPreconnected haB hzero
    refine mem_interior_iff_mem_nhds.mpr (hBn.mono fun a ha => ?_)
    rw [← (hB ha).2.2.2.1 a.property]
    exact (hB ha).2.2.2.2.mpr (hBzero ha)
  have hzs : z ∈ interior S := mem_interior_iff_mem_nhds.mpr hz
  have hws : w ∈ interior S :=
    hcl.connectedComponent_subset hzs (ConnectedComponents.coe_eq_coe'.mp hc.symm)
  exact show w ∈ S from interior_subset hws

/-- Proposition 13.47, with the local endpoint property supplied by
Proposition 13.46. Only the first endpoint is needed. -/
theorem regular_separation {U : Set X} {f : X → Y} {e : X → Plane}
    (hU : IsOpen U) (hf : AnalyticOnNhd ℝ f U)
    (hi : ∀ z ∈ {z | z ∈ U ∧ f z = 0}, Function.Surjective (fderiv ℝ f z))
    (he : AnalyticOnNhd ℝ e U) {z w : {z // z ∈ U ∧ f z = 0}}
    (hc : ConnectedComponents.mk z = ConnectedComponents.mk w)
    {P Q : Poly} {C D : Set Plane} (hC : IsPeriodicOrbit (field P Q) C)
    (hD : IsPeriodicOrbit (field P Q) D) (hz : ∀ᶠ v in 𝓝 z, e v.val ∈ C)
    (hw : e w.val ∈ D) : C = D := by
  have hwC := regular_propagation hU hf hi he hc hC.isCompact.isClosed
    (fun _ hx => periodicOrbit_locally_analytic hC hx) hz
  exact hC.eq_of_meet hD (contDiff_field P Q).locallyLipschitz ⟨e w.val, hwC, hw⟩

end Regular

end

end Hilbert16
end -- module Hilbert16.Separation

section -- module Hilbert16.Targets



/-!
# Rank and separation from local mismatch identities (§13.9)

Each field and word have one endpoint map on their whole fibre.
Only its germ at a target needs the transfer interpretation. Rank
there follows from the cyclic system. Analytic continuation along
the regular chart gives separation even at nonphysical points.
-/

namespace Hilbert16.Word

open Dulac Set Function Filter
open scoped Topology

variable (w : Word) (P Q : Poly)

public def HasMismatch : Prop :=
  ∃ E : w.X → Plane, AnalyticOnNhd ℝ E (w.system.slice (w.param P Q)).U ∧
    ∀ C ∈ inSquare P Q, ∀ x ∈ w.system.fibre (w.param P Q), w.target P Q C x →
      Nonempty (CyclicMismatch (w.system.eqn (w.param P Q)) E C x)

theorem rank_separation (h : w.HasMismatch P Q) : w.Rank P Q ∧ w.Separation P Q := by
  obtain ⟨E, hE, hm⟩ := h
  let p := w.param P Q
  have hlocal (C : Set Plane) (hC : C ∈ inSquare P Q) (x : w.X)
      (hx : x ∈ w.system.fibre p) (ht : w.target P Q C x) :
      Surjective (fderiv ℝ (w.system.eqn p) x) ∧
        ∀ᶠ y in 𝓝 x, w.system.eqn p y = 0 → E y ∈ C := by
    obtain ⟨M⟩ := hm C hC x hx ht
    exact M.rank (w.system.analytic_eqn p x hx.1) hx.2
  constructor
  · intro C hC x hx ht
    rw [jac_eq (w.system.analytic _ hx.1)]
    exact (hlocal C hC x hx ht).1
  · intro i u v C D hC hD hu hv he
    let S := w.chart i
    have hold (z : S.fibre p) : z.val ∈ w.system.fibre p :=
      ((w.system.mem_chart _ _ _).mp z.property).1
    have ha : ∀ᶠ z in 𝓝 u, E z.val ∈ C := by
      have := (hlocal C hC u.val (hold u) hu).2
      filter_upwards [continuous_subtype_val.continuousAt.tendsto.eventually this] with z hz
      exact hz z.property.2
    have hb : E v.val ∈ D := (hlocal D hD v.val (hold v) hv).2.self_of_nhds v.property.2
    exact regular_separation (S.slice p).isOpen (S.analytic_eqn p)
      (S.rank_slice (w.system.chart_fullRank _) p) (fun x hx => hE x hx.1)
      he hC.1.1 hD.1.1 ha hb

end Hilbert16.Word

namespace Hilbert16.Family

theorem separates_of_mismatch (F : Family) {d : ℕ}
    (h : ∀ P Q : Dulac.Poly, P.totalDegree ≤ d → Q.totalDegree ≤ d →
      ∀ i, (F.word i).HasMismatch P Q) : F.Separates d :=
  fun P Q hp hq i => (F.word i).rank_separation P Q (h P Q hp hq i)

end Hilbert16.Family
end -- module Hilbert16.Targets

section -- module Hilbert16.Assembly.System



/-!
# Assembling the graph and transfer equations (§13)

A rule uses a common parameter space and a common auxiliary
space. Unused auxiliary slots can be set to zero by identity
equations. All auxiliaries remain independent unknowns in
the word datum. Adjacent rules share their endpoint variables.
-/

namespace Hilbert16.Assembly

open Set Filter Function Dulac
open scoped Topology

noncomputable section

public abbrev Ends := Plane × Plane
public abbrev I (k : ℕ) := Fin (k+1)
public abbrev Vars (k : ℕ) (Z : Type) := (I k → Plane) × (I k → Z)
public abbrev Eqs (k : ℕ) (Z : Type) := (I k → Z) × Cyclic.Rows k

variable (P Z : Type) [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

public abbrev Rule := Datum P (Ends × Z) (Z × ℝ)

variable {P Z} {k : ℕ}

/-- The top component of a rule is its auxiliary graph block.
The bottom component is its scalar transfer residual. -/
public structure Physical (R : Rule P Z) (p : P) (V : Plane → Plane) (e : Ends) (z : Z) where
  inside : (p,e,z) ∈ R.dom.U
  graph : (R.eqn p (e,z)).1 = 0
  regular : Surjective (fderiv ℝ (fun a => (R.eqn p (e,a)).1) z)
  U : Set Plane
  open_U : IsOpen U
  passage : Surface.Runs V U e.1 e.2
  residual : Ends → ℝ
  analytic : AnalyticAt ℝ residual e
  nonzero : fderiv ℝ residual e ≠ 0
  reduced : ∀ᶠ u in 𝓝 (e,z), (R.eqn p u).1 = 0 → (R.eqn p u).2 = residual u.1
  vanishes : ∀ᶠ b in 𝓝 e, Surface.Runs V U b.1 b.2 → residual b = 0

variable {R : Rule P Z} {p : P} {V : Plane → Plane} {e : Ends} {z : Z}

theorem Physical.solves (h : Physical R p V e z) : R.eqn p (e,z) = 0 :=
  Prod.ext h.graph ((h.reduced.self_of_nhds h.graph).trans (h.vanishes.self_of_nhds h.passage))

public def port (i : I k) : Vars k Z →L[ℝ] Ends × Z :=
  (((ContinuousLinearMap.proj i).prod (ContinuousLinearMap.proj (finRotate (k+1) i))).comp
    (ContinuousLinearMap.fst ℝ _ _)).prod ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ _ _))

theorem port_apply (i : I k) (x : Vars k Z) :
    port i x = ((x.1 i,x.1 (finRotate (k+1) i)),x.2 i) := rfl

public def input (i : I k) : P × Vars k Z →L[ℝ] P × Ends × Z :=
  (ContinuousLinearMap.fst ℝ _ _).prod ((port i).comp (ContinuousLinearMap.snd ℝ _ _))

variable (L : I k → Rule P Z)

public def system : Datum P (Vars k Z) (Eqs k Z) where
  dom := Domain.all fun i => (L i).dom.pull (input i) (input (P := P) (Z := Z) i).analyticAt
  f q := (fun i => ((L i).f (input i q)).1,fun i => ((L i).f (input i q)).2)
  analytic q h := by
    have ha (i) := ((L i).analytic _ ((Domain.mem_all _ _).mp h i)).comp ((input i).analyticAt q)
    exact (analyticAt_pi_iff.mpr fun i => analyticAt_fst.comp (ha i)).prod
      (analyticAt_pi_iff.mpr fun i => analyticAt_snd.comp (ha i))

public def target (p : P) (V : Plane → Plane) (C : Set Plane) (x : Vars k Z) : Prop :=
  (∀ i, x.1 i ∈ C) ∧ ∀ i, Nonempty (Physical (L i) p V (port i x).1 (x.2 i))

theorem target_mem {C : Set Plane} {x : Vars k Z} (h : target L p V C x) : x ∈ (system L).fibre p := by
  let h' := fun i => Classical.choice (h.2 i)
  refine ⟨(Domain.mem_all _ _).mpr (fun i => (h' i).inside),Prod.ext ?_ ?_⟩
  · exact funext fun i => congrArg Prod.fst (h' i).solves
  exact funext fun i => congrArg Prod.snd (h' i).solves

public def word [FiniteDimensional ℝ P] [FiniteDimensional ℝ Z] (param : Poly → Poly → P) : Word where
  P := P
  X := Vars k Z
  Y := Eqs k Z
  system := system L
  param := param
  target A B := target L (param A B) (field A B)

end
end Hilbert16.Assembly
end -- module Hilbert16.Assembly.System

section -- module Hilbert16.Assembly.Regular



/-! # Independence of the cut coordinates and the graph equations -/

namespace Hilbert16.Assembly

open Dulac Set Filter Function Holonomy
open scoped Topology

noncomputable section

variable {P Z : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {k : ℕ} {p : P} {V : Plane → Plane} {C : Set Plane} {x : Vars k Z}
  {L : I k → Rule P Z}

public def endpoint (i : I k) : Vars k Z →L[ℝ] Plane :=
  (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ _ _)

public abbrev Boxes (V : Plane → Plane) (x : Vars k Z) := ∀ i, Box V (x.1 i)

public def transverse (B : Boxes V x) (y : Vars k Z) (i : I k) := (B i).ξ (y.1 i)

theorem analytic_transverse (B : Boxes V x) : AnalyticAt ℝ (transverse B) x :=
  analyticAt_pi_iff.mpr fun i => (B i).analyticξ.comp_of_eq ((endpoint i).analyticAt x) rfl

theorem derivative_transverse (B : Boxes V x) (u : Vars k Z) (i : I k) :
    fderiv ℝ (transverse B) x u i = fderiv ℝ (B i).ξ (x.1 i) (u.1 i) := by
  let e := endpoint (Z := Z) i
  let f : Cyclic.Rows k →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have h₁ := f.hasFDerivAt.comp x (analytic_transverse B).differentiableAt.hasFDerivAt
  have h : DifferentiableAt ℝ (B i).ξ (e x) := (B i).analyticξ.differentiableAt
  have h₂ := h.hasFDerivAt.comp x e.hasFDerivAt
  exact DFunLike.congr_fun (h₁.unique h₂) u

public def graph (L : I k → Rule P Z) (p : P) (x : Vars k Z) := ((system L).eqn p x).1

theorem analytic_graph (h : target L p V C x) : AnalyticAt ℝ (graph L p) x :=
  analyticAt_fst.comp ((system L).analytic_eqn p x (target_mem L h).1)

theorem derivative_graph (h : target L p V C x) (u : I k → Z) (i : I k) :
    fderiv ℝ (graph L p) x (0,u) i =
      fderiv ℝ (fun a => ((L i).eqn p ((port i x).1,a)).1) (x.2 i) (u i) := by
  let g := fun a => ((L i).eqn p ((port i x).1,a)).1
  let pr : (I k → Z) →L[ℝ] Z := ContinuousLinearMap.proj i
  obtain ⟨H⟩ := h.2 i
  have hg : AnalyticAt ℝ g (x.2 i) :=
    (analyticAt_fst.comp ((L i).analytic_eqn p _ H.inside)).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  have hh := pr.hasFDerivAt.comp x (analytic_graph h).differentiableAt.hasFDerivAt
  have h₁ := hh.comp (f := fun z => (x.1,z)) x.2 (hasFDerivAt_prodMk_right x.1 x.2)
  have h' : DifferentiableAt ℝ g (pr x.2) := hg.differentiableAt
  have h₂ := h'.hasFDerivAt.comp x.2 pr.hasFDerivAt
  exact DFunLike.congr_fun (h₁.unique h₂) u

public def flatten (k : ℕ) (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] :
    (I k → Z) ≃L[ℝ] (Fin (Module.finrank ℝ (I k → Z)) → ℝ) :=
  ContinuousLinearEquiv.ofFinrankEq (by simp)

theorem independent [FiniteDimensional ℝ Z] (h : target L p V C x) (B : Boxes V x) :
    Surjective ((fderiv ℝ (flatten k Z ∘ graph L p) x).prod (fderiv ℝ (transverse B) x)) := by
  have hg : Surjective (fun u => fderiv ℝ (graph L p) x (0,u)) := by
    intro v
    choose u hu using fun i => (Classical.choice (h.2 i)).regular (v i)
    exact ⟨u,funext fun i => (derivative_graph h u i).trans (hu i)⟩
  have hr : Surjective (fderiv ℝ (transverse B) x) := by
    intro v
    let w : Vars k Z := (fun i => v i • Rotation.J (V (x.1 i)),0)
    refine ⟨w,funext fun i => ?_⟩
    rw [derivative_transverse]
    simp [w,(B i).derivative]
  let e := flatten k Z
  let a := (ContinuousLinearMap.inr ℝ (I k → Plane) (I k → Z)).comp e.symm.toContinuousLinearMap
  apply Cyclic.regular_block a _ hr
  · apply ContinuousLinearMap.ext
    intro w
    funext i
    change fderiv ℝ (transverse B) x (0,e.symm w) i = 0
    rw [derivative_transverse]
    exact map_zero _
  intro v
  obtain ⟨u,hu⟩ := hg (e.symm v)
  refine ⟨e u,?_⟩
  rw [((flatten k Z).hasFDerivAt.comp x (analytic_graph h).differentiableAt.hasFDerivAt).fderiv]
  change e (fderiv ℝ (graph L p) x (0,e.symm (e u))) = v
  dsimp only at hu
  rw [e.symm_apply_apply,hu,e.apply_symm_apply]

end
end Hilbert16.Assembly
end -- module Hilbert16.Assembly.Regular

section -- module Hilbert16.Assembly.Mismatch



/-!
# Rank and separation of assembled words (§13.9)

At a target, choose one flow box for each endpoint variable.
The physical links give an oriented holonomy chain. Each
reduced equation is a nonzero analytic multiple of its
holonomy mismatch, including away from the transfer zero set.
-/

namespace Hilbert16.Assembly

open Dulac Set Filter Function Holonomy
open scoped Topology

noncomputable section

variable {P Z : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  {k : ℕ} {p : P} {V : Plane → Plane} {C : Set Plane} {x : Vars k Z}
  {L : I k → Rule P Z}

theorem mismatch (ha : AnalyticOnNhd ℝ V univ) (hc : IsHyperbolicOrbit V C)
    (ht : target L p V C x) :
    Nonempty (CyclicMismatch ((system L).eqn p) (endpoint 0) C x) := by
  let ρ := finRotate (k+1)
  let h := fun i => Classical.choice (ht.2 i)
  have hn (i) : V (x.1 i) ≠ 0 := hc.1.ne_zero ha.contDiff (ht.1 i)
  let B : Boxes V x := fun i => Classical.choice (box ha (hn i))
  let u : ∀ i, Link (B i) (B (ρ i)) (h i).U := fun i =>
    Classical.choice (link _ _ ha (hn (ρ i)) (h i).open_U (h i).passage)
  let H := fun i => (u i).H
  have hH (i) : AnalyticAt ℝ (H i) 0 := (u i).analytic
  have h₀ (i) : H i 0 = 0 := (u i).zero
  let chain : Chain V C H :=
    { σ := fun i => sectionAt V (x.1 i)
      ψ := fun i => (u i).ψ
      τ := fun i => (u i).τ
      cut := fun i => by rw [section_zero]; exact ht.1 i
      regular := fun i => (sectionD _ _).differentiableAt
      transverse := fun i => by rw [(sectionD _ _).deriv,section_zero]; exact (Rotation.det_J_pos (hn i)).ne'
      analytic := hH
      fixes := h₀
      link := fun i => (u i).travels }
  choose w hw hn' he using fun i => (u i).factor (h i).analytic (h i).nonzero (h i).vanishes
  let W := fun y : Vars k Z => fun i => w i (port i y).1
  let split := (flatten k Z).prodCongr (ContinuousLinearEquiv.refl ℝ (Cyclic.Rows k))
  have hai (i) : AnalyticAt ℝ (fun y : Vars k Z => (port i y).1) x :=
    analyticAt_fst.comp ((port i).analyticAt x)
  refine ⟨⟨k,Module.finrank ℝ (I k → Z),split,transverse B,W,H,analytic_transverse B,
    funext (fun i => (B i).ξ₀),analyticAt_pi_iff.mpr (fun i => (hw i).comp_of_eq (hai i) rfl),
    hn',hH,h₀,chain.multiplier ha hc,independent ht B,?_,?_⟩⟩
  · have hlocal (i) : ∀ᶠ y in 𝓝 x, ((L i).eqn p (port i y)).1 = 0 →
        ((L i).eqn p (port i y)).2 = w i (port i y).1 * (u i).residual (port i y).1 := by
      filter_upwards [((port i).continuous.tendsto x).eventually (h i).reduced,
        (hai i).continuousAt.tendsto.eventually (he i)] with y hred hm hg
      exact (hred hg).trans hm
    filter_upwards [eventually_all.mpr hlocal] with y hy hg
    have hzero : graph L p y = 0 := (flatten k Z).map_eq_zero_iff.mp hg
    exact funext fun i => hy i (congrFun hzero i)
  filter_upwards [((endpoint (Z := Z) (0 : I k)).continuous.tendsto x).eventually
    ((B 0).plaque ha hc.1 (ht.1 0))] with y hy hz
  exact hy (congrFun hz 0)

theorem word_mismatch [FiniteDimensional ℝ P] (L : I k → Rule P Z) (param : Poly → Poly → P)
    (A B : Poly) : (word L param).HasMismatch A B := by
  refine ⟨endpoint (Z := Z) (0 : I k),fun x _ => (endpoint (Z := Z) (0 : I k)).analyticAt x,?_⟩
  exact fun C hC x _ ht => mismatch (analytic_field A B) hC.1 ht

end
end Hilbert16.Assembly
end -- module Hilbert16.Assembly.Mismatch

section -- module Hilbert16.Assembly.Alternating



/-! # Interleaving connectors and interior passages -/

namespace Hilbert16.Assembly

open Set Function Dulac

variable {k : ℕ}

public def index (i : I (2*k+1)) : I k := ⟨i.val / 2,by have h := i.isLt; omega⟩

public def zip {A : Type} (f g : I k → A) (i : I (2*k+1)) :=
  if i.val % 2 = 0 then f (index i) else g (index i)

theorem zip_rotate {A : Type} (f g : I k → A) (i : I (2*k+1)) :
    zip f g (finRotate (2*k+1+1) i) = zip g (fun j => f (finRotate (k+1) j)) i := by
  rcases i with ⟨i,hi⟩
  by_cases h : i < 2*k+1
  · rw [finRotate_of_lt h]
    unfold zip index
    dsimp only
    by_cases he : i % 2 = 0
    · rw [if_neg (show (i+1)%2 ≠ 0 by omega),if_pos he]
      exact congrArg g (Fin.ext (by dsimp; omega))
    rw [if_pos (show (i+1)%2 = 0 by omega),if_neg he]
    rw [finRotate_of_lt (show i/2 < k by omega)]
    exact congrArg f (Fin.ext (by dsimp; omega))
  have h' : i = 2*k+1 := by omega
  subst i
  rw [finRotate_last']
  unfold zip index
  have hi' : (2*k+1)/2 = k := by omega
  simp only [Nat.zero_mod,Nat.zero_div,ite_true,hi']
  rw [if_neg (show (2*k+1)%2 ≠ 0 by omega),finRotate_last']

noncomputable section

variable {P Z : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] {p : P} {V : Plane → Plane} {C : Set Plane}

theorem zip_target (F G : I k → Rule P Z) (u v : I k → Plane)
    (hu : ∀ i, u i ∈ C) (hv : ∀ i, v i ∈ C)
    (hf : ∀ i, ∃ z, Nonempty (Physical (F i) p V (u i,v i) z))
    (hg : ∀ i, ∃ z, Nonempty (Physical (G i) p V (v i,u (finRotate (k+1) i)) z)) :
    ∃ x, target (zip F G) p V C x := by
  choose f hf' using hf
  choose g hg' using hg
  refine ⟨(zip u v,zip f g),?_,?_⟩
  · intro i
    unfold zip
    dsimp only
    split
    · exact hu _
    exact hv _
  intro i
  rw [port_apply]
  dsimp only
  rw [zip_rotate]
  by_cases h : i.val%2 = 0
  · simpa [zip,h] using hf' (index i)
  simpa [zip,h] using hg' (index i)

end
end Hilbert16.Assembly
end -- module Hilbert16.Assembly.Alternating

section -- module Hilbert16.Connectors.Transfer



/-!
# The uniform real analytic connector (Lemma 12.39)

Work on a sufficiently small fixed polydisc around the zero
coefficients and zero input. Unlike the quantitative complex
construction, the radius here is existential. The physical
normalization can be made small enough for any positive radius.
-/

namespace Hilbert16.Connector

open Dulac Filter Set
open scoped Topology

noncomputable section

public abbrev Mon (d : ℕ) := Fin (d+1) × Fin (d+1)

public abbrev Coeff (d : ℕ) := Mon d → ℝ

public abbrev Data (d : ℕ) := Coeff d × Coeff d

variable {d : ℕ}

public def val (p : Coeff d) (z : Plane) :=
  ∑ i, p i * z.1 ^ i.1.val * z.2 ^ i.2.val

@[simp] theorem val_zero (z : Plane) : val (0 : Coeff d) z = 0 := by simp [val]

theorem analytic_val (z : Coeff d × Plane) :
    AnalyticAt ℝ (fun q : Coeff d × Plane => val q.1 q.2) z := by
  apply Finset.analyticAt_fun_sum
  intro i _
  exact ((((ContinuousLinearMap.proj i : Coeff d →L[ℝ] ℝ).analyticAt _).comp analyticAt_fst).mul
    ((analyticAt_fst.comp analyticAt_snd).fun_pow _)).mul
      ((analyticAt_snd.comp analyticAt_snd).fun_pow _)

public def den (p : Data d) (z : Plane) := 1 + val p.1 z

public def num (p : Data d) (z : Plane) := val p.2 z

public def velocity (p : Data d × Plane) : Plane := (1,num p.1 p.2 / den p.1 p.2)

theorem analytic_den (p : Data d × Plane) : AnalyticAt ℝ (fun q : Data d × Plane => den q.1 q.2) p :=
  analyticAt_const.add ((analytic_val _).comp ((analyticAt_fst.comp analyticAt_fst).prod analyticAt_snd))

theorem analytic_velocity (p : Data d × Plane) (h : den p.1 p.2 ≠ 0) : AnalyticAt ℝ velocity p :=
  analyticAt_const.prod (((analytic_val _).comp
    ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd)).div (analytic_den _) h)

/-- The coefficient and input bounds in the physical system are taken
strictly smaller than this common radius. -/
public structure Transfer (d : ℕ) where
  radius : ℝ
  pos : 0 < radius
  z : (Data d × ℝ) × ℝ → ℝ
  initial : ∀ p, ‖p‖ < radius → z (p,0) = p.2
  analytic : ∀ p, ‖p‖ < radius → ∀ s ∈ Icc 0 1, AnalyticAt ℝ z (p,s)
  bound : ∀ p, ‖p‖ < radius → ∀ s ∈ Icc 0 1, |z (p,s)| < 1/2
  regular : ∀ p, ‖p‖ < radius → ∀ s ∈ Icc 0 1, 1/2 < den p.1 (s,z (p,s))
  ode : ∀ p, ‖p‖ < radius → ∀ s ∈ Icc 0 1,
    HasDerivAt (fun t => z (p,t)) (num p.1 (s,z (p,s)) / den p.1 (s,z (p,s))) s

theorem transfer (d : ℕ) : Nonempty (Transfer d) := by
  let u := fun s : ℝ => (s,(0:ℝ))
  have hsol : ∀ s ∈ Icc (0:ℝ) 1, GermFlow.Solution velocity (0:Data d) u s := by
    intro s _
    refine ⟨?_,analytic_velocity _ (by simp [den])⟩
    have he : velocity ((0:Data d),u s) = (1,0) := by simp [velocity,num]
    rw [he]
    exact (hasDerivAt_id' s).prodMk (hasDerivAt_const _ _)
  obtain ⟨ψ,U,hU,δ,hδ,href,hr⟩ := GermFlow.analytic_along (0:Data d) zero_le_one hsol
  let k := fun p : Data d × ℝ => (p.1,((0:ℝ),p.2))
  have hk (p) : AnalyticAt ℝ k p := analyticAt_fst.prod (analyticAt_const.prod analyticAt_snd)
  let f := fun q : (Data d × ℝ) × ℝ => ψ (k q.1,q.2)
  let z := fun q => (f q).2
  have he : ∀ᶠ p in 𝓝 (0:Data d × ℝ), f (p,0) = (0,p.2) ∧ ∀ s ∈ Icc 0 1,
      AnalyticAt ℝ f (p,s) ∧ HasDerivAt (fun t => f (p,t)) (velocity (p.1,f (p,s))) s := by
    filter_upwards [(hk 0).continuousAt hU] with p hp
    refine ⟨(hr _ hp).1,fun s hs => ?_⟩
    have hs' : s ∈ Ioo (-δ) (1+δ) := ⟨(neg_neg_of_pos hδ).trans_le hs.1,
      hs.2.trans_lt (lt_add_of_pos_right _ hδ)⟩
    obtain ⟨ha,hd,_⟩ := (hr _ hp).2 _ hs'
    exact ⟨ha.comp_of_eq (((hk _).comp analyticAt_fst).prod analyticAt_snd) rfl,hd⟩
  have hb : ∀ᶠ p in 𝓝 (0:Data d × ℝ), ∀ s ∈ Icc (0:ℝ) 1,
      |z (p,s)| < 1/2 ∧ 1/2 < den p.1 (f (p,s)) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro s hs
    have h : f (0,s) = (s,0) := href s hs
    have hc := (he.self_of_nhds.2 _ hs).1.continuousAt
    have hd := (analytic_den _).continuousAt.comp (continuousAt_fst.fst.prodMk hc)
    exact (hc.snd.abs.eventually_lt continuousAt_const (by simp [h])).and
      (continuousAt_const.eventually_lt hd (by simp [den]; norm_num))
  obtain ⟨r,hp,hu⟩ := Metric.eventually_nhds_iff.mp (he.and hb)
  have hall {p : Data d × ℝ} (h : ‖p‖ < r) := hu (show dist p 0 < r by simpa using h)
  have hf {p : Data d × ℝ} (h : ‖p‖ < r) (s : ℝ) (hs : s ∈ Icc 0 1) : f (p,s) = (s,z (p,s)) := by
    let g := fun t => (f (p,t)).1 - t
    have hd (t) (ht : t ∈ Icc 0 1) : HasDerivAt g 0 t := by
      have h' := ((hall h).1.2 _ ht).2.hasFDerivAt.fst.hasDerivAt
      refine (h'.sub (hasDerivAt_id' t)).congr_deriv ?_
      simp [velocity]
    have hh := constant_of_derivWithin_zero (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => (hd t (Ico_subset_Icc_self ht)).hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc zero_lt_one t (Ico_subset_Icc_self ht))) s hs
    have hz : g 0 = 0 := by simp [g,(hall h).1.1]
    exact Prod.ext (sub_eq_zero.mp (hh.trans hz)) rfl
  refine ⟨⟨r,hp,z,fun p h => congrArg Prod.snd (hall h).1.1,
    fun p h s hs => analyticAt_snd.comp ((hall h).1.2 _ hs).1,
    fun p h s hs => ((hall h).2 _ hs).1,?_,?_⟩⟩
  · intro p h s hs
    rw [← hf h s hs]
    exact ((hall h).2 _ hs).2
  intro p h s hs
  have hh := ((hall h).1.2 _ hs).2.hasFDerivAt.snd.hasDerivAt
  simpa [velocity,hf h s hs] using hh

end
end Hilbert16.Connector
end -- module Hilbert16.Connectors.Transfer

section -- module Hilbert16.Connectors.Expansion



/-!
# Translation and anisotropic dilation of polynomial fields

Use a rectangular monomial index set. It includes all total
degrees up to d. Pairs with higher total degree can be assigned
zero coefficients without changing the transfer.
-/

namespace Hilbert16.Connector

open Dulac Filter Set
open scoped Topology

noncomputable section

variable {d : ℕ}

public def basis (i : Mon d) (a : ℝ) : Coeff d := fun j => if j = i then a else 0

theorem val_basis (i : Mon d) (a : ℝ) (z : Plane) :
    val (basis i a) z = a * z.1 ^ i.1.val * z.2 ^ i.2.val := by
  simp [val,basis,ite_mul]

theorem val_sum {ι : Type*} (s : Finset ι) (p : ι → Coeff d) (z : Plane) :
    val (∑ i ∈ s, p i) z = ∑ i ∈ s, val (p i) z := by
  simp only [val,Finset.sum_apply,Finset.sum_mul]
  rw [Finset.sum_comm]

theorem val_scale (a : ℝ) (p : Coeff d) (z : Plane) :
    val (a • p) z = a * val p z := by
  simp [val,Finset.mul_sum,mul_assoc]

theorem val_sub (p q : Coeff d) (z : Plane) : val (p-q) z = val p z - val q z := by
  simp [val,sub_mul,Finset.sum_sub_distrib]

theorem represent {P : Poly} (hd : P.totalDegree ≤ d) : ∃ p : Coeff d, ∀ z, val p z = eval P z := by
  classical
  have hb (i : P.support) (j : Fin 2) : i.val j < d+1 :=
    Nat.lt_succ_of_le ((MvPolynomial.le_degreeOf_of_mem_support j i.property).trans
      ((MvPolynomial.degreeOf_le_totalDegree P j).trans hd))
  let f := fun i : P.support => basis (⟨i.val 0,hb i 0⟩,⟨i.val 1,hb i 1⟩) (P.coeff i.val)
  refine ⟨∑ i, f i,fun z => ?_⟩
  rw [val_sum,eval_plane_sum]
  rw [← Finset.sum_attach P.support]
  apply Finset.sum_congr rfl
  intro i _
  simp [f,val_basis,mul_assoc]

public def term (n i : ℕ) (a b : ℝ) := (n.choose i : ℝ) * a ^ (n-i) * b ^ i

private theorem expand_pow (a b t : ℝ) (n : Fin (d+1)) :
    ∑ i : Fin (d+1), term n.val i.val a b * t ^ i.val = (a + b*t)^n.val := by
  let f := fun i => term n.val i a b * t ^ i
  change (∑ i : Fin (d+1), f i.val) = _
  rw [Fin.sum_univ_eq_sum_range f,add_comm a,add_pow]
  have he : ∑ i ∈ Finset.range (d+1), f i = ∑ i ∈ Finset.range (n.val+1), f i := by
    symm
    refine Finset.sum_subset (Finset.range_mono n.isLt) ?_
    intro i _ hi
    have h : n.val < i := by simpa using hi
    simp [f,term,Nat.choose_eq_zero_of_lt h]
  rw [he]
  apply Finset.sum_congr rfl
  intro i _
  simp only [f,term,mul_pow]
  ring

public def chart (q : Plane) (r : ℝ) (z : Plane) : Plane :=
  (q.1 + r^2*z.1,q.2+r*z.2)

public def expand (p : Coeff d) (q : Plane) (r : ℝ) (j : Mon d) :=
  ∑ i, p i * term i.1.val j.1.val q.1 (r^2) * term i.2.val j.2.val q.2 r

theorem val_expand (p : Coeff d) (q : Plane) (r : ℝ) (z : Plane) :
    val (expand p q r) z = val p (chart q r z) := by
  simp only [val,expand,chart,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← expand_pow q.1 (r^2) z.1 i.1,← expand_pow q.2 r z.2 i.2,Fintype.sum_prod_type]
  simp only [Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  ring

theorem expand_zero (p : Coeff d) (q : Plane) : expand p q 0 = basis (0,0) (val p q) := by
  funext j
  by_cases h₁ : j.1 = 0
  · by_cases h₂ : j.2 = 0
    · have hj : j = (0,0) := Prod.ext h₁ h₂
      simp [hj,expand,basis,term,val]
    have hn : j.2.val ≠ 0 := fun e => h₂ (Fin.ext e)
    have hj : j ≠ (0,0) := fun e => h₂ (congrArg Prod.snd e)
    simp [expand,basis,term,hn,hj]
  have hn : j.1.val ≠ 0 := fun e => h₁ (Fin.ext e)
  have hj : j ≠ (0,0) := fun e => h₁ (congrArg Prod.fst e)
  simp [expand,basis,term,hn,hj]

theorem analytic_expand (x : Coeff d × Plane × ℝ) :
    AnalyticAt ℝ (fun y : Coeff d × Plane × ℝ => expand y.1 y.2.1 y.2.2) x := by
  apply analyticAt_pi_iff.mpr
  intro j
  apply Finset.analyticAt_fun_sum
  intro i _
  have hp := ((ContinuousLinearMap.proj i : Coeff d →L[ℝ] ℝ).analyticAt _).comp
    (analyticAt_fst (p := x) (𝕜 := ℝ))
  have hq : AnalyticAt ℝ (fun y : Coeff d × Plane × ℝ => y.2.1) x := analyticAt_fst.comp analyticAt_snd
  have hr : AnalyticAt ℝ (fun y : Coeff d × Plane × ℝ => y.2.2) x := analyticAt_snd.comp analyticAt_snd
  exact (hp.mul ((analyticAt_const.mul ((analyticAt_fst.comp hq).fun_pow _)).mul ((hr.fun_pow _).fun_pow _))).mul
    ((analyticAt_const.mul ((analyticAt_snd.comp hq).fun_pow _)).mul (hr.fun_pow _))

public def system (p : Data d) (q : Plane) : Plane := (val p.1 q,val p.2 q)

public def normalize (p : Data d) (q : Plane) (r : ℝ) : Data d :=
  ((val p.1 q)⁻¹ • expand p.1 q r - basis (0,0) 1,(r / val p.1 q) • expand p.2 q r)

theorem den_normalize (p : Data d) (q : Plane) (r : ℝ) (z : Plane) :
    den (normalize p q r) z = val p.1 (chart q r z) / val p.1 q := by
  simp [den,normalize,val_sub,val_scale,val_basis,val_expand,div_eq_mul_inv,mul_comm]

theorem num_normalize (p : Data d) (q : Plane) (r : ℝ) (z : Plane) :
    num (normalize p q r) z = r * val p.2 (chart q r z) / val p.1 q := by
  simp [num,normalize,val_scale,val_expand,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc]

theorem normalize_zero (p : Data d) {q : Plane} (h : val p.1 q ≠ 0) : normalize p q 0 = 0 := by
  unfold normalize
  rw [expand_zero]
  apply Prod.ext
  · funext i
    simp [basis,mul_ite,h]
  simp

theorem analytic_normalize (x : Data d × Plane × ℝ) (h : val x.1.1 x.2.1 ≠ 0) :
    AnalyticAt ℝ (fun y : Data d × Plane × ℝ => normalize y.1 y.2.1 y.2.2) x := by
  have ha : AnalyticAt ℝ (fun y : Data d × Plane × ℝ => val y.1.1 y.2.1) x :=
    (analytic_val _).comp ((analyticAt_fst.comp analyticAt_fst).prod (analyticAt_fst.comp analyticAt_snd))
  have he : AnalyticAt ℝ (fun y : Data d × Plane × ℝ => expand y.1.1 y.2.1 y.2.2) x :=
    (analytic_expand _).comp ((analyticAt_fst.comp analyticAt_fst).prod analyticAt_snd)
  have he' : AnalyticAt ℝ (fun y : Data d × Plane × ℝ => expand y.1.2 y.2.1 y.2.2) x :=
    (analytic_expand _).comp ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd)
  exact (((ha.inv h).smul he).sub analyticAt_const).prod
    (((analyticAt_snd.comp analyticAt_snd).div ha h).smul he')

end
end Hilbert16.Connector
end -- module Hilbert16.Connectors.Expansion

section -- module Hilbert16.Geometry



/-!
# Cutting periodic orbits at a stratified boundary

Lemma 12.35 and Theorem 12.36. The input is the boundary decomposition
of Lemma 12.34. All orbits to be cut are required to lie within the domain
of the subdivision.
-/

open Dulac Set Filter Topology

namespace Hilbert16.Geometry

noncomputable section

section Tangency

variable {V : Plane → Plane} {σ v : ℝ → Plane} {I : Set ℝ}

/-- The coefficient of the velocity along a tangent arc. -/
private def speed (u v : Plane) : ℝ := (u.1 * v.1 + u.2 * v.2) / (u.1 ^ 2 + u.2 ^ 2)

private lemma speed_denom {u : Plane} (hu : u ≠ 0) : u.1 ^ 2 + u.2 ^ 2 ≠ 0 := by
  intro h
  apply hu
  have h₁ : u.1 = 0 := by nlinarith [sq_nonneg u.2]
  have h₂ : u.2 = 0 := by nlinarith [sq_nonneg u.1]
  exact Prod.ext h₁ h₂

private lemma speed_smul {u v : Plane} (hu : u ≠ 0) (h : det u v = 0) :
    speed u v • u = v := by
  have hd := speed_denom hu
  unfold det at h
  apply Prod.ext <;> dsimp [speed] <;> field_simp
  · linear_combination u.2 * h
  · linear_combination -u.1 * h

/-- A time-rescaled solution through a point of an entire orbit stays
on that orbit. The time-change rate need not be positive or nonzero. -/
theorem arc_on_orbit (hV : LocallyLipschitz V) {γ : ℝ → Plane}
    (hγ : ∀ t, HasDerivAt γ (V (γ t)) t) (hI : IsOpen I) (hIc : I.OrdConnected)
    {k : ℝ → ℝ} (hk : ContinuousOn k I)
    (hd : ∀ t ∈ I, HasDerivAt σ (k t • V (σ t)) t)
    {a b : ℝ} (ha : a ∈ I) (he : σ a = γ b) :
    ∀ t ∈ I, σ t = γ (b + ∫ s in a..t, k s) := by
  let θ : ℝ → ℝ := fun t => b + ∫ s in a..t, k s
  let η := γ ∘ θ
  have hθ (t : ℝ) (ht : t ∈ I) : HasDerivAt θ (k t) t :=
    (intervalIntegral.integral_hasDerivAt_right
      ((hk.mono (hIc.uIcc_subset ha ht)).intervalIntegrable)
      (hk.stronglyMeasurableAtFilter hI t ht) (hk.continuousAt (hI.mem_nhds ht))).const_add b
  have hη (t : ℝ) (ht : t ∈ I) : HasDerivAt η (k t • V (η t)) t :=
    (hγ _).scomp t (hθ t ht)
  have hnear (t : ℝ) (ht : t ∈ I) (heq : σ t = η t) : σ =ᶠ[𝓝 t] η := by
    obtain ⟨K, U, hU, hL⟩ := hV (σ t)
    have hk' : ∀ᶠ u in 𝓝 t, ‖k u‖₊ < ‖k t‖₊ + 1 :=
      (hk.continuousAt (hI.mem_nhds ht)).nnnorm.eventually_lt continuousAt_const
        (lt_add_one _)
    refine ODE_solution_unique_of_eventually (v := fun u x => k u • V x)
      (s := fun _ => U) (K := (‖k t‖₊ + 1) * K) ?_ ?_ ?_ heq
    · exact hk'.mono fun u hu =>
        ((lipschitzWith_smul (k u)).comp_lipschitzOnWith hL).weaken (mul_le_mul_left hu.le K)
    · filter_upwards [hI.mem_nhds ht, (hd t ht).continuousAt hU] with u hu hu'
      exact ⟨hd u hu, hu'⟩
    · filter_upwards [hI.mem_nhds ht, (hη t ht).continuousAt (heq ▸ hU)] with u hu hu'
      exact ⟨hη u hu, hu'⟩
  have hcl : IsClopen {t : I | σ t = η t} := by
    constructor
    · exact isClosed_eq
        (continuous_iff_continuousAt.mpr fun t =>
          (hd t t.property).continuousAt.comp continuous_subtype_val.continuousAt)
        (continuous_iff_continuousAt.mpr fun t =>
          (hη t t.property).continuousAt.comp continuous_subtype_val.continuousAt)
    · exact isOpen_iff_mem_nhds.mpr fun t ht =>
        continuous_subtype_val.continuousAt.eventually (hnear _ t.property ht)
  have : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.mp hIc.isPreconnected
  have hu := hcl.eq_univ ⟨⟨a, ha⟩, by simpa [η, θ] using he⟩
  intro t ht
  exact show (⟨t, ht⟩ : I) ∈ {t : I | σ t = η t} from hu.symm ▸ mem_univ _

/-- Lemma 12.35(ii) for arcs meeting a periodic orbit, as used in
Theorem 12.36. -/
theorem tangent_arc_subset (hV : ContDiff ℝ 1 V) {C : Set Plane}
    (hC : IsPeriodicOrbit V C) (hI : IsOpen I) (hIc : I.OrdConnected)
    (hd : ∀ t ∈ I, HasDerivAt σ (v t) t) (hv : ContinuousOn v I)
    (ht : ∀ t ∈ I, V (σ t) ≠ 0 ∧ det (V (σ t)) (v t) = 0)
    (hmeet : (σ '' I ∩ C).Nonempty) : σ '' I ⊆ C := by
  let k := fun t => speed (V (σ t)) (v t)
  have hc : ContinuousOn (fun t => V (σ t)) I :=
    fun t ht => (hV.continuous.continuousAt.comp (hd t ht).continuousAt).continuousWithinAt
  have hk : ContinuousOn k I :=
    ((hc.fst.mul hv.fst).add (hc.snd.mul hv.snd)).div
      ((hc.fst.pow 2).add (hc.snd.pow 2)) (fun t h => speed_denom (ht t h).1)
  have hd' (t : ℝ) (h : t ∈ I) : HasDerivAt σ (k t • V (σ t)) t :=
    (hd t h).congr_deriv (speed_smul (ht t h).1 (ht t h).2).symm
  obtain ⟨γ, hγ, _, _, rfl⟩ := hC
  obtain ⟨_, ⟨a, ha, rfl⟩, b, hb⟩ := hmeet
  rintro _ ⟨t, ht, rfl⟩
  exact ⟨_, (arc_on_orbit hV.locallyLipschitz hγ hI hIc hk hd' ha hb.symm t ht).symm⟩

end Tangency

public def TransversePiece (V : Plane → Plane) (A : Set Plane) : Prop :=
  ∃ (I : Set ℝ) (σ v : ℝ → Plane), A = σ '' I ∧ I.OrdConnected ∧
    (∀ t ∈ I, HasDerivAt σ (v t) t) ∧ ContinuousOn v I ∧
    ∀ t ∈ I, det (V (σ t)) (v t) ≠ 0

public def TangentPiece (V : Plane → Plane) (A : Set Plane) : Prop :=
  ∃ (I : Set ℝ) (σ v : ℝ → Plane), A = σ '' I ∧ IsOpen I ∧ I.OrdConnected ∧
    (∀ t ∈ I, HasDerivAt σ (v t) t) ∧ ContinuousOn v I ∧
    ∀ t ∈ I, V (σ t) ≠ 0 ∧ det (V (σ t)) (v t) = 0

/-- The geometric data used from Lemma 12.34, for a single field. Empty
pieces are permitted so the index spaces can be uniform in the field. -/
public structure Subdivision (K : Set Plane) (α : Type) (n m : ℕ) (V : Plane → Plane) where
  cell : α → Set Plane
  open_cell : ∀ i, IsOpen (cell i)
  disjoint : ∀ i j, i ≠ j → Disjoint (cell i) (cell j)
  vertical : ∀ x ∈ K, (V x).1 = 0 → x ∉ ⋃ i, cell i
  hit : Fin n → Set Plane
  tangent : Fin m → Set Plane
  hit_type : ∀ i, (hit i).Subsingleton ∨ TransversePiece V (hit i)
  tangent_type : ∀ i, TangentPiece V (tangent i)
  cover : ∀ x ∈ K, x ∉ ⋃ i, cell i → V x = 0 ∨ (∃ i, x ∈ hit i) ∨ (∃ i, x ∈ tangent i)

/-- Select the abscissa or the ordinate. -/
public def axis (a : Bool) : Plane →L[ℝ] ℝ :=
  if a then ContinuousLinearMap.fst ℝ ℝ ℝ else ContinuousLinearMap.snd ℝ ℝ ℝ

/-- Every linear coordinate has a stationary point on a periodic orbit. -/
theorem stationary {V : Plane → Plane} {C : Set Plane} (hC : IsPeriodicOrbit V C)
    (l : Plane →L[ℝ] ℝ) : ∃ x ∈ C, l (V x) = 0 := by
  obtain ⟨x, hx, hm⟩ := hC.isCompact.exists_isMaxOn hC.isConnected.nonempty l.continuous.continuousOn
  obtain ⟨γ, hγ, _, _, rfl⟩ := hC
  obtain ⟨t, rfl⟩ := hx
  have hmax : IsLocalMax (l ∘ γ) t :=
    Eventually.of_forall fun s => hm (mem_range_self s)
  exact ⟨γ t, mem_range_self t, hmax.hasDerivAt_eq_zero (l.hasFDerivAt.comp_hasDerivAt t (hγ t))⟩

/-- Theorem 12.36(i). -/
theorem vertical_no_orbit {V : Plane → Plane} (hV : ContDiff ℝ 1 V)
    (h : ∀ x, (V x).1 = 0) (C : Set Plane) : ¬ IsPeriodicOrbit V C := by
  intro hC
  obtain ⟨x, hx, he⟩ := stationary hC (axis false)
  exact hC.ne_zero hV hx (Prod.ext (h x) he)

namespace Subdivision

variable {K : Set Plane} {α : Type} {n m : ℕ} {V : Plane → Plane} (S : Subdivision K α n m V)

public def boundary := K \ ⋃ i, S.cell i

public def exceptional : Set (Set Plane) :=
  {C | IsPeriodicOrbit V C ∧ ∃ i, (S.tangent i ∩ C).Nonempty}

theorem contains_tangent (hV : ContDiff ℝ 1 V) (i : Fin m) {C : Set Plane}
    (hC : IsPeriodicOrbit V C) (hi : (S.tangent i ∩ C).Nonempty) : S.tangent i ⊆ C := by
  obtain ⟨I, σ, v, he, ho, hc, hd, hv, ht⟩ := S.tangent_type i
  rw [he] at hi ⊢
  exact tangent_arc_subset hV hC ho hc hd hv ht hi

/-- Theorem 12.36(ii). Each tangency piece can account for at most one
exceptional orbit, regardless of the size of the orbit. -/
theorem exceptional_bound (hV : ContDiff ℝ 1 V) : S.exceptional.encard ≤ m := by
  choose i hi using (show ∀ C : S.exceptional, ∃ i, (S.tangent i ∩ C.val).Nonempty from
    fun C => C.property.2)
  have hinj : Function.Injective i := by
    intro C D he
    obtain ⟨x, hx, hxC⟩ := hi C
    have hxD := S.contains_tangent hV (i D) D.property.1 (hi D) (he ▸ hx)
    exact Subtype.ext (C.property.1.eq_of_meet D.property.1 hV.locallyLipschitz ⟨x, hxC, hxD⟩)
  exact (ENat.card_le_card_of_injective hinj).trans_eq (by simp)

theorem hit_subsingleton (hV : ContDiff ℝ 1 V) (i : Fin n) {C : Set Plane}
    (hC : IsPeriodicOrbit V C) : (C ∩ S.hit i).Subsingleton := by
  rcases S.hit_type i with hp | ⟨I, σ, v, he, hI, hd, hv, ht⟩
  · exact fun _ hx _ hy => hp hx.2 hy.2
  · rw [he]
    exact hC.one_crossing_image hV hI hd hv ht

theorem event_bound (hV : ContDiff ℝ 1 V) {C : Set Plane}
    (hC : IsPeriodicOrbit V C) (hnot : C ∉ S.exceptional) :
    (C ∩ S.boundary).encard ≤ n := by
  have h (x : ↥(C ∩ S.boundary)) : ∃ i, x.val ∈ S.hit i := by
    rcases S.cover x.val x.property.2.1 x.property.2.2 with he | hh | ⟨i, hi⟩
    · exact (hC.ne_zero hV x.property.1 he).elim
    · exact hh
    · exact (hnot ⟨hC, i, x.val, hi, x.property.1⟩).elim
  choose i hi using h
  have hinj : Function.Injective i := by
    intro x y he
    exact Subtype.ext (S.hit_subsingleton hV (i y) hC ⟨x.property.1, he ▸ hi x⟩
      ⟨y.property.1, hi y⟩)
  exact (ENat.card_le_card_of_injective hinj).trans_eq (by simp)

theorem event_nonempty {C : Set Plane} (hC : IsPeriodicOrbit V C) (hK : C ⊆ K) :
    (C ∩ S.boundary).Nonempty := by
  obtain ⟨x, hx, h⟩ := stationary hC (axis true)
  exact ⟨x, hx, hK hx, S.vertical x (hK hx) h⟩

end Subdivision

/-- The cyclic order is recorded with a marked first event. A letter
gives the connector axis, followed by the interior passage cell. -/
public abbrev PassageWord (α : Type) (n : ℕ) := Σ k : Fin n, Fin (k.val + 1) → Bool × α

/-- Enumerate a finite set in one half-open fundamental interval,
including the first event once more at the end of the period. -/
private theorem enumerate_events {a T : ℝ} {n : ℕ} {E : Set ℝ}
    (he : E.encard ≤ n) (ha : a ∈ E) (hE : E ⊆ Ico a (a + T)) :
    ∃ k : Fin n, ∃ t : ℕ → ℝ, t 0 = a ∧ t (k.val + 1) = a + T ∧
      StrictMonoOn t (Iic (k.val + 1)) ∧ (∀ u, u ∈ E ↔ ∃ i < k.val + 1, t i = u) := by
  classical
  have hfin := finite_of_encard_le_coe he
  let s := hfin.toFinset
  have hsize : s.card ≤ n := by
    rw [hfin.encard_eq_coe_toFinset_card] at he
    exact_mod_cast he
  have hpos : 0 < s.card := Finset.card_pos.mpr ⟨a, hfin.mem_toFinset.mpr ha⟩
  let k : Fin n := ⟨s.card - 1, by omega⟩
  have hk : s.card = k.val + 1 := by dsimp [k]; omega
  let e := s.orderEmbOfFin hk
  have hem (i) : e i ∈ E := hfin.mem_toFinset.mp (s.orderEmbOfFin_mem hk i)
  have hr : range e = E := (s.range_orderEmbOfFin hk).trans hfin.coe_toFinset
  let t := fun j => if h : j < k.val + 1 then e ⟨j, h⟩ else a + T
  have htm (i : Fin (k.val + 1)) : t i.val = e i := dif_pos i.isLt
  have hlast : t (k.val + 1) = a + T := dif_neg (lt_irrefl _)
  refine ⟨k, t, ?_, hlast, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := hr.symm ▸ ha
    have := e.monotone (Fin.zero_le i)
    rw [hi] at this
    exact (htm 0).trans (le_antisymm this (hE (hem 0)).1)
  · intro i hi j hj hij
    have hi' : i < k.val + 1 := hij.trans_le hj
    rw [show t i = e ⟨i, hi'⟩ from htm ⟨i, hi'⟩]
    rcases lt_or_eq_of_le (show j ≤ k.val + 1 from hj) with hj' | rfl
    · rw [show t j = e ⟨j, hj'⟩ from htm ⟨j, hj'⟩]
      exact e.strictMono hij
    · rw [hlast]
      exact (hE (hem _)).2
  · intro u
    constructor
    · intro hu
      obtain ⟨i, hi⟩ := hr.symm ▸ hu
      exact ⟨i.val, i.isLt, (htm i).trans hi⟩
    · rintro ⟨i, hi, rfl⟩
      rw [show t i = e ⟨i, hi⟩ from htm ⟨i, hi⟩]
      exact hem _

/-- A coordinate with nonvanishing velocity parametrizes the connector
without repetitions. -/
theorem axis_injOn {γ : ℝ → Plane} {V : Plane → Plane} {l : Plane →L[ℝ] ℝ}
    (hγ : ∀ t, HasDerivAt γ (V (γ t)) t) {I : Set ℝ} (hI : I.OrdConnected)
    (hl : ∀ t ∈ I, l (V (γ t)) ≠ 0) : InjOn (l ∘ γ) I := by
  have hd (t) : HasDerivAt (l ∘ γ) (l (V (γ t))) t :=
    l.hasFDerivAt.comp_hasDerivAt t (hγ t)
  have hc : Continuous (l ∘ γ) := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have hlt (x y : ℝ) (hx : x ∈ I) (hy : y ∈ I) (hxy : x < y) :
      (l ∘ γ) x ≠ (l ∘ γ) y := by
    intro he
    obtain ⟨u, hu, hz⟩ := exists_hasDerivAt_eq_zero hxy hc.continuousOn he (fun s _ => hd s)
    exact hl u (hI.out hx hy (Ioo_subset_Icc_self hu)) hz
  intro x hx y hy he
  rcases lt_trichotomy x y with h | h | h
  · exact (hlt x y hx hy h he).elim
  · exact h
  · exact (hlt y x hy hx h he.symm).elim

namespace Subdivision

variable {K : Set Plane} {α : Type} {n m : ℕ} {V : Plane → Plane} (S : Subdivision K α n m V)

/-- A time subdivision of one simple traversal of the orbit. The
connector at each event is a regular graph over its specified axis.
The closed gap up to the next connector lies in the specified cell.
Connectors can be taken arbitrarily short with the same labels. -/
public def Realizes (w : PassageWord α n) (C : Set Plane) : Prop :=
  ∃ (γ : ℝ → Plane) (T : ℝ) (t : ℕ → ℝ) (δ : ℝ),
    (∀ u, HasDerivAt γ (V (γ u)) u) ∧ range γ = C ∧ 0 < T ∧ Function.Periodic γ T ∧
    (∀ a, InjOn γ (Ico a (a + T))) ∧ 0 < δ ∧ t (w.1.val + 1) = t 0 + T ∧
    ∀ ε, 0 < ε → ε ≤ δ →
    ∀ i : Fin (w.1.val + 1), t i.val + ε < t (i.val + 1) - ε ∧
      (∀ u ∈ Icc (t i.val - ε) (t i.val + ε),
        (γ u ∈ S.boundary ↔ u = t i.val) ∧ axis (w.2 i).1 (V (γ u)) ≠ 0) ∧
      γ '' Icc (t i.val + ε) (t (i.val + 1) - ε) ⊆ S.cell (w.2 i).2

private theorem common_cell {A : Set Plane} (hA : IsConnected A)
    (h : A ⊆ ⋃ j, S.cell j) : ∃ i, A ⊆ S.cell i := by
  obtain ⟨x, hx⟩ := hA.nonempty
  obtain ⟨i, hi⟩ := mem_iUnion.mp (h hx)
  let B := ⋃ j : {j // j ≠ i}, S.cell j.val
  have ho : IsOpen B := isOpen_iUnion fun j => S.open_cell j.val
  have hd : Disjoint (S.cell i) B :=
    disjoint_iUnion_right.mpr fun j => S.disjoint _ _ j.property.symm
  have hs : A ⊆ S.cell i ∪ B := by
    intro y hy
    obtain ⟨j, hj⟩ := mem_iUnion.mp (h hy)
    by_cases he : j = i
    · exact Or.inl (he ▸ hj)
    · exact Or.inr (mem_iUnion_of_mem ⟨j, he⟩ hj)
  exact ⟨i, hA.isPreconnected.subset_left_of_subset_union (S.open_cell i) ho hd hs ⟨x, hx, hi⟩⟩

private theorem connector_near (hV : ContDiff ℝ 1 V) {γ : ℝ → Plane}
    (hγ : ∀ t, HasDerivAt γ (V (γ t)) t)
    {C : Set Plane} (hC : IsPeriodicOrbit V C) (heq : range γ = C)
    (hfin : (C ∩ S.boundary).Finite) (a : ℝ) (ha : γ a ∈ S.boundary) :
    ∃ b : Bool, ∃ r > (0:ℝ), ∀ u ∈ Metric.ball a r,
      (γ u ∈ S.boundary ↔ u = a) ∧ axis b (V (γ u)) ≠ 0 := by
  have hmem (u : ℝ) : γ u ∈ C := heq ▸ mem_range_self u
  obtain ⟨b, hb⟩ : ∃ b, axis b (V (γ a)) ≠ 0 := by
    by_cases h : (V (γ a)).1 = 0
    · exact ⟨false, fun h' => hC.ne_zero hV (hmem a) (Prod.ext h h')⟩
    · exact ⟨true, h⟩
  have hn : ∀ᶠ u in 𝓝 a, axis b (V (γ u)) ≠ 0 :=
    ((axis b).continuous.continuousAt.comp
      (hV.continuous.continuousAt.comp (hγ a).continuousAt)).eventually_ne hb
  let B := (C ∩ S.boundary) \ {γ a}
  have hB : IsClosed B := hfin.sdiff.isClosed
  have havoid : ∀ᶠ u in 𝓝 a, γ u ∉ B :=
    (hγ a).continuousAt (hB.isOpen_compl.mem_nhds (by simp [B]))
  obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.mp (hn.and havoid)
  have hi : InjOn (axis b ∘ γ) (Metric.ball a r) :=
    axis_injOn hγ (convex_ball _ _).ordConnected (fun _ hu => (hs hu).1)
  refine ⟨b, r, hr, fun u hu => ⟨⟨fun hv => ?_, fun he => he ▸ ha⟩, (hs hu).1⟩⟩
  have he : γ u = γ a := by
    by_contra h
    exact (hs hu).2 ⟨⟨hmem u, hv⟩, h⟩
  exact hi hu (Metric.mem_ball_self hr) (congrArg (axis b) he)

/-- Theorem 12.36(iii). Cutting at the boundary gives a cyclic
subdivision with at most `n` connectors and as many interior passages. -/
theorem exists_word (hV : ContDiff ℝ 1 V) {C : Set Plane}
    (hC : IsPeriodicOrbit V C) (hK : C ⊆ K) (hnot : C ∉ S.exceptional) :
    ∃ w, S.Realizes w C := by
  classical
  have hb := S.event_bound hV hC hnot
  have hfin := finite_of_encard_le_coe hb
  obtain ⟨γ, hγ, hp, hn, heq⟩ := show IsPeriodicOrbit V C from hC
  have hmem (u : ℝ) : γ u ∈ C := heq ▸ mem_range_self u
  have hc : Continuous γ := continuous_iff_continuousAt.mpr fun u => (hγ u).continuousAt
  obtain ⟨T, hT, he⟩ := periods_eq_zmultiples hc hn hp
  have hper : Function.Periodic γ T :=
    show T ∈ periods γ from he.symm ▸ AddSubgroup.mem_zmultiples T
  have hinj := solution_injOn_period hV.locallyLipschitz hγ hT he
  obtain ⟨x, hx, hxb⟩ := S.event_nonempty hC hK
  obtain ⟨a, ha⟩ := heq.symm ▸ hx
  let E := Ico a (a + T) ∩ γ ⁻¹' S.boundary
  have hE : E.encard ≤ n := by
    rw [← ((hinj a).mono (show E ⊆ _ from inter_subset_left)).encard_image]
    exact (encard_mono (show γ '' E ⊆ C ∩ S.boundary from
      image_subset_iff.mpr fun _ hu => ⟨hmem _, hu.2⟩)).trans hb
  have haE : a ∈ E := ⟨⟨le_rfl, lt_add_of_pos_right _ hT⟩, show γ a ∈ _ from ha.symm ▸ hxb⟩
  obtain ⟨k, t, ht0, htT, ht, hm⟩ := enumerate_events hE haE inter_subset_left
  have htime (i : Fin (k.val + 1)) : t i.val ∈ E := (hm _).mpr ⟨i.val, i.isLt, rfl⟩
  have hlt (i : Fin (k.val + 1)) : t i.val < t (i.val + 1) :=
    ht i.isLt.le i.isLt (Nat.lt_succ_self _)
  choose b r hr hnear using (show ∀ i : Fin (k.val + 1), ∃ b : Bool, ∃ r > (0:ℝ),
    ∀ u ∈ Metric.ball (t i.val) r,
      (γ u ∈ S.boundary ↔ u = t i.val) ∧ axis b (V (γ u)) ≠ 0 from
    fun i => S.connector_near hV hγ hC heq hfin _ (htime i).2)
  have hcell (i : Fin (k.val + 1)) : ∃ j, γ '' Ioo (t i.val) (t (i.val + 1)) ⊆ S.cell j := by
    refine S.common_cell ((isConnected_Ioo (hlt i)).image _ hc.continuousOn) ?_
    rintro _ ⟨u, hu, rfl⟩
    by_contra h
    have hend : t (i.val + 1) ≤ a + T := by
      rw [← htT]
      exact ht.monotoneOn i.isLt (mem_Iic.mpr le_rfl) i.isLt
    have huE : u ∈ E := ⟨⟨(htime i).1.1.trans hu.1.le, hu.2.trans_le hend⟩,
      hK (hmem u), h⟩
    obtain ⟨j, hj, hju⟩ := (hm _).mp huE
    rw [← hju] at hu
    rcases le_or_gt j i.val with hji | hij
    · exact hu.1.not_ge (ht.monotoneOn hj.le i.isLt.le hji)
    · exact hu.2.not_ge (ht.monotoneOn i.isLt hj.le hij)
  choose c hc' using hcell
  have hsmall : ∀ᶠ δ in 𝓝 (0:ℝ), ∀ i : Fin (k.val + 1),
      δ < r i ∧ δ < (t (i.val + 1) - t i.val) / 2 :=
    eventually_all.mpr fun i =>
      (eventually_lt_nhds (hr i)).and (eventually_lt_nhds (half_pos (sub_pos.mpr (hlt i))))
  obtain ⟨δ, hδ, hsmall⟩ := ((show ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ from self_mem_nhdsWithin).and
    (hsmall.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨⟨k, fun i => (b i, c i)⟩, γ, T, t, δ, hγ, heq, hT, hper, hinj, hδ, ?_, ?_⟩
  · rw [ht0, htT]
  · intro ε hε hεδ i
    have hr' := hεδ.trans_lt (hsmall i).1
    have hgap := hεδ.trans_lt (hsmall i).2
    refine ⟨by linarith, fun u hu => hnear i u ?_, ?_⟩
    · rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hu.1, hu.2]
    · refine (image_mono ?_).trans (hc' i)
      intro u hu
      exact ⟨by linarith [hu.1], by linarith [hu.2]⟩

/-- Theorem 12.36(ii)–(iv), for the supplied boundary pieces. With a
finite cell index type, the passage words form a finite type as well. -/
theorem passage_words (hV : ContDiff ℝ 1 V) :
    {C | IsPeriodicOrbit V C ∧ C ⊆ K ∧ ¬ ∃ w, S.Realizes w C}.encard ≤ m := by
  refine (encard_mono ?_).trans (S.exceptional_bound hV)
  rintro C ⟨hC, hK, h⟩
  by_contra hnot
  exact h (S.exists_word hV hC hK hnot)

end Subdivision

end

end Hilbert16.Geometry
end -- module Hilbert16.Geometry

section -- module Hilbert16.Connectors.Frame



/-! The four orientation labels for regular connectors. -/

open Dulac

namespace Hilbert16.Connector

noncomputable section

variable {d : ℕ}

public abbrev Label := Bool × Bool

public def frame (l : Label) : Plane →L[ℝ] Plane :=
  (if l.2 then Geometry.axis l.1 else -Geometry.axis l.1).prod (Geometry.axis (!l.1))

theorem frame_bijective (l : Label) : Function.Bijective (frame l) := by
  rcases l with ⟨a,b⟩
  cases a <;> cases b <;> constructor
  all_goals first
    | (rintro ⟨x,y⟩ ⟨u,v⟩ e; simp_all [frame,Geometry.axis])
    | (rintro ⟨u,v⟩
       first
       | exact ⟨(u,v),rfl⟩
       | exact ⟨(v,u),rfl⟩
       | (refine ⟨(-u,v),?_⟩; solve | simp [frame,Geometry.axis])
       | exact ⟨(v,-u),by simp [frame,Geometry.axis]⟩)

public def flip (p : Coeff d) : Coeff d := fun i => (-1)^i.1.val * p i

theorem val_flip (p : Coeff d) (x y : ℝ) : val (flip p) (-x,y) = val p (x,y) := by
  unfold val flip
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : (-1:ℝ)^i.1.val * (-x)^i.1.val = x^i.1.val := by rw [← mul_pow]; simp
  change (-1:ℝ)^_ * p i * (-x)^_ * _ = _
  rw [mul_comm _ (p i),mul_assoc (p i),he]

public def swap (p : Coeff d) : Coeff d := fun i => p i.swap

theorem val_swap (p : Coeff d) (x y : ℝ) : val (swap p) (y,x) = val p (x,y) := by
  have h := Equiv.sum_comp (Equiv.prodComm (Fin (d+1)) (Fin (d+1)))
    (fun i => p i * x^i.1.val * y^i.2.val)
  exact (Finset.sum_congr rfl (fun i _ => by
    change p i.swap * y^i.1.val * x^i.2.val = p i.swap * x^i.2.val * y^i.1.val
    ring)).trans h

public def orient (l : Label) (p : Data d) : Data d :=
  let q := if l.1 then p else (swap p.2,swap p.1)
  if l.2 then q else ((-1:ℝ) • flip q.1,flip q.2)

theorem orient_field (l : Label) (p : Data d) (z : Plane) :
    system (orient l p) (frame l z) = frame l (system p z) := by
  rcases z with ⟨x,y⟩
  rcases l with ⟨a,b⟩
  cases a <;> cases b <;> simp [orient,frame,Geometry.axis,system,val_scale,val_flip,val_swap,
    -neg_smul,-one_smul]

theorem orient_positive {p : Data d} {z : Plane} {i : Bool}
    (h : Geometry.axis i (system p z) ≠ 0) :
    ∃ b : Bool, 0 < val (orient (i,b) p).1 (frame (i,b) z) := by
  have he (b : Bool) : val (orient (i,b) p).1 (frame (i,b) z) =
      (if b then Geometry.axis i else - Geometry.axis i) (system p z) :=
    congrArg Prod.fst (orient_field (i,b) p z)
  rcases lt_or_gt_of_ne h with h|h
  · exact ⟨false,by rw [he]; exact neg_pos.mpr h⟩
  exact ⟨true,by rw [he]; exact h⟩

theorem polynomial_system {P Q : Poly} (hp : P.totalDegree ≤ d) (hq : Q.totalDegree ≤ d) :
    ∃ p : Data d, system p = field P Q := by
  obtain ⟨u,hu⟩ := represent hp
  obtain ⟨v,hv⟩ := represent hq
  exact ⟨(u,v),funext fun _ => Prod.ext (hu _) (hv _)⟩

end
end Hilbert16.Connector
end -- module Hilbert16.Connectors.Frame

section -- module Hilbert16.Connectors.Passage



/-!
# The connector trace of a physical trajectory

Compare the physical ordinate with the normalized solution
at the varying abscissa. Both solve the same auxiliary
equation along the given trajectory. No inverse function for
the abscissa or uniform positive lower bound on speed is needed.
-/

namespace Hilbert16.Connector

open Dulac Filter Set
open scoped Topology

noncomputable section

variable {d : ℕ}

theorem analytic_val_at (p : Coeff d) (x : Plane) : AnalyticAt ℝ (val p) x :=
  (analytic_val _).comp (analyticAt_const.prod analyticAt_id)

theorem analytic_system (p : Data d) (x : Plane) : AnalyticAt ℝ (system p) x :=
  (analytic_val_at p.1 _).prod (analytic_val_at p.2 _)

public def size (q e : Plane) := Real.sqrt (e.1 - q.1)

public def admissible (A : Transfer d) (p : Data d) (q e : Plane) : Prop :=
  0 < val p.1 q ∧ q.1 < e.1 ∧ ‖normalize p q (size q e)‖ < A.radius / 2

public def prediction (A : Transfer d) (p : Data d) (q : Plane) (r s : ℝ) :=
  q.2 + r * A.z ((normalize p q r,0),s)

public def residual (A : Transfer d) (p : Data d) (q e : Plane) :=
  prediction A p q (size q e) 1 - e.2

theorem valid_input (A : Transfer d) (p : Data d) {q e : Plane} (h : admissible A p q e) :
    ‖((normalize p q (size q e),0) : Data d × ℝ)‖ < A.radius := by
  rw [Prod.norm_def]
  exact max_lt (h.2.2.trans (half_lt_self A.pos)) (by simpa using A.pos)

theorem mono {p : Data d} {a b : ℝ} {γ : ℝ → Plane}
    (hd : ∀ t ∈ Icc a b, HasDerivAt γ (system p (γ t)) t)
    (hp : ∀ t ∈ Icc a b, 0 < val p.1 (γ t)) :
    StrictMonoOn (fun t => (γ t).1) (Icc a b) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun t ht => (hd t ht).continuousAt.fst.continuousWithinAt)
  intro t ht
  have h := (hd t (interior_subset ht)).hasFDerivAt.fst.hasDerivAt.deriv
  rw [h]
  simpa [system] using hp _ (interior_subset ht)

theorem trace (A : Transfer d) {p : Data d} {a b : ℝ} {γ : ℝ → Plane} (hab : a < b)
    (hd : ∀ t ∈ Icc a b, HasDerivAt γ (system p (γ t)) t)
    (hp : ∀ t ∈ Icc a b, 0 < val p.1 (γ t))
    (h : admissible A p (γ a) (γ b)) :
    ∀ t ∈ Icc a b, (γ t).2 = prediction A p (γ a) (size (γ a) (γ b))
      (((γ t).1 - (γ a).1) / (size (γ a) (γ b))^2) := by
  let q := γ a
  let r := size q (γ b)
  have hr : 0 < r := Real.sqrt_pos.mpr (sub_pos.mpr h.2.1)
  have hr' : r^2 = (γ b).1-q.1 := Real.sq_sqrt (sub_nonneg.mpr h.2.1.le)
  have hn := h.1.ne'
  let c : Data d × ℝ := (normalize p q r,0)
  have hc : ‖c‖ < A.radius := valid_input A p h
  let s := fun t => ((γ t).1-q.1)/r^2
  let y := fun t => q.2+r*A.z (c,s t)
  have hmono := (mono hd hp).monotoneOn
  have hs (t) (ht : t ∈ Icc a b) : s t ∈ Icc 0 1 := by
    have h₁ := hmono (left_mem_Icc.mpr hab.le) ht ht.1
    have h₂ := hmono ht (right_mem_Icc.mpr hab.le) ht.2
    refine ⟨div_nonneg (sub_nonneg.mpr h₁) (sq_nonneg r),(div_le_one (sq_pos_of_pos hr)).mpr ?_⟩
    rw [hr']
    exact sub_le_sub_right h₂ _
  have he (t) : chart q r (s t,A.z (c,s t)) = ((γ t).1,y t) := by
    refine Prod.ext ?_ rfl
    change q.1 + r^2 * (((γ t).1-q.1)/r^2) = (γ t).1
    rw [mul_div_cancel₀ _ (pow_ne_zero 2 hr.ne')]
    abel
  have hh (t) (ht : t ∈ Icc a b) : val p.1 ((γ t).1,y t) ≠ 0 := by
    have hD := (A.regular c hc _ (hs t ht))
    change 1/2 < den (normalize p q r) _ at hD
    rw [den_normalize,he] at hD
    intro hz
    rw [hz,zero_div] at hD
    norm_num at hD
  let X := fun w : Plane × ℝ => (system p w.1,
    val p.1 w.1 * val p.2 (w.1.1,w.2) / val p.1 (w.1.1,w.2))
  let F := fun v : ℝ × (Plane × ℝ) => X v.2
  have hX (w : Plane × ℝ) (hv : val p.1 (w.1.1,w.2) ≠ 0) : AnalyticAt ℝ F (0,w) := by
    have hu : AnalyticAt ℝ (fun v : Plane × ℝ => (v.1.1,v.2)) w :=
      (analyticAt_fst.comp analyticAt_fst).prod analyticAt_snd
    have h' : AnalyticAt ℝ X w := ((analytic_system p _).comp analyticAt_fst).prod
      ((((analytic_val_at p.1 _).comp analyticAt_fst).mul
        ((analytic_val_at p.2 _).comp hu)).div ((analytic_val_at p.1 _).comp hu) hv)
    exact h'.comp_of_eq analyticAt_snd rfl
  have h₁ : ∀ t ∈ Icc a b, GermFlow.Solution F 0 (fun t => (γ t,(γ t).2)) t := by
    intro t ht
    have hv := (hp t ht).ne'
    refine ⟨(hd _ ht).prodMk ?_,hX _ hv⟩
    have hv' := (hd _ ht).hasFDerivAt.snd.hasDerivAt
    refine hv'.congr_deriv ?_
    simp [system,hv]
  have h₂ : ∀ t ∈ Icc a b, GermFlow.Solution F 0 (fun t => (γ t,y t)) t := by
    intro t ht
    refine ⟨(hd _ ht).prodMk ?_,hX _ (hh _ ht)⟩
    have hu : HasDerivAt s (val p.1 (γ t) / r^2) t := by
      refine (((hd _ ht).hasFDerivAt.fst.hasDerivAt.sub_const q.1).div_const _).congr_deriv ?_
      simp [system]
    have hv := (A.ode c hc _ (hs t ht)).comp t hu
    refine ((hv.const_mul r).const_add q.2).congr_deriv ?_
    change r * (num (normalize p q r) (s t,A.z (c,s t)) / den (normalize p q r) (s t,A.z (c,s t)) *
      (val p.1 (γ t) / r^2)) = val p.1 (γ t) * val p.2 ((γ t).1,y t) / val p.1 ((γ t).1,y t)
    rw [num_normalize,den_normalize,he]
    have hn' : val p.1 q ≠ 0 := hn
    field_simp [hh t ht]
  have hinit : (γ a,(γ a).2) = (γ a,y a) := by
    simp [y,s,q,A.initial _ hc,c]
  exact fun _ ht => congrArg Prod.snd (GermFlow.Solution.unique h₁ h₂ hinit ht)

theorem exact_match (A : Transfer d) {p : Data d} {a b : ℝ} {γ : ℝ → Plane} (hab : a < b)
    (hd : ∀ t ∈ Icc a b, HasDerivAt γ (system p (γ t)) t)
    (hp : ∀ t ∈ Icc a b, 0 < val p.1 (γ t))
    (h : admissible A p (γ a) (γ b)) : residual A p (γ a) (γ b) = 0 := by
  have ht := trace A hab hd hp h b (right_mem_Icc.mpr hab.le)
  have he : (size (γ a) (γ b))^2 = (γ b).1-(γ a).1 :=
    Real.sq_sqrt (sub_nonneg.mpr h.2.1.le)
  rw [he,div_self (sub_pos.mpr h.2.1).ne'] at ht
  exact sub_eq_zero.mpr ht.symm

end
end Hilbert16.Connector
end -- module Hilbert16.Connectors.Passage

section -- module Hilbert16.Connectors.Short



/-! # Arbitrarily short connectors with fixed orientation and fixed transfer -/

namespace Hilbert16.Connector

open Dulac Set Filter Function
open scoped Topology

noncomputable section

variable {d : ℕ}

theorem small_near (A : Transfer d) (p : Data d) {q : Plane} (h : 0 < val p.1 q) :
    ∀ᶠ y in 𝓝 (q,q), ‖normalize p y.1 (size y.1 y.2)‖ < A.radius / 2 := by
  let f := fun y : Plane × Plane => (p,y.1,size y.1 y.2)
  have hf : ContinuousAt f (q,q) := by unfold f size; fun_prop
  have he : f (q,q) = (p,q,0) := by simp [f,size]
  let N := fun x : Data d × Plane × ℝ => normalize x.1 x.2.1 x.2.2
  have hc : ContinuousAt N (p,q,0) := (analytic_normalize _ h.ne').continuousAt
  have hn : N (f (q,q)) = 0 := by rw [he]; exact normalize_zero p h.ne'
  exact (hc.comp_of_eq hf he).norm.eventually_lt continuousAt_const (by simpa [hn] using half_pos A.pos)

/-- Normalized physical data and the exact transfer equation. -/
public def Match (A : Transfer d) (p : Data d) (l : Label) (q e : Plane) : Prop :=
  admissible A (orient l p) (frame l q) (frame l e) ∧
    residual A (orient l p) (frame l q) (frame l e) = 0

theorem short (A : Transfer d) {p : Data d} {γ : ℝ → Plane}
    (hγ : ∀ s, HasDerivAt γ (system p (γ s)) s) {i : Bool} {t : ℝ}
    (h : Geometry.axis i (system p (γ t)) ≠ 0) :
    ∃ b : Bool, ∃ δ > (0:ℝ), ∀ u v, t-δ < u → u < v → v < t+δ →
      Match A p (i,b) (γ u) (γ v) ∧
        ∀ s ∈ Icc u v, 0 < val (orient (i,b) p).1 (frame (i,b) (γ s)) := by
  obtain ⟨b,hb⟩ := orient_positive h
  let l := (i,b)
  let P := orient l p
  let g := frame l ∘ γ
  have hg (s) : HasDerivAt g (system P (g s)) s := by
    rw [show system P (g s) = frame l (system p (γ s)) from orient_field ..]
    exact (frame l).hasFDerivAt.comp_hasDerivAt s (hγ s)
  have hp : ∀ᶠ s in 𝓝 t, 0 < val P.1 (g s) :=
    continuousAt_const.eventually_lt ((analytic_val_at _ _).continuousAt.comp (hg t).continuousAt) hb
  have hc := (hg t).continuousAt
  have hh : Tendsto (fun w : ℝ × ℝ => (g w.1,g w.2)) (𝓝 (t,t)) (𝓝 (g t,g t)) :=
    ((hc.comp_of_eq continuousAt_fst rfl).prodMk (hc.comp_of_eq continuousAt_snd rfl)).tendsto
  obtain ⟨B,hB,C,hC,he⟩ := mem_nhds_prod_iff.mp (hh.eventually (small_near A P hb))
  obtain ⟨δ,hδ,hm⟩ := Metric.eventually_nhds_iff.mp (hp.and (inter_mem hB hC))
  refine ⟨b,δ,hδ,fun u v hu huv hv => ?_⟩
  have hs {s} (h : s ∈ Icc u v) := hm (show dist s t < δ by
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith [h.1,h.2])
  have hv' : ∀ s ∈ Icc u v, 0 < val P.1 (g s) := fun _ h => (hs h).1
  have he₀ := left_mem_Icc.mpr huv.le
  have he₁ := right_mem_Icc.mpr huv.le
  have ha : admissible A P (g u) (g v) :=
    ⟨hv' _ he₀,mono (fun s _ => hg s) hv' he₀ he₁ huv,he (a := (u,v)) ⟨(hs he₀).2.1,(hs he₁).2.2⟩⟩
  exact ⟨⟨ha,exact_match A huv (fun s _ => hg s) hv' ha⟩,hv'⟩

/-- A single connector transfer for each degree suffices at every
regular event of every real polynomial system, without a
coefficient norm or a lower bound on velocity. -/
theorem polynomial_connectors (d : ℕ) :
    ∃ A : Transfer d, ∀ P Q : Poly, P.totalDegree ≤ d → Q.totalDegree ≤ d →
      ∃ p : Data d, system p = field P Q ∧
        ∀ (γ : ℝ → Plane), (∀ s, HasDerivAt γ (field P Q (γ s)) s) →
        ∀ t, field P Q (γ t) ≠ 0 → ∃ l : Label, ∃ δ > (0:ℝ),
          ∀ u v, t-δ < u → u < v → v < t+δ → Match A p l (γ u) (γ v) ∧
            ∀ s ∈ Icc u v, 0 < val (orient l p).1 (frame l (γ s)) := by
  obtain ⟨A⟩ := transfer d
  refine ⟨A,fun P Q hp hq => ?_⟩
  obtain ⟨p,he⟩ := polynomial_system hp hq
  refine ⟨p,he,?_⟩
  rw [← he]
  intro γ hγ t ht
  obtain ⟨i,hi⟩ : ∃ i, Geometry.axis i (system p (γ t)) ≠ 0 := by
    by_cases h : (system p (γ t)).1 = 0
    · exact ⟨false,fun he' => ht (Prod.ext h he')⟩
    exact ⟨true,h⟩
  obtain ⟨b,h⟩ := short A hγ hi
  exact ⟨(i,b),h⟩

end
end Hilbert16.Connector
end -- module Hilbert16.Connectors.Short

section -- module Hilbert16.Connectors



/-!
# Analytic residual and transverse derivative for rule L

The output ordinate does not enter the normalization. The entire
transfer residual therefore has derivative minus one in that
direction, including off the matching locus.
-/

namespace Hilbert16.Connector

open Dulac Set Filter Function
open scoped Topology

noncomputable section

variable {d : ℕ} (A : Transfer d)

theorem analytic_size {x : Plane × Plane} (h : x.1.1 < x.2.1) :
    AnalyticAt ℝ (fun y : Plane × Plane => size y.1 y.2) x :=
  (Real.contDiffAt_sqrt (sub_pos.mpr h).ne').analyticAt.comp_of_eq
    ((analyticAt_fst.comp analyticAt_snd).sub (analyticAt_fst.comp analyticAt_fst)) rfl

theorem analytic_data {x : Data d × Plane × Plane} (ha : 0 < val x.1.1 x.2.1)
    (hb : x.2.1.1 < x.2.2.1) :
    AnalyticAt ℝ (fun y : Data d × Plane × Plane => normalize y.1 y.2.1 (size y.2.1 y.2.2)) x := by
  let c := fun y : Data d × Plane × Plane => (y.1,y.2.1,size y.2.1 y.2.2)
  have hc : AnalyticAt ℝ c x := analyticAt_fst.prod
    ((analyticAt_fst.comp analyticAt_snd).prod ((analytic_size (x := x.2) hb).comp analyticAt_snd))
  exact (analytic_normalize (c x) ha.ne').comp hc

theorem analytic_residual {x : Data d × Plane × Plane} (h : admissible A x.1 x.2.1 x.2.2) :
    AnalyticAt ℝ (fun y : Data d × Plane × Plane => residual A y.1 y.2.1 y.2.2) x := by
  have hr := (analytic_size h.2.1).comp (analyticAt_snd (p := x) (𝕜 := ℝ))
  have hc := analytic_data h.1 h.2.1
  have hz := A.analytic _ (valid_input A _ h) 1 (right_mem_Icc.mpr zero_le_one)
  have ht : AnalyticAt ℝ (fun y : Data d × Plane × Plane =>
      A.z ((normalize y.1 y.2.1 (size y.2.1 y.2.2),0),1)) x :=
    hz.comp_of_eq ((hc.prod analyticAt_const).prod analyticAt_const) rfl
  exact (((analyticAt_snd.comp (analyticAt_fst.comp analyticAt_snd)).add (hr.mul ht)).sub
    (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_snd)))

theorem residual_derivative (p : Data d) {q e : Plane} (h : admissible A p q e) :
    fderiv ℝ (fun y : Plane × Plane => residual A p y.1 y.2) (q,e) (0,(0,1)) = -1 := by
  let f := fun y : Plane × Plane => residual A p y.1 y.2
  have ha : AnalyticAt ℝ f (q,e) := (analytic_residual A (x := (p,q,e)) h).comp_of_eq
    (analyticAt_const.prod analyticAt_id) rfl
  let c := fun t : ℝ => (q,(e.1,t))
  have hc : HasDerivAt c (0,(0,1)) e.2 :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' _))
  have hd := ha.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq e.2 hc rfl
  exact hd.unique ((hasDerivAt_id' e.2).const_sub (prediction A p q (size q e) 1))

theorem residual_regular (p : Data d) {q e : Plane} (h : admissible A p q e) :
    fderiv ℝ (fun y : Plane × Plane => residual A p y.1 y.2) (q,e) ≠ 0 := by
  intro he
  have hh := residual_derivative A p h
  rw [he] at hh
  simp at hh

theorem near_admissible {x : Data d × Plane × Plane} (h : admissible A x.1 x.2.1 x.2.2) :
    ∀ᶠ y in 𝓝 x, admissible A y.1 y.2.1 y.2.2 := by
  have ha : AnalyticAt ℝ (fun y : Data d × Plane × Plane => val y.1.1 y.2.1) x :=
    (analytic_val _).comp ((analyticAt_fst.comp analyticAt_fst).prod (analyticAt_fst.comp analyticAt_snd))
  exact (continuousAt_const.eventually_lt ha.continuousAt h.1).and
    ((continuousAt_snd.fst.fst.eventually_lt continuousAt_snd.snd.fst h.2.1).and
      ((analytic_data h.1 h.2.1).continuousAt.norm.eventually_lt continuousAt_const h.2.2))

end
end Hilbert16.Connector
end -- module Hilbert16.Connectors

section -- module Hilbert16.Assembly.Connector



/-!
# The connector datum for the cyclic system

Each coefficient of the normalized equation and the positive
radius are independent auxiliary coordinates, with equations
fixing their values. Strict inequalities keep all evaluations
in the smaller real analytic box.
-/

namespace Hilbert16.Assembly

open Dulac Set Filter Function Connector
open scoped Topology

noncomputable section

variable {d : ℕ} (A : Transfer d)

public def side (b : Bool) : Data d →L[ℝ] Coeff d :=
  if b then ContinuousLinearMap.fst ℝ _ _ else ContinuousLinearMap.snd ℝ _ _

public def proj (i : Bool × Mon d) : Data d →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i.2).comp (side i.1)

public def coeffBox : Domain (Data d) :=
  Domain.all fun i : Bool × Mon d =>
    Domain.whole.restrict (fun c => (A.radius/2)^2 - (proj i c)^2)
      (fun x _ => analyticAt_const.sub (((proj i).analyticAt x).fun_pow _))

theorem mem_coeffBox (c : Data d) : c ∈ (coeffBox A).U ↔ ‖c‖ < A.radius/2 := by
  have hp := half_pos A.pos
  have h (y : ℝ) : 0 < (A.radius/2)^2-y^2 ↔ ‖y‖ < A.radius/2 := by
    rw [sub_pos,Real.norm_eq_abs,← sq_abs y,sq_lt_sq₀ (abs_nonneg _) hp.le]
  rw [coeffBox,Domain.mem_all,Prod.norm_def,max_lt_iff,pi_norm_lt_iff hp,pi_norm_lt_iff hp]
  constructor
  · intro H
    exact ⟨fun i => (h _).mp (H (true,i)).2,fun i => (h _).mp (H (false,i)).2⟩
  rintro ⟨h₁,h₂⟩ ⟨b,i⟩
  refine ⟨mem_univ _,(h _).mpr ?_⟩
  cases b
  · exact h₂ i
  exact h₁ i

public abbrev Aux (d : ℕ) (Z : Type) := Data d × ℝ × Z

variable {P Z : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  (pr : P →L[ℝ] Data d) (l : Label)

public def ends : Ends →L[ℝ] Ends :=
  ((frame l).comp (ContinuousLinearMap.fst ℝ _ _)).prod
    ((frame l).comp (ContinuousLinearMap.snd ℝ _ _))

theorem onto_ends : Surjective (ends l) := by
  rintro ⟨u,v⟩
  obtain ⟨a,ha⟩ := (frame_bijective l).2 u
  obtain ⟨b,hb⟩ := (frame_bijective l).2 v
  exact ⟨(a,b),Prod.ext ha hb⟩

public abbrev CArgs (P Z : Type) (d : ℕ) := P × Ends × Aux d Z

public def params : CArgs P Z d →L[ℝ] Data d × Ends :=
  (pr.comp (ContinuousLinearMap.fst ℝ _ _)).prod
    ((ends l).comp ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))

public def auxValue (v : Data d × Ends) : Aux d Z :=
  (normalize v.1 v.2.1 (size v.2.1 v.2.2),size v.2.1 v.2.2,0)

public def connectorDom : Domain (CArgs P Z d) :=
  let k := params (Z := Z) pr l
  let D := (coeffBox A).pull (fun v : CArgs P Z d => v.2.2.1)
    (fun _ => analyticAt_fst.comp (analyticAt_snd.comp analyticAt_snd))
  let D := D.restrict (fun v => val (k v).1.1 (k v).2.1) (fun x _ =>
    (analytic_val _).comp (((analyticAt_fst.comp analyticAt_fst).prod
      (analyticAt_fst.comp analyticAt_snd)).comp (k.analyticAt x)))
  D.restrict (fun v => (k v).2.2.1 - (k v).2.1.1) (fun x _ =>
    (((analyticAt_fst.comp (analyticAt_snd.comp analyticAt_snd)).sub
      (analyticAt_fst.comp (analyticAt_fst.comp analyticAt_snd))).comp (k.analyticAt x)))

theorem mem_connectorDom (v : CArgs P Z d) : v ∈ (connectorDom A pr l).U ↔
    ‖v.2.2.1‖ < A.radius/2 ∧ 0 < val (pr v.1).1 (frame l v.2.1.1) ∧
      (frame l v.2.1.1).1 < (frame l v.2.1.2).1 := by
  change (v.2.2.1 ∈ (coeffBox A).U ∧ 0 < val (pr v.1).1 (frame l v.2.1.1)) ∧
    0 < (frame l v.2.1.2).1 - (frame l v.2.1.1).1 ↔ _
  rw [mem_coeffBox,and_assoc,sub_pos]

public def connectorEqn (v : CArgs P Z d) : Aux d Z × ℝ :=
  let e := params pr l v
  let z := v.2.2
  (z - auxValue e,e.2.1.2 + z.2.1 * A.z ((z.1,0),1) - e.2.2.2)

theorem analytic_connectorEqn :
    AnalyticOnNhd ℝ (connectorEqn (Z := Z) A pr l) (connectorDom A pr l).U := by
  intro x hx
  obtain ⟨hb,hv,hw⟩ := (mem_connectorDom A pr l x).mp hx
  let k := params (Z := Z) pr l
  have hg : AnalyticAt ℝ (auxValue (Z := Z)) (k x) :=
    (analytic_data (x := k x) hv hw).prod (((analytic_size (x := (k x).2) hw).comp analyticAt_snd).prod
      analyticAt_const)
  have h : ‖((x.2.2.1,0):Data d × ℝ)‖ < A.radius := by
    rw [Prod.norm_def]
    exact max_lt (hb.trans (half_lt_self A.pos)) (by simpa using A.pos)
  have ht := A.analytic _ h 1 (right_mem_Icc.mpr zero_le_one)
  have he := analyticAt_snd.comp (k.analyticAt x)
  have hz : AnalyticAt ℝ (fun v : CArgs P Z d => v.2.2) x := analyticAt_snd.comp analyticAt_snd
  have hT : AnalyticAt ℝ (fun v : CArgs P Z d => A.z ((v.2.2.1,0),1)) x :=
    ht.comp_of_eq (((analyticAt_fst.comp hz).prod analyticAt_const).prod analyticAt_const) rfl
  exact (hz.sub (hg.comp (k.analyticAt x))).prod
    (((analyticAt_snd.comp (analyticAt_fst.comp he)).add
      ((analyticAt_fst.comp (analyticAt_snd.comp hz)).mul hT)).sub (analyticAt_snd.comp (analyticAt_snd.comp he)))

public def connector : Rule P (Aux d Z) :=
  ⟨connectorDom A pr l,connectorEqn A pr l,analytic_connectorEqn A pr l⟩

public def forward (l : Label) (p : Data d) : Set Plane :=
  {z | 0 < val p.1 (frame l z)}

theorem open_forward (l : Label) (p : Data d) : IsOpen (forward l p) :=
  isOpen_lt continuous_const (continuous_iff_continuousAt.mpr
    fun _ => (analytic_val_at _ _).continuousAt.comp ((frame l).continuous.continuousAt))

theorem match_of_runs {p : Data d} {V : Plane → Plane} {q e : Plane}
    (hV : ∀ t, Connector.system p (frame l t) = frame l (V t))
    (ha : admissible A p (frame l q) (frame l e)) (h : Surface.Runs V (forward l p) q e) :
    residual A p (frame l q) (frame l e) = 0 := by
  obtain ⟨T,γ,hT,rfl,rfl,hd⟩ := h
  apply exact_match (γ := frame l ∘ γ) A hT _ (fun t ht => (hd t ht).2) ha
  intro t ht
  change HasDerivAt _ (Connector.system p (frame l (γ t))) t
  rw [hV]
  exact (frame l).hasFDerivAt.comp_hasDerivAt t (hd t ht).1

theorem physical_connector (p : P) {V : Plane → Plane} (q e : Plane)
    (hV : ∀ t, Connector.system (pr p) (frame l t) = frame l (V t))
    (ha : admissible A (pr p) (frame l q) (frame l e))
    (h : Surface.Runs V (forward l (pr p)) q e) :
    ∃ u : Aux d Z, Nonempty (Physical (connector A pr l) p V (q,e) u) := by
  let u : Aux d Z := auxValue (pr p,ends l (q,e))
  let U := forward l (pr p)
  let R := fun x : Ends => residual A (pr p) x.1 x.2
  have hR : AnalyticAt ℝ R (ends l (q,e)) := (analytic_residual A (x := (pr p,frame l q,frame l e)) ha
    ).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  have hreg : fderiv ℝ (R ∘ ends l) (q,e) ≠ 0 := by
    intro he
    rw [(hR.differentiableAt.hasFDerivAt.comp _ (ends l).hasFDerivAt).fderiv] at he
    apply residual_regular A (pr p) ha
    apply ContinuousLinearMap.ext
    intro v
    obtain ⟨w,rfl⟩ := onto_ends l v
    exact DFunLike.congr_fun he w
  refine ⟨u,⟨⟨(mem_connectorDom A pr l _).mpr ⟨ha.2.2,ha.1,ha.2.1⟩,sub_self u,?_,
    U,open_forward _ _,h,R ∘ ends l,hR.comp ((ends l).analyticAt _),hreg,?_,?_⟩⟩⟩
  · change Surjective (fderiv ℝ (fun a => a - u) u)
    have he : fderiv ℝ (fun a => a - u) u = ContinuousLinearMap.id ℝ _ :=
      ((hasFDerivAt_id (𝕜 := ℝ) u).sub_const u).fderiv
    rw [he]
    exact surjective_id
  · apply Eventually.of_forall
    intro y hy
    have he : y.2 = auxValue (pr p,ends l y.1) := sub_eq_zero.mp hy
    change (ends l y.1).1.2 + y.2.2.1 * A.z ((y.2.1,0),1) - (ends l y.1).2.2 = _
    rw [he]
    rfl
  have ht : Tendsto (fun y : Ends => (pr p,ends l y)) (𝓝 (q,e)) (𝓝 (pr p,frame l q,frame l e)) :=
    (continuousAt_const.prodMk (ends l).continuous.continuousAt).tendsto
  filter_upwards [ht.eventually (near_admissible A ha)] with y hy hm
  exact match_of_runs A l hV hy hm

end
end Hilbert16.Assembly
end -- module Hilbert16.Assembly.Connector

section -- module Hilbert16.Assembly.Preparation



/-!
# Prepared interior rules (§§12–13)

This is the input that remains to be constructed by scalar
subdivision and the terminal rules. It concerns single interior
passages, before assembling words or claiming a cycle bound.
No hypothesis of a uniform number of cycles or a uniform
number of points in fibres is included.
-/

namespace Hilbert16.Assembly

open Dulac Set Function Filter
open scoped Topology

noncomputable section

variable (d : ℕ) (P Z α β : Type)
  [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

public structure Prepared where
  n : ℕ
  m : ℕ
  param : Poly → Poly → P
  project : Connector.Label → P →L[ℝ] Connector.Data d
  fieldData : ∀ A B : Poly, A.totalDegree ≤ d → B.totalDegree ≤ d →
    ∃ p, Connector.system p = field A B ∧ ∀ l, project l (param A B) = Connector.orient l p
  cells : ∀ A B : Poly, A.totalDegree ≤ d → B.totalDegree ≤ d → A ≠ 0 →
    Geometry.Subdivision (Metric.ball 0 1) α n m (field A B)
  interior : β → Rule P (Aux d Z)
  serves : ∀ (A B : Poly) (hA : A.totalDegree ≤ d) (hB : B.totalDegree ≤ d) (hn : A ≠ 0)
    (i : α) (C : Set Plane), C ∈ inSquare A B → ∀ x ∈ C, ∀ y ∈ C,
      Surface.Runs (field A B) ((cells A B hA hB hn).cell i) x y →
        ∃ b z, Nonempty (Physical (interior b) (param A B) (field A B) (x,y) z)

variable {d P Z α β}

namespace Prepared

variable (D : Prepared d P Z α β) (A : Connector.Transfer d)

public abbrev Words := Σ k : Fin D.n, I k.val → Connector.Label × β

public def rules (w : D.Words) : I (2*w.1.val+1) → Rule P (Aux d Z) :=
  zip (fun i => connector A (D.project (w.2 i).1) (w.2 i).1)
    (fun i => D.interior (w.2 i).2)

private theorem runs_between {V : Plane → Plane} {γ : ℝ → Plane} {u v : ℝ} {U : Set Plane}
    (hd : ∀ t, HasDerivAt γ (V (γ t)) t) (h : u < v) (hu : ∀ t ∈ Icc u v, γ t ∈ U) :
    Surface.Runs V U (γ u) (γ v) := by
  refine ⟨v-u,(fun t => γ (t+u)),sub_pos.mpr h,by simp,by simp,fun t ht => ?_⟩
  exact ⟨solution_shift hd u t,hu _ (by constructor <;> linarith [ht.1,ht.2])⟩

private theorem next_time {t : ℕ → ℝ} {T : ℝ} {γ : ℝ → Plane} {k : ℕ}
    (he : t (k+1) = t 0+T) (hp : Periodic γ T) (ε : ℝ) (i : I k) :
    γ (t (i.val+1)-ε) = γ (t (finRotate (k+1) i).val-ε) := by
  rcases i with ⟨j,hj⟩
  by_cases h : j < k
  · rw [finRotate_of_lt h]
  have : j = k := by omega
  subst j
  rw [finRotate_last']
  change γ (t (k+1)-ε) = γ (t 0-ε)
  rw [he,show t 0+T-ε = t 0-ε+T by ring,hp]

theorem from_word {B E : Poly} (hB : B.totalDegree ≤ d) (hE : E.totalDegree ≤ d) (hn : B ≠ 0)
    {w : Geometry.PassageWord α D.n} {C : Set Plane} (hC : C ∈ inSquare B E)
    (hw : (D.cells B E hB hE hn).Realizes w C) :
    ∃ w' : D.Words, ∃ x, target (D.rules A w') (D.param B E) (field B E) C x := by
  classical
  obtain ⟨p,he,hp⟩ := D.fieldData _ _ hB hE
  obtain ⟨γ,T,t,δ,hγ,him,_,hper,_,hδ,ht,H⟩ := hw
  let k := w.1.val
  let q := D.param B E
  let V := field B E
  let S := D.cells B E hB hE hn
  have hmem (r) : γ r ∈ C := him.subset (mem_range_self r)
  have hγ' : ∀ s, HasDerivAt γ (Connector.system p (γ s)) s := by rwa [he]
  have hi (i : I k) : Geometry.axis (w.2 i).1 (Connector.system p (γ (t i.val))) ≠ 0 := by
    rw [he]
    apply ((H δ hδ le_rfl i).2.1 _ (show t i.val ∈ Icc (t i.val-δ) (t i.val+δ) by
      constructor <;> linarith)).2
  choose b r hr hsmall using fun i => Connector.short A hγ' (hi i)
  have hh : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε ∈ Ioo 0 δ ∧ ∀ i, ε < r i :=
    (show ∀ᶠ ε in 𝓝[>] (0:ℝ), ε ∈ Ioo 0 δ from Ioo_mem_nhdsGT hδ).and
      (eventually_all.mpr fun i => (gt_mem_nhds (hr i)).filter_mono nhdsWithin_le_nhds)
  obtain ⟨ε,hε,heps⟩ := hh.exists
  let u := fun i : I k => γ (t i.val-ε)
  let v := fun i : I k => γ (t i.val+ε)
  let l := fun i : I k => ((w.2 i).1,b i)
  have hu (i) : u i ∈ C := hmem _
  have hv (i) : v i ∈ C := hmem _
  have hf (i) : ∃ z : Aux d Z, Nonempty
      (Physical (connector A (D.project (l i)) (l i)) q V (u i,v i) z) := by
    have h₀ : t i.val-ε < t i.val+ε := by linarith [hε.1]
    obtain ⟨hmatch,hspeed⟩ := hsmall i (t i.val-ε) (t i.val+ε)
      (by linarith [heps i]) h₀ (by linarith [heps i])
    have hq : D.project (l i) q = Connector.orient (l i) p := hp _
    apply physical_connector
    · intro s
      rw [hq,Connector.orient_field,he]
    · rw [hq]
      exact hmatch.1
    rw [hq]
    exact runs_between hγ h₀ hspeed
  have hg (i : I k) : ∃ b z, Nonempty (Physical (D.interior b) q V
      (v i,u (finRotate (k+1) i)) z) := by
    apply D.serves B E hB hE hn (w.2 i).2 C hC _ (hv _) _ (hu _)
    have ha := H ε hε.1 hε.2.le i
    have hs : Surface.Runs V (S.cell (w.2 i).2) (v i) (γ (t (i.val+1)-ε)) :=
      runs_between hγ ha.1 (fun s hs => ha.2.2 ⟨s,hs,rfl⟩)
    rw [next_time ht hper ε i] at hs
    exact hs
  choose c z hz using hg
  refine ⟨⟨w.1,fun i => (l i,c i)⟩,?_⟩
  exact zip_target _ _ u v hu hv hf (fun i => ⟨z i,hz i⟩)

end Prepared
end
end Hilbert16.Assembly
end -- module Hilbert16.Assembly.Preparation

section -- module Hilbert16.Assembly



/-!
# The finite family and its uniform bound (§§13.9 and 14.7)

Given a prepared library, assemble one admissible system for
each alternating word of connector and interior labels. A
common bound on boundary pieces controls the number of words
and exceptional cycles. Hereditary finiteness of these systems
remains a separate premise.
-/

namespace Hilbert16.Assembly

open Dulac Set Function
noncomputable section

namespace Prepared

variable {d : ℕ} {P Z α β : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [Fintype β] (D : Prepared d P Z α β) (A : Connector.Transfer d)

public def family : Family where
  size := Fintype.card D.Words
  word i := word (D.rules A ((Fintype.equivFin D.Words).symm i)) D.param
  exceptions := D.m

theorem separates : (D.family A).Separates d :=
  Family.separates_of_mismatch _ fun _ _ _ _ _ => word_mismatch _ _ _ _

theorem covers : (D.family A).Covers d := by
  intro B E hB hE
  by_cases hn : B = 0
  · have he : inSquare B E = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro C hC
      exact Geometry.vertical_no_orbit (contDiff_field B E)
        (fun _ => by simp [field,Dulac.eval,hn]) C hC.1.1
    simp [he]
  let S := D.cells B E hB hE hn
  refine (encard_mono ?_).trans (S.passage_words (contDiff_field B E))
  rintro C ⟨hC,hnot⟩
  refine ⟨hC.1.1,hC.2,?_⟩
  rintro ⟨w,hw⟩
  obtain ⟨v,x,hx⟩ := D.from_word A hB hE hn hC hw
  apply hnot
  let j := Fintype.equivFin D.Words v
  have he : (D.family A).word j = word (D.rules A v) D.param := by
    unfold family
    dsimp only
    rw [show (Fintype.equivFin D.Words).symm j = v from (Fintype.equivFin D.Words).symm_apply_apply v]
  refine mem_iUnion_of_mem j ?_
  rw [he]
  exact ⟨hC,x,target_mem _ hx,hx⟩

theorem matching (hf : ∀ w : D.Words, (system (D.rules A w)).HF) : MatchingHypothesis d :=
  ⟨D.family A,D.covers A,D.separates A,fun _ => hf _⟩

end Prepared

/-- The two remaining tasks are construction of the prepared
interior rules and the all-coordinate finiteness statement for
their cyclic systems. -/
public def PreparedSystems (d : ℕ) : Prop :=
  ∃ (P Z α β : Type)
    (_ : NormedAddCommGroup P) (_ : NormedSpace ℝ P) (_ : FiniteDimensional ℝ P)
    (_ : NormedAddCommGroup Z) (_ : NormedSpace ℝ Z) (_ : FiniteDimensional ℝ Z)
    (_ : Fintype β) (D : Prepared d P Z α β) (A : Connector.Transfer d),
      ∀ w : D.Words, (system (D.rules A w)).HF

theorem matching_of_prepared {d : ℕ} (h : PreparedSystems d) : MatchingHypothesis d := by
  obtain ⟨P,Z,α,β,hP,sP,fP,hZ,sZ,fZ,fβ,D,A,hf⟩ := h
  exact D.matching A hf

theorem theoremA_of_prepared (h : ∀ d : ℕ, 1 ≤ d → PreparedSystems d) : TheoremA :=
  theoremA_of_matching fun d hd => matching_of_prepared (h d hd)

end
end Hilbert16.Assembly
end -- module Hilbert16.Assembly

section -- module Hilbert16.Compactify



/-!
# Compactifying polynomial coordinates (§3.7)

Keep the effective argument πz. Replace the free vector z by
(s,v) = (1/(1+q(z)),s z), with q a positive definite quadratic
form. These coordinates are bounded. For s ≠ 0 the two polynomial
graph equations recover z uniquely. Multiplying any polynomial
in jets by a fixed power of s gives an analytic function near
the whole compactified set, including s = 0. This argument does
not compactify any divergent analytic transfer.
-/

noncomputable section
open Set Filter Function
open scoped Topology

namespace Hilbert16.Compactify

variable {E Z A B : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]

theorem quad_smul (a : ℝ) (z : A) : Domain.quad (a • z) = a ^ 2 * Domain.quad z := by
  simp [Domain.quad, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

public def scale (z : A) : ℝ := (1 + Domain.quad z)⁻¹

theorem scale_pos (z : A) : 0 < scale z := by unfold scale Domain.quad; positivity

theorem scale_eq (z : A) : scale z * (1 + Domain.quad z) = 1 :=
  inv_mul_cancel₀ (by unfold Domain.quad; positivity)

public def lift (π : A →L[ℝ] E) (z : A) : E × ℝ × A := (π z, scale z, scale z • z)

public def decode (u : E × ℝ × A) : A := u.2.1⁻¹ • u.2.2

omit [FiniteDimensional ℝ E] in
theorem decode_lift (π : A →L[ℝ] E) (z : A) : decode (lift π z) = z := by
  simp [decode, lift, (scale_pos z).ne']

public def graph (π : A →L[ℝ] E) (u : E × ℝ × A) : E × ℝ :=
  (π u.2.2 - u.2.1 • u.1, u.2.1 ^ 2 + Domain.quad u.2.2 - u.2.1)

omit [FiniteDimensional ℝ E] in
theorem analytic_graph (π : A →L[ℝ] E) (u : E × ℝ × A) : AnalyticAt ℝ (graph π) u := by
  have hs : AnalyticAt ℝ (fun x : E × ℝ × A => x.2.1) u := analyticAt_fst.comp analyticAt_snd
  have hv : AnalyticAt ℝ (fun x : E × ℝ × A => x.2.2) u := analyticAt_snd.comp analyticAt_snd
  exact (((π.analyticAt _).comp hv).sub (hs.smul analyticAt_fst)).prod
    (((hs.fun_pow 2).add ((Domain.analytic_quad _).comp hv)).sub hs)

omit [FiniteDimensional ℝ E] in
theorem graph_lift (π : A →L[ℝ] E) (z : A) : graph π (lift π z) = 0 := by
  apply Prod.ext
  · simp [graph, lift]
  · change scale z ^ 2 + Domain.quad (scale z • z) - scale z = 0
    rw [quad_smul]
    linear_combination scale z * scale_eq z

omit [FiniteDimensional ℝ E] in
theorem lift_decode (π : A →L[ℝ] E) (u : E × ℝ × A)
    (hs : u.2.1 ≠ 0) (hg : graph π u = 0) : lift π (decode u) = u := by
  obtain ⟨x,s,v⟩ := u
  change s ≠ 0 at hs
  have hp : π v = s • x := sub_eq_zero.mp (congrArg Prod.fst hg)
  have ht : s ^ 2 + Domain.quad v - s = 0 := congrArg Prod.snd hg
  have hq : scale (s⁻¹ • v) = s := by
    have he : 1 + Domain.quad (s⁻¹ • v) = s⁻¹ := by
      rw [quad_smul]
      field_simp
      linarith
    simp [scale, he]
  simp [lift, decode, hq, hp, hs]

public def box (A : Type) [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    (K : Set E) : Set (E × ℝ × A) :=
  K ×ˢ Icc 0 1 ×ˢ ((Domain.coords A) ⁻¹' Metric.closedBall 0 1)

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] in
theorem compact_box {K : Set E} (hk : IsCompact K) : IsCompact (box A K) :=
  hk.prod (isCompact_Icc.prod
    ((Domain.coords A).toHomeomorph.isCompact_preimage.mpr (isCompact_closedBall _ _)))

omit [FiniteDimensional ℝ E] in
theorem lift_mem {π : A →L[ℝ] E} {z : A} {K : Set E} (hz : π z ∈ K) : lift π z ∈ box A K := by
  have hq : 0 ≤ Domain.quad z := sq_nonneg _
  have hs := scale_pos z
  have hle : scale z ≤ 1 := by nlinarith only [scale_eq z, hq, hs]
  refine ⟨hz, ⟨hs.le, hle⟩, mem_closedBall_zero_iff.mpr ?_⟩
  have ht := congrArg Prod.snd (graph_lift π z)
  change scale z ^ 2 + ‖Domain.coords A (scale z • z)‖ ^ 2 - scale z = 0 at ht
  change ‖Domain.coords A (scale z • z)‖ ≤ 1
  nlinarith only [ht, hle, sq_nonneg (scale z)]

/-- Homogenization in the unbounded variables. The effective argument
is left unchanged. The nonnegative integer k depends on the expression. -/
theorem homogenize {h : E → Z} {π : A →L[ℝ] E} {f : A → B} {K : Set E}
    (hf : JetPoly h π f) (hh : AnalyticOnNhd ℝ h K) :
    ∃ (k : ℕ) (g : E × ℝ × A → B), AnalyticOnNhd ℝ g (box A K) ∧
      ∀ z, g (lift π z) = scale z ^ k • f z := by
  have hs (k : ℕ) (x : E × ℝ × A) : AnalyticAt ℝ (fun y : E × ℝ × A => y.2.1 ^ k) x :=
    (analyticAt_fst.comp analyticAt_snd).fun_pow k
  induction hf with
  | @leaf B _ _ _ f hj =>
    exact ⟨0,fun u => f u.1,fun u hu => (hj.analytic hh _ hu.1).comp analyticAt_fst,
      fun z => by simp [lift]⟩
  | const b => exact ⟨0,fun _ => b,fun _ _ => analyticAt_const,fun _ => by simp⟩
  | var => exact ⟨1,fun u => u.2.2,fun _ _ => analyticAt_snd.comp analyticAt_snd,
      fun _ => by simp [lift]⟩
  | linear v _ ih =>
    obtain ⟨k,g,hg,he⟩ := ih
    exact ⟨k,v ∘ g,fun u hu => (v.analyticAt _).comp (hg u hu),fun z => by simp [he]⟩
  | add _ _ ih1 ih2 =>
    obtain ⟨k,f,hf,h₁⟩ := ih1
    obtain ⟨l,g,hg,h₂⟩ := ih2
    refine ⟨k+l,fun u => u.2.1 ^ l • f u + u.2.1 ^ k • g u,
      fun u hu => ((hs l u).smul (hf u hu)).add ((hs k u).smul (hg u hu)),?_⟩
    intro z
    dsimp only
    rw [h₁,h₂,pow_add,smul_add,smul_smul,smul_smul]
    simp only [lift,mul_comm]
  | bilin v _ _ ih1 ih2 =>
    obtain ⟨k,f,hf,h₁⟩ := ih1
    obtain ⟨l,g,hg,h₂⟩ := ih2
    refine ⟨k+l,fun u => v (f u) (g u),fun u hu => analytic_bilin v (hf u hu) (hg u hu),?_⟩
    intro z
    dsimp only
    rw [h₁,h₂,pow_add,map_smul v,smul_apply,map_smul,smul_smul]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ B] in
/-- The graph equations prevent a free homogenizing coordinate
from destroying isolation. -/
theorem lift_isolated {f : A → B} {π : A →L[ℝ] E} {g : E × ℝ × A → B} {k : ℕ}
    (he : ∀ z, g (lift π z) = scale z ^ k • f z) {z : A} (hz : z ∈ isolatedZeros f) :
    lift π z ∈ isolatedZeros (fun u => (graph π u, g u)) := by
  have hs : (lift π z).2.1 ≠ 0 := (scale_pos z).ne'
  have hcont : ContinuousAt decode (lift π z) :=
    ((continuous_snd.fst.continuousAt).inv₀ hs).smul continuous_snd.snd.continuousAt
  have hd : Tendsto decode (𝓝 (lift π z)) (𝓝 z) := by simpa only [decode_lift] using hcont.tendsto
  refine ⟨Prod.ext (graph_lift π z) (by simp [he, hz.1]),?_⟩
  filter_upwards [continuous_snd.fst.continuousAt.eventually_ne hs, hd.eventually hz.2]
    with u hu hi heq
  have he' := lift_decode π u hu (congrArg Prod.fst heq)
  have hg : g u = 0 := congrArg Prod.snd heq
  rw [← he', he, smul_eq_zero] at hg
  exact he'.symm.trans (congrArg (lift π) (hi (hg.resolve_left (pow_ne_zero _ (scale_pos _).ne'))))

end Hilbert16.Compactify
end
end -- module Hilbert16.Compactify

section -- module Hilbert16.Bounded



/-!
# Compact effective arguments (§3.7)

The ambient variables of the polynomial expression may be unbounded.
Only the evaluation arguments must stay in a compact set of joint
analyticity. This is the base case before adjoining structural
logarithms and exponentials.
-/

open Set Filter Function
open scoped Topology

namespace Hilbert16

variable {E Z A B P X Y : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

variable {h : E → Z} {π : A →L[ℝ] E} {f : A → B} {K : Set E}

theorem JetPoly.finite_isolated_zeros (hf : JetPoly h π f) (hK : IsCompact K)
    (hh : AnalyticOnNhd ℝ h K) : (π ⁻¹' K ∩ isolatedZeros f).Finite := by
  obtain ⟨k,g,hg,he⟩ := Compactify.homogenize hf hh
  have ht : (Compactify.box A K ∩ isolatedZeros (fun u => (Compactify.graph π u, g u))).Finite :=
    finiteNear_compact (Compactify.compact_box hK) fun u hu =>
      analytic_finiteNear ((Compactify.analytic_graph π u).prod (hg u hu))
  refine (ht.image Compactify.decode).subset ?_
  rintro z ⟨hz,hi⟩
  exact ⟨Compactify.lift π z, ⟨Compactify.lift_mem hz, Compactify.lift_isolated he hi⟩,
    Compactify.decode_lift _ _⟩

/-- Convergence of effective arguments is sufficient even if the full
sequence of zeros has no convergent subsequence. -/
theorem JetPoly.finite_of_convergent (hf : JetPoly h π f) (z : ℕ → A)
    (hz : ∀ n, z n ∈ isolatedZeros f) {x : E} (hx : Tendsto (π ∘ z) atTop (𝓝 x))
    (hh : AnalyticAt ℝ h x) : (range z).Finite := by
  obtain ⟨r,hr,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hh.eventually_analyticAt
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hx (Metric.closedBall_mem_nhds _ hr))
  have hp := hf.finite_isolated_zeros (isCompact_closedBall x r) (fun _ hy => hb hy)
  refine (((finite_Iio N).image z).union hp).subset ?_
  rintro _ ⟨n,rfl⟩
  rcases lt_or_ge n N with hn | hn
  · exact Or.inl ⟨n,hn,rfl⟩
  · exact Or.inr ⟨hN n hn, hz n⟩

/-- The compact restriction is only on effective arguments of original
*solutions*. Every derived solution projects to such a solution. -/
theorem Datum.Presentation.HF_of_compact {D : Datum P X Y} {p : P × X →L[ℝ] E} {U : Set E}
    (r : D.Presentation h p U) (hK : IsCompact K) (hh : AnalyticOnNhd ℝ h K)
    (hm : MapsTo p D.solutions K) : D.HF := by
  intro M N T _ _ _ _ _ _ _ _ _ G hd
  obtain ⟨u,_,hs,hp⟩ := r.derived hd
  obtain ⟨a,ha,he⟩ := hp.clear
  exact (ha.finite_isolated_zeros hK hh).subset fun z hz => ⟨hm (hs hz.1), (he ▸ hz).2⟩

end Hilbert16
end -- module Hilbert16.Bounded

section -- module Hilbert16.Dbar



/-! The Wirtinger derivative ∂/∂z̄ in the convention of §§5–6. -/

namespace Hilbert16.CauchyGreen

open Complex

public noncomputable def dbar (F : ℂ → ℂ) (z : ℂ) : ℂ :=
  (fderiv ℝ F z 1 + I * fderiv ℝ F z I) / 2

theorem continuousOn_dbar {Ω : Set ℂ} {F : ℂ → ℂ} (ho : IsOpen Ω) (h : ContDiffOn ℝ 1 F Ω) :
    ContinuousOn (dbar F) Ω := by
  have hd := h.continuousOn_fderiv_of_isOpen ho le_rfl
  unfold dbar
  fun_prop

theorem dbar_mul {F G : ℂ → ℂ} {z : ℂ}
    (hF : DifferentiableAt ℝ F z) (hG : DifferentiableAt ℝ G z) :
    dbar (fun v => F v * G v) z = F z * dbar G z + G z * dbar F z := by
  have h := (hF.hasFDerivAt.mul hG.hasFDerivAt).fderiv
  change fderiv ℝ (fun v => F v * G v) z = _ at h
  unfold dbar
  rw [h]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

theorem dbar_eq_zero {F : ℂ → ℂ} {z : ℂ} (hF : DifferentiableAt ℂ F z) : dbar F z = 0 := by
  have h := (hF.hasFDerivAt.restrictScalars ℝ).fderiv
  unfold dbar
  rw [h]
  change (fderiv ℂ F z 1 + I * fderiv ℂ F z I) / 2 = 0
  have hi : fderiv ℂ F z I = I * fderiv ℂ F z 1 := by
    simpa using (fderiv ℂ F z).map_smul I 1
  rw [hi, ← mul_assoc, I_mul_I]
  simp

end Hilbert16.CauchyGreen
end -- module Hilbert16.Dbar

section -- module Hilbert16.CauchyGreen.Kernel



/-! Smooth approximations to the Cauchy kernel and their Wirtinger derivatives. -/

noncomputable section

namespace Hilbert16.CauchyGreen

open Set Complex MeasureTheory Filter Topology

public def den (r : ℝ) (z : ℂ) : ℂ := z * conjCLE z + (r : ℂ) ^ 2

lemma den_eq (r : ℝ) (z : ℂ) : den r z = ↑(r ^ 2 + ‖z‖ ^ 2) := by
  simp [den, mul_conj', add_comm]

lemma den_ne_zero {r : ℝ} (hr : 0 < r) (z : ℂ) : den r z ≠ 0 := by
  rw [den_eq, ofReal_ne_zero]
  positivity

lemma den_contDiff (r : ℝ) : ContDiff ℝ 1 (den r) :=
  (contDiff_id.mul conjCLE.contDiff).add contDiff_const

public def kernel (r : ℝ) (z : ℂ) : ℂ := conjCLE z * (den r z)⁻¹

lemma kernel_contDiff {r : ℝ} (hr : 0 < r) : ContDiff ℝ 1 (kernel r) :=
  conjCLE.contDiff.mul ((den_contDiff r).inv (den_ne_zero hr))

lemma dbar_conj (z : ℂ) : dbar conjCLE z = 1 := by
  rw [dbar, conjCLE.hasFDerivAt.fderiv]
  change (conjCLE 1 + I * conjCLE I) / 2 = 1
  simp [I_mul_I]

lemma dbar_den (r : ℝ) (z : ℂ) : dbar (den r) z = z := by
  have hd := (((hasFDerivAt_id (𝕜 := ℝ) z).mul conjCLE.hasFDerivAt).add_const
    ((r : ℂ) ^ 2)).fderiv
  change fderiv ℝ (den r) z = _ at hd
  rw [dbar, hd]
  simp only [add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.id_apply]
  change (z * conjCLE 1 + conjCLE z * 1 + I * (z * conjCLE I + conjCLE z * I)) / 2 = z
  simp only [conjCLE_apply, map_one, conj_I]
  linear_combination ((starRingEnd ℂ z - z) / 2) * I_mul_I

public def approx (r : ℝ) (z : ℂ) : ℝ := r ^ 2 / (r ^ 2 + ‖z‖ ^ 2) ^ 2

lemma dbar_kernel {r : ℝ} (hr : 0 < r) (z : ℂ) : dbar (kernel r) z = approx r z := by
  have he : (fun v => den r v * kernel r v) = conjCLE := by
    funext v
    rw [kernel, mul_left_comm, mul_inv_cancel₀ (den_ne_zero hr v), mul_one]
  have hd := dbar_mul ((den_contDiff r).differentiable one_ne_zero z)
    ((kernel_contDiff hr).differentiable one_ne_zero z)
  rw [he, dbar_conj, dbar_den] at hd
  rw [approx, ofReal_div, ofReal_pow, ofReal_pow, ← den_eq]
  unfold kernel at hd
  change 1 = den r z * dbar (kernel r) z + (conjCLE z * (den r z)⁻¹) * z at hd
  field_simp [den_ne_zero hr] at hd ⊢
  unfold den at hd ⊢
  linear_combination -hd

lemma dbar_reflect {f : ℂ → ℂ} {z w : ℂ} (h : DifferentiableAt ℝ f (z - w)) :
    dbar (fun v => f (z - v)) w = -dbar f (z - w) := by
  have hd := (h.hasFDerivAt.comp w ((hasFDerivAt_id (𝕜 := ℝ) w).const_sub z)).fderiv
  change fderiv ℝ (fun v => f (z - v)) w = _ at hd
  simp only [dbar, hd, ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearMap.id_apply,
    map_neg]
  ring

lemma kernel_bound {r : ℝ} (hr : 0 < r) (z : ℂ) : ‖kernel r z‖ ≤ ‖z⁻¹‖ := by
  by_cases hz : z = 0
  · simp [hz, kernel]
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  rw [kernel, norm_mul, conjCLE_apply, norm_conj, norm_inv, norm_inv, den_eq,
    norm_real, Real.norm_of_nonneg (by positivity)]
  rw [← div_eq_mul_inv, ← one_div]
  apply (div_le_div_iff₀ (by positivity) hn).mpr
  nlinarith [sq_nonneg r]

lemma kernel_tendsto (z : ℂ) : Tendsto (fun r => kernel r z) (𝓝 0) (𝓝 z⁻¹) := by
  by_cases hz : z = 0
  · simp [hz, kernel]
  have hn : den 0 z ≠ 0 := by simp [den_eq, hz]
  have he : kernel 0 z = z⁻¹ := by
    rw [inv_def z]
    simp [kernel, den_eq, normSq_eq_norm_sq]
  rw [← he]
  change ContinuousAt (fun r => kernel r z) 0
  have hd : ContinuousAt (fun r => den r z) 0 := by unfold den; fun_prop
  exact continuousAt_const.mul (hd.inv₀ hn)

lemma approx_integrable : Integrable (approx 1) := by
  have h := integrable_rpow_neg_one_add_norm_sq (μ := (volume : Measure ℂ)) (r := 4)
    (by norm_num [finrank_real_complex])
  convert h using 1
  ext z
  rw [show -(4 : ℝ) / 2 = -2 by norm_num, Real.rpow_neg (by positivity)]
  simp [approx]

lemma approx_continuous {r : ℝ} (hr : 0 < r) : Continuous (approx r) := by
  unfold approx
  exact continuous_const.div (by fun_prop) (fun z => by positivity)

public def mass : ℝ := ∫ z, approx 1 z

lemma mass_pos : 0 < mass := by
  apply integral_pos_of_integrable_nonneg_nonzero (x := (0 : ℂ))
    (approx_continuous zero_lt_one) approx_integrable
  · intro z
    change 0 ≤ approx 1 z
    unfold approx
    positivity
  · simp [approx]

end Hilbert16.CauchyGreen
end
end -- module Hilbert16.CauchyGreen.Kernel

section -- module Hilbert16.CauchyGreen.Transform



/-! Integrability and holomorphy off the support for the Cauchy transform. -/

noncomputable section

namespace Hilbert16.CauchyGreen

open Set Complex Metric MeasureTheory Filter Topology

public def transform (a : ℂ → ℂ) (z : ℂ) : ℂ := ∫ w, (z - w)⁻¹ * a w

public def nearKernel (r : ℝ) : ℂ → ℝ :=
  (closedBall 0 r).indicator fun v => ‖v‖⁻¹

lemma nearKernel_nonneg (r : ℝ) (v : ℂ) : 0 ≤ nearKernel r v :=
  indicator_nonneg (fun _ _ => inv_nonneg.mpr (norm_nonneg _)) v

lemma nearKernel_integrable (r : ℝ) : Integrable (nearKernel r) := by
  have h : LocallyIntegrable (fun v : ℂ => ‖v‖⁻¹) volume := by
    apply locallyIntegrable_of_norm_le_rpow (C := 1) (α := 1)
      (by norm_num [finrank_real_complex]) (by norm_num [finrank_real_complex])
    · filter_upwards with v
      simp [Real.rpow_neg_one]
    · exact measurable_norm.inv.aestronglyMeasurable
  exact (h.integrableOn_isCompact (isCompact_closedBall 0 r)).integrable_indicator
    measurableSet_closedBall

lemma integrand_bound {a : ℂ → ℂ} {B : ℝ} (ha : ∀ w, ‖a w‖ ≤ B) (z w : ℂ) :
    ‖(z - w)⁻¹ * a w‖ ≤ B * nearKernel 1 (z - w) + ‖a w‖ := by
  rw [norm_mul, norm_inv]
  by_cases h : z - w ∈ closedBall 0 1
  · rw [nearKernel, indicator_of_mem h]
    calc
      _ ≤ ‖z - w‖⁻¹ * B := mul_le_mul_of_nonneg_left (ha w) (by positivity)
      _ ≤ _ := by rw [mul_comm]; exact le_add_of_nonneg_right (norm_nonneg _)
  · rw [nearKernel, indicator_of_notMem h, mul_zero, zero_add]
    apply mul_le_of_le_one_left (norm_nonneg _)
    apply inv_le_one_of_one_le₀
    exact le_of_not_ge (fun hh => h (mem_closedBall_zero_iff.mpr hh))

lemma integrand_integrable {a : ℂ → ℂ} {B : ℝ} (hi : Integrable a)
    (ha : ∀ w, ‖a w‖ ≤ B) (z : ℂ) : Integrable (fun w => (z - w)⁻¹ * a w) := by
  exact (((nearKernel_integrable 1).comp_sub_left z).const_mul B |>.add hi.norm).mono'
    ((measurable_const.sub measurable_id).inv.aestronglyMeasurable.mul hi.1)
    (Eventually.of_forall (integrand_bound ha z))

lemma transform_bound {a : ℂ → ℂ} {B : ℝ} (hi : Integrable a) (ha : ∀ w, ‖a w‖ ≤ B) (z : ℂ) :
    ‖transform a z‖ ≤ B * (∫ w, nearKernel 1 w) + ∫ w, ‖a w‖ := by
  have h := ((nearKernel_integrable 1).comp_sub_left z).const_mul B
  calc
    _ ≤ ∫ w, B * nearKernel 1 (z - w) + ‖a w‖ :=
      norm_integral_le_of_norm_le (h.add hi.norm) (Eventually.of_forall (integrand_bound ha z))
    _ = _ := by rw [integral_add h hi.norm, integral_const_mul, integral_sub_left_eq_self]

lemma transform_sub {a b : ℂ → ℂ} {A B : ℝ} (hai : Integrable a) (hbi : Integrable b)
    (ha : ∀ w, ‖a w‖ ≤ A) (hb : ∀ w, ‖b w‖ ≤ B) (z : ℂ) :
    transform (fun w => a w - b w) z = transform a z - transform b z := by
  simp only [transform, mul_sub]
  exact integral_sub (integrand_integrable hai ha z) (integrand_integrable hbi hb z)

lemma transform_differentiableAt {a : ℂ → ℂ} {B : ℝ} {z : ℂ}
    (hi : Integrable a) (ha : ∀ w, ‖a w‖ ≤ B) (hzero : ∀ᶠ w in 𝓝 z, a w = 0) :
    DifferentiableAt ℂ (transform a) z := by
  obtain ⟨r, hr, hz⟩ := Metric.mem_nhds_iff.mp hzero
  have hdist {x w : ℂ} (hx : x ∈ ball z (r / 2)) (hw : a w ≠ 0) :
      r / 2 ≤ ‖x - w‖ := by
    have h : r ≤ dist w z := le_of_not_gt fun h => hw (hz h)
    rw [← dist_eq_norm, dist_comm]
    linarith [dist_triangle w x z, mem_ball.mp hx]
  let k' := fun x w : ℂ => -((x - w) ^ 2)⁻¹ * a w
  have hm : AEStronglyMeasurable (k' z) :=
    (((measurable_const.sub measurable_id).pow_const 2).inv.neg).aestronglyMeasurable.mul hi.1
  have hb : ∀ w, ∀ x ∈ ball z (r / 2), ‖k' x w‖ ≤ ((r / 2) ^ 2)⁻¹ * ‖a w‖ := by
    intro w x hx
    by_cases hw : a w = 0
    · simp [k', hw]
    have hh := hdist hx hw
    simp only [k', norm_mul, norm_neg, norm_inv, norm_pow]
    gcongr
  have hd : ∀ w, ∀ x ∈ ball z (r / 2), HasDerivAt (fun v => (v - w)⁻¹ * a w) (k' x w) x := by
    intro w x hx
    by_cases hw : a w = 0
    · simpa [hw, k'] using hasDerivAt_const x (0 : ℂ)
    have hh : x - w ≠ 0 := norm_pos_iff.mp ((half_pos hr).trans_le (hdist hx hw))
    simpa [k', div_eq_mul_inv] using (((hasDerivAt_id' x).sub_const w).inv hh).mul_const (a w)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds z (half_pos hr))
    (Eventually.of_forall fun v => (integrand_integrable hi ha v).1)
    (integrand_integrable hi ha z) hm (Eventually.of_forall hb)
    (hi.norm.const_mul _) (Eventually.of_forall hd)).2.differentiableAt

lemma integral_nearKernel {r : ℝ} (hr : 0 < r) :
    (∫ v, nearKernel r v) = r * ∫ v, nearKernel 1 v := by
  have he (v : ℂ) : nearKernel r v = r⁻¹ * nearKernel 1 (r⁻¹ • v) := by
    have hiff : r⁻¹ • v ∈ closedBall 0 1 ↔ v ∈ closedBall 0 r := by
      simp [abs_of_pos hr, inv_mul_le_iff₀ hr]
    by_cases h : v ∈ closedBall 0 r
    · rw [nearKernel, nearKernel, indicator_of_mem h, indicator_of_mem (hiff.mpr h)]
      simp [abs_of_pos hr, mul_comm, hr.ne']
    · rw [nearKernel, nearKernel, indicator_of_notMem h, indicator_of_notMem (mt hiff.mp h),
        mul_zero]
  simp_rw [he]
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume _ hr.le,
    finrank_real_complex, smul_eq_mul]
  field_simp

lemma transform_near_bound {a : ℂ → ℂ} {B r : ℝ} {z : ℂ}
    (ha : ∀ w, ‖a w‖ ≤ B) (hr : 0 < r) (hs : ∀ w ∉ ball z r, a w = 0)
    {x : ℂ} (hx : x ∈ ball z r) :
    ‖transform a x‖ ≤ B * (2 * r * ∫ w, nearKernel 1 w) := by
  have hB := (norm_nonneg (a z)).trans (ha z)
  have hb (w : ℂ) : ‖(x - w)⁻¹ * a w‖ ≤ B * nearKernel (2 * r) (x - w) := by
    by_cases hw : w ∈ ball z r
    · have hm : x - w ∈ closedBall 0 (2 * r) := by
        rw [mem_closedBall_zero_iff, ← dist_eq_norm]
        linarith [mem_ball.mp hx, mem_ball.mp hw, dist_triangle x z w, dist_comm z w]
      rw [norm_mul, norm_inv, nearKernel, indicator_of_mem hm, mul_comm]
      exact mul_le_mul_of_nonneg_right (ha w) (by positivity)
    · rw [hs w hw, mul_zero, norm_zero]
      exact mul_nonneg hB (nearKernel_nonneg _ _)
  calc
    _ ≤ ∫ w, B * nearKernel (2 * r) (x - w) :=
      norm_integral_le_of_norm_le (((nearKernel_integrable _).comp_sub_left x).const_mul B)
        (Eventually.of_forall hb)
    _ = _ := by rw [integral_const_mul, integral_sub_left_eq_self, integral_nearKernel (by positivity)]

/-- The part of the density near the point contributes uniformly little, and the remainder
has a holomorphic transform in a neighborhood of the point. -/
theorem transform_continuous {a : ℂ → ℂ} {B : ℝ}
    (hi : Integrable a) (ha : ∀ w, ‖a w‖ ≤ B) : Continuous (transform a) := by
  rw [continuous_iff_continuousAt]
  intro z
  have hB := (norm_nonneg (a z)).trans (ha z)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hh : ∀ᶠ r : ℝ in 𝓝 0, B * (2 * r * ∫ w, nearKernel 1 w) < ε / 3 := by
    have hc : ContinuousAt (fun r : ℝ => B * (2 * r * ∫ w, nearKernel 1 w)) 0 := by fun_prop
    exact hc.eventually_lt continuousAt_const (by simpa using div_pos hε (by norm_num : (0 : ℝ) < 3))
  have hp : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r, hr, hsmall⟩ := (hp.and (hh.filter_mono nhdsWithin_le_nhds)).exists
  let b := (ball z r).indicator a
  have hb : ∀ w, ‖b w‖ ≤ B := by
    intro w
    by_cases hw : w ∈ ball z r <;> simp [b, hw, ha w, hB]
  have hbi : Integrable b := hi.indicator measurableSet_ball
  have hnear (x : ℂ) (hx : x ∈ ball z r) : ‖transform b x‖ < ε / 3 :=
    (transform_near_bound hb hr (fun w hw => indicator_of_notMem hw _) hx).trans_lt hsmall
  let d := fun w => a w - b w
  have hd : ∀ w, ‖d w‖ ≤ B + B := fun w =>
    (norm_sub_le _ _).trans (add_le_add (ha w) (hb w))
  have hz : ∀ᶠ w in 𝓝 z, d w = 0 := by
    filter_upwards [ball_mem_nhds z hr] with w hw
    simp [d, b, hw]
  have hf := (transform_differentiableAt (hi.sub hbi) hd hz).continuousAt
  filter_upwards [ball_mem_nhds z hr,
    Metric.tendsto_nhds.mp hf (ε / 3) (by positivity)] with x hx hdist
  have he (y : ℂ) : dist (transform a y) (transform d y) = ‖transform b y‖ := by
    rw [dist_eq_norm, show transform d y = _ from transform_sub hi hbi ha hb y]
    simp
  change dist (transform d x) (transform d z) < ε / 3 at hdist
  linarith [dist_triangle4 (transform a x) (transform d x) (transform d z) (transform a z),
    he x, he z, dist_comm (transform d z) (transform a z), hnear x hx,
    hnear z (mem_ball_self hr)]

end Hilbert16.CauchyGreen
end
end -- module Hilbert16.CauchyGreen.Transform

section -- module Hilbert16.CauchyGreen.Compact



/-! The Cauchy–Pompeiu formula on the plane for compactly supported functions. -/

noncomputable section

namespace Hilbert16.CauchyGreen

open Set Complex MeasureTheory Filter Topology

lemma continuous_dbar {f : ℂ → ℂ} (hf : ContDiff ℝ 1 f) : Continuous (dbar f) :=
  continuousOn_univ.mp (continuousOn_dbar isOpen_univ hf.contDiffOn)

lemma compactSupport_dbar {f : ℂ → ℂ} (hc : HasCompactSupport f) :
    HasCompactSupport (dbar f) :=
  (hc.fderiv ℝ).comp_left (g := fun A : ℂ →L[ℝ] ℂ => (A 1 + I * A I) / 2) (by simp)

lemma integral_dbar {f : ℂ → ℂ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    (∫ w, dbar f w) = 0 := by
  have hi (v : ℂ) : Integrable (fun w => fderiv ℝ f w v) :=
    ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hc.fderiv_apply ℝ v)
  have hz (v : ℂ) : (∫ w, fderiv ℝ f w v) = 0 := by
    have he := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (f := fun _ : ℂ => (1 : ℂ)) (g := f) (μ := volume) (v := v) (by simp)
      (by simpa using hi v) (by simpa using hf.continuous.integrable_of_hasCompactSupport hc)
      (fun _ _ => differentiableAt_const _) (fun x _ => hf.differentiable one_ne_zero x)
    simpa using he
  simp only [dbar, integral_div, integral_add (hi 1) ((hi I).const_mul I), integral_const_mul,
    hz, mul_zero, add_zero, zero_div]

lemma integral_kernel_dbar {f : ℂ → ℂ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    {r : ℝ} (hr : 0 < r) (z : ℂ) :
    (∫ w, kernel r (z - w) * dbar f w) = ∫ w, approx r (z - w) • f w := by
  let k := fun w => kernel r (z - w)
  have hk : ContDiff ℝ 1 k := (kernel_contDiff hr).comp (contDiff_const.sub contDiff_id)
  have hd (w : ℂ) : dbar (fun v => k v * f v) w =
      k w * dbar f w - approx r (z - w) • f w := by
    rw [dbar_mul (hk.differentiable one_ne_zero w) (hf.differentiable one_ne_zero w)]
    rw [show dbar k w = -dbar (kernel r) (z - w) from
      dbar_reflect ((kernel_contDiff hr).differentiable one_ne_zero _),
      dbar_kernel hr, real_smul]
    ring
  have h₁ : Integrable (fun w => k w * dbar f w) :=
    (hk.continuous.mul (continuous_dbar hf)).integrable_of_hasCompactSupport
      (compactSupport_dbar hc).mul_left
  have h₂ : Integrable (fun w => approx r (z - w) • f w) :=
    (((approx_continuous hr).comp (continuous_const.sub continuous_id)).smul
      hf.continuous).integrable_of_hasCompactSupport hc.smul_left
  have he := integral_dbar (hk.mul hf) hc.mul_left
  change (∫ w, dbar (fun v => k v * f v) w) = 0 at he
  simp_rw [hd] at he
  rw [integral_sub h₁ h₂] at he
  exact sub_eq_zero.mp he

lemma integral_approx_scale (f : ℂ → ℂ) {r : ℝ} (hr : 0 < r) (z : ℂ) :
    (∫ w, approx r (z - w) • f w) = ∫ v, approx 1 v • f (z - r • v) := by
  have ha (v : ℂ) : approx r (r • v) = (r ^ 2)⁻¹ * approx 1 v := by
    rw [approx, approx, norm_smul, Real.norm_of_nonneg hr.le]
    field_simp
  let g := fun v => approx r v • f (z - v)
  have h := Measure.integral_comp_smul_of_nonneg volume g r (hR := hr.le)
  rw [finrank_real_complex] at h
  change (∫ v, approx r (r • v) • f (z - r • v)) = (r ^ 2)⁻¹ • ∫ v, g v at h
  simp_rw [ha, mul_smul] at h
  rw [integral_smul] at h
  have he : (∫ v, g v) = ∫ v, approx 1 v • f (z - r • v) := by
    exact smul_right_injective ℂ (show (r ^ 2)⁻¹ ≠ 0 by positivity) h.symm
  rw [← he, ← integral_sub_left_eq_self g volume z]
  simp [g]

/-- The positive constant is the total mass of the approximate identity. -/
theorem compact_formula {f : ℂ → ℂ} (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (z : ℂ) : transform (dbar f) z = mass • f z := by
  have hd := continuous_dbar hf
  have hi : Integrable (dbar f) := hd.integrable_of_hasCompactSupport (compactSupport_dbar hc)
  obtain ⟨B, hB⟩ := (compactSupport_dbar hc).exists_bound_of_continuous hd
  have hp : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  have h₁ : Tendsto (fun r => ∫ w, kernel r (z - w) * dbar f w)
      (𝓝[>] (0 : ℝ)) (𝓝 (transform (dbar f) z)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun w => ‖(z - w)⁻¹ * dbar f w‖)
    · filter_upwards [hp] with r hr
      exact (((kernel_contDiff hr).continuous.comp (continuous_const.sub continuous_id)).mul
        hd).aestronglyMeasurable
    · filter_upwards [hp] with r hr
      filter_upwards with w
      rw [norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_right (kernel_bound hr _) (norm_nonneg _)
    · exact (integrand_integrable hi hB z).norm
    · filter_upwards with w
      exact ((kernel_tendsto (z - w)).mono_left nhdsWithin_le_nhds).mul_const _
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hf.continuous
  have h₂ : Tendsto (fun r : ℝ => ∫ v, approx 1 v • f (z - r • v))
      (𝓝[>] 0) (𝓝 (mass • f z)) := by
    rw [mass, ← integral_smul_const]
    apply tendsto_integral_filter_of_dominated_convergence (fun v => ‖approx 1 v‖ * C)
    · filter_upwards with r
      have he : Continuous (fun v : ℂ => z - r • v) := by fun_prop
      exact ((approx_continuous zero_lt_one).smul (hf.continuous.comp he)).aestronglyMeasurable
    · filter_upwards with r
      filter_upwards with v
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
    · exact approx_integrable.norm.mul_const _
    · filter_upwards with v
      have h : Continuous (fun r : ℝ => approx 1 v • f (z - r • v)) := by
        have := hf.continuous
        fun_prop
      simpa using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  apply tendsto_nhds_unique h₁
  refine h₂.congr' ?_
  filter_upwards [hp] with r hr
  rw [integral_kernel_dbar hf hc hr, integral_approx_scale f hr]

end Hilbert16.CauchyGreen
end
end -- module Hilbert16.CauchyGreen.Compact

section -- module Hilbert16.CauchyGreen



/-! A uniformly bounded continuous correction to holomorphy for Lemma 6.6(i). -/

noncomputable section

namespace Hilbert16.CauchyGreen

open Set Complex MeasureTheory Filter Topology Metric

lemma exists_compact_localization {Ω : Set ℂ} {F : ℂ → ℂ} (ho : IsOpen Ω)
    (hF : ContDiffOn ℝ 1 F Ω) {z : ℂ} (hz : z ∈ Ω) :
    ∃ f : ℂ → ℂ, ContDiff ℝ 1 f ∧ HasCompactSupport f ∧ f =ᶠ[𝓝 z] F := by
  obtain ⟨r, hr, hsub⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hz)
  let b : ContDiffBump z := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  refine ⟨fun w => b w • F w, contDiff_iff_contDiffAt.mpr ?_, b.hasCompactSupport.smul_right, ?_⟩
  · intro w
    by_cases hw : w ∈ closedBall z r
    · exact b.contDiff.contDiffAt.smul (hF.contDiffAt (ho.mem_nhds (hsub hw)))
    apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hw] with v hv
    have hb : b v = 0 := b.zero_of_le_dist (le_of_not_ge hv)
    rw [hb, zero_smul]
  · filter_upwards [b.eventuallyEq_one] with w hw
    simp [hw]

/-- Subtraction of the normalized transform recovers holomorphy locally by the compact
Cauchy–Pompeiu formula. The difference of the two densities vanishes near the point. -/
lemma corrected_differentiableOn {Ω : Set ℂ} {F a : ℂ → ℂ} {B : ℝ}
    (ho : IsOpen Ω) (hF : ContDiffOn ℝ 1 F Ω)
    (hi : Integrable a) (hb : ∀ w, ‖a w‖ ≤ B) (ha : EqOn (dbar F) a Ω) :
    DifferentiableOn ℂ (fun w => F w - (mass : ℂ)⁻¹ * transform a w) Ω := by
  intro z hz
  obtain ⟨f, hf, hc, he⟩ := exists_compact_localization ho hF hz
  have hfi : Integrable (dbar f) :=
    (continuous_dbar hf).integrable_of_hasCompactSupport (compactSupport_dbar hc)
  obtain ⟨C, hC⟩ := (compactSupport_dbar hc).exists_bound_of_continuous (continuous_dbar hf)
  let d := fun w => dbar f w - a w
  have hd : ∀ w, ‖d w‖ ≤ C + B :=
    fun w => (norm_sub_le _ _).trans (add_le_add (hC w) (hb w))
  have hzero : ∀ᶠ w in 𝓝 z, d w = 0 := by
    filter_upwards [he.fderiv (𝕜 := ℝ), ho.mem_nhds hz] with w hw hm
    change dbar f w - a w = 0
    rw [← ha hm, dbar, dbar, hw, sub_self]
  have ht : DifferentiableAt ℂ (transform d) z :=
    transform_differentiableAt (hfi.sub hi) hd hzero
  apply DifferentiableAt.differentiableWithinAt
  apply (ht.const_mul (mass : ℂ)⁻¹).congr_of_eventuallyEq
  filter_upwards [he] with w hw
  rw [show transform d w = _ from transform_sub hfi hi hC hb w, mul_sub,
    compact_formula hf hc, real_smul, ← mul_assoc,
    inv_mul_cancel₀ (ofReal_ne_zero.mpr mass_pos.ne'), one_mul, hw]

/-- A single absolute constant controls the correction on the whole plane by the sup and
integral norms of the Wirtinger derivative on the open set. -/
theorem exists_correction :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (Ω : Set ℂ) (F : ℂ → ℂ) (B : ℝ),
      IsOpen Ω → ContDiffOn ℝ 1 F Ω → IntegrableOn (dbar F) Ω →
      0 ≤ B → (∀ z ∈ Ω, ‖dbar F z‖ ≤ B) →
      ∃ T : ℂ → ℂ, Continuous T ∧
        (∀ z, ‖T z‖ ≤ c * (B + ∫ z in Ω, ‖dbar F z‖)) ∧
        DifferentiableOn ℂ (fun z => F z - T z) Ω := by
  let k := ∫ w, nearKernel 1 w
  have hk : 0 ≤ k := integral_nonneg (nearKernel_nonneg 1)
  refine ⟨‖(mass : ℂ)⁻¹‖ * (k + 1), by positivity, ?_⟩
  intro Ω F B ho hf hi hB hb
  let a := Ω.indicator (dbar F)
  have hai : Integrable a := hi.integrable_indicator ho.measurableSet
  have hab (w : ℂ) : ‖a w‖ ≤ B := by
    by_cases hw : w ∈ Ω
    · simpa [a, hw] using hb w hw
    · simpa [a, hw] using hB
  refine ⟨fun z => (mass : ℂ)⁻¹ * transform a z, continuous_const.mul (transform_continuous hai hab),
    ?_, corrected_differentiableOn ho hf hai hab (fun _ hw => (indicator_of_mem hw _).symm)⟩
  intro z
  have he : (∫ w, ‖a w‖) = ∫ w in Ω, ‖dbar F w‖ := by
    simp only [a, norm_indicator_eq_indicator_norm, integral_indicator ho.measurableSet]
  rw [norm_mul, mul_assoc, ← he]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (transform_bound hai hab z).trans ?_
  have hn : 0 ≤ ∫ w, ‖a w‖ := integral_nonneg fun _ => norm_nonneg _
  change B * k + _ ≤ _
  nlinarith [mul_nonneg hk hn]

end Hilbert16.CauchyGreen
end
end -- module Hilbert16.CauchyGreen

section -- module Hilbert16.CauchyGreen.Cutoff



/-! A smooth cutoff inside the outer domain (§5.25, Step 3). -/

noncomputable section

namespace Hilbert16.CauchyGreen

open Set Complex Filter Topology Metric
open Real (smoothTransition)

/-- In the strip construction the arguments are the rescaled outer side coordinate
and the distance to the left boundary, with affine rescaling to the unit interval. -/
public def cutoff (Ω : Set ℂ) (g h : ℂ → ℝ) : ℂ → ℝ :=
  Ω.indicator fun z => smoothTransition (g z) * smoothTransition (h z)

variable {Ω : Set ℂ} {g h : ℂ → ℝ} {z : ℂ}

lemma cutoff_eq (hz : z ∈ Ω) :
    cutoff Ω g h z = smoothTransition (g z) * smoothTransition (h z) := indicator_of_mem hz _

lemma cutoff_eq_one (hz : z ∈ Ω) (hg : 1 ≤ g z) (hh : 1 ≤ h z) : cutoff Ω g h z = 1 := by
  rw [cutoff_eq hz, smoothTransition.one_of_one_le hg, smoothTransition.one_of_one_le hh, one_mul]

lemma cutoff_conj (ho : ∀ z ∈ Ω, conjCLE z ∈ Ω) (hg : ∀ z ∈ Ω, g (conjCLE z) = g z)
    (hh : ∀ z ∈ Ω, h (conjCLE z) = h z) (z : ℂ) : cutoff Ω g h (conjCLE z) = cutoff Ω g h z := by
  by_cases hz : z ∈ Ω
  · rw [cutoff_eq hz, cutoff_eq (ho z hz), hg z hz, hh z hz]
  have h' : conjCLE z ∉ Ω := fun h => hz (by simpa using ho _ h)
  rw [cutoff, indicator_of_notMem h', indicator_of_notMem hz]

lemma cutoff_support (ho : IsOpen Ω) (hg : ContinuousOn g (closure Ω))
    (hh : ContinuousOn h (closure Ω)) (hb : ∀ z ∈ frontier Ω, g z < 0 ∨ h z < 0) :
    tsupport (cutoff Ω g h) ⊆ Ω := by
  have hs : tsupport (cutoff Ω g h) ⊆
      (closure Ω ∩ g ⁻¹' Ici 0) ∩ (closure Ω ∩ h ⁻¹' Ici 0) := by
    refine closure_minimal ?_ ((hg.preimage_isClosed_of_isClosed isClosed_closure isClosed_Ici).inter
      (hh.preimage_isClosed_of_isClosed isClosed_closure isClosed_Ici))
    intro z hz
    change cutoff Ω g h z ≠ 0 at hz
    have hΩ : z ∈ Ω := by
      by_contra hn
      exact hz (indicator_of_notMem hn _)
    rw [cutoff_eq hΩ, mul_ne_zero_iff] at hz
    have hg' := lt_of_not_ge (mt smoothTransition.zero_of_nonpos hz.1)
    have hh' := lt_of_not_ge (mt smoothTransition.zero_of_nonpos hz.2)
    exact ⟨⟨subset_closure hΩ, hg'.le⟩, subset_closure hΩ, hh'.le⟩
  intro z hz
  obtain ⟨⟨hΩ, hg'⟩, _, hh'⟩ := hs hz
  by_contra hn
  rcases hb z (ho.frontier_eq.symm ▸ ⟨hΩ, hn⟩) with h | h
  · exact h.not_ge hg'
  · exact h.not_ge hh'

lemma cutoff_smooth {n : ℕ∞} (ho : IsOpen Ω) (hg : ContDiffOn ℝ n g Ω)
    (hh : ContDiffOn ℝ n h Ω) (hs : tsupport (cutoff Ω g h) ⊆ Ω) :
    ContDiff ℝ n (cutoff Ω g h) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ Ω
  · apply ((smoothTransition.contDiff.comp_contDiffOn hg).mul
      (smoothTransition.contDiff.comp_contDiffOn hh)).contDiffAt (ho.mem_nhds hz) |>.congr_of_eventuallyEq
    filter_upwards [ho.mem_nhds hz] with w hw using cutoff_eq hw
  exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp (mt (hs ·) hz))

private lemma transition_bound (n : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ t, ∀ i ≤ n, ‖iteratedFDeriv ℝ i smoothTransition t‖ ≤ B := by
  let M := fun t => ∑ i ∈ Finset.range (n + 1), ‖iteratedFDeriv ℝ i smoothTransition t‖
  have hc : Continuous M := by
    apply continuous_finsetSum
    intro i _
    exact (smoothTransition.contDiff (n := i)).continuous_iteratedFDeriv'.norm
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).bddAbove_image hc.continuousOn
  refine ⟨max 1 B, le_max_left _ _, fun t i hi => ?_⟩
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · refine le_trans ?_ ((hB (mem_image_of_mem M ht)).trans (le_max_right _ _))
    exact Finset.single_le_sum (f := fun j => ‖iteratedFDeriv ℝ j smoothTransition t‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  rcases eq_or_ne i 0 with rfl | hi'
  · rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (smoothTransition.nonneg _)]
    exact (smoothTransition.le_one _).trans (le_max_left _ _)
  obtain ⟨c, he⟩ : ∃ c, smoothTransition =ᶠ[𝓝 t] fun _ => c := by
    rcases not_and_or.mp ht with h | h
    · refine ⟨0, ?_⟩
      filter_upwards [eventually_lt_nhds (lt_of_not_ge h)] with w hw using
        smoothTransition.zero_of_nonpos hw.le
    · refine ⟨1, ?_⟩
      filter_upwards [eventually_gt_nhds (lt_of_not_ge h)] with w hw using
        smoothTransition.one_of_one_le hw.le
  rw [(he.iteratedFDeriv ℝ i).eq_of_nhds, iteratedFDeriv_const_of_ne hi']
  simp

lemma jet_smul_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℂ → E}
    {A B : ℝ} {n j : ℕ} (ho : IsOpen Ω) (hz : z ∈ Ω)
    (hg : ContDiffOn ℝ n g Ω) (hf : ContDiffOn ℝ n f Ω) (hj : j ≤ n)
    (ha : ∀ i ≤ j, ‖iteratedFDeriv ℝ i g z‖ ≤ A)
    (hb : ∀ i ≤ j, ‖iteratedFDeriv ℝ i f z‖ ≤ B) :
    ‖iteratedFDeriv ℝ j (fun x => g x • f x) z‖ ≤ (2 : ℝ) ^ j * A * B := by
  have hA := (norm_nonneg _).trans (ha j le_rfl)
  have he := norm_iteratedFDerivWithin_smul_le hg hf ho.uniqueDiffOn hz (n := j) (by exact_mod_cast hj)
  rw [iteratedFDerivWithin_of_isOpen j ho hz] at he
  refine he.trans ?_
  have hh : (2 : ℝ) ^ j = ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) := by
    exact_mod_cast (Nat.sum_range_choose j).symm
  rw [hh, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have h : i ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [iteratedFDerivWithin_of_isOpen i ho hz, iteratedFDerivWithin_of_isOpen (j - i) ho hz]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (ha i h) (by positivity))
    (hb _ (Nat.sub_le _ _)) (norm_nonneg _) (by positivity)

private lemma transition_comp_bound {n : ℕ} (ho : IsOpen Ω) (hz : z ∈ Ω)
    (hg : ContDiffOn ℝ n g Ω) {A B : ℝ} (hA : 1 ≤ A) (hB : 1 ≤ B)
    (h : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i g z‖ ≤ A)
    (hb : ∀ t, ∀ i ≤ n, ‖iteratedFDeriv ℝ i smoothTransition t‖ ≤ B)
    (j : ℕ) (hj : j ≤ n) :
    ‖iteratedFDeriv ℝ j (smoothTransition ∘ g) z‖ ≤ (n.factorial : ℝ) * B * A ^ n := by
  rw [← iteratedFDerivWithin_of_isOpen j ho hz]
  calc
    _ ≤ (j.factorial : ℝ) * B * A ^ j := by
      refine norm_iteratedFDerivWithin_comp_le smoothTransition.contDiff.contDiffOn hg
        (by exact_mod_cast hj) uniqueDiffOn_univ ho.uniqueDiffOn (mapsTo_univ _ _) hz ?_ ?_
      · intro i hi
        rw [iteratedFDerivWithin_univ]
        exact hb _ i (hi.trans hj)
      · intro i hi hi'
        rw [iteratedFDerivWithin_of_isOpen i ho hz]
        exact (h i hi (hi'.trans hj)).trans (le_self_pow₀ hA (by omega))
    _ ≤ _ := by gcongr

/-- The transition costs a fixed polynomial in the derivatives of its arguments. -/
theorem cutoff_derivatives (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {Ω : Set ℂ} {g h : ℂ → ℝ} {z : ℂ} {A : ℝ}, IsOpen Ω → z ∈ Ω →
      ContDiffOn ℝ n g Ω → ContDiffOn ℝ n h Ω → 1 ≤ A →
      (∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i g z‖ ≤ A) →
      (∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i h z‖ ≤ A) →
      ∀ i ≤ n, ‖iteratedFDeriv ℝ i (cutoff Ω g h) z‖ ≤ C * A ^ (2 * n) := by
  obtain ⟨B, hB, hb⟩ := transition_bound n
  refine ⟨2 ^ n * ((n.factorial : ℝ) * B) ^ 2, by positivity, ?_⟩
  intro Ω g h z A ho hz hg hh hA h₁ h₂ i hi
  have he : cutoff Ω g h =ᶠ[𝓝 z] fun x => smoothTransition (g x) • smoothTransition (h x) := by
    filter_upwards [ho.mem_nhds hz] with x hx using cutoff_eq hx
  rw [(he.iteratedFDeriv ℝ i).eq_of_nhds]
  refine (jet_smul_real ho hz (smoothTransition.contDiff.comp_contDiffOn hg)
    (smoothTransition.contDiff.comp_contDiffOn hh) hi
    (fun j hj => transition_comp_bound ho hz hg hA hB h₁ hb j (hj.trans hi))
    (fun j hj => transition_comp_bound ho hz hh hA hB h₂ hb j (hj.trans hi))).trans ?_
  rw [two_mul, pow_add]
  calc
    _ ≤ 2 ^ n * ((n.factorial : ℝ) * B * A ^ n) * ((n.factorial : ℝ) * B * A ^ n) := by
      gcongr
      norm_num
    _ = _ := by ring

end Hilbert16.CauchyGreen
end
end -- module Hilbert16.CauchyGreen.Cutoff

section -- module Hilbert16.CauchyGreen.Mixed



/-! Mixed real derivatives from vertical derivatives and Wirtinger defects
(§5.25, Step 1). -/

noncomputable section

namespace Hilbert16.CauchyGreen

open Set Complex Filter Topology

public def direction (v : ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ := fderiv ℝ f z v

variable {f : ℂ → ℂ} {z : ℂ} {n : ℕ}

lemma direction_contDiffAt (h : ContDiffAt ℝ (n + 1) f z) (v : ℂ) :
    ContDiffAt ℝ n (direction v f) z :=
  (h.fderiv_right le_rfl).clm_apply contDiffAt_const

lemma dbar_contDiffAt (h : ContDiffAt ℝ (n + 1) f z) : ContDiffAt ℝ n (dbar f) z := by
  have hd : ContDiffAt ℝ n (fderiv ℝ f) z := h.fderiv_right le_rfl
  unfold dbar
  simp only [div_eq_mul_inv]
  fun_prop

lemma direction_apply (h : ContDiffAt ℝ (n + 1) f z) (v : Fin n → ℂ) (a : ℂ) :
    iteratedFDeriv ℝ n (direction a f) z v = iteratedFDeriv ℝ n (fderiv ℝ f) z v a := by
  let L := ContinuousLinearMap.apply ℝ ℂ a
  change iteratedFDeriv ℝ n (L ∘ fderiv ℝ f) z v = _
  rw [L.iteratedFDeriv_comp_left (h.fderiv_right le_rfl) le_rfl]
  rfl

lemma direction_eq (f : ℂ → ℂ) (a : ℂ) :
    direction a f = (-I * a) • direction I f + (2 * (a.re : ℂ)) • dbar f := by
  funext z
  have h : a = a.re • (1 : ℂ) + a.im • I := by simp
  change fderiv ℝ f z a = (-I * a) * fderiv ℝ f z I + (2 * (a.re : ℂ)) * dbar f z
  nth_rw 1 [h]
  rw [map_add, map_smul, map_smul, real_smul, real_smul, dbar]
  have he : -I * a = (a.im : ℂ) - (a.re : ℂ) * I := by
    nth_rw 1 [h]
    rw [real_smul, real_smul]
    linear_combination -(a.im : ℂ) * I_mul_I
  rw [he]
  ring

lemma dbar_direction (h : ContDiffAt ℝ 2 f z) (v : ℂ) :
    dbar (direction v f) z = direction v (dbar f) z := by
  have hs := h.isSymmSndFDerivAt (by simp)
  have hf : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (h.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  let L := fun t : ℂ => ContinuousLinearMap.apply ℝ ℂ t
  let A := (2 : ℂ)⁻¹ • (L 1 + I • L I)
  have ha : dbar f = A ∘ fderiv ℝ f := by
    ext t
    simp [dbar, A, L, div_eq_mul_inv, mul_comm, mul_add]
  have hd : direction v f = L v ∘ fderiv ℝ f := rfl
  rw [hd, ha, dbar, direction, ((L v).hasFDerivAt.comp z hf.hasFDerivAt).fderiv,
    (A.hasFDerivAt.comp z hf.hasFDerivAt).fderiv]
  change (fderiv ℝ (fderiv ℝ f) z 1 v + I * fderiv ℝ (fderiv ℝ f) z I v) / 2 =
    (2 : ℂ)⁻¹ * (fderiv ℝ (fderiv ℝ f) z v 1 + I * fderiv ℝ (fderiv ℝ f) z v I)
  rw [hs 1 v, hs I v, div_eq_mul_inv, mul_comm]

lemma reduce_mixed (h : ContDiffAt ℝ (n + 1) f z) :
    ‖iteratedFDeriv ℝ (n + 1) f z‖ ≤
      ‖iteratedFDeriv ℝ n (direction I f) z‖ + 2 * ‖iteratedFDeriv ℝ n (dbar f) z‖ := by
  have h₁ := direction_contDiffAt h I
  have h₂ := dbar_contDiffAt h
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro v
  let a := v (Fin.last n)
  let u := Fin.init v
  have hs₁ : ContDiffAt ℝ n ((-I * a) • direction I f) z := h₁.const_smul (-I * a)
  have hs₂ : ContDiffAt ℝ n ((2 * (a.re : ℂ)) • dbar f) z := h₂.const_smul (2 * (a.re : ℂ))
  rw [iteratedFDeriv_succ_apply_right, ← direction_apply h, direction_eq f a,
    iteratedFDeriv_add_apply hs₁ hs₂,
    iteratedFDeriv_const_smul_apply h₁, iteratedFDeriv_const_smul_apply h₂,
    add_apply, smul_apply, smul_apply, Fin.prod_univ_castSucc]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_smul, norm_mul, norm_neg, norm_I, one_mul, norm_real, Real.norm_eq_abs]
  have h₃ := (iteratedFDeriv ℝ n (direction I f) z).le_opNorm u
  have h₄ := (iteratedFDeriv ℝ n (dbar f) z).le_opNorm u
  calc
    _ ≤ ‖a‖ * (‖iteratedFDeriv ℝ n (direction I f) z‖ * ∏ i, ‖u i‖) +
        2 * ‖a‖ * (‖iteratedFDeriv ℝ n (dbar f) z‖ * ∏ i, ‖u i‖) := by
      gcongr
      · norm_num
      · exact abs_re_le_norm _
    _ = _ := by unfold a u Fin.init; ring

/-- Operator norm bound using only the pure vertical derivative and the lower
order derivatives of the defect. -/
theorem mixed_bound (h : ContDiffAt ℝ (n + 1) f z) :
    ‖iteratedFDeriv ℝ (n + 1) f z‖ ≤
      ‖iteratedFDeriv ℝ (n + 1) f z (fun _ => I)‖ +
      2 * ((n : ℝ) + 1) * ‖iteratedFDeriv ℝ n (dbar f) z‖ := by
  induction n generalizing f with
  | zero => simpa [direction] using reduce_mixed h
  | succ n ih =>
    have hdir : ContDiffAt ℝ (n + 1) (direction I f) z := by
      simpa only [Nat.cast_succ] using direction_contDiffAt h I
    have hD : ContDiffAt ℝ (n + 1) (dbar f) z := by
      simpa only [Nat.cast_succ] using dbar_contDiffAt h
    have h₂ : ContDiffAt ℝ 2 f z := h.of_le (by exact_mod_cast (show 2 ≤ n + 1 + 1 by omega))
    have he : dbar (direction I f) =ᶠ[𝓝 z] direction I (dbar f) := by
      filter_upwards [h₂.eventually (by simp)] with w hw using dbar_direction hw I
    have hs := ih hdir
    rw [(he.iteratedFDeriv ℝ n).eq_of_nhds] at hs
    have hd : ‖iteratedFDeriv ℝ n (direction I (dbar f)) z‖ ≤ ‖iteratedFDeriv ℝ (n + 1) (dbar f) z‖ := by
      unfold direction
      simpa only [norm_I, one_mul, norm_iteratedFDeriv_fderiv] using
        norm_iteratedFDeriv_clm_apply_const (c := I) (n := n) (hD.fderiv_right le_rfl) le_rfl
    have hv : iteratedFDeriv ℝ (n + 1) (direction I f) z (fun _ => I) =
        iteratedFDeriv ℝ (n + 1 + 1) f z (fun _ => I) := by
      rw [direction_apply h, iteratedFDeriv_succ_apply_right (f := f)]
      rfl
    rw [hv] at hs
    have hb := mul_le_mul_of_nonneg_left hd (show 0 ≤ 2 * ((n : ℝ) + 1) by positivity)
    rw [Nat.cast_succ]
    linarith [reduce_mixed h]

end Hilbert16.CauchyGreen
end
end -- module Hilbert16.CauchyGreen.Mixed

section -- module Hilbert16.CauchyGreen.Mass



/-! Normalization of the Cauchy integral with respect to planar Lebesgue measure. -/

namespace Hilbert16.CauchyGreen

open Set Complex MeasureTheory Filter Topology Metric

lemma radial (g : ℝ → ℝ) :
    (∫ z : ℂ, g ‖z‖) = 2 * Real.pi * ∫ x in Ioi (0 : ℝ), x * g x := by
  rw [integral_fun_norm_addHaar volume g, finrank_real_complex]
  simp [Measure.real, Complex.volume_ball, nsmul_eq_mul, mul_assoc]

lemma nearKernel_integral_one : (∫ z, nearKernel 1 z) = 2 * Real.pi := by
  let g := (Iic (1 : ℝ)).indicator (fun x => x⁻¹)
  have he (z : ℂ) : nearKernel 1 z = g ‖z‖ := by
    classical
    simp [nearKernel, g, indicator_apply]
  simp_rw [he, radial g]
  have h : (∫ x in Ioi (0 : ℝ), x * g x) = ∫ x in Ioi (0 : ℝ), (Iic 1).indicator (fun _ => (1 : ℝ)) x := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    have hn : x ≠ 0 := ne_of_gt hx
    by_cases hy : x ∈ Iic (1 : ℝ) <;> simp [g, hy, hn]
  rw [h, integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
    Iic_inter_Ioi, setIntegral_const]
  simp

theorem mass_eq_pi : mass = Real.pi := by
  let g := fun x : ℝ => 1 / (1 + x ^ 2) ^ 2
  let f := fun x : ℝ => -(1 + x ^ 2)⁻¹ / 2
  have he (z : ℂ) : approx 1 z = g ‖z‖ := by simp [approx, g]
  have hd (x : ℝ) : HasDerivAt f (x * g x) x := by
    have hn : 1 + x ^ 2 ≠ 0 := by positivity
    have h := (((((hasDerivAt_id' x).pow 2).const_add 1).inv hn).neg).div_const 2
    have h' : HasDerivAt f (-(-(↑(2 : ℕ) * x ^ (2 - 1) * 1) / (1 + x ^ 2) ^ 2) / 2) x := by simpa [f] using h
    refine h'.congr_deriv ?_
    dsimp only [g]
    ring
  have ht : Tendsto f atTop (𝓝 0) := by
    have h : Tendsto (fun x : ℝ => 1 + x ^ 2) atTop atTop :=
      tendsto_atTop_mono (fun _ => le_add_of_nonneg_left zero_le_one)
        (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0))
    simpa [f] using (tendsto_inv_atTop_zero.comp h).neg.div_const 2
  have hi : (∫ x in Ioi (0 : ℝ), x * g x) = 0 - f 0 :=
    integral_Ioi_of_hasDerivAt_of_nonneg' (fun x _ => hd x)
      (fun x hx => mul_nonneg (le_of_lt hx) (by unfold g; positivity)) ht
  unfold mass
  simp_rw [he, radial g, hi]
  norm_num [f]
  ring

end Hilbert16.CauchyGreen
end -- module Hilbert16.CauchyGreen.Mass

section -- module Hilbert16.Maximum.Envelope



/-! An L¹ majorant on the semi-infinite strip of Hypothesis 6.5. -/

open Complex Filter MeasureTheory Set

namespace Hilbert16.Maximum

public noncomputable def envelope (b w : ℝ) (z : ℂ) : ℝ :=
  (Ioi b).indicator (fun x => Real.exp (-x)) z.re *
    (Ioo (-w/2) (w/2)).indicator (fun _ => 1) z.im

theorem integrable_envelope (b w : ℝ) : Integrable (envelope b w) := by
  have h₁ := (integrableOn_exp_neg_Ioi b).integrable_indicator measurableSet_Ioi
  have h₂ : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Ioo (-w/2) (w/2)) :=
    integrableOn_const (by simp)
  have h := h₁.mul_prod (h₂.integrable_indicator measurableSet_Ioo)
  exact (volume_preserving_equiv_real_prod.integrable_comp_emb
    measurableEquivRealProd.measurableEmbedding).mpr h

theorem integral_envelope (b w : ℝ) (hw : 0 ≤ w) :
    ∫ z, envelope b w z = Real.exp (-b) * w := by
  let f := (Ioi b).indicator (fun x => Real.exp (-x))
  let g := (Ioo (-w/2) (w/2)).indicator (fun _ => (1:ℝ))
  change (∫ z : ℂ, (fun p : ℝ × ℝ => f p.1 * g p.2) (measurableEquivRealProd z)) = _
  rw [volume_preserving_equiv_real_prod.integral_comp measurableEquivRealProd.measurableEmbedding
    (fun p : ℝ × ℝ => f p.1 * g p.2)]
  change (∫ z : ℝ × ℝ, f z.1 * g z.2 ∂volume.prod volume) = _
  rw [integral_prod_mul]
  unfold f g
  rw [integral_indicator measurableSet_Ioi, integral_indicator measurableSet_Ioo, integral_exp_neg_Ioi,
    setIntegral_const, Real.volume_real_Ioo, smul_eq_mul, mul_one,
    show w/2 - -w/2 = w by ring, max_eq_left hw]

theorem envelope_nonneg (b w : ℝ) (z : ℂ) : 0 ≤ envelope b w z := by
  unfold envelope
  exact mul_nonneg (indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _)
    (indicator_nonneg (fun _ _ => zero_le_one) _)

theorem envelope_eq {b w : ℝ} {z : ℂ} (hb : b < z.re) (hw : |z.im| < w/2) :
    envelope b w z = Real.exp (-z.re) := by
  unfold envelope
  have h₁ : z.re ∈ Ioi b := hb
  have h₂ : z.im ∈ Ioo (-w/2) (w/2) := by simpa only [mem_Ioo, neg_div] using abs_lt.mp hw
  rw [indicator_of_mem h₁, indicator_of_mem h₂, mul_one]

theorem integrable_strip {Ω : Set ℂ} {b w K : ℝ} {a : ℂ → ℂ}
    (ho : IsOpen Ω) (hw : 0 ≤ w) (hs : ∀ z ∈ Ω, b < z.re ∧ |z.im| < w/2)
    (ha : ContinuousOn a Ω) (hK : 0 ≤ K) (hb : ∀ z ∈ Ω, ‖a z‖ ≤ K * Real.exp (-z.re)) :
    IntegrableOn a Ω ∧ (∫ z in Ω, ‖a z‖) ≤ K * Real.exp (-b) * w := by
  have hg := (integrable_envelope b w).const_mul K
  have h (z : ℂ) (hz : z ∈ Ω) : ‖a z‖ ≤ K * envelope b w z := by
    rw [envelope_eq (hs z hz).1 (hs z hz).2]
    exact hb z hz
  have hi : IntegrableOn a Ω := hg.integrableOn.mono' (ha.aestronglyMeasurable ho.measurableSet)
    ((ae_restrict_mem ho.measurableSet).mono h)
  refine ⟨hi, ?_⟩
  calc
    _ ≤ ∫ z in Ω, K * envelope b w z := setIntegral_mono_on hi.norm hg.integrableOn ho.measurableSet h
    _ ≤ ∫ z, K * envelope b w z := setIntegral_le_integral hg
      (.of_forall fun z => mul_nonneg hK (envelope_nonneg _ _ z))
    _ = _ := by rw [integral_const_mul, integral_envelope _ _ hw, mul_assoc]

end Hilbert16.Maximum
end -- module Hilbert16.Maximum.Envelope

section -- module Hilbert16.CauchyGreen.Strip



/-! Estimates for Cauchy transforms on half-strips. We allow a vector-valued density
to include Fréchet derivatives. -/

noncomputable section

namespace Hilbert16.CauchyGreen

open Set Complex MeasureTheory Filter Topology Metric Maximum

lemma envelope_eq_zero {b w : ℝ} {z : ℂ} (h : ¬ (b < z.re ∧ |z.im| < w / 2)) :
    envelope b w z = 0 := by
  unfold envelope
  rcases not_and_or.mp h with h | h
  · rw [indicator_of_notMem (show z.re ∉ Ioi b from h), zero_mul]
  · have he : z.im ∉ Ioo (-w/2) (w/2) := by simpa only [mem_Ioo, neg_div, ← abs_lt] using h
    rw [indicator_of_notMem he, mul_zero]

lemma envelope_le (b w : ℝ) (z : ℂ) :
    envelope b w z ≤ Real.exp (-b) ∧ envelope b w z ≤ Real.exp (-z.re) := by
  by_cases h : b < z.re ∧ |z.im| < w / 2
  · rw [envelope_eq h.1 h.2]
    exact ⟨Real.exp_le_exp.mpr (neg_le_neg h.1.le), le_rfl⟩
  · rw [envelope_eq_zero h]
    exact ⟨(Real.exp_pos _).le, (Real.exp_pos _).le⟩

lemma envelope_shift (b w : ℝ) {x z : ℂ} (h : ‖x - z‖ < 1) :
    envelope b w x ≤ Real.exp 1 * envelope (b - 1) (w + 2) z := by
  by_cases hx : b < x.re ∧ |x.im| < w / 2
  · have hr := abs_lt.mp ((abs_re_le_norm (x - z)).trans_lt h)
    have hi := abs_lt.mp ((abs_im_le_norm (x - z)).trans_lt h)
    simp only [sub_re, sub_im] at hr hi
    have hb : b - 1 < z.re := by linarith [hx.1]
    have hw : |z.im| < (w + 2) / 2 := by
      rw [abs_lt]
      obtain ⟨_, _⟩ := abs_lt.mp hx.2
      constructor <;> linarith
    rw [envelope_eq hx.1 hx.2, envelope_eq hb hw, ← Real.exp_add, Real.exp_le_exp]
    linarith
  · rw [envelope_eq_zero hx]
    exact mul_nonneg (Real.exp_pos _).le (envelope_nonneg _ _ _)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]

/-- The normalization of Lemma 5.24, in variables suited to differentiation. -/
public def correction (a : ℂ → E) (z : ℂ) : E := Real.pi⁻¹ • ∫ v : ℂ, v⁻¹ • a (z - v)

lemma correction_eq (a : ℂ → ℂ) (z : ℂ) :
    correction a z = (mass : ℂ)⁻¹ * transform a z := by
  rw [mass_eq_pi, correction, transform, real_smul, ofReal_inv,
    ← integral_sub_left_eq_self (fun w : ℂ => (z - w)⁻¹ * a w) volume z]
  simp only [sub_sub_cancel, smul_eq_mul]

omit [NormedSpace ℝ E] in
lemma kernel_estimate {A M r : ℝ} (hr : 0 < r) {u : E} {v : ℂ}
    (hA : ‖v‖ ≤ r → ‖u‖ ≤ A) (hM : ‖u‖ ≤ M) :
    ‖v⁻¹ • u‖ ≤ A * nearKernel r v + r⁻¹ * M := by
  rw [norm_smul, norm_inv]
  have h := (norm_nonneg u).trans hM
  by_cases hv : v ∈ closedBall 0 r
  · rw [nearKernel, indicator_of_mem hv, mul_comm]
    exact (mul_le_mul_of_nonneg_right (hA (mem_closedBall_zero_iff.mp hv)) (by positivity)).trans
      (le_add_of_nonneg_right (by positivity))
  · rw [nearKernel, indicator_of_notMem hv, mul_zero, zero_add]
    have hl : r ≤ ‖v‖ := le_of_not_ge fun hh => hv (mem_closedBall_zero_iff.mpr hh)
    gcongr

variable {a : ℂ → E} {b w K : ℝ}

omit [NormedSpace ℝ E] in
/-- A common integrable majorant when the observation point ranges over a unit ball. -/
lemma exists_dominating (hK : 0 ≤ K) (ha : ∀ x, ‖a x‖ ≤ K * envelope b w x) (z : ℂ) :
    ∃ d : ℂ → ℝ, Integrable d ∧ ∀ v, ∀ x ∈ ball z 1, ‖v⁻¹ • a (x - v)‖ ≤ d v := by
  let d := fun v => K * Real.exp (-b) * nearKernel 1 v +
    (K * Real.exp 1) * envelope (b - 1) (w + 2) (z - v)
  refine ⟨d, ((nearKernel_integrable 1).const_mul _).add
    (((integrable_envelope _ _).comp_sub_left z).const_mul _), ?_⟩
  intro v x hx
  have h₁ : ‖a (x - v)‖ ≤ K * Real.exp (-b) :=
    (ha _).trans (mul_le_mul_of_nonneg_left (envelope_le _ _ _).1 hK)
  have hd : ‖(x - v) - (z - v)‖ < 1 := by simpa [dist_eq_norm] using mem_ball.mp hx
  have h₂ := (ha (x - v)).trans (mul_le_mul_of_nonneg_left (envelope_shift b w hd) hK)
  simpa only [d, inv_one, one_mul, mul_assoc] using
    kernel_estimate (v := v) zero_lt_one (fun _ => h₁) h₂

lemma correction_norm_le {r A : ℝ} (hw : 0 ≤ w) (hr : 0 < r)
    (ha : ∀ x, ‖a x‖ ≤ K * envelope b w x) {z : ℂ}
    (hA : ∀ v : ℂ, ‖v‖ ≤ r → ‖a (z - v)‖ ≤ A) :
    ‖correction a z‖ ≤ 2 * r * A + r⁻¹ * K * Real.exp (-b) * w / Real.pi := by
  have h₁ := (nearKernel_integrable r).const_mul A
  have h₂ := (((integrable_envelope b w).comp_sub_left z).const_mul K).const_mul r⁻¹
  have h : ‖∫ v : ℂ, v⁻¹ • a (z - v)‖ ≤
      ∫ v, A * nearKernel r v + r⁻¹ * (K * envelope b w (z - v)) :=
    norm_integral_le_of_norm_le (h₁.add h₂)
      (Eventually.of_forall fun v => kernel_estimate hr (hA v) (ha (z - v)))
  rw [integral_add h₁ h₂, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_sub_left_eq_self, integral_envelope _ _ hw, integral_nearKernel hr,
    nearKernel_integral_one] at h
  rw [correction, norm_smul, Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
  field_simp

theorem correction_bound (hw : 0 ≤ w) (hK : 0 ≤ K)
    (ha : ∀ x, ‖a x‖ ≤ K * envelope b w x) (z : ℂ) :
    ‖correction a z‖ ≤ (2 + w / Real.pi) * K * Real.exp (-b) := by
  have hh : ∀ v : ℂ, ‖v‖ ≤ 1 → ‖a (z - v)‖ ≤ K * Real.exp (-b) :=
    fun _ _ => (ha _).trans (mul_le_mul_of_nonneg_left (envelope_le _ _ _).1 hK)
  refine (correction_norm_le hw zero_lt_one ha hh).trans_eq ?_
  ring

/-- Uniform in the imaginary coordinate. -/
theorem correction_tendsto (hw : 0 ≤ w) (hK : 0 ≤ K)
    (ha : ∀ x, ‖a x‖ ≤ K * envelope b w x) :
    Tendsto (correction a) (comap Complex.re atTop) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have ht : Tendsto (fun r : ℝ => r⁻¹ * K * Real.exp (-b) * w / Real.pi) atTop (𝓝 0) := by
    simpa using (((tendsto_inv_atTop_zero.mul_const K).mul_const (Real.exp (-b))).mul_const w).div_const Real.pi
  obtain ⟨r, hr, hsmall⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (ht.eventually_lt_const (half_pos hε))).exists
  have ht' : Tendsto (fun z : ℂ => 2 * r * (K * (Real.exp r * Real.exp (-z.re))))
      (comap Complex.re atTop) (𝓝 0) := by
    have h : Tendsto (fun z : ℂ => Real.exp (-z.re)) (comap Complex.re atTop) (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_comap
    simpa using ((h.const_mul (Real.exp r)).const_mul K).const_mul (2 * r)
  filter_upwards [ht'.eventually_lt_const (half_pos hε)] with z hz
  have hh (v : ℂ) (hv : ‖v‖ ≤ r) : ‖a (z - v)‖ ≤ K * (Real.exp r * Real.exp (-z.re)) := by
    refine (ha _).trans (mul_le_mul_of_nonneg_left ((envelope_le _ _ _).2.trans ?_) hK)
    rw [← Real.exp_add, Real.exp_le_exp, sub_re]
    linarith [le_abs_self v.re, abs_re_le_norm v]
  rw [dist_zero_right]
  linarith [correction_norm_le hw hr ha hh]

theorem correction_conj {a : ℂ → ℂ} (ha : ∀ z, a (conjCLE z) = conjCLE (a z)) (z : ℂ) :
    correction a (conjCLE z) = conjCLE (correction a z) := by
  rw [correction, correction, map_smul]
  congr 1
  have h := conjLIE.measurePreserving.integral_comp conjLIE.toHomeomorph.measurableEmbedding
    (fun v : ℂ => v⁻¹ • a (conjCLE z - v))
  rw [← h, conjCLE_apply (∫ v : ℂ, v⁻¹ • a (z - v)), ← integral_conj]
  apply integral_congr_ae
  filter_upwards with v
  change (conjCLE v)⁻¹ • a (conjCLE z - conjCLE v) = _
  rw [← map_sub, ha]
  simp

end Hilbert16.CauchyGreen
end
end -- module Hilbert16.CauchyGreen.Strip

section -- module Hilbert16.CauchyGreen.Derivatives



/-! Differentiation of the corrected function in Lemma 5.24. -/

noncomputable section

namespace Hilbert16.CauchyGreen

open Set Complex MeasureTheory Filter Topology Metric Maximum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  {a : ℂ → E} {b w K L : ℝ}

omit [NormedSpace ℝ E] in
lemma correction_integrable (hK : 0 ≤ K) (ha : ∀ x, ‖a x‖ ≤ K * envelope b w x)
    (hc : Continuous a) (z : ℂ) : Integrable (fun v : ℂ => v⁻¹ • a (z - v)) := by
  obtain ⟨d, hi, hb⟩ := exists_dominating hK ha z
  refine hi.mono' ?_ (.of_forall fun v => hb v z (mem_ball_self zero_lt_one))
  exact measurable_id.inv.aestronglyMeasurable.smul
    (hc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable

lemma correction_continuous (hK : 0 ≤ K) (ha : ∀ x, ‖a x‖ ≤ K * envelope b w x)
    (hc : Continuous a) : Continuous (correction a) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  obtain ⟨d, hi, hb⟩ := exists_dominating hK ha z
  refine ContinuousAt.const_smul ?_ Real.pi⁻¹
  apply continuousAt_of_dominated (.of_forall fun x => (correction_integrable hK ha hc x).1)
    _ hi
  · filter_upwards with v
    fun_prop
  · filter_upwards [ball_mem_nhds z zero_lt_one] with x hx
    exact .of_forall fun v => hb v x hx

variable [SMulCommClass ℝ ℂ E]

/-- The integrands are dominated locally in the observation point, using a widened strip. -/
theorem hasFDerivAt_correction (hK : 0 ≤ K) (ha : ∀ x, ‖a x‖ ≤ K * envelope b w x)
    (hL : 0 ≤ L) (hd : ∀ x, ‖fderiv ℝ a x‖ ≤ L * envelope b w x)
    (hc : ContDiff ℝ 1 a) (z : ℂ) :
    HasFDerivAt (correction a) (correction (fderiv ℝ a) z) z := by
  obtain ⟨d, hi, hb⟩ := exists_dominating hL hd z
  have hf (x v : ℂ) : HasFDerivAt (fun y : ℂ => v⁻¹ • a (y - v)) (v⁻¹ • fderiv ℝ a (x - v)) x := by
    have h := ((hc.differentiable one_ne_zero (x - v)).hasFDerivAt.comp x
      ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const v)).const_smul v⁻¹
    rw [ContinuousLinearMap.comp_id] at h
    exact h
  have h := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun x v : ℂ => v⁻¹ • a (x - v)) (F' := fun x v : ℂ => v⁻¹ • fderiv ℝ a (x - v))
    (ball_mem_nhds z zero_lt_one)
    (.of_forall fun x => (correction_integrable hK ha hc.continuous x).1)
    (correction_integrable hK ha hc.continuous z)
    (correction_integrable hL hd (hc.continuous_fderiv one_ne_zero) z).1
    (.of_forall hb) hi (.of_forall fun v x _ => hf x v)
  exact h.const_smul Real.pi⁻¹

/-- Bounds in operator norm imply the corresponding bounds on all unit directions.
No larger constant is introduced at any derivative order. -/
theorem correction_derivatives {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedSpace ℂ V] [SMulCommClass ℝ ℂ V] {a : ℂ → V}
    (n : ℕ) (hw : 0 ≤ w) {M : ℕ → ℝ}
    (hM : ∀ j ≤ n, 0 ≤ M j) (hc : ContDiff ℝ n a)
    (ha : ∀ j ≤ n, ∀ z, ‖iteratedFDeriv ℝ j a z‖ ≤ M j * envelope b w z) :
    ContDiff ℝ n (correction a) ∧ ∀ j ≤ n,
      (∀ z, ‖iteratedFDeriv ℝ j (correction a) z‖ ≤ (2 + w / Real.pi) * M j * Real.exp (-b)) ∧
      Tendsto (fun z => ‖iteratedFDeriv ℝ j (correction a) z‖) (comap Complex.re atTop) (𝓝 0) := by
  have hK := hM 0 (Nat.zero_le _)
  have h₀ : ∀ z, ‖a z‖ ≤ M 0 * envelope b w z := by
    simpa only [norm_iteratedFDeriv_zero] using ha 0 (Nat.zero_le _)
  have hh : (∀ z, ‖iteratedFDeriv ℝ 0 (correction a) z‖ ≤
      (2 + w / Real.pi) * M 0 * Real.exp (-b)) ∧
      Tendsto (fun z => ‖iteratedFDeriv ℝ 0 (correction a) z‖) (comap Complex.re atTop) (𝓝 0) := by
    simp only [norm_iteratedFDeriv_zero]
    exact ⟨correction_bound hw hK h₀, by simpa using (correction_tendsto hw hK h₀).norm⟩
  cases n with
  | zero =>
    refine ⟨contDiff_zero.mpr (correction_continuous hK h₀ hc.continuous), ?_⟩
    intro j hj
    rw [Nat.eq_zero_of_le_zero hj]
    exact hh
  | succ n =>
    have hc₁ : ContDiff ℝ 1 a := hc.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n))
    have h₁ : ∀ z, ‖fderiv ℝ a z‖ ≤ M 1 * envelope b w z := by
      simpa only [norm_iteratedFDeriv_one] using ha 1 (by omega)
    have hd (z) := hasFDerivAt_correction hK h₀ (hM 1 (by omega)) h₁ hc₁ z
    have he : fderiv ℝ (correction a) = correction (fderiv ℝ a) := funext fun z => (hd z).fderiv
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv] at hc ⊢
    obtain ⟨hs, hb⟩ := correction_derivatives n hw (a := fderiv ℝ a)
      (M := fun j => M (j + 1)) (fun j hj => hM _ (by omega)) hc.2.2 (by
        intro j hj z
        rw [norm_iteratedFDeriv_fderiv]
        exact ha _ (by omega) z)
    refine ⟨⟨fun z => (hd z).differentiableAt, by simp, he.symm ▸ hs⟩, ?_⟩
    rintro (_ | j) hj
    · exact hh
    · simpa only [← he, norm_iteratedFDeriv_fderiv] using hb j (by omega)
termination_by n

end Hilbert16.CauchyGreen
end
end -- module Hilbert16.CauchyGreen.Derivatives

section -- module Hilbert16.CauchyGreen.Dir



/-! Cauchy transforms commute with ordered hpartial derivatives. -/

noncomputable section

namespace Hilbert16.CauchyGreen

open Set Complex MeasureTheory Filter Topology Metric Maximum

theorem iteratedFDeriv_correction_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [SMulCommClass ℝ ℂ E] {a : ℂ → E} {b w : ℝ}
    (n : ℕ) {M : ℕ → ℝ} (hM : ∀ j ≤ n, 0 ≤ M j) (hc : ContDiff ℝ n a)
    (ha : ∀ j ≤ n, ∀ z, ‖iteratedFDeriv ℝ j a z‖ ≤ M j * envelope b w z)
    (v : Fin n → ℂ) (z : ℂ) :
    iteratedFDeriv ℝ n (correction a) z v =
      correction (fun x => iteratedFDeriv ℝ n a x v) z := by
  cases n with
  | zero => simp
  | succ n =>
    have hc₁ : ContDiff ℝ 1 a := hc.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n))
    have h₀ : ∀ z, ‖a z‖ ≤ M 0 * envelope b w z := by
      simpa only [norm_iteratedFDeriv_zero] using ha 0 (by omega)
    have h₁ : ∀ z, ‖fderiv ℝ a z‖ ≤ M 1 * envelope b w z := by
      simpa only [norm_iteratedFDeriv_one] using ha 1 (by omega)
    have he : fderiv ℝ (correction a) = correction (fderiv ℝ a) :=
      funext fun z => (hasFDerivAt_correction (hM 0 (by omega)) h₀ (hM 1 (by omega)) h₁ hc₁ z).fderiv
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv] at hc
    have h' (j) (hj : j ≤ n) (z : ℂ) :
        ‖iteratedFDeriv ℝ j (fderiv ℝ a) z‖ ≤ M (j + 1) * envelope b w z := by
      rw [norm_iteratedFDeriv_fderiv]
      exact ha _ (by omega) z
    have H := iteratedFDeriv_correction_apply n (M := fun j => M (j + 1))
      (fun j hj => hM _ (by omega)) hc.2.2 h' (Fin.init v) z
    let f := fun x => iteratedFDeriv ℝ n (fderiv ℝ a) x (Fin.init v)
    let P := ∏ i, ‖Fin.init v i‖
    have hP : 0 ≤ P := by unfold P; positivity
    have hb (x : ℂ) : ‖f x‖ ≤ (M (n + 1) * P) * envelope b w x :=
      ((iteratedFDeriv ℝ n (fderiv ℝ a) x).le_opNorm _).trans
        ((mul_le_mul_of_nonneg_right (h' n le_rfl x) hP).trans_eq (mul_right_comm _ _ _))
    have hfc : Continuous f := by
      have := hc.2.2.continuous_iteratedFDeriv'
      unfold f
      fun_prop
    have hi := correction_integrable (mul_nonneg (hM (n + 1) le_rfl) hP) hb hfc z
    simp_rw [iteratedFDeriv_succ_apply_right, he]
    rw [H]
    change (correction f z) (v (Fin.last n)) = correction (fun x => f x (v (Fin.last n))) z
    rw [correction, correction, smul_apply, ContinuousLinearMap.integral_apply hi]
    rfl
termination_by n

/-- An ordered list of real coordinate directions. -/
public def coord (i : Fin 2) : ℂ := ![1, I] i

lemma norm_le_coordinates {j : ℕ} (L : ContinuousMultilinearMap ℝ (fun _ : Fin j => ℂ) ℂ) :
    ‖L‖ ≤ ∑ u : Fin j → Fin 2, ‖L (coord ∘ u)‖ := by
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro v
  let c := fun i => ![(v i).re, (v i).im]
  have hv : v = fun i => ∑ k : Fin 2, c i k • coord k := by
    funext i
    simp [Fin.sum_univ_two, c, coord]
  have hc (i) (k : Fin 2) : ‖c i k‖ ≤ ‖v i‖ := by
    fin_cases k
    · exact abs_re_le_norm _
    · exact abs_im_le_norm _
  calc
    ‖L v‖ = ‖∑ u : Fin j → Fin 2, L (fun i => c i (u i) • coord (u i))‖ := by
      conv_lhs => rw [hv, L.map_sum]
    _ ≤ ∑ u : Fin j → Fin 2, ‖L (fun i => c i (u i) • coord (u i))‖ := norm_sum_le _ _
    _ ≤ _ := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun u _ => ?_
      rw [L.map_smul_univ, norm_smul, norm_prod, mul_comm]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      gcongr with i
      exact hc i (u i)

/-- Bounds on individual hpartial derivatives suffice, with precisely the same individual
constants (5.30). -/
theorem correction_partials {a : ℂ → ℂ} {b w : ℝ} (n : ℕ) (hw : 0 ≤ w)
    {M : (j : ℕ) → (Fin j → Fin 2) → ℝ} (hM : ∀ j ≤ n, ∀ u, 0 ≤ M j u)
    (hc : ContDiff ℝ n a)
    (ha : ∀ j ≤ n, ∀ u z, ‖iteratedFDeriv ℝ j a z (coord ∘ u)‖ ≤ M j u * envelope b w z) :
    ContDiff ℝ n (correction a) ∧ ∀ j ≤ n, ∀ u,
      (∀ z, ‖iteratedFDeriv ℝ j (correction a) z (coord ∘ u)‖ ≤
        (2 + w / Real.pi) * M j u * Real.exp (-b)) ∧
      Tendsto (fun z => iteratedFDeriv ℝ j (correction a) z (coord ∘ u))
        (comap Complex.re atTop) (𝓝 0) := by
  let K := fun j => ∑ u, M j u
  have hK : ∀ j ≤ n, 0 ≤ K j := fun j hj => Finset.sum_nonneg fun u _ => hM j hj u
  have hb : ∀ j ≤ n, ∀ z, ‖iteratedFDeriv ℝ j a z‖ ≤ K j * envelope b w z := by
    intro j hj z
    refine (norm_le_coordinates _).trans ?_
    rw [show K j = ∑ u, M j u from rfl, Finset.sum_mul]
    exact Finset.sum_le_sum fun u _ => ha j hj u z
  refine ⟨(correction_derivatives n hw hK hc hb).1, ?_⟩
  intro j hj u
  have he := iteratedFDeriv_correction_apply j (fun k hk => hK k (hk.trans hj))
    (hc.of_le (by exact_mod_cast hj)) (fun k hk => hb k (hk.trans hj)) (coord ∘ u)
  simp_rw [he]
  exact ⟨correction_bound hw (hM j hj u) (ha j hj u), correction_tendsto hw (hM j hj u) (ha j hj u)⟩

end Hilbert16.CauchyGreen
end
end -- module Hilbert16.CauchyGreen.Dir

section -- module Hilbert16.CauchyGreen.Distribution



/-! The distributional identity for the Cauchy transform of a bounded L¹ density. -/

noncomputable section

namespace Hilbert16.CauchyGreen

open Set Complex MeasureTheory Filter Topology

lemma kernel_prod_integrable {a g : ℂ → ℂ} {B : ℝ}
    (hi : Integrable a) (hb : ∀ w, ‖a w‖ ≤ B) (hg : Integrable g) :
    Integrable (fun p : ℂ × ℂ => (p.1 - p.2)⁻¹ * a p.2 * g p.1) (volume.prod volume) := by
  let k := fun p : ℂ × ℂ => (p.1 - p.2)⁻¹ * a p.2 * g p.1
  have hm : AEStronglyMeasurable k (volume.prod volume) :=
    ((measurable_fst.sub measurable_snd).inv.aestronglyMeasurable.mul hi.1.comp_snd).mul hg.1.comp_fst
  apply (integrable_prod_iff hm).mpr
  refine ⟨.of_forall (fun x => (integrand_integrable hi hb x).mul_const (g x)), ?_⟩
  let C := B * (∫ v, nearKernel 1 v) + ∫ w, ‖a w‖
  refine (hg.norm.const_mul C).mono' hm.norm.integral_prod_right' ?_
  filter_upwards with z
  have hk := ((nearKernel_integrable 1).comp_sub_left z).const_mul B
  have hl : (∫ w, ‖(z - w)⁻¹ * a w‖) ≤ C := by
    calc
      _ ≤ ∫ w, B * nearKernel 1 (z - w) + ‖a w‖ :=
        integral_mono (integrand_integrable hi hb z).norm (hk.add hi.norm)
          (integrand_bound hb z)
      _ = C := by rw [integral_add hk hi.norm, integral_const_mul, integral_sub_left_eq_self]
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  simp_rw [show ∀ w, ‖k (z, w)‖ = ‖(z - w)⁻¹ * a w‖ * ‖g z‖ from fun w => norm_mul _ _]
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right hl (norm_nonneg _)

/-- Identity on compactly supported C¹ test functions, hence also on smooth tests. -/
theorem correction_weak_dbar {a f : ℂ → ℂ} {B : ℝ}
    (hi : Integrable a) (hb : ∀ w, ‖a w‖ ≤ B) (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) :
    (∫ z, correction a z * dbar f z) = -∫ z, a z * f z := by
  have hfi : Integrable (dbar f) :=
    (continuous_dbar hf).integrable_of_hasCompactSupport (compactSupport_dbar hc)
  have he (w : ℂ) : (∫ z, (z - w)⁻¹ * a w * dbar f z) = -((mass : ℂ) * (a w * f w)) := by
    have hs (z : ℂ) : (z - w)⁻¹ * a w * dbar f z = -a w * ((w - z)⁻¹ * dbar f z) := by
      rw [← neg_sub w z, inv_neg]
      ring
    simp_rw [hs, integral_const_mul]
    rw [show (∫ z, (w - z)⁻¹ * dbar f z) = mass • f w from compact_formula hf hc w, real_smul]
    ring
  have h : (∫ z, transform a z * dbar f z) = -((mass : ℂ) * ∫ w, a w * f w) := by
    simp_rw [transform, ← integral_mul_const]
    rw [integral_integral_swap (f := fun z w : ℂ => (z - w)⁻¹ * a w * dbar f z)
      (kernel_prod_integrable hi hb hfi)]
    simp_rw [he, integral_neg, integral_const_mul]
  simp_rw [correction_eq, mul_assoc, integral_const_mul, h]
  rw [mul_neg, ← mul_assoc, inv_mul_cancel₀ (ofReal_ne_zero.mpr mass_pos.ne'), one_mul]

end Hilbert16.CauchyGreen
end
end -- module Hilbert16.CauchyGreen.Distribution

section -- module Hilbert16.CauchyGreen.Proxy



/-! Holomorphic proxies with controlled errors (Lemma 5.24). -/

noncomputable section

namespace Hilbert16.CauchyGreen

open Set Complex MeasureTheory Filter Topology Metric Maximum

/-- For order zero, even a measurable density suffices. -/
theorem measurable_correction {a : ℂ → ℂ} {b w K : ℝ}
    (hw : 0 ≤ w) (hK : 0 ≤ K) (hm : AEStronglyMeasurable a)
    (ha : ∀ z, ‖a z‖ ≤ K * envelope b w z) :
    Continuous (correction a) ∧
      (∀ z, ‖correction a z‖ ≤ (2 + w / Real.pi) * K * Real.exp (-b)) ∧
      Tendsto (correction a) (comap Complex.re atTop) (𝓝 0) ∧
      ∀ f : ℂ → ℂ, ContDiff ℝ 1 f → HasCompactSupport f →
        (∫ z, correction a z * dbar f z) = -∫ z, a z * f z := by
  have hi := ((integrable_envelope b w).const_mul K).mono' hm (.of_forall ha)
  have hb (z : ℂ) : ‖a z‖ ≤ K * Real.exp (-b) :=
    (ha _).trans (mul_le_mul_of_nonneg_left (envelope_le _ _ _).1 hK)
  refine ⟨?_, correction_bound hw hK ha, correction_tendsto hw hK ha,
    fun _ hf hc => correction_weak_dbar hi hb hf hc⟩
  rw [show correction a = _ from funext (correction_eq a)]
  exact continuous_const.mul (transform_continuous hi hb)

public def density (χ : ℂ → ℝ) (F : ℂ → ℂ) (z : ℂ) : ℂ := χ z • dbar F z

public def proxy (χ : ℂ → ℝ) (F : ℂ → ℂ) (z : ℂ) : ℂ := F z - correction (density χ F) z

variable {Ω D : Set ℂ} {F : ℂ → ℂ} {χ : ℂ → ℝ}

/-- The extension by zero is automatic when the cutoff has support inside the domain. -/
theorem density_contDiff {n : ℕ} (ho : IsOpen Ω) (hf : ContDiffOn ℝ (n + 1) F Ω)
    (hc : ContDiff ℝ n χ) (hs : tsupport χ ⊆ Ω) : ContDiff ℝ n (density χ F) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ tsupport χ
  · have hd : ContDiffAt ℝ n (fderiv ℝ F) z :=
      (hf.contDiffAt (ho.mem_nhds (hs hz))).fderiv_right le_rfl
    have hh : ContDiffAt ℝ n (dbar F) z := by
      unfold dbar
      simp only [div_eq_mul_inv]
      fun_prop
    exact hc.contDiffAt.smul hh
  refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hz] with w hw
  simp [density, hw]

theorem proxy_eq_of_holomorphic (ho : IsOpen Ω) (hf : DifferentiableOn ℂ F Ω)
    (hs : tsupport χ ⊆ Ω) : proxy χ F = F := by
  have hd (z : ℂ) : density χ F z = 0 := by
    by_cases h : χ z = 0
    · simp [density, h]
    rw [density, dbar_eq_zero (hf.differentiableAt (ho.mem_nhds (hs (subset_tsupport χ h)))),
      smul_zero]
  ext z
  simp only [proxy, correction, hd, smul_zero, integral_zero, sub_zero]

lemma dbar_reflected {z : ℂ} (h : DifferentiableAt ℝ F z)
    (h' : DifferentiableAt ℝ F (conjCLE z))
    (he : ∀ᶠ w in 𝓝 z, F (conjCLE w) = conjCLE (F w)) :
    dbar F (conjCLE z) = conjCLE (dbar F z) := by
  have H := (h'.hasFDerivAt.comp z conjCLE.hasFDerivAt).unique
    ((conjCLE.hasFDerivAt.comp z h.hasFDerivAt).congr_of_eventuallyEq he)
  have hi (v : ℂ) : fderiv ℝ F (conjCLE z) (conjCLE v) = conjCLE (fderiv ℝ F z v) :=
    DFunLike.congr_fun H v
  have h₁ := hi 1
  have h₂ := hi I
  simp only [conjCLE_apply, map_one, conj_I, map_neg] at h₁ h₂
  simp only [dbar, conjCLE_apply, map_div₀, map_add, map_mul, map_ofNat, conj_I, ← h₁, ← h₂]
  ring

theorem proxy_conj (ho : IsOpen Ω) (hf : DifferentiableOn ℝ F Ω) (hs : tsupport χ ⊆ Ω)
    (hχ : ∀ z, χ (conjCLE z) = χ z) (hF : ∀ z ∈ Ω, F (conjCLE z) = conjCLE (F z)) :
    ∀ z ∈ Ω, proxy χ F (conjCLE z) = conjCLE (proxy χ F z) := by
  have ha (z : ℂ) : density χ F (conjCLE z) = conjCLE (density χ F z) := by
    rw [density, density, hχ, map_smul]
    by_cases h : χ z = 0
    · simp [h]
    have hz := ho.mem_nhds (hs (subset_tsupport χ h))
    have hz' := ho.mem_nhds (hs (subset_tsupport χ (show χ (conjCLE z) ≠ 0 by rwa [hχ])))
    have he : ∀ᶠ w in 𝓝 z, F (conjCLE w) = conjCLE (F w) := by
      filter_upwards [hz] with w hw using hF w hw
    rw [dbar_reflected (hf.differentiableAt hz) (hf.differentiableAt hz') he]
  intro z hz
  rw [proxy, proxy, map_sub, hF z hz, correction_conj ha]

/-- Lemma 5.24 for a supported cutoff. Here b is the left endpoint of the outer strip.
Each ordered coordinate derivative retains its own constant. -/
theorem proxy_estimates {b w : ℝ} (n : ℕ) (hw : 0 ≤ w)
    (ho : IsOpen D) (hD : D ⊆ Ω) (hΩ : ∀ z ∈ Ω, b < z.re ∧ |z.im| < w / 2)
    (hf : ContDiffOn ℝ 1 F Ω) (hs : tsupport χ ⊆ Ω) (hχ : ∀ z ∈ D, χ z = 1)
    {M : (j : ℕ) → (Fin j → Fin 2) → ℝ} (hM : ∀ j ≤ n, ∀ u, 0 ≤ M j u)
    (hc : ContDiff ℝ n (density χ F))
    (ha : ∀ j ≤ n, ∀ u z, z ∈ Ω →
      ‖iteratedFDeriv ℝ j (density χ F) z (coord ∘ u)‖ ≤ M j u * Real.exp (-z.re)) :
    DifferentiableOn ℂ (proxy χ F) D ∧ ContDiff ℝ n (F - proxy χ F) ∧ ∀ j ≤ n, ∀ u,
      (∀ z, ‖iteratedFDeriv ℝ j (F - proxy χ F) z (coord ∘ u)‖ ≤
        (2 + w / Real.pi) * M j u * Real.exp (-b)) ∧
      Tendsto (fun z => iteratedFDeriv ℝ j (F - proxy χ F) z (coord ∘ u))
        (comap Complex.re atTop) (𝓝 0) := by
  have he : F - proxy χ F = correction (density χ F) := by ext z; simp [proxy]
  rw [he]
  have h (j : ℕ) (hj : j ≤ n) (u : Fin j → Fin 2) (z : ℂ) :
      ‖iteratedFDeriv ℝ j (density χ F) z (coord ∘ u)‖ ≤ M j u * envelope b w z := by
    by_cases hz : z ∈ Ω
    · rw [envelope_eq (hΩ z hz).1 (hΩ z hz).2]
      exact ha j hj u z hz
    have hh : iteratedFDeriv ℝ j (density χ F) z = 0 := by
      by_contra hn
      exact hz (hs (tsupport_smul_subset_left χ (dbar F) (support_iteratedFDeriv_subset j hn)))
    rw [hh, zero_apply, norm_zero]
    exact mul_nonneg (hM j hj u) (envelope_nonneg _ _ _)
  refine ⟨?_, correction_partials n hw hM hc h⟩
  let K := M 0 Fin.elim0
  have hK : 0 ≤ K := hM 0 (Nat.zero_le _) _
  have h₀ : ∀ z, ‖density χ F z‖ ≤ K * envelope b w z := by
    simpa only [iteratedFDeriv_zero_apply] using h 0 (Nat.zero_le _) Fin.elim0
  have hi := ((integrable_envelope b w).const_mul K).mono' hc.continuous.aestronglyMeasurable
    (.of_forall h₀)
  have hb (z : ℂ) : ‖density χ F z‖ ≤ K * Real.exp (-b) :=
    (h₀ _).trans (mul_le_mul_of_nonneg_left (envelope_le _ _ _).1 hK)
  unfold proxy
  simp_rw [correction_eq]
  apply corrected_differentiableOn ho (hf.mono hD) hi hb
  intro z hz
  rw [density, hχ z hz, one_smul]

end Hilbert16.CauchyGreen
end
end -- module Hilbert16.CauchyGreen.Proxy

section -- module Hilbert16.CauchyGreen.Adjustment



/-! Construction of the holomorphic adjustments for §5.25 from cutoff and defect jets. -/

noncomputable section

namespace Hilbert16.CauchyGreen

open Set Complex MeasureTheory Filter Topology Maximum

/-- An additive holomorphic correction with a fixed budget of derivatives. -/
public structure Adjustment (Ω D : Set ℂ) (n : ℕ) (F : ℂ → ℂ) (δ : ℝ) where
  error : ℂ → ℂ
  smooth : ContDiff ℝ n error
  bound : ∀ i ≤ n, ∀ z, ‖iteratedFDeriv ℝ i error z‖ ≤ δ
  decay : ∀ i ≤ n, Tendsto (fun z => ‖iteratedFDeriv ℝ i error z‖) (comap Complex.re atTop) (𝓝 0)
  hol : DifferentiableOn ℂ (F + error) D
  symmetric : ∀ z ∈ Ω, (F + error) (conjCLE z) = conjCLE ((F + error) z)

variable {Ω D : Set ℂ} {n : ℕ} {F : ℂ → ℂ} {δ : ℝ}

namespace Adjustment

public def func (P : Adjustment Ω D n F δ) : ℂ → ℂ := F + P.error

lemma small (P : Adjustment Ω D n F δ) (z : ℂ) : ‖P.error z‖ ≤ δ := by
  simpa only [norm_iteratedFDeriv_zero] using P.bound 0 (Nat.zero_le _) z

lemma vertical_small (P : Adjustment Ω D n F δ) (hn : 1 ≤ n) (z : ℂ) :
    ‖fderiv ℝ P.error z I‖ ≤ δ := by
  have h := (fderiv ℝ P.error z).le_opNorm I
  rw [norm_I, mul_one] at h
  exact h.trans (by simpa only [norm_iteratedFDeriv_one] using P.bound 1 hn z)

lemma re_error (P : Adjustment Ω D n F δ) (z : ℂ) : |(P.func z).re - (F z).re| ≤ δ := by
  rw [← sub_re, func, Pi.add_apply, add_sub_cancel_left]
  exact (abs_re_le_norm _).trans (P.small z)

public def ofHolomorphic (hδ : 0 ≤ δ) (hf : DifferentiableOn ℂ F D)
    (hs : ∀ z ∈ Ω, F (conjCLE z) = conjCLE (F z)) : Adjustment Ω D n F δ where
  error := 0
  smooth := contDiff_const
  bound := by intro i _ z; simpa using hδ
  decay := by intro i _; simp; exact tendsto_const_nhds
  hol := by simpa using hf
  symmetric := by simpa using hs

end Adjustment

/-- The jet products absorb growth along the strip. In the manuscript they are
estimated separately on each defect support. -/
theorem adjustment_of_defects {b w K : ℝ} {χ : ℂ → ℝ} (hw : 0 ≤ w) (hK : 0 ≤ K)
    (ho : IsOpen Ω) (hd : IsOpen D) (hD : D ⊆ Ω) (hΩ : ∀ z ∈ Ω, b < z.re ∧ |z.im| < w / 2)
    (hf : ContDiffOn ℝ (n + 1) F Ω) (hχ : ContDiff ℝ n χ)
    (hs : tsupport χ ⊆ Ω) (hone : ∀ z ∈ D, χ z = 1)
    (hsχ : ∀ z, χ (conjCLE z) = χ z) (hsF : ∀ z ∈ Ω, F (conjCLE z) = conjCLE (F z))
    (hb : ∀ z ∈ Ω, ∃ A B : ℝ, A * B ≤ K * Real.exp (-z.re) ∧
      (∀ i ≤ n, ‖iteratedFDeriv ℝ i χ z‖ ≤ A) ∧ (∀ i ≤ n, ‖iteratedFDeriv ℝ i (dbar F) z‖ ≤ B))
    (hδ : (2 + w / Real.pi) * (2 ^ n * K) * Real.exp (-b) ≤ δ) :
    ∃ P : Adjustment Ω D n F δ, P.func = proxy χ F := by
  have h₁ : ContDiffOn ℝ 1 F Ω := hf.of_le (le_add_of_nonneg_left (by positivity))
  have hdF : ContDiffOn ℝ n (dbar F) Ω := fun z hz =>
    (dbar_contDiffAt (hf.contDiffAt (ho.mem_nhds hz))).contDiffWithinAt
  have ha := density_contDiff ho hf hχ hs
  have hM : 0 ≤ 2 ^ n * K := by positivity
  have hbound (j : ℕ) (hj : j ≤ n) (z : ℂ) :
      ‖iteratedFDeriv ℝ j (density χ F) z‖ ≤ (2 ^ n * K) * envelope b w z := by
    by_cases hz : z ∈ Ω
    · obtain ⟨A, B, hAB, hA, hB⟩ := hb z hz
      rw [envelope_eq (hΩ z hz).1 (hΩ z hz).2]
      calc
        _ ≤ 2 ^ j * A * B := jet_smul_real ho hz hχ.contDiffOn hdF hj
          (fun i hi => hA i (hi.trans hj)) (fun i hi => hB i (hi.trans hj))
        _ ≤ 2 ^ j * (K * Real.exp (-z.re)) := by rw [mul_assoc]; gcongr
        _ ≤ _ := by rw [mul_assoc]; gcongr; norm_num
    have hh : iteratedFDeriv ℝ j (density χ F) z = 0 := by
      by_contra hn
      exact hz (hs (tsupport_smul_subset_left χ (dbar F) (support_iteratedFDeriv_subset j hn)))
    rw [hh, norm_zero]
    exact mul_nonneg hM (envelope_nonneg _ _ _)
  have h₀ : ∀ z, ‖density χ F z‖ ≤ (2 ^ n * K) * envelope b w z := by
    simpa only [norm_iteratedFDeriv_zero] using hbound 0 (Nat.zero_le _)
  have hi := ((integrable_envelope b w).const_mul _).mono' ha.continuous.aestronglyMeasurable
    (.of_forall h₀)
  have hsup (z : ℂ) : ‖density χ F z‖ ≤ (2 ^ n * K) * Real.exp (-b) :=
    (h₀ _).trans (mul_le_mul_of_nonneg_left (envelope_le _ _ _).1 hM)
  have hhol : DifferentiableOn ℂ (proxy χ F) D := by
    unfold proxy
    simp_rw [correction_eq]
    apply corrected_differentiableOn hd (h₁.mono hD) hi hsup
    intro z hz
    rw [density, hone z hz, one_smul]
  obtain ⟨hc, hh⟩ := correction_derivatives (M := fun _ => 2 ^ n * K) n hw (fun _ _ => hM) ha hbound
  let e := -correction (density χ F)
  have he : F + e = proxy χ F := by ext; simp [e, proxy, sub_eq_add_neg]
  have henorm (i : ℕ) (hi : i ≤ n) (z : ℂ) :
      ‖iteratedFDeriv ℝ i e z‖ = ‖iteratedFDeriv ℝ i (correction (density χ F)) z‖ := by
    rw [show e = (-1 : ℝ) • correction (density χ F) by simp [e],
      iteratedFDeriv_const_smul_apply (hc.of_le (by exact_mod_cast hi)).contDiffAt, norm_smul]
    simp
  let P : Adjustment Ω D n F δ := {
    error := e
    smooth := hc.neg
    bound := fun i hi z => (henorm i hi z).trans_le (((hh i hi).1 z).trans hδ)
    decay := by intro i hi; simp_rw [henorm i hi]; exact (hh i hi).2
    hol := he.symm ▸ hhol
    symmetric := he.symm ▸ proxy_conj ho (h₁.differentiableOn one_ne_zero) hs hsχ hsF }
  exact ⟨P, he⟩

end Hilbert16.CauchyGreen
end
end -- module Hilbert16.CauchyGreen.Adjustment

section -- module Hilbert16.CauchyGreen.ProxyLog



/-! Lifting the corrected exponential through its logarithm (§5.25, Step 5). -/

noncomputable section

namespace Hilbert16.CauchyGreen

open Set Complex MeasureTheory Filter Topology Metric

/-- Local lifting through the exponential needs only continuity of the chosen logarithm. -/
lemma differentiableOn_continuous_log {L Z : ℂ → ℂ} {D : Set ℂ}
    (ho : IsOpen D) (hL : ContinuousOn L D) (hZ : DifferentiableOn ℂ Z D)
    (he : ∀ z ∈ D, Complex.exp (L z) = Z z) : DifferentiableOn ℂ L D := by
  intro z hz
  have hn : Z z ≠ 0 := (he z hz) ▸ Complex.exp_ne_zero _
  have hc := hL.continuousAt (ho.mem_nhds hz)
  have hsmall : ∀ᶠ w in 𝓝 z, ‖L w - L z‖ < Real.pi := by
    simpa only [dist_eq_norm] using Metric.tendsto_nhds.mp hc _ Real.pi_pos
  have hs : Z z / Z z ∈ slitPlane := by rw [div_self hn]; exact one_mem_slitPlane
  have hd := ((differentiableAt_log hs).comp z
    ((hZ.differentiableAt (ho.mem_nhds hz)).div_const (Z z))).add_const (L z)
  apply DifferentiableAt.differentiableWithinAt
  apply hd.congr_of_eventuallyEq
  filter_upwards [ho.mem_nhds hz, hsmall] with w hw hh
  obtain ⟨hl, hu⟩ := abs_lt.mp ((abs_im_le_norm _).trans_lt hh)
  change L w = Complex.log (Z w / Z z) + L z
  rw [← he w hw, ← he z hz, ← Complex.exp_sub, Complex.log_exp hl hu.le, sub_add_cancel]

public def relative (f e : ℂ → ℂ) (z : ℂ) : ℂ := e z * Complex.exp (-f z)

public def log1p (z : ℂ) : ℂ := Complex.log (1 + z)

/-- The corrected scale is exp(f) + e. -/
public def proxyLog (f e : ℂ → ℂ) (z : ℂ) : ℂ := f z + log1p (relative f e z)

lemma log1p_smooth {n : ℕ} : ContDiffOn ℝ n log1p (ball 0 1) := by
  intro z hz
  have h : 1 + z ∈ slitPlane := mem_slitPlane_of_norm_lt_one (mem_ball_zero_iff.mp hz)
  have hc : ContDiffAt ℂ n log1p z :=
    (contDiffAt_log h).comp z (contDiffAt_const.add contDiffAt_id)
  exact (hc.restrict_scalars ℝ).contDiffWithinAt

variable {f e : ℂ → ℂ} {Ω D : Set ℂ} {z : ℂ}

lemma relative_norm (f e : ℂ → ℂ) (z : ℂ) :
    ‖relative f e z‖ = ‖e z‖ / ‖Complex.exp (f z)‖ := by
  simp [relative, Complex.exp_neg, div_eq_mul_inv]

lemma exp_proxyLog (h : ‖relative f e z‖ < 1) :
    Complex.exp (proxyLog f e z) = Complex.exp (f z) + e z := by
  have hs := slitPlane_ne_zero (mem_slitPlane_of_norm_lt_one h)
  rw [proxyLog, Complex.exp_add, log1p, Complex.exp_log hs, relative, Complex.exp_neg,
    mul_add, mul_one, mul_left_comm, mul_inv_cancel₀ (Complex.exp_ne_zero _), mul_one]

lemma proxyLog_bound (h : ‖relative f e z‖ ≤ 1 / 2) :
    ‖proxyLog f e z - f z‖ ≤ 3 / 2 * (‖e z‖ / ‖Complex.exp (f z)‖) := by
  rw [proxyLog, add_sub_cancel_left, ← relative_norm]
  exact norm_log_one_add_half_le_self h

lemma proxyLog_conj (hf : f (conjCLE z) = conjCLE (f z))
    (he : e (conjCLE z) = conjCLE (e z)) (h : ‖relative f e z‖ < 1) :
    proxyLog f e (conjCLE z) = conjCLE (proxyLog f e z) := by
  have hs := slitPlane_arg_ne_pi (mem_slitPlane_of_norm_lt_one h)
  have hv : relative f e (conjCLE z) = conjCLE (relative f e z) := by
    rw [relative, relative, hf, he]
    simp [← Complex.exp_conj]
  rw [proxyLog, hf, hv, proxyLog]
  simp only [log1p, conjCLE_apply, map_add, ← Complex.log_conj _ hs, map_one]

theorem proxyLog_regular {n : ℕ} (ho : IsOpen D) (hs : D ⊆ Ω)
    (hf : ContDiffOn ℝ n f Ω) (he : ContDiffOn ℝ n e Ω)
    (h : ∀ z ∈ Ω, ‖relative f e z‖ < 1)
    (hd : DifferentiableOn ℂ (fun z => Complex.exp (f z) + e z) D) :
    ContDiffOn ℝ n (proxyLog f e) Ω ∧ DifferentiableOn ℂ (proxyLog f e) D := by
  have hu : ContDiffOn ℝ n (relative f e) Ω := he.mul (contDiff_exp.comp_contDiffOn hf.neg)
  have ht : MapsTo (relative f e) Ω (ball 0 1) := fun z hz => mem_ball_zero_iff.mpr (h z hz)
  have hc : ContDiffOn ℝ n (proxyLog f e) Ω := hf.add (log1p_smooth.comp hu ht)
  exact ⟨hc, differentiableOn_continuous_log ho (hc.continuousOn.mono hs) hd
    (fun z hz => exp_proxyLog (h z (hs hz)))⟩

end Hilbert16.CauchyGreen
end
end -- module Hilbert16.CauchyGreen.ProxyLog

section -- module Hilbert16.CauchyGreen.JetBounds



/-! Estimates for jets on open sets. -/

noncomputable section

namespace Hilbert16.CauchyGreen

open Set Complex Filter Topology Metric

variable {f g : ℂ → ℂ} {Ω D : Set ℂ} {z : ℂ} {n j : ℕ} {A B : ℝ}

lemma jet_comp (ho : IsOpen Ω) (hd : IsOpen D) (hm : MapsTo f Ω D) (hz : z ∈ Ω)
    (hf : ContDiffOn ℝ n f Ω) (hg : ContDiffOn ℝ n g D) (hj : j ≤ n)
    (ha : ∀ i, 1 ≤ i → i ≤ j → ‖iteratedFDeriv ℝ i f z‖ ≤ A ^ i)
    (hb : ∀ i ≤ j, ‖iteratedFDeriv ℝ i g (f z)‖ ≤ B) :
    ‖iteratedFDeriv ℝ j (g ∘ f) z‖ ≤ (j.factorial : ℝ) * B * A ^ j := by
  rw [← iteratedFDerivWithin_of_isOpen j ho hz]
  refine norm_iteratedFDerivWithin_comp_le hg hf (by exact_mod_cast hj) hd.uniqueDiffOn
    ho.uniqueDiffOn hm hz ?_ ?_
  · intro i hi
    rw [iteratedFDerivWithin_of_isOpen i hd (hm hz)]
    exact hb i hi
  · intro i hi hi'
    rw [iteratedFDerivWithin_of_isOpen i ho hz]
    exact ha i hi hi'

/-- For positive derivative orders, a small factor multiplying every derivative
of the inner function persists through composition. -/
lemma jet_comp_small (ho : IsOpen Ω) (hd : IsOpen D) (hm : MapsTo f Ω D) (hz : z ∈ Ω)
    (hf : ContDiffOn ℝ n f Ω) (hg : ContDiffOn ℝ n g D) (hj : j ≤ n) (hj' : 0 < j)
    {U : ℝ} (hu : 0 ≤ U) (hu' : U ≤ 1) (hA : 1 ≤ A)
    (ha : ∀ i, 1 ≤ i → i ≤ j → ‖iteratedFDeriv ℝ i f z‖ ≤ U * A)
    (hb : ∀ i ≤ j, ‖iteratedFDeriv ℝ i g (f z)‖ ≤ B) :
    ‖iteratedFDeriv ℝ j (g ∘ f) z‖ ≤ (j.factorial : ℝ) * B * (U * A ^ j) := by
  let t := U ^ (j : ℝ)⁻¹
  have ht : 0 ≤ t := Real.rpow_nonneg hu _
  have ht' : t ≤ 1 := Real.rpow_le_one hu hu' (by positivity)
  have he : t ^ j = U := Real.rpow_inv_natCast_pow hu hj'.ne'
  rw [← he, ← mul_pow]
  apply jet_comp ho hd hm hz hf hg hj _ hb
  intro i hi hi'
  rw [mul_pow]
  refine (ha i hi hi').trans (mul_le_mul ?_ ?_ (by positivity) (by positivity))
  · rw [← he]
    exact pow_le_pow_of_le_one ht ht' hi'
  · simpa using pow_le_pow_right₀ hA hi

lemma jet_mul (ho : IsOpen Ω) (hz : z ∈ Ω) (hf : ContDiffOn ℝ n f Ω)
    (hg : ContDiffOn ℝ n g Ω) (hj : j ≤ n)
    (ha : ∀ i ≤ j, ‖iteratedFDeriv ℝ i f z‖ ≤ A)
    (hb : ∀ i ≤ j, ‖iteratedFDeriv ℝ i g z‖ ≤ B) :
    ‖iteratedFDeriv ℝ j (fun x => f x * g x) z‖ ≤ (2 : ℝ) ^ j * A * B := by
  have hA := (norm_nonneg _).trans (ha j le_rfl)
  have he := norm_iteratedFDerivWithin_mul_le hf hg ho.uniqueDiffOn hz (n := j) (by exact_mod_cast hj)
  rw [iteratedFDerivWithin_of_isOpen j ho hz] at he
  refine he.trans ?_
  have hh : (2 : ℝ) ^ j = ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) := by
    exact_mod_cast (Nat.sum_range_choose j).symm
  rw [hh, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have h : i ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [iteratedFDerivWithin_of_isOpen i ho hz, iteratedFDerivWithin_of_isOpen (j - i) ho hz]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (ha i h) (by positivity))
    (hb _ (Nat.sub_le _ _)) (norm_nonneg _) (by positivity)

lemma jet_compact_bound (ho : IsOpen Ω) (hf : ContDiffOn ℝ n f Ω)
    {K : Set ℂ} (hK : IsCompact K) (hs : K ⊆ Ω) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ z ∈ K, ∀ i ≤ n, ‖iteratedFDeriv ℝ i f z‖ ≤ C := by
  let g := fun z => ∑ i ∈ Finset.range (n + 1), ‖iteratedFDeriv ℝ i f z‖
  have hg : ContinuousOn g K := by
    refine continuousOn_finsetSum _ fun i hi => ?_
    have h : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    exact fun z hz => ((hf.contDiffAt (ho.mem_nhds (hs hz))).continuousAt_iteratedFDeriv
      (by exact_mod_cast h)).norm.continuousWithinAt
  obtain ⟨C, hC⟩ := hK.bddAbove_image hg
  refine ⟨max 1 C, le_max_left _ _, fun z hz i hi => ?_⟩
  refine le_trans ?_ ((hC (mem_image_of_mem g hz)).trans (le_max_right _ _))
  exact Finset.single_le_sum (f := fun i => ‖iteratedFDeriv ℝ i f z‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))

end Hilbert16.CauchyGreen
end
end -- module Hilbert16.CauchyGreen.JetBounds

section -- module Hilbert16.CauchyGreen.LogBounds



/-! Finite-order polynomial control of the logarithmic proxy, Eq. (5.32). -/

noncomputable section

namespace Hilbert16.CauchyGreen

open Set Complex Filter Topology Metric

private def expMinus (z : ℂ) := Complex.exp (-z)

private lemma smooth_expMinus {n : ℕ} : ContDiff ℝ n expMinus :=
  contDiff_exp.comp contDiff_id.neg

private lemma norm_jet_expMinus (z : ℂ) (i : ℕ) :
    ‖iteratedFDeriv ℝ i expMinus z‖ = Real.exp (-z.re) * ‖iteratedFDeriv ℝ i expMinus 0‖ := by
  have he := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := expMinus) i z 0
  rw [zero_add] at he
  rw [← he, show (fun w => expMinus (w + z)) = fun w => expMinus z • expMinus w by
    ext w; simp [expMinus, Complex.exp_add]]
  rw [iteratedFDeriv_const_smul_apply' smooth_expMinus.contDiffAt, norm_smul, expMinus, norm_exp,
    neg_re]

/-- The jet of the relative error inherits the small factor from the reciprocal of the scale. -/
lemma relative_bound (n : ℕ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {Ω : Set ℂ} {f e : ℂ → ℂ} {z : ℂ} {A δ : ℝ}, IsOpen Ω → z ∈ Ω →
      ContDiffOn ℝ n f Ω → ContDiffOn ℝ n e Ω → 1 ≤ A → 0 ≤ δ →
      (∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i f z‖ ≤ A) →
      (∀ i ≤ n, ‖iteratedFDeriv ℝ i e z‖ ≤ δ) →
      ∀ i ≤ n, ‖iteratedFDeriv ℝ i (relative f e) z‖ ≤
        (δ * Real.exp (-(f z).re)) * (C * A ^ n) := by
  obtain ⟨B, hB, hbound⟩ := jet_compact_bound isOpen_univ
    (smooth_expMinus (n := n)).contDiffOn (isCompact_singleton (x := (0 : ℂ))) (subset_univ _)
  have hfac : (1 : ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_pos n
  let C := (2 : ℝ) ^ n * n.factorial * B
  have hC : 1 ≤ C := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hfac) hB
  refine ⟨C, hC, ?_⟩
  intro Ω f e z A δ ho hz hf he hA hδ hA' hδ' i hi
  have hrec (j : ℕ) (hj : j ≤ i) :
      ‖iteratedFDeriv ℝ j (expMinus ∘ f) z‖ ≤
        (n.factorial : ℝ) * (Real.exp (-(f z).re) * B) * A ^ n := by
    have hjn := hj.trans hi
    have h₁ (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ j) : ‖iteratedFDeriv ℝ k f z‖ ≤ A ^ k :=
      (hA' k hk (hk'.trans hjn)).trans (le_self_pow₀ hA (by omega))
    have h₂ (k : ℕ) (hk : k ≤ j) :
        ‖iteratedFDeriv ℝ k expMinus (f z)‖ ≤ Real.exp (-(f z).re) * B := by
      rw [norm_jet_expMinus]
      exact mul_le_mul_of_nonneg_left (hbound 0 rfl k (hk.trans hjn)) (by positivity)
    refine (jet_comp ho isOpen_univ (mapsTo_univ _ _) hz hf smooth_expMinus.contDiffOn hjn h₁ h₂).trans ?_
    gcongr
  refine (jet_mul ho hz he (smooth_expMinus.comp_contDiffOn hf) hi
    (fun j hj => hδ' j (hj.trans hi)) hrec).trans ?_
  calc
    _ ≤ (2 : ℝ) ^ n * δ * ((n.factorial : ℝ) * (Real.exp (-(f z).re) * B) * A ^ n) := by gcongr; norm_num
    _ = _ := by unfold C; ring

/-- The constant is independent of the domains, functions, observation point and jet
sizes. Substituting a polynomial upper bound for A gives (5.32). -/
theorem proxyLog_derivatives (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {Ω : Set ℂ} {f e : ℂ → ℂ} {z : ℂ} {A δ : ℝ}, IsOpen Ω → z ∈ Ω →
      ContDiffOn ℝ n f Ω → ContDiffOn ℝ n e Ω → 1 ≤ A → 0 ≤ δ →
      (∀ x ∈ Ω, ‖relative f e x‖ < 1) → δ * Real.exp (-(f z).re) ≤ 1 / 2 →
      (∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i f z‖ ≤ A) →
      (∀ i ≤ n, ‖iteratedFDeriv ℝ i e z‖ ≤ δ) →
      ∀ i ≤ n, ‖iteratedFDeriv ℝ i (proxyLog f e - f) z‖ ≤
        C * δ * Real.exp (-(f z).re) * A ^ (n * n) := by
  obtain ⟨K, hK, hk⟩ := relative_bound n
  obtain ⟨B, hB, hb⟩ := jet_compact_bound isOpen_ball (log1p_smooth (n := n))
    (isCompact_closedBall (0 : ℂ) (1 / 2)) (closedBall_subset_ball (by norm_num))
  let C := max 2 ((n.factorial : ℝ) * B * K ^ n)
  have hC : 2 ≤ C := le_max_left _ _
  refine ⟨C, by linarith, ?_⟩
  intro Ω f e z A δ ho hz hf he hA hδ hr hu hA' hδ' i hi
  let U := δ * Real.exp (-(f z).re)
  have hU : 0 ≤ U := by unfold U; positivity
  have hV : 1 ≤ K * A ^ n := one_le_mul_of_one_le_of_one_le hK (one_le_pow₀ hA)
  have hs : ‖relative f e z‖ ≤ U := by
    rw [relative, norm_mul, norm_exp, neg_re]
    exact mul_le_mul_of_nonneg_right (by simpa using hδ' 0 (Nat.zero_le _)) (by positivity)
  have hhalf : ‖relative f e z‖ ≤ 1 / 2 := hs.trans hu
  have heq : proxyLog f e - f = log1p ∘ relative f e := by ext; simp [proxyLog]
  rw [heq, mul_assoc C δ]
  change _ ≤ C * U * A ^ (n * n)
  rcases eq_or_ne i 0 with rfl | hp
  · rw [norm_iteratedFDeriv_zero]
    calc
      _ ≤ (3 / 2) * ‖relative f e z‖ := norm_log_one_add_half_le_self hhalf
      _ ≤ C * U := mul_le_mul (by linarith) hs (norm_nonneg _) (by linarith)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hA)
  have hm : MapsTo (relative f e) Ω (ball 0 1) := fun x hx => mem_ball_zero_iff.mpr (hr x hx)
  have hc : ContDiffOn ℝ n (relative f e) Ω := he.mul (smooth_expMinus.comp_contDiffOn hf)
  have hd := hk ho hz hf he hA hδ hA' hδ'
  calc
    _ ≤ (i.factorial : ℝ) * B * (U * (K * A ^ n) ^ i) :=
      jet_comp_small ho isOpen_ball hm hz hc log1p_smooth hi (Nat.pos_of_ne_zero hp)
        hU (hu.trans (by norm_num)) hV (fun j _ hj => hd j (hj.trans hi))
        (fun j hj => hb _ (mem_closedBall_zero_iff.mpr hhalf) j (hj.trans hi))
    _ ≤ (n.factorial : ℝ) * B * (U * (K * A ^ n) ^ n) := by
      gcongr
    _ = ((n.factorial : ℝ) * B * K ^ n) * U * A ^ (n * n) := by rw [mul_pow, pow_mul]; ring
    _ ≤ _ := by gcongr; exact le_max_right _ _

end Hilbert16.CauchyGreen
end
end -- module Hilbert16.CauchyGreen.LogBounds

section -- module Hilbert16.CauchyGreen.Side



/-! Stability of a simple zero of the real part of a side function (§5.25, Step 6). -/

noncomputable section

namespace Hilbert16.CauchyGreen

open Set Complex Filter Topology Metric

private lemma decrease {a b m : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, DifferentiableAt ℝ f x ∧ deriv f x ≤ -m)
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x ≤ y) :
    m * (y - x) ≤ f x - f y := by
  rcases hxy.eq_or_lt with rfl | hxy
  · simp
  have hh : Ioo x y ⊆ Ioo a b := Ioo_subset_Ioo hx.1 hy.2
  obtain ⟨u, hu, h⟩ := exists_deriv_eq_slope f hxy (hf.mono (Icc_subset_Icc hx.1 hy.2))
    (fun z hz => (hd z (hh hz)).1.differentiableWithinAt)
  have he := (div_le_iff₀ (sub_pos.mpr hxy)).mp (h ▸ (hd u (hh hu)).2)
  linarith

/-- The root moves by at most sup(error) divided by the lower bound on the old slope.
Only the sign of the new slope is needed. -/
lemma side_root {v r m δ : ℝ} {f g : ℝ → ℝ}
    (hr : 0 < r) (hm : 0 < m) (hδ : δ < m * r)
    (hf : ContinuousOn f (Icc (v - r) (v + r))) (hg : ContinuousOn g (Icc (v - r) (v + r)))
    (hv : f v = 0) (he : ∀ x ∈ Icc (v - r) (v + r), |g x - f x| ≤ δ)
    (hd : ∀ x ∈ Ioo (v - r) (v + r), DifferentiableAt ℝ f x ∧ deriv f x ≤ -m)
    (hd' : ∀ x ∈ Ioo (v - r) (v + r), deriv g x < 0) :
    ∃ w ∈ Ioo (v - r) (v + r), |w - v| ≤ δ / m ∧ g w = 0 ∧
      ∀ x ∈ Icc (v - r) (v + r), (0 < g x ↔ x < w) ∧ (g x < 0 ↔ w < x) := by
  have h₀ : v ∈ Icc (v - r) (v + r) := ⟨by linarith, by linarith⟩
  have hab := h₀.1.trans h₀.2
  have hl := left_mem_Icc.mpr hab
  have hu := right_mem_Icc.mpr hab
  have hpos : 0 < g (v - r) := by
    have := decrease hf hd hl h₀ h₀.1
    linarith [(abs_le.mp (he _ hl)).1]
  have hneg : g (v + r) < 0 := by
    have := decrease hf hd h₀ hu h₀.2
    linarith [(abs_le.mp (he _ hu)).2]
  obtain ⟨w, hw, hw'⟩ := intermediate_value_Icc' hab hg ⟨hneg.le, hpos.le⟩
  have hanti : StrictAntiOn g (Icc (v - r) (v + r)) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _) hg (by rwa [interior_Icc])
  have hsign (x) (hx : x ∈ Icc (v - r) (v + r)) :
      (0 < g x ↔ x < w) ∧ (g x < 0 ↔ w < x) := by
    rw [← hw']
    exact ⟨hanti.lt_iff_gt hw hx, hanti.lt_iff_gt hx hw⟩
  refine ⟨w, ⟨(hsign _ hl).1.mp hpos, (hsign _ hu).2.mp hneg⟩, ?_, hw', hsign⟩
  apply (le_div_iff₀ hm).mpr
  obtain ⟨h₁, h₂⟩ := abs_le.mp (he w hw)
  rcases le_total w v with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    linarith [decrease hf hd hw h₀ h]
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith [decrease hf hd h₀ hw h]

public def vertical (F : ℂ → ℂ) (u v : ℝ) : ℝ := (F ⟨u, v⟩).re

lemma vertical_derivative {F : ℂ → ℂ} {u v : ℝ} (h : DifferentiableAt ℝ F ⟨u, v⟩) :
    HasDerivAt (vertical F u) (fderiv ℝ F ⟨u, v⟩ I).re v := by
  have hv : HasDerivAt (fun t : ℝ => (⟨u, t⟩ : ℂ)) I v := by
    simp_rw [mk_eq_add_mul_I, ← real_smul]
    simpa using ((hasDerivAt_id' v).smul_const I).const_add (u : ℂ)
  exact (reCLM.hasFDerivAt.comp _ h.hasFDerivAt).comp_hasDerivAt v hv

/-- A vertical derivative error smaller than the original slope preserves strict decrease. -/
lemma corrected_slope {F e : ℂ → ℂ} {u v m : ℝ}
    (hf : DifferentiableAt ℝ F ⟨u, v⟩) (he : DifferentiableAt ℝ e ⟨u, v⟩)
    (hs : (fderiv ℝ F ⟨u, v⟩ I).re ≤ -m) (hb : ‖fderiv ℝ e ⟨u, v⟩ I‖ < m) :
    deriv (vertical (F + e) u) v < 0 := by
  rw [(vertical_derivative (hf.add he)).deriv, fderiv_add hf he, add_apply, add_re]
  linarith [re_le_norm (fderiv ℝ e ⟨u, v⟩ I)]

end Hilbert16.CauchyGreen
end
end -- module Hilbert16.CauchyGreen.Side

section -- module Hilbert16.CauchyGreen.Tube



/-! Topology of a symmetric domain between two graphs. -/

noncomputable section

namespace Hilbert16.CauchyGreen

open Set Complex Filter Topology Metric

public def tube (b : ℝ) (v : ℝ → ℝ) := {z : ℂ | b < z.re ∧ |z.im| < v z.re}
public def closedTube (b : ℝ) (v : ℝ → ℝ) := {z : ℂ | b ≤ z.re ∧ |z.im| ≤ v z.re}

variable {b : ℝ} {v : ℝ → ℝ}

lemma tube_isOpen (hv : Continuous v) : IsOpen (tube b v) :=
  (isOpen_lt continuous_const continuous_re).inter
    (isOpen_lt continuous_im.abs (hv.comp continuous_re))

lemma closedTube_isClosed (hv : Continuous v) : IsClosed (closedTube b v) :=
  (isClosed_le continuous_const continuous_re).inter
    (isClosed_le continuous_im.abs (hv.comp continuous_re))

private def stretch (v : ℝ → ℝ) (p : ℝ × ℝ) : ℂ := ⟨p.1, p.2 * v p.1⟩

private lemma continuous_stretch (hv : Continuous v) : Continuous (stretch v) := by
  unfold stretch
  simp_rw [mk_eq_add_mul_I]
  fun_prop

private lemma tube_image (hp : ∀ u, b ≤ u → 0 < v u) :
    tube b v = stretch v '' (Ioi b ×ˢ Ioo (-1) 1) := by
  ext z
  constructor
  · rintro ⟨hu, ht⟩
    have h := hp z.re hu.le
    refine ⟨(z.re, z.im / v z.re), ⟨hu, ?_⟩, ?_⟩
    · change -1 < z.im / v z.re ∧ z.im / v z.re < 1
      rwa [← abs_lt, abs_div, abs_of_pos h, div_lt_one h]
    · simp [stretch, h.ne']
  · rintro ⟨⟨u, t⟩, ⟨hu, ht⟩, rfl⟩
    have h := hp u (le_of_lt hu)
    refine ⟨hu, ?_⟩
    change |t * v u| < v u
    rw [abs_mul, abs_of_pos h]
    exact mul_lt_of_lt_one_left h (abs_lt.mpr ht)

lemma tube_isConnected (hv : Continuous v) (hp : ∀ u, b ≤ u → 0 < v u) :
    IsConnected (tube b v) := by
  rw [tube_image hp]
  exact (isConnected_Ioi.prod (isConnected_Ioo (by norm_num))).image _ (continuous_stretch hv).continuousOn

lemma closure_tube (hv : Continuous v) (hp : ∀ u, b ≤ u → 0 < v u) :
    closure (tube b v) = closedTube b v := by
  apply Subset.antisymm
  · exact closure_minimal (fun _ hz => ⟨hz.1.le, hz.2.le⟩) (closedTube_isClosed hv)
  rw [tube_image hp]
  refine Subset.trans ?_ (image_closure_subset_closure_image (continuous_stretch hv))
  rw [closure_prod_eq, closure_Ioi, closure_Ioo (by norm_num)]
  rintro z ⟨hu, ht⟩
  have h := hp z.re hu
  refine ⟨(z.re, z.im / v z.re), ⟨hu, ?_⟩, ?_⟩
  · change -1 ≤ z.im / v z.re ∧ z.im / v z.re ≤ 1
    rwa [← abs_le, abs_div, abs_of_pos h, div_le_one h]
  · simp [stretch, h.ne']

lemma frontier_tube (hv : Continuous v) (hp : ∀ u, b ≤ u → 0 < v u) :
    frontier (tube b v) = {z ∈ closedTube b v | z.re = b ∨ |z.im| = v z.re} := by
  rw [(tube_isOpen hv).frontier_eq, closure_tube hv hp]
  ext z
  simp only [Set.mem_sdiff, mem_ofPred_eq, tube, closedTube]
  grind

/-- A graph determined by a strict sign change is continuous, even when the estimates
that locate it have no regularity in the horizontal variable. -/
lemma continuous_side {Ω : Set ℂ} {G : ℂ → ℂ} (ho : IsOpen Ω) (hc : ContinuousOn G Ω)
    (hp : ∀ u, b ≤ u → 0 < v u) (hm : ∀ u, b ≤ u → (⟨u, v u⟩ : ℂ) ∈ Ω)
    (hs : ∀ u, b ≤ u → ∀ t, 0 ≤ t → (⟨u, t⟩ : ℂ) ∈ Ω →
      (0 < vertical G u t ↔ t < v u) ∧ (vertical G u t < 0 ↔ v u < t)) :
    ContinuousOn v (Ici b) := by
  intro u hu
  have hvt : Continuous (fun t : ℝ => (⟨u, t⟩ : ℂ)) := by simp_rw [mk_eq_add_mul_I]; fun_prop
  have hzt (t : ℝ) : Continuous (fun x : ℝ => (⟨x, t⟩ : ℂ)) := by simp_rw [mk_eq_add_mul_I]; fun_prop
  have hne (t : ℝ) (ht : (⟨u, t⟩ : ℂ) ∈ Ω) : ∀ᶠ x in 𝓝 u, (⟨x, t⟩ : ℂ) ∈ Ω :=
    (hzt t).continuousAt (ho.mem_nhds ht)
  have hct (t : ℝ) (ht : (⟨u, t⟩ : ℂ) ∈ Ω) : ContinuousAt (fun x => vertical G x t) u :=
    continuous_re.continuousAt.comp ((hc.continuousAt (ho.mem_nhds ht)).comp
      (f := fun x : ℝ => (⟨x, t⟩ : ℂ)) (hzt t).continuousAt)
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.mp (hvt.continuousAt (ho.mem_nhds (hm u hu)))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨a, ha, ha'⟩ := exists_between (lt_min (lt_min hε hr) (hp u hu))
  obtain ⟨⟨haε, har⟩, hav⟩ := (lt_min_iff.mp ha').imp_left lt_min_iff.mp
  let l := v u - a
  let k := v u + a
  have hl : 0 ≤ l := by unfold l; linarith
  have hk : 0 ≤ k := by unfold k; linarith
  have hL : (⟨u, l⟩ : ℂ) ∈ Ω := hr' (show dist l (v u) < r by simpa [l, Real.dist_eq, abs_of_pos ha])
  have hR : (⟨u, k⟩ : ℂ) ∈ Ω := hr' (show dist k (v u) < r by simpa [k, Real.dist_eq, abs_of_pos ha])
  have hl' := (hs u hu l hl hL).1.mpr (sub_lt_self _ ha)
  have hk' := (hs u hu k hk hR).2.mpr (lt_add_of_pos_right _ ha)
  have h : ∀ᶠ x in 𝓝 u, b ≤ x → dist (v x) (v u) < ε := by
    filter_upwards [hne l hL, hne k hR, continuousAt_const.eventually_lt (hct l hL) hl',
      (hct k hR).eventually_lt continuousAt_const hk'] with x hL' hR' h₁ h₂ hx
    have hh₁ := (hs x hx l hl hL').1.mp h₁
    have hh₂ := (hs x hx k hk hR').2.mp h₂
    rw [Real.dist_eq, abs_lt]
    dsimp only [l, k] at hh₁ hh₂
    constructor <;> linarith
  filter_upwards [h.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with x hx hx' using hx hx'

end Hilbert16.CauchyGreen
end
end -- module Hilbert16.CauchyGreen.Tube

section -- module Hilbert16.CauchyGreen.Sides



/-! A corrected domain from sign margins and vertical slope bounds (§5.25(iv)). -/

noncomputable section

namespace Hilbert16.CauchyGreen

open Set Complex Filter Topology Metric

/-- The inputs to Step 6 of the proof of Proposition 5.25. Here v is the old upper
side, r the radius of the interval about it and m a lower bound on the old slope
in absolute value. -/
public structure SideData (Ω D : Set ℂ) (b : ℝ) (F e : ℂ → ℂ) (v r m : ℝ → ℝ) (δ : ℝ) : Prop where
  ho : IsOpen Ω
  hs : D ⊆ Ω
  hf : DifferentiableOn ℝ F Ω
  he : DifferentiableOn ℝ e Ω
  symmetric : ∀ z ∈ Ω, conjCLE z ∈ Ω ∧ ((F + e) (conjCLE z)).re = ((F + e) z).re
  buffer : closedTube b (v + r) ⊆ D
  radius : ∀ u, b ≤ u → 0 < r u ∧ r u ≤ v u
  margin : ∀ u, b ≤ u → 0 < m u ∧ δ < m u * r u
  zero : ∀ u, b ≤ u → vertical F u (v u) = 0
  slope : ∀ u, b ≤ u → ∀ t ∈ Ioo (v u - r u) (v u + r u),
    (fderiv ℝ F ⟨u, t⟩ I).re ≤ -m u ∧ ‖fderiv ℝ e ⟨u, t⟩ I‖ < m u
  error : ∀ z ∈ Ω, |(e z).re| ≤ δ
  below : ∀ u, b ≤ u → ∀ t, 0 ≤ t → t < v u - r u → δ < vertical F u t
  above : ∀ u, b ≤ u → ∀ t, v u + r u < t → (⟨u, t⟩ : ℂ) ∈ Ω → vertical F u t < -δ

namespace SideData
variable {Ω D : Set ℂ} {b : ℝ} {F e : ℂ → ℂ} {v r m : ℝ → ℝ} {δ : ℝ}
  (H : SideData Ω D b F e v r m δ)
include H

lemma vertical_mem {u : ℝ} (hu : b ≤ u) {t : ℝ} (ht : t ∈ Icc (v u - r u) (v u + r u)) :
    (⟨u, t⟩ : ℂ) ∈ Ω := by
  apply H.hs
  apply H.buffer
  have hn := (sub_nonneg.mpr (H.radius u hu).2).trans ht.1
  exact ⟨hu, by simpa [abs_of_nonneg hn] using ht.2⟩

lemma exists_upper {u : ℝ} (hu : b ≤ u) :
    ∃ w ∈ Ioo (v u - r u) (v u + r u), |w - v u| ≤ δ / m u ∧
      ∀ t, 0 ≤ t → (⟨u, t⟩ : ℂ) ∈ Ω →
        (0 < vertical (F + e) u t ↔ t < w) ∧ (vertical (F + e) u t < 0 ↔ w < t) := by
  let S := Icc (v u - r u) (v u + r u)
  have hf (t : ℝ) (ht : t ∈ S) := H.hf.differentiableAt (H.ho.mem_nhds (H.vertical_mem hu ht))
  have he (t : ℝ) (ht : t ∈ S) := H.he.differentiableAt (H.ho.mem_nhds (H.vertical_mem hu ht))
  have h₁ : ContinuousOn (vertical F u) S :=
    fun t ht => (vertical_derivative (hf t ht)).continuousAt.continuousWithinAt
  have h₂ : ContinuousOn (vertical (F + e) u) S :=
    fun t ht => (vertical_derivative ((hf t ht).add (he t ht))).continuousAt.continuousWithinAt
  have hsum (t : ℝ) : vertical (F + e) u t = vertical F u t + (e ⟨u, t⟩).re := rfl
  obtain ⟨w, hw, hmove, _, hsign⟩ := side_root (H.radius u hu).1 (H.margin u hu).1
    (H.margin u hu).2 h₁ h₂ (H.zero u hu) (by
      intro t ht
      rw [hsum, add_sub_cancel_left]
      exact H.error _ (H.vertical_mem hu ht)) (by
      intro t ht
      have hd := vertical_derivative (hf t (Ioo_subset_Icc_self ht))
      exact ⟨hd.differentiableAt, hd.deriv.trans_le (H.slope u hu t ht).1⟩) (by
      intro t ht
      exact corrected_slope (hf t (Ioo_subset_Icc_self ht)) (he t (Ioo_subset_Icc_self ht))
        (H.slope u hu t ht).1 (H.slope u hu t ht).2)
  refine ⟨w, hw, hmove, fun t ht hz => ?_⟩
  by_cases h : t < v u - r u
  · have hp := H.below u hu t ht h
    have hh : 0 < vertical (F + e) u t := by rw [hsum]; linarith [(abs_le.mp (H.error _ hz)).1]
    exact ⟨iff_of_true hh (h.trans hw.1), iff_of_false hh.not_gt (h.trans hw.1).not_gt⟩
  by_cases h' : v u + r u < t
  · have hp := H.above u hu t h' hz
    have hh : vertical (F + e) u t < 0 := by rw [hsum]; linarith [(abs_le.mp (H.error _ hz)).2]
    exact ⟨iff_of_false hh.not_gt (hw.2.trans h').not_gt, iff_of_true hh (hw.2.trans h')⟩
  exact hsign t ⟨le_of_not_gt h, le_of_not_gt h'⟩

/-- The new side is continuous and the positive region is a single connected domain.
Even its closure stays inside the cutoff domain. -/
theorem exists_tube : ∃ w : ℝ → ℝ, Continuous w ∧
    (∀ u, b ≤ u → 0 < w u ∧ |w u - v u| ≤ δ / m u) ∧
    tube b w = {z ∈ Ω | b < z.re ∧ 0 < ((F + e) z).re} ∧
    IsOpen (tube b w) ∧ IsConnected (tube b w) ∧ closure (tube b w) ⊆ D ∧
    ∀ z ∈ frontier (tube b w), ((F + e) z).re = 0 ∨ z.re = b := by
  choose! w hw hd hs using fun (u : ℝ) (hu : b ≤ u) => H.exists_upper hu
  have hp (u : ℝ) (hu : b ≤ u) : 0 < w u :=
    (sub_nonneg.mpr (H.radius u hu).2).trans_lt (hw u hu).1
  have hm (u : ℝ) (hu : b ≤ u) : (⟨u, w u⟩ : ℂ) ∈ Ω :=
    H.vertical_mem hu (Ioo_subset_Icc_self (hw u hu))
  let k := fun u => w (max b u)
  have hk (u : ℝ) (hu : b ≤ u) : k u = w u := congrArg w (max_eq_right hu)
  have hkc : Continuous k :=
    (continuous_side H.ho (H.hf.add H.he).continuousOn hp hm hs).comp_continuous
      (continuous_const.max continuous_id) (fun x => le_max_left b x)
  have hkp (u : ℝ) (hu : b ≤ u) : 0 < k u := by rw [hk u hu]; exact hp u hu
  have hsub : closedTube b k ⊆ D := by
    rintro z ⟨hu, ht⟩
    rw [hk z.re hu] at ht
    exact H.buffer ⟨hu, ht.trans (hw z.re hu).2.le⟩
  have hsign (z : ℂ) (hz : z ∈ Ω) (hu : b ≤ z.re) :
      (0 < ((F + e) z).re ↔ |z.im| < k z.re) ∧ (((F + e) z).re < 0 ↔ k z.re < |z.im|) := by
    rw [hk z.re hu]
    rcases le_total 0 z.im with ht | ht
    · rw [abs_of_nonneg ht]
      exact hs z.re hu z.im ht hz
    · rw [abs_of_nonpos ht, ← (H.symmetric z hz).2]
      exact hs z.re hu (-z.im) (neg_nonneg.mpr ht) (H.symmetric z hz).1
  refine ⟨k, hkc, fun u hu => ⟨hkp u hu, by rw [hk u hu]; exact hd u hu⟩, ?_,
    tube_isOpen hkc, tube_isConnected hkc hkp, ?_, ?_⟩
  · ext z
    constructor
    · rintro ⟨hu, ht⟩
      have hz := H.hs (hsub ⟨hu.le, ht.le⟩)
      exact ⟨hz, hu, (hsign z hz hu.le).1.mpr ht⟩
    · rintro ⟨hz, hu, ht⟩
      exact ⟨hu, (hsign z hz hu.le).1.mp ht⟩
  · rwa [closure_tube hkc hkp]
  · rw [frontier_tube hkc hkp]
    rintro z ⟨hz, h | h⟩
    · exact Or.inr h
    left
    obtain ⟨h₁, h₂⟩ := hsign z (H.hs (hsub hz)) hz.1
    rw [h] at h₁ h₂
    exact le_antisymm (le_of_not_gt (mt h₁.mp (lt_irrefl _))) (le_of_not_gt (mt h₂.mp (lt_irrefl _)))

end SideData
end Hilbert16.CauchyGreen
end
end -- module Hilbert16.CauchyGreen.Sides

section -- module Hilbert16.Maximum.Barrier



/-!
# The Phragmén–Lindelöf argument of §6.2

Domains may have curved sides. Only the left truncations need
be bounded. No conformal equivalence with a horizontal strip
is assumed. The barrier is the real part of a holomorphic function.
-/

noncomputable section
open Set Filter Complex Bornology
open scoped Topology

namespace Hilbert16.Maximum

variable {Ω : Set ℂ} {F W ψ : ℂ → ℂ} {C : ℝ}

public def LeftBounded (Ω : Set ℂ) : Prop := ∀ R : ℝ, IsBounded (Ω ∩ re ⁻¹' Iio R)

theorem LeftBounded.mono (h : LeftBounded Ω) {U : Set ℂ} (hU : U ⊆ Ω) : LeftBounded U :=
  fun R => (h R).subset (inter_subset_inter_left _ hU)

theorem leftBounded_of_strip {b w : ℝ} (h : ∀ z ∈ Ω, b ≤ z.re ∧ |z.im| ≤ w) :
    LeftBounded Ω := by
  intro R
  refine ((Metric.isBounded_Icc b R).reProdIm (Metric.isBounded_Icc (-w) w)).subset ?_
  intro z hz
  exact ⟨⟨(h z hz.1).1, le_of_lt hz.2⟩, abs_le.mp (h z hz.1).2⟩

/-- Either boundary of a truncation lies on the original frontier
or the cutting line. -/
theorem frontier_cut {α : Type*} [TopologicalSpace α] (s t : Set α) :
    frontier (s ∩ t) ⊆ frontier s ∪ (s ∩ frontier t) := by
  intro z hz
  rcases frontier_inter_subset _ _ hz with ⟨h,_⟩ | ⟨h,h'⟩
  · exact Or.inl h
  · rw [closure_eq_self_union_frontier] at h
    exact h.elim (fun hv => Or.inr ⟨hv,h'⟩) Or.inl

theorem truncate (hΩ : LeftBounded Ω) (hF : DiffContOnCl ℂ F Ω)
    (hb : ∀ z ∈ frontier Ω, ‖F z‖ ≤ C) (R : ℝ)
    (hr : ∀ z ∈ Ω, R ≤ z.re → ‖F z‖ ≤ C) (z : ℂ) (hz : z ∈ Ω) : ‖F z‖ ≤ C := by
  rcases le_or_gt R z.re with h | h
  · exact hr z hz h
  refine norm_le_of_forall_mem_frontier_norm_le (hΩ R) (hF.mono inter_subset_left)
    ?_ (subset_closure ⟨hz,h⟩)
  intro w hw
  rcases frontier_cut _ _ hw with h | ⟨h,he⟩
  · exact hb w h
  have he' := continuous_re.frontier_preimage_subset (Iio R) he
  rw [frontier_Iio] at he'
  exact hr w h (show w.re = R from he').ge

/-- The barrier dominates logarithmic growth on every sufficiently
far right vertical line, for every positive damping coefficient. -/
public def Dominates (Ω : Set ℂ) (F W : ℂ → ℂ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ b : ℝ, ∃ R : ℝ, ∀ z ∈ Ω, R ≤ z.re →
    ‖F z‖ ≤ Real.exp (δ * (W z).re + b)

theorem of_barrier (hΩ : LeftBounded Ω) (hF : DiffContOnCl ℂ F Ω)
    (hW : DiffContOnCl ℂ W Ω) (hw : ∀ z ∈ frontier Ω, 0 ≤ (W z).re)
    (hdom : Dominates Ω F W) (hC : 0 ≤ C) (hb : ∀ z ∈ frontier Ω, ‖F z‖ ≤ C)
    (z : ℂ) (hz : z ∈ Ω) : ‖F z‖ ≤ C := by
  apply le_of_forall_gt_imp_ge_of_dense
  intro M hM
  have hpos := hC.trans_lt hM
  let H := fun (δ : ℝ) (w : ℂ) => F w * exp (-(δ : ℂ) * W w)
  have hd (δ : ℝ) : DiffContOnCl ℂ (H δ) Ω :=
    ⟨hF.differentiableOn.mul ((hW.differentiableOn.const_mul _).cexp),
      hF.continuousOn.mul ((continuousOn_const.mul hW.continuousOn).cexp)⟩
  have he (δ : ℝ) (w : ℂ) : ‖H δ w‖ = ‖F w‖ * Real.exp (-(δ * (W w).re)) := by
    simp [H, norm_exp, mul_re]
  have hl (δ : ℝ) (hδ : 0 < δ) : ‖H δ z‖ ≤ M := by
    obtain ⟨R,hR⟩ := hdom δ hδ (Real.log M)
    refine truncate hΩ (hd δ) ?_ R ?_ z hz
    · intro w wh
      rw [he]
      refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans ((hb w wh).trans hM.le)
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hδ.le (hw w wh)))
    · intro w wh hu
      rw [he]
      calc
        _ ≤ Real.exp (δ * (W w).re + Real.log M) * Real.exp (-(δ * (W w).re)) :=
          mul_le_mul_of_nonneg_right (hR w wh hu) (Real.exp_pos _).le
        _ = M := by rw [← Real.exp_add, add_assoc, add_neg_cancel_comm_assoc, Real.exp_log hpos]
  have ht : Continuous (fun δ : ℝ => ‖H δ z‖) := by unfold H; fun_prop
  have hlim : Tendsto (fun δ : ℝ => ‖H δ z‖) (𝓝[>] 0) (𝓝 ‖F z‖) := by
    simpa [H] using (ht.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  exact le_of_tendsto hlim (mem_of_superset self_mem_nhdsWithin hl)

/-- Uniform escape of the real part of the logarithmic coordinate. -/
public def Escapes (Ω : Set ℂ) (ψ : ℂ → ℂ) : Prop :=
  ∀ t : ℝ, ∃ R : ℝ, ∀ z ∈ Ω, R ≤ z.re → t ≤ (ψ z).re

theorem Escapes.mono (h : Escapes Ω ψ) {U : Set ℂ} (hU : U ⊆ Ω) : Escapes U ψ :=
  fun t => let ⟨R,hR⟩ := h t; ⟨R,fun z hz => hR z (hU hz)⟩

private theorem exp_dominates {a b d : ℝ} (hb : 0 ≤ b) (hab : b < a) (hd : 0 < d)
    (A B : ℝ) : ∀ᶠ x : ℝ in atTop, A * Real.exp (b*x) + B ≤ d * Real.exp (a*x) := by
  have h : Tendsto (fun x : ℝ => d * Real.exp ((a-b)*x)) atTop atTop :=
    (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (sub_pos.mpr hab))).const_mul_atTop hd
  filter_upwards [eventually_ge_atTop 0,h.eventually (eventually_ge_atTop (A+|B|))] with x hx he
  have h1 := Real.one_le_exp (mul_nonneg hb hx)
  have hB : B ≤ |B| * Real.exp (b*x) :=
    (le_abs_self B).trans (le_mul_of_one_le_right (abs_nonneg B) h1)
  calc
    _ ≤ (A + |B|) * Real.exp (b*x) := by rw [add_mul]; exact add_le_add_right hB _
    _ ≤ (d * Real.exp ((a-b)*x)) * Real.exp (b*x) :=
      mul_le_mul_of_nonneg_right he (Real.exp_pos _).le
    _ = _ := by rw [mul_assoc, ← Real.exp_add, sub_mul, sub_add_cancel]

public def exponentialBarrier (ψ : ℂ → ℂ) (a θ : ℝ) (z : ℂ) : ℂ :=
  exp ((a : ℂ) * (ψ z - (θ : ℂ) * I))

theorem exponentialBarrier_re (a θ : ℝ) (z : ℂ) :
    (exponentialBarrier ψ a θ z).re =
      Real.exp (a * (ψ z).re) * Real.cos (a * ((ψ z).im - θ)) := by
  simp [exponentialBarrier, exp_re, mul_re, mul_im]

/-- An exponential barrier with a strict angular margin dominates
growth of strictly smaller order. -/
theorem exponential (hΩ : LeftBounded Ω) (hF : DiffContOnCl ℂ F Ω)
    (hψ : DiffContOnCl ℂ ψ Ω) (hx : Escapes Ω ψ)
    {a b θ φ A B : ℝ} (hb : 0 ≤ b) (hba : b < a) (hφ : 0 ≤ φ) (hφ' : φ < Real.pi/2)
    (hang : ∀ z ∈ closure Ω, |a * ((ψ z).im - θ)| ≤ φ)
    (hg : ∀ z ∈ Ω, ‖F z‖ ≤ Real.exp (A * Real.exp (b * (ψ z).re) + B))
    (hC : 0 ≤ C) (hbd : ∀ z ∈ frontier Ω, ‖F z‖ ≤ C)
    (z : ℂ) (hz : z ∈ Ω) : ‖F z‖ ≤ C := by
  let W := exponentialBarrier ψ a θ
  have hd : DiffContOnCl ℂ W Ω :=
    ⟨((hψ.differentiableOn.sub_const _).const_mul _).cexp,
      (continuousOn_const.mul (hψ.continuousOn.sub continuousOn_const)).cexp⟩
  have hp : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hφ'⟩
  have hw (w : ℂ) (hw : w ∈ closure Ω) : Real.cos φ * Real.exp (a * (ψ w).re) ≤ (W w).re := by
    rw [show W = exponentialBarrier ψ a θ from rfl, exponentialBarrier_re, mul_comm]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    rw [← Real.cos_abs (a * _)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) (hang w hw)
  refine of_barrier hΩ hF hd (fun w hw' => (mul_nonneg hp.le (Real.exp_pos _).le).trans
    (hw w (frontier_subset_closure hw'))) ?_ hC hbd z hz
  intro δ hδ c
  obtain ⟨r,hr⟩ := eventually_atTop.mp (exp_dominates hb hba (mul_pos hδ hp) A (B-c))
  obtain ⟨R,hR⟩ := hx r
  refine ⟨R,fun w wh hu => (hg w wh).trans (Real.exp_le_exp.mpr ?_)⟩
  have h₁ := hr _ (hR w wh hu)
  have h₂ := mul_le_mul_of_nonneg_left (hw w (subset_closure wh)) hδ.le
  linarith

end Hilbert16.Maximum
end
end -- module Hilbert16.Maximum.Barrier

section -- module Hilbert16.Maximum.Two



/-!
# Removing the real-ray bound (Lemma 6.6(ii)–(iii), Theorem 6.8)

A faster exponential barrier applies on either half of the domain.
After this gives boundedness, a slower barrier applies on the whole
domain. The final constant is independent of the real-ray bound.
-/

open Set Complex

namespace Hilbert16.Maximum

variable {Ω : Set ℂ} {F ψ : ℂ → ℂ} {C : ℝ}

public def half (Ω : Set ℂ) (s : ℝ) : Set ℂ := Ω ∩ (fun z : ℂ => s * z.im) ⁻¹' Ioi 0

public structure Geometry (Ω : Set ℂ) (ψ : ℂ → ℂ) : Prop where
  bounded : LeftBounded Ω
  holomorphic : DiffContOnCl ℂ ψ Ω
  escapes : Escapes Ω ψ
  width : ∀ z ∈ closure Ω, |(ψ z).im| ≤ 5 * Real.pi / 8
  upper : ∀ z ∈ closure Ω, 0 ≤ z.im → -(Real.pi / 8) ≤ (ψ z).im
  lower : ∀ z ∈ closure Ω, z.im ≤ 0 → (ψ z).im ≤ Real.pi / 8

theorem Geometry.half_angle (D : Geometry Ω ψ) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (z : ℂ) (hz : z ∈ closure (half Ω s)) :
    |5/4 * ((ψ z).im - s * Real.pi/4)| ≤ 15 * Real.pi / 32 := by
  have hz' : z ∈ closure Ω := closure_mono inter_subset_left hz
  have hv : 0 ≤ s * z.im := by
    have h : IsClosed {w : ℂ | 0 ≤ s * w.im} :=
      isClosed_le continuous_const (continuous_const.mul continuous_im)
    exact closure_minimal (fun _ hw => (show 0 < s * _ from hw.2).le) h hz
  have hw := abs_le.mp (D.width z hz')
  rw [abs_le]
  rcases hs with rfl | rfl
  · have hu := D.upper z hz' (by simpa using hv)
    constructor <;> linarith
  · have hl := D.lower z hz' (by simpa using hv)
    constructor <;> linarith

/-- Lemma 6.6(ii). The constant may depend on the bound on the real ray. -/
theorem Geometry.half_bound (D : Geometry Ω ψ) {s A B : ℝ} (hs : s = 1 ∨ s = -1)
    (hF : DiffContOnCl ℂ F (half Ω s))
    (hg : ∀ z ∈ half Ω s, ‖F z‖ ≤ Real.exp (A * Real.exp (ψ z).re + B))
    (hC : 0 ≤ C) (hb : ∀ z ∈ frontier (half Ω s), ‖F z‖ ≤ C)
    (z : ℂ) (hz : z ∈ half Ω s) : ‖F z‖ ≤ C := by
  apply exponential (D.bounded.mono inter_subset_left) hF (D.holomorphic.mono inter_subset_left)
    (D.escapes.mono inter_subset_left) (b := 1) (A := A) (B := B) (by norm_num) (by norm_num)
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (D.half_angle hs) _ hC hb z hz
  simpa only [one_mul, half] using hg

/-- Lemma 6.6(iii). On the whole domain the input is bounded. -/
theorem Geometry.whole_bound (D : Geometry Ω ψ) (hF : DiffContOnCl ℂ F Ω)
    {L : ℝ} (hg : ∀ z ∈ Ω, ‖F z‖ ≤ L)
    (hC : 0 ≤ C) (hb : ∀ z ∈ frontier Ω, ‖F z‖ ≤ C)
    (z : ℂ) (hz : z ∈ Ω) : ‖F z‖ ≤ C := by
  refine exponential D.bounded hF D.holomorphic D.escapes (a := 1/2) (b := 0) (θ := 0)
    (φ := 5 * Real.pi / 16) (A := 0) (B := L) le_rfl (by norm_num)
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) ?_ ?_ hC hb z hz
  · intro w hw
    have := abs_le.mp (D.width w hw)
    rw [abs_le]
    constructor <;> linarith
  · intro w hw
    rw [zero_mul, zero_add]
    exact (hg w hw).trans (by linarith [Real.add_one_le_exp L])

/-- A boundary estimate, a possibly much larger real-ray estimate
and double exponential growth imply the boundary estimate everywhere. -/
theorem Geometry.two_bounds (D : Geometry Ω ψ) (hF : DiffContOnCl ℂ F Ω) {A B L : ℝ}
    (hg : ∀ z ∈ Ω, ‖F z‖ ≤ Real.exp (A * Real.exp (ψ z).re + B))
    (hr : ∀ z ∈ Ω, z.im = 0 → ‖F z‖ ≤ L)
    (hC : 0 ≤ C) (hb : ∀ z ∈ frontier Ω, ‖F z‖ ≤ C)
    (z : ℂ) (hz : z ∈ Ω) : ‖F z‖ ≤ C := by
  have h (s : ℝ) (hs : s = 1 ∨ s = -1) : ∀ w ∈ half Ω s, ‖F w‖ ≤ max C L := by
    apply D.half_bound hs (hF.mono inter_subset_left) (fun w hw => hg w hw.1)
      (hC.trans (le_max_left _ _))
    intro w hw
    rcases frontier_cut _ _ hw with h | ⟨h,he⟩
    · exact (hb _ h).trans (le_max_left _ _)
    have hc : Continuous (fun v : ℂ => s * v.im) := continuous_const.mul continuous_im
    have he' := hc.frontier_preimage_subset (Ioi 0) he
    rw [frontier_Ioi] at he'
    have sne : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
    exact (hr _ h ((mul_eq_zero.mp he').resolve_left sne)).trans (le_max_right _ _)
  refine D.whole_bound hF (L := max C L) ?_ hC hb z hz
  intro w hw
  rcases lt_trichotomy w.im 0 with hn | h0 | hp
  · exact h (-1) (Or.inr rfl) w ⟨hw, by simpa using hn⟩
  · exact (hr w hw h0).trans (le_max_right _ _)
  · exact h 1 (Or.inl rfl) w ⟨hw, by simpa using hp⟩

end Hilbert16.Maximum
end -- module Hilbert16.Maximum.Two

section -- module Hilbert16.Maximum.Weights



/-!
# The weighted setting of Hypothesis 6.5

The cost on a defect support is c_* U_k / 2. Half of the cost
absorbs the holomorphic weight. The other half controls an
integrable envelope. We normalize the weight by exp(-m), where
m is any common upper bound for 0, Hℓ and K_H.
-/

noncomputable section
open Complex Set Filter MeasureTheory
open scoped Topology

namespace Hilbert16.Maximum
open CauchyGreen

public structure Setting where
  Ω : Set ℂ
  b : ℝ
  w : ℝ
  ψ : ℂ → ℂ
  L : ℂ → ℂ
  Z : ℂ → ℂ
  G : ℂ → ℂ
  geom : Geometry Ω ψ
  isOpen : IsOpen Ω
  w_nonneg : 0 ≤ w
  strip : ∀ z ∈ Ω, b < z.re ∧ |z.im| < w/2
  hL : DiffContOnCl ℂ L Ω
  hZ : DiffContOnCl ℂ Z Ω
  hG : ContDiffOn ℝ 1 G Ω
  cont : ContinuousOn G (closure Ω)
  lowerZ : ∀ z ∈ closure Ω, -1 ≤ (Z z).re
  upperL : ∀ z ∈ Ω, (L z).re ≤ 2 * Real.exp (ψ z).re
  sides : ∀ z ∈ frontier Ω, (L z).re = 0 ∨ z.re = b
  Cg : ℝ
  Bg : ℝ
  Bfront : ℝ
  Cg_nonneg : 0 ≤ Cg
  growth : ∀ z ∈ Ω, ‖G z‖ ≤ Real.exp (Cg * Real.exp (ψ z).re + Bg)
  boundary : ∀ z ∈ frontier Ω, ‖G z‖ ≤ Real.exp (Cg * (Z z).re + Bfront)
  q : ℕ
  support : Fin q → Set ℂ
  cost : Fin q → ℂ → ℝ
  M : ℝ
  M_nonneg : 0 ≤ M
  defect : ∀ z ∈ Ω, ‖dbar G z‖ ≤
    ∑ i, (support i).indicator (fun v => Real.exp (-2 * cost i v)) z
  half_cost : ∀ i z, z ∈ Ω → z ∈ support i → Real.exp (-cost i z) ≤ M * Real.exp (-z.re)
  cost_nonneg : ∀ i z, z ∈ Ω → z ∈ support i → 0 ≤ cost i z
  grows : ∀ i (H : ℝ), 0 < H → ∃ R : ℝ, ∀ z ∈ Ω, z ∈ support i → R ≤ z.re →
    H * (L z).re ≤ cost i z

namespace Setting
variable (S : Setting)

/-- The set whose supremum is max(0,Hℓ,K_H) in (6.3). -/
public def charges (H : ℝ) : Set ℝ :=
  {0} ∪ (fun z => H * (S.L z).re) '' frontier S.Ω ∪
    ⋃ i, (fun z => H * (S.L z).re - S.cost i z) '' (S.Ω ∩ S.support i)

private theorem bounded_left (H R : ℝ) :
    ∃ c : ℝ, ∀ z ∈ closure S.Ω, z.re < R → H * (S.L z).re ≤ c := by
  let T := S.Ω ∩ re ⁻¹' Iio R
  have hc : IsCompact (closure T) := (S.geom.bounded R).isCompact_closure
  have hsub : closure T ⊆ closure S.Ω := closure_mono inter_subset_left
  have hL : ContinuousOn (fun z => H * (S.L z).re) (closure T) :=
    continuousOn_const.mul (continuous_re.comp_continuousOn (S.hL.continuousOn.mono hsub))
  obtain ⟨c,hc'⟩ := hc.bddAbove_image hL
  refine ⟨c,fun z hz hr => hc' ⟨z,?_,rfl⟩⟩
  rw [mem_closure_iff_nhds]
  intro V hv
  have hu : re ⁻¹' Iio R ∈ 𝓝 z := (isOpen_Iio.preimage continuous_re).mem_nhds hr
  obtain ⟨y,⟨h₁,h₂⟩,h₃⟩ := mem_closure_iff_nhds.mp hz _ (inter_mem hv hu)
  exact ⟨y,h₁,h₃,h₂⟩

theorem bddAbove_charges (H : ℝ) (hH : 0 < H) : BddAbove (S.charges H) := by
  choose R hR using (fun i => S.grows i H hH)
  obtain ⟨r,hr⟩ := (finite_range R).bddAbove
  obtain ⟨c,hc⟩ := S.bounded_left H (max S.b r + 1)
  refine ⟨max 0 c,?_⟩
  rintro _ ((h | ⟨z,hz,rfl⟩) | h)
  · subst_vars
    exact le_max_left _ _
  · rcases S.sides z hz with h | h
    · simp [h]
    · exact (hc z (frontier_subset_closure hz) (by rw [h]; linarith [le_max_left S.b r])).trans
        (le_max_right _ _)
  · obtain ⟨i,z,⟨hz,hj⟩,rfl⟩ := mem_iUnion.mp h
    rcases le_or_gt (R i) z.re with hu | hu
    · exact (sub_nonpos.mpr (hR i z hz hj hu)).trans (le_max_left _ _)
    · have h₀ : R i ≤ r := hr (mem_range_self i)
      have h₁ := hc z (subset_closure hz) (by linarith [le_max_right S.b r])
      exact ((sub_le_self _ (S.cost_nonneg i z hz hj)).trans h₁).trans (le_max_right _ _)

public def weight (C H m : ℝ) (z : ℂ) : ℂ := exp (H * S.L z - C * S.Z z - m)

theorem norm_weight (C H m : ℝ) (z : ℂ) :
    ‖S.weight C H m z‖ = Real.exp (H * (S.L z).re - C * (S.Z z).re - m) := by
  simp [weight, norm_exp, mul_re]

theorem hol_weight (C H m : ℝ) : DiffContOnCl ℂ (S.weight C H m) S.Ω :=
  ⟨(((S.hL.differentiableOn.const_mul _).sub
    (S.hZ.differentiableOn.const_mul _)).sub_const _).cexp,
    (((continuousOn_const.mul S.hL.continuousOn).sub
      (continuousOn_const.mul S.hZ.continuousOn)).sub continuousOn_const).cexp⟩

public def weighted (C H m : ℝ) (z : ℂ) : ℂ := S.weight C H m z * S.G z

theorem diff_weighted (C H m : ℝ) : ContDiffOn ℝ 1 (S.weighted C H m) S.Ω := by
  have hw : AnalyticOnNhd ℝ (S.weight C H m) S.Ω := fun z hz =>
    ((S.hol_weight C H m).differentiableOn.analyticAt (S.isOpen.mem_nhds hz)).restrictScalars
  exact (hw.contDiffOn S.isOpen.uniqueDiffOn).mul S.hG

theorem dbar_weighted (C H m : ℝ) {z : ℂ} (hz : z ∈ S.Ω) :
    dbar (S.weighted C H m) z = S.weight C H m z * dbar S.G z := by
  have h := ((S.hol_weight C H m).differentiableOn z hz).differentiableAt (S.isOpen.mem_nhds hz)
  have h' := ((S.hG.differentiableOn one_ne_zero) z hz).differentiableAt (S.isOpen.mem_nhds hz)
  unfold weighted
  rw [dbar_mul (h.restrictScalars ℝ) h', dbar_eq_zero h, mul_zero, add_zero]

public def mass (C : ℝ) : ℝ := Real.exp C * S.q * S.M

theorem mass_nonneg (C : ℝ) : 0 ≤ S.mass C :=
  mul_nonneg (mul_nonneg (Real.exp_pos _).le (Nat.cast_nonneg _)) S.M_nonneg

variable {C H m : ℝ}

theorem weighted_defect (hC : 0 ≤ C) (hm : m ∈ upperBounds (S.charges H)) {z : ℂ} (hz : z ∈ S.Ω) :
    ‖dbar (S.weighted C H m) z‖ ≤ S.mass C * Real.exp (-z.re) := by
  rw [S.dbar_weighted _ _ _ hz, norm_mul]
  apply (mul_le_mul_of_nonneg_left (S.defect z hz) (norm_nonneg _)).trans
  rw [Finset.mul_sum]
  have hi (i : Fin S.q) :
      ‖S.weight C H m z‖ * (S.support i).indicator (fun v => Real.exp (-2 * S.cost i v)) z ≤
        Real.exp C * (S.M * Real.exp (-z.re)) := by
    by_cases hj : z ∈ S.support i
    · rw [indicator_of_mem hj, S.norm_weight, ← Real.exp_add]
      have h₀ : H * (S.L z).re - S.cost i z ≤ m :=
        hm (Or.inr (mem_iUnion_of_mem i ⟨z,⟨hz,hj⟩,rfl⟩))
      have he := mul_le_mul_of_nonneg_left (S.lowerZ z (subset_closure hz)) hC
      calc
        _ ≤ Real.exp (C + -S.cost i z) := Real.exp_le_exp.mpr (by linarith)
        _ ≤ _ := by
          rw [Real.exp_add]
          exact mul_le_mul_of_nonneg_left (S.half_cost i z hz hj) (Real.exp_pos _).le
    · rw [indicator_of_notMem hj, mul_zero]
      exact mul_nonneg (Real.exp_pos _).le (mul_nonneg S.M_nonneg (Real.exp_pos _).le)
  refine (Finset.sum_le_sum (fun i _ => hi i)).trans_eq ?_
  simp [mass, mul_assoc, mul_left_comm, mul_comm]

theorem weighted_boundary (hC : S.Cg ≤ C) (hm : m ∈ upperBounds (S.charges H))
    {z : ℂ} (hz : z ∈ frontier S.Ω) : ‖S.weighted C H m z‖ ≤ Real.exp (S.Bfront + C) := by
  have h₀ : H * (S.L z).re ≤ m := hm (Or.inl (Or.inr ⟨z,hz,rfl⟩))
  have he := mul_le_mul_of_nonneg_left (S.lowerZ z (frontier_subset_closure hz)) (sub_nonneg.mpr hC)
  unfold weighted
  rw [norm_mul, S.norm_weight]
  refine (mul_le_mul_of_nonneg_left (S.boundary z hz) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith [S.Cg_nonneg]

theorem weighted_growth (hC : 0 ≤ C) (hH : 0 ≤ H) (hm : m ∈ upperBounds (S.charges H))
    {z : ℂ} (hz : z ∈ S.Ω) : ‖S.weighted C H m z‖ ≤
      Real.exp ((2*H+S.Cg) * Real.exp (S.ψ z).re + (C+S.Bg)) := by
  have h₀ : 0 ≤ m := hm (Or.inl (Or.inl rfl))
  have hl := mul_le_mul_of_nonneg_left (S.upperL z hz) hH
  have he := mul_le_mul_of_nonneg_left (S.lowerZ z (subset_closure hz)) hC
  unfold weighted
  rw [norm_mul, S.norm_weight]
  refine (mul_le_mul_of_nonneg_left (S.growth z hz) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith

end Setting
end Hilbert16.Maximum
end
end -- module Hilbert16.Maximum.Weights

section -- module Hilbert16.CauchyGreen.Band



/-! The geometry used by the two maximum principles, constructed from uncorrected
side and angle estimates and the holomorphic adjustments of §5.25. -/

noncomputable section

namespace Hilbert16.CauchyGreen

open Set Complex MeasureTheory Filter Topology Maximum

/-- The widened region needed for value estimates is smaller than the interval
of radii r used to prove stability of the sides. -/
public def widened (b : ℝ) (v m : ℝ → ℝ) (δ : ℝ) := closedTube b (fun u => v u + δ / m u)

/-- Sufficient geometric estimates on the uncorrected scale and side function.
Here O is the outer domain and D is the domain of holomorphy of the adjustments. -/
public structure Band where
  O : Set ℂ
  D : Set ℂ
  outerOpen : IsOpen O
  innerOpen : IsOpen D
  inner : D ⊆ O
  reflect : ∀ z ∈ O, conjCLE z ∈ O
  b : ℝ
  w : ℝ
  width : 0 ≤ w
  strip : ∀ z ∈ O, |z.im| < w / 2
  f : ℂ → ℂ
  L : ℂ → ℂ
  order : ℕ
  order_pos : 1 ≤ order
  hf : ContDiffOn ℝ order f O
  hL : ContDiffOn ℝ order L O
  f_conj : ∀ z ∈ O, f (conjCLE z) = conjCLE (f z)
  δ : ℝ
  δ_nonneg : 0 ≤ δ
  δ_small : δ ≤ 1 / 4
  scale : Adjustment O D order (Complex.exp ∘ f) δ
  side : Adjustment O D order L δ
  large : ∀ z ∈ O, 16 * δ ≤ Real.exp (f z).re
  v : ℝ → ℝ
  r : ℝ → ℝ
  m : ℝ → ℝ
  buffer : closedTube b (v + r) ⊆ D
  radius : ∀ u, b ≤ u → 0 < r u ∧ r u ≤ v u
  margin : ∀ u, b ≤ u → δ < m u ∧ δ < m u * r u
  zero : ∀ u, b ≤ u → vertical L u (v u) = 0
  slope : ∀ u, b ≤ u → ∀ t ∈ Ioo (v u - r u) (v u + r u),
    (fderiv ℝ L ⟨u, t⟩ I).re ≤ -m u
  below : ∀ u, b ≤ u → ∀ t, 0 ≤ t → t < v u - r u → δ < vertical L u t
  above : ∀ u, b ≤ u → ∀ t, v u + r u < t → (⟨u, t⟩ : ℂ) ∈ O → vertical L u t < -δ
  escape : Escapes (widened b v m δ) f
  angle : ∀ z ∈ widened b v m δ, |(f z).im| ≤ 9 * Real.pi / 16
  upper : ∀ z ∈ widened b v m δ, 0 ≤ z.im → -(Real.pi / 16) ≤ (f z).im
  lowerZ : ∀ z ∈ widened b v m δ, -(1 / 2) ≤ (Complex.exp (f z)).re
  upperL : ∀ z ∈ widened b v m δ, (L z).re ≤ 3 / 2 * Real.exp (f z).re

namespace Band
variable (P : Band)

public def Ω := {z ∈ P.O | P.b < z.re ∧ 0 < (P.side.func z).re}
public def ψ := proxyLog P.f P.scale.error
public def W := widened P.b P.v P.m P.δ

lemma sideData : SideData P.O P.D P.b P.L P.side.error P.v P.r P.m P.δ where
  ho := P.outerOpen
  hs := P.inner
  hf := P.hL.differentiableOn (by exact_mod_cast Nat.ne_of_gt P.order_pos)
  he := (P.side.smooth.differentiable (by exact_mod_cast Nat.ne_of_gt P.order_pos)).differentiableOn
  symmetric := fun z hz => ⟨P.reflect z hz, by rw [P.side.symmetric z hz]; simp⟩
  buffer := P.buffer
  radius := P.radius
  margin := fun u hu => ⟨P.δ_nonneg.trans_lt (P.margin u hu).1, (P.margin u hu).2⟩
  zero := P.zero
  slope := fun u hu t ht => ⟨P.slope u hu t ht,
    (P.side.vertical_small P.order_pos _).trans_lt (P.margin u hu).1⟩
  error := fun z _ => (abs_re_le_norm _).trans (P.side.small z)
  below := P.below
  above := P.above

theorem domain : IsOpen P.Ω ∧ IsConnected P.Ω ∧ closure P.Ω ⊆ P.W ∧
    (∀ u, P.b < u → (u : ℂ) ∈ P.Ω) ∧
    (∀ z ∈ frontier P.Ω, (P.side.func z).re = 0 ∨ z.re = P.b) := by
  obtain ⟨k, hc, hp, he, h₁, h₂, _, h₃⟩ := P.sideData.exists_tube
  change tube P.b k = P.Ω at he
  rw [← he]
  refine ⟨h₁, h₂, ?_, ?_, h₃⟩
  · rw [closure_tube hc (fun u hu => (hp u hu).1)]
    rintro z ⟨hu, ht⟩
    have h := (abs_le.mp (hp z.re hu).2).2
    exact ⟨hu, ht.trans (by dsimp; linarith)⟩
  · intro u hu
    exact ⟨hu, by simpa using (hp u hu.le).1⟩

lemma W_inner : P.W ⊆ P.D := by
  rintro z ⟨hu, ht⟩
  have hm := P.δ_nonneg.trans_lt (P.margin z.re hu).1
  have hs : P.δ / P.m z.re ≤ P.r z.re :=
    (div_le_iff₀ hm).mpr (by rw [mul_comm]; exact (P.margin z.re hu).2.le)
  exact P.buffer ⟨hu, ht.trans (add_le_add_right hs _)⟩

lemma W_outer : P.W ⊆ P.O := P.W_inner.trans P.inner
lemma closure_W : closure P.Ω ⊆ P.W := P.domain.2.2.1
lemma closure_inner : closure P.Ω ⊆ P.D := P.closure_W.trans P.W_inner
lemma closure_outer : closure P.Ω ⊆ P.O := P.closure_inner.trans P.inner
lemma subset_W : P.Ω ⊆ P.W := subset_closure.trans P.closure_W

lemma rel_small {z : ℂ} (hz : z ∈ P.O) : ‖relative P.f P.scale.error z‖ ≤ 1 / 16 := by
  rw [relative_norm, norm_exp, div_le_iff₀ (Real.exp_pos _)]
  linarith [P.large z hz, P.scale.small z]

lemma exp_ψ {z : ℂ} (hz : z ∈ P.O) : Complex.exp (P.ψ z) = P.scale.func z :=
  exp_proxyLog ((P.rel_small hz).trans_lt (by norm_num))

lemma log_smooth : ContDiffOn ℝ P.order P.ψ P.O ∧ DifferentiableOn ℂ P.ψ P.D :=
  proxyLog_regular P.innerOpen P.inner P.hf P.scale.smooth.contDiffOn
    (fun _ h => (P.rel_small h).trans_lt (by norm_num)) P.scale.hol

lemma log_error {z : ℂ} (hz : z ∈ P.O) : ‖P.ψ z - P.f z‖ ≤ 3 / 32 := by
  have hs := P.rel_small hz
  have h := proxyLog_bound (hs.trans (by norm_num))
  rw [← relative_norm] at h
  exact h.trans (by linarith)

lemma log_conj {z : ℂ} (hz : z ∈ P.O) : P.ψ (conjCLE z) = conjCLE (P.ψ z) := by
  have hs := P.scale.symmetric z hz
  change Complex.exp (P.f (conjCLE z)) + P.scale.error (conjCLE z) =
    conjCLE (Complex.exp (P.f z) + P.scale.error z) at hs
  rw [P.f_conj z hz, map_add] at hs
  have he : Complex.exp (conjCLE (P.f z)) = conjCLE (Complex.exp (P.f z)) := Complex.exp_conj _
  rw [he] at hs
  exact proxyLog_conj (P.f_conj z hz) (add_left_cancel hs) ((P.rel_small hz).trans_lt (by norm_num))

lemma angle_error {z : ℂ} (hz : z ∈ P.O) : |(P.ψ z).im - (P.f z).im| ≤ Real.pi / 16 := by
  rw [← sub_im]
  exact ((abs_im_le_norm _).trans (P.log_error hz)).trans (by linarith [Real.two_le_pi])

lemma norm_scale {z : ℂ} (hz : z ∈ P.O) :
    |Real.exp (P.ψ z).re - Real.exp (P.f z).re| ≤ P.δ := by
  rw [← norm_exp, ← norm_exp, P.exp_ψ hz]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  simpa [Adjustment.func] using P.scale.small z

lemma upper_side {z : ℂ} (hz : z ∈ P.W) : (P.side.func z).re ≤ 2 * Real.exp (P.ψ z).re := by
  linarith [P.large z (P.W_outer hz), P.upperL z hz, (abs_le.mp (P.side.re_error z)).2,
    (abs_le.mp (P.norm_scale (P.W_outer hz))).1, P.δ_nonneg]

lemma lower_scale {z : ℂ} (hz : z ∈ P.W) : -1 ≤ (P.scale.func z).re := by
  have h := (abs_le.mp (P.scale.re_error z)).1
  simp only [Function.comp_apply] at h
  linarith [P.lowerZ z hz, P.δ_small]

lemma hol_closed {F : ℂ → ℂ} (h : DifferentiableOn ℂ F P.D) : DiffContOnCl ℂ F P.Ω :=
  ⟨h.mono (subset_closure.trans P.closure_inner), h.continuousOn.mono P.closure_inner⟩

/-- The barrier hypotheses are conclusions about the corrected domain and logarithm. -/
theorem geometry : Maximum.Geometry P.Ω P.ψ where
  bounded := leftBounded_of_strip fun z hz => ⟨hz.2.1.le, (P.strip z hz.1).le⟩
  holomorphic := P.hol_closed P.log_smooth.2
  escapes := by
    intro t
    obtain ⟨R, hR⟩ := P.escape (t + 1)
    refine ⟨R, fun z hz hr => ?_⟩
    have h := (abs_re_le_norm _).trans (P.log_error hz.1)
    rw [sub_re] at h
    linarith [(abs_le.mp h).1, hR z (P.subset_W hz) hr]
  width := by
    intro z hz
    have ha := abs_le.mp (P.angle z (P.closure_W hz))
    have hb := abs_le.mp (P.angle_error (P.closure_outer hz))
    rw [abs_le]
    constructor <;> linarith
  upper := by
    intro z hz ht
    linarith [P.upper z (P.closure_W hz) ht, (abs_le.mp (P.angle_error (P.closure_outer hz))).1]
  lower := by
    intro z hz ht
    have hz' : conjCLE z ∈ P.W := by simpa [W, widened, closedTube] using P.closure_W hz
    have h := P.upper (conjCLE z) hz' (by simpa using ht)
    rw [P.f_conj z (P.closure_outer hz), conjCLE_apply, conj_im] at h
    linarith [(abs_le.mp (P.angle_error (P.closure_outer hz))).2]

end Band
end Hilbert16.CauchyGreen
end
end -- module Hilbert16.CauchyGreen.Band

section -- module Hilbert16.CauchyGreen.Costs



/-! Defect comparisons under small corrections, §5.26 and (5.36). -/

noncomputable section

namespace Hilbert16.CauchyGreen

open Set Complex Filter Topology

/-- The uncorrected target is sufficiently large relative to the absolute error. -/
lemma compare_target {δ ρ a A x X : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1)
    (ha : |A - a| ≤ δ) (hx : |X - x| ≤ δ) (hh : 4 * δ < ρ * a) (hit : ρ * A ≤ X) :
    0 < (ρ / 2) * a ∧ (ρ / 2) * a ≤ x ∧ X ≤ 2 * x := by
  have hδ := (abs_nonneg _).trans ha
  have h₁ := mul_le_mul_of_nonneg_left (abs_le.mp ha).1 hρ.le
  have h₂ := mul_le_mul_of_nonneg_right hρ' hδ
  have h₃ := (abs_le.mp hx).2
  constructor
  · linarith
  constructor <;> linarith

lemma compare_rate {U x X B : ℝ} (hB : 0 ≤ B) (h : X ≤ 2 * x) (hu : B * x ≤ U) :
    (B / 2) * X ≤ U := by
  linarith [mul_le_mul_of_nonneg_left h hB]

lemma compare_exponent {U x X a c c' : ℝ} (hX : 0 ≤ X) (h : X ≤ 2 * x)
    (hh : Real.log 2 ≤ (c - c') * a) (hu : Real.exp (c * a) * x ≤ U) :
    Real.exp (c' * a) * X ≤ U := by
  have he : Real.exp (c' * a) ≤ Real.exp (c * a) / 2 := by
    rw [le_div_iff₀ (by norm_num), ← Real.exp_log (by norm_num : (0 : ℝ) < 2),
      ← Real.exp_add, Real.exp_le_exp]
    linarith
  exact (mul_le_mul_of_nonneg_right he hX).trans (compare_rate (Real.exp_pos _).le h hu)

/-- A uniform backward shift giving u − shift ≤ k exp(c u) on the whole real line. -/
public def costShift (c k : ℝ) := -(Real.log (c * k) + 1) / c

lemma costShift_bound {c k : ℝ} (hc : 0 < c) (hk : 0 < k) (u : ℝ) :
    u - costShift c k ≤ k * Real.exp (c * u) := by
  have h := Real.add_one_le_exp (Real.log (c * k) + c * u)
  rw [Real.exp_add, Real.exp_log (mul_pos hc hk)] at h
  apply (mul_le_mul_iff_right₀ hc).mp
  unfold costShift
  rw [mul_sub, mul_div_cancel₀ _ hc.ne']
  linarith

/-- Costs already include the rate and the factor 1/2 reserved in §6.8. -/
public structure Defects (Ω : Set ℂ) (G : ℂ → ℂ) where
  q : ℕ
  support : Fin q → Set ℂ
  cost : Fin q → ℂ → ℝ
  c : ℝ
  k : ℝ
  hc : 0 < c
  hk : 0 < k
  exponential : ∀ i z, z ∈ Ω → z ∈ support i → k * Real.exp (c * z.re) ≤ cost i z
  defect : ∀ z ∈ Ω, ‖dbar G z‖ ≤
    ∑ i, (support i).indicator (fun v => Real.exp (-2 * cost i v)) z

namespace Defects
variable {Ω : Set ℂ} {G : ℂ → ℂ} (E : Defects Ω G)

public def M := Real.exp (costShift E.c E.k)

lemma positive (i) {z : ℂ} (hz : z ∈ Ω) (hi : z ∈ E.support i) : 0 < E.cost i z :=
  (mul_pos E.hk (Real.exp_pos _)).trans_le (E.exponential i z hz hi)

lemma linear (i) {z : ℂ} (hz : z ∈ Ω) (hi : z ∈ E.support i) :
    z.re - costShift E.c E.k ≤ E.cost i z :=
  (costShift_bound E.hc E.hk _).trans (E.exponential i z hz hi)

lemma half (i) {z : ℂ} (hz : z ∈ Ω) (hi : z ∈ E.support i) :
    Real.exp (-E.cost i z) ≤ E.M * Real.exp (-z.re) := by
  rw [M, ← Real.exp_add, Real.exp_le_exp]
  linarith [E.linear i hz hi]

lemma weighted {z : ℂ} (hz : z ∈ Ω) {x : ℝ}
    (hx : ∀ i, z ∈ E.support i → x ≤ E.cost i z) :
    Real.exp x * ‖dbar G z‖ ≤ (E.q * E.M) * Real.exp (-z.re) := by
  refine (mul_le_mul_of_nonneg_left (E.defect z hz) (Real.exp_pos _).le).trans ?_
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ _ : Fin E.q, E.M * Real.exp (-z.re) := by
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hi : z ∈ E.support i
      · rw [indicator_of_mem hi, ← Real.exp_add]
        refine le_trans (Real.exp_le_exp.mpr ?_) (E.half i hz hi)
        linarith [hx i hi]
      · rw [indicator_of_notMem hi, mul_zero]
        exact (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le
    _ = _ := by simp [mul_assoc]

/-- Growth in comparison with the uncorrected side, stated without division. -/
public def Dominates (L : ℂ → ℂ) : Prop :=
  ∀ i (H : ℝ), 0 < H → ∃ R, ∀ z ∈ Ω, z ∈ E.support i → R ≤ z.re →
    0 < (L z).re → H * (L z).re ≤ E.cost i z

lemma dominates_adjusted {O D : Set ℂ} {n : ℕ} {L : ℂ → ℂ} {δ : ℝ}
    (P : Adjustment O D n L δ) (hd : E.Dominates L) (i) (H : ℝ) (hH : 0 < H) :
    ∃ R, ∀ z ∈ Ω, z ∈ E.support i → R ≤ z.re →
      H * (1 + (P.func z).re) ≤ E.cost i z := by
  obtain ⟨R, hR⟩ := hd i (2 * H) (by positivity)
  refine ⟨max R (2 * H * (1 + δ) + costShift E.c E.k), fun z hz hi hr => ?_⟩
  obtain ⟨h₁, h₂⟩ := max_le_iff.mp hr
  have h₃ : 2 * H * (L z).re ≤ E.cost i z := by
    rcases le_or_gt (L z).re 0 with h | h
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) h).trans (E.positive i hz hi).le
    exact hR z hz hi h₁ h
  linarith [E.linear i hz hi, mul_le_mul_of_nonneg_left (abs_le.mp (P.re_error z)).2 hH.le]

end Defects
end Hilbert16.CauchyGreen
end
end -- module Hilbert16.CauchyGreen.Costs

section -- module Hilbert16.Maximum.Weighted



/-!
# Weighted maximum principle (Theorem 6.8)

The estimates are in exponential form, also at zeros. The prefactor
is independent of H, of the real-ray bound, and of the additive
constant in the interior growth estimate.
-/

noncomputable section
open Complex Set Filter MeasureTheory
open scoped Topology

namespace Hilbert16.Maximum
open CauchyGreen

/-- Form of the Cauchy–Green estimate used here. -/
public def Correction (c : ℝ) : Prop :=
  ∀ (Ω : Set ℂ) (F : ℂ → ℂ) (B : ℝ), IsOpen Ω → ContDiffOn ℝ 1 F Ω →
    IntegrableOn (dbar F) Ω → 0 ≤ B → (∀ z ∈ Ω, ‖dbar F z‖ ≤ B) →
    ∃ T : ℂ → ℂ, Continuous T ∧
      (∀ z, ‖T z‖ ≤ c * (B + ∫ z in Ω, ‖dbar F z‖)) ∧
      DifferentiableOn ℂ (fun z => F z - T z) Ω

theorem Correction.on_strip {c : ℝ} (hc : Correction c) (hc' : 0 ≤ c)
    {Ω : Set ℂ} {b w K : ℝ} {F : ℂ → ℂ}
    (ho : IsOpen Ω) (hw : 0 ≤ w) (hs : ∀ z ∈ Ω, b < z.re ∧ |z.im| < w/2)
    (hf : ContDiffOn ℝ 1 F Ω) (hcont : ContinuousOn F (closure Ω))
    (hK : 0 ≤ K) (hd : ∀ z ∈ Ω, ‖dbar F z‖ ≤ K * Real.exp (-z.re)) :
    ∃ V, DiffContOnCl ℂ V Ω ∧ ∀ z, ‖F z - V z‖ ≤ c * K * Real.exp (-b) * (1 + w) := by
  obtain ⟨hi,hs'⟩ := integrable_strip ho hw hs (continuousOn_dbar ho hf) hK hd
  have hsup : ∀ z ∈ Ω, ‖dbar F z‖ ≤ K * Real.exp (-b) :=
    fun z hz => (hd z hz).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (neg_le_neg (hs z hz).1.le)) hK)
  obtain ⟨T,ht,hT,hder⟩ := hc Ω F (K * Real.exp (-b)) ho hf hi (by positivity) hsup
  refine ⟨fun z => F z - T z, ⟨hder, hcont.sub ht.continuousOn⟩,fun z => ?_⟩
  dsimp only
  rw [sub_sub_cancel]
  refine (hT z).trans ?_
  calc
    _ ≤ c * (K * Real.exp (-b) + K * Real.exp (-b) * w) :=
      mul_le_mul_of_nonneg_left (add_le_add_right hs' _) hc'
    _ = _ := by ring

private theorem growth_add {u B K : ℝ} (hu : 0 ≤ u) (hk : 0 ≤ K) :
    Real.exp (u+B) + K ≤ Real.exp (u + Real.log (Real.exp B + K)) := by
  rw [Real.exp_add, Real.exp_add, Real.exp_log (by positivity), mul_add]
  exact add_le_add_right (le_mul_of_one_le_left hk (Real.one_le_exp hu)) _

theorem Geometry.approximate {Ω : Set ℂ} {F ψ V : ℂ → ℂ} {A B K L C : ℝ}
    (D : Geometry Ω ψ) (hV : DiffContOnCl ℂ V Ω) (hK : 0 ≤ K)
    (herr : ∀ z, ‖F z - V z‖ ≤ K)
    (hA : 0 ≤ A) (hg : ∀ z ∈ Ω, ‖F z‖ ≤ Real.exp (A * Real.exp (ψ z).re + B))
    (hr : ∀ z ∈ Ω, z.im = 0 → ‖F z‖ ≤ L)
    (hC : 0 ≤ C) (hb : ∀ z ∈ frontier Ω, ‖F z‖ ≤ C)
    (z : ℂ) (hz : z ∈ Ω) : ‖F z‖ ≤ C + 2*K := by
  have he (y : ℂ) : ‖V y‖ ≤ ‖F y‖ + K := by
    have hi := norm_sub_norm_le (V y) (F y)
    rw [norm_sub_rev] at hi
    linarith [herr y]
  have hh : ‖V z‖ ≤ C + K := by
    refine D.two_bounds hV (A := A) (B := Real.log (Real.exp B + K)) (L := L + K)
      ?_ ?_ (add_nonneg hC hK) ?_ z hz
    · intro y hy
      exact ((he y).trans (add_le_add_left (hg y hy) K)).trans (growth_add (by positivity) hK)
    · exact fun y hy hi => (he y).trans (add_le_add_left (hr y hy hi) K)
    · exact fun y hy => (he y).trans (add_le_add_left (hb y hy) K)
  linarith [norm_sub_norm_le (F z) (V z), herr z]

namespace Setting
variable (S : Setting) {c C H m : ℝ}

public def prefactor (c C : ℝ) : ℝ :=
  Real.exp (S.Bfront + C) + 2 * (c * S.mass C * Real.exp (-S.b) * (1 + S.w))

public def RayBound (C H : ℝ) : Prop :=
  ∃ L, ∀ z ∈ S.Ω, z.im = 0 → ‖S.weighted C H 0 z‖ ≤ L

theorem norm_weighted (C H m : ℝ) (z : ℂ) : ‖S.weighted C H m z‖ =
    Real.exp (H * (S.L z).re - C * (S.Z z).re - m) * ‖S.G z‖ := by
  rw [weighted, norm_mul, S.norm_weight]

/-- Equation (6.3), for any upper bound of the boundary and defect charges. -/
theorem estimate (hc : Correction c) (hc' : 0 ≤ c) (hC : S.Cg ≤ C) (hH : 0 ≤ H)
    (hm : m ∈ upperBounds (S.charges H)) (hr : S.RayBound C H) {z : ℂ} (hz : z ∈ S.Ω) :
    ‖S.G z‖ ≤ S.prefactor c C * Real.exp (m + C * (S.Z z).re - H * (S.L z).re) := by
  have hC' := S.Cg_nonneg.trans hC
  obtain ⟨v,hv,he⟩ := hc.on_strip hc' S.isOpen S.w_nonneg S.strip (S.diff_weighted C H m)
    ((S.hol_weight C H m).continuousOn.mul S.cont) (S.mass_nonneg C)
    (fun _ hz => S.weighted_defect hC' hm hz)
  obtain ⟨L,hL⟩ := hr
  have hK : 0 ≤ c * S.mass C * Real.exp (-S.b) * (1 + S.w) := by
    have := S.mass_nonneg C
    have := S.w_nonneg
    positivity
  have hR : ∀ z ∈ S.Ω, z.im = 0 → ‖S.weighted C H m z‖ ≤ L := by
    intro w hw hy
    apply le_trans _ (hL w hw hy)
    rw [S.norm_weighted, S.norm_weighted]
    have h₀ : 0 ≤ m := hm (Or.inl (Or.inl rfl))
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (sub_le_sub_left h₀ _)) (norm_nonneg _)
  have h : ‖S.weighted C H m z‖ ≤ S.prefactor c C :=
    S.geom.approximate hv hK he (by linarith [S.Cg_nonneg])
      (fun _ hz => S.weighted_growth hC' hH hm hz) hR (Real.exp_pos _).le
      (fun _ hz => S.weighted_boundary hC hm hz) z hz
  rw [S.norm_weighted, mul_comm] at h
  rw [show m + C * (S.Z z).re - H * (S.L z).re =
    -(H * (S.L z).re - C * (S.Z z).re - m) by ring, Real.exp_neg, ← div_eq_mul_inv]
  exact (le_div_iff₀ (Real.exp_pos _)).mpr h

end Setting
end Hilbert16.Maximum
end
end -- module Hilbert16.Maximum.Weighted

section -- module Hilbert16.Maximum.Flat



/-!
# Flatness on the real ray

The real-ray estimate may start arbitrarily late, depending on the
order. The maximum principle removes that dependence at the target.
In the holomorphic, defect-free case it gives exact vanishing.
-/

noncomputable section
open Complex Set Filter
open scoped Topology

namespace Hilbert16.Maximum

/-- Real decay to every exponential order in the scale Z. -/
public def FlatRay (G : ℂ → ℂ) (Z : ℝ → ℝ) : Prop :=
  ∀ N : ℝ, 0 < N → ∃ C : ℝ, ∀ᶠ u : ℝ in atTop, ‖G u‖ ≤ Real.exp (C - N * Z u)

namespace Setting

variable (S : Setting) {C H c : ℝ}

theorem rayBound_of_flat {Z : ℝ → ℝ} (hflat : FlatRay S.G Z)
    (hZ : ∀ᶠ u : ℝ in atTop, (S.L u).re ≤ Z u + 1)
    (hC : 0 ≤ C) (hH : 0 < H) : S.RayBound C H := by
  obtain ⟨A,hA⟩ := hflat H hH
  obtain ⟨R,hR⟩ := eventually_atTop.mp (hZ.and hA)
  let K := closure (S.Ω ∩ re ⁻¹' Iio R)
  have hK : IsCompact K := (S.geom.bounded R).isCompact_closure
  have hcont : ContinuousOn (fun z => ‖S.weighted C H 0 z‖) (closure S.Ω) :=
    ((S.hol_weight C H 0).continuousOn.mul S.cont).norm
  obtain ⟨B,hB⟩ := hK.bddAbove_image (hcont.mono (closure_mono inter_subset_left))
  refine ⟨max B (Real.exp (A+H+C)),fun z hz hy => ?_⟩
  rcases lt_or_ge z.re R with h | h
  · exact (hB ⟨z,subset_closure ⟨hz,h⟩,rfl⟩).trans (le_max_left _ _)
  have he : (z.re : ℂ) = z := by apply Complex.ext <;> simp [hy]
  obtain ⟨h₁,h₂⟩ := hR z.re h
  rw [he] at h₁ h₂
  apply le_trans _ (le_max_right _ _)
  rw [S.norm_weighted]
  refine (mul_le_mul_of_nonneg_left h₂ (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  have hl := mul_le_mul_of_nonneg_left h₁ hH.le
  have hu := mul_le_mul_of_nonneg_left (S.lowerZ _ (subset_closure hz)) hC
  linarith

theorem prefactor_pos (hc : 0 ≤ c) (C : ℝ) : 0 < S.prefactor c C := by
  have h₁ := S.mass_nonneg C
  have h₂ := S.w_nonneg
  unfold prefactor
  positivity

/-- The target estimate in Proposition 6.15. At large x the cost
absorbs Hx, while at small x the loss cannot exceed Hxₐ / 4. -/
theorem target_estimate (hc : Correction c) (hc' : 0 ≤ c) (hC : S.Cg ≤ C)
    (hH : 0 < H) (hr : S.RayBound C H) {z : ℂ} (hz : z ∈ S.Ω) (hx : 0 ≤ (S.L z).re)
    (hleft : ∀ w ∈ frontier S.Ω, (S.L w).re ≤ (S.L z).re / 4)
    (hcost : ∀ i w, w ∈ S.Ω → w ∈ S.support i → (S.L z).re / 4 ≤ (S.L w).re →
      H * (S.L w).re ≤ S.cost i w)
    (habs : C * (S.Z z).re ≤ H * (S.L z).re / 4) :
    ‖S.G z‖ ≤ S.prefactor c C * Real.exp (-(H * (S.L z).re / 2)) := by
  have hpos : 0 ≤ H * (S.L z).re / 4 := by positivity
  have hm : H * (S.L z).re / 4 ∈ upperBounds (S.charges H) := by
    rintro _ ((h | ⟨w,hw,rfl⟩) | h)
    · subst_vars; exact hpos
    · exact (mul_le_mul_of_nonneg_left (hleft w hw) hH.le).trans_eq (by ring)
    · obtain ⟨i,w,⟨hw,hi⟩,rfl⟩ := mem_iUnion.mp h
      rcases le_total ((S.L z).re / 4) (S.L w).re with h | h
      · exact (sub_nonpos.mpr (hcost _ _ hw hi h)).trans hpos
      · exact ((sub_le_self _ (S.cost_nonneg _ _ hw hi)).trans
          (mul_le_mul_of_nonneg_left h hH.le)).trans_eq (by ring)
  refine (S.estimate hc hc' hC hH.le hm hr hz).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr ?_) (S.prefactor_pos hc' C).le)
  linarith

/-- For a holomorphic root the weight itself is holomorphic. No
Cauchy–Green estimate is needed, and the final bound is independent
of H. -/
theorem holomorphic_bound (hg : DifferentiableOn ℂ S.G S.Ω) (hq : S.q = 0)
    (hC : S.Cg ≤ C) (hH : 0 < H) (hr : S.RayBound C H)
    {a : ℝ} (ha : 0 ≤ a) (hb : ∀ w ∈ frontier S.Ω, (S.L w).re ≤ a)
    {z : ℂ} (hz : z ∈ S.Ω) :
    ‖S.G z‖ ≤ Real.exp (S.Bfront + C + C * (S.Z z).re - H * ((S.L z).re - a)) := by
  have hm : H*a ∈ upperBounds (S.charges H) := by
    rintro _ ((h | ⟨w,hw,rfl⟩) | h)
    · subst_vars; exact mul_nonneg hH.le ha
    · exact mul_le_mul_of_nonneg_left (hb w hw) hH.le
    · obtain ⟨i,_⟩ := mem_iUnion.mp h
      exact Fin.elim0 (hq ▸ i)
  obtain ⟨B,hB⟩ := hr
  have hr' : ∀ w ∈ S.Ω, w.im = 0 → ‖S.weighted C H (H*a) w‖ ≤ B := by
    intro w hw hi
    refine le_trans ?_ (hB w hw hi)
    rw [S.norm_weighted, S.norm_weighted]
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (sub_le_sub_left (mul_nonneg hH.le ha) _)) (norm_nonneg _)
  have hd : DiffContOnCl ℂ (S.weighted C H (H*a)) S.Ω :=
    ⟨(S.hol_weight C H _).differentiableOn.mul hg, (S.hol_weight C H _).continuousOn.mul S.cont⟩
  have he := S.geom.two_bounds hd
    (fun _ hw => S.weighted_growth (S.Cg_nonneg.trans hC) hH.le hm hw)
    hr' (Real.exp_pos _).le (fun _ hw => S.weighted_boundary hC hm hw) z hz
  rw [S.norm_weighted, mul_comm] at he
  rw [show S.Bfront + C + C * (S.Z z).re - H * ((S.L z).re - a) =
    S.Bfront + C - (H * (S.L z).re - C * (S.Z z).re - H*a) by ring, Real.exp_sub]
  exact (le_div_iff₀ (Real.exp_pos _)).mpr he

/-- Step 4 of the proof of Theorem 6.2. A defect-free root that is
flat on the real ray vanishes on the entire connected domain as
soon as its harmonic coordinate beats the boundary somewhere. -/
theorem root_zero (hg : DifferentiableOn ℂ S.G S.Ω) (hq : S.q = 0)
    (hp : IsPreconnected S.Ω) {Z : ℝ → ℝ} (hf : FlatRay S.G Z)
    (hZ : ∀ᶠ u : ℝ in atTop, (S.L u).re ≤ Z u + 1)
    {a : ℝ} (ha : 0 ≤ a) (hb : ∀ w ∈ frontier S.Ω, (S.L w).re ≤ a)
    (ht : ∃ z ∈ S.Ω, a < (S.L z).re) : EqOn S.G (fun _ => 0) S.Ω := by
  have hzero (z : ℂ) (hz : z ∈ S.Ω) (hx : a < (S.L z).re) : S.G z = 0 := by
    by_contra hn
    let b := S.Bfront + S.Cg + S.Cg * (S.Z z).re - Real.log ‖S.G z‖
    let H := (|b| + 1) / ((S.L z).re - a)
    have hH : 0 < H := div_pos (by positivity) (sub_pos.mpr hx)
    have hr := S.rayBound_of_flat hf hZ S.Cg_nonneg hH
    have he := S.holomorphic_bound hg hq le_rfl hH hr ha hb hz
    rw [← Real.exp_log (norm_pos_iff.mpr hn), Real.exp_le_exp] at he
    have h' : H * ((S.L z).re - a) = |b| + 1 := div_mul_cancel₀ _ (sub_pos.mpr hx).ne'
    rw [h'] at he
    have he' : |b| + 1 ≤ b := by unfold b at *; linarith
    linarith [le_abs_self b]
  obtain ⟨z,hz,ha'⟩ := ht
  have hc : ContinuousAt (fun w => (S.L w).re) z :=
    continuous_re.continuousAt.comp
      ((S.hL.differentiableOn z hz).differentiableAt (S.isOpen.mem_nhds hz)).continuousAt
  have he : S.G =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [S.isOpen.eventually_mem hz, continuousAt_const.eventually_lt hc ha'] with w hw hw'
    exact hzero w hw hw'
  exact (hg.analyticOnNhd S.isOpen).eqOn_of_preconnected_of_eventuallyEq
    (fun _ _ => analyticAt_const) hp hz he

end Setting
end Hilbert16.Maximum
end
end -- module Hilbert16.Maximum.Flat

section -- module Hilbert16.Maximum



/-! # Weighted maximum principle with an absolute correction constant -/

noncomputable section
open Set

namespace Hilbert16.Maximum

/-- This absolute constant works on all domains and at all orders. -/
public def correctionConstant : ℝ := CauchyGreen.exists_correction.choose

theorem correctionConstant_nonneg : 0 ≤ correctionConstant :=
  CauchyGreen.exists_correction.choose_spec.1

theorem correction : Correction correctionConstant :=
  CauchyGreen.exists_correction.choose_spec.2

/-- Theorem 6.8 with the least upper bound of the charges. -/
theorem Setting.weighted_maximum (S : Setting) {C H : ℝ} (hC : S.Cg ≤ C)
    (hH : 0 < H) (hr : S.RayBound C H) {z : ℂ} (hz : z ∈ S.Ω) :
    ‖S.G z‖ ≤ S.prefactor correctionConstant C *
      Real.exp (sSup (S.charges H) + C * (S.Z z).re - H * (S.L z).re) :=
  S.estimate correction correctionConstant_nonneg hC hH.le
    (fun _ hb => le_csSup (S.bddAbove_charges H hH) hb) hr hz

end Hilbert16.Maximum
end
end -- module Hilbert16.Maximum

section -- module Hilbert16.CauchyGreen.Weighted



/-! Passing growth, boundary and defect estimates to the weighted setting (§6.14). -/

noncomputable section

namespace Hilbert16.CauchyGreen

open Set Complex Filter Topology Maximum

/-- Estimates before correcting the two coordinate functions. The frontier
bound is needed on the left end and in the small strip about the old sides. -/
public structure Band.Bounds (P : Band) (G : ℂ → ℂ) where
  smooth : ContDiffOn ℝ 1 G P.W
  C : ℝ
  C_nonneg : 0 ≤ C
  Bg : ℝ
  Bfront : ℝ
  growth : ∀ z ∈ P.W, ‖G z‖ ≤ Real.exp (C * Real.exp (P.f z).re + Bg)
  boundary : ∀ z ∈ P.W, z.re = P.b ∨ |(P.L z).re| ≤ P.δ →
    ‖G z‖ ≤ Real.exp (C * (Complex.exp (P.f z)).re + Bfront)
  E : Defects P.W G
  dominates : E.Dominates P.L

namespace Band.Bounds

variable {P : Band} {G : ℂ → ℂ} (A : P.Bounds G)

/-- The cost functions and their supports are unchanged. -/
public def setting : Maximum.Setting where
  Ω := P.Ω
  b := P.b
  w := P.w
  ψ := P.ψ
  L := P.side.func
  Z := P.scale.func
  G := G
  geom := P.geometry
  isOpen := P.domain.1
  w_nonneg := P.width
  strip := fun z hz => ⟨hz.2.1, P.strip z hz.1⟩
  hL := P.hol_closed P.side.hol
  hZ := P.hol_closed P.scale.hol
  hG := A.smooth.mono P.subset_W
  cont := A.smooth.continuousOn.mono P.closure_W
  lowerZ := fun _ hz => P.lower_scale (P.closure_W hz)
  upperL := fun _ hz => P.upper_side (P.subset_W hz)
  sides := P.domain.2.2.2.2
  Cg := A.C
  Cg_nonneg := A.C_nonneg
  Bg := A.Bg + A.C * P.δ
  Bfront := A.Bfront + A.C * P.δ
  growth := by
    intro z hz
    refine (A.growth z (P.subset_W hz)).trans (Real.exp_le_exp.mpr ?_)
    linarith [mul_le_mul_of_nonneg_left (abs_le.mp (P.norm_scale hz.1)).1 A.C_nonneg]
  boundary := by
    intro z hz
    have hw := P.closure_W (frontier_subset_closure hz)
    have h : z.re = P.b ∨ |(P.L z).re| ≤ P.δ := by
      rcases P.domain.2.2.2.2 z hz with hs | hb
      · right
        simpa [hs] using P.side.re_error z
      · exact Or.inl hb
    refine (A.boundary z hw h).trans (Real.exp_le_exp.mpr ?_)
    have he := mul_le_mul_of_nonneg_left (abs_le.mp (P.scale.re_error z)).1 A.C_nonneg
    simp only [Function.comp_apply] at he
    linarith
  q := A.E.q
  support := A.E.support
  cost := A.E.cost
  M := A.E.M
  M_nonneg := (Real.exp_pos _).le
  defect := fun z hz => A.E.defect z (P.subset_W hz)
  half_cost := fun i _ hz hi => A.E.half i (P.subset_W hz) hi
  cost_nonneg := fun i _ hz hi => (A.E.positive i (P.subset_W hz) hi).le
  grows := by
    intro i H hH
    obtain ⟨R, hR⟩ := A.E.dominates_adjusted P.side A.dominates i H hH
    exact ⟨R, fun z hz hi hr => by linarith [hR z (P.subset_W hz) hi hr]⟩

/-- A common budget for arbitrarily receding left ends. -/
lemma prefactor_bound {b w : ℝ} (hb : b ≤ P.b) (hw : P.w ≤ w) :
    A.setting.prefactor correctionConstant A.C ≤
      Real.exp (A.Bfront + 2 * A.C) + 2 *
        (correctionConstant * (Real.exp A.C * A.E.q * A.E.M) * Real.exp (-b) * (1 + w)) := by
  have hc := correctionConstant_nonneg
  have hm : 0 ≤ A.E.M := (Real.exp_pos _).le
  have hv := P.width
  have hh := mul_le_mul_of_nonneg_left P.δ_small A.C_nonneg
  unfold Setting.prefactor Setting.mass
  change Real.exp (A.Bfront + A.C * P.δ + A.C) + 2 *
    (correctionConstant * (Real.exp A.C * A.E.q * A.E.M) * Real.exp (-P.b) * (1 + P.w)) ≤ _
  apply add_le_add
  · exact Real.exp_le_exp.mpr (by linarith [A.C_nonneg])
  · gcongr

end Band.Bounds
end Hilbert16.CauchyGreen
end
end -- module Hilbert16.CauchyGreen.Weighted

section -- module Hilbert16.Expansion.Decay



/-!
# Exponential decay on a filter

The parameter of the filter can include a test index as well as
a point on that test. The rate and the prefactor are fixed before
the point varies.
-/

noncomputable section
open Filter Function Topology
namespace Hilbert16.Expansion

variable {X : Type*} {l : Filter X} {V : X → ℝ} {F G : X → ℂ}

/-- A real additive constant in the exponent permits any positive prefactor. -/
public def Estimate (l : Filter X) (V : X → ℝ) (F : X → ℂ) (c : ℝ) : Prop :=
  ∃ B : ℝ, ∀ᶠ x in l, ‖F x‖ ≤ Real.exp (B - c * V x)

public def Decays (l : Filter X) (V : X → ℝ) (F : X → ℂ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ Estimate l V F c

public def Subexponential (l : Filter X) (V : X → ℝ) (F : X → ℂ) : Prop :=
  ∀ c : ℝ, 0 < c → Estimate l V F (-c)

theorem Estimate.weaken {a b : ℝ} (h : Estimate l V F a)
    (hV : ∀ᶠ x in l, 0 ≤ V x) (hab : b ≤ a) : Estimate l V F b := by
  obtain ⟨B,h⟩ := h
  refine ⟨B,?_⟩
  filter_upwards [h,hV] with x hx hv
  exact hx.trans (Real.exp_le_exp.mpr (sub_le_sub_left (mul_le_mul_of_nonneg_right hab hv) _))

theorem Estimate.mul {a b : ℝ} (h : Estimate l V F a) (k : Estimate l V G b) :
    Estimate l V (F*G) (a+b) := by
  obtain ⟨A,h⟩ := h
  obtain ⟨B,k⟩ := k
  refine ⟨A+B,?_⟩
  filter_upwards [h,k] with x hx kx
  rw [Pi.mul_apply,norm_mul,show A+B-(a+b)*V x = (A-a*V x)+(B-b*V x) by ring,Real.exp_add]
  exact mul_le_mul hx kx (norm_nonneg _) (Real.exp_pos _).le

theorem Estimate.add {c : ℝ} (h : Estimate l V F c) (k : Estimate l V G c) :
    Estimate l V (F+G) c := by
  obtain ⟨A,h⟩ := h
  obtain ⟨B,k⟩ := k
  refine ⟨Real.log (Real.exp A + Real.exp B),?_⟩
  filter_upwards [h,k] with x hx kx
  refine ((norm_add_le _ _).trans (add_le_add hx kx)).trans_eq ?_
  rw [Real.exp_sub,Real.exp_sub,Real.exp_sub,Real.exp_log (by positivity),add_div]

theorem Decays.add (h : Decays l V F) (k : Decays l V G)
    (hV : ∀ᶠ x in l, 0 ≤ V x) : Decays l V (F+G) := by
  obtain ⟨a,ha,h⟩ := h
  obtain ⟨b,hb,k⟩ := k
  exact ⟨min a b,lt_min ha hb,
    (h.weaken hV (min_le_left _ _)).add (k.weaken hV (min_le_right _ _))⟩

theorem Decays.sum {ι : Type*} {s : Finset ι} {g : ι → X → ℂ}
    (h : ∀ i ∈ s, Decays l V (g i)) (hV : ∀ᶠ x in l, 0 ≤ V x) :
    Decays l V (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨1,one_pos,0,Eventually.of_forall fun _ => by simp [Real.exp_nonneg]⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h _ (Finset.mem_insert_of_mem hj)) hV

/-- Losses of logarithmic size o(V) leave a positive rate. -/
theorem Decays.mul_subexponential (h : Decays l V F) (k : Subexponential l V G) :
    Decays l V (F*G) := by
  obtain ⟨a,ha,h⟩ := h
  exact ⟨a + -(a/2), by linarith, h.mul (k (a/2) (half_pos ha))⟩

theorem Estimate.absorb {c d : ℝ} (h : Estimate l V F c)
    (hV : Tendsto V l atTop) (hd : d < c) : ∀ᶠ x in l, ‖F x‖ ≤ Real.exp (-d*V x) := by
  obtain ⟨B,h⟩ := h
  filter_upwards [h,(hV.const_mul_atTop (sub_pos.mpr hd)).eventually (eventually_ge_atTop B)]
    with x hx hv
  exact hx.trans (Real.exp_le_exp.mpr (by linarith))

public def weight (Z : X → ℂ) (b : ℝ) (x : X) : ℂ := Complex.exp (b * Z x)

@[simp] theorem norm_weight (Z : X → ℂ) (b : ℝ) (x : X) :
    ‖weight Z b x‖ = Real.exp (b * (Z x).re) := by
  simp [weight,Complex.norm_exp,Complex.mul_re]

theorem weight_mul (Z : X → ℂ) (a b : ℝ) : weight Z a * weight Z b = weight Z (a+b) := by
  ext x
  simp [weight,add_mul,Complex.exp_add]

theorem weight_bound {Z : X → ℂ} {b c : ℝ} (h : ∀ᶠ x in l, b * (Z x).re ≤ -c * V x) :
    Estimate l V (weight Z b) c :=
  ⟨0,h.mono fun x hx => by simpa only [norm_weight, zero_sub, neg_mul, Real.exp_le_exp] using hx⟩

end Hilbert16.Expansion
end
end -- module Hilbert16.Expansion.Decay

section -- module Hilbert16.Expansion.Isolation



/-!
# Isolation of a coefficient (Lemma 6.12)

First select a fixed small collar parameter, then go far out on
that collar. The earlier siblings have a rate independent of the
parameter. No such uniformity is required of the resulting error.
-/

noncomputable section
open Filter Set Function Topology
namespace Hilbert16.Expansion

variable {X : Type*}

public structure Collars (X : Type*) where
  V : X → ℝ
  Z : X → ℂ
  points : ℝ → Filter X
  bounds : ∀ᶠ ε in 𝓝[>] 0, ∀ᶠ x in points ε,
    0 ≤ V x ∧ ε/3 * V x ≤ (Z x).re ∧ (Z x).re ≤ 3*ε * V x

namespace Collars

variable (K : Collars X) (S : X → ℂ) (T : ℝ → X → ℂ) (I : Finset ℝ)

public def small (f : X → ℂ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ ε in 𝓝[>] 0, Estimate (K.points ε) K.V f c

public def remainder : X → ℂ := S - ∑ b ∈ I, weight K.Z (-b) * T b

public def transition (M : ℝ) : Prop :=
  (∀ᶠ ε in 𝓝[>] 0, Estimate (K.points ε) (fun x => (K.Z x).re) (K.remainder S T I) M) ∧
  ∀ b ∈ I, ∀ᶠ ε in 𝓝[>] 0, Subexponential (K.points ε) K.V (T b)

public def isolates (a : ℝ) : Prop :=
  ∀ᶠ ε in 𝓝[>] 0, Decays (K.points ε) K.V (weight K.Z a * S - T a)

variable {K S T I} {a b M : ℝ}

theorem earlier (h : K.small (T b)) (hb : b < a) :
    ∀ᶠ ε in 𝓝[>] 0, Decays (K.points ε) K.V (weight K.Z (a-b) * T b) := by
  obtain ⟨c,hc,h⟩ := h
  have hl : ∀ᶠ ε : ℝ in 𝓝[>] 0, (a-b)*(3*ε) < c/2 :=
    ((show ContinuousAt (fun ε : ℝ => (a-b)*(3*ε)) 0 by fun_prop).eventually_lt
      continuousAt_const (by simpa using half_pos hc)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hl,h,K.bounds] with ε hε he hv
  have hw : Estimate (K.points ε) K.V (weight K.Z (a-b)) (-(c/2)) := by
    apply weight_bound
    filter_upwards [hv] with x hx
    rw [neg_neg]
    calc
      _ ≤ (a-b) * (3*ε * K.V x) := mul_le_mul_of_nonneg_left hx.2.2 (sub_nonneg.mpr hb.le)
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hε.le hx.1
  exact ⟨_,by linarith,hw.mul he⟩

theorem later (h : ∀ᶠ ε in 𝓝[>] 0, Subexponential (K.points ε) K.V (T b)) (hb : a < b) :
    ∀ᶠ ε in 𝓝[>] 0, Decays (K.points ε) K.V (weight K.Z (a-b) * T b) := by
  filter_upwards [self_mem_nhdsWithin,h,K.bounds] with ε hε he hv
  have hw : Decays (K.points ε) K.V (weight K.Z (a-b)) := by
    refine ⟨(b-a)*(ε/3),mul_pos (sub_pos.mpr hb) (div_pos hε (by norm_num)),weight_bound ?_⟩
    filter_upwards [hv] with x hx
    have := mul_le_mul_of_nonpos_left hx.2.1 (sub_nonpos.mpr hb.le)
    linarith
  exact hw.mul_subexponential he

theorem weighted_remainder (h : K.transition S T I M) (ha : a < M) :
    ∀ᶠ ε in 𝓝[>] 0, Decays (K.points ε) K.V (weight K.Z a * K.remainder S T I) := by
  filter_upwards [self_mem_nhdsWithin,h.1,K.bounds] with ε hε he hv
  obtain ⟨B,hB⟩ := he
  refine ⟨(M-a)*(ε/3),mul_pos (sub_pos.mpr ha) (div_pos hε (by norm_num)),B,?_⟩
  filter_upwards [hB,hv] with x he' hx
  rw [Pi.mul_apply,norm_mul,norm_weight]
  apply le_trans (mul_le_mul_of_nonneg_left he' (Real.exp_pos _).le)
  rw [← Real.exp_add,Real.exp_le_exp]
  have := mul_le_mul_of_nonneg_left hx.2.1 (sub_nonneg.mpr ha.le)
  linarith

theorem decompose (ha : a ∈ I) : weight K.Z a * S - T a =
    weight K.Z a * K.remainder S T I + ∑ b ∈ I.erase a, weight K.Z (a-b) * T b := by
  unfold remainder
  rw [mul_sub,Finset.mul_sum]
  simp_rw [← mul_assoc,weight_mul,← sub_eq_add_neg]
  rw [← Finset.sum_erase_add _ _ ha,sub_self]
  have h : weight K.Z 0 = 1 := by ext x; simp [weight]
  rw [h,one_mul]
  abel

/-- The earlier rate is fixed before shrinking the collar. Its
threshold and the prefactor may still depend on the chosen collar. -/
theorem isolate (h : K.transition S T I M) (ha : a ∈ I) (hM : a < M)
    (he : ∀ b ∈ I, b < a → K.small (T b)) : K.isolates S T a := by
  have hb : ∀ᶠ ε in 𝓝[>] 0, ∀ b ∈ I.erase a,
      Decays (K.points ε) K.V (weight K.Z (a-b) * T b) := by
    refine (eventually_all_finset _).mpr fun b hb => ?_
    obtain ⟨hne,hi⟩ := Finset.mem_erase.mp hb
    rcases lt_or_gt_of_ne hne with hba | hab
    · exact earlier (he _ hi hba) hba
    · exact later (h.2 _ hi) hab
  unfold isolates
  rw [decompose ha]
  filter_upwards [weighted_remainder h hM,hb,K.bounds] with ε h₁ h₂ h₃
  have hv := h₃.mono fun _ hx => hx.1
  exact h₁.add (Decays.sum h₂ hv) hv

end Collars
end Hilbert16.Expansion
end
end -- module Hilbert16.Expansion.Isolation

section -- module Hilbert16.Expansion.Tree



/-!
# Real decay for formally zero prefixes (§6.6)

The hypotheses describe a class of admissible gluings for a single
test. The index can record all previous choices of junctions, prefixes
and budgets. No uniform bound on the number of children is needed.
The level decreases strictly while the exponent increases strictly
within each finite budget.
-/

noncomputable section
open Set Filter Topology
namespace Hilbert16.Expansion

theorem Collars.small_congr {X : Type*} {K : Collars X} {f g : X → ℂ}
    (hf : K.small f) (he : ∀ᶠ ε in 𝓝[>] 0, f =ᶠ[K.points ε] g) : K.small g := by
  obtain ⟨c,hc,hf⟩ := hf
  refine ⟨c,hc,?_⟩
  filter_upwards [hf,he] with ε h₁ h₂
  obtain ⟨B,h₁⟩ := h₁
  refine ⟨B,?_⟩
  filter_upwards [h₁,h₂] with z hz he
  rwa [← he]

theorem Collars.small_zero {X : Type*} (K : Collars X) : K.small (fun _ => 0) :=
  ⟨1,one_pos,Eventually.of_forall fun _ => ⟨0,Eventually.of_forall
    fun _ => by simp [Real.exp_nonneg]⟩⟩

/-- Isolate a selected coefficient. Only *earlier* children must
be small. The selected child may represent a leading term. -/
theorem Collars.isolate_ordered {X : Type*} {K : Collars X} {S : X → ℂ}
    {T : ℝ → X → ℂ} {I : Finset ℝ} {a M : ℝ} (h : K.transition S T I M)
    (ha : a ∈ I) (hM : a < M)
    (step : ∀ b ∈ I, b < a → K.isolates S T b → K.small (T b)) :
    K.isolates S T a := by
  let J := (I : Set ℝ) ∩ Iic a
  have ht : J.WellFoundedOn (· < ·) := (I.finite_toSet.subset inter_subset_left).wellFoundedOn
  refine ht.induction (P := K.isolates S T) ⟨ha,le_refl a⟩ ?_
  intro b hb ih
  apply Collars.isolate h hb.1 (lt_of_le_of_lt hb.2 hM)
  intro d hd hdb
  have hda := lt_of_lt_of_le hdb hb.2
  exact step d hd hda (ih d ⟨hd,hda.le⟩ hdb)

/-- Data on the real ray and on fixed small collars for one glued prefix. -/
public structure Level where
  G : ℂ → ℂ
  scale : ℝ → ℝ
  nonneg : ∀ᶠ u : ℝ in atTop, 0 ≤ scale u
  K : Collars ℂ
  band : ℂ → ℂ
  child : ℝ → ℂ → ℂ

namespace Level

public def Flat (L : Level) : Prop := Maximum.FlatRay L.G L.scale

public def Normalizes (L : Level) (b : ℝ) (g : ℂ → ℂ) : Prop :=
  ∀ᶠ u : ℝ in atTop, g u = Real.exp (b * L.scale u) * L.G u

public def BoundedRay (g : ℂ → ℂ) : Prop :=
  ∃ B : ℝ, ∀ᶠ u : ℝ in atTop, ‖g u‖ ≤ Real.exp B

theorem Flat.bounded {L : Level} (h : L.Flat) : BoundedRay L.G := by
  obtain ⟨B,hB⟩ := h 1 one_pos
  refine ⟨B,?_⟩
  filter_upwards [hB,L.nonneg] with u h₁ h₂
  exact h₁.trans (Real.exp_le_exp.mpr (by linarith))

theorem Normalizes.decay {L : Level} {g : ℂ → ℂ} {b : ℝ} (h : L.Normalizes b g)
    (hg : BoundedRay g) : Estimate atTop L.scale (fun u : ℝ => L.G u) b := by
  obtain ⟨B,hB⟩ := hg
  refine ⟨B,?_⟩
  filter_upwards [h,hB] with u he hu
  rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),mul_comm] at hu
  rw [Real.exp_sub]
  exact (le_div_iff₀ (Real.exp_pos _)).mpr hu

/-- The terminal alternative corresponds to a vanishing coefficient germ.
In the other alternative the next level agrees with the child on smaller
collars, and the weighted estimate there applies once real decay is known. -/
public def Step {ι : Type*} (L : ι → Level) (depth : ι → ℕ) (i : ι) (b : ℝ) : Prop :=
  (∃ g, (L i).Normalizes b g ∧ BoundedRay g ∧
    (∀ᶠ ε in 𝓝[>] 0, (fun _ => (0:ℂ)) =ᶠ[(L i).K.points ε] (L i).child b)) ∨
  ∃ j, depth j < depth i ∧ (L i).Normalizes b (L j).G ∧
    (∀ᶠ ε in 𝓝[>] 0, (L j).G =ᶠ[(L i).K.points ε] (L i).child b) ∧
    ((L j).Flat → (L i).K.small (L j).G)

/-- The indices here stand for passable *formally zero* prefixes only.
The finite budget may insert a zero coefficient past any specified order. -/
public def ZeroTree {ι : Type*} (L : ι → Level) (depth : ι → ℕ) : Prop :=
  ∀ (i : ι) (N : ℝ), 0 < N → ∃ (a M : ℝ) (I : Finset ℝ), N ≤ a ∧ a ∈ I ∧ a < M ∧
    (L i).K.transition (L i).band (L i).child I M ∧
    ∀ b ∈ I, b ≤ a → (L i).K.isolates (L i).band (L i).child b → Step L depth i b

/-- Steps 1 and 3 of Theorem 6.2. Boundedness of a normalized child
on the ray follows from the induction hypothesis at that child. -/
theorem ZeroTree.flat {ι : Type*} {L : ι → Level} {d : ι → ℕ}
    (h : ZeroTree L d) (i : ι) : (L i).Flat := by
  induction n : d i using Nat.strong_induction_on generalizing i with
  | h k ih =>
    intro N hN
    obtain ⟨a,M,I,ha,hi,hm,ht,hs⟩ := h i N hN
    have isolate (b) (hb : b ∈ I) (hb' : b ≤ a)
        (he : (L i).K.isolates (L i).band (L i).child b) :
        (L i).K.small ((L i).child b) ∧ Estimate atTop (L i).scale (fun u : ℝ => (L i).G u) b := by
      rcases hs b hb hb' he with ⟨g,hg,hbd,hzero⟩ | ⟨j,hj,hg,heq,hsmall⟩
      · exact ⟨Collars.small_congr (L i).K.small_zero hzero,hg.decay hbd⟩
      · have hf := ih (d j) (n ▸ hj) j rfl
        exact ⟨Collars.small_congr (hsmall hf) heq,hg.decay hf.bounded⟩
    have h₁ := Collars.isolate_ordered ht hi hm (fun b hb hl he => (isolate b hb hl.le he).1)
    exact (isolate a hi le_rfl h₁).2.weaken (L i).nonneg ha

end Level
end Hilbert16.Expansion
end
end -- module Hilbert16.Expansion.Tree

section -- module Hilbert16.Maximum.Bounded



/-!
# Weights on bounded domains (§6.16)

The correction is made *after* weighting. A bound on its unweighted
norm by itself would give no exponential gain at a collar target.
-/

noncomputable section
open Set Complex Filter Bornology
open scoped Topology

namespace Hilbert16.Maximum
open CauchyGreen

variable {Ω : Set ℂ} {G W : ℂ → ℂ} {C b M w : ℝ}

public def multiplyExp (W G : ℂ → ℂ) (z : ℂ) : ℂ := exp (W z) * G z

theorem norm_multiplyExp (W G : ℂ → ℂ) (z : ℂ) :
    ‖multiplyExp W G z‖ = Real.exp (W z).re * ‖G z‖ := by
  rw [multiplyExp,norm_mul,norm_exp]

theorem norm_multiplyExp_le_iff (W G : ℂ → ℂ) (z : ℂ) (C : ℝ) :
    ‖multiplyExp W G z‖ ≤ C ↔ ‖G z‖ ≤ C * Real.exp (-(W z).re) := by
  rw [norm_multiplyExp,mul_comm,Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _)]

theorem diff_multiplyExp (hW : DiffContOnCl ℂ W Ω) (hG : DiffContOnCl ℂ G Ω) :
    DiffContOnCl ℂ (multiplyExp W G) Ω :=
  ⟨hW.differentiableOn.cexp.mul hG.differentiableOn, hW.continuousOn.cexp.mul hG.continuousOn⟩

theorem bounded_weight (hb : IsBounded Ω) (hW : DiffContOnCl ℂ W Ω) (hG : DiffContOnCl ℂ G Ω)
    (h : ∀ z ∈ frontier Ω, ‖G z‖ ≤ C * Real.exp (-(W z).re)) {z : ℂ} (hz : z ∈ closure Ω) :
    ‖G z‖ ≤ C * Real.exp (-(W z).re) :=
  (norm_multiplyExp_le_iff _ _ _ _).mp
    (norm_le_of_forall_mem_frontier_norm_le hb (diff_multiplyExp hW hG)
      (fun y hy => (norm_multiplyExp_le_iff _ _ _ _).mpr (h y hy)) hz)

theorem bounded_corrected (hb : IsBounded Ω) (ho : IsOpen Ω) (hw : 0 ≤ w)
    (hs : ∀ z ∈ Ω, b < z.re ∧ |z.im| < w/2)
    (hW : DiffContOnCl ℂ W Ω) (hg : ContDiffOn ℝ 1 G Ω) (hc : ContinuousOn G (closure Ω))
    (hM : 0 ≤ M) (hd : ∀ z ∈ Ω, Real.exp (W z).re * ‖dbar G z‖ ≤ M * Real.exp (-z.re))
    (h : ∀ z ∈ frontier Ω, ‖G z‖ ≤ C * Real.exp (-(W z).re)) {z : ℂ} (hz : z ∈ closure Ω) :
    ‖G z‖ ≤ (C + 2 * (correctionConstant * M * Real.exp (-b) * (1+w))) *
      Real.exp (-(W z).re) := by
  have ha : AnalyticOnNhd ℝ (fun z => exp (W z)) Ω := fun z hz =>
    (hW.differentiableOn.cexp.analyticAt (ho.mem_nhds hz)).restrictScalars
  have hd' : ∀ z ∈ Ω, ‖dbar (multiplyExp W G) z‖ ≤ M * Real.exp (-z.re) := by
    intro y hy
    have h₁ := (hW.differentiableOn.cexp _ hy).differentiableAt (ho.mem_nhds hy)
    have h₂ := (hg.differentiableOn one_ne_zero _ hy).differentiableAt (ho.mem_nhds hy)
    unfold multiplyExp
    rw [dbar_mul (h₁.restrictScalars ℝ) h₂,dbar_eq_zero h₁,mul_zero,add_zero,norm_mul,norm_exp]
    exact hd y hy
  obtain ⟨F,hF,herr⟩ := correction.on_strip correctionConstant_nonneg ho hw hs
    ((ha.contDiffOn ho.uniqueDiffOn).mul hg) (hW.continuousOn.cexp.mul hc) hM hd'
  let K := correctionConstant * M * Real.exp (-b) * (1+w)
  have he (y : ℂ) : ‖multiplyExp W G y - F y‖ ≤ K := herr y
  have hf : ‖F z‖ ≤ C + K := by
    refine norm_le_of_forall_mem_frontier_norm_le hb hF ?_ hz
    intro y hy
    have hv := (norm_multiplyExp_le_iff _ _ _ _).mpr (h y hy)
    have hlow := norm_sub_norm_le (F y) (multiplyExp W G y)
    rw [norm_sub_rev] at hlow
    linarith [he y]
  apply (norm_multiplyExp_le_iff _ _ _ _).mp
  change ‖multiplyExp W G z‖ ≤ C + 2*K
  linarith [norm_sub_norm_le (multiplyExp W G z) (F z),he z]

theorem Setting.spend (S : Setting) {z : ℂ} (hz : z ∈ S.Ω) {a : ℝ}
    (h : ∀ i, z ∈ S.support i → a ≤ S.cost i z) :
    Real.exp a * ‖dbar S.G z‖ ≤ (S.q * S.M) * Real.exp (-z.re) := by
  apply (mul_le_mul_of_nonneg_left (S.defect _ hz) (Real.exp_pos _).le).trans
  rw [Finset.mul_sum]
  have hh (i : Fin S.q) : Real.exp a *
      (S.support i).indicator (fun v => Real.exp (-2 * S.cost i v)) z ≤ S.M * Real.exp (-z.re) := by
    by_cases hi : z ∈ S.support i
    · rw [indicator_of_mem hi,← Real.exp_add]
      exact (Real.exp_le_exp.mpr (by linarith [h _ hi])).trans (S.half_cost i z hz hi)
    · rw [indicator_of_notMem hi,mul_zero]
      exact mul_nonneg S.M_nonneg (Real.exp_pos _).le
  exact (Finset.sum_le_sum fun i _ => hh i).trans_eq (by simp [mul_assoc])

end Hilbert16.Maximum
end
end -- module Hilbert16.Maximum.Bounded

section -- module Hilbert16.Maximum.Hyperbolic



/-!
# Harmonic barriers on bounded windows

The coordinate includes the translation and the factor κ.
Its real and imaginary parts need not be Euclidean coordinates
on the window. The hypotheses concern only their ranges.
-/

noncomputable section
open Set Complex Filter
open scoped Topology
namespace Hilbert16.Maximum

theorem sinh_re (z : ℂ) : (sinh z).re = Real.sinh z.re * Real.cos z.im := by
  conv_lhs => rw [← re_add_im z,sinh_add,cosh_mul_I,sinh_mul_I]
  simp [mul_re,mul_im,← ofReal_cosh,← ofReal_sinh,← ofReal_sin,← ofReal_cos]

theorem cosh_re (z : ℂ) : (cosh z).re = Real.cosh z.re * Real.cos z.im := by
  conv_lhs => rw [← re_add_im z,cosh_add,cosh_mul_I,sinh_mul_I]
  simp [mul_re,mul_im,← ofReal_cosh,← ofReal_sinh,← ofReal_sin,← ofReal_cos]

theorem cos_lower {y a : ℝ} (hy : |y| ≤ a) (ha : a ≤ Real.pi) :
    Real.cos a ≤ Real.cos y := by
  rw [← Real.cos_abs y]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) ha hy

theorem sinh_sides (z : ℂ) (h : z.re = 0 ∨ |z.im| = Real.pi/2) : (sinh z).re = 0 := by
  rw [sinh_re]
  rcases h with h | h
  · simp [h]
  · rw [← Real.cos_abs z.im,h,Real.cos_pi_div_two,mul_zero]

theorem sinh_upper {z : ℂ} (hz : 0 ≤ z.re) : (sinh z).re ≤ Real.exp z.re := by
  rw [sinh_re]
  have hu := mul_le_of_le_one_right (Real.sinh_nonneg_iff.mpr hz) (Real.cos_le_one z.im)
  linarith [Real.cosh_pos z.re,Real.cosh_add_sinh z.re]

theorem sinh_lower {z : ℂ} {x y : ℝ} (hx : 0 < x) (hx' : x ≤ z.re)
    (hy : |z.im| ≤ y) (hy' : y < Real.pi/2) :
    0 < Real.sinh x * Real.cos y ∧ Real.sinh x * Real.cos y ≤ (sinh z).re := by
  have hs := Real.sinh_pos_iff.mpr hx
  have hc : 0 < Real.cos y :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos,abs_nonneg z.im],hy'⟩
  refine ⟨mul_pos hs hc,?_⟩
  rw [sinh_re]
  exact mul_le_mul (Real.sinh_le_sinh.mpr hx') (cos_lower hy (by linarith [Real.pi_pos]))
    hc.le (Real.sinh_nonneg_iff.mpr (hx.le.trans hx'))

variable {ψ G : ℂ → ℂ} {Ω : Set ℂ} {B t k R a : ℝ}

public def sinhWeight (t : ℝ) (ψ : ℂ → ℂ) (z : ℂ) : ℂ := t * sinh (ψ z)

theorem hol_sinhWeight (h : DiffContOnCl ℂ ψ Ω) (t : ℝ) :
    DiffContOnCl ℂ (sinhWeight t ψ) Ω :=
  ⟨h.differentiableOn.csinh.const_mul _,
    continuousOn_const.mul (continuous_sinh.comp_continuousOn h.continuousOn)⟩

@[simp] theorem sinhWeight_re (t : ℝ) (ψ : ℂ → ℂ) (z : ℂ) :
    (sinhWeight t ψ z).re = t * (sinh (ψ z)).re := by simp [sinhWeight,mul_re]

/-- The cost comparison in §6.16, Step 3. L and l are the
logarithms of the two positive slopes. -/
theorem sinh_cost {u : ℂ} {X x L l C E : ℝ} (ht : 0 ≤ t)
    (hl : l-L ≤ (1-k)*(x-X)+C) (hu : 0 ≤ u.re) (he : u.re ≤ k*(x-X)+E) :
    t * Real.exp (X-L) * (sinh u).re ≤ t * Real.exp (C+E) * Real.exp (x-l) := by
  apply le_trans (mul_le_mul_of_nonneg_left (sinh_upper hu) (mul_nonneg ht (Real.exp_pos _).le))
  rw [mul_assoc,mul_assoc,← Real.exp_add,← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) ht

/-- Far end of the tube. The extra unit of exponent absorbs any
fixed logarithmic loss. -/
theorem far_end {d k C E X : ℝ} (hk : k < d) (hX : C+E ≤ X) :
    let B := (2-k)/(d-k)
    Real.exp (C+X+k*(B-1)*X) ≤ Real.exp (d*B*X-E) := by
  let B := (2-k)/(d-k)
  have hb : B * (d-k) = 2-k := div_mul_cancel₀ _ (sub_pos.mpr hk).ne'
  have h : B * (d-k) * X = (2-k) * X := congrArg (· * X) hb
  change Real.exp (C+X+k*(B-1)*X) ≤ Real.exp (d*B*X-E)
  exact Real.exp_le_exp.mpr (by linarith)

public def coshWeight (t : ℝ) (ψ : ℂ → ℂ) (z : ℂ) : ℂ := t * cosh (ψ z)

theorem hol_coshWeight (h : DiffContOnCl ℂ ψ Ω) (t : ℝ) :
    DiffContOnCl ℂ (coshWeight t ψ) Ω :=
  ⟨h.differentiableOn.ccosh.const_mul _,
    continuousOn_const.mul (continuous_cosh.comp_continuousOn h.continuousOn)⟩

@[simp] theorem coshWeight_re (t : ℝ) (ψ : ℂ → ℂ) (z : ℂ) :
    (coshWeight t ψ z).re = t * (Real.cosh (ψ z).re * Real.cos (ψ z).im) := by
  simp [coshWeight,mul_re,cosh_re]

/-- Lemma 6.10, Step 5. The extra loss at the two ends of a
window contributes only a cosh ratio in the interior. -/
theorem window (hb : Bornology.IsBounded Ω) (hf : DiffContOnCl ℂ G Ω)
    (hψ : DiffContOnCl ℂ ψ Ω) (ht : 0 ≤ t) (ha : 0 ≤ a) (ha' : a < Real.pi/2)
    (hw : ∀ z ∈ frontier Ω, |(ψ z).im| ≤ a)
    (h : ∀ z ∈ frontier Ω, ‖G z‖ ≤ Real.exp B ∨
      (|(ψ z).re| = R ∧ ‖G z‖ ≤ Real.exp (B+t)))
    {z : ℂ} (hz : z ∈ closure Ω) :
    ‖G z‖ ≤ Real.exp (B + t / (Real.cosh R * Real.cos a) * Real.cosh (ψ z).re) := by
  let q := t / (Real.cosh R * Real.cos a)
  have hc : 0 < Real.cos a := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],ha'⟩
  have hp : 0 < Real.cosh R * Real.cos a := mul_pos (Real.cosh_pos _) hc
  have hq : 0 ≤ q := div_nonneg ht hp.le
  have hu (u : ℂ) (hu : u ∈ frontier Ω) :
      ‖G u‖ ≤ Real.exp B * Real.exp (-(coshWeight (-q) ψ u).re) := by
    rw [coshWeight_re,neg_mul,neg_neg,← Real.exp_add]
    have hy := cos_lower (hw u hu) (by linarith [Real.pi_pos])
    rcases h u hu with hf | ⟨he,hf⟩
    · exact hf.trans (Real.exp_le_exp.mpr (le_add_of_nonneg_right
        (mul_nonneg hq (mul_nonneg (Real.cosh_pos _).le (hc.le.trans hy)))))
    rw [← Real.cosh_abs,he]
    have he' : q * (Real.cosh R * Real.cos a) = t := div_mul_cancel₀ _ hp.ne'
    apply hf.trans
    rw [Real.exp_le_exp, ← he']
    gcongr
  have hh := bounded_weight hb (hol_coshWeight hψ (-q)) hf hu hz
  rw [coshWeight_re,neg_mul,neg_neg,← Real.exp_add] at hh
  refine hh.trans (Real.exp_le_exp.mpr (add_le_add_right ?_ B))
  exact mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right (Real.cosh_pos _).le (Real.cos_le_one _)) hq

theorem window_bounded {D C : ℝ} (hD : 0 ≤ D) (hC : 1 ≤ C) :
    D / Real.cosh (C * Real.log (2+D)) ≤ 2 := by
  apply (div_le_iff₀ (Real.cosh_pos _)).mpr
  have h : 2+D ≤ Real.exp (C * Real.log (2+D)) := by
    apply (Real.log_le_iff_le_exp (by linarith)).mp
    exact le_mul_of_one_le_left (Real.log_nonneg (by linarith)) hC
  rw [Real.cosh_eq]
  linarith [Real.exp_pos (-(C * Real.log (2+D)))]

end Hilbert16.Maximum
end
end -- module Hilbert16.Maximum.Hyperbolic

section -- module Hilbert16.Expansion.Targets



/-!
# Passing from real decay to collar estimates (§§6.15–6.16)

The inputs are inequalities on the coordinates, costs and domains.
The threshold of the real decay can vary with the target and is
absent from the conclusion.
-/

noncomputable section
open Set Filter Topology
namespace Hilbert16.Expansion.Level
open Maximum

variable (L : Level)

/-- Data at a central or bounded-slope target. The domain and the
weight H can both depend on the target. -/
public structure Direct (z : ℂ) (d B : ℝ) where
  S : Setting
  H : ℝ
  pos : 0 < H
  hit : z ∈ S.Ω
  value : S.G z = L.G z
  ray : ∀ᶠ u : ℝ in atTop, S.G u = L.G u ∧ (S.L u).re ≤ L.scale u + 1
  inside : 0 ≤ (S.L z).re
  left : ∀ w ∈ frontier S.Ω, (S.L w).re ≤ (S.L z).re/4
  cost : ∀ i w, w ∈ S.Ω → w ∈ S.support i → (S.L z).re/4 ≤ (S.L w).re →
    H * (S.L w).re ≤ S.cost i w
  absorbs : S.Cg * (S.Z z).re ≤ H * (S.L z).re/4
  rate : d ≤ H * (S.L z).re/2
  uniform : S.prefactor correctionConstant S.Cg ≤ Real.exp B

theorem Direct.bound {L : Level} {z : ℂ} {d B : ℝ} (A : Direct L z d B) (hf : L.Flat) :
    ‖L.G z‖ ≤ Real.exp (B-d) := by
  have hflat : FlatRay A.S.G L.scale := by
    intro N hN
    obtain ⟨C,hC⟩ := hf N hN
    refine ⟨C,?_⟩
    filter_upwards [A.ray,hC] with u hu hc
    rwa [hu.1]
  have hr := A.S.rayBound_of_flat hflat (A.ray.mono fun _ h => h.2) A.S.Cg_nonneg A.pos
  have h := A.S.target_estimate correction correctionConstant_nonneg le_rfl A.pos hr
    A.hit A.inside A.left A.cost A.absorbs
  rw [A.value] at h
  rw [sub_eq_add_neg,Real.exp_add]
  exact h.trans (mul_le_mul A.uniform (Real.exp_le_exp.mpr (neg_le_neg A.rate))
    (Real.exp_pos _).le (Real.exp_pos _).le)

/-- Data for the large-slope tube. All its boundary targets use
the direct estimate, with individually chosen weights and left ends. -/
public structure Tube (z : ℂ) (d B : ℝ) where
  Q : Set ℂ
  bounded : Bornology.IsBounded Q
  isOpen : IsOpen Q
  hit : z ∈ closure Q
  b : ℝ
  w : ℝ
  width : 0 ≤ w
  strip : ∀ y ∈ Q, b < y.re ∧ |y.im| < w/2
  regular : ContDiffOn ℝ 1 L.G Q
  cont : ContinuousOn L.G (closure Q)
  ψ : ℂ → ℂ
  hol : DiffContOnCl ℂ ψ Q
  t : ℝ
  M : ℝ
  nonneg : 0 ≤ M
  envelope : ∀ y ∈ Q, Real.exp (sinhWeight t ψ y).re * ‖CauchyGreen.dbar L.G y‖ ≤
    M * Real.exp (-y.re)
  C : ℝ
  boundary : ∀ y ∈ frontier Q, Nonempty (L.Direct y (sinhWeight t ψ y).re C)
  rate : d ≤ (sinhWeight t ψ z).re
  uniform : Real.exp C + 2 * (correctionConstant * M * Real.exp (-b) * (1+w)) ≤ Real.exp B

theorem Tube.bound {L : Level} {z : ℂ} {d B : ℝ} (A : Tube L z d B) (hf : L.Flat) :
    ‖L.G z‖ ≤ Real.exp (B-d) := by
  have h (y : ℂ) (hy : y ∈ frontier A.Q) :
      ‖L.G y‖ ≤ Real.exp A.C * Real.exp (-(sinhWeight A.t A.ψ y).re) := by
    obtain ⟨D⟩ := A.boundary y hy
    rw [← Real.exp_add,← sub_eq_add_neg]
    exact D.bound hf
  have hh := bounded_corrected A.bounded A.isOpen A.width A.strip (hol_sinhWeight A.hol _)
    A.regular A.cont A.nonneg A.envelope h A.hit
  rw [sub_eq_add_neg,Real.exp_add]
  exact hh.trans (mul_le_mul A.uniform (Real.exp_le_exp.mpr (neg_le_neg A.rate))
    (Real.exp_pos _).le (Real.exp_pos _).le)

public def Targets (K : Collars ℂ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ ε in 𝓝[>] 0, ∃ B : ℝ, ∀ᶠ z in K.points ε,
    Nonempty (L.Direct z (c * K.V z) B) ∨ Nonempty (L.Tube z (c * K.V z) B)

/-- Step 2 of Theorem 6.2. -/
theorem Targets.small {L : Level} {K : Collars ℂ} (h : L.Targets K) (hf : L.Flat) :
    K.small L.G := by
  obtain ⟨c,hc,h⟩ := h
  refine ⟨c,hc,?_⟩
  filter_upwards [h] with ε hε
  obtain ⟨B,hB⟩ := hε
  refine ⟨B,?_⟩
  filter_upwards [hB] with z hz
  rcases hz with ⟨⟨A⟩⟩ | ⟨⟨A⟩⟩
  · exact A.bound hf
  · exact A.bound hf

end Hilbert16.Expansion.Level
end
end -- module Hilbert16.Expansion.Targets

section -- module Hilbert16.CauchyGreen.Direct



/-! An uncorrected cost criterion for the targets in §§6.15–6.16. -/

noncomputable section

namespace Hilbert16.CauchyGreen.Band.Bounds

open Complex Set Filter Topology Maximum Expansion

variable {P : Band} {G : ℂ → ℂ} (A : P.Bounds G) {z : ℂ} {d B : ℝ}

/-- An unnormalized budget covering both interior growth and the desired decay. -/
public def charge (z : ℂ) (d : ℝ) := 8 * A.C * ((Complex.exp (P.f z)).re + 1) + 4 * max d 0 + 1

/-- Only coordinates and costs before the correction appear in the comparison at
the target and the supports. The weight in the maximum principle is chosen here. -/
theorem direct {L : Level} (hz : z ∈ P.O) (hb : P.b < z.re) (hv : G z = L.G z)
    (hr : ∀ᶠ u : ℝ in atTop, G u = L.G u ∧ (P.L u).re ≤ L.scale u)
    (hx : 16 * P.δ < (P.L z).re)
    (hl : ∀ w ∈ P.W, w.re = P.b → (P.L w).re ≤ (P.L z).re / 8)
    (hc : ∀ i w, w ∈ P.W → w ∈ A.E.support i → (P.L z).re / 8 ≤ (P.L w).re →
      2 * A.charge z d * (P.L w).re ≤ (P.L z).re * A.E.cost i w)
    (hB : A.setting.prefactor correctionConstant A.C ≤ Real.exp B) :
    Nonempty (L.Direct z d B) := by
  let x := (P.L z).re
  let X := (P.side.func z).re
  let H := A.charge z d / x
  have hδ := P.δ_nonneg
  have he : |X - x| ≤ P.δ := P.side.re_error z
  change 16 * P.δ < x at hx
  have hp : 0 < x := by linarith
  have hh : x / 2 ≤ X := by linarith [(abs_le.mp he).1]
  have hX : 0 < X := by linarith
  have hm : z ∈ P.Ω := ⟨hz, hb, hX⟩
  have hy := P.lowerZ z (P.subset_W hm)
  have hnonneg : 0 ≤ A.C * ((Complex.exp (P.f z)).re + 1) :=
    mul_nonneg A.C_nonneg (by linarith)
  have hq : 0 < A.charge z d := by unfold charge; linarith [le_max_right d 0]
  have hH : 0 < H := div_pos hq hp
  have hbudget : H * x = A.charge z d := div_mul_cancel₀ _ hp.ne'
  have hweight : A.charge z d / 2 ≤ H * X := by
    linarith [mul_le_mul_of_nonneg_left hh hH.le]
  refine ⟨⟨A.setting, H, hH, hm, hv, ?_, hX.le, ?_, ?_, ?_, ?_, hB⟩⟩
  · filter_upwards [hr] with u hu
    refine ⟨hu.1, ?_⟩
    change (P.side.func u).re ≤ L.scale u + 1
    linarith [hu.2, (abs_le.mp (P.side.re_error u)).2, P.δ_small]
  · intro w hw
    change (P.side.func w).re ≤ X / 4
    rcases P.domain.2.2.2.2 w hw with h | h
    · rw [h]; linarith
    have hleft := hl w (P.closure_W (frontier_subset_closure hw)) h
    change (P.L w).re ≤ x / 8 at hleft
    linarith [(abs_le.mp (P.side.re_error w)).2, (abs_le.mp he).1]
  · intro i w hw hi hs
    change X / 4 ≤ (P.side.func w).re at hs
    have h₁ := compare_target (ρ := 1 / 4) (by norm_num) (by norm_num) he
      (P.side.re_error w) (by linarith) (by linarith)
    have hleft : (P.L z).re / 8 ≤ (P.L w).re := by change x / 8 ≤ _; linarith [h₁.2.1]
    have hcost := hc i w (P.subset_W hw) hi hleft
    change H * (P.side.func w).re ≤ A.E.cost i w
    calc
      _ ≤ H * (2 * (P.L w).re) := mul_le_mul_of_nonneg_left h₁.2.2 hH.le
      _ = (2 * A.charge z d * (P.L w).re) / x := by unfold H; ring
      _ ≤ _ := (div_le_iff₀ hp).mpr (by rw [mul_comm (A.E.cost i w)]; exact hcost)
  · change A.C * (P.scale.func z).re ≤ H * X / 4
    have hs := (abs_le.mp (P.scale.re_error z)).2
    simp only [Function.comp_apply] at hs
    have h' : (P.scale.func z).re ≤ (Complex.exp (P.f z)).re + 1 := by linarith [P.δ_small]
    unfold charge at hweight
    linarith [mul_le_mul_of_nonneg_left h' A.C_nonneg, le_max_right d 0]
  · change d ≤ H * X / 2
    unfold charge at hweight
    linarith [le_max_left d 0]

end Hilbert16.CauchyGreen.Band.Bounds
end
end -- module Hilbert16.CauchyGreen.Direct

section -- module Hilbert16.Maximum.Junction



/-!
# Barriers at the two ends of an inner domain (§6.10, Steps 3 and 4)

A strict *relative* margin for the angular shift suffices. The angle
itself may tend to π/2. The additive constant in the interior growth
bound disappears altogether.
-/

noncomputable section
open Filter Set Complex Topology
namespace Hilbert16.Maximum

theorem shift_angle {y h : ℝ} (hm : |h| ≤ (Real.pi/2 - |y|)/2) :
    0 ≤ Real.cos y ∧ Real.cos y / 2 ≤ Real.cos (y+h) := by
  let θ := Real.pi/2 - |y|
  have hθ : 0 ≤ θ := by unfold θ; linarith [abs_nonneg h]
  have hθ' : θ ≤ Real.pi/2 := by unfold θ; linarith [abs_nonneg y]
  have hy : |y| ≤ Real.pi/2 := sub_nonneg.mp hθ
  have hh : |y+h| ≤ Real.pi/2-θ/2 := by unfold θ; linarith [abs_add_le y h]
  have hc := cos_lower hh (by linarith [Real.pi_pos])
  rw [Real.cos_pi_div_two_sub] at hc
  have he : Real.cos y = Real.sin θ := by rw [show θ = Real.pi/2-|y| from rfl,
    Real.sin_pi_div_two_sub,Real.cos_abs]
  refine ⟨Real.cos_nonneg_of_mem_Icc (abs_le.mp hy),le_trans ?_ hc⟩
  rw [he]
  have h₂ := Real.sin_two_mul (θ/2)
  rw [show 2*(θ/2) = θ by ring] at h₂
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ θ/2 by linarith) (by linarith)
  linarith [mul_le_of_le_one_right hs (Real.cos_le_one (θ/2))]

variable {ψ F : ℂ → ℂ} {Ω : Set ℂ} {a A B C L X : ℝ}

public def atRight (ψ : ℂ → ℂ) (a : ℝ) (z : ℂ) : ℂ := exp (ψ z + a * z)

theorem right_lower {z : ℂ} (h : |a*z.im| ≤ (Real.pi/2 - |(ψ z).im|)/2) :
    0 ≤ (exp (ψ z)).re ∧ Real.exp (a*z.re) * (exp (ψ z)).re / 2 ≤ (atRight ψ a z).re := by
  obtain ⟨h₁,h₂⟩ := shift_angle h
  simp only [atRight,exp_re,add_re,add_im,mul_re,mul_im,ofReal_re,ofReal_im,zero_mul,
    sub_zero,add_zero,Real.exp_add]
  refine ⟨mul_nonneg (Real.exp_pos _).le h₁,?_⟩
  have := mul_le_mul_of_nonneg_left h₂
    (mul_nonneg (Real.exp_pos (ψ z).re).le (Real.exp_pos (a*z.re)).le)
  linarith

theorem right_dominates (ha : 0 < a) (he : Escapes Ω (fun z => exp (ψ z)))
    (hang : ∀ z ∈ Ω, |a*z.im| ≤ (Real.pi/2 - |(ψ z).im|)/2)
    (hg : ∀ z ∈ Ω, ‖F z‖ ≤ Real.exp (A*(exp (ψ z)).re+B)) :
    Dominates Ω F (atRight ψ a) := by
  intro δ hδ b
  have ht : Tendsto (fun x : ℝ => (δ/2)*Real.exp (a*x)) atTop atTop :=
    (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop ha)).const_mul_atTop (half_pos hδ)
  obtain ⟨R,hR⟩ := eventually_atTop.mp (ht.eventually (eventually_ge_atTop (A+1)))
  obtain ⟨T,hT⟩ := he (B-b)
  refine ⟨max R T,fun z hz hx => (hg _ hz).trans (Real.exp_le_exp.mpr ?_)⟩
  obtain ⟨hn,hl⟩ := right_lower (hang _ hz)
  have hm := mul_le_mul_of_nonneg_right (hR _ ((le_max_left _ _).trans hx)) hn
  have hu := mul_le_mul_of_nonneg_left hl hδ.le
  have hv := hT _ hz ((le_max_right _ _).trans hx)
  linarith

/-- Parameter X bounds the real part of ψ on the left segment,
and L is the extra logarithmic loss there. -/
public def atLeft (ψ : ℂ → ℂ) (L X : ℝ) (z : ℂ) : ℂ :=
  (L / Real.cos (Real.pi/4) : ℝ) * exp (((X:ℂ) - ψ z) * (1/2 : ℝ))

theorem cos_quarter_pos : 0 < Real.cos (Real.pi/4) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩

theorem left_bounds {z : ℂ} (hL : 0 ≤ L) (hy : |(ψ z).im| ≤ Real.pi/2) :
    L * Real.exp ((X-(ψ z).re)/2) ≤ (atLeft ψ L X z).re ∧
    (atLeft ψ L X z).re ≤ L / Real.cos (Real.pi/4) * Real.exp ((X-(ψ z).re)/2) := by
  have ha : |(ψ z).im/2| ≤ Real.pi/4 := by rw [abs_div,abs_two]; linarith
  have hc := cos_lower ha (by linarith [Real.pi_pos])
  have he : (atLeft ψ L X z).re =
      L / Real.cos (Real.pi/4) * Real.exp ((X-(ψ z).re)/2) * Real.cos ((ψ z).im/2) := by
    simp only [atLeft,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,exp_re,mul_im,
      sub_im,sub_re,mul_zero,zero_add,zero_sub,neg_mul,Real.cos_neg]
    ring_nf
  rw [he]
  have hp : 0 ≤ L / Real.cos (Real.pi/4) * Real.exp ((X-(ψ z).re)/2) :=
    mul_nonneg (div_nonneg hL cos_quarter_pos.le) (Real.exp_pos _).le
  refine ⟨?_,mul_le_of_le_one_right hp (Real.cos_le_one _)⟩
  have hh := mul_le_mul_of_nonneg_left hc hp
  rw [mul_right_comm, div_mul_cancel₀ _ cos_quarter_pos.ne'] at hh
  exact hh

/-- The loss on the left boundary is exponentially damped in
the logarithmic coordinate. No ray bound is required. -/
theorem junction (hb : LeftBounded Ω) (hf : DiffContOnCl ℂ F Ω) (hψ : DiffContOnCl ℂ ψ Ω)
    (he : Escapes Ω (fun z => exp (ψ z))) (ha : 0 < a)
    (hang : ∀ z ∈ closure Ω, |a*z.im| ≤ (Real.pi/2 - |(ψ z).im|)/2)
    (hg : ∀ z ∈ Ω, ‖F z‖ ≤ Real.exp (A*(exp (ψ z)).re+B))
    (hL : 0 ≤ L) (h : ∀ z ∈ frontier Ω, ‖F z‖ ≤ Real.exp C ∨
      ((ψ z).re ≤ X ∧ ‖F z‖ ≤ Real.exp (C+L)))
    {z : ℂ} (hz : z ∈ Ω) :
    ‖F z‖ ≤ Real.exp (C + L / Real.cos (Real.pi/4) * Real.exp ((X-(ψ z).re)/2)) := by
  let W := fun z => -(atLeft ψ L X z)
  have hl : DiffContOnCl ℂ W Ω :=
    ⟨((((hψ.differentiableOn.const_sub _).mul_const _).cexp).const_mul _).neg,
      (continuousOn_const.mul (((continuousOn_const.sub hψ.continuousOn).mul continuousOn_const).cexp)).neg⟩
  have hr : DiffContOnCl ℂ (atRight ψ a) Ω :=
    ⟨(hψ.differentiableOn.add (differentiableOn_id.const_mul _)).cexp,
      (hψ.continuousOn.add (continuousOn_const.mul continuousOn_id)).cexp⟩
  have hy (z) (hz : z ∈ closure Ω) : |(ψ z).im| ≤ Real.pi/2 := by
    linarith [hang _ hz,abs_nonneg (a*z.im)]
  have hu (z) (hz : z ∈ closure Ω) : 0 ≤ (atLeft ψ L X z).re :=
    (mul_nonneg hL (Real.exp_pos _).le).trans (left_bounds hL (hy _ hz)).1
  have hf' : Dominates Ω (multiplyExp W F) (atRight ψ a) := by
    refine right_dominates (A := A) (B := B) ha he (fun z hz => hang z (subset_closure hz)) ?_
    intro y h₁
    rw [norm_multiplyExp]
    refine (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr ?_)).trans (hg y h₁)
    exact neg_nonpos.mpr (hu y (subset_closure h₁))
  have hbd (y) (h₁ : y ∈ frontier Ω) : ‖multiplyExp W F y‖ ≤ Real.exp C := by
    rw [norm_multiplyExp_le_iff,← Real.exp_add]
    change ‖F y‖ ≤ Real.exp (C + -(-(atLeft ψ L X y).re))
    rw [neg_neg]
    have hc := frontier_subset_closure h₁
    rcases h y h₁ with hv | ⟨hx,hv⟩
    · exact hv.trans (Real.exp_le_exp.mpr (le_add_of_nonneg_right (hu y hc)))
    have hlarge : L ≤ L * Real.exp ((X-(ψ y).re)/2) :=
      le_mul_of_one_le_right hL (Real.one_le_exp (by linarith))
    exact hv.trans (Real.exp_le_exp.mpr (add_le_add_right
      (hlarge.trans (left_bounds hL (hy y hc)).1) C))
  have hn (y) (hy : y ∈ frontier Ω) : 0 ≤ (atRight ψ a y).re := by
    obtain ⟨h₁,h₂⟩ := right_lower (hang y (frontier_subset_closure hy))
    exact (by positivity : 0 ≤ Real.exp (a*y.re) * (exp (ψ y)).re / 2).trans h₂
  have hh := of_barrier hb (diff_multiplyExp hl hf) hr hn hf' (Real.exp_pos _).le hbd z hz
  rw [norm_multiplyExp_le_iff,← Real.exp_add] at hh
  simp only [W,neg_re,neg_neg] at hh
  exact hh.trans (Real.exp_le_exp.mpr (add_le_add_right (left_bounds hL (hy z (subset_closure hz))).2 C))

end Hilbert16.Maximum
end
end -- module Hilbert16.Maximum.Junction

section -- module Hilbert16.Maximum.Inner



/-!
# Growth of the normalized function in a junction (§6.10)

Interior growth is used only on receding truncations. At interior
points far enough from the left end, the additive error in the final
logarithmic bound is uniform in the interior growth constants.
-/

noncomputable section
open Filter Set Complex Topology
namespace Hilbert16.Maximum
open CauchyGreen

/-- The inputs immediately after Step 1 of §6.10. -/
public structure Inner (F : ℂ → ℂ) where
  Ω : Set ℂ
  b : ℝ
  w : ℝ
  hw : 0 ≤ w
  ho : IsOpen Ω
  strip : ∀ z ∈ Ω, b < z.re ∧ |z.im| < w/2
  hF : ContDiffOn ℝ 1 F Ω
  cont : ContinuousOn F (closure Ω)
  M : ℝ
  hM : 0 ≤ M
  envelope : ∀ z ∈ Ω, ‖dbar F z‖ ≤ M * Real.exp (-z.re)
  ψ : ℂ → ℂ
  hψ : DiffContOnCl ℂ ψ Ω
  escape : Escapes Ω (fun z => exp (ψ z))
  a : ℝ
  ha : 0 < a
  angle : ∀ z ∈ closure Ω, |a*z.im| ≤ (Real.pi/2 - |(ψ z).im|)/2
  A : ℝ
  B : ℝ
  hA : 0 ≤ A
  hB : 0 ≤ B
  growth : ∀ z ∈ Ω, ‖F z‖ ≤ Real.exp (A*(exp (ψ z)).re+B)
  C : ℝ
  L : ℝ
  X : ℝ
  hC : 0 ≤ C
  hL : 0 ≤ L
  boundary : ∀ z ∈ frontier Ω, ‖F z‖ ≤ Real.exp C ∨
    ((ψ z).re ≤ X ∧ ‖F z‖ ≤ Real.exp (C+L))

namespace Inner
variable {F : ℂ → ℂ} (J : Inner F)

public def loss : ℝ := Real.log (1 + correctionConstant * J.M * Real.exp (-J.b) * (1+J.w))

public def left (z : ℂ) : ℝ := J.L / Real.cos (Real.pi/4) * Real.exp ((J.X-(J.ψ z).re)/2)

theorem left_nonneg (z : ℂ) : 0 ≤ J.left z :=
  mul_nonneg (div_nonneg J.hL cos_quarter_pos.le) (Real.exp_pos _).le

private theorem move {K t : ℝ} {u v : ℂ} (hk : 0 ≤ K) (ht : 0 ≤ t)
    (he : ‖u-v‖ ≤ K) (hv : ‖v‖ ≤ Real.exp t) :
    ‖u‖ ≤ Real.exp (t + Real.log (1+K)) := by
  rw [Real.exp_add,Real.exp_log (by linarith),mul_add,mul_one]
  linarith [norm_sub_norm_le u v, le_mul_of_one_le_left hk (Real.one_le_exp ht)]

theorem growth_bound {z : ℂ} (hz : z ∈ J.Ω) :
    ‖F z‖ ≤ Real.exp (J.C + 2*J.loss + J.left z) := by
  let K := correctionConstant * J.M * Real.exp (-J.b) * (1+J.w)
  have hk : 0 ≤ K := by
    have := correctionConstant_nonneg
    have := J.hw
    have := J.hM
    positivity
  have hl : 0 ≤ J.loss := Real.log_nonneg (le_add_of_nonneg_right hk)
  obtain ⟨G,hG,herr⟩ := correction.on_strip correctionConstant_nonneg
    J.ho J.hw J.strip J.hF J.cont J.hM J.envelope
  have hh (w : ℂ) : ‖G w - F w‖ ≤ K := by rw [norm_sub_rev]; exact herr w
  have hg (w : ℂ) (hw : w ∈ J.Ω) :
      ‖G w‖ ≤ Real.exp (J.A * (exp (J.ψ w)).re + (J.B + J.loss)) := by
    rw [← add_assoc]
    exact move hk (add_nonneg (mul_nonneg J.hA (right_lower (J.angle _ (subset_closure hw))).1)
      J.hB) (hh w) (J.growth w hw)
  have hb := leftBounded_of_strip (fun w hw => And.intro (J.strip w hw).1.le (J.strip w hw).2.le)
  have hd : ‖G z‖ ≤ Real.exp (J.C + J.loss + J.left z) := by
    refine junction hb hG J.hψ J.escape J.ha J.angle hg J.hL ?_ hz
    intro w hw
    rcases J.boundary w hw with h | ⟨hv,h⟩
    · exact Or.inl (move hk J.hC (hh w) h)
    right
    rw [add_right_comm]
    exact ⟨hv,move hk (add_nonneg J.hC J.hL) (hh w) h⟩
  rw [show J.C+2*J.loss+J.left z = (J.C+J.loss+J.left z)+J.loss by ring]
  exact move hk (add_nonneg (add_nonneg J.hC hl) (J.left_nonneg z)) (herr z) hd

theorem left_le_one {z : ℂ} (hz : J.X + 2 * Real.log (1+J.L/Real.cos (Real.pi/4)) ≤ (J.ψ z).re) :
    J.left z ≤ 1 := by
  let D := J.L / Real.cos (Real.pi/4)
  have hd : 0 ≤ D := div_nonneg J.hL cos_quarter_pos.le
  change J.X + 2 * Real.log (1+D) ≤ (J.ψ z).re at hz
  have he : Real.exp ((J.X-(J.ψ z).re)/2) ≤ (1+D)⁻¹ := by
    rw [← Real.exp_log (show 0 < 1+D by linarith),← Real.exp_neg,Real.exp_le_exp]
    linarith
  exact (mul_le_mul_of_nonneg_left he hd).trans
    (by rw [← div_eq_mul_inv,div_le_one (by linarith)]; linarith)

theorem bounded_tail (hr : ∀ᶠ u : ℝ in atTop, (u:ℂ) ∈ J.Ω) :
    ∀ᶠ u : ℝ in atTop, ‖F u‖ ≤ Real.exp (J.C + 2*J.loss + 1) := by
  let T := J.X + 2 * Real.log (1+J.L/Real.cos (Real.pi/4))
  obtain ⟨R,hR⟩ := J.escape (Real.exp T)
  filter_upwards [hr,eventually_ge_atTop R] with u hu hx
  have he : T ≤ (J.ψ u).re := by
    apply Real.exp_le_exp.mp
    apply (hR _ hu hx).trans
    rw [exp_re]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.cos_le_one _)
  exact (J.growth_bound hu).trans
    (Real.exp_le_exp.mpr (add_le_add_right (J.left_le_one he) _))

end Inner
end Hilbert16.Maximum
end
end -- module Hilbert16.Maximum.Inner

section -- module Hilbert16.CauchyGreen.Junction



/-! Normalization on the inner domain of a junction (§6.10). -/

noncomputable section

namespace Hilbert16.CauchyGreen

open Complex Set Filter Topology Maximum

lemma Band.log_error_scaled (P : Band) {z : ℂ} (hz : z ∈ P.O) :
    ‖P.ψ z - P.f z‖ ≤ 3 / 2 * P.δ * Real.exp (-(P.f z).re) := by
  refine (proxyLog_bound ((P.rel_small hz).trans (by norm_num))).trans ?_
  rw [norm_exp, div_eq_mul_inv ‖_‖, Real.exp_neg, mul_assoc]
  gcongr
  exact P.scale.small z

lemma Band.scale_escapes (P : Band) {Ω : Set ℂ} (hs : Ω ⊆ P.O)
    (he : Escapes Ω (Complex.exp ∘ P.f)) : Escapes Ω (Complex.exp ∘ P.ψ) := by
  intro t
  obtain ⟨R, hR⟩ := he (t + P.δ)
  refine ⟨R, fun z hz hr => ?_⟩
  rw [Function.comp_apply, P.exp_ψ (hs hz)]
  linarith [(abs_le.mp (P.scale.re_error z)).1, hR z hz hr]

lemma Band.inner_angle (P : Band) {a : ℝ} {z : ℂ} (hz : z ∈ P.O)
    (h : 2 * |a * z.im| + |(P.f z).im| + 3 / 2 * P.δ * Real.exp (-(P.f z).re) ≤ Real.pi / 2) :
    |a * z.im| ≤ (Real.pi / 2 - |(P.ψ z).im|) / 2 := by
  have he := (abs_im_le_norm _).trans (P.log_error_scaled hz)
  rw [sub_im] at he
  linarith [abs_sub_abs_le_abs_sub (P.ψ z).im (P.f z).im]

/-- W is the holomorphic divisor in exponential coordinates. At a terminal
junction one takes W = 0. Z is its uncorrected counterpart. -/
public structure Band.Junction (P : Band) (G W Z : ℂ → ℂ) where
  Ω : Set ℂ
  ho : IsOpen Ω
  b : ℝ
  left : ∀ z ∈ Ω, b < z.re
  inner : closure Ω ⊆ P.D
  smooth : ContDiffOn ℝ 1 G Ω
  continuous : ContinuousOn G (closure Ω)
  divisor : DiffContOnCl ℂ W Ω
  ε : ℝ
  hε : 0 ≤ ε
  error : ∀ z ∈ closure Ω, |(W z).re - (Z z).re| ≤ ε
  lower : ∀ z ∈ Ω, -ε ≤ (W z).re
  E : Defects Ω G
  escape : Escapes Ω (Complex.exp ∘ P.f)
  a : ℝ
  ha : 0 < a
  angle : ∀ z ∈ closure Ω, 2 * |a * z.im| + |(P.f z).im| +
    3 / 2 * P.δ * Real.exp (-(P.f z).re) ≤ Real.pi / 2
  A : ℝ
  B : ℝ
  C : ℝ
  loss : ℝ
  X : ℝ
  hA : 0 ≤ A
  hB : 0 ≤ B
  hC : 0 ≤ C
  hloss : 0 ≤ loss
  growth : ∀ z ∈ Ω, ‖G z‖ ≤ Real.exp (A * (Complex.exp (P.f z)).re + B)
  boundary : ∀ z ∈ frontier Ω, ‖G z‖ ≤ Real.exp ((Z z).re + C) ∨
    (P.f z).re ≤ X ∧ ‖G z‖ ≤ Real.exp ((Z z).re + (C + loss))

namespace Band.Junction

variable {P : Band} {G W Z : ℂ → ℂ} (J : P.Junction G W Z)

lemma outer : closure J.Ω ⊆ P.O := J.inner.trans P.inner

lemma norm_divided {z : ℂ} {t : ℝ} (hz : z ∈ closure J.Ω) (ht : ‖G z‖ ≤ Real.exp ((Z z).re + t)) :
    ‖multiplyExp (-W) G z‖ ≤ Real.exp (t + J.ε) := by
  rw [norm_multiplyExp, Pi.neg_apply, neg_re]
  refine (mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith [(abs_le.mp (J.error z hz)).1]

public def normalized : Inner (multiplyExp (-W) G) where
  Ω := J.Ω
  b := J.b
  w := P.w
  hw := P.width
  ho := J.ho
  strip := fun z hz => ⟨J.left z hz, P.strip z (J.outer (subset_closure hz))⟩
  hF := by
    have ha : AnalyticOnNhd ℝ (fun z => Complex.exp (-W z)) J.Ω := fun z hz =>
      (J.divisor.differentiableOn.neg.cexp.analyticAt (J.ho.mem_nhds hz)).restrictScalars
    exact (ha.contDiffOn J.ho.uniqueDiffOn).mul J.smooth
  cont := J.divisor.continuousOn.neg.cexp.mul J.continuous
  M := Real.exp J.ε * (J.E.q * J.E.M)
  hM := by unfold Defects.M; positivity
  envelope := by
    intro z hz
    have hd := J.divisor.differentiableOn.neg.cexp.differentiableAt (J.ho.mem_nhds hz)
    have hg := (J.smooth.differentiableOn one_ne_zero).differentiableAt (J.ho.mem_nhds hz)
    have h := J.E.weighted hz (x := 0) fun i hi => (J.E.positive i hz hi).le
    rw [Real.exp_zero, one_mul] at h
    unfold multiplyExp
    rw [dbar_mul (hd.restrictScalars ℝ) hg, dbar_eq_zero hd, mul_zero, add_zero,
      norm_mul, norm_exp, Pi.neg_apply, neg_re, mul_assoc]
    exact mul_le_mul (Real.exp_le_exp.mpr (by linarith [J.lower z hz])) h
      (norm_nonneg _) (Real.exp_pos _).le
  ψ := P.ψ
  hψ := ⟨P.log_smooth.2.mono (subset_closure.trans J.inner), P.log_smooth.2.continuousOn.mono J.inner⟩
  escape := P.scale_escapes (subset_closure.trans J.outer) J.escape
  a := J.a
  ha := J.ha
  angle := fun z hz => P.inner_angle (J.outer hz) (J.angle z hz)
  A := J.A
  B := J.B + J.ε + J.A * P.δ
  hA := J.hA
  hB := add_nonneg (add_nonneg J.hB J.hε) (mul_nonneg J.hA P.δ_nonneg)
  growth := by
    intro z hz
    rw [norm_multiplyExp, Pi.neg_apply, neg_re, P.exp_ψ (J.outer (subset_closure hz))]
    refine (mul_le_mul_of_nonneg_left (J.growth z hz) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    have he := mul_le_mul_of_nonneg_left (abs_le.mp (P.scale.re_error z)).1 J.hA
    simp only [Function.comp_apply] at he
    linarith [J.lower z hz]
  C := J.C + J.ε
  L := J.loss
  X := J.X + 1
  hC := add_nonneg J.hC J.hε
  hL := J.hloss
  boundary := by
    intro z hz
    have hcl := frontier_subset_closure hz
    rcases J.boundary z hz with h | ⟨h₁,h₂⟩
    · exact Or.inl (J.norm_divided hcl h)
    right
    have he := (abs_re_le_norm _).trans (P.log_error (J.outer hcl))
    rw [sub_re] at he
    exact ⟨by linarith [(abs_le.mp he).2], by rw [add_right_comm]; exact J.norm_divided hcl h₂⟩

/-- Growth propagated to the later scale. The old growth constants A and B
are absent from the new estimate. -/
theorem propagate {z : ℂ} (hz : z ∈ J.Ω) :
    ‖G z‖ ≤ Real.exp ((Z z).re + J.C + 2 * J.ε + 2 * J.normalized.loss + J.normalized.left z) := by
  have h := J.normalized.growth_bound hz
  rw [norm_multiplyExp_le_iff, Pi.neg_apply, neg_re, neg_neg, ← Real.exp_add] at h
  refine h.trans (Real.exp_le_exp.mpr ?_)
  change J.C + J.ε + 2 * J.normalized.loss + J.normalized.left z + (W z).re ≤ _
  linarith [(abs_le.mp (J.error z (subset_closure hz))).2]

end Band.Junction
end Hilbert16.CauchyGreen
end
end -- module Hilbert16.CauchyGreen.Junction

section -- module Hilbert16.CauchyGreen.Region



/-! The bounded region of the large-slope estimate (§6.16). The coordinate here
already includes the real shift and the factor κ. No inverse to this coordinate
or choice of component is required. -/

noncomputable section

namespace Hilbert16.CauchyGreen

open Set Complex Filter Topology Maximum Expansion

public def region (Ω : Set ℂ) (ψ : ℂ → ℂ) (T : ℝ) :=
  {z ∈ Ω | 0 < (ψ z).re ∧ (ψ z).re < T ∧ |(ψ z).im| < Real.pi / 2}

public def closedRegion (Ω : Set ℂ) (ψ : ℂ → ℂ) (T : ℝ) :=
  {z ∈ closure Ω | 0 ≤ (ψ z).re ∧ (ψ z).re ≤ T ∧ |(ψ z).im| ≤ Real.pi / 2}

variable {Ω : Set ℂ} {ψ : ℂ → ℂ} {T : ℝ}

lemma region_open (ho : IsOpen Ω) (hc : ContinuousOn ψ Ω) : IsOpen (region Ω ψ T) := by
  have hg : IsOpen {z : ℂ | 0 < z.re ∧ z.re < T ∧ |z.im| < Real.pi / 2} :=
    (isOpen_lt continuous_const continuous_re).inter
      ((isOpen_lt continuous_re continuous_const).inter (isOpen_lt continuous_im.abs continuous_const))
  exact hc.isOpen_inter_preimage ho hg

lemma region_bounded (hb : LeftBounded Ω) (he : Escapes Ω ψ) : Bornology.IsBounded (region Ω ψ T) := by
  obtain ⟨R, hR⟩ := he T
  exact (hb R).subset fun z hz => ⟨hz.1, lt_of_not_ge fun h => hz.2.2.1.not_ge (hR z hz.1 h)⟩

lemma region_closure (hc : ContinuousOn ψ (closure Ω)) :
    closure (region Ω ψ T) ⊆ closedRegion Ω ψ T := by
  have hg : IsClosed {z : ℂ | 0 ≤ z.re ∧ z.re ≤ T ∧ |z.im| ≤ Real.pi / 2} :=
    (isClosed_le continuous_const continuous_re).inter
      ((isClosed_le continuous_re continuous_const).inter (isClosed_le continuous_im.abs continuous_const))
  refine closure_minimal ?_ (hc.preimage_isClosed_of_isClosed isClosed_closure hg)
  exact fun z hz => ⟨subset_closure hz.1, hz.2.1.le, hz.2.2.1.le, hz.2.2.2.le⟩

lemma region_frontier (ho : IsOpen Ω) (hc : ContinuousOn ψ (closure Ω))
    {z : ℂ} (hz : z ∈ frontier (region Ω ψ T)) :
    (ψ z).re = 0 ∨ |(ψ z).im| = Real.pi / 2 ∨ (ψ z).re = T ∨ z ∈ frontier Ω := by
  rw [(region_open ho (hc.mono subset_closure)).frontier_eq] at hz
  obtain ⟨h, h₁, h₂, h₃⟩ := region_closure hc hz.1
  rcases h₁.eq_or_lt with he | h₁
  · exact Or.inl he.symm
  rcases h₃.eq_or_lt with he | h₃
  · exact Or.inr (Or.inl he)
  rcases h₂.eq_or_lt with he | h₂
  · exact Or.inr (Or.inr (Or.inl he))
  right; right; right
  rw [ho.frontier_eq]
  exact ⟨h, fun h' => hz.2 ⟨h', h₁, h₂, h₃⟩⟩

lemma direct_mono {L : Level} {z : ℂ} {d d' B B' : ℝ}
    (h : Nonempty (L.Direct z d B)) (hd : d' ≤ d) (hB : B ≤ B') :
    Nonempty (L.Direct z d' B') := by
  obtain ⟨A⟩ := h
  exact ⟨{ A with rate := hd.trans A.rate, uniform := A.uniform.trans (Real.exp_le_exp.mpr hB) }⟩

/-- The three boundary comparisons use respectively the zero charge, the far charge
and the bounded-slope charge at the cutoff. The latter may vary along that line. -/
theorem tube_of_region {L : Level} {z : ℂ} {d C B b w t x y : ℝ}
    (ho : IsOpen Ω) (hw : 0 ≤ w) (hs : ∀ z ∈ Ω, b < z.re ∧ |z.im| < w / 2)
    (hψ : DiffContOnCl ℂ ψ Ω) (he : Escapes Ω ψ)
    (hG : ContDiffOn ℝ 1 L.G Ω) (hc : ContinuousOn L.G (closure Ω))
    (E : Defects Ω L.G) (ht : 0 ≤ t)
    (hcost : ∀ z ∈ region Ω ψ T, ∀ i, z ∈ E.support i → (sinhWeight t ψ z).re ≤ E.cost i z)
    (hzero : ∀ z ∈ closedRegion Ω ψ T, Nonempty (L.Direct z 0 C))
    (hfar : ∀ z ∈ closedRegion Ω ψ T, (ψ z).re = T → Nonempty (L.Direct z (t * Real.exp T) C))
    (hcut : ∀ z ∈ frontier Ω, 0 < (ψ z).re → (ψ z).re < T → |(ψ z).im| < Real.pi / 2 →
      Nonempty (L.Direct z (sinhWeight t ψ z).re C))
    (hz : z ∈ Ω) (hx : 0 < x) (hx' : x ≤ (ψ z).re) (hT : (ψ z).re < T)
    (hy : |(ψ z).im| ≤ y) (hy' : y < Real.pi / 2)
    (hrate : d ≤ t * (Real.sinh x * Real.cos y))
    (hB : Real.exp C + 2 * (correctionConstant * (E.q * E.M) * Real.exp (-b) * (1 + w)) ≤ Real.exp B) :
    Nonempty (L.Tube z d B) := by
  have hb := leftBounded_of_strip fun z hz => ⟨(hs z hz).1.le, (hs z hz).2.le⟩
  have hsub : region Ω ψ T ⊆ Ω := fun _ hh => hh.1
  refine ⟨⟨region Ω ψ T, region_bounded hb he, region_open ho hψ.differentiableOn.continuousOn,
    subset_closure ⟨hz, hx.trans_le hx', hT, hy.trans_lt hy'⟩, b, w, hw, fun _ hv => hs _ hv.1,
    hG.mono hsub, hc.mono (closure_mono hsub), ψ, hψ.mono hsub, t, E.q * E.M,
    mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le, fun u hu => E.weighted hu.1 (hcost u hu),
    C, ?_, ?_, hB⟩⟩
  · intro u hu
    have hv := region_closure hψ.continuousOn (frontier_subset_closure hu)
    by_cases h : (ψ u).re = 0 ∨ |(ψ u).im| = Real.pi / 2
    · rw [sinhWeight_re, sinh_sides _ h, mul_zero]
      exact hzero u hv
    by_cases h' : (ψ u).re = T
    · refine direct_mono (hfar u hv h') ?_ le_rfl
      rw [sinhWeight_re, ← h']
      exact mul_le_mul_of_nonneg_left (sinh_upper hv.2.1) ht
    have hu' := region_frontier ho hψ.continuousOn hu
    exact hcut u (by tauto) (lt_of_le_of_ne hv.2.1 (Ne.symm fun hh => h (.inl hh)))
      (lt_of_le_of_ne hv.2.2.1 h') (lt_of_le_of_ne hv.2.2.2 fun hh => h (.inr hh))
  · rw [sinhWeight_re]
    exact hrate.trans (mul_le_mul_of_nonneg_left (sinh_lower hx hx' hy hy').2 ht)

end Hilbert16.CauchyGreen
end
end -- module Hilbert16.CauchyGreen.Region

section -- module Hilbert16.Continuation.Differential



/-!
# Derivatives through independent graph coordinates (§§3.18, 7.9, 13.34)

If the differential of a graph parametrization is a polynomial
in jets at independent arguments, each fixed higher derivative
has such a polynomial too. Equality is required only on the graph.
-/

noncomputable section
open Filter Function Set Topology
namespace Hilbert16

variable {P X Y Z A B C : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C]
variable {h : X → Y} {π : Z →L[ℝ] X}

theorem JetPoly.clmProd {f : Z → B →L[ℝ] C} {g : Z → B →L[ℝ] A}
    (hf : JetPoly h π f) (hg : JetPoly h π g) : JetPoly h π (fun x => (f x).prod (g x)) := by
  let i := ContinuousLinearMap.inl ℝ C A
  let j := ContinuousLinearMap.inr ℝ C A
  have he : (fun x => (f x).prod (g x)) = fun x => i.comp (f x) + j.comp (g x) := by
    funext x
    ext u <;> simp [i,j]
  rw [he]
  exact ((JetPoly.const i).clmComp hf).add ((JetPoly.const j).clmComp hg)

/-- Differential of a parametrized graph on an open parameter set. -/
public structure DifferentialLift (U : Set P) (φ : P → Z) (π : Z →L[ℝ] X) (h : X → Y)
    (W : Set X) : Prop where
  openSet : IsOpen U
  maps : ∀ p ∈ U, π (φ p) ∈ W
  analytic : AnalyticOnNhd ℝ h W
  derivative : ∃ d : Z → P →L[ℝ] Z, JetPoly h π d ∧ ∀ p ∈ U, HasFDerivAt φ (d (φ p)) p

namespace DifferentialLift
variable {U : Set P} {W : Set X} {φ : P → Z} (L : DifferentialLift U φ π h W)
  {f : P → A} {F : Z → A}

include L in
theorem jet (hF : JetPoly h π F) (he : ∀ p ∈ U, F (φ p) = f p)
    {g : P → B} (hg : Jet f g) :
    ∃ G : Z → B, JetPoly h π G ∧ ∀ p ∈ U, G (φ p) = g p := by
  obtain ⟨d,hd,hd'⟩ := L.derivative
  induction hg with
  | base => exact ⟨F,hF,he⟩
  | @next T _ _ _ j hj ih =>
    obtain ⟨G,hG,he⟩ := ih
    obtain ⟨D,hD,hD'⟩ := hG.derivative L.analytic
    refine ⟨_,hD.clmComp hd,fun p hp => ?_⟩
    have h := (hD' _ (L.maps _ hp)).comp p (hd' _ hp)
    have he' : j =ᶠ[𝓝 p] G ∘ φ := (L.openSet.eventually_mem hp).mono fun x hx => (he _ hx).symm
    exact (h.congr_of_eventuallyEq he').fderiv.symm

include L in
/-- Extra independent coordinates (including free graph multipliers)
remain free after releasing the arguments. -/
theorem release (hF : JetPoly h π F) (he : ∀ p ∈ U, F (φ p) = f p)
    {q : C →L[ℝ] P} {g : C → B} (hg : JetPoly f q g) :
    ∃ G : C × Z → B, JetPoly h (π.comp (ContinuousLinearMap.snd ℝ C Z)) G ∧
      ∀ x, q x ∈ U → G (x,φ (q x)) = g x := by
  induction hg with
  | leaf hj =>
    obtain ⟨R,hR,hR'⟩ := L.jet hF he hj
    exact ⟨_,hR.pull _, fun x hx => hR' _ hx⟩
  | const a => exact ⟨_,.const a,fun _ _ => rfl⟩
  | var => exact ⟨_,JetPoly.linear (ContinuousLinearMap.fst ℝ C Z) .var,fun _ _ => rfl⟩
  | add _ _ ih ih' =>
    obtain ⟨R,hR,hR'⟩ := ih
    obtain ⟨S,hS,hS'⟩ := ih'
    exact ⟨_,hR.add hS,fun x hx => congrArg₂ (· + ·) (hR' x hx) (hS' x hx)⟩
  | linear u _ ih =>
    obtain ⟨R,hR,hR'⟩ := ih
    exact ⟨_,hR.linear u,fun x hx => congrArg u (hR' x hx)⟩
  | bilin u _ _ ih ih' =>
    obtain ⟨R,hR,hR'⟩ := ih
    obtain ⟨S,hS,hS'⟩ := ih'
    exact ⟨_,hR.bilin u hS,fun x hx => congrArg₂ (fun a b => u a b) (hR' x hx) (hS' x hx)⟩

end DifferentialLift
end Hilbert16
end
end -- module Hilbert16.Continuation.Differential

namespace H16_SM
open scoped Classical Topology
public def m2 : Prop := type_of% @Hilbert16.DifferentialLift.release
end H16_SM

section
namespace OMA.R_wp_hilbert_s_sixteenth_problem_R2_H2_R1
def H1 : Prop := H16_SM.m2
def H2 : Prop := H16_SM.m1 → H16_SM.m2 → ∀ n : ℕ, ∃ H : ℕ, ∀ P Q : MvPolynomial (Fin 2) ℝ, P.totalDegree ≤ n → Q.totalDegree ≤ n → {C | OMA.S_wp_hilbert_s_sixteenth_problem.IsLimitCycle P Q C}.encard ≤ H
theorem main : H1 → H2 → OMA.R_wp_hilbert_s_sixteenth_problem_R2.H2 :=
  fun hk h a1 => h a1 hk
end OMA.R_wp_hilbert_s_sixteenth_problem_R2_H2_R1
end
