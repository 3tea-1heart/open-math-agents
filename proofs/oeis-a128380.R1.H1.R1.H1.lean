import OMAReductions.R_oeis_a128380_R1_H1_R1
import Mathlib

open UpperHalfPlane ModularForm ModularFormClass MatrixGroups EisensteinSeries
open Filter Finset
open OMA.S_oeis_a128380
open scoped Topology

noncomputable section
namespace TauExpansion

/-- The finite Euler product indexed from zero, with its initial factor of X. -/
private def eulerPoly (s : Finset ℕ) : Polynomial ℂ :=
  Polynomial.X * (∏ i ∈ s, (1 - Polynomial.X ^ (i+1))) ^ 24

/-- Once all the first n factors occur, no further factors affect coefficient n. -/
private lemma stable (n : ℕ) (s : Finset ℕ) (hs : range n ⊆ s) :
    (eulerPoly s).coeff n = (eulerPoly (range n)).coeff n := by
  suffices ∀ t : Finset ℕ, (eulerPoly (range n ∪ t)).coeff n =
      (eulerPoly (range n)).coeff n by
    simpa only [union_eq_right.mpr hs] using this s
  intro t
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t _ ih =>
    rw [union_insert]
    by_cases hi : i ∈ range n ∪ t
    · rwa [insert_eq_of_mem hi]
    have hi' : n < i + 1 := by
      simp only [mem_union, mem_range, not_or] at hi
      omega
    rw [← ih, ← sub_eq_zero, ← Polynomial.coeff_sub]
    apply Polynomial.X_pow_dvd_iff.mp _ n hi'
    have hv : (Polynomial.X : Polynomial ℂ) ^ (i+1) ∣
        (1 - Polynomial.X ^ (i+1)) ^ 24 - 1 := by
      apply dvd_trans _ (sub_one_dvd_pow_sub_one _ 24)
      simp
    unfold eulerPoly
    rw [prod_insert hi, mul_pow, mul_comm ((1 - Polynomial.X ^ (i+1) : Polynomial ℂ) ^ 24),
      ← mul_assoc, ← mul_sub_one]
    exact dvd_mul_of_dvd_right hv _

/-- Change the indexing of the Euler product and map the integer coefficients to ℂ. -/
private lemma range_coeff (n : ℕ) : (eulerPoly (range n)).coeff n = (tau n : ℂ) := by
  have hprod : (∏ i ∈ range n, (1 - PowerSeries.X ^ (i+1) : PowerSeries ℂ) ^ 24) =
      ∏ i ∈ Icc 1 n, (1 - PowerSeries.X ^ i : PowerSeries ℂ) ^ 24 := by
    apply prod_bij (fun i _ => i+1)
    · simp only [mem_range, mem_Icc]; omega
    · intro i _ j _ h; omega
    · intro j hj
      simp only [mem_Icc] at hj
      exact ⟨j-1, mem_range.mpr (by omega), by omega⟩
    · intros; rfl
  rw [← Polynomial.coeff_coe, ← Polynomial.coeToPowerSeries.ringHom_apply]
  change _ = Int.castRingHom ℂ (tau n)
  unfold tau eulerPoly
  rw [← PowerSeries.coeff_map]
  simp only [map_mul, map_prod, map_pow, map_sub, map_one,
    Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X, PowerSeries.map_X,
    ← prod_pow, hprod]

/-- Local uniform convergence inside the disc allows differentiation of every order. -/
private lemma euler_limit :
    TendstoLocallyUniformlyOn (fun s q => (eulerPoly s).eval q)
      (cuspFunction 1 discriminant) atTop (Metric.ball (0 : ℂ) 1) := by
  let u (s : Finset ℕ) (q : ℂ) := ∏ i ∈ s, (1 - q^(i+1))
  let v (q : ℂ) := ∏' i : ℕ, (1 - q^(i+1))
  have huv : TendstoLocallyUniformlyOn u v atTop (Metric.ball (0 : ℂ) 1) :=
    multipliableLocallyUniformlyOn_one_sub_pow.hasProdLocallyUniformlyOn
  have hv : ContinuousOn v (Metric.ball (0 : ℂ) 1) :=
    differentiableOn_tprod_one_sub_pow.continuousOn
  have hp (k : ℕ) : TendstoLocallyUniformlyOn (fun s q => q * u s q ^ k)
      (fun q => q * v q ^ k) atTop (Metric.ball (0 : ℂ) 1) := by
    induction k with
    | zero =>
      simp only [pow_zero, mul_one]
      intro U hU x hx
      exact ⟨Set.univ, univ_mem, .of_forall fun _ _ _ => refl_mem_uniformity hU⟩
    | succ k ih =>
      simpa only [pow_succ, mul_assoc] using
        ih.fun_mul₀ huv (continuousOn_id.mul (hv.pow k)) hv
  refine ((hp 24).congr ?_).congr_right ?_
  · intro s q _
    simp [eulerPoly, Polynomial.eval_prod, u]
  · intro q hq
    rw [discriminant_cuspFunction_eqOn hq]
    simp only [v, (multipliable_one_sub_pow (q := q) (by simpa using hq)).tprod_pow]

private lemma derivative_limit (n : ℕ) :
    TendstoLocallyUniformlyOn
      (fun s q => (Polynomial.derivative^[n] (eulerPoly s)).eval q)
      (iteratedDeriv n (cuspFunction 1 discriminant)) atTop (Metric.ball (0 : ℂ) 1) := by
  induction n with
  | zero => simpa using euler_limit
  | succ n ih =>
    rw [iteratedDeriv_succ]
    refine (ih.deriv (.of_forall fun s => (Polynomial.differentiable _).differentiableOn)
      Metric.isOpen_ball).congr ?_
    intro s q _
    simp only [Function.comp_apply, Polynomial.deriv, Function.iterate_succ_apply']

/-- The finite product definition in the problem indeed gives the coefficients of Δ. -/
private lemma tau_coeff (n : ℕ) : (qExpansion 1 discriminant).coeff n = (tau n : ℂ) := by
  have ht := (derivative_limit n).tendsto_at (Metric.mem_ball_self one_pos)
  have h : iteratedDeriv n (cuspFunction 1 discriminant) 0 = (n.factorial : ℂ) * tau n := by
    refine tendsto_nhds_unique ht (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop (range n)] with s hs
    simp only [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative,
      zero_add, Nat.descFactorial_self, nsmul_eq_mul, stable n s hs, range_coeff]
  rw [qExpansion_coeff, h, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

open UpperHalfPlane hiding I
open Derivative Real Complex
open scoped Manifold ModularForm
open Function (Periodic)

/-- A holomorphic q-coordinate on the unit disc. -/
private def Regular (f : ℍ → ℂ) : Prop :=
  DifferentiableOn ℂ (cuspFunction 1 f) (Metric.ball 0 1) ∧
    ∀ z : ℍ, cuspFunction 1 f (Periodic.qParam 1 z) = f z

private lemma regular_of_periodic {f : ℍ → ℂ} (hp : Periodic (f ∘ ofComplex) (↑(1 : ℝ)))
    (hd : MDiff f) (hb : IsBoundedAtImInfty f) : Regular f :=
  ⟨differentiableOn_cuspFunction_ball one_pos hp hd hb,
    fun z => UpperHalfPlane.eq_cuspFunction z one_ne_zero hp⟩

private lemma regular_E2 : Regular E2 := by
  refine regular_of_periodic ?_ E2_mdifferentiable isBoundedAtImInfty_E2
  intro w
  by_cases hw : 0 < w.im
  · have hw' : 0 < (w + ↑(1 : ℝ)).im := by simpa using hw
    simp only [Function.comp_apply, ofComplex_apply_of_im_pos hw, ofComplex_apply_of_im_pos hw']
    rw [E2_eq_tsum_cexp, E2_eq_tsum_cexp]
    simp [mul_add, Complex.exp_add, Complex.exp_two_pi_mul_I]
  · have hw' : (w + ↑(1 : ℝ)).im ≤ 0 := by simpa using le_of_not_gt hw
    simp only [Function.comp_apply, ofComplex_apply_of_im_nonpos hw',
      ofComplex_apply_of_im_nonpos (le_of_not_gt hw)]

private lemma regular_MF {k : ℤ} (f : ModularForm 𝒮ℒ k) : Regular f :=
  regular_of_periodic (SlashInvariantFormClass.periodic_comp_ofComplex f one_mem_strictPeriods_SL)
    f.holo' (ModularFormClass.bdd_at_infty f)

variable {f : ℍ → ℂ}

private lemma Regular.analytic (h : Regular f) : AnalyticAt ℂ (cuspFunction 1 f) 0 :=
  h.1.analyticAt (Metric.ball_mem_nhds _ one_pos)

private lemma Regular.limit (h : Regular f) :
    Tendsto f atImInfty (𝓝 ((qExpansion 1 f).coeff 0)) := by
  have ht := h.analytic.continuousAt.tendsto.comp (qParam_tendsto_atImInfty one_pos)
  simpa only [Function.comp_def, h.2, qExpansion_coeff, iteratedDeriv_zero, Nat.factorial_zero,
    Nat.cast_one, inv_one, one_mul] using ht

private lemma Regular.chain (h : Regular f) (z : ℍ) :
    D f z = Periodic.qParam 1 z * deriv (cuspFunction 1 f) (Periodic.qParam 1 z) := by
  have hq : HasDerivAt (Periodic.qParam 1) (Periodic.qParam 1 z * (2 * π * Complex.I)) (z : ℂ) := by
    change HasDerivAt (fun w => Periodic.qParam 1 w) _ _
    simpa [Periodic.qParam] using
      ((hasDerivAt_id' (z : ℂ)).const_mul (2 * π * Complex.I)).cexp
  have hb : Periodic.qParam 1 z ∈ Metric.ball (0 : ℂ) 1 :=
    mem_ball_zero_iff.mpr (Periodic.norm_qParam_lt_one one_pos z.im_pos)
  have hc : (f ∘ ofComplex) =ᶠ[𝓝 (z : ℂ)] (cuspFunction 1 f ∘ Periodic.qParam 1) := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
    simpa only [Function.comp_apply, ofComplex_apply_of_im_pos hw] using (h.2 ⟨w, hw⟩).symm
  have hd := (h.1.differentiableAt (Metric.isOpen_ball.mem_nhds hb)).hasDerivAt.comp
    (z : ℂ) hq
  rw [normalizedDerivOfComplex, (hd.congr_of_eventuallyEq hc).deriv]
  field_simp [two_pi_I_ne_zero]

private lemma Regular.zero_D (h : Regular f) : IsZeroAtImInfty (D f) := by
  have hq := qParam_tendsto_atImInfty one_pos
  have ht := hq.mul (h.analytic.deriv.continuousAt.tendsto.comp hq)
  rw [zero_mul] at ht
  exact ht.congr' (.of_forall fun z => (h.chain z).symm)

private lemma Regular.eq_D (h : Regular f) :
    Set.EqOn (cuspFunction 1 (D f)) (fun q => q * deriv (cuspFunction 1 f) q)
      (Metric.ball 0 1) := by
  intro q hq
  by_cases h0 : q = 0
  · simp only [h0, h.zero_D.cuspFunction_apply_zero one_pos, zero_mul]
  have hm := Periodic.im_invQParam_pos_of_norm_lt_one one_pos
    (mem_ball_zero_iff.mp hq) h0
  simp only [cuspFunction, Periodic.cuspFunction_eq_of_nonzero 1 _ h0, Function.comp_apply,
    ofComplex_apply_of_im_pos hm]
  simpa only [cuspFunction, Periodic.qParam_right_inv one_ne_zero h0] using
      h.chain ⟨Periodic.invQParam 1 q, hm⟩

private lemma Regular.next (h : Regular f) : Regular (D f) := by
  refine ⟨(differentiableOn_id.mul (h.1.deriv Metric.isOpen_ball)).congr h.eq_D, ?_⟩
  intro z
  rw [h.eq_D (mem_ball_zero_iff.mpr (Periodic.norm_qParam_lt_one one_pos z.im_pos)),
    h.chain]

private lemma Regular.coeff_D (h : Regular f) (n : ℕ) :
    (qExpansion 1 (D f)).coeff n = n * (qExpansion 1 f).coeff n := by
  have he : cuspFunction 1 (D f) =ᶠ[𝓝 0] (fun q => q * deriv (cuspFunction 1 f) q) :=
    h.eq_D.eventuallyEq_of_mem (Metric.ball_mem_nhds _ one_pos)
  rw [qExpansion_coeff, qExpansion_coeff, he.iteratedDeriv_eq n,
    iteratedDeriv_fun_mul (f := fun x : ℂ => x) contDiffAt_id h.analytic.deriv.contDiffAt]
  rw [sum_eq_single 1]
  · cases n with
    | zero => simp
    | succ n =>
      simp only [iteratedDeriv_fun_id_zero, ↓reduceIte, Nat.choose_one_right,
        Nat.add_sub_cancel, ← iteratedDeriv_succ', mul_one]
      ring
  · intro i _ hi
    simp [iteratedDeriv_fun_id_zero, hi]
  · intro h1
    simp only [mem_range] at h1
    obtain rfl : n = 0 := by omega
    simp

private lemma E2_coeff (n : ℕ) : (qExpansion 1 E2).coeff n =
    if n = 0 then 1 else -24 * (ArithmeticFunction.sigma 1 n : ℂ) := by
  let : FunLike (ℍ → ℂ) ℍ ℂ := ⟨id, Function.injective_id⟩
  refine (UpperHalfPlane.qExpansion_coeff_unique (h := 1) (F := ℍ → ℂ) E2
    (c := fun m => if m = 0 then 1 else -24 * (ArithmeticFunction.sigma 1 m : ℂ))
    one_pos regular_E2.analytic ?_ n).symm
  intro z
  simpa only [Periodic.qParam, ofReal_one, div_one] using! hasSum_qExpansion_E2 (z := z)

/-- In weight below twelve, a holomorphic cusp form must be zero. -/
private lemma low_weight {k : ℤ} {g : ℍ → ℂ} (hk : k < 12)
    (hs : ∀ γ : SL(2, ℤ), g ∣[k] γ = g) (hd : MDiff g)
    (hl : Tendsto g atImInfty (𝓝 0)) : g = 0 := by
  let C : CuspForm 𝒮ℒ k :=
    { toFun := g
      slash_action_eq' := by rintro _ ⟨γ, rfl⟩; exact hs γ
      holo' := hd
      zero_at_cusps' := by
        intro c hc
        apply (OnePoint.isZeroAt_iff_forall_SL2Z hc).mpr
        intro γ _
        rw [hs γ]
        exact hl }
  have h := ModularForm.discriminant_mul_discriminantEquiv C
  rw [ModularFormClass.levelOne_neg_weight_eq_zero (by omega : k - 12 < 0),
    mul_zero] at h
  exact h.symm

private lemma slash_sub (k : ℤ) (γ : SL(2, ℤ)) (u v : ℍ → ℂ) :
    (u - v) ∣[k] γ = u ∣[k] γ - v ∣[k] γ := by
  ext z
  simp only [SL_slash_apply, Pi.sub_apply, sub_mul]

private lemma E2_limit : Tendsto E2 atImInfty (𝓝 1) := by
  simpa only [E2_coeff, ↓reduceIte] using regular_E2.limit

private lemma E4_limit : Tendsto E₄ atImInfty (𝓝 1) := by
  simpa only [E_qExpansion_coeff_zero _ ⟨2,rfl⟩] using (regular_MF E₄).limit

private lemma E6_limit : Tendsto E₆ atImInfty (𝓝 1) := by
  simpa only [E_qExpansion_coeff_zero _ ⟨3,rfl⟩] using (regular_MF E₆).limit

/-- Determine a Serre derivative by cancelling its constant term. -/
private lemma ramanujan {k : ℤ} (hk : k < 12) (κ a : ℂ) (ha : a = κ * 12⁻¹)
    (u v : ℍ → ℂ) (hu : Regular u) (du : MDiff u) (dv : MDiff v)
    (lu : Tendsto u atImInfty (𝓝 1)) (lv : Tendsto v atImInfty (𝓝 1))
    (su : ∀ γ : SL(2, ℤ), serreDerivative κ u ∣[k] γ = serreDerivative κ u)
    (sv : ∀ γ : SL(2, ℤ), v ∣[k] γ = v) :
    D u = a • (E2 * u - v) := by
  have h : serreDerivative κ u - (-a) • v = 0 := by
    refine low_weight hk ?_ ((serreDerivative_mdifferentiable κ du).sub (dv.const_smul _)) ?_
    · intro γ
      rw [slash_sub, su, SL_smul_slash, sv]
    · have h0 : Tendsto (D u) atImInfty (𝓝 0) := hu.zero_D
      simpa only [ha, mul_one, zero_sub, sub_self] using!
        (h0.sub ((E2_limit.const_mul (κ * 12⁻¹)).mul lu)).sub (lv.const_mul (-a))
  ext z
  have ht := congrFun h z
  simp only [serreDerivative_apply, Pi.sub_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul,
    Pi.zero_apply, ha] at ht ⊢
  linear_combination ht

private lemma D4 : D E₄ = (3⁻¹ : ℂ) • (E2 * E₄ - E₆) := by
  apply ramanujan (k := 6) (by decide) 4 _ (by norm_num) _ _ (regular_MF E₄)
    E₄.holo' E₆.holo' E4_limit E6_limit
  · intro γ
    exact serreDerivative_slash_invariant (k := 4) E₄.holo' (E₄.slash_action_eq' _ ⟨γ,rfl⟩)
  · exact fun γ => E₆.slash_action_eq' _ ⟨γ,rfl⟩

private lemma D6 : D E₆ = (2⁻¹ : ℂ) • (E2 * E₆ - (E₄ : ℍ → ℂ) * E₄) := by
  apply ramanujan (k := 8) (by decide) 6 _ (by norm_num) _ _ (regular_MF E₆)
    E₆.holo' (E₄.holo'.mul E₄.holo') E6_limit (by simpa using! E4_limit.mul E4_limit)
  · intro γ
    exact serreDerivative_slash_invariant (k := 6) E₆.holo' (E₆.slash_action_eq' _ ⟨γ,rfl⟩)
  · intro γ
    rw [show (8 : ℤ) = 4 + 4 by decide, mul_slash_SL2]
    exact congrArg₂ (· * ·) (E₄.slash_action_eq' _ ⟨γ,rfl⟩) (E₄.slash_action_eq' _ ⟨γ,rfl⟩)

/- The anomaly cancellation below is also the key to Seewoo Lee's proof in the
   newer Mathlib.NumberTheory.ModularForms.RamanujanFormula (Apache 2.0).
   Here we work with the logarithmic derivative c / (cz + d) of the denominator. -/
private def anomaly (γ : SL(2, ℤ)) (z : ℍ) : ℂ := γ 1 0 / denom γ z

private lemma anomaly_holo (γ : SL(2, ℤ)) : MDiff (anomaly γ) :=
  mdifferentiable_const.div (mdifferentiable_denom _) (denom_ne_zero _)

private lemma D_anomaly (γ : SL(2, ℤ)) (z : ℍ) :
    D (anomaly γ) z = -(2 * π * Complex.I)⁻¹ * anomaly γ z ^ 2 := by
  let c : ℂ := γ 1 0
  let d : ℂ := γ 1 1
  have hd : HasDerivAt (fun w : ℂ => c * w + d) c ↑z := by
    simpa only [mul_one] using ((hasDerivAt_id' (z : ℂ)).const_mul c).add_const d
  have hn : c * (z : ℂ) + d ≠ 0 := by
    simpa only [ModularGroup.denom_apply, c, d] using denom_ne_zero γ z
  have he : anomaly γ ∘ ofComplex =ᶠ[𝓝 (z : ℂ)] (fun w => c / (c*w + d)) := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
    simp only [Function.comp_apply, ofComplex_apply_of_im_pos hw, anomaly,
      c, d]
    exact congrArg (fun t : ℂ => c / t) (ModularGroup.denom_apply γ ⟨w, hw⟩)
  have h := ((hasDerivAt_const (z : ℂ) c).div hd hn).congr_of_eventuallyEq he
  rw [normalizedDerivOfComplex, h.deriv, anomaly, ModularGroup.denom_apply]
  rw [div_pow]
  dsimp only [c, d]
  ring

private lemma slash_E2 (γ : SL(2, ℤ)) :
    E2 ∣[(2 : ℤ)] γ = E2 - (-12 * (2 * π * Complex.I)⁻¹ : ℂ) • anomaly γ := by
  have h : 1 / (2 * riemannZeta 2) * (2 * π * Complex.I) =
      -12 * (2 * π * Complex.I)⁻¹ := by
    rw [riemannZeta_two]
    field_simp
    linear_combination 12 * Complex.I_sq
  rw [E2_slash_action, ← h]
  ext z
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, EisensteinSeries.D2, anomaly]
  ring

private lemma anomaly_cancel (γ : SL(2, ℤ)) :
    serreDerivative 1 E2 ∣[(4 : ℤ)] γ = serreDerivative 1 E2 := by
  have h := normalizedDerivOfComplex_SL_slash (k := 2) E2_mdifferentiable (γ := γ)
  rw [slash_E2, normalizedDerivOfComplex_sub _ _ E2_mdifferentiable
    ((anomaly_holo γ).const_smul _), normalizedDerivOfComplex_smul _ _ (anomaly_holo γ)] at h
  have hs : serreDerivative 1 E2 = D E2 - (12⁻¹ : ℂ) • (E2 * E2) := by
    ext z
    simp [serreDerivative_apply, mul_assoc]
  rw [hs, slash_sub, SL_smul_slash, show (4 : ℤ) = 2 + 2 by decide, mul_slash_SL2, slash_E2]
  ext z
  have hz := congrFun h z
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply, D_anomaly,
    Int.cast_ofNat, anomaly] at hz ⊢
  linear_combination -hz

private lemma D2_eq : D E2 = (12⁻¹ : ℂ) • (E2 * E2 - E₄) :=
  ramanujan (k := 4) (by decide) 1 _ (by norm_num) _ _ regular_E2 E2_mdifferentiable
    E₄.holo' E2_limit E4_limit anomaly_cancel (fun γ => E₄.slash_action_eq' _ ⟨γ,rfl⟩)

/-- Differentiate the first-order equations using the product rule. -/
private lemma second {u v w t : ℍ → ℂ} {a : ℂ} (h : D u = a • (v * w - t))
    (hv : MDiff v) (hw : MDiff w) (ht : MDiff t) :
    D (D u) = a • (D v * w + v * D w - D t) := by
  rw [h, normalizedDerivOfComplex_smul _ _ ((hv.mul hw).sub ht),
    normalizedDerivOfComplex_sub _ _ (hv.mul hw) ht, normalizedDerivOfComplex_mul _ _ hv hw]

private lemma third {u v w t : ℍ → ℂ} {a : ℂ} (h : D u = a • (v * w - t))
    (hv : MDiff v) (hw : MDiff w) (ht : MDiff t) :
    D (D (D u)) = a • (D (D v) * w + D v * D w + (D v * D w + v * D (D w)) - D (D t)) := by
  have dv := normalizedDerivOfComplex_mdifferentiable hv
  have dw := normalizedDerivOfComplex_mdifferentiable hw
  have dt := normalizedDerivOfComplex_mdifferentiable ht
  have hp := (dv.mul hw).add (hv.mul dw)
  rw [second h hv hw ht, normalizedDerivOfComplex_smul _ _ (hp.sub dt),
    normalizedDerivOfComplex_sub _ _ hp dt,
    normalizedDerivOfComplex_add _ _ (dv.mul hw) (hv.mul dw),
    normalizedDerivOfComplex_mul _ _ dv hw, normalizedDerivOfComplex_mul _ _ hv dw]

private lemma fourth_E2 :
    D (D (D (D E2))) = (12⁻¹ : ℂ) •
      (D (D (D E2)) * E2 + D (D E2) * D E2 +
       (D (D E2) * D E2 + D E2 * D (D E2)) +
       (D (D E2) * D E2 + D E2 * D (D E2) + (D E2 * D (D E2) + E2 * D (D (D E2)))) -
       D (D (D E₄))) := by
  have e := E2_mdifferentiable
  have p := normalizedDerivOfComplex_mdifferentiable e
  have q := normalizedDerivOfComplex_mdifferentiable p
  have r : MDiff (D (D E₄)) := normalizedDerivOfComplex_mdifferentiable
    (normalizedDerivOfComplex_mdifferentiable E₄.holo')
  have hl := (q.mul e).add (p.mul p)
  have hr := (p.mul p).add (e.mul q)
  have h := congrArg D (third D2_eq e e E₄.holo')
  rw [normalizedDerivOfComplex_smul _ _ ((hl.add hr).sub r),
    normalizedDerivOfComplex_sub _ _ (hl.add hr) r,
    normalizedDerivOfComplex_add _ _ hl hr,
    normalizedDerivOfComplex_add _ _ (q.mul e) (p.mul p),
    normalizedDerivOfComplex_add _ _ (p.mul p) (e.mul q),
    normalizedDerivOfComplex_mul _ _ q e, normalizedDerivOfComplex_mul _ _ p p,
    normalizedDerivOfComplex_mul _ _ e q] at h
  exact h

/-- Niebur's differential expression. Applying Ramanujan's equations eliminates
E₂ and leaves precisely -(E₄³ - E₆²)/72. -/
private lemma niebur :
    D (D (D (D E2))) * E2 - (16 : ℂ) • (D (D (D E2)) * D E2) +
      (18 : ℂ) • (D (D E2) * D (D E2)) = (-24 : ℂ) • discriminant := by
  have e := E2_mdifferentiable
  have x : MDiff (E₄ : ℍ → ℂ) := E₄.holo'
  have y : MDiff (E₆ : ℍ → ℂ) := E₆.holo'
  have h₆ := second D6 e y (x.mul x)
  rw [normalizedDerivOfComplex_mul _ _ x x] at h₆
  rw [fourth_E2, third D2_eq e e x, third D4 e x y, second D2_eq e e x,
    second D4 e x y, h₆, D2_eq, D4, D6]
  ext z
  simp only [Pi.smul_apply, Pi.mul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul,
    discriminant_eq_E₄_cube_sub_E₆_sq]
  ring

private lemma product_analytic {u v : ℍ → ℂ} (hu : Regular u) (hv : Regular v) :
    AnalyticAt ℂ (cuspFunction 1 (u * v)) 0 := by
  rw [UpperHalfPlane.cuspFunction_mul hu.analytic.continuousAt hv.analytic.continuousAt]
  exact hu.analytic.mul hv.analytic

private def term (n m : ℕ) : ℂ :=
  ((m : ℂ)^4 - 16 * (m : ℂ)^3 * (↑(n-m) : ℂ) + 18 * (m : ℂ)^2 * (↑(n-m) : ℂ)^2) *
    (qExpansion 1 E2).coeff m * (qExpansion 1 E2).coeff (n-m)

/-- In the coefficient of degree n, each D on the first (second) factor
contributes m (respectively n-m). -/
private lemma convolution (n : ℕ) :
    (∑ m ∈ range (n+1), term n m) = -24 * (tau n : ℂ) := by
  have h₀ := regular_E2
  have h₁ := h₀.next
  have h₂ := h₁.next
  have h₃ := h₂.next
  have h₄ := h₃.next
  have ha := product_analytic h₄ h₀
  have hb := product_analytic h₃ h₁
  have hc := product_analytic h₂ h₂
  have hd : AnalyticAt ℂ (cuspFunction 1 discriminant) 0 :=
    ModularFormClass.analyticAt_cuspFunction_zero CuspForm.discriminant
      one_pos one_mem_strictPeriods_SL
  have hs : AnalyticAt ℂ (cuspFunction 1 ((16 : ℂ) • (D (D (D E2)) * D E2))) 0 := by
    rw [UpperHalfPlane.cuspFunction_smul hb.continuousAt]
    exact analyticAt_const.smul hb
  have he := congrArg (qExpansion 1) niebur
  rw [UpperHalfPlane.qExpansion_add
      (by rw [UpperHalfPlane.cuspFunction_sub ha.continuousAt hs.continuousAt]
          exact ha.sub hs)
      (by rw [UpperHalfPlane.cuspFunction_smul hc.continuousAt]
          exact analyticAt_const.smul hc),
    UpperHalfPlane.qExpansion_sub ha hs, UpperHalfPlane.qExpansion_smul hb,
    UpperHalfPlane.qExpansion_smul hc, UpperHalfPlane.qExpansion_smul hd,
    UpperHalfPlane.qExpansion_mul h₄.analytic h₀.analytic,
    UpperHalfPlane.qExpansion_mul h₃.analytic h₁.analytic,
    UpperHalfPlane.qExpansion_mul h₂.analytic h₂.analytic] at he
  have h := congrArg (PowerSeries.coeff n) he
  simp only [map_sub, map_add, PowerSeries.coeff_smul, smul_eq_mul, tau_coeff,
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    mul_sum, ← sum_sub_distrib, ← sum_add_distrib] at h
  rw [← h]
  refine sum_congr rfl fun m _ => ?_
  simp only [term, h₃.coeff_D, h₂.coeff_D, h₁.coeff_D, h₀.coeff_D]
  ring

private def s₁ (m : ℕ) : ℤ := ∑ d ∈ m.divisors, (d : ℤ)^1

private def interior (n m : ℕ) : ℤ :=
  (35 * (m : ℤ)^4 - 52 * (m : ℤ)^3 * n + 18 * (m : ℤ)^2 * (n : ℤ)^2) *
    s₁ m * s₁ (n-m)

private lemma E2_pos (n : ℕ) (h : 0 < n) :
    (qExpansion 1 E2).coeff n = -24 * (s₁ n : ℂ) := by
  rw [E2_coeff, if_neg h.ne', ArithmeticFunction.sigma_apply]
  simp [s₁]

private lemma evaluate_term (n m : ℕ) (hm : m ∈ Ico 1 n) :
    term n m = 576 * (interior n m : ℂ) := by
  obtain ⟨h₁, h₂⟩ := mem_Ico.mp hm
  rw [term, E2_pos m h₁, E2_pos (n-m) (Nat.sub_pos_of_lt h₂),
    Nat.cast_sub h₂.le, interior]
  push_cast
  ring

private lemma evaluate_sum (n : ℕ) (hn : 0 < n) :
    tau n = (n : ℤ)^4 * s₁ n - 24 * ∑ m ∈ Ico 1 n, interior n m := by
  have htop : term n n = -24 * (n : ℂ)^4 * (s₁ n : ℂ) := by
    rw [term, E2_pos n hn, Nat.sub_self, E2_coeff]
    simp
    ring
  have hbot : term n 0 = 0 := by simp [term]
  have hsum : (∑ m ∈ Ico 1 n, term n m) =
      576 * ((∑ m ∈ Ico 1 n, interior n m : ℤ) : ℂ) := by
    rw [Int.cast_sum, mul_sum]
    exact sum_congr rfl (evaluate_term n)
  have h := convolution n
  rw [sum_range_succ, range_eq_Ico, sum_eq_sum_Ico_succ_bot hn, hbot, zero_add,
    hsum, htop] at h
  have hz : (tau n : ℂ) =
      (n : ℂ)^4 * (s₁ n : ℂ) - 24 * ((∑ m ∈ Ico 1 n, interior n m : ℤ) : ℂ) := by
    linear_combination h / 24
  exact_mod_cast hz

end TauExpansion
end

theorem OMA.solution : OMA.R_oeis_a128380_R1_H1_R1.H1 := by
  intro n hn
  exact TauExpansion.evaluate_sum n hn
