import OMAStatements.S_mo_249388

namespace OMA.P_mo_249388

open OMA.S_mo_249388 Filter Topology Set MeasureTheory ContinuousLinearMap
open scoped ContDiff

/-- a contact field whose flow shrinks `Φ` quadratically is transverse to the level `Φ = 1` -/
theorem convex {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {α : E → E →L[ℝ] ℝ} {X : E → E}
    {Φ : E → ℝ} (hX : IsContactField α X) (hΦ : ContDiff ℝ ∞ Φ) (γ : E → ℝ → E) (h1 : ∀ p, γ p 1 = p)
    (hγ : ∀ p, HasDerivAt (γ p) (X p) 1) (h : ∀ p s, 0 ≤ s → s ≤ 1 → Φ (γ p s) ≤ s ^ 2 * Φ p) :
    HasSmoothConvexBoundary α {p | Φ p < 1} := by
  have hd (p) (hp : Φ p = 1) : 0 < fderiv ℝ Φ p (X p) := by
    have hg := (hΦ.differentiable (by simp) (γ p 1)).hasFDerivAt.comp_hasDerivAt 1 (hγ p)
    rw [h1] at hg
    have : 0 ≤ fderiv ℝ Φ p (X p) - 2 := by
      refine ge_of_tendsto ((hg.sub (hasDerivAt_pow 2 1)).congr_deriv (by simp)
        |>.tendsto_slope.mono_left (nhdsLT_le_nhdsNE 1)) ?_
      filter_upwards [Ioo_mem_nhdsLT one_pos] with s hs
      have := h p s hs.1.le hs.2.le
      rw [hp, mul_one] at this
      rw [slope_def_field]
      apply div_nonneg_of_nonpos <;> simp [h1, hp] <;> linarith [hs.2]
    linarith
  have hf : frontier {p | Φ p < 1} = {p | Φ p = 1} := by
    refine (frontier_lt_subset_eq hΦ.continuous continuous_const).antisymm fun p (hp : Φ p = 1) => ?_
    rw [(isOpen_lt hΦ.continuous continuous_const).frontier_eq]
    refine ⟨by_contra fun hc => ?_, hp.not_lt⟩
    have : IsLocalMin Φ p := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hc] with q hq
      exact hp.le.trans (le_of_not_gt fun h => hq (subset_closure h))
    simpa [this.fderiv_eq_zero] using hd p hp
  exact ⟨X, Φ, hX, hΦ, rfl, hf, fun p hp => hd p (hf.le hp)⟩

/-- a smooth monotone majorant of a monotone function -/
theorem majorant (m : ℝ → ℝ) (hm : Monotone m) :
    ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ Monotone ρ ∧ ∀ s, m s ≤ ρ s := by
  let φ : ContDiffBump (-1 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hi (x) : Integrable fun t => φ.normed volume t * m (x - t) :=
    φ.hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ) φ.continuous_normed
      hm.locallyIntegrable x
  refine ⟨_, φ.hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ) φ.contDiff_normed
    hm.locallyIntegrable, fun a b h => integral_mono (hi a) (hi b) fun t =>
    mul_le_mul_of_nonneg_left (hm (by linarith)) (φ.nonneg_normed t), fun s => ?_⟩
  have := integral_mono (φ.integrable_normed.mul_const (m s)) (hi s) fun t => ?_
  · rwa [integral_mul_const, φ.integral_normed, one_mul] at this
  rcases lt_or_ge t 0 with ht | ht
  · exact mul_le_mul_of_nonneg_left (hm (by linarith)) (φ.nonneg_normed t)
  have : φ.normed volume t = 0 := Function.notMem_support.1 fun h => by
    rw [φ.support_normed_eq, Real.ball_eq_Ioo] at h
    have := h.2
    simp [φ] at this
    linarith
  simp [this]

noncomputable def φ₁ (p : ℝ × ℝ × ℝ) : ℝ := p.2.1 ^ 2 + p.2.2 ^ 2
noncomputable def φ₂ (p : ℝ × ℝ × ℝ) : ℝ :=
  (p.2.1 - p.1) ^ 2 + (p.2.2 - p.1 ^ 2 / 2) ^ 2 + expNegInvGlue p.1
noncomputable def N (p : ℝ × ℝ × ℝ) : ℝ := p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2
noncomputable def X₀ : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ := prodMap 1 (prodMap 1 2)

theorem zero_mem (p) (h : φ₁ p * φ₂ p = 0) : p ∈ Λ := by
  obtain ⟨x, y, z⟩ := p
  rcases mul_eq_zero.1 h with h | h
  · obtain ⟨rfl, rfl⟩ : y = 0 ∧ z = 0 := by
      simpa using (add_eq_zero_iff_of_nonneg (sq_nonneg y) (sq_nonneg z)).1 h
    exact Or.inl ⟨x, rfl⟩
  · obtain ⟨h1, hg⟩ := (add_eq_zero_iff_of_nonneg (by positivity) (expNegInvGlue.nonneg x)).1 h
    obtain ⟨rfl, rfl⟩ : y = x ∧ z = x ^ 2 / 2 := by
      simpa [sub_eq_zero] using (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h1
    rcases (expNegInvGlue.zero_iff_nonpos.1 hg).lt_or_eq with hx | rfl
    · exact Or.inr ⟨y, hx, rfl⟩
    · exact Or.inl ⟨0, by norm_num⟩

theorem contact₀ : IsContactField α₃ X₀ := by
  refine ⟨X₀.contDiff, fun _ => 2, fun p v => ?_⟩
  have h : HasFDerivAt α₃ _ p :=
    (((fst ℝ ℝ ℝ).comp (snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.smul_const (fst ℝ ℝ (ℝ × ℝ))).const_sub _
  rw [lieForm, h.fderiv, X₀.fderiv]
  simp [X₀, α₃]
  ring

theorem singular (W : Set (ℝ × ℝ × ℝ)) (hW : IsOpen W) (hΛ : Λ ⊆ W) :
    ∃ U : Set (ℝ × ℝ × ℝ), IsOpen U ∧ Λ ⊆ U ∧ U ⊆ W ∧ HasSmoothConvexBoundary α₃ U ∧
        ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ∀ p ∈ U, (s * p.1, s * p.2.1, s ^ 2 * p.2.2) ∈ U := by
  have h1 (p) : 0 ≤ φ₁ p := by unfold φ₁; positivity
  have h2 (p) : 0 ≤ φ₂ p := add_nonneg (by positivity) (expNegInvGlue.nonneg _)
  have hpos : ∀ p ∉ W, 0 < φ₁ p * φ₂ p := fun p hp =>
    (mul_nonneg (h1 p) (h2 p)).lt_of_ne' fun h => hp (hΛ (zero_mem p h))
  have s₁ : ContDiff ℝ ∞ φ₁ := by unfold φ₁; fun_prop
  have s₂ : ContDiff ℝ ∞ φ₂ :=
    (show ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => (p.2.1 - p.1) ^ 2 + (p.2.2 - p.1 ^ 2 / 2) ^ 2 by
      fun_prop).add (expNegInvGlue.contDiff.comp contDiff_fst)
  let S (k : ℝ) := insert 1 ((fun p => (φ₁ p * φ₂ p)⁻¹) '' (Metric.closedBall 0 √k ∩ Wᶜ))
  have hS (k) : BddAbove (S k) :=
    (((isCompact_closedBall _ _).inter_right hW.isClosed_compl).bddAbove_image
      ((s₁.mul s₂).continuous.continuousOn.inv₀ fun p hp => (hpos p hp.2).ne')).insert 1
  obtain ⟨ρ, hρs, hρm, hρ⟩ := majorant (fun k => sSup (S k)) fun a b h =>
    csSup_le_csSup (hS b) (insert_nonempty _ _) <| by unfold S; gcongr
  have hρ0 (k) : 0 ≤ ρ k := zero_le_one.trans ((le_csSup (hS k) (mem_insert _ _)).trans (hρ k))
  let Φ p := φ₁ p * φ₂ p * ρ (N p)
  have hΦs : ContDiff ℝ ∞ Φ := (s₁.mul s₂).mul (hρs.comp (by unfold N; fun_prop))
  have h0 (p) : 0 ≤ Φ p := mul_nonneg (mul_nonneg (h1 p) (h2 p)) (hρ0 _)
  have hstar (p : ℝ × ℝ × ℝ) (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
      Φ (s * p.1, s * p.2.1, s ^ 2 * p.2.2) ≤ s ^ 2 * Φ p := by
    have s2 : s ^ 2 ≤ 1 := pow_le_one₀ hs0 hs1
    have s4 : (s ^ 2) ^ 2 ≤ 1 := pow_le_one₀ (sq_nonneg s) s2
    have a1 : φ₁ (s * p.1, s * p.2.1, s ^ 2 * p.2.2) ≤ s ^ 2 * φ₁ p := by
      simp only [φ₁]
      nlinarith [mul_nonneg (mul_nonneg (sq_nonneg s) (sub_nonneg.2 s2)) (sq_nonneg p.2.2)]
    have a2 : φ₂ (s * p.1, s * p.2.1, s ^ 2 * p.2.2) ≤ φ₂ p := by
      have hg : expNegInvGlue (s * p.1) ≤ expNegInvGlue p.1 := by
        rcases le_total 0 p.1 with hx | hx
        · exact expNegInvGlue.monotone (mul_le_of_le_one_left hx hs1)
        · rw [expNegInvGlue.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hs0 hx)]
          exact expNegInvGlue.nonneg _
      simp only [φ₂]
      nlinarith [mul_nonneg (sub_nonneg.2 s2) (sq_nonneg (p.2.1 - p.1)),
        mul_nonneg (sub_nonneg.2 s4) (sq_nonneg (p.2.2 - p.1 ^ 2 / 2))]
    have a3 : N (s * p.1, s * p.2.1, s ^ 2 * p.2.2) ≤ N p := by
      simp only [N]
      nlinarith [mul_nonneg (sub_nonneg.2 s2) (sq_nonneg p.1),
        mul_nonneg (sub_nonneg.2 s2) (sq_nonneg p.2.1), mul_nonneg (sub_nonneg.2 s4) (sq_nonneg p.2.2)]
    refine (mul_le_mul (mul_le_mul a1 a2 (h2 _) (mul_nonneg (sq_nonneg _) (h1 _))) (hρm a3) (hρ0 _)
      (mul_nonneg (mul_nonneg (sq_nonneg _) (h1 _)) (h2 _))).trans_eq ?_
    simp only [Φ, mul_assoc]
  refine ⟨{p | Φ p < 1}, isOpen_lt hΦs.continuous continuous_const, ?_, fun p hp => ?_,
    convex contact₀ hΦs (fun p s => (s * p.1, s * p.2.1, s ^ 2 * p.2.2)) (fun p => by simp)
      (fun p => ?_) hstar, fun s hs0 hs1 p hp =>
    ((hstar p s hs0 hs1).trans (mul_le_of_le_one_left (h0 p) (pow_le_one₀ hs0 hs1))).trans_lt hp⟩
  · rintro p (⟨t, rfl⟩ | ⟨t, ht, rfl⟩) <;> simp [Φ, φ₁, φ₂, expNegInvGlue.zero_of_nonpos, le_of_lt, *]
  · by_contra hpW
    refine hp.not_ge ((inv_le_iff_one_le_mul₀' (hpos p hpW)).1 ((le_csSup (hS _)
      (mem_insert_of_mem _ ⟨p, ⟨?_, hpW⟩, rfl⟩)).trans (hρ _)))
    simp only [mem_closedBall_zero_iff, norm_prod_le_iff, Real.norm_eq_abs, N]
    refine ⟨?_, ?_, ?_⟩ <;> apply Real.abs_le_sqrt <;>
      nlinarith [sq_nonneg p.1, sq_nonneg p.2.1, sq_nonneg p.2.2]
  · exact (((hasDerivAt_id _).mul_const _).prodMk (((hasDerivAt_id _).mul_const _).prodMk
      ((hasDerivAt_pow _ _).mul_const _))).congr_deriv (by simp [X₀, Prod.map])

variable (n : ℕ)

noncomputable def XJ : Jet n →L[ℝ] Jet n := prodMap 0 1

theorem contactJ : IsContactField (αJ n) (XJ n) := by
  refine ⟨(XJ n).contDiff, fun _ => 1, fun p v => ?_⟩
  have h : HasFDerivAt (αJ n) _ p := (HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) =>
    (((proj i).comp ((fst ℝ _ _).comp (snd ℝ _ _))).hasFDerivAt (x := p)).smul_const
      ((proj i).comp (fst ℝ (Fin n → ℝ) ((Fin n → ℝ) × ℝ)))).const_sub _
  rw [lieForm, h.fderiv, (XJ n).fderiv]
  simp [XJ, αJ]
  ring

theorem smooth (r : ℝ) (hr : 0 < r) : HasSmoothConvexBoundary (αJ n) (tube n r) := by
  have : tube n r = {p | (p.2.2 ^ 2 + ∑ i, p.2.1 i ^ 2) / r < 1} := by
    ext; exact (div_lt_one hr).symm
  rw [this]
  refine convex (contactJ n) ?_ (fun p s => (p.1, s • p.2.1, s * p.2.2)) (fun p => by simp)
    (fun p => ?_) fun p s _ _ => (?_ : _ = _).le
  · fun_prop
  · exact ((hasDerivAt_const _ _).prodMk (((hasDerivAt_id _).smul_const _).prodMk
      ((hasDerivAt_id _).mul_const _))).congr_deriv (by simp [XJ, Prod.map])
  · simp [mul_pow, ← Finset.mul_sum, ← mul_add, mul_div_assoc]

theorem torus (W : Set (Jet n)) (hW : IsOpen W) (h0 : ∀ x, ((x, 0, 0) : Jet n) ∈ W)
    (hper : ∀ (k : Fin n → ℤ) (p : Jet n), p ∈ W → (p.1 + (fun i => (k i : ℝ)), p.2) ∈ W) :
    ∃ r : ℝ, 0 < r ∧ tube n r ⊆ W := by
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_Icc.image (f := fun x : Fin n → ℝ => ((x, 0, 0) : Jet n))
    (s := Icc 0 1) (by fun_prop)).exists_thickening_subset_open hW (image_subset_iff.2 fun x _ => h0 x)
  refine ⟨δ ^ 2, by positivity, fun ⟨x, y, z⟩ h => ?_⟩
  have hp : z ^ 2 + ∑ i, y i ^ 2 < δ ^ 2 := h
  have hz : |z| < δ := abs_lt_of_sq_lt_sq
    (by linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg (y i)]) hδ.le
  have hy : ‖y‖ < δ := (pi_norm_lt_iff hδ).2 fun i => abs_lt_of_sq_lt_sq
    (by linarith [Finset.single_le_sum (fun i _ => sq_nonneg (y i)) (Finset.mem_univ i), sq_nonneg z])
    hδ.le
  have : (Int.fract ∘ x, y, z) ∈ W := hsub (Metric.mem_thickening_iff.2 ⟨(Int.fract ∘ x, 0, 0),
    ⟨_, ⟨fun i => Int.fract_nonneg _, fun i => (Int.fract_lt_one _).le⟩, rfl⟩,
    by simpa [Prod.dist_eq, hδ] using And.intro hy hz⟩)
  convert hper (fun i => ⌊x i⌋) _ this
  exact funext fun i => (Int.fract_add_floor _).symm

end OMA.P_mo_249388

theorem OMA.solution : type_of% @OMA.S_mo_249388.main :=
  ⟨OMA.P_mo_249388.singular, OMA.P_mo_249388.smooth, OMA.P_mo_249388.torus⟩
