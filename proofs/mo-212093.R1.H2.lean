-- Credit: @longvvy
import OMAReductions.R_mo_212093_R1

open Filter Topology Set Complex MeasureTheory Asymptotics in
theorem OMA.solution : OMA.R_mo_212093_R1.H2 :=
  by
  intro hHyp q _ χ hχ s₀ hs₀ hs₁ hzero
  -- abscissa `σ` of the Chebyshev bound, strictly between `1/2` and `Re s₀`
  let σ : ℝ := (1 / 2 + s₀.re) / 2
  have hσ : 1 / 2 < σ := by dsimp [σ]; linarith
  have hσs : σ < s₀.re := by dsimp [σ]; linarith
  have hσ0 : 0 ≤ σ := by linarith
  obtain ⟨C, hC⟩ := hHyp q χ hχ σ hσ
  let δ : ℂ := if q = 1 then 1 else 0
  let f : ℕ → ℂ := (fun n : ℕ => χ n * ArithmeticFunction.vonMangoldt n) - δ • 1
  let g : ℝ → ℂ := fun t => ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, f k
  have hE : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, f k) =O[atTop] fun n : ℕ => (n : ℝ) ^ σ := by
    refine .of_bound C ((eventually_ge_atTop 1).mono fun N hN => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    convert hC N hN using 2
    simp [f, δ, Finset.sum_sub_distrib, ite_apply]
  -- the Abel integral as a Mellin transform, holomorphic on `σ < Re s`
  let F : ℂ → ℂ := fun s => s * mellin g (-s)
  have hF : ∀ s : ℂ, σ < s.re → DifferentiableAt ℂ F s := by
    intro s hs
    have h0 : g =ᶠ[𝓝[>] 0] 0 := by
      filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
      simp [g, Nat.floor_eq_zero.2 ht.2]
    refine differentiableAt_id.mul ((mellin_differentiableAt_of_isBigO_rpow (a := -σ)
      (b := -s.re - 1) ?_ ?_ (by simpa using hs) ((isBigO_zero _ _).congr' h0.symm .rfl)
      (by simp)).comp s differentiable_neg.differentiableAt)
    · have := locallyIntegrableOn_mul_sum_Icc f (m := 1) le_rfl
        (locallyIntegrableOn_const (μ := volume) (1 : ℂ))
      simpa [g] using this.mono_set Ioi_subset_Ici_self
    · simpa using! (hE.comp_tendsto tendsto_nat_floor_atTop).trans
        (isEquivalent_nat_floor.isBigO.rpow hσ0 (eventually_ge_atTop 0))
  have hident : ∀ s : ℂ, 1 < s.re →
      -deriv χ.LFunction s = (F s + δ * riemannZeta s) * χ.LFunction s := by
    intro s hs
    have h1 := DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs
    have h2 := (LSeriesSummable_one_iff.2 hs).smul δ
    have hFs : F s = LSeries f s := by
      rw [LSeries_eq_mul_integral f hσ0 (by linarith) (h1.sub h2) hE,
        ← integral_Ici_eq_integral_Ioi]
      refine congr_arg (s * ·) ((setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
        (Ici_subset_Ioi.2 one_pos) fun t ht => ?_).trans
        (setIntegral_congr_fun measurableSet_Ici fun t _ => ?_))
      · simp at ht
        simp [g, Nat.floor_eq_zero.2 ht.2]
      · rw [neg_add']
        exact mul_comm _ _
    erw [hFs, show LSeries f s = _ from LSeries_sub h1 h2, LSeries_smul,
      LSeries_one_eq_riemannZeta hs, sub_add_cancel,
      DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs,
      DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs,
      DirichletCharacter.LFunction_eq_LSeries χ hs,
      div_mul_cancel₀ _ (DirichletCharacter.LSeries_ne_zero_of_one_lt_re χ hs)]
  -- a convex open set avoiding `1` which contains `s₀` and a point `p` with `Re p = 2`
  obtain ⟨ε, hε, hε0⟩ : ∃ ε : ℝ, ε * ε = 1 ∧ 0 ≤ ε * s₀.im := by
    rcases le_total 0 s₀.im with h | h
    exacts [⟨1, by simp, by simpa⟩, ⟨-1, by simp, by simpa⟩]
  let U : Set ℂ := {s | σ < s.re} ∩ {s | s.re - ε * s.im < 1}
  have hUo : IsOpen U := (isOpen_lt continuous_const continuous_re).inter
    (isOpen_lt (by fun_prop) continuous_const)
  have hUc : IsPreconnected U := ((convex_halfSpace_re_gt σ).inter
    (convex_halfSpace_lt (reLm - ε • imLm).isLinear 1)).isPreconnected
  have hU1 : ∀ s ∈ U, s ≠ 1 := by
    rintro s hs rfl
    simp [U] at hs
  have hs₀U : s₀ ∈ U := ⟨hσs, show s₀.re - ε * s₀.im < 1 by linarith⟩
  let p : ℂ := ⟨2, 2 * ε⟩
  have hp : p ∈ U := ⟨show σ < 2 by linarith, show 2 - ε * (2 * ε) < 1 by linarith⟩
  have hL : AnalyticOnNhd ℂ χ.LFunction U := DifferentiableOn.analyticOnNhd (fun s hs =>
    (DirichletCharacter.differentiableAt_LFunction χ s (.inl (hU1 s hs))).differentiableWithinAt) hUo
  let G : ℂ → ℂ := fun s => F s + δ * riemannZeta s
  have hG : AnalyticOnNhd ℂ G U := DifferentiableOn.analyticOnNhd (fun s hs => ((hF s hs.1).add
    ((differentiableAt_riemannZeta (hU1 s hs)).const_mul δ)).differentiableWithinAt) hUo
  have hev : -deriv χ.LFunction =ᶠ[𝓝 s₀] G * χ.LFunction := by
    refine EqOn.eventuallyEq_of_mem ?_ (hUo.mem_nhds hs₀U)
    refine hL.deriv.neg.eqOn_of_preconnected_of_eventuallyEq (hG.mul hL) hUc hp ?_
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (show (1 : ℝ) < p.re from one_lt_two)] with s hs
    exact hident s hs
  -- compare the vanishing orders of `L'` and `G * L` at `s₀`
  have hLp : χ.LFunction p ≠ 0 :=
    χ.LFunction_ne_zero_of_one_le_re (.inr (hU1 p hp)) (show (1 : ℝ) ≤ 2 from one_le_two)
  have htop : analyticOrderAt χ.LFunction s₀ ≠ ⊤ := hL.analyticOrderAt_ne_top_of_isPreconnected hUc
    hp hs₀U (by simp [(hL p hp).analyticOrderAt_eq_zero.2 hLp])
  have h := (hL s₀ hs₀U).analyticOrderAt_deriv_add_one
  simp only [hzero, sub_zero] at h
  rw [← analyticOrderAt_neg, analyticOrderAt_congr hev, analyticOrderAt_mul (hG s₀ hs₀U) (hL s₀ hs₀U)]
    at h
  exact ((ENat.lt_add_one_iff htop).2 le_rfl).not_ge ((add_le_add le_add_self le_rfl).trans_eq h)
