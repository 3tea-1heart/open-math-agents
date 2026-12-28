import OMAReductions.R_Bloch_blochConstant_upper_bound_R1
import Mathlib

-- Credit: @LordMike
-- Credit: @dreadloop
-- Credit: @xterLeVrai (shortening)

open Set Filter Topology

theorem OMA.solution : OMA.R_Bloch_blochConstant_upper_bound_R1.H3 := by
  intro f S hS hf hinj x hx hd
  have hs := hS.mem_nhds hx
  have nonconst (h : ∀ᶠ z in 𝓝 x, f z = f x) : False := by
    obtain ⟨z, ⟨he, hz⟩, hn⟩ :=
      ((eventually_nhdsWithin_of_eventually_nhds (s := {x}ᶜ) (h.and hs)).and
        self_mem_nhdsWithin).exists
    exact hn (hinj hz hx he)
  have ha : AnalyticAt ℂ (fun z => f z - f x) x :=
    (hf.analyticAt hs).sub analyticAt_const
  by_cases ht : analyticOrderAt (fun z => f z - f x) x = ⊤
  · exact nonconst ((analyticOrderAt_eq_top.1 ht).mono fun _ h => sub_eq_zero.1 h)
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 ht
  have hn2 : 2 ≤ n := by
    have h := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (n := 2) ha).2
      (by intro i hi; interval_cases i <;> simp [iteratedDeriv_one, deriv_sub_const, hd])
    rw [← hn] at h
    exact_mod_cast h
  obtain ⟨F, hF, hne, he⟩ := (ha.analyticOrderAt_eq_natCast (n := n)).1 hn.symm
  -- Only the normalized factor needs an analytic root.
  let φ := fun z => (z - x) * (F z / F x) ^ ((n : ℂ)⁻¹)
  have hφ : AnalyticAt ℂ φ x := (analyticAt_id.sub analyticAt_const).mul
    (hF.div_const.cpow analyticAt_const (by simp [hne]))
  have h0 : φ x = 0 := by simp [φ]
  have hid : ∀ᶠ z in 𝓝 x, f z - f x = φ z ^ n * F x := by
    filter_upwards [he] with z hz
    simpa only [φ, mul_pow, Complex.cpow_nat_inv_pow _ (show n ≠ 0 by omega), mul_assoc,
      div_mul_cancel₀ _ hne, smul_eq_mul] using hz
  rcases hφ.eventually_constant_or_nhds_le_map_nhds_aux with hc | ho
  · apply nonconst
    filter_upwards [hc, hid] with z hz he
    exact sub_eq_zero.mp (by simpa [hz, h0, show n ≠ 0 by omega] using he)
  -- Every small w and its rotation lift into the same neighborhood.
  rw [h0] at ho
  have lift : ∀ᶠ w in 𝓝 (0 : ℂ), ∃ z ∈ S, φ z = w ∧ f z - f x = w ^ n * F x := by
    apply Eventually.filter_mono ho
    rw [eventually_map]
    filter_upwards [hs, hid] with z hz he using ⟨z, hz, rfl, he⟩
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ n :=
    ⟨_, Complex.isPrimitiveRoot_exp n (by omega)⟩
  have ht : Tendsto (fun w : ℂ => ζ * w) (𝓝 0) (𝓝 0) := by
    have h : Continuous (fun w : ℂ => ζ * w) := by fun_prop
    simpa only [mul_zero] using h.tendsto 0
  obtain ⟨w, ⟨⟨a, ha, ea, fa⟩, b, hb, eb, fb⟩, hw⟩ :=
    ((eventually_nhdsWithin_of_eventually_nhds (s := {(0 : ℂ)}ᶜ)
      (lift.and (ht.eventually lift))).and self_mem_nhdsWithin).exists
  rw [mul_pow, hζ.pow_eq_one, one_mul] at fb
  rw [hinj ha hb (sub_left_inj.mp (fa.trans fb.symm)), eb] at ea
  exact hζ.ne_one (by omega) (mul_right_cancel₀ (show w ≠ 0 from hw) (by rwa [one_mul]))
