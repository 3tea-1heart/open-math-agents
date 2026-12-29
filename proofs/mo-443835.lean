import OMAStatements.S_mo_443835
open OMA.S_mo_443835
namespace OMAAux_S_mo_443835
open Filter Topology
theorem main_aux :
    ∀ (n : ℕ) [NeZero n] (Ω : Set (Fin n → ℝ)) (u : (Fin n → ℝ) → ℝ),
    IsOpen Ω → Bornology.IsBounded Ω → ContinuousOn u (closure Ω) →
    (∀ x ∈ Ω, x ≠ 0 → ∀ i, DifferentiableAt ℝ (coordLine u x i) (x i) ∧
      DifferentiableAt ℝ (coordLine (flux u i) x i) (x i)) →
    (∀ x ∈ Ω, x ≠ 0 → -(∑ i, deriv (coordLine (flux u i) x i) (x i)) / weight x ≤ 0) →
    (∀ x ∈ frontier Ω, u x = 0) → ∀ x ∈ Ω, u x ≤ 0  := by
  intro n _ Ω u hΩ hbd hcont hdiff hineq hbdry
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have wpos : ∀ x : Fin n → ℝ, x ≠ 0 → 0 < weight x := by
    intro x hx
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    refine Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i, Finset.mem_univ _, ?_⟩
    exact lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hi))
  have wcont : Continuous (fun x : Fin n → ℝ => weight x) := by
    unfold weight; fun_prop
  have main : ∀ x0 ∈ Ω, x0 ≠ 0 → u x0 ≤ 0 := by
    intro x0 hx0 hx00
    by_contra hpos
    rw [not_le] at hpos
    set β : ℝ := 1/2 with hβ
    set ψ : (Fin n → ℝ) → ℝ := fun x => (weight x) ^ (-(β/2)) with hψ
    have ψpos : ∀ x, x ≠ 0 → 0 < ψ x := fun x hx => Real.rpow_pos_of_pos (wpos x hx) _
    set η : ℝ := u x0 / (2 * ψ x0) with hη
    have ηpos : 0 < η := div_pos hpos (mul_pos two_pos (ψpos x0 hx00))
    set v : (Fin n → ℝ) → ℝ := fun x => u x - η * ψ x with hv
    have hv0 : v x0 = u x0 / 2 := by
      have := (ψpos x0 hx00).ne'
      simp only [hv, hη]
      field_simp
      ring
    have hv0pos : 0 < v x0 := by rw [hv0]; linarith
    have hcpt : IsCompact (closure Ω) := hbd.isCompact_closure
    obtain ⟨M, hM⟩ := hcpt.exists_bound_of_continuousOn hcont
    have hMpos : 0 < M := by
      have := hM x0 (subset_closure hx0)
      rw [Real.norm_eq_abs, abs_of_pos hpos] at this
      linarith
    set δ : ℝ := (M / η) ^ (-(4:ℝ)) with hδ
    have δpos : 0 < δ := Real.rpow_pos_of_pos (div_pos hMpos ηpos) _
    have small : ∀ x ∈ closure Ω, x ≠ 0 → weight x < δ → v x < 0 := by
      intro x hx hx' hw
      have h1 : δ ^ (-(β/2)) < ψ x :=
        Real.rpow_lt_rpow_of_neg (wpos x hx') hw (by rw [hβ]; norm_num)
      have h2 : δ ^ (-(β/2)) = M / η := by
        rw [hδ, ← Real.rpow_mul (div_pos hMpos ηpos).le]
        have : (-(4:ℝ)) * (-(β/2)) = 1 := by rw [hβ]; norm_num
        rw [this, Real.rpow_one]
      rw [h2, div_lt_iff₀ ηpos] at h1
      have h3 := hM x hx
      rw [Real.norm_eq_abs] at h3
      have h4 := le_abs_self (u x)
      simp only [hv]
      linarith [mul_comm η (ψ x)]
    set K : Set (Fin n → ℝ) := closure Ω ∩ {x | δ ≤ weight x} with hK
    have hKc : IsCompact K := hcpt.inter_right (isClosed_le continuous_const wcont)
    have hKne : ∀ x ∈ K, x ≠ 0 := by
      intro x hx h
      have h1 : δ ≤ weight x := hx.2
      rw [h] at h1
      have : weight (0 : Fin n → ℝ) = 0 := by simp [weight]
      rw [this] at h1
      linarith
    have hvc : ContinuousOn v K := by
      refine (hcont.mono Set.inter_subset_left).sub (continuousOn_const.mul ?_)
      refine ContinuousOn.rpow_const wcont.continuousOn fun x hx => Or.inl ?_
      exact (wpos x (hKne x hx)).ne'
    have hx0K : x0 ∈ K := by
      refine ⟨subset_closure hx0, ?_⟩
      show δ ≤ weight x0
      by_contra h
      exact absurd (small x0 (subset_closure hx0) hx00 (not_le.mp h)) (not_lt.mpr hv0pos.le)
    obtain ⟨z, hzK, hzmax⟩ := hKc.exists_isMaxOn ⟨x0, hx0K⟩ hvc
    have hz0 : z ≠ 0 := hKne z hzK
    have hvz : 0 < v z := lt_of_lt_of_le hv0pos (hzmax hx0K)
    have hglob : ∀ x ∈ closure Ω, x ≠ 0 → v x ≤ v z := by
      intro x hx hx'
      by_cases h : δ ≤ weight x
      · exact hzmax ⟨hx, h⟩
      · exact ((small x hx hx' (not_le.mp h)).trans hvz).le
    have hzΩ : z ∈ Ω := by
      by_contra h
      have hfr : z ∈ frontier Ω := by
        rw [hΩ.frontier_eq]
        exact ⟨hzK.1, h⟩
      have h1 := hbdry z hfr
      have h2 := mul_pos ηpos (ψpos z hz0)
      simp only [hv, h1] at hvz
      linarith
    have hD : ∀ i, deriv (coordLine (flux u i) z i) (z i) ≤
        -(η * β * ((weight z) ^ (-(β/2)) - β * (z i)^2 * (weight z) ^ (-(β/2) - 1))) := by
      intro i
      set c : ℝ → (Fin n → ℝ) := fun t => Function.update z i t with hc
      have hcc : Continuous c := continuous_const.update i continuous_id
      have hcz : c (z i) = z := Function.update_eq_self _ _
      have hW : ∀ t, HasDerivAt (fun s => weight (c s)) (2 * t) t := by
        intro t
        have e : (fun s => weight (c s)) = fun s => s^2 + ∑ j ∈ Finset.univ.erase i, (z j)^2 := by
          funext s
          unfold weight
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          congr 1
          · simp [hc]
          · refine Finset.sum_congr rfl fun j hj => ?_
            simp [hc, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        rw [e]
        simpa using (hasDerivAt_pow 2 t).add_const (∑ j ∈ Finset.univ.erase i, (z j)^2)
      have hnear : ∀ᶠ t in 𝓝 (z i), c t ∈ Ω ∧ c t ≠ 0 := by
        have h1 : Ω ∩ {x | x ≠ 0} ∈ 𝓝 (c (z i)) := by
          rw [hcz]
          exact (hΩ.inter isOpen_ne).mem_nhds ⟨hzΩ, hz0⟩
        exact hcc.continuousAt.preimage_mem_nhds h1
      have hψd : ∀ t, c t ≠ 0 → HasDerivAt (fun s => ψ (c s))
          ((2 * t) * (-(β/2)) * (weight (c t)) ^ (-(β/2) - 1)) t := by
        intro t ht
        exact (hW t).rpow_const (Or.inl (wpos _ ht).ne')
      have hcoord : ∀ t, coordLine u (c t) i = coordLine u z i := by
        intro t
        funext s
        simp [coordLine, hc]
      have hud : ∀ t, c t ∈ Ω → c t ≠ 0 → DifferentiableAt ℝ (coordLine u z i) t := by
        intro t ht ht'
        have := (hdiff (c t) ht ht' i).1
        rw [hcoord] at this
        simpa [hc] using this
      set g : ℝ → ℝ := fun t => coordLine (flux u i) z i t
        + η * β * (t * (weight (c t)) ^ (-(β/2))) with hg
      have hflux : ∀ t, coordLine (flux u i) z i t = weight (c t) * deriv (coordLine u z i) t := by
        intro t
        show weight (c t) * deriv (coordLine u (c t) i) ((c t) i) = _
        rw [hcoord]
        simp [hc]
      have hvd : ∀ t, c t ∈ Ω → c t ≠ 0 →
          HasDerivAt (fun s => v (c s)) (g t / weight (c t)) t := by
        intro t ht ht'
        have h1 := (hud t ht ht').hasDerivAt
        have h2 := h1.sub ((hψd t ht').const_mul η)
        refine h2.congr_deriv ?_
        have hw := wpos _ ht'
        simp only [hg, hflux]
        rw [Real.rpow_sub_one hw.ne']
        field_simp
        ring
      have hmax : IsLocalMax (fun s => v (c s)) (z i) := by
        filter_upwards [hnear] with t ht
        show v (c t) ≤ v (c (z i))
        rw [hcz]
        exact hglob _ (subset_closure ht.1) ht.2
      have hgz : g (z i) = 0 := by
        have h1 := hmax.hasDerivAt_eq_zero (hvd (z i) (hcz.symm ▸ hzΩ) (hcz.symm ▸ hz0))
        rw [div_eq_zero_iff] at h1
        rcases h1 with h1 | h1
        · exact h1
        · rw [hcz] at h1
          exact absurd h1 (wpos z hz0).ne'
      have hF : HasDerivAt (coordLine (flux u i) z i)
          (deriv (coordLine (flux u i) z i) (z i)) (z i) :=
        (hdiff z hzΩ hz0 i).2.hasDerivAt
      have hgd : HasDerivAt g (deriv (coordLine (flux u i) z i) (z i) +
          η * β * ((weight z) ^ (-(β/2)) - β * (z i)^2 * (weight z) ^ (-(β/2) - 1))) (z i) := by
        have h1 := (hasDerivAt_id (z i)).mul
          ((hW (z i)).rpow_const (p := -(β/2)) (Or.inl (by rw [hcz]; exact (wpos z hz0).ne')))
        have h2 := hF.add (h1.const_mul (η * β))
        refine h2.congr_deriv ?_
        simp only [hcz, id]
        ring
      by_contra hlt
      rw [not_le] at hlt
      have hgpos : 0 < deriv g (z i) := by
        rw [hgd.deriv]; linarith
      have hsign := eventually_nhdsWithin_sign_eq_of_deriv_pos hgpos hgz
      have hsign' : ∀ᶠ t in 𝓝 (z i), z i < t → 0 < g t := by
        filter_upwards [hsign] with t h1 hlt'
        rw [sign_pos (sub_pos.mpr hlt')] at h1
        exact sign_eq_one_iff.mp h1
      have hall := (hsign'.and (hnear.and hmax))
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hall
      set b : ℝ := z i + ε/2 with hb
      have hin : ∀ t ∈ Set.Icc (z i) b, dist t (z i) < ε := by
        intro t ht
        rw [Real.dist_eq, abs_of_nonneg (by linarith [ht.1])]
        have := ht.2
        linarith
      have hmono : StrictMonoOn (fun s => v (c s)) (Set.Icc (z i) b) := by
        refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ?_ ?_
        · intro t ht
          have h1 := (hball (hin t ht)).2.1
          exact (hvd t h1.1 h1.2).continuousAt.continuousWithinAt
        · intro t ht
          rw [interior_Icc] at ht
          have h1 := hball (hin t (Set.Ioo_subset_Icc_self ht))
          rw [(hvd t h1.2.1.1 h1.2.1.2).deriv]
          exact div_pos (h1.1 ht.1) (wpos _ h1.2.1.2)
      have hzb : z i < b := by rw [hb]; linarith
      have h1 := hmono (Set.left_mem_Icc.mpr hzb.le) (Set.right_mem_Icc.mpr hzb.le) hzb
      have h2 := (hball (hin b (Set.right_mem_Icc.mpr hzb.le))).2.2
      exact absurd h2 (not_le.mpr h1)
    have hsum : 0 ≤ ∑ i, deriv (coordLine (flux u i) z i) (z i) := by
      have h1 := hineq z hzΩ hz0
      rw [div_le_iff₀ (wpos z hz0), zero_mul, neg_nonpos] at h1
      exact h1
    have hneg : ∑ i, deriv (coordLine (flux u i) z i) (z i) < 0 := by
      refine lt_of_le_of_lt (Finset.sum_le_sum fun i _ => hD i) ?_
      have hw := wpos z hz0
      have e : ∑ i : Fin n, -(η * β * ((weight z) ^ (-(β/2)) - β * (z i)^2 * (weight z) ^ (-(β/2) - 1)))
          = -(η * β * (((n:ℝ) - β) * (weight z) ^ (-(β/2)))) := by
        rw [Finset.sum_neg_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum]
        have : ∑ i, (z i)^2 = weight z := rfl
        rw [this, Real.rpow_sub_one hw.ne']
        field_simp
      rw [e, neg_lt_zero]
      have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
      have h2 : (0:ℝ) < (n:ℝ) - β := by rw [hβ]; linarith
      exact mul_pos (mul_pos ηpos (by rw [hβ]; norm_num))
        (mul_pos h2 (Real.rpow_pos_of_pos hw _))
    linarith
  intro x hx
  by_cases hx0 : x = 0
  swap
  · exact main x hx hx0
  by_contra h
  rw [not_le] at h
  have hc : ContinuousAt u x := hcont.continuousAt
    (Filter.mem_of_superset (hΩ.mem_nhds hx) subset_closure)
  have h1 : ∀ᶠ y in 𝓝 x, y ∈ Ω ∧ 0 < u y :=
    (hΩ.eventually_mem hx).and (hc.eventually_const_lt h)
  have h2 : ∀ᶠ t in 𝓝[≠] (0:ℝ), (fun _ : Fin n => t) ∈ Ω ∧ 0 < u (fun _ => t) := by
    have hl : Tendsto (fun t : ℝ => (fun _ : Fin n => t)) (𝓝 0) (𝓝 x) := by
      rw [hx0]
      exact (continuous_pi fun _ => continuous_id).tendsto 0
    exact (hl.eventually h1).filter_mono nhdsWithin_le_nhds
  obtain ⟨t, ⟨ht1, ht2⟩, ht3⟩ := (h2.and self_mem_nhdsWithin).exists
  have hne : (fun _ : Fin n => t) ≠ 0 := fun h => ht3 (congrFun h ⟨0, hn⟩)
  exact absurd (main _ ht1 hne) (not_le.mpr ht2)
end OMAAux_S_mo_443835

theorem OMA.solution : type_of% @OMA.S_mo_443835.main := by exact @OMAAux_S_mo_443835.main_aux
