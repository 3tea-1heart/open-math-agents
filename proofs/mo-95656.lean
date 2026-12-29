import OMAStatements.S_mo_95656

/-!
# Moment estimates for temporal Hölder norms of continuous processes

Source: warsaga, MathOverflow question 95656 (CC BY-SA 4.0).
https://mathoverflow.net/questions/95656
Thomas Kojar's answer discusses SPDE semigroups and cites Da Prato and Zabczyk.
Theorem 1.1 of V. Krätschmer and M. Urusov, J. Theoret. Probab. 36 (2023),
1454–1486, proves a more general quantitative Kolmogorov–Chentsov theorem.
https://doi.org/10.1007/s10959-022-01207-8

This interval proof uses adjacent dyadic increments and gives an explicit
constant for the actual seminorm of an almost surely continuous version.
The full norm also requires a moment bound at time zero.
Formalization: @thomasharvey94.
-/

section

open OMA.S_mo_95656 MeasureTheory Set Filter
open scoped ENNReal
variable {Ω E:Type*} [MeasurableSpace Ω] [PseudoMetricSpace E]

noncomputable def grid (n k:ℕ) : ℝ := k/2^n

theorem grid_mem {n k:ℕ} (hk:k ≤ 2^n) : grid n k ∈ I :=
  ⟨div_nonneg k.cast_nonneg (by positivity),div_le_one_of_le₀ (mod_cast hk) (by positivity)⟩

theorem ratio_pos (γ:ℝ) : 0 < ratio γ := Real.rpow_pos_of_pos (by norm_num) _

theorem ratio_lt_one {γ:ℝ} (hγ:0<γ) : ratio γ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hγ

theorem chain {f:ℝ→E} (hc:ContinuousOn f I) {γ A:ℝ} (hγ:0<γ) (hA:0≤A)
    (hf:∀ n k:ℕ,k<2^n → dist (f (grid n k)) (f (grid n (k+1))) ≤ A*ratio γ^n) {s t:ℝ} (hs:s∈I) (ht:t∈I) :
    dist (f s) (f t) ≤ chainConstant γ*A*dist s t^γ := by
  wlog hst : s ≤ t generalizing s t
  · rw [dist_comm (f s),dist_comm s]
    exact this ht hs (le_of_not_ge hst)
  rw [dist_comm s,Real.dist_eq,abs_of_nonneg (sub_nonneg.2 hst)]
  obtain rfl|hd := hst.eq_or_lt
  · simp [Real.zero_rpow hγ.ne']
  let r := ratio γ
  have hr : 0 < r := ratio_pos γ
  have h1 : r < 1 := ratio_lt_one hγ
  have adj (n k l:ℕ) (hk:k ≤ l) (hl:l ≤ k+1) (hn:l ≤ 2^n) : dist (f (grid n k)) (f (grid n l)) ≤ A*r^n := by
    obtain rfl|rfl : l = k ∨ l = k+1 := by omega
    · rw [dist_self]; positivity
    · exact hf n k (by omega)
  have ixle (u) (hu:u∈I) (n:ℕ) : ⌊u*2^n⌋₊ ≤ 2^n :=
    Nat.floor_le_of_le (by simpa using mul_le_of_le_one_left (pow_nonneg zero_le_two n) hu.2)
  have err (u) (hu:u∈I) (n) : dist (f (grid n ⌊u*2^n⌋₊)) (f u) ≤ A*r^n/(1-r) := by
    refine dist_le_of_le_geometric_of_tendsto (f := fun n => f (grid n ⌊u*2^n⌋₊)) r A h1 (fun m => ?_) ?_ n
    · have e : ⌊u*2^(m+1)⌋₊/2 = ⌊u*2^m⌋₊ := by
        rw [← Nat.floor_div_ofNat,pow_succ,← mul_assoc,mul_div_cancel_right₀ _ two_ne_zero]
      have := adj (m+1) (2*⌊u*2^m⌋₊) ⌊u*2^(m+1)⌋₊ (by omega) (by omega) (ixle u hu _)
      rw [show grid (m+1) (2*⌊u*2^m⌋₊) = grid m ⌊u*2^m⌋₊ by simp [grid,pow_succ',mul_div_mul_left]] at this
      exact this.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr.le h1.le m.le_succ) hA)
    · exact (hc u hu).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨(tendsto_nat_floor_mul_div_atTop hu.1).comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two),
          .of_forall fun n => grid_mem (ixle u hu n)⟩)
  obtain ⟨n,hsmall,hlarge⟩ := exists_nat_pow_near_of_lt_one (sub_pos.2 hd)
    (show t-s ≤ 1 by linarith [hs.1,ht.2]) (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  rw [one_div_pow,le_div_iff₀ (by positivity)] at hlarge
  have he : r^n ≤ (t-s)^γ/r := (le_div_iff₀ hr).2 <| (pow_succ r n).symm.trans_le <|
    (Real.rpow_pow_comm (by norm_num) γ (n+1)).trans_le (Real.rpow_le_rpow (by positivity) hsmall.le hγ.le)
  refine (dist_triangle4_left (f (grid n ⌊s*2^n⌋₊)) (f (grid n ⌊t*2^n⌋₊)) _ _).trans ?_
  have mid := adj n ⌊s*2^n⌋₊ ⌊t*2^n⌋₊ (Nat.floor_mono (by gcongr))
    ((Nat.floor_mono (by linarith : t*2^n ≤ s*2^n+1)).trans_eq (Nat.floor_add_one (mul_nonneg hs.1 (by positivity))))
    (ixle t ht n)
  have := mul_le_mul_of_nonneg_left he (show 0 ≤ (1+2/(1-r))*A by have := sub_pos.2 h1; positivity)
  unfold chainConstant
  linear_combination mid+err s hs n+err t ht n+this

theorem meas_sup (μ:Measure Ω) {α} [TopologicalSpace α] [TopologicalSpace.SeparableSpace α] {g:α→Ω→ℝ≥0∞}
    (hg:∀ a,Measurable (g a)) (h:∀ᵐ ω ∂μ,LowerSemicontinuous (g · ω)) : AEMeasurable (fun ω=>⨆ a,g a ω) μ := by
  obtain ⟨S,hS,hd⟩ := TopologicalSpace.exists_countable_dense α
  refine (Measurable.biSup S hS fun a _ => hg a).aemeasurable.congr (h.mono fun ω h => le_antisymm
    (iSup₂_le fun a _ => le_iSup (g · ω) a) (iSup_le fun a => ?_))
  exact closure_minimal (fun x hx => le_biSup (g · ω) hx) (h.isClosed_preimage _) (hd a)

theorem OMA.solution : type_of% @OMA.S_mo_95656.main := by
  intro Ω E instΩ instE μ X y hm hy p γ β K hp hγ hgap hK hc hinc
  have hs : AEMeasurable (fun ω=>seminorm (fun t=>X t ω) γ) μ := by
    simp only [seminorm,iSup_prod']
    refine meas_sup μ (fun a => ((hm _ _).div_const _).ennreal_ofReal) (hc.mono fun ω h x z hz => ?_)
    have hx : (x.1:ℝ) ≠ x.2 := fun he => by simp [he,Real.zero_rpow hγ.ne'] at hz
    have : Continuous fun u:I => X u ω := h.domRestrict
    exact (ENNReal.continuous_ofReal.continuousAt.comp (ContinuousAt.div ((this.comp continuous_fst).dist (this.comp continuous_snd)).continuousAt
      ((by fun_prop : Continuous fun a:I×I => dist (a.1:ℝ) a.2).continuousAt.rpow_const (.inr hγ.le))
      (Real.rpow_pos_of_pos (dist_pos.2 hx) _).ne')).eventually_const_lt hz
  have hr := ratio_pos γ
  have hC : 0 < chainConstant γ := div_pos (by have := sub_pos.2 (ratio_lt_one hγ); positivity) hr
  let T := fun (n k:ℕ) ω => ENNReal.ofReal ((dist (X (grid n k) ω) (X (grid n (k+1)) ω)/ratio γ^n)^p)
  have hT (n k) : Measurable (T n k) := (((hm _ _).div_const _).pow_const _).ennreal_ofReal
  have hb : (∫⁻ ω,seminorm (fun t=>X t ω) γ^p ∂μ) ≤ ENNReal.ofReal (chainConstant γ^p*(K/(1-ratio (β-γ*p)))) := by
    refine (lintegral_mono_ae (g := fun ω => ENNReal.ofReal (chainConstant γ^p)*∑' n,∑ k∈Finset.range (2^n),T n k ω)
      (hc.mono fun ω h => ?_)).trans ?_
    · set D := ∑' n,∑ k∈Finset.range (2^n),T n k ω
      obtain hfin|hfin := eq_or_ne D ∞
      · simp [hfin,ENNReal.mul_top,Real.rpow_pos_of_pos hC]
      have hs : seminorm (fun t=>X t ω) γ ≤ ENNReal.ofReal (chainConstant γ*D.toReal^p⁻¹) := by
        refine iSup₂_le fun s t => ENNReal.ofReal_le_ofReal (div_le_of_le_mul₀ (by positivity) (by positivity)
          (chain h hγ (by positivity) (fun n k hk => ?_) s.2 t.2))
        have := ENNReal.toReal_mono hfin <| (Finset.single_le_sum (f := (T n · ω)) (fun _ _ => zero_le)
          (Finset.mem_range.2 hk)).trans (ENNReal.le_tsum n)
        rw [ENNReal.toReal_ofReal (by positivity),← Real.le_rpow_inv_iff_of_pos (by positivity) ENNReal.toReal_nonneg hp] at this
        exact (div_le_iff₀ (by positivity)).1 this
      refine (ENNReal.rpow_le_rpow hs hp.le).trans_eq ?_
      rw [ENNReal.ofReal_mul hC.le,ENNReal.mul_rpow_of_nonneg _ _ hp.le,ENNReal.ofReal_rpow_of_pos hC,
        ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (inv_nonneg.2 hp.le),ENNReal.ofReal_toReal hfin,
        ENNReal.rpow_inv_rpow hp.ne']
    have hq0 := ratio_pos (β-γ*p)
    have hq1 := ratio_lt_one (sub_pos.2 hgap)
    have e : ratio (β-γ*p) = 2*(ratio γ^p)⁻¹*ratio (1+β) := by
      have h : (0:ℝ) < 1/2 := by norm_num
      unfold ratio
      rw [Real.rpow_add h,Real.rpow_sub h,Real.rpow_mul h.le,Real.rpow_one]
      ring
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,ENNReal.ofReal_mul (by positivity),
      lintegral_tsum fun n => (Finset.measurable_sum _ fun k _ => hT n k).aemeasurable]
    gcongr
    refine (ENNReal.tsum_le_tsum (g := fun n => ENNReal.ofReal (K*ratio (β-γ*p)^n)) fun n => ?_).trans_eq ?_
    · rw [lintegral_finsetSum _ fun k _ => hT n k]
      refine (Finset.sum_le_card_nsmul _ _ (ENNReal.ofReal (((ratio γ^n)^p)⁻¹*(K*ratio (1+β)^n))) fun k hk => ?_).trans_eq ?_
      · have hk := Finset.mem_range.1 hk
        simp only [T,Real.div_rpow dist_nonneg (pow_nonneg hr.le n)]
        simp_rw [div_eq_inv_mul,ENNReal.ofReal_mul (inv_nonneg.2 (Real.rpow_nonneg (pow_nonneg hr.le n) p))]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        gcongr
        refine (hinc _ (grid_mem hk.le) _ (grid_mem hk)).trans_eq ?_
        rw [show dist (grid n k) (grid n (k+1)) = (1/2)^n by simp [grid,add_div],← Real.rpow_pow_comm (by norm_num)]
        rfl
      · rw [Finset.card_range,← ENNReal.ofReal_nsmul,e,← Real.rpow_pow_comm hr.le,nsmul_eq_mul,mul_pow,mul_pow,inv_pow]
        push_cast
        ring_nf
    · rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) ((summable_geometric_of_lt_one hq0.le hq1).mul_left K),
        tsum_mul_left,tsum_geometric_of_lt_one hq0.le hq1,div_eq_mul_inv]
  refine ⟨hs,?_,hb,fun M hi => ?_⟩
  · refine (meas_sup μ (fun t:I => (hy t).ennreal_ofReal) (hc.mono fun ω h => ?_)).add hs
    have : Continuous fun u:I => X u ω := h.domRestrict
    exact (ENNReal.continuous_ofReal.comp (this.dist continuous_const)).lowerSemicontinuous
  refine le_trans ?_ (mul_le_mul_right (add_le_add hi hb) _)
  rw [← lintegral_add_left ((hy 0).ennreal_ofReal.pow_const _),← lintegral_const_mul' _ _ (by finiteness)]
  refine lintegral_mono fun ω => ?_
  set a := ENNReal.ofReal (dist (X 0 ω) y)
  set b := seminorm (fun t=>X t ω) γ
  have h : fullNorm (fun t=>X t ω) γ y ≤ 3*max a b := by
    refine (add_le_add (iSup_le fun t => ?_) (le_max_right a b)).trans_eq (show max a b+max a b+max a b = 3*max a b by ring)
    refine (ENNReal.ofReal_le_ofReal (dist_triangle (X t ω) (X 0 ω) y)).trans
      (ENNReal.ofReal_add_le.trans (add_le_add (le_trans ?_ (le_max_right a b)) (le_max_left a b)))
    refine le_iSup₂_of_le t ⟨0,le_rfl,zero_le_one⟩ (ENNReal.ofReal_le_ofReal ?_)
    by_cases h:(t:ℝ)=0
    · simp [h]
    exact le_div_self dist_nonneg (Real.rpow_pos_of_pos (dist_pos.2 h) γ)
      (Real.rpow_le_one dist_nonneg (by simpa [abs_of_nonneg t.2.1] using t.2.2) hγ.le)
  refine (ENNReal.rpow_le_rpow h hp.le).trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le,(ENNReal.monotone_rpow_of_nonneg hp.le).map_max]
  gcongr
  exact max_le le_self_add le_add_self

end
