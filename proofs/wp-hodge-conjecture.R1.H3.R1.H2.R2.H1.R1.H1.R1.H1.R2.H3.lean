import OMAReductions.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R2

-- Step wp-hodge-conjecture.R1.H3.R1.H2.R2.H1.R1.H1.R1.H1.R2.H3: hypothesis H3 of reduction wp-hodge-conjecture.R1.H3.R1.H2.R2.H1.R1.H1.R1.H1.R2
-- Credit: @benfavre

open Set Filter Topology Finset
open scoped BigOperators

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R1_H1_R2.H3 := by
  classical
  intro n k E K hK B t η hB ht0 ht_half hη F hF_ne hF_cont h_approx
  let ι := Finset (E → ℂ) × {δ : ℝ // 0 < δ}
  let base : ι → Set ι := fun p => {α : ι | p.1 ⊆ α.1 ∧ α.2.1 ≤ p.2.1}
  let fb : FilterBasis ι :=
    { sets := Set.range base
      nonempty := ⟨base (∅, ⟨1, one_pos⟩), ⟨(∅, ⟨1, one_pos⟩), rfl⟩⟩
      inter_sets := by
        rintro _ _ ⟨p₁, rfl⟩ ⟨p₂, rfl⟩
        refine ⟨base (p₁.1 ∪ p₂.1, ⟨min p₁.2.1 p₂.2.1, lt_min p₁.2.2 p₂.2.2⟩), ⟨_, rfl⟩, ?_⟩
        intro α hα
        exact ⟨⟨Finset.subset_union_left.trans hα.1, hα.2.trans (min_le_left _ _)⟩,
          ⟨Finset.subset_union_right.trans hα.1, hα.2.trans (min_le_right _ _)⟩⟩ }
  let ℱ : Filter ι := fb.filter
  have hℱ_ne : ℱ.NeBot := by
    rw [fb.hasBasis.neBot_iff]
    rintro _ ⟨p, rfl⟩
    exact ⟨p, Finset.Subset.rfl, le_rfl⟩
  let 𝒰 : Ultrafilter ι := Ultrafilter.of ℱ
  have h𝒰_le : (𝒰 : Filter ι) ≤ ℱ := Ultrafilter.of_le ℱ
  have hbase_mem : ∀ p : ι, base p ∈ (𝒰 : Filter ι) := fun p =>
    h𝒰_le (fb.mem_filter_of_mem ⟨p, rfl⟩)
  choose N z w hzK hF_wit hw0 hwsum h_ineq using fun α : ι => h_approx α.1 α.2.1 α.2.2
  have hN_nonempty : ∀ α : ι, Nonempty (Fin (N α)) := by
    intro α
    obtain ⟨β₀, hβ₀⟩ := hF_ne
    obtain ⟨i, _⟩ := hF_wit α β₀ hβ₀
    exact ⟨i⟩
  let S : Set E := {x ∈ K | ∀ U ∈ 𝓝 x, {α : ι | ∃ i : Fin (N α), z α i ∈ U} ∈ (𝒰 : Filter ι)}
  have hSK : S ⊆ K := fun _ hx => hx.1
  have hS_closed : IsClosed S := by
    rw [← closure_subset_iff_isClosed]
    intro x hx
    refine ⟨?_, ?_⟩
    · exact hK.isClosed.closure_subset_iff.mpr hSK hx
    · intro U hU
      have hopen : IsOpen (interior U) := isOpen_interior
      have hxV : x ∈ interior U := mem_interior_iff_mem_nhds.mpr hU
      obtain ⟨y, hyV, hyS⟩ := mem_closure_iff.mp hx (interior U) hopen hxV
      have hmem := hyS.2 (interior U) (hopen.mem_nhds hyV)
      exact Filter.mem_of_superset hmem (fun α ⟨i, hi⟩ => ⟨i, interior_subset hi⟩)
  have hS_compact : IsCompact S := hK.of_isClosed_subset hS_closed hSK
  have hS_ev : ∀ V : Set E, IsOpen V → S ⊆ V →
      {α : ι | ∀ i : Fin (N α), z α i ∈ V} ∈ (𝒰 : Filter ι) := by
    intro V hV hSV
    by_contra hnot
    have hcompl : {α : ι | ∃ i : Fin (N α), z α i ∉ V} ∈ (𝒰 : Filter ι) := by
      have hc := Ultrafilter.compl_mem_iff_notMem.mpr hnot
      refine Filter.mem_of_superset hc ?_
      intro α hα
      exact not_forall.mp hα
    let j : ι → E := fun α =>
      if hex : ∃ i : Fin (N α), z α i ∉ V then z α hex.choose
      else z α (Classical.choice (hN_nonempty α))
    have hj_mem : ∀ α : ι, ∃ i : Fin (N α), j α = z α i := by
      intro α
      dsimp [j]
      split_ifs with hex
      · exact ⟨hex.choose, rfl⟩
      · exact ⟨Classical.choice (hN_nonempty α), rfl⟩
    have hj_diff : {α : ι | j α ∈ K \ V} ∈ (𝒰 : Filter ι) := by
      refine Filter.mem_of_superset hcompl ?_
      intro α hex
      have hex' : ∃ i : Fin (N α), z α i ∉ V := hex
      dsimp [j]
      rw [dif_pos hex']
      exact ⟨hzK α hex'.choose, hex'.choose_spec⟩
    have hKV_compact : IsCompact (K \ V) := hK.diff hV
    have hmap_le : (↑(𝒰.map j) : Filter E) ≤ Filter.principal (K \ V) := by
      rw [Filter.le_principal_iff]
      exact hj_diff
    obtain ⟨x, hxKV, hx_lim⟩ := hKV_compact.ultrafilter_le_nhds (𝒰.map j) hmap_le
    have hxS : x ∈ S := by
      refine ⟨hxKV.1, ?_⟩
      intro U hU
      have hU' : {α : ι | j α ∈ U} ∈ (𝒰 : Filter ι) := hx_lim hU
      refine Filter.mem_of_superset hU' ?_
      intro α hα
      obtain ⟨i, hi⟩ := hj_mem α
      exact ⟨i, hi ▸ hα⟩
    exact hxKV.2 (hSV hxS)
  have hS_F : ∀ β ∈ F, ∃ x ∈ S, η ≤ β x := by
    intro β hβ
    let q : ι → E := fun α => z α (hF_wit α β hβ).choose
    have hqK : {α : ι | q α ∈ K} ∈ (𝒰 : Filter ι) :=
      Filter.Eventually.of_forall (fun α => hzK α _)
    have hmap_le : (↑(𝒰.map q) : Filter E) ≤ Filter.principal K := by
      rw [Filter.le_principal_iff]
      exact hqK
    obtain ⟨x, hxK, hx_lim⟩ := hK.ultrafilter_le_nhds (𝒰.map q) hmap_le
    have hxS : x ∈ S := by
      refine ⟨hxK, ?_⟩
      intro U hU
      have hU' : {α : ι | q α ∈ U} ∈ (𝒰 : Filter ι) := hx_lim hU
      exact Filter.mem_of_superset hU' (fun α hα => ⟨(hF_wit α β hβ).choose, hα⟩)
    have hq_nhdsWithin : Filter.Tendsto q (𝒰 : Filter ι) (𝓝[K] x) := by
      rw [tendsto_nhdsWithin_iff]
      exact ⟨hx_lim, hqK⟩
    have hβ_tend : Filter.Tendsto (fun α => β (q α)) (𝒰 : Filter ι) (𝓝 (β x)) :=
      (hF_cont β hβ x hxK).tendsto.comp hq_nhdsWithin
    have hη_le : η ≤ β x :=
      ge_of_tendsto hβ_tend (Filter.Eventually.of_forall (fun α => (hF_wit α β hβ).choose_spec))
    exact ⟨x, hxS, hη_le⟩
  let Φ : (E → ℂ) → ι → ℂ := fun g α => ∑ j : Fin (N α), (w α j : ℂ) * g (z α j)
  let Vb : Submodule ℂ (E → ℂ) :=
    { carrier := {g : E → ℂ | ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ K, ‖g x‖ ≤ M}
      zero_mem' := ⟨0, le_rfl, fun _ _ => by simp⟩
      add_mem' := by
        rintro g₁ g₂ ⟨M₁, hM₁0, hM₁⟩ ⟨M₂, hM₂0, hM₂⟩
        refine ⟨M₁ + M₂, by linarith, fun x hx => ?_⟩
        calc ‖(g₁ + g₂) x‖ = ‖g₁ x + g₂ x‖ := rfl
          _ ≤ ‖g₁ x‖ + ‖g₂ x‖ := norm_add_le _ _
          _ ≤ M₁ + M₂ := add_le_add (hM₁ x hx) (hM₂ x hx)
      smul_mem' := by
        rintro c g ⟨M, hM0, hM⟩
        refine ⟨‖c‖ * M, mul_nonneg (norm_nonneg c) hM0, fun x hx => ?_⟩
        calc ‖(c • g) x‖ = ‖c‖ * ‖g x‖ := norm_mul c (g x)
          _ ≤ ‖c‖ * M := mul_le_mul_of_nonneg_left (hM x hx) (norm_nonneg c) }
  have hΦ_conv : ∀ g : Vb, ∃ c : ℂ, Filter.Tendsto (Φ g.1) (𝒰 : Filter ι) (𝓝 c) := by
    rintro ⟨g, M, hM0, hM⟩
    have hball : {α : ι | Φ g α ∈ Metric.closedBall (0 : ℂ) M} ∈ (𝒰 : Filter ι) := by
      refine Filter.Eventually.of_forall fun α => ?_
      rw [Metric.mem_closedBall, dist_zero_right]
      calc ‖∑ j : Fin (N α), (w α j : ℂ) * g (z α j)‖
          ≤ ∑ j : Fin (N α), ‖(w α j : ℂ) * g (z α j)‖ := norm_sum_le _ _
        _ = ∑ j : Fin (N α), w α j * ‖g (z α j)‖ := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw0 α j)]
        _ ≤ ∑ j : Fin (N α), w α j * M :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hM (z α j) (hzK α j)) (hw0 α j)
        _ = (∑ j : Fin (N α), w α j) * M := (Finset.sum_mul _ _ _).symm
        _ ≤ 1 * M := mul_le_mul_of_nonneg_right (hwsum α) hM0
        _ = M := one_mul M
    have hmap_le : (↑(𝒰.map (Φ g)) : Filter ℂ) ≤ Filter.principal (Metric.closedBall (0 : ℂ) M) := by
      rw [Filter.le_principal_iff]
      exact hball
    obtain ⟨c, _, hc⟩ := (isCompact_closedBall (0 : ℂ) M).ultrafilter_le_nhds (𝒰.map (Φ g)) hmap_le
    exact ⟨c, hc⟩
  let L₀ : Vb →ₗ[ℂ] ℂ :=
    { toFun := fun g => (hΦ_conv g).choose
      map_add' := fun g₁ g₂ => by
        have h1 := (hΦ_conv g₁).choose_spec
        have h2 := (hΦ_conv g₂).choose_spec
        have h12 := (hΦ_conv (g₁ + g₂)).choose_spec
        have hadd : Φ (g₁ + g₂).1 = fun α => Φ g₁.1 α + Φ g₂.1 α := by
          ext α
          dsimp [Φ]
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp [mul_add]
        have h12' : Filter.Tendsto (fun α => Φ g₁.1 α + Φ g₂.1 α) (𝒰 : Filter ι)
            (𝓝 (hΦ_conv (g₁ + g₂)).choose) := hadd ▸ h12
        exact tendsto_nhds_unique h12' (h1.add h2)
      map_smul' := fun c g => by
        have hg := (hΦ_conv g).choose_spec
        have hcg := (hΦ_conv (c • g)).choose_spec
        have hsmul : Φ (c • g).1 = fun α => c * Φ g.1 α := by
          ext α
          dsimp [Φ]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp [mul_left_comm]
        have hcg' : Filter.Tendsto (fun α => c * Φ g.1 α) (𝒰 : Filter ι) (𝓝 (hΦ_conv (c • g)).choose) :=
          hsmul ▸ hcg
        simpa [smul_eq_mul] using tendsto_nhds_unique hcg' (tendsto_const_nhds.mul hg) }
  obtain ⟨Wcomp, hWcomp⟩ := Submodule.exists_isCompl Vb
  let L : (E → ℂ) →ₗ[ℂ] ℂ := L₀.comp (Submodule.projectionOnto Vb Wcomp hWcomp)
  have hL_tend : ∀ g : E → ℂ, Continuous g →
      Filter.Tendsto (Φ g) (𝒰 : Filter ι) (𝓝 (L g)) := by
    intro g hg
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
    have hg_mem : g ∈ Vb := ⟨max M 0, le_max_right M 0, fun x hx => (hM x hx).trans (le_max_left M 0)⟩
    have hLeq : L g = L₀ ⟨g, hg_mem⟩ :=
      congrArg L₀ (Submodule.projectionOnto_apply_left hWcomp ⟨g, hg_mem⟩)
    rw [hLeq]
    exact (hΦ_conv ⟨g, hg_mem⟩).choose_spec
  have hL_re_tend : ∀ g : E → ℂ, Continuous g →
      Filter.Tendsto (fun α => (Φ g α).re) (𝒰 : Filter ι) (𝓝 (L g).re) :=
    fun g hg => Complex.continuous_re.continuousAt.tendsto.comp (hL_tend g hg)
  have hΦ_re : ∀ g : E → ℂ, ∀ α : ι,
      (Φ g α).re = ∑ j : Fin (N α), w α j * (g (z α j)).re := by
    intro g α
    dsimp [Φ]
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp
  have hL_one : (L (fun _ => 1)).re ≤ 2 := by
    have htend := hL_re_tend (fun _ => 1) continuous_const
    have hle : ∀ α : ι, (Φ (fun _ => 1) α).re ≤ 2 := by
      intro α
      rw [hΦ_re (fun _ => 1) α]
      simp only [Complex.one_re, mul_one]
      linarith [hwsum α]
    exact le_of_tendsto htend (Filter.Eventually.of_forall hle)
  have hL_pos : ∀ g : E → ℂ, Continuous g → (∀ x ∈ S, 0 ≤ (g x).re) → 0 ≤ (L g).re := by
    intro g hg hg0
    refine le_of_forall_pos_le_add fun ε hε => ?_
    let V : Set E := {x : E | -ε < (g x).re}
    have hV_open : IsOpen V := isOpen_lt continuous_const (Complex.continuous_re.comp hg)
    have hSV : S ⊆ V := fun x hx => by
      dsimp [V]
      linarith [hg0 x hx]
    have hev := hS_ev V hV_open hSV
    have hge : ∀ᶠ α : ι in (𝒰 : Filter ι), -ε ≤ (Φ g α).re := by
      refine Filter.mem_of_superset hev fun α hα => ?_
      change -ε ≤ (Φ g α).re
      rw [hΦ_re]
      calc -ε = 1 * (-ε) := by ring
        _ ≤ (∑ j : Fin (N α), w α j) * (-ε) := by nlinarith [hwsum α]
        _ = ∑ j : Fin (N α), w α j * (-ε) := Finset.sum_mul _ _ _
        _ ≤ ∑ j : Fin (N α), w α j * (g (z α j)).re :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (le_of_lt (hα j)) (hw0 α j)
    have hlim : -ε ≤ (L g).re := ge_of_tendsto (hL_re_tend g hg) hge
    linarith
  refine ⟨S, L, hSK, hS_F, hL_one, hL_pos, ?_⟩
  intro x hxS P hP g hg hg0 hPg
  let b : E → E → ℂ := fun u v => ∑ l : Fin (n + 1), star (u l) * v l
  have hb_cont : Continuous (fun p : E × E => b p.1 p.2) := by
    dsimp [b]
    refine continuous_finsetSum Finset.univ fun l _ => ?_
    exact (continuous_star.comp ((continuous_apply l).comp continuous_fst)).mul
      ((continuous_apply l).comp continuous_snd)
  refine le_of_forall_pos_le_add fun ε₀ hε₀ => ?_
  have hB2_pos : 0 < B + 2 := by linarith
  let ε : ℝ := ε₀ / (B + 2)
  have hε : 0 < ε := div_pos hε₀ hB2_pos
  have hlocal : ∀ y ∈ S, ∃ U W : Set E, IsOpen U ∧ IsOpen W ∧ x ∈ U ∧ y ∈ W ∧
      ∀ u ∈ U, ∀ v ∈ W,
        (if 1 - t ≤ ‖b u v‖ then ‖P ((b u v)⁻¹ • v)‖ ^ 2 else 0) ≤ (g v).re + ε := by
    intro y hyS
    by_cases hby : 1 - t ≤ ‖b x y‖
    · have hb_pos : 0 < ‖b x y‖ := by linarith
      have hb_ne : b x y ≠ 0 := norm_pos_iff.mp hb_pos
      let ψ : E × E → ℝ := fun p => ‖P ((b p.1 p.2)⁻¹ • p.2)‖ ^ 2 - (g p.2).re
      have hψ_cont : ContinuousAt ψ (x, y) := by
        dsimp [ψ]
        have h1 : ContinuousAt (fun p : E × E => (b p.1 p.2)⁻¹) (x, y) :=
          (continuousAt_inv₀ hb_ne).comp (f := fun p : E × E => b p.1 p.2) hb_cont.continuousAt
        have h2 : ContinuousAt (fun p : E × E => (b p.1 p.2)⁻¹ • p.2) (x, y) :=
          h1.smul continuous_snd.continuousAt
        have h3 : ContinuousAt (fun p : E × E => ‖P ((b p.1 p.2)⁻¹ • p.2)‖ ^ 2) (x, y) :=
          ((continuous_pow 2).comp continuous_norm).continuousAt.comp (hP.continuous.continuousAt.comp h2)
        have h4 : ContinuousAt (fun p : E × E => (g p.2).re) (x, y) :=
          (Complex.continuous_re.comp (hg.comp continuous_snd)).continuousAt
        exact h3.sub h4
      have hψ_lt : ψ (x, y) < ε := by
        dsimp [ψ]
        linarith [hPg y hyS hby]
      have hg_gt : -ε < (g y).re := by linarith [hg0 y hyS]
      have hN1 : {p : E × E | ψ p < ε} ∈ 𝓝 (x, y) :=
        hψ_cont.preimage_mem_nhds (isOpen_Iio.mem_nhds hψ_lt)
      have hN2 : {p : E × E | -ε < (g p.2).re} ∈ 𝓝 (x, y) :=
        (isOpen_lt continuous_const (Complex.continuous_re.comp (hg.comp continuous_snd))).mem_nhds hg_gt
      have hN : {p : E × E | ψ p < ε ∧ -ε < (g p.2).re} ∈ 𝓝 (x, y) := Filter.inter_mem hN1 hN2
      rw [nhds_prod_eq, Filter.mem_prod_iff] at hN
      obtain ⟨U₀, hU₀, W₀, hW₀, hsub⟩ := hN
      refine ⟨interior U₀, interior W₀, isOpen_interior, isOpen_interior,
        mem_interior_iff_mem_nhds.mpr hU₀, mem_interior_iff_mem_nhds.mpr hW₀, ?_⟩
      intro u hu v hv
      have huv := hsub (show (u, v) ∈ U₀ ×ˢ W₀ from ⟨interior_subset hu, interior_subset hv⟩)
      split_ifs
      · dsimp [ψ] at huv
        linarith [huv.1]
      · linarith [huv.2]
    · push Not at hby
      have hg_gt : -ε < (g y).re := by linarith [hg0 y hyS]
      have hN1 : {p : E × E | ‖b p.1 p.2‖ < 1 - t} ∈ 𝓝 (x, y) :=
        (isOpen_lt (continuous_norm.comp hb_cont) continuous_const).mem_nhds hby
      have hN2 : {p : E × E | -ε < (g p.2).re} ∈ 𝓝 (x, y) :=
        (isOpen_lt continuous_const (Complex.continuous_re.comp (hg.comp continuous_snd))).mem_nhds hg_gt
      have hN : {p : E × E | ‖b p.1 p.2‖ < 1 - t ∧ -ε < (g p.2).re} ∈ 𝓝 (x, y) := Filter.inter_mem hN1 hN2
      rw [nhds_prod_eq, Filter.mem_prod_iff] at hN
      obtain ⟨U₀, hU₀, W₀, hW₀, hsub⟩ := hN
      refine ⟨interior U₀, interior W₀, isOpen_interior, isOpen_interior,
        mem_interior_iff_mem_nhds.mpr hU₀, mem_interior_iff_mem_nhds.mpr hW₀, ?_⟩
      intro u hu v hv
      have huv := hsub (show (u, v) ∈ U₀ ×ˢ W₀ from ⟨interior_subset hu, interior_subset hv⟩)
      rw [if_neg (not_le.mpr huv.1)]
      linarith [huv.2]
  choose U_y W_y hU_open hW_open hxU hyW hUW_le using fun y : S => hlocal y.1 y.2
  have hcover : S ⊆ ⋃ y : S, W_y y := fun y hy => Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hyW ⟨y, hy⟩⟩
  obtain ⟨s, hs⟩ := hS_compact.elim_finite_subcover W_y hW_open hcover
  let W : Set E := ⋃ y ∈ s, W_y y
  have hW_open' : IsOpen W := isOpen_biUnion fun y _ => hW_open y
  let U_P : Set E := {u : E | t ^ k * ‖P x‖ ^ 2 < t ^ k * ‖P u‖ ^ 2 + ε}
  have hUP_open : IsOpen U_P :=
    isOpen_lt continuous_const
      ((continuous_const.mul ((continuous_pow 2).comp (continuous_norm.comp hP.continuous))).add continuous_const)
  have hxUP : x ∈ U_P := by
    dsimp [U_P]
    linarith
  let U : Set E := (⋂ y ∈ s, U_y y) ∩ U_P
  have hU_open' : IsOpen U := (isOpen_biInter_finset fun y _ => hU_open y).inter hUP_open
  have hxU' : x ∈ U := ⟨Set.mem_iInter₂.mpr fun y _ => hxU y, hxUP⟩
  have hA1 : {α : ι | P ∈ α.1} ∈ (𝒰 : Filter ι) :=
    Filter.mem_of_superset (hbase_mem ({P}, ⟨1, one_pos⟩)) fun α hα => hα.1 (Finset.mem_singleton_self P)
  have hA2 : {α : ι | α.2.1 ≤ ε} ∈ (𝒰 : Filter ι) :=
    Filter.mem_of_superset (hbase_mem (∅, ⟨ε, hε⟩)) fun α hα => hα.2
  have hA3 : {α : ι | ∃ i : Fin (N α), z α i ∈ U} ∈ (𝒰 : Filter ι) :=
    hxS.2 U (hU_open'.mem_nhds hxU')
  have hA4 : {α : ι | ∀ j : Fin (N α), z α j ∈ W} ∈ (𝒰 : Filter ι) :=
    hS_ev W hW_open' hs
  have hcomb : ∀ᶠ α : ι in (𝒰 : Filter ι),
      t ^ k * ‖P x‖ ^ 2 ≤ B * (Φ g α).re + (B + 2) * ε := by
    refine Filter.mem_of_superset (Filter.inter_mem (Filter.inter_mem hA1 hA2) (Filter.inter_mem hA3 hA4)) ?_
    rintro α ⟨⟨hPα, hδα⟩, ⟨⟨i, hiU⟩, hjW⟩⟩
    have hstep0 : t ^ k * ‖P x‖ ^ 2 ≤ t ^ k * ‖P (z α i)‖ ^ 2 + ε := le_of_lt hiU.2
    have hstep1 := h_ineq α i P hPα hP
    have hsum_le : (∑ j : Fin (N α),
        if 1 - t ≤ ‖b (z α i) (z α j)‖ then w α j * ‖P ((b (z α i) (z α j))⁻¹ • z α j)‖ ^ 2 else 0) ≤
        (Φ g α).re + ε := by
      have hterm : ∀ j : Fin (N α),
          (if 1 - t ≤ ‖b (z α i) (z α j)‖ then w α j * ‖P ((b (z α i) (z α j))⁻¹ • z α j)‖ ^ 2 else 0) ≤
          w α j * ((g (z α j)).re + ε) := by
        intro j
        obtain ⟨y, hy_s, hjWy⟩ := Set.mem_iUnion₂.mp (hjW j)
        have hiUy : z α i ∈ U_y y := Set.mem_iInter₂.mp hiU.1 y hy_s
        have hpoint := hUW_le y (z α i) hiUy (z α j) hjWy
        have hwj := hw0 α j
        split_ifs at hpoint ⊢
        · exact mul_le_mul_of_nonneg_left hpoint hwj
        · exact mul_nonneg hwj hpoint
      calc (∑ j : Fin (N α),
            if 1 - t ≤ ‖b (z α i) (z α j)‖ then w α j * ‖P ((b (z α i) (z α j))⁻¹ • z α j)‖ ^ 2 else 0)
          ≤ ∑ j : Fin (N α), w α j * ((g (z α j)).re + ε) :=
            Finset.sum_le_sum fun j _ => hterm j
        _ = (∑ j : Fin (N α), w α j * (g (z α j)).re) + (∑ j : Fin (N α), w α j) * ε := by
            rw [Finset.sum_mul, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            ring
        _ ≤ (Φ g α).re + 1 * ε := by
            rw [hΦ_re]
            nlinarith [hwsum α]
        _ = (Φ g α).re + ε := by ring
    have hB_mul : B * (∑ j : Fin (N α),
        if 1 - t ≤ ‖b (z α i) (z α j)‖ then w α j * ‖P ((b (z α i) (z α j))⁻¹ • z α j)‖ ^ 2 else 0) ≤
        B * ((Φ g α).re + ε) :=
      mul_le_mul_of_nonneg_left hsum_le (le_of_lt hB)
    have hstep1' : t ^ k * ‖P (z α i)‖ ^ 2 ≤
        B * (∑ j : Fin (N α),
          if 1 - t ≤ ‖b (z α i) (z α j)‖ then w α j * ‖P ((b (z α i) (z α j))⁻¹ • z α j)‖ ^ 2 else 0) +
        α.2.1 := hstep1
    have hδα' : α.2.1 ≤ ε := hδα
    have hexp : B * ((Φ g α).re + ε) + ε + ε = B * (Φ g α).re + (B + 2) * ε := by ring
    change t ^ k * ‖P x‖ ^ 2 ≤ B * (Φ g α).re + (B + 2) * ε
    linarith
  have htend_rhs : Filter.Tendsto (fun α => B * (Φ g α).re + (B + 2) * ε)
      (𝒰 : Filter ι) (𝓝 (B * (L g).re + (B + 2) * ε)) :=
    (tendsto_const_nhds.mul (hL_re_tend g hg)).add tendsto_const_nhds
  have hfinal := ge_of_tendsto htend_rhs hcomb
  have hε_eq : (B + 2) * ε = ε₀ := mul_div_cancel₀ ε₀ (ne_of_gt hB2_pos)
  linarith
