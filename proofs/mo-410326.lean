import OMAStatements.S_mo_410326

open Set Metric
open scoped ContDiff Topology

namespace OMA.S_mo_410326

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {K : Set E}

/-- 以 c 为原点，Minkowski 泛函在边界上恒为 1，故重标度同胚在边界上
恰好是通常的径向投影。 -/
private theorem radial (hK : Convex ℝ K) (hk : IsCompact K) {c : E} (hc : c ∈ interior K) :
    ∃ e : ↥(frontier K) ≃ₜ ↥(sphere (0 : E) 1),
      ∀ x : frontier K, (e x : E) = NormedSpace.normalize ((x : E) - c) := by
  let T := Homeomorph.addRight c
  let S := T ⁻¹' K
  have hs : Convex ℝ S := hK.translate_preimage_left c
  have hs₀ : S ∈ 𝓝 (0 : E) := by
    rw [← mem_interior_iff_mem_nhds, ← T.preimage_interior]
    change (0 : E) + c ∈ interior K
    rwa [zero_add]
  have hsb := NormedSpace.isVonNBounded_of_isBounded ℝ
    (T.isCompact_preimage.mpr hk).isBounded
  have hfront (x : E) : gauge S (x - c) = 1 ↔ x ∈ frontier K := by
    rw [gauge_eq_one_iff_mem_frontier hs hs₀, ← T.preimage_frontier]
    change x - c + c ∈ frontier K ↔ _
    rw [sub_add_cancel]
  have hb₀ : ball (0 : E) 1 ∈ 𝓝 (0 : E) := ball_mem_nhds _ one_pos
  have hbb := NormedSpace.isVonNBounded_ball ℝ E 1
  let e := (Homeomorph.subRight c).trans
    (gaugeRescaleHomeomorph S (ball (0 : E) 1) hs hs₀ hsb
      (convex_ball _ _) hb₀ hbb)
  have he : frontier K = e ⁻¹' sphere (0 : E) 1 := by
    ext x
    rw [mem_preimage, mem_sphere_zero_iff_norm, ← gauge_unit_ball, ← hfront x]
    change gauge S (x - c) = 1 ↔
      gauge (ball (0 : E) 1) (gaugeRescale S (ball 0 1) (x - c)) = 1
    rw [gauge_gaugeRescale S (absorbent_nhds_zero hb₀) hbb]
  refine ⟨e.sets he, fun x => ?_⟩
  change gaugeRescale S (ball (0 : E) 1) ((x : E) - c) = _
  rw [gaugeRescale_def, (hfront x).mpr x.property, gauge_unit_ball, one_div]
  rfl

/-- 从内部的严格分离得到一个包含整个凸片的支撑超平面。 -/
private theorem supportPlane (hK : Convex ℝ K) (hi : (interior K).Nonempty)
    {σ : Set E} (hσ : Convex ℝ σ) (hs : σ ⊆ frontier K) :
    ∃ (L : E →L[ℝ] ℝ) (r : ℝ), (∀ z ∈ interior K, L z < r) ∧ ∀ x ∈ σ, L x = r := by
  have hd : Disjoint (interior K) σ :=
    Set.disjoint_left.mpr fun _ hz hx => (hs hx).2 hz
  obtain ⟨L, r, hlt, hge⟩ := geometric_hahn_banach_open hK.interior isOpen_interior hσ hd
  refine ⟨L, r, hlt, fun x hx => le_antisymm ?_ (hge x hx)⟩
  have hx' : x ∈ closure (interior K) := by
    rw [hK.closure_interior_eq_closure_of_nonempty_interior hi]
    exact (hs hx).1
  exact le_on_closure (fun y hy => (hlt y hy).le) L.continuous.continuousOn
    continuousOn_const hx'

/-- 光线与支撑超平面的交点公式。 -/
private theorem recover (L : E →L[ℝ] ℝ) {r : ℝ} {z x : E} (hz : L z < r) (hx : L x = r) :
    L (NormedSpace.normalize (x - z)) ≠ 0 ∧
    z + ((r - L z) / L (NormedSpace.normalize (x - z))) • NormedSpace.normalize (x - z) = x := by
  have hn : x - z ≠ 0 := sub_ne_zero.mpr (fun h => hz.ne (h ▸ hx))
  have hn' := (norm_pos_iff.mpr hn).ne'
  have he : L (NormedSpace.normalize (x - z)) = ‖x - z‖⁻¹ * (r - L z) := by
    rw [NormedSpace.normalize, map_smul, smul_eq_mul, map_sub, hx]
  have hne : L (NormedSpace.normalize (x - z)) ≠ 0 := by
    rw [he]
    exact mul_ne_zero (inv_ne_zero hn') (sub_pos.mpr hz).ne'
  have hr : (r - L z) / L (NormedSpace.normalize (x - z)) = ‖x - z‖ := by
    rw [div_eq_iff hne, he, ← mul_assoc, mul_inv_cancel₀ hn', one_mul]
  exact ⟨hne, by rw [hr, NormedSpace.norm_smul_normalize, add_sub_cancel]⟩

end OMA.S_mo_410326

open OMA.S_mo_410326

theorem OMA.solution : type_of% @OMA.S_mo_410326.main := by
  intro E _ _ K hK hk a ha b hb c F
  have hc : ∀ t ∈ Icc (0 : ℝ) 1, c t ∈ interior K := by
    intro t ht
    exact hK.interior ha hb (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have dc : ContDiff ℝ ∞ c := by
    unfold c
    fun_prop
  have dF : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ frontier K, ContDiffAt ℝ ∞ F (t, x) := by
    intro t ht x hx
    have hn : x - c t ≠ 0 := sub_ne_zero.mpr (fun h => hx.2 (h.symm ▸ hc t ht))
    have hd : ContDiffAt ℝ ∞ (fun p : ℝ × E => p.2 - c p.1) (t, x) :=
      contDiffAt_snd.sub (dc.contDiffAt.comp _ contDiffAt_fst)
    exact ((hd.norm ℝ hn).inv (norm_ne_zero_iff.mpr hn)).smul hd
  refine ⟨?_, dF, ?_⟩
  · choose e he using fun t : unitInterval => radial hK hk (hc t t.property)
    let P := Equiv.prodCongrRight fun t : unitInterval => (e t).toEquiv
    have : CompactSpace ↥(frontier K) := isCompact_iff_compactSpace.mp
      (hk.of_isClosed_subset isClosed_frontier hk.isClosed.frontier_subset)
    have hP : Continuous P := by
      refine continuous_fst.prodMk ?_
      apply Topology.IsInducing.subtypeVal.continuous_iff.mpr
      change Continuous (fun p : unitInterval × ↥(frontier K) => (e p.1 p.2 : E))
      simp_rw [he]
      have hi : Continuous (fun p : unitInterval × ↥(frontier K) => ((p.1 : ℝ), (p.2 : E))) :=
        (continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd)
      exact continuous_iff_continuousAt.mpr fun p =>
        (dF p.1 p.1.property p.2 p.2.property).continuousAt.comp_of_eq
          (hi.continuousAt (x := p)) rfl
    exact ⟨hP.homeoOfEquivCompactToT2, fun t x => ⟨rfl, he t x⟩⟩
  · intro σ hσ hs
    obtain ⟨L, r, hlt, he⟩ := supportPlane hK ⟨a, ha⟩ hσ hs
    refine ⟨L, r, hlt, he, ?_⟩
    intro G t ht x hx
    obtain ⟨hne, hrec⟩ := recover L (hlt _ (hc t ht)) hx
    refine ⟨?_, hrec⟩
    have d : ContDiffAt ℝ ∞ (fun p : ℝ × E => c p.1) (t, F (t, x)) :=
      dc.contDiffAt.comp _ contDiffAt_fst
    exact d.add (((contDiffAt_const.sub (L.contDiff.contDiffAt.comp _ d)).div
      (L.contDiff.contDiffAt.comp _ contDiffAt_snd) hne).smul contDiffAt_snd)
