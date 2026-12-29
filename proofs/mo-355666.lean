import OMAStatements.S_mo_355666

namespace OMA.P_mo_355666

open Filter Topology Asymptotics OMA.S_mo_355666

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {f : E → F} {f' : E →L[ℝ] F} {g : F → ℝ} {h : E → ℝ} {x v : E}

abbrev along (x : E) : Filter (E × ℝ) := 𝓝 x ×ˢ 𝓝[>] (0 : ℝ)

noncomputable abbrev quot (h : E → ℝ) (v : E) (p : E × ℝ) : ℝ := (h (p.1 + p.2 • v) - h p.1) / p.2

abbrev LocLip (h : E → ℝ) (x : E) : Prop := ∃ K : NNReal, ∃ s ∈ 𝓝 x, LipschitzOnWith K h s

lemma tendsto_add_smul (x v : E) :
    Tendsto (fun p : E × ℝ => p.1 + p.2 • v) (along x) (𝓝 x) := by
  have h : Tendsto Prod.snd (along x) (𝓝 0) := tendsto_snd.mono_right nhdsWithin_le_nhds
  simpa using tendsto_fst.add (h.smul_const v)

lemma isBounded_quot (hL : LocLip h x) :
    IsBoundedUnder (· ≤ ·) (along x) (quot h v) ∧ IsBoundedUnder (· ≥ ·) (along x) (quot h v) := by
  obtain ⟨K, s, hs, hL⟩ := hL
  refine isBoundedUnder_le_abs.1 ⟨K * ‖v‖, eventually_map.2 ?_⟩
  filter_upwards [tendsto_fst.eventually hs, (tendsto_add_smul x v).eventually hs,
    tendsto_snd.eventually self_mem_nhdsWithin] with p h1 h2 (h3 : 0 < p.2)
  rw [abs_div, abs_of_pos h3, div_le_iff₀ h3]
  exact (hL.norm_sub_le h2 h1).trans_eq (by simp [norm_smul, abs_of_pos h3]; ring)

lemma locally_lipschitz_comp (hf : HasStrictFDerivAt f f' x) (hg : LocLip g (f x)) :
    LocLip (g ∘ f) x := by
  obtain ⟨Kg, sg, hsg, hLg⟩ := hg
  obtain ⟨Kf, sf, hsf, hLf⟩ := hf.exists_lipschitzOnWith
  exact ⟨_, _, inter_mem hsf (hf.continuousAt.preimage_mem_nhds hsg),
    hLg.comp (hLf.mono Set.inter_subset_left) Set.inter_subset_right⟩

lemma tendsto_remainder_zero (hf : HasStrictFDerivAt f f' x) (hg : LocLip g (f x)) :
    Tendsto (fun p : E × ℝ => (g (f (p.1 + p.2 • v)) - g (f p.1 + p.2 • f' v)) / p.2)
      (along x) (𝓝 0) := by
  obtain ⟨K, s, hs, hL⟩ := hg
  have ho := hf.isLittleO.comp_tendsto ((tendsto_add_smul x v).prodMk_nhds tendsto_fst)
  simp only [Function.comp_def, add_sub_cancel_left, map_smul] at ho
  refine (IsBigO.trans_isLittleO (.of_bound K ?_) <| ho.trans_isBigO <| isBigO_of_le' _ fun p =>
    (norm_smul p.2 v).trans_le (mul_comm _ _).le).tendsto_div_nhds_zero
  filter_upwards [(hf.continuousAt.tendsto.comp (tendsto_add_smul x v)).eventually hs,
    ((tendsto_add_smul (f x) (f' v)).comp ((hf.continuousAt.tendsto.comp tendsto_fst).prodMk
      tendsto_snd)).eventually hs] with p h1 h2
  rw [sub_sub]
  exact hL.norm_sub_le h1 h2

lemma clarkeDeriv_comp_le (hf : HasStrictFDerivAt f f' x) (hg : LocLip g (f x)) :
    clarkeDeriv (g ∘ f) x v ≤ clarkeDeriv g (f x) (f' v) := by
  refine le_of_forall_pos_le_add fun ε hε =>
    limsup_le_of_le (isBounded_quot (locally_lipschitz_comp hf hg)).2.isCoboundedUnder_le ?_
  have h1 := ((hf.continuousAt.tendsto.comp tendsto_fst).prodMk tendsto_snd).eventually
    (eventually_lt_of_limsup_lt (lt_add_of_pos_right (clarkeDeriv g (f x) (f' v)) (half_pos hε))
      (isBounded_quot hg).1)
  filter_upwards [h1, (tendsto_remainder_zero (v := v) hf hg).eventually_lt_const (half_pos hε)]
    with p hp1 hp2
  dsimp [quot] at hp1 ⊢
  rw [← sub_add_sub_cancel _ (g (f p.1 + p.2 • f' v)), add_div]
  linarith

lemma clarkeDeriv_add_neg_nonneg (hL : LocLip h x) :
    0 ≤ clarkeDeriv h x v + clarkeDeriv h x (-v) := by
  by_contra! hneg
  have hδ := half_pos (neg_pos.2 hneg)
  have h1 := eventually_lt_of_limsup_lt (lt_add_of_pos_right (clarkeDeriv h x v) hδ)
    (isBounded_quot hL).1
  have h2 := ((tendsto_add_smul x v).prodMk tendsto_snd).eventually
    (eventually_lt_of_limsup_lt (lt_add_of_pos_right (clarkeDeriv h x (-v)) hδ)
      (isBounded_quot hL).1)
  obtain ⟨p, hp1, hp2⟩ := (h1.and h2).exists
  dsimp [quot] at hp1 hp2
  rw [smul_neg, add_neg_cancel_right, ← neg_sub, neg_div] at hp2
  linarith

lemma clarkeDeriv_comp_eq_of_regular (hf : HasStrictFDerivAt f f' x) (hg : LocLip g (f x))
    (hreg : Tendsto (fun t : ℝ => (g (f x + t • f' v) - g (f x)) / t) (𝓝[>] (0 : ℝ))
      (𝓝 (clarkeDeriv g (f x) (f' v)))) :
    clarkeDeriv (g ∘ f) x v = clarkeDeriv g (f x) (f' v) := by
  refine le_antisymm (clarkeDeriv_comp_le hf hg) ?_
  have hray : Tendsto (fun t : ℝ => (x, t)) (𝓝[>] (0 : ℝ)) (along x) :=
    tendsto_const_nhds.prodMk tendsto_id
  have ht := hreg.add ((tendsto_remainder_zero (v := v) hf hg).comp hray)
  simp only [Function.comp_def, ← add_div, sub_add_sub_cancel', add_zero] at ht
  rw [← ht.limsup_eq]
  exact hray.limsup_comp_le_limsup (u := quot (g ∘ f) v) ht.isCoboundedUnder_le
    (isBounded_quot (locally_lipschitz_comp hf hg)).1

end OMA.P_mo_355666

open OMA.P_mo_355666 OMA.S_mo_355666 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_355666.main := by
  refine ⟨fun f f' g x v hf hg => ?_, ?_⟩
  · have hneg := clarkeDeriv_comp_le (v := -v) hf hg
    rw [map_neg] at hneg
    exact ⟨by linarith [clarkeDeriv_add_neg_nonneg (v := v) (locally_lipschitz_comp hf hg)],
      clarkeDeriv_comp_le hf hg, clarkeDeriv_comp_eq_of_regular hf hg⟩
  · let g : ℝ × ℝ → ℝ := fun z => min ‖z.1‖ ‖z.2‖
    have hg : LipschitzWith _ g := (lipschitzWith_one_norm.comp .prod_fst).min
      (lipschitzWith_one_norm.comp .prod_snd)
    refine ⟨_, _, g, 0, 1, _, (ContinuousLinearMap.inl ℝ ℝ ℝ).hasStrictFDerivAt, hg, ?_⟩
    have h1 : Tendsto (fun t : ℝ => quot g (1, 0) ((0, t), t)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      refine tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) => ?_)
      simp [quot, g, abs_of_pos ht, ht.le, ht.ne']
    have hpath : Tendsto (fun t : ℝ => (((0 : ℝ), t), t)) (𝓝[>] (0 : ℝ)) (along (0, 0)) :=
      ((Continuous.tendsto' (by fun_prop) _ _ rfl).mono_left nhdsWithin_le_nhds).prodMk tendsto_id
    refine lt_of_eq_of_lt (b := 0) (by simp [clarkeDeriv, g, limsup_const]) <|
      one_pos.trans_le <| h1.limsup_eq.symm.trans_le <|
        hpath.limsup_comp_le_limsup (u := quot g (1, 0)) h1.isCoboundedUnder_le ?_
    exact (isBounded_quot ⟨_, _, univ_mem, hg.lipschitzOnWith⟩).1
