import OMAStatements.S_mo_295569_c2

namespace OMA.P_mo_295569_c2

open scoped Manifold ContDiff Topology
open Filter Set

abbrev V := ℝ × (ℝ × ℝ)

noncomputable def eps (n : ℤ) : ℝ := 1 / ((n : ℝ) + 1 / 2)

noncomputable def q (n : ℤ) : ℝ × ℝ := TopologicalSpace.denseSeq (ℝ × ℝ) (Nat.unpair n.toNat).1

noncomputable def a (n : ℤ) : V := ((q n).1 - n, (eps n, (q n).2))

lemma half_ne (n : ℤ) : (n : ℝ) + 1 / 2 ≠ 0 := by
  intro h
  have h2 : ((2 * n + 1 : ℤ) : ℝ) = 0 := by push_cast; linarith
  have h3 : 2 * n + 1 = 0 := by exact_mod_cast h2
  omega

lemma eps_ne (n : ℤ) : eps n ≠ 0 := by
  unfold eps
  exact one_div_ne_zero (half_ne n)

lemma eps_inv (n : ℤ) : 1 / eps n - 1 / 2 = n := by
  unfold eps
  rw [one_div_one_div]; ring

lemma round_near {s : ℝ} {n : ℤ} (h : |s - n| < 1 / 2) : round s = n := by
  rw [round_eq, Int.floor_eq_iff]
  rw [abs_lt] at h
  constructor <;> linarith [h.1, h.2]

lemma exists_h : ∃ h : ℝ → V, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, V) ∞ h ∧
    ∀ (t : ℝ) (n : ℤ), |t - n| < 1 / 4 → h t = a n := by
  obtain ⟨g, hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const (n := (⊤ : ℕ∞))
    (I := 𝓘(ℝ, ℝ)) (M := ℝ) (F := V)
    (t := fun t => {c | ∀ n : ℤ, |t - n| < 1 / 4 → c = a n})
    (by
      intro t c hc d hd x y hx hy hxy n hn
      rw [hc n hn, hd n hn, ← add_smul, hxy, one_smul])
    (by
      intro t
      refine ⟨a (round t), ?_⟩
      filter_upwards [Metric.ball_mem_nhds t (show (0 : ℝ) < 1 / 4 by norm_num)] with y hy n hn
      rw [round_near (n := n)]
      rw [Metric.mem_ball, Real.dist_eq] at hy
      rw [abs_lt] at *
      constructor <;> linarith [hy.1, hy.2, hn.1, hn.2])
  exact ⟨g, g.contMDiff, fun t n h => hg t n h⟩

def U : TopologicalSpace.Opens ℝ where
  carrier := {t | ∃ n : ℤ, |t - n| < 1 / 4}
  is_open' := by
    have : {t : ℝ | ∃ n : ℤ, |t - n| < 1 / 4} = ⋃ n : ℤ, {t : ℝ | |t - n| < 1 / 4} := by
      ext; simp
    rw [this]
    exact isOpen_iUnion fun n => isOpen_lt (by fun_prop) continuous_const

noncomputable def r (v : V) : ℝ := v.1 - (a (round (1 / v.2.1 - 1 / 2))).1

lemma r_cont (v : V) (n : ℤ) (hv : v.2.1 = eps n) : ContinuousAt r v := by
  have h1 : ContinuousAt (fun v : V => 1 / v.2.1 - 1 / 2) v := by
    have : v.2.1 ≠ 0 := by rw [hv]; exact eps_ne n
    fun_prop (disch := assumption)
  have h2 : ∀ᶠ w in 𝓝 v, round (1 / w.2.1 - 1 / 2) = n := by
    have h3 := h1.eventually (Metric.ball_mem_nhds _ (show (0 : ℝ) < 1 / 2 by norm_num))
    filter_upwards [h3] with w hw
    apply round_near
    simp only [hv, eps_inv] at hw
    rwa [Real.dist_eq] at hw
  have h4 : ContinuousAt (fun w : V => w.1 - (a n).1) v := by fun_prop
  refine h4.congr ?_
  filter_upwards [h2] with w hw
  simp only [r, hw]

lemma closure_plane (y z : ℝ) : ((y, (0, z)) : V) ∈
    closure (range fun n : ℤ => (((q n).1, (eps n, (q n).2)) : V)) := by
  rw [Metric.mem_closure_range_iff]
  intro e he
  obtain ⟨k, hk⟩ := (TopologicalSpace.denseRange_denseSeq (ℝ × ℝ)).exists_dist_lt (y, z) he
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt he
  refine ⟨(Nat.pair k (j + 1) : ℕ), ?_⟩
  have hq : q (Nat.pair k (j + 1) : ℕ) = TopologicalSpace.denseSeq (ℝ × ℝ) k := by
    simp [q]
  rw [hq]
  rw [Prod.dist_eq, max_lt_iff] at hk ⊢
  refine ⟨hk.1, ?_⟩
  rw [Prod.dist_eq, max_lt_iff]
  refine ⟨?_, hk.2⟩
  have hjk : ((j + 1 : ℕ) : ℝ) ≤ (Nat.pair k (j + 1) : ℕ) := by
    exact_mod_cast Nat.right_le_pair k (j + 1)
  push_cast at hjk
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  simp only [eps, Real.dist_eq, zero_sub, abs_neg, Int.cast_natCast]
  rw [abs_of_nonneg (by positivity)]
  refine lt_of_le_of_lt ?_ hj
  apply one_div_le_one_div_of_le (by positivity)
  linarith

lemma smooth_near {h : ℝ → V}
    (hh : ∀ (t : ℝ) (n : ℤ), |t - n| < 1 / 4 → h t = a n)
    (hc : Continuous h) :
    Manifold.IsSmoothEmbedding 𝓘(ℝ, ℝ) 𝓘(ℝ, V) ∞ (fun x : U => h x + ((x : ℝ), (0, 0))) := by
  have hcf : Continuous (fun x : U => h x + ((x : ℝ), ((0 : ℝ), (0 : ℝ)))) := by fun_prop
  have hr : ∀ x : U, r (h x + ((x : ℝ), (0, 0))) = x := by
    rintro ⟨x, n, hn⟩
    simp only [hh x n hn, r, a, Prod.fst_add, Prod.snd_add, add_zero, eps_inv, round_intCast]
    ring
  constructor
  · refine ⟨ℝ × ℝ, inferInstance, inferInstance, ?_⟩
    rintro ⟨x, n, hn⟩
    let s : Set U := {t : U | |(t : ℝ) - n| < 1 / 4}
    have hs : IsOpen s := isOpen_lt (by fun_prop) continuous_const
    refine Manifold.IsImmersionAtOfComplement.mk_of_continuousAt hcf.continuousAt
      (ContinuousLinearEquiv.refl ℝ V)
      ((chartAt ℝ (⟨x, n, hn⟩ : U)).restr s)
      (Homeomorph.addRight (-(a n))).toOpenPartialHomeomorph ?_ ?_ ?_ ?_ ?_
    · rw [OpenPartialHomeomorph.restr_source, hs.interior_eq]
      exact ⟨mem_chart_source _ _, hn⟩
    · simp
    · exact restr_mem_maximalAtlas _ (IsManifold.chart_mem_maximalAtlas _) hs
    · apply StructureGroupoid.mem_maximalAtlas_of_mem_groupoid
      rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
      simp only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
        Function.id_comp, Function.comp_id, preimage_id, range_id, inter_univ]
      constructor
      · exact (contDiff_id.add contDiff_const : ContDiff ℝ ∞ fun v : V => v + -(a n)).contDiffOn
      · exact (contDiff_id.add contDiff_const : ContDiff ℝ ∞ fun v : V => v + - -(a n)).contDiffOn
    · intro u hu
      simp [TopologicalSpace.Opens.chartAt_eq, hs.interior_eq] at hu ⊢
      obtain ⟨hu1, hu2⟩ := hu
      have hw := OpenPartialHomeomorph.right_inv _ hu1
      rw [OpenPartialHomeomorph.subtypeRestr_coe] at hw
      simp only [Set.domRestrict_apply, chartAt_self_eq, OpenPartialHomeomorph.refl_apply] at hw
      rw [hh _ n hu2, chartAt_self_eq]
      generalize ((OpenPartialHomeomorph.refl ℝ).subtypeRestr _).symm u = w at hw ⊢
      have hw' : (w : ℝ) = u := hw
      rw [hw']
      simp
  · constructor
    · rw [Topology.isInducing_iff_nhds]
      intro x
      apply le_antisymm
      · rw [← map_le_iff_le_comap]; exact hcf.continuousAt
      · rw [nhds_subtype_eq_comap, ← map_le_iff_le_comap]
        obtain ⟨n, hn⟩ := x.2
        have h1 : ContinuousAt r (h x + ((x : ℝ), ((0 : ℝ), (0 : ℝ)))) :=
          r_cont _ n (by simp [hh x n hn, a])
        have h2 := h1.tendsto.comp
          (tendsto_comap (f := (fun x : U => h x + ((x : ℝ), ((0 : ℝ), (0 : ℝ))))))
        rw [hr x] at h2
        refine Tendsto.congr (fun y => ?_) h2
        exact hr y
    · intro x y hxy
      apply Subtype.ext
      rw [← hr x, ← hr y]
      exact congrArg r hxy

lemma no_embedding (g : ℝ → V) (hg : Topology.IsEmbedding g)
    (hgn : ∀ n : ℤ, g n = ((q n).1, (eps n, (q n).2))) : False := by
  have hc : Continuous fun t => (g t).2.1 := by
    have := hg.continuous; fun_prop
  have h0 : (0 : ℝ) ∈ Icc ((g ((-1 : ℤ) : ℝ)).2.1) ((g ((0 : ℤ) : ℝ)).2.1) := by
    rw [hgn, hgn]; norm_num [eps]
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc (by norm_num) hc.continuousOn h0
  have h1 : g t ∈ closure (g '' range ((↑) : ℤ → ℝ)) := by
    have := closure_plane (g t).1 (g t).2.2
    rw [← range_comp]
    have e : (g ∘ ((↑) : ℤ → ℝ)) = fun n : ℤ => (((q n).1, (eps n, (q n).2)) : V) := by
      funext n; exact hgn n
    rw [e]
    convert this using 1
    exact Prod.ext rfl (Prod.ext ht rfl)
  have h2 : t ∈ closure (range ((↑) : ℤ → ℝ)) := by
    rw [hg.isInducing.closure_eq_preimage_closure_image]; exact h1
  rw [Int.isClosedEmbedding_coe_real.isClosed_range.closure_eq] at h2
  obtain ⟨n, rfl⟩ := h2
  simp only [hgn] at ht
  exact eps_ne n ht

end OMA.P_mo_295569_c2

open scoped Manifold ContDiff in
open OMA.P_mo_295569_c2 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_295569_c2.main) := by
  intro H
  obtain ⟨h, hs, hh⟩ := exists_h
  have hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, V) ∞ (fun t : ℝ => h t + (t, ((0 : ℝ), (0 : ℝ)))) := by
    rw [contMDiff_iff_contDiff] at hs ⊢
    fun_prop
  obtain ⟨g, hg, -, hgA⟩ := H ℝ V ℝ V (by simp) (Set.range ((↑) : ℤ → ℝ))
    Int.isClosedEmbedding_coe_real.isClosed_range _ hf
    ⟨U, by rintro _ ⟨n, rfl⟩; exact ⟨n, by simp⟩, smooth_near hh hs.continuous⟩
  refine no_embedding g hg.isEmbedding fun n => ?_
  rw [hgA ⟨n, rfl⟩]
  simp [hh n n (by simp), a]
