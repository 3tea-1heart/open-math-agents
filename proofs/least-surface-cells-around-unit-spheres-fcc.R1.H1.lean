import OMAReductions.R_least_surface_cells_around_unit_spheres_fcc_R1

-- Proof of least-surface-cells-around-unit-spheres-fcc.R1.H1
-- Credit: @GusEllerm

namespace FCCIso

open OMA.S_least_surface_cells_around_unit_spheres_fcc
open MeasureTheory Set Filter
open scoped ENNReal Topology

noncomputable def mk3 (a b c : ℝ) : E3 := WithLp.toLp 2 ![a, b, c]

@[simp] lemma mk3_0 (a b c : ℝ) : mk3 a b c 0 = a := rfl
@[simp] lemma mk3_1 (a b c : ℝ) : mk3 a b c 1 = b := rfl
@[simp] lemma mk3_2 (a b c : ℝ) : mk3 a b c 2 = c := rfl

lemma mk3_eta (x : E3) : mk3 (x 0) (x 1) (x 2) = x := by
  ext i; fin_cases i <;> rfl

lemma norm_sq_mk3 (a b c : ℝ) : ‖mk3 a b c‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_three, mk3]

lemma mk3_add_single_0 (a b c t : ℝ) :
    mk3 (a + t) b c = mk3 a b c + t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
  ext i; fin_cases i <;> simp [mk3]

lemma mk3_add_single_1 (a b c t : ℝ) :
    mk3 a (b + t) c = mk3 a b c + t • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := by
  ext i; fin_cases i <;> simp [mk3]

lemma mk3_add_single_2 (a b c t : ℝ) :
    mk3 a b (c + t) = mk3 a b c + t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
  ext i; fin_cases i <;> simp [mk3]

lemma hasDerivAt_mk3_0 (b c a : ℝ) :
    HasDerivAt (fun t => mk3 t b c) (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) a := by
  have h1 : HasDerivAt (fun t : ℝ => mk3 a b c + (t - a) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
      (1 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) a := by
    simpa using ((hasDerivAt_id a).sub_const a).smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
      |>.const_add (mk3 a b c)
  rw [one_smul] at h1
  refine h1.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [← mk3_add_single_0, add_sub_cancel]

lemma hasDerivAt_mk3_1 (a c b : ℝ) :
    HasDerivAt (fun t => mk3 a t c) (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) b := by
  have h1 : HasDerivAt (fun t : ℝ => mk3 a b c + (t - b) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
      (1 • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) b := by
    simpa using ((hasDerivAt_id b).sub_const b).smul_const (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
      |>.const_add (mk3 a b c)
  rw [one_smul] at h1
  refine h1.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [← mk3_add_single_1, add_sub_cancel]

lemma hasDerivAt_mk3_2 (a b c : ℝ) :
    HasDerivAt (fun t => mk3 a b t) (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) c := by
  have h1 : HasDerivAt (fun t : ℝ => mk3 a b c + (t - c) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
      (1 • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) c := by
    simpa using ((hasDerivAt_id c).sub_const c).smul_const (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
      |>.const_add (mk3 a b c)
  rw [one_smul] at h1
  refine h1.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [← mk3_add_single_2, add_sub_cancel]

lemma continuous_mk3 : Continuous (fun p : ℝ × ℝ × ℝ => mk3 p.1 p.2.1 p.2.2) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp ?_
  rw [continuous_pi_iff]
  intro i
  fin_cases i
  · exact continuous_fst
  · exact continuous_fst.comp continuous_snd
  · exact continuous_snd.comp continuous_snd

lemma fderiv_apply_mk3 {u : E3 → ℝ} {x : E3} (a b c : ℝ) :
    fderiv ℝ u x (mk3 a b c) =
      fderiv ℝ u x (EuclideanSpace.single 0 1) * a +
      fderiv ℝ u x (EuclideanSpace.single 1 1) * b +
      fderiv ℝ u x (EuclideanSpace.single 2 1) * c := by
  have h : mk3 a b c =
      a • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
      b • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
      c • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
    ext i; fin_cases i <;> simp [mk3]
  rw [h, map_add, map_add, map_smul, map_smul, map_smul]
  simp only [smul_eq_mul]
  ring

noncomputable def e3MeasEquiv : (ℝ × ℝ × ℝ) ≃ᵐ E3 :=
  ((MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
      (MeasurableEquiv.finTwoArrow (α := ℝ)).symm).trans
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm).trans
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))

lemma e3MeasEquiv_apply (p : ℝ × ℝ × ℝ) : e3MeasEquiv p = mk3 p.1 p.2.1 p.2.2 := by
  ext i; fin_cases i <;> rfl

lemma volume_preserving_e3MeasEquiv :
    MeasurePreserving e3MeasEquiv volume volume := by
  unfold e3MeasEquiv
  refine (PiLp.volume_preserving_toLp (Fin 3)).comp ?_
  refine (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm.comp ?_
  exact (MeasurePreserving.id volume).prod
    (MeasureTheory.volume_preserving_finTwoArrow ℝ).symm

lemma integral_e3_eq_box {f : E3 → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hf_cont : Continuous f)
    (hf_supp : ∀ x : E3, (∃ i : Fin 3, R ≤ |x i|) → f x = 0) :
    ∫ x : E3, f x = ∫ a in (-R)..R, ∫ b in (-R)..R, ∫ c in (-R)..R, f (mk3 a b c) := by
  let I : Set ℝ := Ioc (-R) R
  let B3 : Set (ℝ × ℝ × ℝ) := I ×ˢ (I ×ˢ I)
  have hmp := volume_preserving_e3MeasEquiv
  have h1 : ∫ x : E3, f x = ∫ p : ℝ × ℝ × ℝ, f (e3MeasEquiv p) :=
    (hmp.integral_comp' f).symm
  have hzero : ∀ p : ℝ × ℝ × ℝ, p ∉ B3 → f (e3MeasEquiv p) = 0 := by
    intro ⟨a, b, c⟩ hp
    rw [e3MeasEquiv_apply]
    apply hf_supp
    have hnot : ¬ (a ∈ I ∧ b ∈ I ∧ c ∈ I) := fun h => hp ⟨h.1, h.2.1, h.2.2⟩
    by_cases ha : a ∈ I
    · by_cases hb : b ∈ I
      · have hc : c ∉ I := fun h => hnot ⟨ha, hb, h⟩
        refine ⟨2, ?_⟩
        simp only [mk3_2]
        rcases le_or_gt c (-R) with hle | hgt
        · rw [abs_of_nonpos (by linarith)]; linarith
        · have : R < c := lt_of_not_ge (fun h => hc ⟨hgt, h⟩)
          rw [abs_of_nonneg (by linarith)]; linarith
      · refine ⟨1, ?_⟩
        simp only [mk3_1]
        rcases le_or_gt b (-R) with hle | hgt
        · rw [abs_of_nonpos (by linarith)]; linarith
        · have : R < b := lt_of_not_ge (fun h => hb ⟨hgt, h⟩)
          rw [abs_of_nonneg (by linarith)]; linarith
    · refine ⟨0, ?_⟩
      simp only [mk3_0]
      rcases le_or_gt a (-R) with hle | hgt
      · rw [abs_of_nonpos (by linarith)]; linarith
      · have : R < a := lt_of_not_ge (fun h => ha ⟨hgt, h⟩)
        rw [abs_of_nonneg (by linarith)]; linarith
  have h2 : ∫ p : ℝ × ℝ × ℝ, f (e3MeasEquiv p) = ∫ p in B3, f (e3MeasEquiv p) :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero hzero).symm
  have hprod : (volume : Measure (ℝ × ℝ × ℝ)).restrict B3 =
      (volume.restrict I).prod ((volume.restrict I).prod (volume.restrict I)) := by
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod, ← Measure.prod_restrict, ← Measure.prod_restrict]
  have hcont_p : Continuous (fun p : ℝ × ℝ × ℝ => f (e3MeasEquiv p)) := by
    have : (fun p : ℝ × ℝ × ℝ => f (e3MeasEquiv p)) = fun p => f (mk3 p.1 p.2.1 p.2.2) := by
      ext p; rw [e3MeasEquiv_apply]
    rw [this]
    exact hf_cont.comp continuous_mk3
  have hint_B3 : Integrable (fun p : ℝ × ℝ × ℝ => f (e3MeasEquiv p)) ((volume : Measure (ℝ × ℝ × ℝ)).restrict B3) := by
    have hK : IsCompact (Icc (-R) R ×ˢ (Icc (-R) R ×ˢ Icc (-R) R)) :=
      isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
    have hsub : B3 ⊆ Icc (-R) R ×ˢ (Icc (-R) R ×ˢ Icc (-R) R) :=
      Set.prod_mono Ioc_subset_Icc_self (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    exact (hcont_p.continuousOn.integrableOn_compact hK).mono_set hsub
  rw [h1, h2, hprod]
  rw [MeasureTheory.integral_prod _ (by rwa [← hprod])]
  rw [intervalIntegral.integral_of_le (by linarith)]
  congr 1; ext a
  have hint_a : Integrable (fun q : ℝ × ℝ => f (e3MeasEquiv (a, q)))
      ((volume.restrict I).prod (volume.restrict I)) := by
    have hc2 : Continuous (fun q : ℝ × ℝ => f (e3MeasEquiv (a, q))) :=
      hcont_p.comp (continuous_const.prodMk continuous_id)
    have hK2 : IsCompact (Icc (-R) R ×ˢ Icc (-R) R) := isCompact_Icc.prod isCompact_Icc
    have hsub2 : I ×ˢ I ⊆ Icc (-R) R ×ˢ Icc (-R) R :=
      Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
    have hrest : (volume.restrict I).prod (volume.restrict I) =
        (volume : Measure (ℝ × ℝ)).restrict (I ×ˢ I) := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    rw [hrest]
    exact (hc2.continuousOn.integrableOn_compact hK2).mono_set hsub2
  rw [MeasureTheory.integral_prod _ hint_a]
  rw [intervalIntegral.integral_of_le (by linarith)]
  congr 1; ext b
  rw [intervalIntegral.integral_of_le (by linarith)]
  congr 1; ext c
  rw [e3MeasEquiv_apply]

lemma continuous_box_integral_swap {a b : ℝ} (hab : a ≤ b) {H : ℝ → ℝ → ℝ}
    (hH : ContinuousOn (fun p : ℝ × ℝ => H p.1 p.2) (Icc a b ×ˢ Icc a b)) :
    ∫ x in a..b, ∫ y in a..b, H x y = ∫ y in a..b, ∫ x in a..b, H x y := by
  simp only [intervalIntegral.integral_of_le hab]
  have hint : Integrable (Function.uncurry H) ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc a b))) := by
    have hrest : (volume.restrict (Ioc a b)).prod (volume.restrict (Ioc a b)) =
        (volume : Measure (ℝ × ℝ)).restrict (Ioc a b ×ˢ Ioc a b) := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    rw [hrest]
    exact (hH.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  exact MeasureTheory.integral_integral_swap hint

lemma continuous_param_intervalIntegral {α : Type*} [TopologicalSpace α]
    [FirstCountableTopology α] [T2Space α]
    {a b : ℝ} (hab : a ≤ b) {H : α → ℝ → ℝ}
    (hH : Continuous (fun p : α × ℝ => H p.1 p.2)) :
    Continuous (fun x => ∫ y in a..b, H x y) := by
  rw [continuous_iff_seqContinuous]
  intro u x hx
  simp only [Function.comp_def, intervalIntegral.integral_of_le hab]
  have hK' : IsCompact (insert x (Set.range u) ×ˢ Icc a b) :=
    hx.isCompact_insert_range.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hK'.exists_bound_of_continuousOn hH.continuousOn
  refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ => C) ?_ ?_ ?_ ?_
  · intro n
    exact (hH.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact integrable_const C
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    exact hC (u n, y) ⟨Or.inr (Set.mem_range_self n), Ioc_subset_Icc_self hy⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y _
    exact (hH.continuousAt (x := (x, y))).tendsto.comp (hx.prodMk_nhds tendsto_const_nhds)

lemma continuousOn_param_intervalIntegral {α : Type*} [TopologicalSpace α]
    [FirstCountableTopology α] [T2Space α] {s : Set α}
    {a b : ℝ} (hab : a ≤ b) {H : α → ℝ → ℝ}
    (hH : ContinuousOn (fun p : α × ℝ => H p.1 p.2) (s ×ˢ Icc a b)) :
    ContinuousOn (fun x => ∫ y in a..b, H x y) s := by
  rw [continuousOn_iff_continuous_domRestrict]
  let H' : s → ℝ → ℝ := fun x y => H x.1 (max a (min b y))
  have hH'_cont : Continuous (fun p : s × ℝ => H' p.1 p.2) := by
    have hmap : Continuous (fun p : s × ℝ => (p.1.1, max a (min b p.2))) :=
      (continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_const.max (continuous_const.min continuous_snd))
    have hmem : ∀ p : s × ℝ, (p.1.1, max a (min b p.2)) ∈ s ×ˢ Icc a b := fun p =>
      ⟨p.1.2, le_max_left _ _, max_le hab (min_le_left _ _)⟩
    exact hH.comp_continuous hmap hmem
  have hc := continuous_param_intervalIntegral hab hH'_cont
  refine hc.congr fun x => ?_
  refine intervalIntegral.integral_congr fun y hy => ?_
  rw [uIcc_of_le hab] at hy
  dsimp only [H']
  rw [min_eq_right hy.2, max_eq_right hy.1]

lemma box3_swap_bc {a b : ℝ} (hab : a ≤ b) {H : ℝ → ℝ → ℝ → ℝ}
    (hH : ContinuousOn (fun p : ℝ × ℝ × ℝ => H p.1 p.2.1 p.2.2) (Icc a b ×ˢ (Icc a b ×ˢ Icc a b))) :
    ∫ x in a..b, ∫ y in a..b, ∫ z in a..b, H x y z =
      ∫ x in a..b, ∫ z in a..b, ∫ y in a..b, H x y z := by
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le hab] at hx
  exact continuous_box_integral_swap hab
    (hH.comp (continuous_const.prodMk continuous_id).continuousOn (fun p hp => ⟨hx, hp⟩))

lemma box3_swap_ab {a b : ℝ} (hab : a ≤ b) {H : ℝ → ℝ → ℝ → ℝ}
    (hH : ContinuousOn (fun p : ℝ × ℝ × ℝ => H p.1 p.2.1 p.2.2) (Icc a b ×ˢ (Icc a b ×ˢ Icc a b))) :
    ∫ x in a..b, ∫ y in a..b, ∫ z in a..b, H x y z =
      ∫ y in a..b, ∫ x in a..b, ∫ z in a..b, H x y z := by
  apply continuous_box_integral_swap hab
  refine continuousOn_param_intervalIntegral hab ?_
  exact hH.comp (continuous_fst.comp continuous_fst |>.prodMk
    (continuous_snd.comp continuous_fst |>.prodMk continuous_snd)).continuousOn
    (fun p hp => ⟨hp.1.1, hp.1.2, hp.2⟩)

lemma box3_mono {a b : ℝ} (hab : a ≤ b) {H1 H2 : ℝ → ℝ → ℝ → ℝ}
    (hH1 : ContinuousOn (fun p : ℝ × ℝ × ℝ => H1 p.1 p.2.1 p.2.2) (Icc a b ×ˢ (Icc a b ×ˢ Icc a b)))
    (hH2 : ContinuousOn (fun p : ℝ × ℝ × ℝ => H2 p.1 p.2.1 p.2.2) (Icc a b ×ˢ (Icc a b ×ˢ Icc a b)))
    (hle : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, ∀ z ∈ Icc a b, H1 x y z ≤ H2 x y z) :
    ∫ x in a..b, ∫ y in a..b, ∫ z in a..b, H1 x y z ≤
      ∫ x in a..b, ∫ y in a..b, ∫ z in a..b, H2 x y z := by
  have hc1_2 : ContinuousOn (fun p : ℝ × ℝ => ∫ z in a..b, H1 p.1 p.2 z) (Icc a b ×ˢ Icc a b) :=
    continuousOn_param_intervalIntegral hab
      (hH1.comp (continuous_fst.comp continuous_fst |>.prodMk
        (continuous_snd.comp continuous_fst |>.prodMk continuous_snd)).continuousOn
        (fun p hp => ⟨hp.1.1, hp.1.2, hp.2⟩))
  have hc2_2 : ContinuousOn (fun p : ℝ × ℝ => ∫ z in a..b, H2 p.1 p.2 z) (Icc a b ×ˢ Icc a b) :=
    continuousOn_param_intervalIntegral hab
      (hH2.comp (continuous_fst.comp continuous_fst |>.prodMk
        (continuous_snd.comp continuous_fst |>.prodMk continuous_snd)).continuousOn
        (fun p hp => ⟨hp.1.1, hp.1.2, hp.2⟩))
  have hc1_1 : ContinuousOn (fun x : ℝ => ∫ y in a..b, ∫ z in a..b, H1 x y z) (Icc a b) :=
    continuousOn_param_intervalIntegral hab hc1_2
  have hc2_1 : ContinuousOn (fun x : ℝ => ∫ y in a..b, ∫ z in a..b, H2 x y z) (Icc a b) :=
    continuousOn_param_intervalIntegral hab hc2_2
  refine intervalIntegral.integral_mono_on hab
    (hc1_1.intervalIntegrable_of_Icc hab) (hc2_1.intervalIntegrable_of_Icc hab) fun x hx => ?_
  refine intervalIntegral.integral_mono_on hab
    ((hc1_2.comp (continuous_const.prodMk continuous_id).continuousOn (fun y hy => ⟨hx, hy⟩)).intervalIntegrable_of_Icc hab)
    ((hc2_2.comp (continuous_const.prodMk continuous_id).continuousOn (fun y hy => ⟨hx, hy⟩)).intervalIntegrable_of_Icc hab)
    fun y hy => ?_
  refine intervalIntegral.integral_mono_on hab
    ((hH1.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn (fun z hz => ⟨hx, hy, hz⟩)).intervalIntegrable_of_Icc hab)
    ((hH2.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn (fun z hz => ⟨hx, hy, hz⟩)).intervalIntegrable_of_Icc hab)
    fun z hz => hle x hx y hy z hz

lemma box3_add {a b : ℝ} (hab : a ≤ b) {H1 H2 : ℝ → ℝ → ℝ → ℝ}
    (hH1 : ContinuousOn (fun p : ℝ × ℝ × ℝ => H1 p.1 p.2.1 p.2.2) (Icc a b ×ˢ (Icc a b ×ˢ Icc a b)))
    (hH2 : ContinuousOn (fun p : ℝ × ℝ × ℝ => H2 p.1 p.2.1 p.2.2) (Icc a b ×ˢ (Icc a b ×ˢ Icc a b))) :
    (∫ x in a..b, ∫ y in a..b, ∫ z in a..b, H1 x y z + H2 x y z) =
      (∫ x in a..b, ∫ y in a..b, ∫ z in a..b, H1 x y z) +
      (∫ x in a..b, ∫ y in a..b, ∫ z in a..b, H2 x y z) := by
  have hc1_2 : ContinuousOn (fun p : ℝ × ℝ => ∫ z in a..b, H1 p.1 p.2 z) (Icc a b ×ˢ Icc a b) :=
    continuousOn_param_intervalIntegral hab
      (hH1.comp (continuous_fst.comp continuous_fst |>.prodMk
        (continuous_snd.comp continuous_fst |>.prodMk continuous_snd)).continuousOn
        (fun p hp => ⟨hp.1.1, hp.1.2, hp.2⟩))
  have hc2_2 : ContinuousOn (fun p : ℝ × ℝ => ∫ z in a..b, H2 p.1 p.2 z) (Icc a b ×ˢ Icc a b) :=
    continuousOn_param_intervalIntegral hab
      (hH2.comp (continuous_fst.comp continuous_fst |>.prodMk
        (continuous_snd.comp continuous_fst |>.prodMk continuous_snd)).continuousOn
        (fun p hp => ⟨hp.1.1, hp.1.2, hp.2⟩))
  have hc1_1 : ContinuousOn (fun x : ℝ => ∫ y in a..b, ∫ z in a..b, H1 x y z) (Icc a b) :=
    continuousOn_param_intervalIntegral hab hc1_2
  have hc2_1 : ContinuousOn (fun x : ℝ => ∫ y in a..b, ∫ z in a..b, H2 x y z) (Icc a b) :=
    continuousOn_param_intervalIntegral hab hc2_2
  have h1 : ∀ x ∈ Icc a b,
      (∫ y in a..b, ∫ z in a..b, H1 x y z + H2 x y z) =
      (∫ y in a..b, ∫ z in a..b, H1 x y z) + (∫ y in a..b, ∫ z in a..b, H2 x y z) := fun x hx => by
    have h2 : ∀ y ∈ Icc a b,
        (∫ z in a..b, H1 x y z + H2 x y z) =
        (∫ z in a..b, H1 x y z) + (∫ z in a..b, H2 x y z) := fun y hy =>
      intervalIntegral.integral_add
        ((hH1.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn (fun z hz => ⟨hx, hy, hz⟩)).intervalIntegrable_of_Icc hab)
        ((hH2.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn (fun z hz => ⟨hx, hy, hz⟩)).intervalIntegrable_of_Icc hab)
    calc ∫ y in a..b, ∫ z in a..b, H1 x y z + H2 x y z
        = ∫ y in a..b, ((∫ z in a..b, H1 x y z) + (∫ z in a..b, H2 x y z)) :=
          intervalIntegral.integral_congr fun y hy => h2 y (by rwa [uIcc_of_le hab] at hy)
      _ = (∫ y in a..b, ∫ z in a..b, H1 x y z) + (∫ y in a..b, ∫ z in a..b, H2 x y z) :=
          intervalIntegral.integral_add
            ((hc1_2.comp (continuous_const.prodMk continuous_id).continuousOn (fun y hy => ⟨hx, hy⟩)).intervalIntegrable_of_Icc hab)
            ((hc2_2.comp (continuous_const.prodMk continuous_id).continuousOn (fun y hy => ⟨hx, hy⟩)).intervalIntegrable_of_Icc hab)
  calc ∫ x in a..b, ∫ y in a..b, ∫ z in a..b, H1 x y z + H2 x y z
      = ∫ x in a..b, ((∫ y in a..b, ∫ z in a..b, H1 x y z) + (∫ y in a..b, ∫ z in a..b, H2 x y z)) :=
        intervalIntegral.integral_congr fun x hx => h1 x (by rwa [uIcc_of_le hab] at hx)
    _ = (∫ x in a..b, ∫ y in a..b, ∫ z in a..b, H1 x y z) +
        (∫ x in a..b, ∫ y in a..b, ∫ z in a..b, H2 x y z) :=
        intervalIntegral.integral_add
          (hc1_1.intervalIntegrable_of_Icc hab) (hc2_1.intervalIntegrable_of_Icc hab)

-- Section 2: General 1D Inverse of Strictly Increasing C¹ CDF on [-1, 1]

lemma invCDF_exists {G g' : ℝ → ℝ}
    (hG_cont : ContinuousOn G (Icc (-1) 1))
    (hG_deriv : ∀ y ∈ Ioo (-1) 1, HasDerivAt G (g' y) y)
    (hg'_pos : ∀ y ∈ Ioo (-1) 1, 0 < g' y)
    (hG_m1 : G (-1) = 0) (hG_p1 : G 1 = 1) :
    ∃ invG : ℝ → ℝ,
      (∀ z ∈ Ioo 0 1, invG z ∈ Ioo (-1) 1) ∧
      (∀ z ∈ Ioo 0 1, G (invG z) = z) ∧
      ContinuousOn invG (Ioo 0 1) ∧
      (∀ z ∈ Ioo 0 1, HasDerivAt invG (g' (invG z))⁻¹ z) := by
  have hmono : StrictMonoOn G (Icc (-1) 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc (-1) 1) hG_cont ?_
    intro y hy
    rw [interior_Icc] at hy
    rw [(hG_deriv y hy).deriv]
    exact hg'_pos y hy
  have hex : ∀ z ∈ Ioo 0 1, ∃ y ∈ Ioo (-1) 1, G y = z := by
    intro z hz
    have hmem : z ∈ Icc (G (-1)) (G 1) := by rw [hG_m1, hG_p1]; exact ⟨hz.1.le, hz.2.le⟩
    obtain ⟨y, hyIcc, hyG⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1) hG_cont hmem
    refine ⟨y, ⟨?_, ?_⟩, hyG⟩
    · refine lt_of_le_of_ne hyIcc.1 ?_
      intro heq; rw [← heq, hG_m1] at hyG; linarith [hz.1]
    · refine lt_of_le_of_ne hyIcc.2 ?_
      intro heq; rw [heq, hG_p1] at hyG; linarith [hz.2]
  classical
  let invG : ℝ → ℝ := fun z => if h : z ∈ Ioo 0 1 then (hex z h).choose else 0
  have hinv_mem : ∀ z ∈ Ioo 0 1, invG z ∈ Ioo (-1) 1 := fun z hz => by
    simp only [invG, dif_pos hz]; exact (hex z hz).choose_spec.1
  have hinv_eq : ∀ z ∈ Ioo 0 1, G (invG z) = z := fun z hz => by
    simp only [invG, dif_pos hz]; exact (hex z hz).choose_spec.2
  have hinv_cont : ContinuousOn invG (Ioo 0 1) := by
    intro z₀ hz₀
    rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    set y₀ := invG z₀
    have hy₀ : y₀ ∈ Ioo (-1) 1 := hinv_mem z₀ hz₀
    set δy := min (ε / 2) (min (y₀ - (-1)) (1 - y₀)) / 2
    have hδy_pos : 0 < δy := by
      have h1 : 0 < min (y₀ - (-1)) (1 - y₀) := lt_min (by linarith [hy₀.1]) (by linarith [hy₀.2])
      have h2 : 0 < min (ε / 2) (min (y₀ - (-1)) (1 - y₀)) := lt_min (by linarith) h1
      dsimp only [δy]; linarith
    have hy_lo : y₀ - δy ∈ Icc (-1) 1 := by
      have h1 : min (ε / 2) (min (y₀ - (-1)) (1 - y₀)) ≤ y₀ - (-1) :=
        (min_le_right _ _).trans (min_le_left _ _)
      have h2 : δy ≤ (y₀ - (-1)) / 2 := by dsimp only [δy]; linarith
      constructor <;> linarith [hy₀.1, hy₀.2]
    have hy_hi : y₀ + δy ∈ Icc (-1) 1 := by
      have h1 : min (ε / 2) (min (y₀ - (-1)) (1 - y₀)) ≤ 1 - y₀ :=
        (min_le_right _ _).trans (min_le_right _ _)
      have h2 : δy ≤ (1 - y₀) / 2 := by dsimp only [δy]; linarith
      constructor <;> linarith [hy₀.1, hy₀.2]
    have hy₀_Icc : y₀ ∈ Icc (-1) 1 := ⟨hy₀.1.le, hy₀.2.le⟩
    have hz_lo : G (y₀ - δy) < z₀ := by
      rw [← hinv_eq z₀ hz₀]
      exact hmono hy_lo hy₀_Icc (by linarith)
    have hz_hi : z₀ < G (y₀ + δy) := by
      rw [← hinv_eq z₀ hz₀]
      exact hmono hy₀_Icc hy_hi (by linarith)
    refine ⟨min (z₀ - G (y₀ - δy)) (G (y₀ + δy) - z₀), lt_min (by linarith) (by linarith), ?_⟩
    intro z hz hdist
    rw [Real.dist_eq] at hdist ⊢
    have hlt1 : G (y₀ - δy) < G (invG z) := by
      rw [hinv_eq z hz]
      have : |z - z₀| < z₀ - G (y₀ - δy) := lt_of_lt_of_le hdist (min_le_left _ _)
      linarith [(abs_lt.mp this).1]
    have hlt2 : G (invG z) < G (y₀ + δy) := by
      rw [hinv_eq z hz]
      have : |z - z₀| < G (y₀ + δy) - z₀ := lt_of_lt_of_le hdist (min_le_right _ _)
      linarith [(abs_lt.mp this).2]
    have hiz_Icc : invG z ∈ Icc (-1) 1 := ⟨(hinv_mem z hz).1.le, (hinv_mem z hz).2.le⟩
    have h1 : y₀ - δy < invG z := (hmono.lt_iff_lt hy_lo hiz_Icc).mp hlt1
    have h2 : invG z < y₀ + δy := (hmono.lt_iff_lt hiz_Icc hy_hi).mp hlt2
    have hδy_lt : δy < ε := by
      have : min (ε / 2) (min (y₀ - (-1)) (1 - y₀)) ≤ ε / 2 := min_le_left _ _
      dsimp only [δy]; linarith
    rw [abs_lt]
    constructor <;> linarith
  refine ⟨invG, hinv_mem, hinv_eq, hinv_cont, ?_⟩
  intro z₀ hz₀
  have hcontAt : ContinuousAt invG z₀ :=
    hinv_cont.continuousAt (isOpen_Ioo.mem_nhds hz₀)
  have hfg : ∀ᶠ z in 𝓝 z₀, G (invG z) = z := by
    filter_upwards [isOpen_Ioo.mem_nhds hz₀] with z hz
    exact hinv_eq z hz
  exact HasDerivAt.of_local_left_inverse hcontAt
    (hG_deriv (invG z₀) (hinv_mem z₀ hz₀))
    (ne_of_gt (hg'_pos (invG z₀) (hinv_mem z₀ hz₀))) hfg

noncomputable def G1 (y : ℝ) : ℝ := 1 / 2 + (3 / 4) * y - (1 / 4) * y ^ 3
noncomputable def g1' (y : ℝ) : ℝ := (3 / 4) * (1 - y ^ 2)

lemma hasDerivAt_G1 (y : ℝ) : HasDerivAt G1 (g1' y) y := by
  have h1 : HasDerivAt (fun t : ℝ => 1 / 2 + (3 / 4) * t - (1 / 4) * t ^ 3)
      (0 + (3 / 4) * 1 - (1 / 4) * (3 * y ^ 2)) y := by
    have ha : HasDerivAt (fun _ : ℝ => (1 / 2 : ℝ)) 0 y := hasDerivAt_const y _
    have hb : HasDerivAt (fun t : ℝ => (3 / 4 : ℝ) * t) ((3 / 4) * 1) y :=
      (hasDerivAt_id y).const_mul (3 / 4)
    have hc : HasDerivAt (fun t : ℝ => (1 / 4 : ℝ) * t ^ 3) ((1 / 4) * (3 * y ^ 2)) y := by
      simpa using ((hasDerivAt_pow 3 y).const_mul (1 / 4 : ℝ))
    exact (ha.add hb).sub hc
  have heq : (0 + (3 / 4 : ℝ) * 1 - (1 / 4) * (3 * y ^ 2)) = g1' y := by unfold g1'; ring
  rw [heq] at h1
  exact h1

lemma exists_invG1 : ∃ invG1 : ℝ → ℝ,
    (∀ z ∈ Ioo 0 1, invG1 z ∈ Ioo (-1) 1) ∧
    (∀ z ∈ Ioo 0 1, G1 (invG1 z) = z) ∧
    ContinuousOn invG1 (Ioo 0 1) ∧
    (∀ z ∈ Ioo 0 1, HasDerivAt invG1 (g1' (invG1 z))⁻¹ z) := by
  apply invCDF_exists
  · exact (continuous_iff_continuousAt.mpr fun y => (hasDerivAt_G1 y).continuousAt).continuousOn
  · intro y _; exact hasDerivAt_G1 y
  · intro y hy
    unfold g1'
    have : y ^ 2 < 1 := by nlinarith [hy.1, hy.2]
    linarith
  · unfold G1; norm_num
  · unfold G1; norm_num

noncomputable def invG1 : ℝ → ℝ := exists_invG1.choose
lemma invG1_mem {z : ℝ} (hz : z ∈ Ioo 0 1) : invG1 z ∈ Ioo (-1) 1 := exists_invG1.choose_spec.1 z hz
lemma invG1_cont : ContinuousOn invG1 (Ioo 0 1) := exists_invG1.choose_spec.2.2.1
lemma invG1_deriv {z : ℝ} (hz : z ∈ Ioo 0 1) : HasDerivAt invG1 (g1' (invG1 z))⁻¹ z :=
  exists_invG1.choose_spec.2.2.2 z hz

noncomputable def G2 (w : ℝ) : ℝ :=
  1 / 2 + (1 / Real.pi) * (w * Real.sqrt (1 - w ^ 2) + Real.arcsin w)

noncomputable def g2' (w : ℝ) : ℝ := (2 / Real.pi) * Real.sqrt (1 - w ^ 2)

lemma hasDerivAt_G2 {w : ℝ} (hw : w ∈ Ioo (-1) 1) : HasDerivAt G2 (g2' w) w := by
  have h1mw : 0 < 1 - w ^ 2 := by nlinarith [hw.1, hw.2]
  have hsq : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-2 * w) w := by
    have h0 := (hasDerivAt_const w (1 : ℝ)).sub (hasDerivAt_pow 2 w)
    have hval : (0 : ℝ) - (2 : ℕ) * w ^ (2 - 1) = -2 * w := by norm_num
    rwa [hval] at h0
  have hsqrt : HasDerivAt (fun t : ℝ => Real.sqrt (1 - t ^ 2))
      ((-2 * w) / (2 * Real.sqrt (1 - w ^ 2))) w :=
    hsq.sqrt (ne_of_gt h1mw)
  have hmul : HasDerivAt (fun t : ℝ => t * Real.sqrt (1 - t ^ 2))
      (1 * Real.sqrt (1 - w ^ 2) + w * ((-2 * w) / (2 * Real.sqrt (1 - w ^ 2)))) w :=
    (hasDerivAt_id w).mul hsqrt
  have harc : HasDerivAt Real.arcsin (1 / Real.sqrt (1 - w ^ 2)) w :=
    Real.hasDerivAt_arcsin (by linarith [hw.1]) (by linarith [hw.2])
  have hsum := ((hmul.add harc).const_mul (1 / Real.pi)).const_add (1 / 2 : ℝ)
  have heq : (1 / Real.pi) * (1 * Real.sqrt (1 - w ^ 2) + w * (-2 * w / (2 * Real.sqrt (1 - w ^ 2))) +
      1 / Real.sqrt (1 - w ^ 2)) = g2' w := by
    unfold g2'
    have hsr_ne : Real.sqrt (1 - w ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h1mw)
    have hsr_sq : Real.sqrt (1 - w ^ 2) ^ 2 = 1 - w ^ 2 := Real.sq_sqrt h1mw.le
    field_simp [hsr_ne, Real.pi_ne_zero]
    nlinarith [hsr_sq]
  rw [heq] at hsum
  exact hsum

lemma exists_invG2 : ∃ invG2 : ℝ → ℝ,
    (∀ z ∈ Ioo 0 1, invG2 z ∈ Ioo (-1) 1) ∧
    (∀ z ∈ Ioo 0 1, G2 (invG2 z) = z) ∧
    ContinuousOn invG2 (Ioo 0 1) ∧
    (∀ z ∈ Ioo 0 1, HasDerivAt invG2 (g2' (invG2 z))⁻¹ z) := by
  apply invCDF_exists
  · have hc : Continuous G2 := by unfold G2; fun_prop
    exact hc.continuousOn
  · intro y hy; exact hasDerivAt_G2 hy
  · intro y hy
    unfold g2'
    have h1 : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
    exact mul_pos (div_pos (by norm_num) Real.pi_pos) (Real.sqrt_pos.mpr h1)
  · unfold G2
    rw [show (1 : ℝ) - (-1 : ℝ) ^ 2 = 0 by norm_num, Real.sqrt_zero, mul_zero, zero_add,
      Real.arcsin_neg, Real.arcsin_one]
    field_simp [Real.pi_ne_zero]; norm_num
  · unfold G2
    rw [show (1 : ℝ) - (1 : ℝ) ^ 2 = 0 by norm_num, Real.sqrt_zero, mul_zero, zero_add,
      Real.arcsin_one]
    field_simp [Real.pi_ne_zero]; norm_num

noncomputable def invG2 : ℝ → ℝ := exists_invG2.choose
lemma invG2_mem {z : ℝ} (hz : z ∈ Ioo 0 1) : invG2 z ∈ Ioo (-1) 1 := exists_invG2.choose_spec.1 z hz
lemma invG2_cont : ContinuousOn invG2 (Ioo 0 1) := exists_invG2.choose_spec.2.2.1
lemma invG2_deriv {z : ℝ} (hz : z ∈ Ioo 0 1) : HasDerivAt invG2 (g2' (invG2 z))⁻¹ z :=
  exists_invG2.choose_spec.2.2.2 z hz

-- Section 3: Sharp Smooth 3D L¹ Sobolev Inequality via Knothe-Rosenblatt Map

lemma rpow_three_quarters_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ (3 / 4 : ℝ) ≤ a ^ (3 / 4 : ℝ) + b ^ (3 / 4 : ℝ) := by
  set x := a ^ (3 / 4 : ℝ)
  set y := b ^ (3 / 4 : ℝ)
  have hx : 0 ≤ x := Real.rpow_nonneg ha _
  have hy : 0 ≤ y := Real.rpow_nonneg hb _
  have hx43 : x ^ (4 / 3 : ℝ) = a := by
    dsimp only [x]; rw [← Real.rpow_mul ha]; norm_num
  have hy43 : y ^ (4 / 3 : ℝ) = b := by
    dsimp only [y]; rw [← Real.rpow_mul hb]; norm_num
  have hsuper : a + b ≤ (x + y) ^ (4 / 3 : ℝ) := by
    rw [← hx43, ← hy43]
    have h43 : (4 / 3 : ℝ) = 1 + 1 / 3 := by norm_num
    have h1 : x ^ (4 / 3 : ℝ) ≤ x * (x + y) ^ (1 / 3 : ℝ) := by
      rcases eq_or_lt_of_le hx with hx0 | hxp
      · rw [← hx0, Real.zero_rpow (by norm_num), zero_mul]
      · rw [h43, Real.rpow_add hxp, Real.rpow_one]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx (by linarith) (by norm_num)) hx
    have h2 : y ^ (4 / 3 : ℝ) ≤ y * (x + y) ^ (1 / 3 : ℝ) := by
      rcases eq_or_lt_of_le hy with hy0 | hyp
      · rw [← hy0, Real.zero_rpow (by norm_num), zero_mul]
      · rw [h43, Real.rpow_add hyp, Real.rpow_one]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hy (by linarith) (by norm_num)) hy
    rcases eq_or_lt_of_le (add_nonneg hx hy) with hxy0 | hxyp
    · have hx0 : x = 0 := by linarith
      have hy0 : y = 0 := by linarith
      rw [hx0, hy0, add_zero, Real.zero_rpow (by norm_num)]
      linarith
    · calc x ^ (4 / 3 : ℝ) + y ^ (4 / 3 : ℝ)
          ≤ x * (x + y) ^ (1 / 3 : ℝ) + y * (x + y) ^ (1 / 3 : ℝ) := add_le_add h1 h2
        _ = (x + y) * (x + y) ^ (1 / 3 : ℝ) := by ring
        _ = (x + y) ^ (4 / 3 : ℝ) := by rw [h43, Real.rpow_add hxyp, Real.rpow_one]
  calc (a + b) ^ (3 / 4 : ℝ)
      ≤ ((x + y) ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ) := Real.rpow_le_rpow (add_nonneg ha hb) hsuper (by norm_num)
    _ = x + y := by rw [← Real.rpow_mul (add_nonneg hx hy)]; norm_num

lemma am_gm_three {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    3 * (a * b * c) ^ (1 / 3 : ℝ) ≤ a + b + c := by
  have h := Real.geom_mean_le_arith_mean3_weighted
    (w₁ := 1 / 3) (w₂ := 1 / 3) (w₃ := 1 / 3)
    (by norm_num) (by norm_num) (by norm_num) ha.le hb.le hc.le (by norm_num)
  rw [Real.mul_rpow (mul_nonneg ha.le hb.le) hc.le, Real.mul_rpow ha.le hb.le]
  linarith

-- Three clean standalone 3D-box integration by parts lemmas (one per coordinate)
lemma box3_ibp_0 {R' : ℝ} (hR' : 0 < R') {u : E3 → ℝ} (hu : ContDiff ℝ (1 : ℕ∞) u)
    {v dv : ℝ → ℝ → ℝ → ℝ}
    (hv_c : ContinuousOn (fun p : ℝ × ℝ × ℝ => v p.1 p.2.1 p.2.2) (Icc (-R') R' ×ˢ (Icc (-R') R' ×ˢ Icc (-R') R')))
    (hdv_c : ContinuousOn (fun p : ℝ × ℝ × ℝ => dv p.1 p.2.1 p.2.2) (Icc (-R') R' ×ˢ (Icc (-R') R' ×ˢ Icc (-R') R')))
    (hv_d : ∀ b ∈ Icc (-R') R', ∀ c ∈ Icc (-R') R', ∀ a ∈ Icc (-R') R',
      HasDerivAt (fun t => v t b c) (dv a b c) a)
    (hbd : ∀ b ∈ Icc (-R') R', ∀ c ∈ Icc (-R') R',
      u (mk3 R' b c) * v R' b c = 0 ∧ u (mk3 (-R') b c) * v (-R') b c = 0) :
    ∫ a in (-R')..R', ∫ b in (-R')..R', ∫ c in (-R')..R', u (mk3 a b c) * dv a b c =
      - ∫ a in (-R')..R', ∫ b in (-R')..R', ∫ c in (-R')..R',
        fderiv ℝ u (mk3 a b c) (EuclideanSpace.single 0 1) * v a b c := by
  have hle : -R' ≤ R' := by linarith
  have hfd_c : Continuous (fun x => fderiv ℝ u x (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))) :=
    (hu.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hcL : ContinuousOn (fun p : ℝ × ℝ × ℝ => u (mk3 p.1 p.2.1 p.2.2) * dv p.1 p.2.1 p.2.2)
      (Icc (-R') R' ×ˢ (Icc (-R') R' ×ˢ Icc (-R') R')) :=
    (hu.continuous.comp continuous_mk3).continuousOn.mul hdv_c
  have hcR : ContinuousOn (fun p : ℝ × ℝ × ℝ =>
      fderiv ℝ u (mk3 p.1 p.2.1 p.2.2) (EuclideanSpace.single 0 1) * v p.1 p.2.1 p.2.2)
      (Icc (-R') R' ×ˢ (Icc (-R') R' ×ˢ Icc (-R') R')) :=
    (hfd_c.comp continuous_mk3).continuousOn.mul hv_c
  have hL : ∫ a in (-R')..R', ∫ b in (-R')..R', ∫ c in (-R')..R', u (mk3 a b c) * dv a b c =
      ∫ b in (-R')..R', ∫ c in (-R')..R', ∫ a in (-R')..R', u (mk3 a b c) * dv a b c := by
    rw [box3_swap_ab hle hcL]
    exact box3_swap_bc hle (hcL.comp ((continuous_fst.comp continuous_snd).prodMk
      (continuous_fst.prodMk (continuous_snd.comp continuous_snd))).continuousOn (fun p hp => ⟨hp.2.1, hp.1, hp.2.2⟩))
  have hR : ∫ a in (-R')..R', ∫ b in (-R')..R', ∫ c in (-R')..R',
      fderiv ℝ u (mk3 a b c) (EuclideanSpace.single 0 1) * v a b c =
      ∫ b in (-R')..R', ∫ c in (-R')..R', ∫ a in (-R')..R',
      fderiv ℝ u (mk3 a b c) (EuclideanSpace.single 0 1) * v a b c := by
    rw [box3_swap_ab hle hcR]
    exact box3_swap_bc hle (hcR.comp ((continuous_fst.comp continuous_snd).prodMk
      (continuous_fst.prodMk (continuous_snd.comp continuous_snd))).continuousOn (fun p hp => ⟨hp.2.1, hp.1, hp.2.2⟩))
  rw [hL, hR, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun b hb => ?_
  rw [uIcc_of_le hle] at hb; rw [← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun c hc => ?_
  rw [uIcc_of_le hle] at hc
  have hu' : ∀ a, HasDerivAt (fun t => u (mk3 t b c)) (fderiv ℝ u (mk3 a b c) (EuclideanSpace.single 0 1)) a :=
    fun a => ((hu.differentiable (by norm_num)).differentiableAt).hasFDerivAt.comp_hasDerivAt a (hasDerivAt_mk3_0 b c a)
  have hint_u' : IntervalIntegrable (fun a => fderiv ℝ u (mk3 a b c) (EuclideanSpace.single 0 1)) volume (-R') R' :=
    (hfd_c.comp (continuous_mk3.comp (continuous_id.prodMk (continuous_const : Continuous fun _ : ℝ => (b, c))))).intervalIntegrable (-R') R'
  have hint_dv : IntervalIntegrable (fun a => dv a b c) volume (-R') R' :=
    (hdv_c.comp (continuous_id.prodMk (continuous_const : Continuous fun _ : ℝ => (b, c))).continuousOn
      (fun a ha => ⟨ha, hb, hc⟩)).intervalIntegrable_of_Icc hle
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun a _ => hu' a) (fun a ha => hv_d b hb c hc a (by rwa [uIcc_of_le hle] at ha)) hint_u' hint_dv
  obtain ⟨hR0, hL0⟩ := hbd b hb c hc
  rw [hR0, hL0, sub_zero, zero_sub] at hibp
  exact hibp

lemma box3_ibp_1 {R' : ℝ} (hR' : 0 < R') {u : E3 → ℝ} (hu : ContDiff ℝ (1 : ℕ∞) u)
    {v dv : ℝ → ℝ → ℝ → ℝ}
    (hv_c : ContinuousOn (fun p : ℝ × ℝ × ℝ => v p.1 p.2.1 p.2.2) (Icc (-R') R' ×ˢ (Icc (-R') R' ×ˢ Icc (-R') R')))
    (hdv_c : ContinuousOn (fun p : ℝ × ℝ × ℝ => dv p.1 p.2.1 p.2.2) (Icc (-R') R' ×ˢ (Icc (-R') R' ×ˢ Icc (-R') R')))
    (hv_d : ∀ a ∈ Icc (-R') R', ∀ c ∈ Icc (-R') R', ∀ b ∈ Icc (-R') R',
      HasDerivAt (fun t => v a t c) (dv a b c) b)
    (hbd : ∀ a ∈ Icc (-R') R', ∀ c ∈ Icc (-R') R',
      u (mk3 a R' c) * v a R' c = 0 ∧ u (mk3 a (-R') c) * v a (-R') c = 0) :
    ∫ a in (-R')..R', ∫ b in (-R')..R', ∫ c in (-R')..R', u (mk3 a b c) * dv a b c =
      - ∫ a in (-R')..R', ∫ b in (-R')..R', ∫ c in (-R')..R',
        fderiv ℝ u (mk3 a b c) (EuclideanSpace.single 1 1) * v a b c := by
  have hle : -R' ≤ R' := by linarith
  have hfd_c : Continuous (fun x => fderiv ℝ u x (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))) :=
    (hu.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hcL : ContinuousOn (fun p : ℝ × ℝ × ℝ => u (mk3 p.1 p.2.1 p.2.2) * dv p.1 p.2.1 p.2.2)
      (Icc (-R') R' ×ˢ (Icc (-R') R' ×ˢ Icc (-R') R')) :=
    (hu.continuous.comp continuous_mk3).continuousOn.mul hdv_c
  have hcR : ContinuousOn (fun p : ℝ × ℝ × ℝ =>
      fderiv ℝ u (mk3 p.1 p.2.1 p.2.2) (EuclideanSpace.single 1 1) * v p.1 p.2.1 p.2.2)
      (Icc (-R') R' ×ˢ (Icc (-R') R' ×ˢ Icc (-R') R')) :=
    (hfd_c.comp continuous_mk3).continuousOn.mul hv_c
  have hL := box3_swap_bc (H := fun a b c => u (mk3 a b c) * dv a b c) hle hcL
  have hR := box3_swap_bc (H := fun a b c => fderiv ℝ u (mk3 a b c) (EuclideanSpace.single 1 1) * v a b c) hle hcR
  rw [hL, hR, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun a ha => ?_
  rw [uIcc_of_le hle] at ha; rw [← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun c hc => ?_
  rw [uIcc_of_le hle] at hc
  have hu' : ∀ b, HasDerivAt (fun t => u (mk3 a t c)) (fderiv ℝ u (mk3 a b c) (EuclideanSpace.single 1 1)) b :=
    fun b => ((hu.differentiable (by norm_num)).differentiableAt).hasFDerivAt.comp_hasDerivAt b (hasDerivAt_mk3_1 a c b)
  have hint_u' : IntervalIntegrable (fun b => fderiv ℝ u (mk3 a b c) (EuclideanSpace.single 1 1)) volume (-R') R' :=
    (hfd_c.comp (continuous_mk3.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)))).intervalIntegrable (-R') R'
  have hint_dv : IntervalIntegrable (fun b => dv a b c) volume (-R') R' :=
    (hdv_c.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)).continuousOn (fun b hb => ⟨ha, hb, hc⟩)).intervalIntegrable_of_Icc hle
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun b _ => hu' b) (fun b hb => hv_d a ha c hc b (by rwa [uIcc_of_le hle] at hb)) hint_u' hint_dv
  obtain ⟨hR0, hL0⟩ := hbd a ha c hc
  rw [hR0, hL0, sub_zero, zero_sub] at hibp
  exact hibp

lemma box3_ibp_2 {R' : ℝ} (hR' : 0 < R') {u : E3 → ℝ} (hu : ContDiff ℝ (1 : ℕ∞) u)
    {v dv : ℝ → ℝ → ℝ → ℝ}
    (hdv_c : ContinuousOn (fun p : ℝ × ℝ × ℝ => dv p.1 p.2.1 p.2.2) (Icc (-R') R' ×ˢ (Icc (-R') R' ×ˢ Icc (-R') R')))
    (hv_d : ∀ a ∈ Icc (-R') R', ∀ b ∈ Icc (-R') R', ∀ c ∈ Icc (-R') R',
      HasDerivAt (fun t => v a b t) (dv a b c) c)
    (hbd : ∀ a ∈ Icc (-R') R', ∀ b ∈ Icc (-R') R',
      u (mk3 a b R') * v a b R' = 0 ∧ u (mk3 a b (-R')) * v a b (-R') = 0) :
    ∫ a in (-R')..R', ∫ b in (-R')..R', ∫ c in (-R')..R', u (mk3 a b c) * dv a b c =
      - ∫ a in (-R')..R', ∫ b in (-R')..R', ∫ c in (-R')..R',
        fderiv ℝ u (mk3 a b c) (EuclideanSpace.single 2 1) * v a b c := by
  have hle : -R' ≤ R' := by linarith
  have hfd_c : Continuous (fun x => fderiv ℝ u x (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) :=
    (hu.continuous_fderiv (by norm_num)).clm_apply continuous_const
  rw [← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun a ha => ?_
  rw [uIcc_of_le hle] at ha; rw [← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun b hb => ?_
  rw [uIcc_of_le hle] at hb
  have hu' : ∀ c, HasDerivAt (fun t => u (mk3 a b t)) (fderiv ℝ u (mk3 a b c) (EuclideanSpace.single 2 1)) c :=
    fun c => ((hu.differentiable (by norm_num)).differentiableAt).hasFDerivAt.comp_hasDerivAt c (hasDerivAt_mk3_2 a b c)
  have hint_u' : IntervalIntegrable (fun c => fderiv ℝ u (mk3 a b c) (EuclideanSpace.single 2 1)) volume (-R') R' :=
    (hfd_c.comp (continuous_mk3.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)))).intervalIntegrable (-R') R'
  have hint_dv : IntervalIntegrable (fun c => dv a b c) volume (-R') R' :=
    (hdv_c.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn (fun c hc => ⟨ha, hb, hc⟩)).intervalIntegrable_of_Icc hle
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun c _ => hu' c) (fun c hc => hv_d a ha b hb c (by rwa [uIcc_of_le hle] at hc)) hint_u' hint_dv
  obtain ⟨hR0, hL0⟩ := hbd a ha b hb
  rw [hR0, hL0, sub_zero, zero_sub] at hibp
  exact hibp

-- Bundle a positive continuous density g on [-R, R]^3 with ∫ g = 1 into a clean Knothe-Rosenblatt lemma
structure KRDensity (R R' : ℝ) where
  g : ℝ → ℝ → ℝ → ℝ
  g2 : ℝ → ℝ → ℝ
  g1 : ℝ → ℝ
  F1 : ℝ → ℝ
  F2 : ℝ → ℝ → ℝ
  F3 : ℝ → ℝ → ℝ → ℝ
  hR' : 0 < R'
  hR : R' < R
  hg_c : Continuous (fun p : ℝ × ℝ × ℝ => g p.1 p.2.1 p.2.2)
  hg2_c : Continuous (fun p : ℝ × ℝ => g2 p.1 p.2)
  hg1_c : Continuous g1
  hF1_c : Continuous F1
  hF2_c : Continuous (fun p : ℝ × ℝ => F2 p.1 p.2)
  hF3_c : Continuous (fun p : ℝ × ℝ × ℝ => F3 p.1 p.2.1 p.2.2)
  hg_pos : ∀ a b c, 0 < g a b c
  hg2_pos : ∀ a b, 0 < g2 a b
  hg1_pos : ∀ a, 0 < g1 a
  hF1_mem : ∀ a ∈ Icc (-R') R', F1 a ∈ Ioo 0 1
  hF2_mem : ∀ a b, b ∈ Icc (-R') R' → F2 a b ∈ Ioo 0 1
  hF3_mem : ∀ a b c, c ∈ Icc (-R') R' → F3 a b c ∈ Ioo 0 1
  hF1_d : ∀ a, HasDerivAt F1 (g1 a) a
  hF2_d : ∀ a b, HasDerivAt (fun t => F2 a t) (g2 a b / g1 a) b
  hF3_d : ∀ a b c, HasDerivAt (fun t => F3 a b t) (g a b c / g2 a b) c

noncomputable def krDensity_of_pos {R R' : ℝ} (hR' : 0 < R') (hR : R' < R)
    {f : E3 → ℝ} (hf_c : Continuous f) (hf_pos : ∀ x, 0 < f x) :
    KRDensity R R' := by
  let Z := ∫ a in (-R)..R, ∫ b in (-R)..R, ∫ c in (-R)..R, f (mk3 a b c)
  have hR_pos : 0 < R := hR'.trans hR
  have hZ_pos : 0 < Z := by
    have h1 : ∀ a b : ℝ, 0 < ∫ c in (-R)..R, f (mk3 a b c) := fun a b =>
      intervalIntegral.integral_pos (by linarith)
        (hf_c.comp (continuous_mk3.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)))).continuousOn
        (fun c _ => (hf_pos _).le) ⟨0, ⟨by linarith, by linarith⟩, hf_pos _⟩
    have hc_b : Continuous (fun p : ℝ × ℝ => ∫ c in (-R)..R, f (mk3 p.1 p.2 c)) :=
      continuous_param_intervalIntegral (by linarith)
        (hf_c.comp (continuous_mk3.comp (continuous_fst.comp continuous_fst |>.prodMk
          (continuous_snd.comp continuous_fst |>.prodMk continuous_snd))))
    have h2 : ∀ a : ℝ, 0 < ∫ b in (-R)..R, ∫ c in (-R)..R, f (mk3 a b c) := fun a =>
      intervalIntegral.integral_pos (by linarith)
        (hc_b.comp (continuous_const.prodMk continuous_id)).continuousOn
        (fun b _ => (h1 a b).le) ⟨0, ⟨by linarith, by linarith⟩, h1 a 0⟩
    have hc_a : Continuous (fun a : ℝ => ∫ b in (-R)..R, ∫ c in (-R)..R, f (mk3 a b c)) :=
      continuous_param_intervalIntegral (by linarith) hc_b
    exact intervalIntegral.integral_pos (by linarith) hc_a.continuousOn
      (fun a _ => (h2 a).le) ⟨0, ⟨by linarith, by linarith⟩, h2 0⟩
  let g : ℝ → ℝ → ℝ → ℝ := fun a b c => f (mk3 a b c) / Z
  have hg_c : Continuous (fun p : ℝ × ℝ × ℝ => g p.1 p.2.1 p.2.2) := (hf_c.comp continuous_mk3).div_const Z
  have hg_pos : ∀ a b c, 0 < g a b c := fun a b c => div_pos (hf_pos _) hZ_pos
  let g2 : ℝ → ℝ → ℝ := fun a b => ∫ c in (-R)..R, g a b c
  have hg2_c : Continuous (fun p : ℝ × ℝ => g2 p.1 p.2) :=
    continuous_param_intervalIntegral (by linarith)
      (hg_c.comp (continuous_fst.comp continuous_fst |>.prodMk
        (continuous_snd.comp continuous_fst |>.prodMk continuous_snd)))
  have hg2_pos : ∀ a b, 0 < g2 a b := fun a b =>
    intervalIntegral.integral_pos (by linarith)
      (hg_c.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).continuousOn
      (fun c _ => (hg_pos a b c).le) ⟨0, ⟨by linarith, by linarith⟩, hg_pos a b 0⟩
  let g1 : ℝ → ℝ := fun a => ∫ b in (-R)..R, g2 a b
  have hg1_c : Continuous g1 := continuous_param_intervalIntegral (by linarith) hg2_c
  have hg1_pos : ∀ a, 0 < g1 a := fun a =>
    intervalIntegral.integral_pos (by linarith)
      (hg2_c.comp (continuous_const.prodMk continuous_id)).continuousOn
      (fun b _ => (hg2_pos a b).le) ⟨0, ⟨by linarith, by linarith⟩, hg2_pos a 0⟩
  have hg1_int : ∫ a in (-R)..R, g1 a = 1 := by
    have h1 : ∀ a b, g2 a b = (∫ c in (-R)..R, f (mk3 a b c)) / Z := fun a b =>
      intervalIntegral.integral_div Z _
    have h2 : ∀ a, g1 a = (∫ b in (-R)..R, ∫ c in (-R)..R, f (mk3 a b c)) / Z := fun a => by
      dsimp only [g1]; simp_rw [h1]; exact intervalIntegral.integral_div Z _
    simp_rw [h2]; rw [intervalIntegral.integral_div]; exact div_self hZ_pos.ne'
  refine ⟨g, g2, g1, fun a => ∫ t in (-R)..a, g1 t, fun a b => (∫ t in (-R)..b, g2 a t) / g1 a,
    fun a b c => (∫ t in (-R)..c, g a b t) / g2 a b, hR', hR, hg_c, hg2_c, hg1_c, ?_, ?_, ?_,
    hg_pos, hg2_pos, hg1_pos, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact continuous_iff_continuousAt.mpr fun a =>
      (intervalIntegral.integral_hasDerivAt_right (hg1_c.intervalIntegrable (-R) a)
        (hg1_c.stronglyMeasurableAtFilter volume (𝓝 a)) hg1_c.continuousAt).continuousAt
  · have hnum : Continuous (fun p : ℝ × ℝ => ∫ t in (-R)..p.2, g2 p.1 t) := by
      have heq : ∀ p : ℝ × ℝ, ∫ t in (-R)..p.2, g2 p.1 t =
          (p.2 - (-R)) * ∫ s in (0 : ℝ)..1, g2 p.1 ((-R) + (p.2 - (-R)) * s) := fun p => by
        by_cases hp : p.2 = -R
        · simp [hp]
        · have hsub : p.2 - (-R) ≠ 0 := sub_ne_zero.mpr hp
          have h := intervalIntegral.integral_comp_mul_left (fun t => g2 p.1 ((-R) + t)) hsub (a := 0) (b := 1)
          simp only [mul_zero, mul_one] at h
          have h2 := intervalIntegral.integral_comp_add_left (fun t => g2 p.1 t) (-R) (a := 0) (b := p.2 - (-R))
          simp only [add_zero, add_sub_cancel] at h2
          rw [h2, smul_eq_mul] at h
          rw [h, ← mul_assoc, mul_inv_cancel₀ hsub, one_mul]
      simp_rw [heq]
      exact (continuous_snd.sub continuous_const).mul
        (continuous_param_intervalIntegral zero_le_one
          (hg2_c.comp (continuous_fst.comp continuous_fst |>.prodMk
            (continuous_const.add ((continuous_snd.comp continuous_fst |>.sub continuous_const).mul continuous_snd)))))
    exact hnum.div (hg1_c.comp continuous_fst) (fun p => (hg1_pos p.1).ne')
  · have hnum : Continuous (fun p : ℝ × ℝ × ℝ => ∫ t in (-R)..p.2.2, g p.1 p.2.1 t) := by
      have heq : ∀ p : ℝ × ℝ × ℝ, ∫ t in (-R)..p.2.2, g p.1 p.2.1 t =
          (p.2.2 - (-R)) * ∫ s in (0 : ℝ)..1, g p.1 p.2.1 ((-R) + (p.2.2 - (-R)) * s) := fun p => by
        by_cases hp : p.2.2 = -R
        · simp [hp]
        · have hsub : p.2.2 - (-R) ≠ 0 := sub_ne_zero.mpr hp
          have h := intervalIntegral.integral_comp_mul_left (fun t => g p.1 p.2.1 ((-R) + t)) hsub (a := 0) (b := 1)
          simp only [mul_zero, mul_one] at h
          have h2 := intervalIntegral.integral_comp_add_left (fun t => g p.1 p.2.1 t) (-R) (a := 0) (b := p.2.2 - (-R))
          simp only [add_zero, add_sub_cancel] at h2
          rw [h2, smul_eq_mul] at h
          rw [h, ← mul_assoc, mul_inv_cancel₀ hsub, one_mul]
      simp_rw [heq]
      exact ((continuous_snd.comp continuous_snd).sub continuous_const).mul
        (continuous_param_intervalIntegral zero_le_one
          (hg_c.comp (continuous_fst.comp continuous_fst |>.prodMk
            ((continuous_fst.comp (continuous_snd.comp continuous_fst)).prodMk
              (continuous_const.add (((continuous_snd.comp (continuous_snd.comp continuous_fst)).sub continuous_const).mul continuous_snd))))))
    exact hnum.div (hg2_c.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))
      (fun p => (hg2_pos p.1 p.2.1).ne')
  · intro a ha
    constructor
    · exact intervalIntegral.integral_pos (by linarith [ha.1]) hg1_c.continuousOn
        (fun t _ => (hg1_pos t).le) ⟨a, ⟨by linarith [ha.1], le_rfl⟩, hg1_pos a⟩
    · have htail : 0 < ∫ t in a..R, g1 t :=
        intervalIntegral.integral_pos (by linarith [ha.2]) hg1_c.continuousOn
          (fun t _ => (hg1_pos t).le) ⟨a, ⟨le_rfl, by linarith [ha.2]⟩, hg1_pos a⟩
      have hsp := intervalIntegral.integral_add_adjacent_intervals
        (hg1_c.intervalIntegrable (μ := volume) (-R) a) (hg1_c.intervalIntegrable (μ := volume) a R)
      linarith [hg1_int]
  · intro a b hb
    have hc : Continuous (fun t => g2 a t) := hg2_c.comp (continuous_const.prodMk continuous_id)
    have h1 : 0 < ∫ t in (-R)..b, g2 a t :=
      intervalIntegral.integral_pos (by linarith [hb.1]) hc.continuousOn
        (fun t _ => (hg2_pos a t).le) ⟨b, ⟨by linarith [hb.1], le_rfl⟩, hg2_pos a b⟩
    have h2 : 0 < ∫ t in b..R, g2 a t :=
      intervalIntegral.integral_pos (by linarith [hb.2]) hc.continuousOn
        (fun t _ => (hg2_pos a t).le) ⟨b, ⟨le_rfl, by linarith [hb.2]⟩, hg2_pos a b⟩
    have hsp := intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := volume) (-R) b) (hc.intervalIntegrable (μ := volume) b R)
    exact ⟨div_pos h1 (hg1_pos a), (div_lt_one (hg1_pos a)).mpr (by dsimp only [g1]; linarith)⟩
  · intro a b c hc'
    have hc : Continuous (fun t => g a b t) :=
      hg_c.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
    have h1 : 0 < ∫ t in (-R)..c, g a b t :=
      intervalIntegral.integral_pos (by linarith [hc'.1]) hc.continuousOn
        (fun t _ => (hg_pos a b t).le) ⟨c, ⟨by linarith [hc'.1], le_rfl⟩, hg_pos a b c⟩
    have h2 : 0 < ∫ t in c..R, g a b t :=
      intervalIntegral.integral_pos (by linarith [hc'.2]) hc.continuousOn
        (fun t _ => (hg_pos a b t).le) ⟨c, ⟨le_rfl, by linarith [hc'.2]⟩, hg_pos a b c⟩
    have hsp := intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := volume) (-R) c) (hc.intervalIntegrable (μ := volume) c R)
    exact ⟨div_pos h1 (hg2_pos a b), (div_lt_one (hg2_pos a b)).mpr (by dsimp only [g2]; linarith)⟩
  · intro a
    exact intervalIntegral.integral_hasDerivAt_right (hg1_c.intervalIntegrable (-R) a)
      (hg1_c.stronglyMeasurableAtFilter volume (𝓝 a)) hg1_c.continuousAt
  · intro a b
    have hc : Continuous (fun t => g2 a t) := hg2_c.comp (continuous_const.prodMk continuous_id)
    exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable (-R) b)
      (hc.stronglyMeasurableAtFilter volume (𝓝 b)) hc.continuousAt).div_const (g1 a)
  · intro a b c
    have hc : Continuous (fun t => g a b t) :=
      hg_c.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
    exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable (-R) c)
      (hc.stronglyMeasurableAtFilter volume (𝓝 c)) hc.continuousAt).div_const (g2 a b)

noncomputable def KRDensity.T1 {R R' : ℝ} (D : KRDensity R R') (a : ℝ) : ℝ := invG1 (D.F1 a)
noncomputable def KRDensity.W2 {R R' : ℝ} (D : KRDensity R R') (a b : ℝ) : ℝ := invG2 (D.F2 a b)
noncomputable def KRDensity.T2 {R R' : ℝ} (D : KRDensity R R') (a b : ℝ) : ℝ :=
  Real.sqrt (1 - (D.T1 a) ^ 2) * D.W2 a b
noncomputable def KRDensity.T3 {R R' : ℝ} (D : KRDensity R R') (a b c : ℝ) : ℝ :=
  Real.sqrt (1 - (D.T1 a) ^ 2) * Real.sqrt (1 - (D.W2 a b) ^ 2) * (2 * D.F3 a b c - 1)
noncomputable def KRDensity.d1 {R R' : ℝ} (D : KRDensity R R') (a : ℝ) : ℝ :=
  D.g1 a / g1' (D.T1 a)
noncomputable def KRDensity.d2 {R R' : ℝ} (D : KRDensity R R') (a b : ℝ) : ℝ :=
  Real.sqrt (1 - (D.T1 a) ^ 2) * ((D.g2 a b / D.g1 a) / g2' (D.W2 a b))
noncomputable def KRDensity.d3 {R R' : ℝ} (D : KRDensity R R') (a b c : ℝ) : ℝ :=
  2 * Real.sqrt (1 - (D.T1 a) ^ 2) * Real.sqrt (1 - (D.W2 a b) ^ 2) * (D.g a b c / D.g2 a b)

lemma KRDensity.knothe_main {R R' : ℝ} (D : KRDensity R R') {u : E3 → ℝ}
    (hu : ContDiff ℝ (1 : ℕ∞) u) (hnn : ∀ x, 0 ≤ u x)
    (hu_zero : ∀ x : E3, (∃ i : Fin 3, R' ≤ |x i|) → u x = 0) :
    (∫ a in (-R')..R', ∫ b in (-R')..R', ∫ c in (-R')..R',
      u (mk3 a b c) * ((36 * Real.pi) ^ (1 / 3 : ℝ) * (D.g a b c) ^ (1 / 3 : ℝ))) ≤
    ∫ a in (-R')..R', ∫ b in (-R')..R', ∫ c in (-R')..R', ‖fderiv ℝ u (mk3 a b c)‖ := by
  let B := Icc (-R') R'
  have hle : -R' ≤ R' := by linarith [D.hR']
  have hT1_m : ∀ a ∈ B, D.T1 a ∈ Ioo (-1) 1 := fun a ha => invG1_mem (D.hF1_mem a ha)
  have hW2_m : ∀ a b, b ∈ B → D.W2 a b ∈ Ioo (-1) 1 := fun a b hb => invG2_mem (D.hF2_mem a b hb)
  have hT1_c : ContinuousOn D.T1 B := invG1_cont.comp D.hF1_c.continuousOn (fun a ha => D.hF1_mem a ha)
  have hW2_c : ContinuousOn (fun p : ℝ × ℝ => D.W2 p.1 p.2) (B ×ˢ B) :=
    invG2_cont.comp D.hF2_c.continuousOn (fun p hp => D.hF2_mem p.1 p.2 hp.2)
  have hT1_3c : ContinuousOn (fun p : ℝ × ℝ × ℝ => D.T1 p.1) (B ×ˢ (B ×ˢ B)) :=
    hT1_c.comp continuous_fst.continuousOn (fun p hp => hp.1)
  have hW2_3c : ContinuousOn (fun p : ℝ × ℝ × ℝ => D.W2 p.1 p.2.1) (B ×ˢ (B ×ˢ B)) :=
    hW2_c.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn (fun p hp => ⟨hp.1, hp.2.1⟩)
  have hsT1_3c : ContinuousOn (fun p : ℝ × ℝ × ℝ => Real.sqrt (1 - (D.T1 p.1) ^ 2)) (B ×ˢ (B ×ˢ B)) :=
    (continuousOn_const.sub (hT1_3c.pow 2)).sqrt
  have hsW2_3c : ContinuousOn (fun p : ℝ × ℝ × ℝ => Real.sqrt (1 - (D.W2 p.1 p.2.1) ^ 2)) (B ×ˢ (B ×ˢ B)) :=
    (continuousOn_const.sub (hW2_3c.pow 2)).sqrt
  have hT2_3c : ContinuousOn (fun p : ℝ × ℝ × ℝ => D.T2 p.1 p.2.1) (B ×ˢ (B ×ˢ B)) := hsT1_3c.mul hW2_3c
  have hT3_3c : ContinuousOn (fun p : ℝ × ℝ × ℝ => D.T3 p.1 p.2.1 p.2.2) (B ×ˢ (B ×ˢ B)) :=
    (hsT1_3c.mul hsW2_3c).mul ((continuousOn_const.mul D.hF3_c.continuousOn).sub continuousOn_const)
  have hd1_3c : ContinuousOn (fun p : ℝ × ℝ × ℝ => D.d1 p.1) (B ×ˢ (B ×ˢ B)) := by
    refine (D.hg1_c.comp continuous_fst).continuousOn.div ?_ (fun p hp => ?_)
    · unfold g1'; exact continuousOn_const.mul (continuousOn_const.sub (hT1_3c.pow 2))
    · unfold g1'; have := hT1_m p.1 hp.1; nlinarith [this.1, this.2]
  have hd2_3c : ContinuousOn (fun p : ℝ × ℝ × ℝ => D.d2 p.1 p.2.1) (B ×ˢ (B ×ˢ B)) := by
    have hq : ContinuousOn (fun p : ℝ × ℝ × ℝ => D.g2 p.1 p.2.1 / D.g1 p.1) (B ×ˢ (B ×ˢ B)) :=
      (D.hg2_c.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).continuousOn.div
        (D.hg1_c.comp continuous_fst).continuousOn (fun p _ => (D.hg1_pos p.1).ne')
    refine hsT1_3c.mul (hq.div (continuousOn_const.mul hsW2_3c) (fun p hp => ?_))
    have hw := hW2_m p.1 p.2.1 hp.2.1
    exact ne_of_gt (mul_pos (div_pos (by norm_num) Real.pi_pos) (Real.sqrt_pos.mpr (by nlinarith [hw.1, hw.2])))
  have hd3_3c : ContinuousOn (fun p : ℝ × ℝ × ℝ => D.d3 p.1 p.2.1 p.2.2) (B ×ˢ (B ×ˢ B)) :=
    ((continuousOn_const.mul hsT1_3c).mul hsW2_3c).mul
      (D.hg_c.continuousOn.div (D.hg2_c.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).continuousOn
        (fun p _ => (D.hg2_pos p.1 p.2.1).ne'))
  have hIBP1 := box3_ibp_0 D.hR' hu (v := fun a _ _ => D.T1 a) (dv := fun a _ _ => D.d1 a) hT1_3c hd1_3c
    (fun _ _ _ _ a ha => by
      have hc := (invG1_deriv (D.hF1_mem a ha)).comp a (D.hF1_d a)
      have heq : (g1' (invG1 (D.F1 a)))⁻¹ * D.g1 a = D.d1 a := by unfold KRDensity.d1 KRDensity.T1; ring
      rwa [heq] at hc)
    (fun b _ c _ => ⟨by rw [hu_zero _ ⟨0, by simp [abs_of_pos D.hR']⟩, zero_mul],
      by rw [hu_zero _ ⟨0, by simp [abs_of_pos D.hR']⟩, zero_mul]⟩)
  have hIBP2 := box3_ibp_1 D.hR' hu (v := fun a b _ => D.T2 a b) (dv := fun a b _ => D.d2 a b) hT2_3c hd2_3c
    (fun a _ _ _ b hb => by
      have hc := ((invG2_deriv (D.hF2_mem a b hb)).comp b (D.hF2_d a b)).const_mul (Real.sqrt (1 - (D.T1 a) ^ 2))
      have heq : Real.sqrt (1 - D.T1 a ^ 2) * ((g2' (invG2 (D.F2 a b)))⁻¹ * (D.g2 a b / D.g1 a)) = D.d2 a b := by
        unfold KRDensity.d2 KRDensity.W2; ring
      rwa [heq] at hc)
    (fun a _ c _ => ⟨by rw [hu_zero _ ⟨1, by simp [abs_of_pos D.hR']⟩, zero_mul],
      by rw [hu_zero _ ⟨1, by simp [abs_of_pos D.hR']⟩, zero_mul]⟩)
  have hIBP3 := box3_ibp_2 D.hR' hu (v := D.T3) (dv := D.d3) hd3_3c
    (fun a _ b _ c hc => by
      have h := (((D.hF3_d a b c).const_mul 2).sub_const 1).const_mul
        (Real.sqrt (1 - (D.T1 a) ^ 2) * Real.sqrt (1 - (D.W2 a b) ^ 2))
      have heq : Real.sqrt (1 - D.T1 a ^ 2) * Real.sqrt (1 - D.W2 a b ^ 2) * (2 * (D.g a b c / D.g2 a b)) = D.d3 a b c := by
        unfold KRDensity.d3; ring
      rwa [heq] at h)
    (fun a _ b _ => ⟨by rw [hu_zero _ ⟨2, by simp [abs_of_pos D.hR']⟩, zero_mul],
      by rw [hu_zero _ ⟨2, by simp [abs_of_pos D.hR']⟩, zero_mul]⟩)
  have hfd_c := hu.continuous_fderiv (by norm_num)
  have hc_u_d1 := (hu.continuous.comp continuous_mk3).continuousOn.mul hd1_3c
  have hc_u_d2 := (hu.continuous.comp continuous_mk3).continuousOn.mul hd2_3c
  have hc_u_d3 := (hu.continuous.comp continuous_mk3).continuousOn.mul hd3_3c
  have hc_du0 : ContinuousOn (fun p : ℝ × ℝ × ℝ =>
      fderiv ℝ u (mk3 p.1 p.2.1 p.2.2) (EuclideanSpace.single 0 1) * D.T1 p.1) (B ×ˢ (B ×ˢ B)) :=
    ((hfd_c.comp continuous_mk3).clm_apply continuous_const).continuousOn.mul hT1_3c
  have hc_du1 : ContinuousOn (fun p : ℝ × ℝ × ℝ =>
      fderiv ℝ u (mk3 p.1 p.2.1 p.2.2) (EuclideanSpace.single 1 1) * D.T2 p.1 p.2.1) (B ×ˢ (B ×ˢ B)) :=
    ((hfd_c.comp continuous_mk3).clm_apply continuous_const).continuousOn.mul hT2_3c
  have hc_du2 : ContinuousOn (fun p : ℝ × ℝ × ℝ =>
      fderiv ℝ u (mk3 p.1 p.2.1 p.2.2) (EuclideanSpace.single 2 1) * D.T3 p.1 p.2.1 p.2.2) (B ×ˢ (B ×ˢ B)) :=
    ((hfd_c.comp continuous_mk3).clm_apply continuous_const).continuousOn.mul hT3_3c
  have hstep1 :
      (∫ a in (-R')..R', ∫ b in (-R')..R', ∫ c in (-R')..R',
        u (mk3 a b c) * ((36 * Real.pi) ^ (1 / 3 : ℝ) * (D.g a b c) ^ (1 / 3 : ℝ))) ≤
      ∫ a in (-R')..R', ∫ b in (-R')..R', ∫ c in (-R')..R',
        u (mk3 a b c) * (D.d1 a + D.d2 a b + D.d3 a b c) := by
    refine box3_mono hle
      ((hu.continuous.comp continuous_mk3).continuousOn.mul
        (continuousOn_const.mul (D.hg_c.rpow_const (fun _ => Or.inr (by norm_num))).continuousOn))
      ((hu.continuous.comp continuous_mk3).continuousOn.mul ((hd1_3c.add hd2_3c).add hd3_3c))
      fun a ha b hb c hc => ?_
    refine mul_le_mul_of_nonneg_left ?_ (hnn _)
    have ht1 := hT1_m a ha; have hw2 := hW2_m a b hb
    have h1t : 0 < 1 - (D.T1 a) ^ 2 := by nlinarith [ht1.1, ht1.2]
    have h1w : 0 < 1 - (D.W2 a b) ^ 2 := by nlinarith [hw2.1, hw2.2]
    have hd1p : 0 < D.d1 a := div_pos (D.hg1_pos a) (by unfold g1'; linarith)
    have hd2p : 0 < D.d2 a b := mul_pos (Real.sqrt_pos.mpr h1t)
      (div_pos (div_pos (D.hg2_pos a b) (D.hg1_pos a))
        (by unfold g2'; exact mul_pos (div_pos (by norm_num) Real.pi_pos) (Real.sqrt_pos.mpr h1w)))
    have hd3p : 0 < D.d3 a b c := mul_pos (mul_pos (mul_pos two_pos (Real.sqrt_pos.mpr h1t))
      (Real.sqrt_pos.mpr h1w)) (div_pos (D.hg_pos a b c) (D.hg2_pos a b))
    have hprod : D.d1 a * D.d2 a b * D.d3 a b c = (4 * Real.pi / 3) * D.g a b c := by
      unfold KRDensity.d1 KRDensity.d2 KRDensity.d3 g1' g2'
      have hst : Real.sqrt (1 - (D.T1 a) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1t).ne'
      have hsw : Real.sqrt (1 - (D.W2 a b) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1w).ne'
      field_simp [hst, hsw, (D.hg1_pos a).ne', (D.hg2_pos a b).ne', Real.pi_ne_zero, h1t.ne']
      rw [Real.sq_sqrt h1t.le]
    have ham := am_gm_three hd1p hd2p hd3p
    rw [hprod] at ham
    have hconst : (36 * Real.pi) ^ (1 / 3 : ℝ) * (D.g a b c) ^ (1 / 3 : ℝ) =
        3 * ((4 * Real.pi / 3) * D.g a b c) ^ (1 / 3 : ℝ) := by
      have h3 : (3 : ℝ) = (27 : ℝ) ^ (1 / 3 : ℝ) := by
        rw [show (27 : ℝ) = 3 ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
      have hpi3 : (36 * Real.pi) ^ (1 / 3 : ℝ) = 3 * (4 * Real.pi / 3) ^ (1 / 3 : ℝ) := by
        calc (36 * Real.pi) ^ (1 / 3 : ℝ)
            = (27 * (4 * Real.pi / 3)) ^ (1 / 3 : ℝ) := by congr 1; ring
          _ = (27 : ℝ) ^ (1 / 3 : ℝ) * (4 * Real.pi / 3) ^ (1 / 3 : ℝ) :=
              Real.mul_rpow (by norm_num) (by positivity)
          _ = 3 * (4 * Real.pi / 3) ^ (1 / 3 : ℝ) := by rw [← h3]
      rw [hpi3, Real.mul_rpow (by positivity) (D.hg_pos a b c).le, mul_assoc]
    linarith
  have hstep2 :
      (∫ a in (-R')..R', ∫ b in (-R')..R', ∫ c in (-R')..R',
        u (mk3 a b c) * (D.d1 a + D.d2 a b + D.d3 a b c)) =
      ∫ a in (-R')..R', ∫ b in (-R')..R', ∫ c in (-R')..R',
        - fderiv ℝ u (mk3 a b c) (mk3 (D.T1 a) (D.T2 a b) (D.T3 a b c)) := by
    have hL_rew : (∫ a in (-R')..R', ∫ b in (-R')..R', ∫ c in (-R')..R',
        u (mk3 a b c) * (D.d1 a + D.d2 a b + D.d3 a b c)) =
        ∫ a in (-R')..R', ∫ b in (-R')..R', ∫ c in (-R')..R',
          (u (mk3 a b c) * D.d1 a + u (mk3 a b c) * D.d2 a b) + u (mk3 a b c) * D.d3 a b c := by
      refine intervalIntegral.integral_congr fun a _ =>
        intervalIntegral.integral_congr fun b _ =>
          intervalIntegral.integral_congr fun c _ => by ring
    rw [hL_rew, box3_add hle (hc_u_d1.add hc_u_d2) hc_u_d3, box3_add hle hc_u_d1 hc_u_d2, hIBP1, hIBP2, hIBP3]
    have hsumR := box3_add
      (H1 := fun a b c => fderiv ℝ u (mk3 a b c) (EuclideanSpace.single 0 1) * D.T1 a +
        fderiv ℝ u (mk3 a b c) (EuclideanSpace.single 1 1) * D.T2 a b)
      (H2 := fun a b c => fderiv ℝ u (mk3 a b c) (EuclideanSpace.single 2 1) * D.T3 a b c)
      hle (hc_du0.add hc_du1) hc_du2
    rw [box3_add
      (H1 := fun a b c => fderiv ℝ u (mk3 a b c) (EuclideanSpace.single 0 1) * D.T1 a)
      (H2 := fun a b c => fderiv ℝ u (mk3 a b c) (EuclideanSpace.single 1 1) * D.T2 a b)
      hle hc_du0 hc_du1] at hsumR
    have hneg : -(∫ a in (-R')..R', ∫ b in (-R')..R', ∫ c in (-R')..R',
          (fderiv ℝ u (mk3 a b c) (EuclideanSpace.single 0 1) * D.T1 a +
           fderiv ℝ u (mk3 a b c) (EuclideanSpace.single 1 1) * D.T2 a b) +
           fderiv ℝ u (mk3 a b c) (EuclideanSpace.single 2 1) * D.T3 a b c) =
        ∫ a in (-R')..R', ∫ b in (-R')..R', ∫ c in (-R')..R',
          - fderiv ℝ u (mk3 a b c) (mk3 (D.T1 a) (D.T2 a b) (D.T3 a b c)) := by
      simp_rw [← intervalIntegral.integral_neg, ← fderiv_apply_mk3]
    linarith [hsumR, hneg]
  have hstep3 :
      (∫ a in (-R')..R', ∫ b in (-R')..R', ∫ c in (-R')..R',
        - fderiv ℝ u (mk3 a b c) (mk3 (D.T1 a) (D.T2 a b) (D.T3 a b c))) ≤
      ∫ a in (-R')..R', ∫ b in (-R')..R', ∫ c in (-R')..R', ‖fderiv ℝ u (mk3 a b c)‖ := by
    have hc_neg : ContinuousOn (fun p : ℝ × ℝ × ℝ =>
        - fderiv ℝ u (mk3 p.1 p.2.1 p.2.2) (mk3 (D.T1 p.1) (D.T2 p.1 p.2.1) (D.T3 p.1 p.2.1 p.2.2)))
        (B ×ˢ (B ×ˢ B)) := by
      have heq : (fun p : ℝ × ℝ × ℝ =>
          - fderiv ℝ u (mk3 p.1 p.2.1 p.2.2) (mk3 (D.T1 p.1) (D.T2 p.1 p.2.1) (D.T3 p.1 p.2.1 p.2.2))) =
          fun p => -((fderiv ℝ u (mk3 p.1 p.2.1 p.2.2) (EuclideanSpace.single 0 1) * D.T1 p.1 +
            fderiv ℝ u (mk3 p.1 p.2.1 p.2.2) (EuclideanSpace.single 1 1) * D.T2 p.1 p.2.1) +
            fderiv ℝ u (mk3 p.1 p.2.1 p.2.2) (EuclideanSpace.single 2 1) * D.T3 p.1 p.2.1 p.2.2) := by
        ext p; rw [fderiv_apply_mk3]
      rw [heq]; exact ((hc_du0.add hc_du1).add hc_du2).neg
    refine box3_mono hle hc_neg (hfd_c.norm.comp continuous_mk3).continuousOn fun a ha b hb c hc => ?_
    have hnorm : ‖mk3 (D.T1 a) (D.T2 a b) (D.T3 a b c)‖ ≤ 1 := by
      rw [← abs_of_nonneg (norm_nonneg _), ← sq_le_one_iff_abs_le_one, norm_sq_mk3]
      have ht1 := hT1_m a ha; have hw2 := hW2_m a b hb; have hf3 := D.hF3_mem a b c hc
      have h1t : 0 ≤ 1 - (D.T1 a) ^ 2 := by nlinarith [ht1.1, ht1.2]
      have h1w : 0 ≤ 1 - (D.W2 a b) ^ 2 := by nlinarith [hw2.1, hw2.2]
      have hf3sq : (2 * D.F3 a b c - 1) ^ 2 ≤ 1 := by nlinarith [hf3.1, hf3.2]
      unfold KRDensity.T2 KRDensity.T3
      simp only [mul_pow, Real.sq_sqrt h1t, Real.sq_sqrt h1w]
      nlinarith [mul_nonneg h1t h1w]
    have h1 := ContinuousLinearMap.le_opNorm (fderiv ℝ u (mk3 a b c)) (mk3 (D.T1 a) (D.T2 a b) (D.T3 a b c))
    have h2 := neg_le_abs (fderiv ℝ u (mk3 a b c) (mk3 (D.T1 a) (D.T2 a b) (D.T3 a b c)))
    rw [← Real.norm_eq_abs] at h2
    calc - fderiv ℝ u (mk3 a b c) (mk3 (D.T1 a) (D.T2 a b) (D.T3 a b c))
        ≤ ‖fderiv ℝ u (mk3 a b c)‖ * ‖mk3 (D.T1 a) (D.T2 a b) (D.T3 a b c)‖ := h2.trans h1
      _ ≤ ‖fderiv ℝ u (mk3 a b c)‖ * 1 := mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)
      _ = ‖fderiv ℝ u (mk3 a b c)‖ := mul_one _
  exact hstep1.trans (hstep2.le.trans hstep3)

lemma sharp_sobolev_3d (u : E3 → ℝ) (hu : ContDiff ℝ (⊤ : ℕ∞) u) (hsupp : HasCompactSupport u)
    (hnn : ∀ x, 0 ≤ u x) :
    36 * Real.pi * (∫ x : E3, (u x) ^ (3 / 2 : ℝ)) ^ 2 ≤ (∫ x : E3, ‖fderiv ℝ u x‖) ^ 3 := by
  obtain ⟨R0, hR0⟩ := hsupp.isBounded.subset_closedBall (0 : E3)
  set R' := max R0 1 + 1
  have hR'_pos : 0 < R' := by dsimp only [R']; linarith [le_max_right R0 (1 : ℝ)]
  set R := R' + 1
  have hR_pos : 0 < R := by linarith
  have hu_zero : ∀ x : E3, (∃ i : Fin 3, R' ≤ |x i|) → u x = 0 := by
    intro x ⟨i, hi⟩
    by_contra hne
    have hmem : x ∈ tsupport u := subset_tsupport u (Function.mem_support.mpr hne)
    have hball : ‖x‖ ≤ R0 := by
      have := hR0 hmem; rwa [Metric.mem_closedBall, dist_zero_right] at this
    have hxi : |x i| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
    have : R' ≤ R0 := hi.trans (hxi.trans hball)
    dsimp only [R'] at this; linarith [le_max_left R0 (1 : ℝ)]
  have hfd_zero : ∀ x : E3, (∃ i : Fin 3, R' ≤ |x i|) → fderiv ℝ u x = 0 := by
    intro x ⟨i, hi⟩
    have hmem : x ∉ tsupport u := by
      intro hm
      have hball : ‖x‖ ≤ R0 := by
        have := hR0 hm; rwa [Metric.mem_closedBall, dist_zero_right] at this
      have hxi : |x i| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
      have : R' ≤ R0 := hi.trans (hxi.trans hball)
      dsimp only [R'] at this; linarith [le_max_left R0 (1 : ℝ)]
    have hev : u =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [(isClosed_tsupport u).isOpen_compl.mem_nhds hmem] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    rw [hev.fderiv_eq]; exact fderiv_const_apply (0 : ℝ)
  set Iu := ∫ x : E3, (u x) ^ (3 / 2 : ℝ)
  set Ig := ∫ x : E3, ‖fderiv ℝ u x‖
  have hu_c : Continuous u := hu.continuous
  have hfd_c : Continuous (fun x => fderiv ℝ u x) := hu.continuous_fderiv (by simp)
  have hIu_box : Iu = ∫ a in (-R')..R', ∫ b in (-R')..R', ∫ c in (-R')..R', (u (mk3 a b c)) ^ (3 / 2 : ℝ) :=
    integral_e3_eq_box hR'_pos.le (hu_c.rpow_const (fun _ => Or.inr (by norm_num)))
      (fun x hx => by rw [hu_zero x hx, Real.zero_rpow (by norm_num)])
  have hIu_boxR : Iu = ∫ a in (-R)..R, ∫ b in (-R)..R, ∫ c in (-R)..R, (u (mk3 a b c)) ^ (3 / 2 : ℝ) :=
    integral_e3_eq_box hR_pos.le (hu_c.rpow_const (fun _ => Or.inr (by norm_num)))
      (fun x ⟨i, hi⟩ => by rw [hu_zero x ⟨i, by linarith⟩, Real.zero_rpow (by norm_num)])
  have hIg_box : Ig = ∫ a in (-R')..R', ∫ b in (-R')..R', ∫ c in (-R')..R', ‖fderiv ℝ u (mk3 a b c)‖ :=
    integral_e3_eq_box hR'_pos.le hfd_c.norm (fun x hx => by rw [hfd_zero x hx, norm_zero])
  have hIu_nn : 0 ≤ Iu := integral_nonneg fun x => Real.rpow_nonneg (hnn x) _
  have hIg_nn : 0 ≤ Ig := integral_nonneg fun x => norm_nonneg _
  rcases eq_or_lt_of_le hIu_nn with hIu0 | hIu_pos
  · rw [← hIu0]; simp; positivity
  suffices hdelta : ∀ δ : ℝ, 0 < δ →
      36 * Real.pi * Iu ^ 3 ≤ (Iu + (2 * R) ^ 3 * δ ^ (3 / 2 : ℝ)) * Ig ^ 3 by
    have hmain : 36 * Real.pi * Iu ^ 3 ≤ Iu * Ig ^ 3 := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      by_cases hIg0 : Ig = 0
      · have := hdelta 1 zero_lt_one
        rw [hIg0] at this ⊢; simp at this ⊢; linarith
      · have hIg_pos : 0 < Ig := lt_of_le_of_ne hIg_nn (Ne.symm hIg0)
        set c0 := (2 * R) ^ 3 * Ig ^ 3
        have hc0 : 0 < c0 := by positivity
        set δ := (ε / c0) ^ (2 / 3 : ℝ)
        have hδ : 0 < δ := Real.rpow_pos_of_pos (div_pos hε hc0) _
        have hδ32 : δ ^ (3 / 2 : ℝ) = ε / c0 := by
          dsimp only [δ]; rw [← Real.rpow_mul (div_pos hε hc0).le]; norm_num
        have hd := hdelta δ hδ
        rw [hδ32] at hd
        have hcalc : (Iu + (2 * R) ^ 3 * (ε / c0)) * Ig ^ 3 = Iu * Ig ^ 3 + ε := by
          dsimp only [c0]; field_simp [hIg_pos.ne', hR_pos.ne']
        linarith
    have : 36 * Real.pi * Iu ^ 2 * Iu ≤ Ig ^ 3 * Iu := by linarith
    exact le_of_mul_le_mul_right this hIu_pos
  intro δ hδ
  let f : E3 → ℝ := fun x => ((u x) ^ 2 + δ ^ 2) ^ (3 / 4 : ℝ)
  have hf_c : Continuous f :=
    ((hu_c.pow 2).add continuous_const).rpow_const (fun _ => Or.inr (by norm_num))
  have hf_pos : ∀ x, 0 < f x := fun x => Real.rpow_pos_of_pos (by positivity) _
  let Z : ℝ := ∫ a in (-R)..R, ∫ b in (-R)..R, ∫ c in (-R)..R, f (mk3 a b c)
  let D := krDensity_of_pos hR'_pos (by linarith : R' < R) hf_c hf_pos
  have hD_g : ∀ a b c, D.g a b c = f (mk3 a b c) / Z := fun a b c => by
    dsimp only [D, krDensity_of_pos]
  have hZ_pos : 0 < Z := by
    have hD := D.hg_pos 0 0 0
    rw [hD_g] at hD
    exact (div_pos_iff_of_pos_left (hf_pos _)).mp hD
  have hZ_le : Z ≤ Iu + (2 * R) ^ 3 * δ ^ (3 / 2 : ℝ) := by
    have hpt : ∀ x : E3, f x ≤ (u x) ^ (3 / 2 : ℝ) + δ ^ (3 / 2 : ℝ) := fun x => by
      have h1 := rpow_three_quarters_add_le (sq_nonneg (u x)) (sq_nonneg δ)
      have hu32 : ((u x) ^ 2) ^ (3 / 4 : ℝ) = (u x) ^ (3 / 2 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (hnn x)]; norm_num
      have hδ32 : (δ ^ 2) ^ (3 / 4 : ℝ) = δ ^ (3 / 2 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hδ.le]; norm_num
      rwa [hu32, hδ32] at h1
    have hconst : ∫ _ in (-R)..R, ∫ _ in (-R)..R, ∫ _ in (-R)..R, δ ^ (3 / 2 : ℝ) =
        (2 * R) ^ 3 * δ ^ (3 / 2 : ℝ) := by simp [intervalIntegral.integral_const]; ring
    have hc_u : Continuous (fun x : E3 => (u x) ^ (3 / 2 : ℝ)) :=
      hu_c.rpow_const (fun _ => Or.inr (by norm_num))
    rw [hIu_boxR, ← hconst, ← box3_add (by linarith)
      (hc_u.comp continuous_mk3).continuousOn continuousOn_const]
    exact box3_mono (by linarith) (hf_c.comp continuous_mk3).continuousOn
      ((hc_u.comp continuous_mk3).continuousOn.add continuousOn_const)
      (fun a _ b _ c _ => hpt (mk3 a b c))
  have hmain := D.knothe_main (hu.of_le (by simp)) hnn hu_zero
  rw [← hIg_box] at hmain
  have hlow : (36 * Real.pi) ^ (1 / 3 : ℝ) / Z ^ (1 / 3 : ℝ) * Iu ≤
      ∫ a in (-R')..R', ∫ b in (-R')..R', ∫ c in (-R')..R',
        u (mk3 a b c) * ((36 * Real.pi) ^ (1 / 3 : ℝ) * (D.g a b c) ^ (1 / 3 : ℝ)) := by
    have hfactor : (36 * Real.pi) ^ (1 / 3 : ℝ) / Z ^ (1 / 3 : ℝ) * Iu =
        ∫ a in (-R')..R', ∫ b in (-R')..R', ∫ c in (-R')..R',
          ((36 * Real.pi) ^ (1 / 3 : ℝ) / Z ^ (1 / 3 : ℝ)) * (u (mk3 a b c)) ^ (3 / 2 : ℝ) := by
      rw [hIu_box]; simp_rw [intervalIntegral.integral_const_mul]
    rw [hfactor]
    refine box3_mono (by linarith)
      (continuousOn_const.mul ((hu_c.comp continuous_mk3).rpow_const (fun _ => Or.inr (by norm_num))).continuousOn)
      ((hu_c.comp continuous_mk3).continuousOn.mul
        (continuousOn_const.mul (D.hg_c.rpow_const (fun _ => Or.inr (by norm_num))).continuousOn))
      fun a _ b _ c _ => ?_
    set x := mk3 a b c
    have hux : 0 ≤ u x := hnn x
    have hpt1 : (u x) ^ (3 / 2 : ℝ) ≤ u x * (f x) ^ (1 / 3 : ℝ) := by
      have hfx : (u x) ^ (3 / 2 : ℝ) ≤ f x := by
        calc (u x) ^ (3 / 2 : ℝ) = ((u x) ^ 2) ^ (3 / 4 : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hux]; norm_num
          _ ≤ f x := Real.rpow_le_rpow (sq_nonneg _) (by nlinarith) (by norm_num)
      have h1 : (u x) ^ (1 / 2 : ℝ) ≤ (f x) ^ (1 / 3 : ℝ) := by
        calc (u x) ^ (1 / 2 : ℝ) = ((u x) ^ (3 / 2 : ℝ)) ^ (1 / 3 : ℝ) := by
              rw [← Real.rpow_mul hux]; norm_num
          _ ≤ (f x) ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (Real.rpow_nonneg hux _) hfx (by norm_num)
      have h32 : (u x) ^ (3 / 2 : ℝ) = u x * (u x) ^ (1 / 2 : ℝ) := by
        rcases eq_or_lt_of_le hux with h0 | hpos
        · rw [← h0, Real.zero_rpow (by norm_num), zero_mul]
        · rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hpos, Real.rpow_one]
      rw [h32]; exact mul_le_mul_of_nonneg_left h1 hux
    have hdiv_g : (D.g a b c) ^ (1 / 3 : ℝ) = (f x) ^ (1 / 3 : ℝ) / Z ^ (1 / 3 : ℝ) := by
      rw [hD_g]; exact Real.div_rpow (hf_pos x).le hZ_pos.le _
    calc (36 * Real.pi) ^ (1 / 3 : ℝ) / Z ^ (1 / 3 : ℝ) * (u x) ^ (3 / 2 : ℝ)
        ≤ (36 * Real.pi) ^ (1 / 3 : ℝ) / Z ^ (1 / 3 : ℝ) * (u x * (f x) ^ (1 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_left hpt1 (by positivity)
      _ = u x * ((36 * Real.pi) ^ (1 / 3 : ℝ) * (D.g a b c) ^ (1 / 3 : ℝ)) := by rw [hdiv_g]; ring
  have hcombined : (36 * Real.pi) ^ (1 / 3 : ℝ) / Z ^ (1 / 3 : ℝ) * Iu ≤ Ig := hlow.trans hmain
  have hcube := pow_le_pow_left₀ (by positivity) hcombined 3
  rw [mul_pow, div_pow] at hcube
  have hp1 : ((36 * Real.pi) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = 36 * Real.pi := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hp2 : (Z ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = Z := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hZ_pos.le]; norm_num
  rw [hp1, hp2, div_mul_eq_mul_div] at hcube
  have hstep : 36 * Real.pi * Iu ^ 3 ≤ Z * Ig ^ 3 := by
    have := (div_le_iff₀ hZ_pos).mp hcube
    linarith
  exact hstep.trans (mul_le_mul_of_nonneg_right hZ_le (by positivity))

-- Section 4: Mollification, De Giorgi Perimeter Bound, and 3D Isoperimetric Inequality

lemma integral_fderiv_eq_neg_mul_divergence (u : E3 → ℝ) (φ : E3 → E3)
    (hu : ContDiff ℝ (1 : ℕ∞) u) (hφ : ContDiff ℝ (1 : ℕ∞) φ) (hsupp : HasCompactSupport φ) :
    ∫ x : E3, fderiv ℝ u x (φ x) = - ∫ x : E3, u x * divergence φ x := by
  obtain ⟨R0, hR0⟩ := hsupp.isBounded.subset_closedBall (0 : E3)
  set R := max R0 1 + 1
  have hR_pos : 0 < R := by dsimp only [R]; linarith [le_max_right R0 (1 : ℝ)]
  have hle : -R ≤ R := by linarith
  have hφ_zero : ∀ x : E3, (∃ i : Fin 3, R ≤ |x i|) → φ x = 0 := by
    intro x ⟨i, hi⟩
    by_contra hne
    have hmem : x ∈ tsupport φ := subset_tsupport φ (Function.mem_support.mpr hne)
    have hball : ‖x‖ ≤ R0 := by
      have := hR0 hmem; rwa [Metric.mem_closedBall, dist_zero_right] at this
    have hxi : |x i| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
    have : R ≤ R0 := hi.trans (hxi.trans hball)
    dsimp only [R] at this; linarith [le_max_left R0 (1 : ℝ)]
  have hdφ_zero : ∀ x : E3, (∃ i : Fin 3, R ≤ |x i|) → fderiv ℝ φ x = 0 := by
    intro x ⟨i, hi⟩
    have hmem : x ∉ tsupport φ := by
      intro hm
      have hball : ‖x‖ ≤ R0 := by
        have := hR0 hm; rwa [Metric.mem_closedBall, dist_zero_right] at this
      have hxi : |x i| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
      have : R ≤ R0 := hi.trans (hxi.trans hball)
      dsimp only [R] at this; linarith [le_max_left R0 (1 : ℝ)]
    have hev : φ =ᶠ[𝓝 x] fun _ => (0 : E3) := by
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hmem] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    rw [hev.fderiv_eq]; exact fderiv_const_apply (0 : E3)
  have hdu_c : Continuous (fun x => fderiv ℝ u x) := hu.continuous_fderiv (by norm_num)
  have hdφ_c : Continuous (fun x => fderiv ℝ φ x) := hφ.continuous_fderiv (by norm_num)
  have hdiv_c : Continuous (divergence φ) := by
    unfold divergence
    refine continuous_finsetSum _ fun k _ => ?_
    exact (EuclideanSpace.proj k).continuous.comp (hdφ_c.clm_apply continuous_const)
  have hL_box : ∫ x : E3, fderiv ℝ u x (φ x) =
      ∫ a in (-R)..R, ∫ b in (-R)..R, ∫ c in (-R)..R, fderiv ℝ u (mk3 a b c) (φ (mk3 a b c)) :=
    integral_e3_eq_box hR_pos.le (hdu_c.clm_apply hφ.continuous) (fun x hx => by rw [hφ_zero x hx, map_zero])
  have hR_box : ∫ x : E3, u x * divergence φ x =
      ∫ a in (-R)..R, ∫ b in (-R)..R, ∫ c in (-R)..R, u (mk3 a b c) * divergence φ (mk3 a b c) :=
    integral_e3_eq_box hR_pos.le (hu.continuous.mul hdiv_c)
      (fun x hx => by unfold divergence; simp [hdφ_zero x hx])
  have hφ_diff : ∀ x, DifferentiableAt ℝ φ x := fun x => (hφ.differentiable (by norm_num)).differentiableAt
  have hv_c : ∀ k : Fin 3, ContinuousOn (fun p : ℝ × ℝ × ℝ => φ (mk3 p.1 p.2.1 p.2.2) k)
      (Icc (-R) R ×ˢ (Icc (-R) R ×ˢ Icc (-R) R)) := fun k =>
    ((EuclideanSpace.proj k).continuous.comp (hφ.continuous.comp continuous_mk3)).continuousOn
  have hdv_c : ∀ k : Fin 3, ContinuousOn (fun p : ℝ × ℝ × ℝ =>
      (fderiv ℝ φ (mk3 p.1 p.2.1 p.2.2) (EuclideanSpace.single k 1)) k)
      (Icc (-R) R ×ˢ (Icc (-R) R ×ˢ Icc (-R) R)) := fun k =>
    ((EuclideanSpace.proj k).continuous.comp ((hdφ_c.comp continuous_mk3).clm_apply continuous_const)).continuousOn
  have hIBP0 := box3_ibp_0 hR_pos hu
    (v := fun a b c => φ (mk3 a b c) 0)
    (dv := fun a b c => (fderiv ℝ φ (mk3 a b c) (EuclideanSpace.single 0 1)) 0)
    (hv_c 0) (hdv_c 0)
    (fun b _ c _ a _ => by
      have h1 : HasFDerivAt (fun x : E3 => (EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ) (φ x))
          ((EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ).comp (fderiv ℝ φ (mk3 a b c))) (mk3 a b c) :=
        (EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ).hasFDerivAt.comp (mk3 a b c) (hφ_diff (mk3 a b c)).hasFDerivAt
      exact h1.comp_hasDerivAt a (hasDerivAt_mk3_0 b c a))
    (fun b _ c _ => ⟨by rw [hφ_zero _ ⟨0, by simp [abs_of_pos hR_pos]⟩]; simp,
      by rw [hφ_zero _ ⟨0, by simp [abs_of_pos hR_pos]⟩]; simp⟩)
  have hIBP1 := box3_ibp_1 hR_pos hu
    (v := fun a b c => φ (mk3 a b c) 1)
    (dv := fun a b c => (fderiv ℝ φ (mk3 a b c) (EuclideanSpace.single 1 1)) 1)
    (hv_c 1) (hdv_c 1)
    (fun a _ c _ b _ => by
      have h1 : HasFDerivAt (fun x : E3 => (EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ) (φ x))
          ((EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ).comp (fderiv ℝ φ (mk3 a b c))) (mk3 a b c) :=
        (EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ).hasFDerivAt.comp (mk3 a b c) (hφ_diff (mk3 a b c)).hasFDerivAt
      exact h1.comp_hasDerivAt b (hasDerivAt_mk3_1 a c b))
    (fun a _ c _ => ⟨by rw [hφ_zero _ ⟨1, by simp [abs_of_pos hR_pos]⟩]; simp,
      by rw [hφ_zero _ ⟨1, by simp [abs_of_pos hR_pos]⟩]; simp⟩)
  have hIBP2 := box3_ibp_2 hR_pos hu
    (v := fun a b c => φ (mk3 a b c) 2)
    (dv := fun a b c => (fderiv ℝ φ (mk3 a b c) (EuclideanSpace.single 2 1)) 2)
    (hdv_c 2)
    (fun a _ b _ c _ => by
      have h1 : HasFDerivAt (fun x : E3 => (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ) (φ x))
          ((EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).comp (fderiv ℝ φ (mk3 a b c))) (mk3 a b c) :=
        (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).hasFDerivAt.comp (mk3 a b c) (hφ_diff (mk3 a b c)).hasFDerivAt
      exact h1.comp_hasDerivAt c (hasDerivAt_mk3_2 a b c))
    (fun a _ b _ => ⟨by rw [hφ_zero _ ⟨2, by simp [abs_of_pos hR_pos]⟩]; simp,
      by rw [hφ_zero _ ⟨2, by simp [abs_of_pos hR_pos]⟩]; simp⟩)
  have hcL0 : ContinuousOn (fun p : ℝ × ℝ × ℝ =>
      fderiv ℝ u (mk3 p.1 p.2.1 p.2.2) (EuclideanSpace.single 0 1) * φ (mk3 p.1 p.2.1 p.2.2) 0)
      (Icc (-R) R ×ˢ (Icc (-R) R ×ˢ Icc (-R) R)) :=
    ((hdu_c.comp continuous_mk3).clm_apply continuous_const).continuousOn.mul (hv_c 0)
  have hcL1 : ContinuousOn (fun p : ℝ × ℝ × ℝ =>
      fderiv ℝ u (mk3 p.1 p.2.1 p.2.2) (EuclideanSpace.single 1 1) * φ (mk3 p.1 p.2.1 p.2.2) 1)
      (Icc (-R) R ×ˢ (Icc (-R) R ×ˢ Icc (-R) R)) :=
    ((hdu_c.comp continuous_mk3).clm_apply continuous_const).continuousOn.mul (hv_c 1)
  have hcL2 : ContinuousOn (fun p : ℝ × ℝ × ℝ =>
      fderiv ℝ u (mk3 p.1 p.2.1 p.2.2) (EuclideanSpace.single 2 1) * φ (mk3 p.1 p.2.1 p.2.2) 2)
      (Icc (-R) R ×ˢ (Icc (-R) R ×ˢ Icc (-R) R)) :=
    ((hdu_c.comp continuous_mk3).clm_apply continuous_const).continuousOn.mul (hv_c 2)
  have hcR0 : ContinuousOn (fun p : ℝ × ℝ × ℝ =>
      u (mk3 p.1 p.2.1 p.2.2) * (fderiv ℝ φ (mk3 p.1 p.2.1 p.2.2) (EuclideanSpace.single 0 1)) 0)
      (Icc (-R) R ×ˢ (Icc (-R) R ×ˢ Icc (-R) R)) :=
    (hu.continuous.comp continuous_mk3).continuousOn.mul (hdv_c 0)
  have hcR1 : ContinuousOn (fun p : ℝ × ℝ × ℝ =>
      u (mk3 p.1 p.2.1 p.2.2) * (fderiv ℝ φ (mk3 p.1 p.2.1 p.2.2) (EuclideanSpace.single 1 1)) 1)
      (Icc (-R) R ×ˢ (Icc (-R) R ×ˢ Icc (-R) R)) :=
    (hu.continuous.comp continuous_mk3).continuousOn.mul (hdv_c 1)
  have hcR2 : ContinuousOn (fun p : ℝ × ℝ × ℝ =>
      u (mk3 p.1 p.2.1 p.2.2) * (fderiv ℝ φ (mk3 p.1 p.2.1 p.2.2) (EuclideanSpace.single 2 1)) 2)
      (Icc (-R) R ×ˢ (Icc (-R) R ×ˢ Icc (-R) R)) :=
    (hu.continuous.comp continuous_mk3).continuousOn.mul (hdv_c 2)
  have hsumL : (∫ a in (-R)..R, ∫ b in (-R)..R, ∫ c in (-R)..R,
      fderiv ℝ u (mk3 a b c) (φ (mk3 a b c))) =
      (∫ a in (-R)..R, ∫ b in (-R)..R, ∫ c in (-R)..R,
        fderiv ℝ u (mk3 a b c) (EuclideanSpace.single 0 1) * φ (mk3 a b c) 0) +
      (∫ a in (-R)..R, ∫ b in (-R)..R, ∫ c in (-R)..R,
        fderiv ℝ u (mk3 a b c) (EuclideanSpace.single 1 1) * φ (mk3 a b c) 1) +
      (∫ a in (-R)..R, ∫ b in (-R)..R, ∫ c in (-R)..R,
        fderiv ℝ u (mk3 a b c) (EuclideanSpace.single 2 1) * φ (mk3 a b c) 2) := by
    have hpt : ∀ a b c, fderiv ℝ u (mk3 a b c) (φ (mk3 a b c)) =
        (fderiv ℝ u (mk3 a b c) (EuclideanSpace.single 0 1) * φ (mk3 a b c) 0 +
         fderiv ℝ u (mk3 a b c) (EuclideanSpace.single 1 1) * φ (mk3 a b c) 1) +
        fderiv ℝ u (mk3 a b c) (EuclideanSpace.single 2 1) * φ (mk3 a b c) 2 := fun a b c => by
      conv_lhs => rw [← mk3_eta (φ (mk3 a b c))]
      rw [fderiv_apply_mk3]
    simp_rw [hpt]
    rw [box3_add hle (hcL0.add hcL1) hcL2, box3_add hle hcL0 hcL1]
  have hsumR : (∫ a in (-R)..R, ∫ b in (-R)..R, ∫ c in (-R)..R,
      u (mk3 a b c) * divergence φ (mk3 a b c)) =
      (∫ a in (-R)..R, ∫ b in (-R)..R, ∫ c in (-R)..R,
        u (mk3 a b c) * (fderiv ℝ φ (mk3 a b c) (EuclideanSpace.single 0 1)) 0) +
      (∫ a in (-R)..R, ∫ b in (-R)..R, ∫ c in (-R)..R,
        u (mk3 a b c) * (fderiv ℝ φ (mk3 a b c) (EuclideanSpace.single 1 1)) 1) +
      (∫ a in (-R)..R, ∫ b in (-R)..R, ∫ c in (-R)..R,
        u (mk3 a b c) * (fderiv ℝ φ (mk3 a b c) (EuclideanSpace.single 2 1)) 2) := by
    have hpt : ∀ a b c, u (mk3 a b c) * divergence φ (mk3 a b c) =
        (u (mk3 a b c) * (fderiv ℝ φ (mk3 a b c) (EuclideanSpace.single 0 1)) 0 +
         u (mk3 a b c) * (fderiv ℝ φ (mk3 a b c) (EuclideanSpace.single 1 1)) 1) +
        u (mk3 a b c) * (fderiv ℝ φ (mk3 a b c) (EuclideanSpace.single 2 1)) 2 := fun a b c => by
      unfold divergence; rw [Fin.sum_univ_three]; ring
    simp_rw [hpt]
    rw [box3_add hle (hcR0.add hcR1) hcR2, box3_add hle hcR0 hcR1]
  rw [hL_box, hR_box, hsumL, hsumR]
  linarith [hIBP0, hIBP1, hIBP2]

lemma mollify_fderiv_le_perimeter {D : Set E3} (hDm : MeasurableSet D)
    (hV : volume D ≠ ∞) (hP : perimeter D ≠ ∞) (η : ContDiffBump (0 : E3))
    {φ : E3 → E3} (hφ1 : ContDiff ℝ (1 : ℕ∞) φ) (hφs : HasCompactSupport φ)
    (hφn : ∀ x, ‖φ x‖ ≤ 1) :
    let u := convolution (η.normed volume) (D.indicator (fun _ => (1 : ℝ)))
      (ContinuousLinearMap.lsmul ℝ ℝ) volume
    ∫ x : E3, fderiv ℝ u x (φ x) ≤ (perimeter D).toReal := by
  intro u
  let ρ : E3 → ℝ := η.normed volume
  let ρ' : E3 → ℝ := fun z => ρ (-z)
  have hρ_c : Continuous ρ := (η.contDiff_normed (n := ⊤)).continuous
  have hρ_s : HasCompactSupport ρ := η.hasCompactSupport_normed
  have hρ_nn : ∀ x, 0 ≤ ρ x := η.nonneg_normed
  have hρ_int : ∫ x : E3, ρ x = 1 := η.integral_normed
  have hρ_ig : Integrable ρ volume := hρ_c.integrable_of_hasCompactSupport hρ_s
  have hρ'_c : Continuous ρ' := hρ_c.comp continuous_neg
  have hρ'_s : HasCompactSupport ρ' := hρ_s.comp_homeomorph (Homeomorph.neg E3)
  have hρ'_loc : LocallyIntegrable ρ' volume := hρ'_c.locallyIntegrable
  have hρ'_ig : Integrable ρ' volume := hρ'_c.integrable_of_hasCompactSupport hρ'_s
  have hρ'_int : ∫ z : E3, ρ' z = 1 := by
    change ∫ z : E3, ρ (-z) = 1
    rw [integral_neg_eq_self]; exact hρ_int
  have h1D_ig : Integrable (D.indicator (fun _ => (1 : ℝ))) volume :=
    (integrable_indicator_iff hDm).mpr (integrableOn_const hV)
  have hu_c1 : ContDiff ℝ (1 : ℕ∞) u :=
    hρ_s.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) η.contDiff_normed h1D_ig.locallyIntegrable
  rw [integral_fderiv_eq_neg_mul_divergence u φ hu_c1 hφ1 hφs]
  -- Define smoothed test field ψ = - convolution ρ' φ
  let ψ0 : E3 → E3 := convolution ρ' φ (ContinuousLinearMap.lsmul ℝ ℝ) volume
  let ψ : E3 → E3 := fun y => - ψ0 y
  have hψ1 : ContDiff ℝ (1 : ℕ∞) ψ :=
    (hφs.contDiff_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) hρ'_loc hφ1).neg
  have hψs : HasCompactSupport ψ :=
    (hρ'_s.convolution (ContinuousLinearMap.lsmul ℝ ℝ) hφs).neg
  have hψn : ∀ y, ‖ψ y‖ ≤ 1 := fun y => by
    dsimp only [ψ, ψ0, convolution]
    rw [norm_neg]
    calc ‖∫ t : E3, ρ' t • φ (y - t)‖
        ≤ ∫ t : E3, ‖ρ' t • φ (y - t)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t : E3, ρ' t := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) hρ'_ig (ae_of_all _ fun t => ?_)
          dsimp only
          rw [norm_smul, Real.norm_of_nonneg (hρ_nn (-t))]
          calc ρ' t * ‖φ (y - t)‖ ≤ ρ' t * 1 := mul_le_mul_of_nonneg_left (hφn _) (hρ_nn _)
            _ = ρ' t := mul_one _
      _ = 1 := hρ'_int
  have hdφ_c : Continuous (fun x => fderiv ℝ φ x) := hφ1.continuous_fderiv (by norm_num)
  have hdiv_c : Continuous (divergence φ) := by
    unfold divergence
    exact continuous_finsetSum _ fun k _ =>
      (EuclideanSpace.proj k).continuous.comp (hdφ_c.clm_apply continuous_const)
  have hdiv_s : HasCompactSupport (divergence φ) := by
    have hsub : Function.support (divergence φ) ⊆ tsupport φ := by
      intro x hx
      by_contra hnot
      have hev : φ =ᶠ[𝓝 x] fun _ => (0 : E3) := by
        filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hnot] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      have hfd0 : fderiv ℝ φ x = 0 := by rw [hev.fderiv_eq]; exact fderiv_const_apply (0 : E3)
      apply hx; unfold divergence; simp [hfd0]
    exact HasCompactSupport.of_support_subset_isCompact hφs.isCompact hsub
  have hdiv_ig : Integrable (divergence φ) volume := hdiv_c.integrable_of_hasCompactSupport hdiv_s
  have hdiv_ψ : ∀ y : E3, divergence ψ y = - ∫ x : E3, ρ (x - y) * divergence φ x := fun y => by
    have hψ_eq : ψ = - ψ0 := rfl
    have hfd := (hφs.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) hρ'_loc hφ1 y).neg.fderiv
    have hfd_apply : ∀ k : Fin 3,
        (fderiv ℝ ψ y (EuclideanSpace.single k 1)) k =
          - ∫ t : E3, ρ' t * (fderiv ℝ φ (y - t) (EuclideanSpace.single k 1)) k := fun k => by
      rw [hψ_eq, hfd]
      change (- (convolution ρ' (fderiv ℝ φ)
        (ContinuousLinearMap.precompR E3 (ContinuousLinearMap.lsmul ℝ ℝ)) volume y)
        (EuclideanSpace.single k 1)) k = _
      rw [PiLp.neg_apply]
      congr 1
      dsimp only [convolution]
      have hint_clm : Integrable (fun t : E3 =>
          (ContinuousLinearMap.precompR E3 (ContinuousLinearMap.lsmul ℝ ℝ) (ρ' t) (fderiv ℝ φ (y - t)))) volume := by
        have hc : Continuous (fun t : E3 =>
            ContinuousLinearMap.precompR E3 (ContinuousLinearMap.lsmul ℝ ℝ) (ρ' t) (fderiv ℝ φ (y - t))) :=
          ((ContinuousLinearMap.precompR E3 (ContinuousLinearMap.lsmul ℝ ℝ)).continuous.comp hρ'_c).clm_apply
            (hdφ_c.comp (continuous_const.sub continuous_id))
        have hs : HasCompactSupport (fun t : E3 =>
            ContinuousLinearMap.precompR E3 (ContinuousLinearMap.lsmul ℝ ℝ) (ρ' t) (fderiv ℝ φ (y - t))) :=
          hρ'_s.mono fun t ht => by
            intro h0; apply ht; simp [h0]
        exact hc.integrable_of_hasCompactSupport hs
      rw [ContinuousLinearMap.integral_apply hint_clm (EuclideanSpace.single k 1)]
      have hint_vec : Integrable (fun t : E3 => ρ' t • fderiv ℝ φ (y - t) (EuclideanSpace.single k 1)) volume := by
        have hc : Continuous (fun t : E3 => ρ' t • fderiv ℝ φ (y - t) (EuclideanSpace.single k 1)) :=
          hρ'_c.smul ((hdφ_c.comp (continuous_const.sub continuous_id)).clm_apply continuous_const)
        have hs : HasCompactSupport (fun t : E3 => ρ' t • fderiv ℝ φ (y - t) (EuclideanSpace.single k 1)) :=
          hρ'_s.mono fun t ht => by intro h0; apply ht; simp [h0]
        exact hc.integrable_of_hasCompactSupport hs
      change (EuclideanSpace.proj k) (∫ t : E3, ρ' t • fderiv ℝ φ (y - t) (EuclideanSpace.single k 1)) = _
      rw [← ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj k) hint_vec]
      simp [EuclideanSpace.proj]
    unfold divergence
    simp_rw [hfd_apply, Finset.sum_neg_distrib]
    congr 1
    rw [← integral_finsetSum]
    · have hpt : ∀ t : E3, (∑ k : Fin 3, ρ' t * (fderiv ℝ φ (y - t) (EuclideanSpace.single k 1)) k) =
          ρ' t * divergence φ (y - t) := fun t => by
        unfold divergence; rw [Finset.mul_sum]
      simp_rw [hpt]
      have hcov := integral_sub_left_eq_self (fun x : E3 => ρ (x - y) * divergence φ x) volume y
      have hrew : (fun t : E3 => ρ (y - t - y) * divergence φ (y - t)) =
          fun t : E3 => ρ' t * divergence φ (y - t) := by
        ext t; dsimp only [ρ']; congr 2; abel
      rw [hrew] at hcov
      exact hcov
    · intro k _
      have hc : Continuous (fun t : E3 => ρ' t * (fderiv ℝ φ (y - t) (EuclideanSpace.single k 1)) k) :=
        hρ'_c.mul ((EuclideanSpace.proj k).continuous.comp
          ((hdφ_c.comp (continuous_const.sub continuous_id)).clm_apply continuous_const))
      have hs : HasCompactSupport (fun t : E3 => ρ' t * (fderiv ℝ φ (y - t) (EuclideanSpace.single k 1)) k) :=
        hρ'_s.mono fun t ht => by intro h0; apply ht; simp [h0]
      exact hc.integrable_of_hasCompactSupport hs
  -- Fubini on F (x, y) = ρ (x - y) * D.indicator 1 y * divergence φ x
  let F : E3 × E3 → ℝ := fun p => ρ (p.1 - p.2) * D.indicator (fun _ => (1 : ℝ)) p.2 * divergence φ p.1
  have hF_meas : AEStronglyMeasurable F (volume.prod volume) :=
    (((hρ_c.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable).mul
      (((aestronglyMeasurable_const (b := (1 : ℝ))).indicator hDm).comp_snd)).mul
      ((hdiv_c.comp continuous_fst).aestronglyMeasurable)
  have hF_ig : Integrable F (volume.prod volume) := by
    rw [integrable_prod_iff hF_meas]
    refine ⟨ae_of_all _ fun x => ?_, ?_⟩
    · have h1 : Integrable (fun y : E3 => |divergence φ x| * ρ (x - y)) volume :=
        (hρ_ig.comp_sub_left x).const_mul _
      refine h1.mono' ?_ (ae_of_all _ fun y => ?_)
      · exact ((hρ_c.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
          ((aestronglyMeasurable_const (b := (1 : ℝ))).indicator hDm)).mul
          (aestronglyMeasurable_const (b := divergence φ x))
      · dsimp only [F]
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hρ_nn _)]
        have hle1 : |D.indicator (fun _ => (1 : ℝ)) y| ≤ 1 := by
          by_cases hy : y ∈ D <;> simp [hy]
        have h1' : ρ (x - y) * |D.indicator (fun _ => (1 : ℝ)) y| ≤ ρ (x - y) * 1 :=
          mul_le_mul_of_nonneg_left hle1 (hρ_nn _)
        rw [mul_one] at h1'
        calc ρ (x - y) * |D.indicator (fun _ => (1 : ℝ)) y| * |divergence φ x|
            ≤ ρ (x - y) * |divergence φ x| := mul_le_mul_of_nonneg_right h1' (abs_nonneg _)
          _ = |divergence φ x| * ρ (x - y) := mul_comm _ _
    · refine hdiv_ig.norm.mono' hF_meas.norm.integral_prod_right' (ae_of_all _ fun x => ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _), Real.norm_eq_abs]
      calc ∫ y : E3, ‖F (x, y)‖
          ≤ ∫ y : E3, |divergence φ x| * ρ (x - y) := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
              ((hρ_ig.comp_sub_left x).const_mul _) (ae_of_all _ fun y => ?_)
            dsimp only [F]
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hρ_nn _)]
            have hle1 : |D.indicator (fun _ => (1 : ℝ)) y| ≤ 1 := by
              by_cases hy : y ∈ D <;> simp [hy]
            calc ρ (x - y) * |D.indicator (fun _ => (1 : ℝ)) y| * |divergence φ x|
                ≤ ρ (x - y) * 1 * |divergence φ x| :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle1 (hρ_nn _)) (abs_nonneg _)
              _ = |divergence φ x| * ρ (x - y) := by ring
        _ = |divergence φ x| * ∫ y : E3, ρ (x - y) := integral_const_mul _ _
        _ = |divergence φ x| := by rw [integral_sub_left_eq_self ρ volume x, hρ_int, mul_one]
  have hfub : - ∫ x : E3, u x * divergence φ x = ∫ y in D, divergence ψ y := by
    have hL : ∫ x : E3, u x * divergence φ x = ∫ x : E3, ∫ y : E3, F (x, y) := by
      congr 1; ext x
      dsimp only [u, convolution, F]
      rw [← integral_mul_const]
      have hcov := integral_sub_left_eq_self
        (fun y : E3 => ρ (x - y) * D.indicator (fun _ => (1 : ℝ)) y * divergence φ x) volume x
      have hrew : (fun t : E3 => ρ (x - (x - t)) * D.indicator (fun _ => (1 : ℝ)) (x - t) * divergence φ x) =
          fun t : E3 => (ρ t * D.indicator (fun _ => (1 : ℝ)) (x - t)) * divergence φ x := by
        ext t; simp [sub_sub_cancel]
      rw [hrew] at hcov
      simpa [ContinuousLinearMap.lsmul_apply, smul_eq_mul] using hcov
    rw [hL, MeasureTheory.integral_integral_swap hF_ig, ← integral_neg]
    have hR : (fun y : E3 => - ∫ x : E3, F (x, y)) = D.indicator (divergence ψ) := by
      ext y
      by_cases hy : y ∈ D
      · simp only [Set.indicator_of_mem hy, hdiv_ψ y, F]
        congr 1; congr 1; ext x; simp
      · simp only [Set.indicator_of_notMem hy, F]
        simp
    rw [hR, integral_indicator hDm]
  rw [hfub]
  have hle_per : ENNReal.ofReal (∫ y in D, divergence ψ y) ≤ perimeter D :=
    le_iSup₂_of_le ψ ⟨hψ1, hψs, hψn⟩ le_rfl
  exact (ENNReal.ofReal_le_iff_le_toReal hP).mp hle_per

lemma mollify_rpow_bound {D : Set E3} (hDm : MeasurableSet D)
    (hV : volume D ≠ ∞) (hP : perimeter D ≠ ∞) (η : ContDiffBump (0 : E3)) :
    let u := convolution (η.normed volume) (D.indicator (fun _ => (1 : ℝ)))
      (ContinuousLinearMap.lsmul ℝ ℝ) volume
    36 * Real.pi * (∫ x : E3, (u x) ^ (3 / 2 : ℝ)) ^ 2 ≤ (perimeter D).toReal ^ 3 := by
  intro u
  let ρ : E3 → ℝ := η.normed volume
  have hρ_c : Continuous ρ := (η.contDiff_normed (n := ⊤)).continuous
  have hρ_s : HasCompactSupport ρ := η.hasCompactSupport_normed
  have hρ_nn : ∀ x, 0 ≤ ρ x := η.nonneg_normed
  have hρ_int : ∫ x : E3, ρ x = 1 := η.integral_normed
  have hρ_ig : Integrable ρ volume := hρ_c.integrable_of_hasCompactSupport hρ_s
  have h1D_ig : Integrable (D.indicator (fun _ => (1 : ℝ))) volume :=
    (integrable_indicator_iff hDm).mpr (integrableOn_const hV)
  have hu_cinf : ContDiff ℝ (⊤ : ℕ∞) u :=
    hρ_s.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) η.contDiff_normed h1D_ig.locallyIntegrable
  have hu_c : Continuous u := hu_cinf.continuous
  have hu_nn : ∀ x, 0 ≤ u x := fun x => by
    dsimp only [u, convolution]
    refine integral_nonneg fun t => ?_
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    exact mul_nonneg (hρ_nn t) (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
  have hu_le1 : ∀ x, u x ≤ 1 := fun x => by
    dsimp only [u, convolution]
    calc ∫ t : E3, ρ t * D.indicator (fun _ => (1 : ℝ)) (x - t)
        ≤ ∫ t : E3, ρ t := by
          refine integral_mono_of_nonneg (ae_of_all _ fun t =>
              mul_nonneg (hρ_nn t) (Set.indicator_nonneg (fun _ _ => zero_le_one) _))
            hρ_ig (ae_of_all _ fun t => ?_)
          by_cases h : x - t ∈ D <;> simp [h, hρ_nn t]
      _ = 1 := hρ_int
  have hu_ig_and_int : Integrable u volume ∧ ∫ x : E3, u x = volume.real D := by
    let G : E3 × E3 → ℝ := fun p => ρ p.2 * D.indicator (fun _ => (1 : ℝ)) (p.1 - p.2)
    have hG_meas : AEStronglyMeasurable G (volume.prod volume) :=
      (hρ_c.comp continuous_snd).aestronglyMeasurable.mul
        (((measurable_const.indicator hDm).comp (continuous_fst.sub continuous_snd).measurable).aestronglyMeasurable)
    have h1D_int : ∫ x : E3, D.indicator (fun _ => (1 : ℝ)) x = volume.real D := by
      rw [integral_indicator hDm, integral_const, smul_eq_mul, mul_one, Measure.real, Measure.restrict_apply_univ]
      rfl
    have hG_ig : Integrable G (volume.prod volume) := by
      rw [integrable_prod_iff' hG_meas]
      refine ⟨ae_of_all _ fun t => ?_, ?_⟩
      · exact (h1D_ig.comp_sub_right t).const_mul (ρ t)
      · have hnorm_eq : (fun t : E3 => ∫ x : E3, ‖G (x, t)‖) = fun t => ρ t * volume.real D := by
          ext t
          have hpt : (fun x : E3 => ‖G (x, t)‖) = fun x => ρ t * D.indicator (fun _ => (1 : ℝ)) (x - t) := by
            ext x; dsimp only [G]
            rw [Real.norm_of_nonneg (mul_nonneg (hρ_nn t) (Set.indicator_nonneg (fun _ _ => zero_le_one) _))]
          rw [hpt, integral_const_mul, integral_sub_right_eq_self (D.indicator (fun _ => (1 : ℝ))) t, h1D_int]
        rw [hnorm_eq]; exact hρ_ig.mul_const _
    have hu_eq : u = fun x => ∫ t : E3, G (x, t) := by
      ext x; dsimp only [u, convolution, G]; simp [ContinuousLinearMap.lsmul_apply, smul_eq_mul, ρ]
    rw [hu_eq]
    refine ⟨hG_ig.integral_prod_left, ?_⟩
    rw [MeasureTheory.integral_integral_swap hG_ig]
    have hinner : (fun t : E3 => ∫ x : E3, G (x, t)) = fun t => ρ t * volume.real D := by
      ext t; dsimp only [G]
      rw [integral_const_mul, integral_sub_right_eq_self (D.indicator (fun _ => (1 : ℝ))) t, h1D_int]
    rw [hinner, integral_mul_const, hρ_int, one_mul]
  have hu_ig : Integrable u volume := hu_ig_and_int.1
  have hu_int : ∫ x : E3, u x = volume.real D := hu_ig_and_int.2
  have hu32_ig : Integrable (fun x : E3 => (u x) ^ (3 / 2 : ℝ)) volume := by
    refine hu_ig.mono' ((hu_c.rpow_const (fun _ => Or.inr (by norm_num))).aestronglyMeasurable)
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hu_nn x) _)]
    have h1 : (u x) ^ (3 / 2 : ℝ) ≤ (u x) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge' (hu_nn x) (hu_le1 x) (by norm_num) (by norm_num)
    simpa [Real.rpow_one] using h1
  -- Smooth radial cutoff χ0 on unit ball
  let χ0 : ContDiffBump (0 : E3) := ⟨1, 2, by norm_num, by norm_num⟩
  have hχ0_cinf : ContDiff ℝ (⊤ : ℕ∞) χ0 := χ0.contDiff
  have hχ0_s : HasCompactSupport (χ0 : E3 → ℝ) := χ0.hasCompactSupport
  have hfdχ0_s : HasCompactSupport (fun x => ‖fderiv ℝ (χ0 : E3 → ℝ) x‖) := by
    refine HasCompactSupport.of_support_subset_isCompact hχ0_s.isCompact fun x hx => ?_
    by_contra hnot
    have hev : (χ0 : E3 → ℝ) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [(isClosed_tsupport (χ0 : E3 → ℝ)).isOpen_compl.mem_nhds hnot] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    apply hx; dsimp only; rw [hev.fderiv_eq, fderiv_const_apply (0 : ℝ), norm_zero]
  obtain ⟨C0, hC0_nn, hC0⟩ : ∃ C0 : ℝ, 0 ≤ C0 ∧ ∀ x : E3, ‖fderiv ℝ (χ0 : E3 → ℝ) x‖ ≤ C0 := by
    obtain ⟨C, hC⟩ := hfdχ0_s.exists_bound_of_continuous (hχ0_cinf.continuous_fderiv (by simp)).norm
    exact ⟨max C 0, le_max_right _ _, fun x => (le_abs_self _).trans
      ((by simpa [Real.norm_eq_abs] using hC x : |‖fderiv ℝ (χ0 : E3 → ℝ) x‖| ≤ C).trans (le_max_left _ _))⟩
  -- For every R ≥ 1, apply sharp_sobolev_3d to v_R = χ_R * u
  have hR_bound : ∀ R : ℝ, 1 ≤ R →
      36 * Real.pi * (∫ x in Metric.closedBall (0 : E3) R, (u x) ^ (3 / 2 : ℝ)) ^ 2 ≤
        ((perimeter D).toReal + (C0 / R) * volume.real D) ^ 3 := fun R hR1 => by
    have hR_pos : 0 < R := by linarith
    let χR : E3 → ℝ := fun x => χ0 ((1 / R) • x)
    have hχR_cinf : ContDiff ℝ (⊤ : ℕ∞) χR :=
      hχ0_cinf.comp (contDiff_const_smul (1 / R))
    have hχR_s : HasCompactSupport χR := by
      have heq : χR = (χ0 : E3 → ℝ) ∘ (Homeomorph.smulOfNeZero (1 / R) (by positivity)) := rfl
      rw [heq]; exact hχ0_s.comp_homeomorph _
    have hχR_nn : ∀ x, 0 ≤ χR x := fun x => χ0.nonneg
    have hχR_le1 : ∀ x, χR x ≤ 1 := fun x => χ0.le_one
    have hχR_one : ∀ x ∈ Metric.closedBall (0 : E3) R, χR x = 1 := fun x hx => by
      apply χ0.one_of_mem_closedBall
      rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      calc (1 / R) * ‖x‖ ≤ (1 / R) * R := mul_le_mul_of_nonneg_left hx (by positivity)
        _ = 1 := one_div_mul_cancel hR_pos.ne'
    have hfdχR_le : ∀ x : E3, ‖fderiv ℝ χR x‖ ≤ C0 / R := fun x => by
      have hd : HasFDerivAt χR ((fderiv ℝ (χ0 : E3 → ℝ) ((1 / R) • x)).comp
          ((1 / R) • ContinuousLinearMap.id ℝ E3)) x := by
        have h1 := ((hχ0_cinf.differentiable (by simp)).differentiableAt (x := (1 / R) • x)).hasFDerivAt
        have h2 : HasFDerivAt (fun y : E3 => (1 / R) • y) ((1 / R) • ContinuousLinearMap.id ℝ E3) x :=
          (hasFDerivAt_id x).const_smul (1 / R)
        exact h1.comp x h2
      rw [hd.fderiv]
      calc ‖(fderiv ℝ (χ0 : E3 → ℝ) ((1 / R) • x)).comp ((1 / R) • ContinuousLinearMap.id ℝ E3)‖
          ≤ ‖fderiv ℝ (χ0 : E3 → ℝ) ((1 / R) • x)‖ * ‖(1 / R) • ContinuousLinearMap.id ℝ E3‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ C0 * (1 / R) := by
            refine mul_le_mul (hC0 _) ?_ (norm_nonneg _) hC0_nn
            rw [norm_smul, Real.norm_of_nonneg (by positivity)]
            calc (1 / R) * ‖ContinuousLinearMap.id ℝ E3‖ ≤ (1 / R) * 1 :=
                  mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (by positivity)
              _ = 1 / R := mul_one _
        _ = C0 / R := by ring
    -- Key estimate: ∫ χR * ‖fderiv u‖ ≤ (perimeter D).toReal
    have hχR_grad : ∫ x : E3, χR x * ‖fderiv ℝ u x‖ ≤ (perimeter D).toReal := by
      have hχR_ig : Integrable χR volume := hχR_cinf.continuous.integrable_of_hasCompactSupport hχR_s
      have hχR_nn_int : 0 ≤ ∫ x : E3, χR x := integral_nonneg hχR_nn
      have hχR_g_ig : Integrable (fun x : E3 => χR x * ‖fderiv ℝ u x‖) volume := by
        refine (hχR_cinf.continuous.mul (hu_cinf.continuous_fderiv (by simp)).norm).integrable_of_hasCompactSupport ?_
        exact hχR_s.mono fun x hx h0 => hx (by simp [h0])
      refine le_of_forall_pos_le_add fun ε hε => ?_
      set M := (∫ x : E3, χR x) + 1
      have hM_pos : 0 < M := by linarith
      set δ := ε / M
      have hδ_pos : 0 < δ := div_pos hε hM_pos
      let g : E3 → E3 := fun x => (InnerProductSpace.toDual ℝ E3).symm (fderiv ℝ u x)
      let φδ : E3 → E3 := fun x => (χR x / Real.sqrt (‖g x‖ ^ 2 + δ ^ 2)) • g x
      have hg_c1 : ContDiff ℝ (1 : ℕ∞) g :=
        (InnerProductSpace.toDual ℝ E3).symm.toContinuousLinearMap.contDiff.comp
          (hu_cinf.fderiv_right (by norm_cast))
      have hden_c1 : ContDiff ℝ (1 : ℕ∞) (fun x : E3 => Real.sqrt (‖g x‖ ^ 2 + δ ^ 2)) := by
        have hsq : ContDiff ℝ (1 : ℕ∞) (fun x : E3 => ‖g x‖ ^ 2 + δ ^ 2) := by
          have : (fun x : E3 => ‖g x‖ ^ 2 + δ ^ 2) = fun x => inner ℝ (g x) (g x) + δ ^ 2 := by
            ext x; rw [real_inner_self_eq_norm_sq]
          rw [this]; exact (hg_c1.inner ℝ hg_c1).add contDiff_const
        exact hsq.sqrt fun x => by positivity
      have hφδ_c1 : ContDiff ℝ (1 : ℕ∞) φδ :=
        ((hχR_cinf.of_le (by simp)).div hden_c1 fun x => (Real.sqrt_pos.mpr (by positivity)).ne').smul hg_c1
      have hφδ_s : HasCompactSupport φδ := hχR_s.mono fun x hx h0 => hx (by simp [φδ, h0])
      have hφδ_n : ∀ x, ‖φδ x‖ ≤ 1 := fun x => by
        dsimp only [φδ]
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg (hχR_nn x) (Real.sqrt_nonneg _))]
        have hle_sr : ‖g x‖ ≤ Real.sqrt (‖g x‖ ^ 2 + δ ^ 2) := by
          calc ‖g x‖ = Real.sqrt (‖g x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
            _ ≤ Real.sqrt (‖g x‖ ^ 2 + δ ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        calc χR x / Real.sqrt (‖g x‖ ^ 2 + δ ^ 2) * ‖g x‖
            ≤ 1 / Real.sqrt (‖g x‖ ^ 2 + δ ^ 2) * Real.sqrt (‖g x‖ ^ 2 + δ ^ 2) := by
              refine mul_le_mul (div_le_div_of_nonneg_right (hχR_le1 x) (Real.sqrt_nonneg _)) hle_sr
                (norm_nonneg _) (div_nonneg zero_le_one (Real.sqrt_nonneg _))
          _ = 1 := one_div_mul_cancel (Real.sqrt_pos.mpr (by positivity)).ne'
      have hper_δ := mollify_fderiv_le_perimeter hDm hV hP η hφδ_c1 hφδ_s hφδ_n
      have hpt_δ : ∀ x : E3, χR x * ‖fderiv ℝ u x‖ - δ * χR x ≤ fderiv ℝ u x (φδ x) := fun x => by
        dsimp only [φδ]
        rw [map_smul, smul_eq_mul]
        have hgn : ‖g x‖ = ‖fderiv ℝ u x‖ := (InnerProductSpace.toDual ℝ E3).symm.norm_map _
        have hfg : fderiv ℝ u x (g x) = ‖g x‖ ^ 2 := by
          rw [← InnerProductSpace.toDual_symm_apply, real_inner_self_eq_norm_sq]
        rw [hfg, ← hgn]
        set t := ‖g x‖
        have ht : 0 ≤ t := norm_nonneg _
        have hsr_pos : 0 < Real.sqrt (t ^ 2 + δ ^ 2) := Real.sqrt_pos.mpr (by positivity)
        have hsr_le : Real.sqrt (t ^ 2 + δ ^ 2) ≤ t + δ := by
          rw [Real.sqrt_le_left (by positivity)]; nlinarith
        have hkey : t - δ ≤ t ^ 2 / Real.sqrt (t ^ 2 + δ ^ 2) := by
          rw [le_div_iff₀ hsr_pos]
          have h1 : (t - δ) * Real.sqrt (t ^ 2 + δ ^ 2) ≤ t * (t + δ) - δ * t := by
            have h2 : t * Real.sqrt (t ^ 2 + δ ^ 2) ≤ t * (t + δ) := mul_le_mul_of_nonneg_left hsr_le ht
            have h3 : δ * t ≤ δ * Real.sqrt (t ^ 2 + δ ^ 2) := by
              refine mul_le_mul_of_nonneg_left ?_ hδ_pos.le
              calc t = Real.sqrt (t ^ 2) := (Real.sqrt_sq ht).symm
                _ ≤ Real.sqrt (t ^ 2 + δ ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
            linarith
          nlinarith
        have hmul := mul_le_mul_of_nonneg_left hkey (hχR_nn x)
        have hring : χR x * (t ^ 2 / Real.sqrt (t ^ 2 + δ ^ 2)) = χR x / Real.sqrt (t ^ 2 + δ ^ 2) * t ^ 2 := by ring
        linarith
      have hint_rhs : Integrable (fun x : E3 => fderiv ℝ u x (φδ x)) volume := by
        refine ((hu_cinf.continuous_fderiv (by simp)).clm_apply hφδ_c1.continuous).integrable_of_hasCompactSupport ?_
        exact hφδ_s.mono fun x hx h0 => hx (by simp [h0])
      have hint_le : ∫ x : E3, (χR x * ‖fderiv ℝ u x‖ - δ * χR x) ≤ ∫ x : E3, fderiv ℝ u x (φδ x) :=
        integral_mono (hχR_g_ig.sub (hχR_ig.const_mul δ)) hint_rhs hpt_δ
      rw [integral_sub hχR_g_ig (hχR_ig.const_mul δ), integral_const_mul] at hint_le
      have hδ_err : δ * ∫ x : E3, χR x ≤ ε := by
        dsimp only [δ, M]
        calc ε / ((∫ x : E3, χR x) + 1) * ∫ x : E3, χR x
            ≤ ε / ((∫ x : E3, χR x) + 1) * ((∫ x : E3, χR x) + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = ε := div_mul_cancel₀ ε hM_pos.ne'
      linarith
    -- Apply sharp_sobolev_3d to v = χR * u
    let v : E3 → ℝ := fun x => χR x * u x
    have hv_cinf : ContDiff ℝ (⊤ : ℕ∞) v := hχR_cinf.mul hu_cinf
    have hv_s : HasCompactSupport v := hχR_s.mono fun x hx h0 => hx (by simp [v, h0])
    have hv_nn : ∀ x, 0 ≤ v x := fun x => mul_nonneg (hχR_nn x) (hu_nn x)
    have hsob := sharp_sobolev_3d v hv_cinf hv_s hv_nn
    have hv_grad_le : ∫ x : E3, ‖fderiv ℝ v x‖ ≤ (perimeter D).toReal + (C0 / R) * volume.real D := by
      have hpt : ∀ x : E3, ‖fderiv ℝ v x‖ ≤ χR x * ‖fderiv ℝ u x‖ + (C0 / R) * u x := fun x => by
        have hd : HasFDerivAt v (χR x • fderiv ℝ u x + u x • fderiv ℝ χR x) x :=
          ((hχR_cinf.differentiable (by simp)).differentiableAt.hasFDerivAt).mul
            ((hu_cinf.differentiable (by simp)).differentiableAt.hasFDerivAt)
        rw [hd.fderiv]
        calc ‖χR x • fderiv ℝ u x + u x • fderiv ℝ χR x‖
            ≤ ‖χR x • fderiv ℝ u x‖ + ‖u x • fderiv ℝ χR x‖ := norm_add_le _ _
          _ = χR x * ‖fderiv ℝ u x‖ + u x * ‖fderiv ℝ χR x‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg (hχR_nn x), Real.norm_of_nonneg (hu_nn x)]
          _ ≤ χR x * ‖fderiv ℝ u x‖ + u x * (C0 / R) :=
              add_le_add_right (mul_le_mul_of_nonneg_left (hfdχR_le x) (hu_nn x)) _
          _ = χR x * ‖fderiv ℝ u x‖ + (C0 / R) * u x := by ring
      have hχR_g_ig : Integrable (fun x : E3 => χR x * ‖fderiv ℝ u x‖) volume := by
        refine (hχR_cinf.continuous.mul (hu_cinf.continuous_fderiv (by simp)).norm).integrable_of_hasCompactSupport ?_
        exact hχR_s.mono fun x hx h0 => hx (by simp [h0])
      have hv_g_ig : Integrable (fun x : E3 => ‖fderiv ℝ v x‖) volume := by
        refine (hv_cinf.continuous_fderiv (by simp)).norm.integrable_of_hasCompactSupport ?_
        refine HasCompactSupport.of_support_subset_isCompact hv_s.isCompact fun x hx => ?_
        by_contra hnot
        have hev : v =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
          filter_upwards [(isClosed_tsupport v).isOpen_compl.mem_nhds hnot] with y hy
          exact image_eq_zero_of_notMem_tsupport hy
        apply hx; dsimp only; rw [hev.fderiv_eq, fderiv_const_apply (0 : ℝ), norm_zero]
      calc ∫ x : E3, ‖fderiv ℝ v x‖
          ≤ ∫ x : E3, (χR x * ‖fderiv ℝ u x‖ + (C0 / R) * u x) :=
            integral_mono hv_g_ig (hχR_g_ig.add (hu_ig.const_mul _)) hpt
        _ = (∫ x : E3, χR x * ‖fderiv ℝ u x‖) + (C0 / R) * ∫ x : E3, u x := by
            rw [integral_add hχR_g_ig (hu_ig.const_mul _), integral_const_mul]
        _ ≤ (perimeter D).toReal + (C0 / R) * volume.real D := by
            rw [hu_int]; linarith
    have hv_low : ∫ x in Metric.closedBall (0 : E3) R, (u x) ^ (3 / 2 : ℝ) ≤
        ∫ x : E3, (v x) ^ (3 / 2 : ℝ) := by
      have hv32_ig : Integrable (fun x : E3 => (v x) ^ (3 / 2 : ℝ)) volume :=
        (hv_cinf.continuous.rpow_const (fun _ => Or.inr (by norm_num))).integrable_of_hasCompactSupport
          (hv_s.mono fun x hx h0 => hx (by dsimp only; rw [h0, Real.zero_rpow (by norm_num)]))
      calc ∫ x in Metric.closedBall (0 : E3) R, (u x) ^ (3 / 2 : ℝ)
          = ∫ x in Metric.closedBall (0 : E3) R, (v x) ^ (3 / 2 : ℝ) := by
            refine setIntegral_congr_fun measurableSet_closedBall fun x hx => ?_
            dsimp only [v]; rw [hχR_one x hx, one_mul]
        _ ≤ ∫ x : E3, (v x) ^ (3 / 2 : ℝ) :=
            setIntegral_le_integral hv32_ig (ae_of_all _ fun x => Real.rpow_nonneg (hv_nn x) _)
    have hnn1 : 0 ≤ ∫ x in Metric.closedBall (0 : E3) R, (u x) ^ (3 / 2 : ℝ) :=
      setIntegral_nonneg measurableSet_closedBall fun x _ => Real.rpow_nonneg (hu_nn x) _
    have hnn2 : 0 ≤ ∫ x : E3, ‖fderiv ℝ v x‖ := integral_nonneg fun _ => norm_nonneg _
    calc 36 * Real.pi * (∫ x in Metric.closedBall (0 : E3) R, (u x) ^ (3 / 2 : ℝ)) ^ 2
        ≤ 36 * Real.pi * (∫ x : E3, (v x) ^ (3 / 2 : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnn1 hv_low 2) (by positivity)
      _ ≤ (∫ x : E3, ‖fderiv ℝ v x‖) ^ 3 := hsob
      _ ≤ ((perimeter D).toReal + (C0 / R) * volume.real D) ^ 3 :=
          pow_le_pow_left₀ hnn2 hv_grad_le 3
  -- Take R = (n + 1 : ℕ) → ∞
  have htendL : Tendsto (fun n : ℕ => 36 * Real.pi *
      (∫ x in Metric.closedBall (0 : E3) ((n : ℝ) + 1), (u x) ^ (3 / 2 : ℝ)) ^ 2)
      atTop (𝓝 (36 * Real.pi * (∫ x : E3, (u x) ^ (3 / 2 : ℝ)) ^ 2)) := by
    have htendI : Tendsto (fun n : ℕ => ∫ x in Metric.closedBall (0 : E3) ((n : ℝ) + 1), (u x) ^ (3 / 2 : ℝ))
        atTop (𝓝 (∫ x : E3, (u x) ^ (3 / 2 : ℝ))) := by
      have heq : ∀ n : ℕ, ∫ x in Metric.closedBall (0 : E3) ((n : ℝ) + 1), (u x) ^ (3 / 2 : ℝ) =
          ∫ x : E3, (Metric.closedBall (0 : E3) ((n : ℝ) + 1)).indicator (fun x => (u x) ^ (3 / 2 : ℝ)) x :=
        fun n => (integral_indicator measurableSet_closedBall).symm
      simp_rw [heq]
      refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun x => (u x) ^ (3 / 2 : ℝ)) ?_ hu32_ig ?_ ?_
      · intro n; exact hu32_ig.aestronglyMeasurable.indicator measurableSet_closedBall
      · intro n; refine ae_of_all _ fun x => ?_
        by_cases hx : x ∈ Metric.closedBall (0 : E3) ((n : ℝ) + 1)
        · simp [hx, Real.norm_of_nonneg (Real.rpow_nonneg (hu_nn x) _)]
        · simp [hx, Real.rpow_nonneg (hu_nn x)]
      · refine ae_of_all _ fun x => ?_
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop (Nat.ceil ‖x‖)] with n hn
        have hx : x ∈ Metric.closedBall (0 : E3) ((n : ℝ) + 1) := by
          rw [Metric.mem_closedBall, dist_zero_right]
          have : ‖x‖ ≤ (Nat.ceil ‖x‖ : ℝ) := Nat.le_ceil _
          have : (Nat.ceil ‖x‖ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
          linarith
        simp [hx]
    exact (htendI.pow 2).const_mul (36 * Real.pi)
  have htendR : Tendsto (fun n : ℕ => ((perimeter D).toReal + (C0 / ((n : ℝ) + 1)) * volume.real D) ^ 3)
      atTop (𝓝 ((perimeter D).toReal ^ 3)) := by
    have h0 : Tendsto (fun n : ℕ => C0 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h1 := ((tendsto_const_nhds (x := (perimeter D).toReal)).add (h0.mul_const (volume.real D))).pow 3
    simpa using h1
  exact le_of_tendsto_of_tendsto htendL htendR
    (Eventually.of_forall fun n => hR_bound ((n : ℝ) + 1) (by linarith [Nat.cast_nonneg (α := ℝ) n]))

lemma perimeter_congr_ae {D1 D2 : Set E3} (h : D1 =ᵐ[volume] D2) : perimeter D1 = perimeter D2 := by
  unfold perimeter
  congr 1; ext φ; congr 1; ext _
  rw [setIntegral_congr_set h]

theorem isoperimetric_3d :
    ∀ D : Set E3, NullMeasurableSet D volume → volume D ≠ ∞ → perimeter D ≠ ∞ →
      36 * Real.pi * (volume.real D) ^ 2 ≤ (perimeter D).toReal ^ 3 := by
  intro D hD hV hP
  let D' := toMeasurable volume D
  have hD'm : MeasurableSet D' := measurableSet_toMeasurable volume D
  have hae : D =ᵐ[volume] D' := hD.toMeasurable_ae_eq.symm
  have hVeq : volume D' = volume D := measure_congr hae.symm
  have hV' : volume D' ≠ ∞ := by rwa [hVeq]
  have hPeq : perimeter D' = perimeter D := perimeter_congr_ae hae.symm
  have hP' : perimeter D' ≠ ∞ := by rwa [hPeq]
  have hVr : volume.real D' = volume.real D := by simp [Measure.real, hVeq]
  rw [← hVr, ← hPeq]
  let η : ℕ → ContDiffBump (0 : E3) := fun n =>
    ⟨1 / (2 * ((n : ℝ) + 1)), 1 / ((n : ℝ) + 1), by positivity, by
      have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have h1 : (1 : ℝ) / (2 * ((n : ℝ) + 1)) < 1 / ((n : ℝ) + 1) := by
        rw [div_lt_div_iff₀ (by positivity) hn]; linarith
      exact h1⟩
  let u : ℕ → E3 → ℝ := fun n =>
    convolution ((η n).normed volume) (D'.indicator (fun _ => (1 : ℝ)))
      (ContinuousLinearMap.lsmul ℝ ℝ) volume
  have h1D_ig : Integrable (D'.indicator (fun _ => (1 : ℝ))) volume :=
    (integrable_indicator_iff hD'm).mpr (integrableOn_const hV')
  have hae_conv : ∀ᵐ x : E3 ∂volume, Tendsto (fun n => u n x) atTop (𝓝 (D'.indicator (fun _ => (1 : ℝ)) x)) := by
    refine ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (K := 2) ?_ ?_ h1D_ig.locallyIntegrable
    · exact tendsto_one_div_add_atTop_nhds_zero_nat
    · refine Eventually.of_forall fun n => ?_
      change 1 / ((n : ℝ) + 1) ≤ 2 * (1 / (2 * ((n : ℝ) + 1)))
      have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hn]; linarith
  have hu_nn : ∀ n x, 0 ≤ u n x := fun n x => by
    dsimp only [u, convolution]
    refine integral_nonneg fun t => ?_
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    exact mul_nonneg ((η n).nonneg_normed t) (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
  have hu_c : ∀ n, Continuous (u n) := fun n =>
    ((η n).hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      ((η n).contDiff_normed (n := ⊤)) h1D_ig.locallyIntegrable).continuous
  set M := Real.sqrt ((perimeter D').toReal ^ 3 / (36 * Real.pi))
  have hM_nn : 0 ≤ M := Real.sqrt_nonneg _
  have hM_bound : ∀ n : ℕ, ∫⁻ x : E3, ENNReal.ofReal ((u n x) ^ (3 / 2 : ℝ)) ≤ ENNReal.ofReal M := fun n => by
    have hmb := mollify_rpow_bound hD'm hV' hP' (η n)
    have hint_le : ∫ x : E3, (u n x) ^ (3 / 2 : ℝ) ≤ M := by
      have hsq : (∫ x : E3, (u n x) ^ (3 / 2 : ℝ)) ^ 2 ≤ (perimeter D').toReal ^ 3 / (36 * Real.pi) := by
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < 36 * Real.pi)]; linarith
      calc ∫ x : E3, (u n x) ^ (3 / 2 : ℝ)
          ≤ Real.sqrt ((∫ x : E3, (u n x) ^ (3 / 2 : ℝ)) ^ 2) := by
            rw [Real.sqrt_sq (integral_nonneg fun x => Real.rpow_nonneg (hu_nn n x) _)]
        _ ≤ M := Real.sqrt_le_sqrt hsq
    have hu_ig : Integrable (fun x : E3 => (u n x) ^ (3 / 2 : ℝ)) volume := by
      have hle1 : ∀ x, u n x ≤ 1 := fun x => by
        dsimp only [u, convolution]
        calc ∫ t : E3, (η n).normed volume t * D'.indicator (fun _ => (1 : ℝ)) (x - t)
            ≤ ∫ t : E3, (η n).normed volume t := by
              refine integral_mono_of_nonneg (ae_of_all _ fun t =>
                  mul_nonneg ((η n).nonneg_normed t) (Set.indicator_nonneg (fun _ _ => zero_le_one) _))
                ((((η n).contDiff_normed (n := ⊤)).continuous.integrable_of_hasCompactSupport (μ := volume)
                  ((η n).hasCompactSupport_normed (μ := volume))))
                (ae_of_all _ fun t => ?_)
              by_cases h : x - t ∈ D' <;> simp [h, (η n).nonneg_normed t]
          _ = 1 := (η n).integral_normed
      have hρ_ig : Integrable ((η n).normed volume) volume :=
        ((η n).contDiff_normed (n := ⊤)).continuous.integrable_of_hasCompactSupport
          ((η n).hasCompactSupport_normed (μ := volume))
      have hG_meas : AEStronglyMeasurable (fun p : E3 × E3 => (η n).normed volume p.2 * D'.indicator (fun _ => (1 : ℝ)) (p.1 - p.2))
          (volume.prod volume) :=
        (((η n).contDiff_normed (n := ⊤)).continuous.comp continuous_snd).aestronglyMeasurable.mul
          (((measurable_const.indicator hD'm).comp (continuous_fst.sub continuous_snd).measurable).aestronglyMeasurable)
      have hG_ig : Integrable (fun p : E3 × E3 => (η n).normed volume p.2 * D'.indicator (fun _ => (1 : ℝ)) (p.1 - p.2))
          (volume.prod volume) := by
        rw [integrable_prod_iff' hG_meas]
        refine ⟨ae_of_all _ fun t => (h1D_ig.comp_sub_right t).const_mul ((η n).normed volume t), ?_⟩
        have heq : (fun t : E3 => ∫ x : E3, ‖(η n).normed volume t * D'.indicator (fun _ => (1 : ℝ)) (x - t)‖) =
            fun t => (η n).normed volume t * volume.real D' := by
          ext t
          have hpt : (fun x : E3 => ‖(η n).normed volume t * D'.indicator (fun _ => (1 : ℝ)) (x - t)‖) =
              fun x => (η n).normed volume t * D'.indicator (fun _ => (1 : ℝ)) (x - t) := by
            ext x; exact Real.norm_of_nonneg (mul_nonneg ((η n).nonneg_normed t) (Set.indicator_nonneg (fun _ _ => zero_le_one) _))
          have h1D_int : ∫ x : E3, D'.indicator (fun _ => (1 : ℝ)) x = volume.real D' := by
            rw [integral_indicator hD'm, integral_const, smul_eq_mul, mul_one, Measure.real, Measure.restrict_apply_univ]
            rfl
          rw [hpt, integral_const_mul, integral_sub_right_eq_self (D'.indicator (fun _ => (1 : ℝ))) t, h1D_int]
        rw [heq]; exact hρ_ig.mul_const _
      have hu_ig0 : Integrable (u n) volume := by
        have : u n = fun x => ∫ t : E3, (η n).normed volume t * D'.indicator (fun _ => (1 : ℝ)) (x - t) := by
          ext x; dsimp only [u, convolution]; simp [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
        rw [this]; exact hG_ig.integral_prod_left
      refine hu_ig0.mono' (((hu_c n).rpow_const (fun _ => Or.inr (by norm_num))).aestronglyMeasurable)
        (ae_of_all _ fun x => ?_)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (hu_nn n x) _)]
      have h1 : (u n x) ^ (3 / 2 : ℝ) ≤ (u n x) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge' (hu_nn n x) (hle1 x) (by norm_num) (by norm_num)
      simpa [Real.rpow_one] using h1
    rw [← ofReal_integral_eq_lintegral_ofReal hu_ig (ae_of_all _ fun x => Real.rpow_nonneg (hu_nn n x) _)]
    exact ENNReal.ofReal_le_ofReal hint_le
  -- Apply Fatou's lemma
  have hvol_le : volume D' ≤ ENNReal.ofReal M := by
    have hvol_eq : volume D' = ∫⁻ x : E3, ENNReal.ofReal (D'.indicator (fun _ => (1 : ℝ)) x) := by
      have : (fun x : E3 => ENNReal.ofReal (D'.indicator (fun _ => (1 : ℝ)) x)) =
          D'.indicator (fun _ => (1 : ℝ≥0∞)) := by
        ext x; by_cases hx : x ∈ D' <;> simp [hx]
      rw [this, lintegral_indicator hD'm]; simp
    have hae_liminf : ∀ᵐ x : E3 ∂volume,
        ENNReal.ofReal (D'.indicator (fun _ => (1 : ℝ)) x) =
          liminf (fun n => ENNReal.ofReal ((u n x) ^ (3 / 2 : ℝ))) atTop := by
      filter_upwards [hae_conv] with x hx
      have htend : Tendsto (fun n => ENNReal.ofReal ((u n x) ^ (3 / 2 : ℝ))) atTop
          (𝓝 (ENNReal.ofReal ((D'.indicator (fun _ => (1 : ℝ)) x) ^ (3 / 2 : ℝ)))) :=
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          ((Continuous.rpow_const continuous_id (fun _ => Or.inr (by norm_num))).continuousAt.tendsto.comp hx)
      have hind : (D'.indicator (fun _ => (1 : ℝ)) x) ^ (3 / 2 : ℝ) = D'.indicator (fun _ => (1 : ℝ)) x := by
        by_cases h : x ∈ D' <;> simp [h]
      rw [hind] at htend
      exact htend.liminf_eq.symm
    calc volume D'
        = ∫⁻ x : E3, ENNReal.ofReal (D'.indicator (fun _ => (1 : ℝ)) x) := hvol_eq
      _ = ∫⁻ x : E3, liminf (fun n => ENNReal.ofReal ((u n x) ^ (3 / 2 : ℝ))) atTop := lintegral_congr_ae hae_liminf
      _ ≤ liminf (fun n => ∫⁻ x : E3, ENNReal.ofReal ((u n x) ^ (3 / 2 : ℝ))) atTop :=
          lintegral_liminf_le fun n =>
            ENNReal.measurable_ofReal.comp ((hu_c n).rpow_const (fun _ => Or.inr (by norm_num))).measurable
      _ ≤ ENNReal.ofReal M := liminf_le_of_le ⟨0, Eventually.of_forall fun _ => bot_le⟩
          (fun b hb => le_trans (by
            obtain ⟨n, hn⟩ := hb.exists
            exact hn.trans (hM_bound n)) le_rfl)
  have hVr_le : volume.real D' ≤ M := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_le
    rwa [ENNReal.toReal_ofReal hM_nn] at this
  have hsq : (volume.real D') ^ 2 ≤ (perimeter D').toReal ^ 3 / (36 * Real.pi) := by
    calc (volume.real D') ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ ENNReal.toReal_nonneg hVr_le 2
      _ = (perimeter D').toReal ^ 3 / (36 * Real.pi) := Real.sq_sqrt (by positivity)
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < 36 * Real.pi)] at hsq
  nlinarith

end FCCIso

theorem OMA.solution : OMA.R_least_surface_cells_around_unit_spheres_fcc_R1.H1 :=
  FCCIso.isoperimetric_3d
