import OMAStatements.S_topp_12_dynamic_planar_hull_line_stabbing

open Set
open OMA.S_topp_12_dynamic_planar_hull_line_stabbing

namespace OMA.S_topp_12_dynamic_planar_hull_line_stabbing

noncomputable section

private def X (F : Frame) : Point →ᵃ[ℝ] ℝ :=
  AffineMap.fst.comp F.toAffineMap

private def Y (F : Frame) : Point →ᵃ[ℝ] ℝ :=
  AffineMap.snd.comp F.toAffineMap

private def cut (F : Frame) (t : ℝ) : Point := F.symm (0, t)

private lemma x_cut (F : Frame) (t : ℝ) : X F (cut F t) = 0 := by
  change (F (F.symm (0, t))).1 = 0
  rw [F.apply_symm_apply]

private lemma y_cut (F : Frame) (t : ℝ) : Y F (cut F t) = t := by
  change (F (F.symm (0, t))).2 = t
  rw [F.apply_symm_apply]

variable {F : Frame} {S K : Set Point} {e : Point × Point} {p q z : Point}

/-- 经过两个端点的直线的仿射方程。 -/
private def residual (F : Frame) (e : Point × Point) : Point →ᵃ[ℝ] ℝ :=
  Y F - ((Y F e.2 - Y F e.1) / width F e) • X F -
    AffineMap.const ℝ Point (height F e)

private lemma residual_apply (F : Frame) (e : Point × Point) (p : Point) :
    residual F e p = Y F p - (Y F e.2 - Y F e.1) / width F e * X F p - height F e :=
  rfl

private lemma residual_cut (F : Frame) (e : Point × Point) (t : ℝ) :
    residual F e (cut F t) = t - height F e := by
  rw [residual_apply, x_cut, y_cut, mul_zero, sub_zero]

private lemma endpoints (he : e ∈ crossings S F) :
    residual F e e.1 = 0 ∧ residual F e e.2 = 0 := by
  have hd : (F e.2).1 - (F e.1).1 ≠ 0 := (sub_pos.mpr (he.2.2.1.trans he.2.2.2)).ne'
  simp only [residual_apply, height, width, X, Y, AffineMap.comp_apply,
    AffineMap.coe_fst, AffineMap.coe_snd, AffineEquiv.coe_toAffineMap]
  constructor <;> field_simp <;> ring

private lemma project (f : Point →ᵃ[ℝ] ℝ) (hpq : f p ≤ f q)
    (hz : z ∈ segment ℝ p q) : f z ∈ Icc (f p) (f q) := by
  rw [← segment_eq_Icc hpq, ← image_segment]
  exact mem_image_of_mem f hz

private lemma zero_on_segment (f : Point →ᵃ[ℝ] ℝ) (hp : f p = 0) (hq : f q = 0)
    (hz : z ∈ segment ℝ p q) : f z = 0 := by
  have hh := project f (hp.trans hq.symm).le hz
  exact (hh.2.trans hq.le).antisymm (hp.ge.trans hh.1)

private lemma coords_eq (hx : X F p = X F q) (hy : Y F p = Y F q) : p = q :=
  F.injective (Prod.ext hx hy)

private lemma residual_inj (e : Point × Point) (hx : X F p = X F q)
    (hp : residual F e p = 0) (hq : residual F e q = 0) : p = q := by
  rw [residual_apply, hx] at hp
  rw [residual_apply] at hq
  exact coords_eq hx (by linarith only [hp, hq])

private lemma cut_mem (he : e ∈ crossings S F) :
    cut F (height F e) ∈ openSegment ℝ e.1 e.2 := by
  have h : (0 : ℝ) ∈ X F '' openSegment ℝ e.1 e.2 := by
    rw [image_openSegment]
    exact Ioo_subset_openSegment he.2.2
  obtain ⟨z, hz, hx⟩ := h
  have hr := zero_on_segment _ (endpoints he).1 (endpoints he).2
    (openSegment_subset_segment _ _ _ hz)
  have heq := residual_inj e (hx.trans (x_cut F (height F e)).symm) hr
    (by rw [residual_cut, sub_self])
  exact heq ▸ hz

private lemma cut_in_hull (hc : Convex ℝ K) (he : e ∈ crossings S F) (hS : S ⊆ K) :
    cut F (height F e) ∈ K :=
  hc.segment_subset (hS he.1) (hS he.2.1) (openSegment_subset_segment _ _ _ (cut_mem he))

/-- 在同一条非竖直直线上，第一坐标决定点在闭线段中的位置。 -/
private lemma on_chord {r : Point} (hp : residual F e p = 0)
    (hq : residual F e q = 0) (hr : residual F e r = 0)
    (h : X F r ∈ Icc (X F p) (X F q)) : r ∈ segment ℝ p q := by
  have hx : X F r ∈ X F '' segment ℝ p q := by
    rw [image_segment]
    exact Icc_subset_segment h
  obtain ⟨w, hw, hwx⟩ := hx
  exact residual_inj e hwx (zero_on_segment _ hp hq hw) hr ▸ hw

/-- 顶点不能位于更长线段的内部，所以支撑线与凸包的交集不会越过端点。 -/
private lemma between_vertices (he : e ∈ crossings (K.extremePoints ℝ) F)
    (hz : z ∈ K) (hr : residual F e z = 0) : z ∈ segment ℝ e.1 e.2 := by
  obtain ⟨hp, hq⟩ := endpoints he
  have hpq : X F e.1 < X F e.2 := he.2.2.1.trans he.2.2.2
  refine on_chord hp hq hr ⟨?_, ?_⟩
  · by_contra! h
    have hm := on_chord hr hq hp ⟨h.le, hpq.le⟩
    rcases (mem_extremePoints_iff_forall_segment.mp he.1).2 z hz e.2 he.2.1.1 hm with a | a
    · exact h.ne (congrArg (X F) a)
    · exact hpq.ne' (congrArg (X F) a)
  · by_contra! h
    have hm := on_chord hp hr hq ⟨hpq.le, h.le⟩
    rcases (mem_extremePoints_iff_forall_segment.mp he.2.1).2 e.1 he.1.1 z hz hm with a | a
    · exact hpq.ne (congrArg (X F) a)
    · exact h.ne' (congrArg (X F) a)

private lemma open_values (f : Point →ᵃ[ℝ] ℝ) (hz : z ∈ openSegment ℝ p q) :
    f z ∈ openSegment ℝ (f p) (f q) := by
  rw [← image_openSegment]
  exact mem_image_of_mem f hz

private lemma nonneg_endpoint (f : Point →ᵃ[ℝ] ℝ) (hz : z ∈ openSegment ℝ p q)
    (hq : f q = 0) (h : 0 ≤ f z) : 0 ≤ f p := by
  by_contra! hn
  have hm := open_values f hz
  rw [hq, openSegment_eq_Ioo hn] at hm
  exact hm.2.not_ge h

private lemma face_of_support (hc : Convex ℝ K)
    (he : e ∈ crossings (K.extremePoints ℝ) F) {d : ℝ} (hd : d ≠ 0)
    (hb : ∀ r ∈ K, 0 ≤ d * residual F e r) :
    IsExtreme ℝ K (segment ℝ e.1 e.2) := by
  refine ⟨hc.segment_subset he.1.1 he.2.1.1, ?_⟩
  intro p hp q hq z hz hseg
  have hr := zero_on_segment _ (endpoints he).1 (endpoints he).2 hz
  have hm := open_values (d • residual F e) hseg
  change d * residual F e z ∈ openSegment ℝ (d * residual F e p) (d * residual F e q) at hm
  obtain ⟨a, b, ha, hb', _, heq⟩ := hm
  rw [smul_eq_mul, smul_eq_mul, hr, mul_zero] at heq
  apply between_vertices he hp
  by_contra hne
  have hpos := lt_of_le_of_ne (hb p hp) (mul_ne_zero hd hne).symm
  exact (add_pos_of_pos_of_nonneg (mul_pos ha hpos) (mul_nonneg hb'.le (hb q hq))).ne' heq

private lemma generated (hf : S.Finite) :
    convexHull ℝ ((convexHull ℝ S).extremePoints ℝ) = convexHull ℝ S := by
  have hv := hf.subset (extremePoints_convexHull_subset (𝕜 := ℝ))
  have h := closure_convexHull_extremePoints (hf.isCompact_convexHull ℝ) (convex_convexHull ℝ S)
  rwa [(hv.isClosed_convexHull ℝ).closure_eq] at h

private lemma lift_vertices (hg : convexHull ℝ (K.extremePoints ℝ) = K)
    {T : Set Point} (hc : Convex ℝ T) (h : K.extremePoints ℝ ⊆ T) : K ⊆ T :=
  hg ▸ convexHull_min h hc

/-- d 取正负一时分别处理下界和上界。固定一端，让另一端遍历对侧顶点，
由交点的最优性推出所有顶点满足同一半平面约束。 -/
private lemma support (hg : convexHull ℝ (K.extremePoints ℝ) = K)
    (ha : ∀ v ∈ K.extremePoints ℝ, (F v).1 ≠ 0)
    (he : e ∈ crossings (K.extremePoints ℝ) F)
    {d : ℝ} (hopt : ∀ b ∈ crossings (K.extremePoints ℝ) F,
      d * height F e ≤ d * height F b) :
    ∀ r ∈ K, 0 ≤ d * residual F e r := by
  let f : Point →ᵃ[ℝ] ℝ := d • residual F e
  have hp : f e.1 = 0 := mul_eq_zero_of_right d (endpoints he).1
  have hq : f e.2 = 0 := mul_eq_zero_of_right d (endpoints he).2
  have hcut : ∀ b ∈ crossings (K.extremePoints ℝ) F, 0 ≤ f (cut F (height F b)) := by
    intro b hb
    change 0 ≤ d * residual F e (cut F (height F b))
    rw [residual_cut, mul_sub]
    exact sub_nonneg.mpr (hopt b hb)
  suffices K ⊆ f ⁻¹' Ici 0 from fun _ hr => this hr
  apply lift_vertices hg ((convex_Ici (𝕜 := ℝ) (0 : ℝ)).affine_preimage f)
  intro r hr
  rcases lt_or_gt_of_ne (ha r hr) with hn | hn
  · have hb : (r, e.2) ∈ crossings (K.extremePoints ℝ) F :=
      ⟨hr, he.2.1, hn, he.2.2.2⟩
    exact nonneg_endpoint f (cut_mem hb) hq (hcut _ hb)
  · have hb : (e.1, r) ∈ crossings (K.extremePoints ℝ) F :=
      ⟨he.1, hr, he.2.2.1, hn⟩
    have hm := cut_mem hb
    rw [openSegment_symm] at hm
    exact nonneg_endpoint f hm hp (hcut _ hb)

private lemma crossings_mono {T : Set Point} (h : S ⊆ T) :
    crossings S F ⊆ crossings T F :=
  fun _ he => ⟨h he.1, h he.2.1, he.2.2⟩

private lemma stabbed_crosses (ha : ∀ v ∈ K.extremePoints ℝ, (F v).1 ≠ 0)
    (he : e ∈ stabbedEdges K F) : e ∈ crossings (K.extremePoints ℝ) F := by
  obtain ⟨hp, hq, hlt, _, z, hz, hx⟩ := he
  have hm := project (X F) hlt.le hz
  change X F z = 0 at hx
  rw [hx] at hm
  exact ⟨hp, hq, lt_of_le_of_ne hm.1 (ha _ hp), lt_of_le_of_ne hm.2 (ha _ hq).symm⟩

private lemma no_crossing (hg : convexHull ℝ (K.extremePoints ℝ) = K)
    (ha : ∀ v ∈ K.extremePoints ℝ, (F v).1 ≠ 0)
    (hn : ¬ (crossings (K.extremePoints ℝ) F).Nonempty) :
    ∀ z ∈ K, (F z).1 ≠ 0 := by
  by_cases h : ∃ p ∈ K.extremePoints ℝ, (F p).1 < 0
  · obtain ⟨p, hp, hp'⟩ := h
    have hle : K ⊆ X F ⁻¹' Iio 0 := by
      apply lift_vertices hg ((convex_Iio (𝕜 := ℝ) (0 : ℝ)).affine_preimage (X F))
      intro q hq
      exact (lt_or_gt_of_ne (ha q hq)).resolve_right fun hq' =>
        hn ⟨(p, q), hp, hq, hp', hq'⟩
    exact fun z hz => (show X F z < 0 from hle hz).ne
  · have hge : K ⊆ X F ⁻¹' Ioi 0 := by
      apply lift_vertices hg ((convex_Ioi (𝕜 := ℝ) (0 : ℝ)).affine_preimage (X F))
      intro q hq
      exact (lt_or_gt_of_ne (ha q hq)).resolve_left fun hq' => h ⟨q, hq, hq'⟩
    exact fun z hz => (show 0 < X F z from hge hz).ne'

/-- 相同交点的任何输入弦，其两端都必须落在这条边上。
若跨度相等，两端第一坐标分别相同，故端点对相同。 -/
private lemma narrower {b : Point × Point} (he : e ∈ crossings (K.extremePoints ℝ) F)
    (hf : IsExtreme ℝ K (segment ℝ e.1 e.2)) (hb : b ∈ crossings K F)
    (ht : height F b = height F e) (hne : b ≠ e) : width F b < width F e := by
  have hm : cut F (height F b) ∈ segment ℝ e.1 e.2 := by
    rw [ht]
    exact openSegment_subset_segment _ _ _ (cut_mem he)
  have h₁ := hf.left_mem_of_mem_openSegment hb.1 hb.2.1 hm (cut_mem hb)
  have h₂ := hf.right_mem_of_mem_openSegment hb.1 hb.2.1 hm (cut_mem hb)
  have hx : X F e.1 ≤ X F e.2 := (he.2.2.1.trans he.2.2.2).le
  have hl := (project (X F) hx h₁).1
  have hr := (project (X F) hx h₂).2
  change X F b.2 - X F b.1 < X F e.2 - X F e.1
  by_contra! hw
  obtain ⟨hp, hq⟩ := endpoints he
  apply hne
  exact Prod.ext (residual_inj e (by linarith only [hl, hr, hw])
    (zero_on_segment _ hp hq h₁) hp) (residual_inj e (by linarith only [hl, hr, hw])
    (zero_on_segment _ hp hq h₂) hq)

/-- 查询线上的点按第二坐标排序。 -/
private lemma cut_between {a t b : ℝ} (hat : a < t) (htb : t < b) :
    cut F t ∈ openSegment ℝ (cut F a) (cut F b) := by
  have ht : t ∈ Y F '' openSegment ℝ (cut F a) (cut F b) := by
    rw [image_openSegment, y_cut, y_cut]
    exact Ioo_subset_openSegment ⟨hat, htb⟩
  obtain ⟨w, hw, hwt⟩ := ht
  have hzero := zero_on_segment (X F) (x_cut F a) (x_cut F b)
    (openSegment_subset_segment _ _ _ hw)
  exact coords_eq (hzero.trans (x_cut F t).symm) (hwt.trans (y_cut F t).symm) ▸ hw

private lemma cut_interval (hc : Convex ℝ K) {a t b : ℝ}
    (ha : cut F a ∈ K) (hb : cut F b ∈ K) (ht : t ∈ Icc a b) : cut F t ∈ K := by
  rcases ht.1.eq_or_lt with h | h
  · rwa [← h]
  rcases ht.2.eq_or_lt with h' | h'
  · rwa [h']
  exact hc.openSegment_subset ha hb (cut_between h h')

/-- 若一条相交边的交点严格介于两个截面点之间，则面的性质会把
两个截面点也放到这条边上，与边和查询线只有一个交点矛盾。 -/
private lemma not_internal (he : e ∈ crossings (K.extremePoints ℝ) F)
    (hf : IsExtreme ℝ K (segment ℝ e.1 e.2)) {a b : ℝ}
    (ha : cut F a ∈ K) (hb : cut F b ∈ K)
    (hl : a < height F e) (hr : height F e < b) : False := by
  have hm := hf.left_mem_of_mem_openSegment ha hb
    (openSegment_subset_segment _ _ _ (cut_mem he)) (cut_between hl hr)
  have h := zero_on_segment _ (endpoints he).1 (endpoints he).2 hm
  rw [residual_cut] at h
  exact hl.ne (sub_eq_zero.mp h)

private lemma strict_gap (hc : Convex ℝ K) (hi : (interior K).Nonempty)
    (hg : convexHull ℝ (K.extremePoints ℝ) = K)
    (ha : ∀ v ∈ K.extremePoints ℝ, (F v).1 ≠ 0)
    (he : e ∈ crossings (K.extremePoints ℝ) F)
    (hmin : ∀ b ∈ crossings (K.extremePoints ℝ) F, height F e ≤ height F b)
    (hmax : ∀ b ∈ crossings (K.extremePoints ℝ) F, height F b ≤ height F e) : False := by
  have hl := support hg ha he (d := 1) (by simpa only [one_mul] using hmin)
  have hu := support hg ha he (d := -1) (by simpa only [neg_one_mul, neg_le_neg_iff] using hmax)
  have hz : residual F e = 0 := by
    apply AffineMap.ext_on (hc.interior_nonempty_iff_affineSpan_eq_top.mp hi)
    intro p hp
    change residual F e p = 0
    exact le_antisymm (by simpa using hu p hp) (by simpa using hl p hp)
  have ht := residual_cut F e (height F e + 1)
  rw [hz] at ht
  change 0 = height F e + 1 - height F e at ht
  linarith

private lemma same_edge {b : Point × Point}
    (he : e ∈ crossings (K.extremePoints ℝ) F)
    (hf : IsExtreme ℝ K (segment ℝ e.1 e.2))
    (hb : b ∈ crossings (K.extremePoints ℝ) F)
    (hg : IsExtreme ℝ K (segment ℝ b.1 b.2)) (ht : height F e = height F b) :
    e = b := by
  by_contra hn
  exact (narrower he hf (crossings_mono extremePoints_subset hb) ht.symm (Ne.symm hn)).not_ge
    (narrower hb hg (crossings_mono extremePoints_subset he) ht hn).le

private lemma reported (he : e ∈ crossings (K.extremePoints ℝ) F)
    (hf : IsExtreme ℝ K (segment ℝ e.1 e.2)) : e ∈ stabbedEdges K F :=
  ⟨he.1, he.2.1, he.2.2.1.trans he.2.2.2, hf, cut F (height F e),
    openSegment_subset_segment _ _ _ (cut_mem he), x_cut F _⟩

end

end OMA.S_topp_12_dynamic_planar_hull_line_stabbing

theorem OMA.solution : type_of% @OMA.S_topp_12_dynamic_planar_hull_line_stabbing.main := by
  intro S F hfin K hint ha C
  have hc : Convex ℝ K := convex_convexHull ℝ S
  have hg : convexHull ℝ (K.extremePoints ℝ) = K := generated hfin
  have hS : S ⊆ K := subset_convexHull ℝ S
  have hV : K.extremePoints ℝ ⊆ S := extremePoints_convexHull_subset
  let V := crossings (K.extremePoints ℝ) F
  have hv : V ⊆ C := crossings_mono hV
  by_cases hne : V.Nonempty
  · right
    have hfinV : V.Finite := (hfin.prod hfin).subset fun _ he => ⟨hV he.1, hV he.2.1⟩
    obtain ⟨lo, hlo, hmin⟩ := Set.exists_min_image V (height F) hfinV hne
    obtain ⟨hi, hhi, hmax⟩ := Set.exists_max_image V (height F) hfinV hne
    have hgap : height F lo < height F hi := by
      refine lt_of_le_of_ne (hmin hi hhi) ?_
      intro heq
      exact strict_gap hc hint hg ha hlo hmin (fun b hb => (hmax b hb).trans heq.ge)
    have hl := support hg ha hlo (d := 1) (by simpa only [one_mul] using hmin)
    have hu := support hg ha hhi (d := -1) (by simpa only [neg_one_mul, neg_le_neg_iff] using hmax)
    have fl := face_of_support hc hlo one_ne_zero hl
    have fu := face_of_support hc hhi (neg_ne_zero.mpr one_ne_zero) hu
    have zl := cut_in_hull hc (hv hlo) hS
    have zu := cut_in_hull hc (hv hhi) hS
    have section_eq : ∀ t, cut F t ∈ K ↔ t ∈ Icc (height F lo) (height F hi) := by
      intro t
      refine ⟨fun ht => ?_, cut_interval hc zl zu⟩
      have l := hl _ ht
      have u := hu _ ht
      rw [residual_cut, one_mul] at l
      rw [residual_cut, neg_one_mul] at u
      exact ⟨sub_nonneg.mp l, sub_nonpos.mp (neg_nonneg.mp u)⟩
    refine ⟨lo, hv hlo, hi, hv hhi, hgap, ?_, ?_, section_eq⟩
    · intro e he
      have ht := (section_eq _).mp (cut_in_hull hc he hS)
      have heK := crossings_mono hS he
      constructor
      · intro hn
        rcases ht.1.eq_or_lt with h | h
        · exact Or.inr ⟨h, narrower hlo fl heK h.symm hn⟩
        · exact Or.inl h
      · intro hn
        rcases ht.2.eq_or_lt with h | h
        · exact Or.inr ⟨h, narrower hhi fu heK h hn⟩
        · exact Or.inl h
    · ext e
      rw [mem_insert_iff, mem_singleton_iff]
      constructor
      · intro he
        have hv' := stabbed_crosses ha he
        have fe := he.2.2.2.1
        rcases (hmin e hv').eq_or_lt with l | l
        · exact Or.inl (same_edge hv' fe hlo fl l.symm)
        rcases (hmax e hv').eq_or_lt with u | u
        · exact Or.inr (same_edge hv' fe hhi fu u)
        exact (not_internal hv' fe zl zu l u).elim
      · rintro (rfl | rfl)
        · exact reported hlo fl
        · exact reported hhi fu
  · left
    have hmiss := no_crossing hg ha hne
    refine ⟨eq_empty_of_forall_notMem ?_, eq_empty_of_forall_notMem ?_, hmiss⟩
    · intro e he
      exact hmiss _ (cut_in_hull hc he hS) (x_cut F _)
    · intro e he
      exact hne ⟨e, stabbed_crosses ha he⟩
