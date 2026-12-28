import OMAStatements.S_mo_252449

/-
Crux: In the cylinder obtained from the closed right half-plane of the
hyperbolic plane by quotienting by all integer powers of dilation by exp(1),
write level r for the loop [t] ↦ [(r + i) exp(t)] for each real r ≥ 0.
The set (Set.range (level 0))ᶜ is preconnected, and the set
(Set.range (level 1))ᶜ is not preconnected.
-/

universe u

namespace OMA.MO252449

open scoped UpperHalfPlane NNReal unitInterval
open Set Filter Topology OMA.S_mo_252449

noncomputable section

abbrev Half := {z : ℍ // 0 ≤ z.re}

def dil (n : ℤ) : {r : ℝ // 0 < r} :=
  ⟨Real.exp n, Real.exp_pos _⟩

instance : AddAction ℤ Half where
  vadd n x := ⟨dil n • x.val, by
    rw [UpperHalfPlane.pos_real_re]
    exact mul_nonneg (dil n).2.le x.2⟩
  zero_vadd x := Subtype.ext <| by
    change dil 0 • x.val = x.val
    rw [show dil 0 = 1 by ext; simp [dil], one_smul]
  add_vadd m n x := Subtype.ext <| by
    change dil (m + n) • x.val = dil m • dil n • x.val
    rw [show dil (m + n) = dil m * dil n by ext; simp [dil, Real.exp_add], mul_smul]

theorem shift_dist (n : ℤ) (x y : Half) : dist (n +ᵥ x) (n +ᵥ y) = dist x y :=
  (UpperHalfPlane.isometry_pos_mul (dil n)).dist_eq _ _

theorem shift_log (n : ℤ) (x : Half) : Real.log (n +ᵥ x).val.im = n + Real.log x.val.im := by
  change Real.log (dil n • x.val).im = _
  simp [UpperHalfPlane.pos_real_im, dil, Real.log_mul, x.val.im_pos.ne']

theorem abs_le_dist (x : Half) (n : ℤ) : |(n : ℝ)| ≤ dist x (n +ᵥ x) := by
  refine le_trans ?_ (UpperHalfPlane.dist_log_im_le x.val (n +ᵥ x).val)
  simp [shift_log]

def orbitDist (x y : Half) : ℝ := ⨅ n : ℤ, dist x (n +ᵥ y)

theorem orbitDist_le (x y : Half) (n : ℤ) : orbitDist x y ≤ dist x (n +ᵥ y) :=
  ciInf_le ⟨0, fun _ ⟨_, h⟩ => h ▸ dist_nonneg⟩ n

theorem orbitDist_attained (x y : Half) : ∃ n : ℤ, orbitDist x y = dist x (n +ᵥ y) := by
  obtain ⟨n, hn⟩ : ∃ n : ℤ, ∀ m : ℤ, dist x (n +ᵥ y) ≤ dist x (m +ᵥ y) :=
    Filter.Tendsto.exists_forall_le <| tendsto_atTop_mono
      (fun n => show |(n : ℝ)| + -dist x y ≤ dist x (n +ᵥ y) by
        linarith [abs_le_dist y n, dist_triangle y x (n +ᵥ y), dist_comm x y])
      (tendsto_atTop_add_const_right _ _
        (tendsto_norm_cocompact_atTop.comp Int.tendsto_coe_cofinite))
  exact ⟨n, (orbitDist_le x y n).antisymm (le_ciInf hn)⟩

theorem orbitDist_symm (x y : Half) : orbitDist x y = orbitDist y x :=
  (Equiv.neg ℤ).iInf_congr fun n => by
    rw [Equiv.neg_apply, ← shift_dist n, vadd_neg_vadd, dist_comm]

theorem orbitDist_shift (x y : Half) (n : ℤ) : orbitDist x (n +ᵥ y) = orbitDist x y :=
  (Equiv.addRight n).iInf_congr fun m => by rw [Equiv.coe_addRight, add_vadd]

theorem orbitDist_triangle (x y z : Half) : orbitDist x z ≤ orbitDist x y + orbitDist y z := by
  obtain ⟨m, hm⟩ := orbitDist_attained x y
  obtain ⟨n, hn⟩ := orbitDist_attained y z
  refine (orbitDist_le x z (m + n)).trans ((dist_triangle _ (m +ᵥ y) _).trans_eq ?_)
  rw [add_vadd, shift_dist, hm, hn]

def Cylinder : Type u := ULift.{u} (Quotient (AddAction.orbitRel ℤ Half))

def proj (x : Half) : Cylinder := ULift.up (Quotient.mk _ x)

theorem proj_surjective : Function.Surjective proj :=
  ULift.up_surjective.comp Quotient.mk_surjective

theorem proj_eq {x y : Half} : proj x = proj y ↔ ∃ n : ℤ, n +ᵥ y = x :=
  ULift.up_inj.trans Quotient.eq

instance : MetricSpace Cylinder where
  dist x y := Quotient.liftOn₂ x.down y.down orbitDist fun _ _ _ _ ⟨m, hm⟩ ⟨n, hn⟩ => by
    rw [← hm, ← hn, orbitDist_shift, orbitDist_symm, orbitDist_shift, orbitDist_symm]
  dist_self := proj_surjective.forall.mpr fun a =>
    ((orbitDist_le a a 0).trans_eq (by simp)).antisymm (Real.iInf_nonneg fun _ => dist_nonneg)
  dist_comm := proj_surjective.forall₂.mpr orbitDist_symm
  dist_triangle := proj_surjective.forall₃.mpr orbitDist_triangle
  eq_of_dist_eq_zero {x y} h := by
    obtain ⟨a, rfl⟩ := proj_surjective x
    obtain ⟨b, rfl⟩ := proj_surjective y
    obtain ⟨n, hn⟩ := orbitDist_attained a b
    exact proj_eq.mpr ⟨n, (eq_of_dist_eq_zero (hn.symm.trans h)).symm⟩

theorem proj_lipschitz : LipschitzWith 1 proj :=
  .mk_one fun x y => (orbitDist_le x y 0).trans_eq (by rw [zero_vadd])

theorem proj_image (x : Half) {s : Set ℝ} (hs : IsLowerSet s) :
    proj '' ((dist · x) ⁻¹' s) = (dist · (proj x)) ⁻¹' s := by
  ext y
  obtain ⟨z, rfl⟩ := proj_surjective y
  constructor
  · rintro ⟨w, hw, h⟩
    rw [mem_preimage, ← h]
    exact hs ((orbitDist_le w x 0).trans_eq (by rw [zero_vadd])) hw
  · intro hy
    obtain ⟨n, hn⟩ := orbitDist_attained x z
    refine ⟨n +ᵥ z, ?_, proj_eq.mpr ⟨n, rfl⟩⟩
    rwa [mem_preimage, dist_comm, ← hn, orbitDist_symm]

theorem proj_open : IsOpenMap proj := by
  intro U hU
  refine Metric.isOpen_iff.mpr ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp hU x hx
  exact ⟨r, hr, (proj_image x (isLowerSet_Iio r)).symm.subset.trans (image_mono hb)⟩

theorem proj_openQuotient : IsOpenQuotientMap proj :=
  ⟨proj_surjective, proj_lipschitz.continuous, proj_open⟩

instance : ProperSpace Half :=
  .of_isClosed (isClosed_le continuous_const UpperHalfPlane.continuous_re)

instance : ProperSpace Cylinder where
  isCompact_closedBall := proj_surjective.forall.mpr fun a r =>
    show IsCompact ((dist · (proj a)) ⁻¹' Iic r) from
      proj_image a (isLowerSet_Iic r) ▸ (isCompact_closedBall a r).image proj_lipschitz.continuous

def ray (r : ℝ≥0) (t : ℝ) : Half :=
  ⟨UpperHalfPlane.mk ⟨r * Real.exp t, Real.exp t⟩ (Real.exp_pos t),
    mul_nonneg r.2 (Real.exp_pos t).le⟩

instance : Nonempty Half := ⟨ray 0 0⟩

theorem ray_coe (r : ℝ≥0) (t : ℝ) : ((ray r t).val : ℂ) = Real.exp t * ((r : ℝ) + Complex.I) := by
  apply Complex.ext <;> simp [ray, mul_comm, Complex.exp_ofReal_re]

theorem shift_ray (n : ℤ) (r : ℝ≥0) (t : ℝ) : n +ᵥ ray r t = ray r (t + n) := by
  refine Subtype.ext <| UpperHalfPlane.ext ?_
  change ((dil n • (ray r t).val : ℍ) : ℂ) = (ray r (t + n)).val
  simp [UpperHalfPlane.coe_pos_real_smul, ray_coe, dil, Real.exp_add]
  ring

theorem ray_continuous : Continuous fun p : ℝ≥0 × ℝ => ray p.1 p.2 :=
  .subtype_mk (UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr <|
    show Continuous fun p : ℝ≥0 × ℝ => ((ray p.1 p.2).val : ℂ) by
      simp only [ray_coe]; fun_prop) _

def radial (x : Half) : ℝ≥0 :=
  ⟨x.val.re / x.val.im, div_nonneg x.2 x.val.im_pos.le⟩

theorem radial_ray (r : ℝ≥0) (t : ℝ) : radial (ray r t) = r :=
  Subtype.ext <| mul_div_cancel_right₀ _ (Real.exp_pos _).ne'

theorem ray_coordinates (x : Half) : ray (radial x) (Real.log x.val.im) = x :=
  Subtype.ext <| UpperHalfPlane.ext <| Complex.ext
    (show x.val.re / x.val.im * Real.exp (Real.log x.val.im) = x.val.re by
      rw [Real.exp_log x.val.im_pos, div_mul_cancel₀ _ x.val.im_pos.ne'])
    (Real.exp_log x.val.im_pos)

theorem radial_shift (n : ℤ) (x : Half) : radial (n +ᵥ x) = radial x := by
  nth_rw 1 [← ray_coordinates x]
  rw [shift_ray, radial_ray]

def radius (x : Cylinder) : ℝ≥0 :=
  Quotient.lift radial (by rintro _ _ ⟨_, rfl⟩; exact radial_shift _ _) x.down

@[simp] theorem radius_ray (r : ℝ≥0) (t : ℝ) : radius (proj (ray r t)) = r :=
  radial_ray r t

theorem radius_continuous : Continuous radius :=
  proj_openQuotient.continuous_comp_iff.mp <| .subtype_mk
    ((UpperHalfPlane.continuous_re.comp continuous_subtype_val).div
      (UpperHalfPlane.continuous_im.comp continuous_subtype_val) fun x => x.val.im_pos.ne') _

theorem cyl_surj : Function.Surjective fun p : ℝ≥0 × ℝ => proj (ray p.1 p.2) :=
  proj_surjective.forall.mpr fun y =>
    ⟨(radial y, Real.log y.val.im), congrArg proj (ray_coordinates y)⟩

theorem cyl_param_continuous : Continuous fun p : ℝ≥0 × ℝ => proj (ray p.1 p.2) :=
  proj_lipschitz.continuous.comp ray_continuous

instance : ConnectedSpace Cylinder := by
  have : ConnectedSpace ℝ≥0 := isConnected_iff_connectedSpace.mp (isConnected_Ici (a := (0 : ℝ)))
  exact cyl_surj.connectedSpace cyl_param_continuous

theorem small_ball_dist (a x y : Half) (hx : x ∈ Metric.ball a (1 / 8))
    (hy : y ∈ Metric.ball a (1 / 8)) : dist (proj x) (proj y) = dist x y := by
  change orbitDist x y = _
  obtain ⟨n, hn⟩ := orbitDist_attained x y
  obtain rfl | h := eq_or_ne n 0
  · rwa [zero_vadd] at hn
  have := (show (1 : ℝ) ≤ |(n : ℝ)| by exact_mod_cast Int.one_le_abs h).trans (abs_le_dist y n)
  have hu := orbitDist_le x y 0
  rw [zero_vadd] at hu
  rw [Metric.mem_ball] at hx hy
  linarith [dist_triangle_right x y a, dist_triangle y x (n +ᵥ y), dist_comm x y]

theorem small_ball_inj (a : Half) : InjOn proj (Metric.ball a (1 / 8)) := fun x hx y hy h =>
  eq_of_dist_eq_zero (by rw [← small_ball_dist a x y hx hy, h, dist_self])

def localChart (a : Half) : HyperbolicChart Cylinder where
  source := proj '' Metric.ball a (1 / 8)
  isOpen_source := proj_open _ Metric.isOpen_ball
  toPlane y := (Function.invFunOn proj (Metric.ball a (1 / 8)) y).val
  dist_toPlane := by
    have hinv := (small_ball_inj a).leftInvOn_invFunOn
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [hinv hx, hinv hy, small_ball_dist a x y hx hy]
    rfl
  image_open := ⟨Metric.ball a.val (1 / 8), Metric.isOpen_ball, .inr <| by
    rw [← image_image, (small_ball_inj a).invFunOn_image Subset.rfl]
    exact (image_preimage_eq_inter_range (t := Metric.ball a.val (1 / 8))).trans
      (congrArg _ Subtype.range_coe_subtype)⟩

theorem cylinder_hyperbolic : IsHyperbolicSurface Cylinder :=
  proj_surjective.forall.mpr fun a => ⟨localChart a, a, Metric.mem_ball_self (by norm_num), rfl⟩

theorem ray_periodic (r : ℝ≥0) : Function.Periodic (fun t => proj (ray r t)) 1 :=
  fun t => proj_eq.mpr ⟨1, by simpa using shift_ray 1 r t⟩

theorem level_joint_continuous :
    Continuous fun p : ℝ≥0 × AddCircle (1 : ℝ) => (ray_periodic p.1).lift p.2 :=
  (IsOpenQuotientMap.id.prodMap QuotientAddGroup.isOpenQuotientMap_mk).continuous_comp_iff.mp
    cyl_param_continuous

def level (r : ℝ≥0) : Loop Cylinder :=
  ⟨(ray_periodic r).lift, level_joint_continuous.comp₂ continuous_const continuous_id⟩

theorem level_injective (r : ℝ≥0) : Function.Injective (level r) := by
  intro x y h
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective y
  obtain ⟨n, hn⟩ := proj_eq.mp h
  have he := congrArg (fun x : Half => Real.log x.val.im) hn
  simp [shift_log, ray] at he
  exact QuotientAddGroup.eq.mpr ⟨-n, by simp [← he]⟩

theorem level_homotopic : (level 1).Homotopic (level 0) :=
  ⟨⟨⟨_, level_joint_continuous.comp₂ (show Continuous fun p : I × AddCircle (1 : ℝ) =>
      (1 - p.1 : ℝ).toNNReal by fun_prop) continuous_snd⟩,
    fun x => by simp [level], fun x => by simp [level]⟩⟩

theorem level_zero_geodesic : IsClosedGeodesic (level 0) := by
  have hv (s u : ℝ) : dist (ray 0 s) (ray 0 u) = dist s u := by
    change dist (ray 0 s).val (ray 0 u).val = _
    rw [UpperHalfPlane.dist_of_re_eq] <;> simp [ray]
  refine ⟨1, one_pos, fun t => ⟨1 / 8, by norm_num, fun s hs u hu => ?_⟩⟩
  rw [one_mul, ← hv]
  exact small_ball_dist (ray 0 t) _ _ ((hv s t).trans_lt hs) ((hv u t).trans_lt hu)

theorem level_range (r : ℝ≥0) : range (level r) = {x | radius x = r} := by
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective t
    exact radius_ray r s
  · intro h
    obtain ⟨⟨s, t⟩, rfl⟩ := cyl_surj x
    obtain rfl : s = r := (radius_ray s t).symm.trans h
    exact ⟨↑t, rfl⟩

theorem level_one_minimal : InMinimalPosition (level 1) := by
  have hinj := level_injective 1
  refine ⟨⟨fun x => (encard_le_one_iff_subsingleton.mpr
    (subsingleton_singleton.preimage hinj)).trans one_le_two, ?_⟩, fun η _ _ => ?_⟩
  · rintro x ⟨p, rfl⟩
    obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective p
    refine ⟨localChart (ray 1 q), ⟨ray 1 q, Metric.mem_ball_self (by norm_num), rfl⟩, fun t ht => ?_,
      fun s t hst hs ht => (hst (hinj (hs.trans ht.symm))).elim⟩
    obtain ⟨n, hn⟩ := proj_eq.mp ht.symm
    have hc : Continuous fun s : ℝ => ray 1 (s + n) :=
      ray_continuous.comp₂ continuous_const (continuous_id.add continuous_const)
    obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp (Metric.isOpen_ball.preimage hc) t
      (show ray 1 (t + n) ∈ Metric.ball (ray 1 q) (1 / 8) by
        rw [← shift_ray, hn]; exact Metric.mem_ball_self (by norm_num))
    have hEq : EqOn (chartCurve (localChart (ray 1 q)) (level 1))
        (fun s => Real.exp (s + n) • (1 + Complex.I)) (Metric.ball t ε) := fun s hs => by
      change ((Function.invFunOn proj (Metric.ball (ray 1 q) (1 / 8)) (proj (ray 1 s))).val : ℂ) = _
      rw [show proj (ray 1 s) = proj (ray 1 (s + n)) from (proj_eq.mpr ⟨n, shift_ray n 1 s⟩).symm,
        (small_ball_inj _).leftInvOn_invFunOn
          (show ray 1 (s + n) ∈ Metric.ball (ray 1 q) (1 / 8) from hsub hs)]
      simp [ray_coe, mul_add]
    refine ⟨⟨ε, hε, (show ContDiff ℝ ⊤ fun s : ℝ => Real.exp (s + n) • (1 + Complex.I) by
      fun_prop).contDiffOn.congr hEq⟩, ?_⟩
    have hd := ((Real.hasDerivAt_exp (t + n)).comp_add_const t (n : ℝ)).smul_const (1 + Complex.I)
    rw [(hEq.eventuallyEq_of_mem (Metric.ball_mem_nhds t hε)).deriv_eq, hd.deriv]
    exact smul_ne_zero (Real.exp_pos _).ne' (by simp [Complex.ext_iff])
  · have he : doublePoints (level 1) = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun _ ⟨_, _, hst, hs, ht⟩ => hst (hinj (hs.trans ht.symm))
    simp [he]

theorem boundary_compl_preconnected : IsPreconnected (range (level 0))ᶜ := by
  have he : (fun p : ℝ≥0 × ℝ => proj (ray p.1 p.2)) '' Ioi 0 ×ˢ univ = (range (level 0))ᶜ := by
    rw [level_range]
    convert image_preimage_eq _ cyl_surj
    ext p
    simp [pos_iff_ne_zero]
  rw [← he]
  exact (isPreconnected_Ioi.prod isPreconnected_univ).image _ cyl_param_continuous.continuousOn

theorem interior_compl_not_preconnected : ¬ IsPreconnected (range (level 1))ᶜ := by
  intro hc
  rw [level_range] at hc
  obtain ⟨x, hx, h⟩ := hc.intermediate_value (a := proj (ray 0 0)) (b := proj (ray 2 0))
    (by simp) (by simp) radius_continuous.continuousOn (show (1 : ℝ≥0) ∈ _ by simp)
  exact hx h

end
end OMA.MO252449

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_252449.main) := by
  open OMA.MO252449 in
  intro hmain
  obtain ⟨h, hh⟩ := hmain Cylinder cylinder_hyperbolic (level 1) (level 0)
    level_one_minimal level_zero_geodesic level_homotopic
  apply interior_compl_not_preconnected
  rw [← h.isPreconnected_image, Set.image_compl_eq h.bijective, hh]
  exact boundary_compl_preconnected
