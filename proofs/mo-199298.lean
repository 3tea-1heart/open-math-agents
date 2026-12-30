import OMAStatements.S_mo_199298

open OMA.S_mo_199298 Metric
open scoped ContDiff RealInnerProductSpace

section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {g : E → E →L[ℝ] E →L[ℝ] ℝ} {R : ℝ} {x : E}

/-- 把任意向量分解成径向与球面切向，得到径向向量的度量对偶。 -/
private theorem radialCovector
    (hs : ∀ u v : E, g x u v = g x v u)
    (ho : ∀ v : E, ⟪x, v⟫ = 0 → g x v x = 0) :
    g x x = (g x x x / ‖x‖ ^ 2) • innerSL ℝ x := by
  by_cases hx : x = 0
  · subst x
    simp
  have hn : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  ext w
  have ht : ⟪x, w - (⟪x, w⟫ / ‖x‖ ^ 2) • x⟫ = 0 := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ hn, sub_self]
  have h := ho _ ht
  rw [hs, map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h
  rw [h, smul_apply, smul_eq_mul, innerSL_apply_apply]
  ring

/-- 在闭球上对度量对偶恒等式求导。闭球有非空内部，故边界点的导数也唯一。 -/
private theorem radialDerivative {b : E → ℝ}
    (hR : 0 < R) (hx : x ∈ closedBall (0 : E) R)
    (hg : DifferentiableAt ℝ g x) (hb : DifferentiableAt ℝ b x)
    (he : ∀ y ∈ closedBall (0 : E) R, g y y = b y • innerSL ℝ y)
    (v : E) (ht : ⟪x, v⟫ = 0) :
    fderiv ℝ g x v x v = b x * ⟪v, v⟫ - g x v v := by
  have hu : UniqueDiffOn ℝ (closedBall (0 : E) R) := by
    apply uniqueDiffOn_convex (convex_closedBall _ _)
    rw [interior_closedBall _ hR.ne']
    exact ⟨0, mem_ball_self hR⟩
  let L : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
  have hl := hg.hasFDerivAt.clm_apply (hasFDerivAt_id (𝕜 := ℝ) x)
  have hr := hb.hasFDerivAt.smul (L.hasFDerivAt (x := x))
  have hd := hu.eq hx hl.hasFDerivWithinAt (hr.hasFDerivWithinAt.congr' he hx)
  have h := congrArg (fun A : E →L[ℝ] E →L[ℝ] ℝ => A v v) hd
  change g x v v + fderiv ℝ g x v x v =
    b x * ⟪v, v⟫ + fderiv ℝ b x v * ⟪x, v⟫ at h
  rw [ht, mul_zero, add_zero] at h
  exact eq_sub_of_add_eq' h

private theorem levelDifferential (R : ℝ) :
    fderiv ℝ (fun y : E => R ^ 2 - ‖y‖ ^ 2) =
      ⇑(-(innerSL ℝ (E := E) + innerSL ℝ (E := E)) : E →L[ℝ] E →L[ℝ] ℝ) := by
  funext y
  rw [fderiv_const_sub, fderiv_norm_sq_apply, two_smul]
  rfl

/-- 在正则点计算负协变 Hessian 的切向限制。 -/
private theorem strictLevel_iff {b : E → ℝ}
    (hR : 0 < R) (hx : x ∈ closedBall (0 : E) R) (hx0 : x ≠ 0)
    (hg : DifferentiableAt ℝ g x) (hp : ∀ w : E, w ≠ 0 → 0 < g x w w)
    (hb : DifferentiableAt ℝ b x) (hb0 : 0 < b x)
    (he : ∀ y ∈ closedBall (0 : E) R, g y y = b y • innerSL ℝ y) :
    StrictLevelAt g (fun y => R ^ 2 - ‖y‖ ^ 2) x ↔
      ∀ v : E, v ≠ 0 → ⟪x, v⟫ = 0 → 0 < 2 * g x v v + fderiv ℝ g x x v v := by
  let ρ : E → ℝ := fun y => R ^ 2 - ‖y‖ ^ 2
  let n : E := (2 / b x) • x
  have hd (v : E) : fderiv ℝ ρ x v = -(2 * ⟪x, v⟫) := by
    dsimp [ρ]
    rw [levelDifferential]
    change -(⟪x, v⟫ + ⟪x, v⟫) = _
    rw [two_mul]
  have hdd (v : E) : fderiv ℝ (fderiv ℝ ρ) x v v = -(2 * ⟪v, v⟫) := by
    dsimp [ρ]
    rw [levelDifferential, ContinuousLinearMap.fderiv]
    change -(⟪v, v⟫ + ⟪v, v⟫) = _
    rw [two_mul]
  have hn : g x n = -fderiv ℝ ρ x := by
    unfold n
    rw [map_smul, he x hx, smul_smul, div_mul_cancel₀ _ hb0.ne']
    ext v
    rw [neg_apply, hd, neg_neg,
      smul_apply, smul_eq_mul, innerSL_apply_apply]
  have ht (v : E) : fderiv ℝ ρ x v = 0 ↔ ⟪x, v⟫ = 0 := by
    simp [hd]
  have hform (v : E) (hv : ⟪x, v⟫ = 0) :
      -(fderiv ℝ (fderiv ℝ ρ) x v v) - fderiv ℝ g x v n v +
        fderiv ℝ g x n v v / 2 = (2 * g x v v + fderiv ℝ g x x v v) / b x := by
    unfold n
    simp only [hdd, neg_neg, map_smul, smul_apply, smul_eq_mul,
      radialDerivative hR hx hg hb he v hv]
    field_simp
    <;> ring
  change StrictLevelAt g ρ x ↔ _
  constructor
  · rintro ⟨_, w, hw, hpos⟩ v hv htan
    have hw' : w = n := by
      by_contra hne
      have h := hp (w - n) (sub_ne_zero.mpr hne)
      rw [map_sub (g x) w n, hw, hn, sub_self, zero_apply] at h
      exact lt_irrefl _ h
    subst w
    have h := hpos v hv ((ht v).mpr htan)
    rw [hform v htan, div_pos_iff_of_pos_right hb0] at h
    exact h
  · intro h
    refine ⟨?_, n, hn, ?_⟩
    · intro hz
      have hxx := (ht x).mp (by rw [hz, zero_apply])
      exact hx0 (inner_self_eq_zero.mp hxx)
    · intro v hv htan
      have htan' := (ht v).mp htan
      rw [hform v htan']
      exact div_pos (h v hv htan') hb0

end

theorem OMA.solution : type_of% @OMA.S_mo_199298.main := by
  intro E _ _ _ _ R g hR hg ho
  let b : E → ℝ := fun y => g y y y / ‖y‖ ^ 2
  have he (y : E) (hy : y ∈ closedBall (0 : E) R) : g y y = b y • innerSL ℝ y :=
    radialCovector (hg y hy).2.1 (ho y hy)
  have hlocal (x : E) (hx : x ∈ closedBall (0 : E) R) (hx0 : x ≠ 0) :
      StrictLevelAt g (fun y => R ^ 2 - ‖y‖ ^ 2) x ↔
        ∀ v : E, v ≠ 0 → ⟪x, v⟫ = 0 → 0 < 2 * g x v v + fderiv ℝ g x x v v := by
    have hd := (hg x hx).1.differentiableAt (by simp)
    have hn := sq_pos_of_pos (norm_pos_iff.mpr hx0)
    have hnum : DifferentiableAt ℝ (fun y => g y y y) x :=
      (hd.clm_apply differentiableAt_id).clm_apply differentiableAt_id
    have hden : DifferentiableAt ℝ (fun y : E => ‖y‖ ^ 2) x :=
      (hasStrictFDerivAt_norm_sq x).hasFDerivAt.differentiableAt
    have hb : DifferentiableAt ℝ b x := by
      unfold b
      simp only [div_eq_mul_inv]
      exact hnum.mul (hden.inv hn.ne')
    exact strictLevel_iff hR hx hx0 hd (hg x hx).2.2 hb
      (div_pos ((hg x hx).2.2 x hx0) hn) he
  have hlt (x : E) : R ^ 2 - ‖x‖ ^ 2 < R ^ 2 ↔ x ≠ 0 := by
    rw [sub_lt_self_iff, sq_pos_iff, norm_ne_zero_iff]
  constructor
  · intro h x hx hx0
    exact (hlocal x hx hx0).mp (h.2.2.2.2 x hx ((hlt x).mpr hx0))
  · intro h
    refine ⟨sq_pos_of_pos hR, contDiff_const.sub (contDiff_norm_sq ℝ), ?_, ?_, ?_⟩
    · intro x hx
      have hxR := mem_closedBall_zero_iff.mp hx
      refine ⟨sub_nonneg.mpr ((sq_le_sq₀ (norm_nonneg x) hR.le).mpr hxR), ?_⟩
      rw [sub_eq_zero, sq_eq_sq₀ hR.le (norm_nonneg x), mem_sphere_zero_iff_norm, eq_comm]
    · intro x hx
      by_cases hx0 : x = 0
      · subst x
        rw [Metric.mem_closure_iff]
        intro ε hε
        have hm : 0 < min R (ε / 2) := lt_min hR (half_pos hε)
        obtain ⟨y, hy⟩ := exists_norm_eq E hm.le
        refine ⟨y, ⟨mem_closedBall_zero_iff.mpr (hy.le.trans (min_le_left _ _)),
          (hlt y).mpr (norm_pos_iff.mp (hy.symm ▸ hm))⟩, ?_⟩
        rw [dist_zero_left, hy]
        exact (min_le_right _ _).trans_lt (half_lt_self hε)
      · exact subset_closure ⟨hx, (hlt x).mpr hx0⟩
    · intro x hx ht
      have hx0 := (hlt x).mp ht
      exact (hlocal x hx hx0).mpr (h x hx hx0)
