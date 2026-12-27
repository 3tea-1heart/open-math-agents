import OMAStatements.S_mo_327943

open Set Filter
open scoped ContDiff Topology

namespace OMA.S_mo_327943

private theorem sm_pos {n : ℕ} {u : ℝ × Space n → ℝ}
    (hu : IsBoundedSolution u) {t : ℝ} (ht : 0 < t) (x : Space n) :
    ContDiffAt ℝ ∞ u (t, x) :=
  hu.1.contDiffAt <| mem_of_superset
    ((isOpen_lt continuous_const continuous_fst).mem_nhds (show 0 < (t, x).1 from ht))
    fun (p : ℝ × Space n) (hp : 0 < p.1) => show p ∈ slab n from hp.le

private theorem d2_nonpos {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hmax : ∀ s, f s ≤ f 0) : iteratedDeriv 2 f 0 ≤ 0 := by
  by_contra! hp
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp <|
    (isOpen_lt continuous_const (hf.continuous_iteratedDeriv' 2)).mem_nhds hp
  have hconv : StrictConvexOn ℝ (Metric.ball 0 r) f :=
    strictConvexOn_of_deriv2_pos' (convex_ball _ _) hf.continuous.continuousOn fun s hs => by
      rw [← iteratedDeriv_eq_iterate]; exact hsub hs
  have hmem : ∀ s : ℝ, |s| < r → s ∈ Metric.ball 0 r := fun s h => by simpa [Metric.mem_ball] using h
  have hm := hconv.2 (hmem (-(r / 2)) (by rw [abs_neg, abs_of_pos (by linarith)]; linarith))
    (hmem (r / 2) (by rw [abs_of_pos (by linarith)]; linarith)) (by linarith)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hm
  rw [show (1 : ℝ) / 2 * -(r / 2) + 1 / 2 * (r / 2) = 0 by ring] at hm
  linarith [hmax (-(r / 2)), hmax (r / 2)]

private theorem line_pen {n : ℕ} (x : Space n) (i : Fin n) (a : ℝ) :
    let f := fun s : ℝ => 1 + ‖x + s • EuclideanSpace.basisFun (Fin n) ℝ i‖ ^ 2 + a
    ContDiff ℝ 2 f ∧ iteratedDeriv 2 f 0 = 2 := by
  have he := (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.norm_eq_one i
  have hEq : (fun s : ℝ => 1 + ‖x + s • EuclideanSpace.basisFun (Fin n) ℝ i‖ ^ 2 + a) =
      fun s => (1 + ‖x‖ ^ 2 + a) + (2 * x i) * s + s ^ 2 := by
    funext s
    rw [norm_add_sq_real, real_inner_smul_right, EuclideanSpace.inner_basisFun_real,
      norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs]; ring
  rw [hEq]
  refine ⟨by fun_prop, ?_⟩
  have hd : deriv (fun s : ℝ => (1 + ‖x‖ ^ 2 + a) + 2 * x i * s + s ^ 2) =
      fun s => 2 * x i + 2 * s := funext fun s => by
    have h1 : HasDerivAt (fun s : ℝ => (1 + ‖x‖ ^ 2 + a) + 2 * x i * s) (2 * x i) s := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id s).const_mul (2 * x i)).const_add (1 + ‖x‖ ^ 2 + a)
    have h2 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * s) s := by simpa using hasDerivAt_pow 2 s
    exact (h1.add h2).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd]; simp

end OMA.S_mo_327943

open OMA.S_mo_327943 in
theorem OMA.solution : type_of% @OMA.S_mo_327943.main := by
  intro n yPlus yMinus _ hyM u₁ u₂ hu₁ hu₂ h1i h2i t₀ ht₀ x₀
  by_contra! hc
  obtain ⟨B₁, hB₁, hb₁⟩ := hu₁.2.1
  obtain ⟨B₂, hB₂, hb₂⟩ := hu₂.2.1
  let B := B₁ + B₂
  have hB : 0 ≤ B := add_nonneg hB₁ hB₂
  let w : ℝ × Space n → ℝ := fun p => Real.exp (-B * p.1) * (u₂ p - u₁ p)
  have hw (t : ℝ) (ht : 0 ≤ t) (x : Space n) : w (t, x) ≤ B := by
    have he := Real.exp_le_one_iff.mpr (by nlinarith : -B * t ≤ 0)
    have hv : u₂ (t, x) - u₁ (t, x) ≤ B := by
      linarith [(abs_le.mp (hb₁ t ht x)).1, (abs_le.mp (hb₂ t ht x)).2]
    exact (mul_le_mul_of_nonneg_left hv (Real.exp_nonneg _)).trans
      ((mul_le_mul_of_nonneg_right he hB).trans_eq (one_mul B))
  have hw0 : 0 < w (t₀, x₀) := mul_pos (Real.exp_pos _) (sub_pos.mpr hc)
  let r : ℝ := 2 * n + 1
  have hr : 1 ≤ r := by dsimp [r]; linarith [Nat.cast_nonneg (α := ℝ) n]
  let sc : ℝ := 1 + ‖x₀‖ ^ 2 + r * t₀
  have hsc : 0 < sc := by dsimp [sc]; positivity
  let ε := w (t₀, x₀) / (2 * sc)
  have hε : 0 < ε := by dsimp [ε]; positivity
  let g : ℝ × Space n → ℝ := fun p => w p - ε * (1 + ‖p.2‖ ^ 2 + r * p.1)
  have hpos : 0 < g (t₀, x₀) := by
    have : ε * sc = w (t₀, x₀) / 2 := by dsimp [ε]; field_simp [hsc.ne']
    change 0 < w (t₀, x₀) - ε * sc; linarith
  let M := max t₀ ‖x₀‖ + (B + 1) / ε + 1
  have htM : t₀ < M := by dsimp [M]; linarith [le_max_left t₀ ‖x₀‖, show 0 ≤ (B + 1) / ε by positivity]
  have hxM : ‖x₀‖ ≤ M := by dsimp [M]; linarith [le_max_right t₀ ‖x₀‖, show 0 ≤ (B + 1) / ε by positivity]
  have hM1 : 1 ≤ M := by dsimp [M]; linarith [norm_nonneg x₀, le_max_right t₀ ‖x₀‖, show 0 ≤ (B + 1) / ε by positivity]
  have hBM : B < ε * M := by
    have : (B + 1) / ε < M := by dsimp [M]; linarith [norm_nonneg x₀, le_max_right t₀ ‖x₀‖]
    nlinarith [(div_lt_iff₀ hε).mp this]
  have g_neg (t : ℝ) (ht : 0 ≤ t) (x : Space n) (h : t = 0 ∨ t = M ∨ M < ‖x‖) : g (t, x) < 0 := by
    rcases h with rfl | rfl | hx
    · dsimp [g, w]; rw [h1i, h2i]
      simp only [mul_zero, Real.exp_zero, one_mul, add_zero]
      linarith [hyM.2.2 x, show 0 < ε * (1 + ‖x‖ ^ 2) by positivity]
    · have : ε * M ≤ ε * (1 + ‖x‖ ^ 2 + r * M) :=
        mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg ‖x‖]) hε.le
      linarith [hw M ht x]
    · have : ε * M ≤ ε * (1 + ‖x‖ ^ 2 + r * t) :=
        mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg x, mul_nonneg (show 0 ≤ r by linarith) ht]) hε.le
      linarith [hw t ht x]
  let K : Set (ℝ × Space n) := Icc 0 M ×ˢ Metric.closedBall 0 M
  have h0K : (t₀, x₀) ∈ K := ⟨⟨ht₀, htM.le⟩, by simpa [Metric.mem_closedBall] using hxM⟩
  have hcg : ContinuousOn g K := by
    have hK : K ⊆ slab n := fun _ hp => hp.1.1
    have := hu₁.1.continuousOn.mono hK
    have := hu₂.1.continuousOn.mono hK
    dsimp [g, w]; fun_prop
  obtain ⟨⟨t, x⟩, hm, hmax⟩ := (isCompact_Icc.prod (isCompact_closedBall _ _)).exists_isMaxOn ⟨_, h0K⟩ hcg
  have hgmax : 0 < g (t, x) := hpos.trans_le (hmax h0K)
  have htlo : 0 < t := lt_of_le_of_ne hm.1.1 fun h => by linarith [g_neg t hm.1.1 x (Or.inl h.symm)]
  have hthi : t < M := lt_of_le_of_ne hm.1.2 fun h => by linarith [g_neg t hm.1.1 x (Or.inr (Or.inl h))]
  have hmaxT : IsLocalMax (fun s => g (s, x)) t :=
    IsMaxOn.isLocalMax (s := Icc 0 M) (fun s hs => hmax ⟨hs, hm.2⟩) (Icc_mem_nhds htlo hthi)
  have hmaxX (y : Space n) : g (t, y) ≤ g (t, x) :=
    if hy : ‖y‖ ≤ M then hmax ⟨hm.1, by simpa [Metric.mem_closedBall] using hy⟩
    else (g_neg t htlo.le y (Or.inr (Or.inr (lt_of_not_ge hy)))).le.trans hgmax.le
  have hvpos : 0 < u₂ (t, x) - u₁ (t, x) :=
    pos_of_mul_pos_right (by change 0 < w (t, x) - _ at hgmax; linarith [show 0 < ε * (1 + ‖x‖ ^ 2 + r * t) by positivity])
      (Real.exp_nonneg _)
  let E := Real.exp (-B * t)
  let L₁ := lap (fun y => u₁ (t, y)) x
  let L₂ := lap (fun y => u₂ (t, y)) x
  have htime (u : ℝ × Space n → ℝ) (hu : IsBoundedSolution u) :
      HasDerivAt (fun s => u (s, x)) (timeDerivative u t x) t :=
    (((sm_pos hu htlo x).comp t (by fun_prop)).differentiableAt (by simp)).hasDerivAt
  have hgt : HasDerivAt (fun s => g (s, x))
      (E * (L₂ - L₁) - E * ((B + u₁ (t, x) + u₂ (t, x)) * (u₂ (t, x) - u₁ (t, x))) - ε * r) t := by
    have hraw : HasDerivAt (fun s => g (s, x))
        (E * (-B * 1) * (u₂ (t, x) - u₁ (t, x)) +
          E * (timeDerivative u₂ t x - timeDerivative u₁ t x) - ε * (r * 1)) t :=
      (((hasDerivAt_id t).const_mul (-B)).exp.mul ((htime u₂ hu₂).sub (htime u₁ hu₁))).sub
        ((((hasDerivAt_id t).const_mul r).const_add (1 + ‖x‖ ^ 2)).const_mul ε)
    rw [hu₁.2.2 t htlo x, hu₂.2.2 t htlo x, sq_abs, sq_abs] at hraw
    rwa [show E * (-B * 1) * (u₂ (t, x) - u₁ (t, x)) + E * ((L₂ - u₂ (t, x) ^ 2) - (L₁ - u₁ (t, x) ^ 2)) - ε * (r * 1) =
      E * (L₂ - L₁) - E * ((B + u₁ (t, x) + u₂ (t, x)) * (u₂ (t, x) - u₁ (t, x))) - ε * r by ring] at hraw
  have hzero := hmaxT.hasDerivAt_eq_zero hgt
  have hsec (i : Fin n) :
      E * (iteratedDeriv 2 (fun s : ℝ => u₂ (t, x + s • EuclideanSpace.basisFun (Fin n) ℝ i)) 0 -
           iteratedDeriv 2 (fun s : ℝ => u₁ (t, x + s • EuclideanSpace.basisFun (Fin n) ℝ i)) 0) ≤ 2 * ε := by
    let ln := fun s : ℝ => x + s • EuclideanSpace.basisFun (Fin n) ℝ i
    let v₁ := fun s : ℝ => u₁ (t, ln s)
    let v₂ := fun s : ℝ => u₂ (t, ln s)
    let P := fun s : ℝ => 1 + ‖ln s‖ ^ 2 + r * t
    have sl (u : ℝ × Space n → ℝ) (hu : IsBoundedSolution u) : ContDiff ℝ 2 (fun s : ℝ => u (t, ln s)) :=
      contDiff_iff_contDiffAt.mpr fun s => ((sm_pos hu htlo (ln s)).comp s
        (show ContDiffAt ℝ ∞ (fun s : ℝ => (t, ln s)) s by dsimp [ln]; fun_prop)).of_le
          (WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top))
    have h1 : ContDiff ℝ 2 v₁ := sl u₁ hu₁
    have h2 : ContDiff ℝ 2 v₂ := sl u₂ hu₂
    obtain ⟨hp, hp2⟩ := line_pen x i (r * t)
    have hA : ContDiffAt ℝ 2 (fun s : ℝ => E * (v₂ - v₁) s) 0 :=
      (contDiff_const.mul (h2.sub h1)).contDiffAt
    have hB' : ContDiffAt ℝ 2 (fun s : ℝ => ε * P s) 0 := (contDiff_const.mul hp).contDiffAt
    let F : ℝ → ℝ := fun s => E * (v₂ s - v₁ s) - ε * P s
    have hle := d2_nonpos (f := F) ((contDiff_const.mul (h2.sub h1)).sub (contDiff_const.mul hp))
      (fun s => by change g (t, ln s) ≤ g (t, ln 0); simpa [ln] using hmaxX (ln s))
    change iteratedDeriv 2 ((fun s : ℝ => E * (v₂ - v₁) s) - (fun s : ℝ => ε * P s)) 0 ≤ 0 at hle
    rw [iteratedDeriv_sub hA hB', iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
      iteratedDeriv_sub h2.contDiffAt h1.contDiffAt, hp2] at hle
    change E * (iteratedDeriv 2 v₂ 0 - iteratedDeriv 2 v₁ 0) ≤ _
    linarith
  have hLap : E * (L₂ - L₁) ≤ 2 * ε * n := by
    dsimp only [L₂, L₁, lap]
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    simpa [nsmul_eq_mul, mul_comm, mul_left_comm] using
      Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) fun i _ => hsec i
  have hreact : 0 ≤ B + u₁ (t, x) + u₂ (t, x) := by
    linarith [(abs_le.mp (hb₁ t htlo.le x)).1, (abs_le.mp (hb₂ t htlo.le x)).1]
  have hterm := mul_nonneg (show 0 ≤ E from Real.exp_nonneg _) (mul_nonneg hreact hvpos.le)
  dsimp only [r] at hzero
  nlinarith only [hLap, hterm, hzero, hε]
