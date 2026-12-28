import OMAReductions.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R1

-- Reduction NavierStokes.navier_stokes_existence_and_smoothness_periodic.R1.H2.R3
-- Credit: @kumagi
-- Source: https://www.claymath.org/millennium/Navier-Stokes-Equation/

/-!
# Pressure drops and viscous dissipation at velocity records

At a strict record of speed the transport term does no work and the
Laplacian contributes at most minus the squared spatial gradient.
A maximum of log(1+log(1+‖v‖²)) minus a strictly increasing penalty
selects such a record in any tail of an unbounded solution. This yields
a one-sided pressure-work test retaining the gradient term.

Along the straight ray in the instantaneous velocity direction, an
elementary Taylor estimate then forces a large pressure drop or large
positive curvature at every scale at the same record. The two open
estimates concern only distances comparable to the inverse speed.

Related work: LTS Wiki declaration 2411699 describes a late-record
pressure test. Here we prove the calculation directly with dissipation
and separate the finite pressure drop from the directional curvature.
-/

namespace OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R1_H2_R3
open NavierStokes Set InnerProductSpace ContDiff EuclideanGeometry Filter Topology
open scoped Laplacian RealInnerProductSpace

/-- A one-dimensional maximum test, using only a right-hand limit
of the derivative quotient at the selected point. -/
lemma second_test {f g : ℝ → ℝ} {a : ℝ} (hf : ∀ r, HasDerivAt f (g r) r)
    (hg : HasDerivAt g a 0) (hm : ∀ r, f r ≤ f 0) : g 0 = 0 ∧ a ≤ 0 := by
  have hz : g 0 = 0 := (show IsLocalMax f 0 from Eventually.of_forall hm).hasDerivAt_eq_zero (hf 0)
  refine ⟨hz,?_⟩
  by_contra! ha
  have h : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < g t := by
    filter_upwards [hg.tendsto_slope_zero_right.eventually (lt_mem_nhds ha),
      self_mem_nhdsWithin] with t ht ht'
    change 0 < t at ht'
    simp only [zero_add,hz,sub_zero,smul_eq_mul] at ht
    exact pos_of_mul_pos_right ht (by positivity)
  obtain ⟨δ,hδ,hg'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope f g hδ
    ((continuous_iff_continuousAt.mpr fun r => (hf r).continuousAt).continuousOn) (fun r _ => hf r)
  have hc' : 0 < g c := hg' hc
  rw [he] at hc'
  exact hc'.not_ge (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hm δ)) (sub_nonneg.mpr (le_of_lt hδ)))

lemma ray (x e : ℝ³) (r : ℝ) : HasDerivAt (fun s : ℝ => x+s • e) e r := by
  simpa only [one_smul,zero_add, Pi.add_def] using (hasDerivAt_const r x).add ((hasDerivAt_id' r).smul_const e)

lemma directional {u : ℝ³ → ℝ³} (hu : ContDiff ℝ ∞ u) {x : ℝ³}
    (hm : ∀ y, ‖u y‖ ≤ ‖u x‖) (e : ℝ³) :
    ⟪u x, fderiv ℝ u x e⟫ = 0 ∧
    ⟪u x, iteratedFDeriv ℝ 2 u x ![e,e]⟫ + ‖fderiv ℝ u x e‖^2 ≤ 0 := by
  let y := fun r : ℝ => x+r • e
  let D := fderiv ℝ u
  have hD : Differentiable ℝ D := (hu.fderiv_right (m := 1) (by decide)).differentiable one_ne_zero
  have h1 (r : ℝ) : HasDerivAt (fun s => u (y s)) (D (y r) e) r :=
    ((hu.differentiable (by simp) (y r)).hasFDerivAt).comp_hasDerivAt r (ray x e r)
  have h2 : HasDerivAt (fun s => D (y s) e) (fderiv ℝ D (y 0) e e) 0 := by
    simpa only [Function.comp_def,map_zero,add_zero,y] using
      (((hD (y 0)).hasFDerivAt.comp_hasDerivAt 0 (ray x e 0)).clm_apply (hasDerivAt_const 0 e))
  have h3 := ((h1 0).inner ℝ h2).const_mul 2
  have h4 (r : ℝ) : ‖u (y r)‖^2 ≤ ‖u (y 0)‖^2 := by
    rw [show y 0=x by simp [y]]
    exact pow_le_pow_left₀ (norm_nonneg _) (hm _) _
  obtain ⟨h5,h6⟩ := second_test (fun r => (h1 r).norm_sq) h3 h4
  simp only [y,zero_smul,add_zero,real_inner_self_eq_norm_sq,D] at h5 h6
  rw [iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one]
  constructor <;> linarith

/-- At a spatial maximum of speed the transport term is orthogonal
to velocity, and diffusion pays the full squared gradient. -/
lemma spatial {u : ℝ³ → ℝ³} (hu : ContDiff ℝ ∞ u) {x : ℝ³}
    (hm : ∀ y, ‖u y‖ ≤ ‖u x‖) :
    ⟪u x, fderiv ℝ u x (u x)⟫ = 0 ∧
    ⟪u x, Δ u x⟫ + (∑ i : Fin 3, ‖fderiv ℝ u x (EuclideanSpace.basisFun (Fin 3) ℝ i)‖^2) ≤ 0 := by
  refine ⟨(directional hu hm _).1,?_⟩
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis u b]
  simp only [inner_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_nonpos fun i _ => (directional hu hm (b i)).2

/-- One-sided Taylor inequality. The derivative of the pressure
may be very negative. Only an upper bound on curvature is used. -/
lemma parabola {q : ℝ → ℝ} (hq : ContDiff ℝ ∞ q)
    {r K : ℝ} (hr : 0 < r) (hK : ∀ s ∈ Ioo 0 r, deriv (deriv q) s ≤ K) :
    q r ≤ q 0 + deriv q 0 * r + K/2 * r^2 := by
  have h1 : Differentiable ℝ q := hq.differentiable (by simp)
  have h2 : Differentiable ℝ (deriv q) :=
    (hq.of_le (by decide : (1:ℕ∞ω)+1 ≤ ∞)).deriv'.differentiable one_ne_zero
  let f := fun s : ℝ => q s - K/2 * s^2
  have hf (s : ℝ) : HasDerivAt f (deriv q s - K*s) s := by
    convert (h1 s).hasDerivAt.sub (((hasDerivAt_id' s).pow 2).const_mul (K/2)) using 1
    all_goals first | rfl | ring
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope f (fun s => deriv q s - K*s)
    hr ((continuous_iff_continuousAt.mpr fun s => (hf s).continuousAt).continuousOn)
    (fun s _ => hf s)
  obtain ⟨b,hb,hb'⟩ := exists_deriv_eq_slope (deriv q) hc.1
    h2.continuous.continuousOn h2.differentiableOn
  have ht := hK b ⟨hb.1,hb.2.trans hc.2⟩
  rw [hb',sub_zero,div_le_iff₀ hc.1] at ht
  rw [sub_zero,eq_div_iff hr.ne'] at he
  dsimp [f] at he
  nlinarith [mul_le_mul_of_nonneg_right ht hr.le]

lemma drop {p : ℝ³ → ℝ} (hp : ContDiff ℝ ∞ p) (x u : ℝ³) {r a b : ℝ}
    (hr : 0 < r) (hd : p x - p (x+r • u) ≤ r*a)
    (hk : ∀ s ∈ Ioo 0 r, r * deriv (deriv (fun z : ℝ => p (x+z • u))) s ≤ 2*b) :
    -⟪u,gradient p x⟫ ≤ a+b := by
  let q := fun z : ℝ => p (x+z • u)
  have hq : ContDiff ℝ ∞ q := by unfold q; fun_prop
  have h := parabola hq hr (K := 2*b/r) (fun s hs => by
    rw [le_div_iff₀ hr,mul_comm]
    exact hk s hs)
  have h' : deriv q 0 = ⟪u,gradient p x⟫ := by
    have ht := ((hp.differentiable (by simp) (x+(0:ℝ) • u)).hasFDerivAt).comp_hasDerivAt 0 (ray x u 0)
    simpa only [Function.comp_def,zero_smul,add_zero,inner_gradient_right,conj_trivial,q] using ht.deriv
  rw [h',show q 0 = p x by simp [q],show q r = p (x+r • u) by rfl,
    show 2*b/r/2*r^2 = r*b by field_simp] at h
  apply le_of_mul_le_mul_left _ hr
  linarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/NavierStokes.navier_stokes_existence_and_smoothness_periodic.R1.H2.R1.lean#L25-L97 (via LTS Wiki)
-- The preceding source supplies the next three periodic-cell lemmas.
private lemma isOnePeriodic_int_shift {α : Type*} {w : ℝ³ → α} (hw : IsOnePeriodic w)
    (y : ℝ³) (i : Fin 3) (k : ℤ) :
    w (y + (k : ℝ) • EuclideanSpace.single i (1 : ℝ)) = w y := by
  have hnat : ∀ (m : ℕ) (z : ℝ³),
      w (z + (m : ℝ) • EuclideanSpace.single i (1 : ℝ)) = w z := by
    intro m
    induction m with
    | zero =>
      intro z
      simp
    | succ m ih =>
      intro z
      have hstep : z + ((m + 1 : ℕ) : ℝ) • EuclideanSpace.single i (1 : ℝ) =
          (z + (m : ℝ) • EuclideanSpace.single i (1 : ℝ)) +
            EuclideanSpace.single i (1 : ℝ) := by
        push_cast
        rw [add_smul, one_smul, add_assoc]
      rw [hstep, hw _ i, ih z]
  rcases k with m | m
  · simpa using hnat m y
  · have hcancel : (y + (Int.negSucc m : ℝ) • EuclideanSpace.single i (1 : ℝ)) +
        ((m + 1 : ℕ) : ℝ) • EuclideanSpace.single i (1 : ℝ) = y := by
      rw [add_assoc, ← add_smul]
      simp
    calc
      w (y + (Int.negSucc m : ℝ) • EuclideanSpace.single i (1 : ℝ))
        = w ((y + (Int.negSucc m : ℝ) • EuclideanSpace.single i (1 : ℝ)) +
            ((m + 1 : ℕ) : ℝ) • EuclideanSpace.single i (1 : ℝ)) :=
          (hnat (m + 1) _).symm
      _ = w y := by rw [hcancel]

private lemma isOnePeriodic_eq_unit_cube {α : Type*} {w : ℝ³ → α} (hw : IsOnePeriodic w)
    (x : ℝ³) :
    ∃ y : ℝ³,
      y ∈ (fun f : Fin 3 → ℝ => ∑ i : Fin 3, f i • EuclideanSpace.single i (1 : ℝ)) ''
        Set.pi univ (fun _ : Fin 3 => Icc (0 : ℝ) 1) ∧
      w x = w y := by
  let f : Fin 3 → ℝ := fun i => Int.fract (x i)
  let y : ℝ³ := ∑ i : Fin 3, f i • EuclideanSpace.single i (1 : ℝ)
  have hy_mem : y ∈ (fun g : Fin 3 → ℝ => ∑ i : Fin 3, g i • EuclideanSpace.single i (1 : ℝ)) ''
      Set.pi univ (fun _ : Fin 3 => Icc (0 : ℝ) 1) :=
    ⟨f, fun i _ => ⟨Int.fract_nonneg (x i), (Int.fract_lt_one (x i)).le⟩, rfl⟩
  have hx_eq : x = ((y + (⌊x 0⌋ : ℝ) • EuclideanSpace.single 0 (1 : ℝ)) +
      (⌊x 1⌋ : ℝ) • EuclideanSpace.single 1 (1 : ℝ)) +
      (⌊x 2⌋ : ℝ) • EuclideanSpace.single 2 (1 : ℝ) := by
    ext j
    dsimp only [y, f]
    rw [Fin.sum_univ_three]
    fin_cases j <;> simp [Int.fract_add_floor]
  refine ⟨y, hy_mem, ?_⟩
  rw [hx_eq, isOnePeriodic_int_shift hw _ 2 ⌊x 2⌋,
    isOnePeriodic_int_shift hw _ 1 ⌊x 1⌋, isOnePeriodic_int_shift hw _ 0 ⌊x 0⌋]

private lemma periodic_compact_slab_bound {T t₀ : ℝ} {v : ℝ³ → ℝ → ℝ³}
    (ht₀ : t₀ ∈ Ico 0 T)
    (hv_smooth : ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T))
    (hv_per : ∀ t ∈ Ico 0 T, IsOnePeriodic (v · t)) :
    ∃ M₁ : ℝ, ∀ (x : ℝ³), ∀ t ∈ Icc 0 t₀, ‖v x t‖ ≤ M₁ := by
  let φ : (Fin 3 → ℝ) → ℝ³ := fun f => ∑ i : Fin 3, f i • EuclideanSpace.single i (1 : ℝ)
  let Q : Set ℝ³ := φ '' Set.pi univ (fun _ : Fin 3 => Icc (0 : ℝ) 1)
  have hφ_cont : Continuous φ :=
    continuous_finsetSum Finset.univ fun i _ => (continuous_apply i).smul continuous_const
  have hQ_comp : IsCompact Q := (isCompact_univ_pi fun _ => isCompact_Icc).image hφ_cont
  have hK_comp : IsCompact (Q ×ˢ Icc (0 : ℝ) t₀) := hQ_comp.prod isCompact_Icc
  have hsub : Q ×ˢ Icc (0 : ℝ) t₀ ⊆ univ ×ˢ Ico 0 T := by
    rintro ⟨y, t⟩ ⟨_, ht⟩
    exact ⟨mem_univ y, ⟨ht.1, lt_of_le_of_lt ht.2 ht₀.2⟩⟩
  obtain ⟨M₁, hM₁⟩ := hK_comp.exists_bound_of_continuousOn (hv_smooth.continuousOn.mono hsub)
  refine ⟨M₁, fun x t ht => ?_⟩
  have ht_Ico : t ∈ Ico 0 T := ⟨ht.1, lt_of_le_of_lt ht.2 ht₀.2⟩
  obtain ⟨y, hyQ, hxy⟩ := isOnePeriodic_eq_unit_cube (hv_per t ht_Ico) x
  rw [hxy]
  exact hM₁ (y, t) ⟨hyQ, ht⟩

lemma left_test {f : ℝ → ℝ} {a t : ℝ} (ht : 0 < t) (hd : HasDerivAt f a t)
    (hm : ∀ s ∈ Icc 0 t, f s ≤ f t) : 0 ≤ a := by
  apply ge_of_tendsto hd.tendsto_slope_zero_left
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (lt_mem_nhds (show -t < 0 by linarith))] with u hu hu'
  change u < 0 at hu
  change -t < u at hu'
  rw [smul_eq_mul]
  exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr hu.le)
    (sub_nonpos.mpr (hm (t+u) ⟨by linarith,by linarith⟩))

/- A strict speed record in the tail, maximizing a penalized quantity.
The penalty can use any bounded increasing budget. -/
set_option maxHeartbeats 1000000 in
theorem select_record {T : ℝ} (hT : 0 < T) {v : ℝ³ → ℝ → ℝ³}
    (hv : ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T))
    (hper : ∀ t ∈ Ico 0 T, IsOnePeriodic (v · t))
    (hu : ∀ M : ℝ, ∃ x, ∃ t ∈ Ico 0 T, M < ‖v x t‖)
    (A : ℝ → ℝ) (hA : ContinuousOn A (Ico 0 T)) (ha : MonotoneOn A (Ico 0 T))
    {C : ℝ} (hc : ∀ t ∈ Ico 0 T, A t ≤ C)
    (P : ℝ → ℝ) (hP : ContinuousOn P (Ici 0)) (hp : StrictMonoOn P (Ici 0))
    (hl : Tendsto P atTop atTop) (R : ℝ) :
    ∃ x, ∃ t ∈ Ioo 0 T, R < ‖v x t‖ ∧
      (∀ y, ‖v y t‖ ≤ ‖v x t‖) ∧ (∀ y, ∀ s ∈ Ico 0 t, ‖v y s‖ < ‖v x t‖) ∧
      ∀ s ∈ Icc 0 t, P (‖v x s‖^2) - A s - s ≤ P (‖v x t‖^2) - A t - t := by
  have h0 : (0:ℝ) ∈ Ico 0 T := ⟨le_rfl,hT⟩
  obtain ⟨L,hL⟩ := periodic_compact_slab_bound h0 hv hper
  let H := max R L
  obtain ⟨b,hb⟩ := eventually_atTop.1
    (hl.eventually (eventually_gt_atTop (P (H^2) + C + T - A 0)))
  obtain ⟨z,u,hu',huge⟩ := hu (|b|+1)
  have hbo : b ≤ ‖v z u‖^2 := by nlinarith [le_abs_self b, abs_nonneg b]
  let φ : (Fin 3 → ℝ) → ℝ³ := fun f => ∑ i : Fin 3, f i • EuclideanSpace.single i (1 : ℝ)
  let Q : Set ℝ³ := φ '' Set.pi univ (fun _ => Icc (0 : ℝ) 1)
  have hφ : Continuous φ :=
    continuous_finsetSum Finset.univ fun i _ => (continuous_apply i).smul continuous_const
  have hQ : IsCompact Q := (isCompact_univ_pi fun _ => isCompact_Icc).image hφ
  have hsub : Icc (0:ℝ) u ⊆ Ico 0 T := fun _ h => ⟨h.1,h.2.trans_lt hu'.2⟩
  let F : ℝ³ × ℝ → ℝ := fun w => P (‖v w.1 w.2‖^2) - A w.2 - w.2
  have hcont : ContinuousOn F (Q ×ˢ Icc 0 u) := by
    have hws : ContinuousOn (↿v) (Q ×ˢ Icc 0 u) :=
      hv.continuousOn.mono fun w hw => ⟨mem_univ _,hsub hw.2⟩
    exact ((hP.comp (hws.norm.pow 2) (fun w _ => show 0 ≤ ‖v w.1 w.2‖^2 from sq_nonneg _)).sub
      (hA.comp continuous_snd.continuousOn (fun _ h => hsub h.2))).sub continuous_snd.continuousOn
  obtain ⟨z',hz',_⟩ := isOnePeriodic_eq_unit_cube (hper u hu') z
  obtain ⟨⟨x,t⟩,⟨_,ht⟩,hm⟩ := (hQ.prod isCompact_Icc).exists_isMaxOn
    ⟨(z',u),hz',hu'.1,le_rfl⟩ hcont
  change t ∈ Icc 0 u at ht
  have all (y : ℝ³) (s : ℝ) (hs : s ∈ Icc 0 u) :
      P (‖v y s‖^2)-A s-s ≤ P (‖v x t‖^2)-A t-t := by
    obtain ⟨y',hy',he'⟩ := isOnePeriodic_eq_unit_cube (hper s (hsub hs)) y
    rw [he']
    change F (y',s) ≤ F (x,t)
    exact hm (show (y',s) ∈ Q ×ˢ Icc 0 u from ⟨hy',hs⟩)
  have hb' := hb _ hbo
  have hhigh : H < ‖v x t‖ := by
    by_contra! h
    have hh := hp.monotoneOn (show ‖v x t‖^2 ∈ Ici (0:ℝ) from mem_Ici.mpr (sq_nonneg (‖v x t‖)))
      (show H^2 ∈ Ici (0:ℝ) from mem_Ici.mpr (sq_nonneg (H))) (pow_le_pow_left₀ (norm_nonneg _) h 2)
    linarith [all z u ⟨hu'.1,le_rfl⟩,hc u hu',ha h0 (hsub ht) ht.1,hu'.2,ht.1]
  have ht0 : 0 < t := by
    by_contra! h
    exact hhigh.not_ge ((hL x t ⟨ht.1,h⟩).trans (le_max_right _ _))
  refine ⟨x,t,⟨ht0,(hsub ht).2⟩,(le_max_left _ _).trans_lt hhigh,?_,?_,?_⟩
  · intro y
    by_contra! h
    have hh := hp (show ‖v x t‖^2 ∈ Ici (0:ℝ) from mem_Ici.mpr (sq_nonneg (‖v x t‖)))
      (show ‖v y t‖^2 ∈ Ici (0:ℝ) from mem_Ici.mpr (sq_nonneg (‖v y t‖))) (by nlinarith [norm_nonneg (v x t)])
    linarith [all y t ht]
  · intro y s hs
    have hsu : s ∈ Icc 0 u := ⟨hs.1,hs.2.le.trans ht.2⟩
    by_contra! h
    have hh := hp.monotoneOn (show ‖v x t‖^2 ∈ Ici (0:ℝ) from mem_Ici.mpr (sq_nonneg (‖v x t‖)))
      (show ‖v y s‖^2 ∈ Ici (0:ℝ) from mem_Ici.mpr (sq_nonneg (‖v y s‖))) (pow_le_pow_left₀ (norm_nonneg _) h 2)
    linarith [ha (hsub hsu) (hsub ht) hs.2.le,hs.2,all y s hsu]
  exact fun s hs => all x s ⟨hs.1,hs.2.trans ht.2⟩

lemma slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T t : ℝ} {v : ℝ³ → ℝ → E} (hv : ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T))
    (ht : t ∈ Ico 0 T) : ContDiff ℝ ∞ (v · t) := by
  rw [← contDiffOn_univ]
  exact hv.comp (f := fun x => (x,t)) (by fun_prop) fun _ _ => ⟨mem_univ _,ht⟩

lemma time_deriv {T t : ℝ} {v : ℝ³ → ℝ → ℝ³}
    (hv : ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T)) (ht : t ∈ Ioo 0 T) (x : ℝ³) :
    HasDerivAt (v x) (derivWithin (v x) (Ici 0) t) t := by
  have hh : ContDiffOn ℝ ∞ (v x) (Ico 0 T) :=
    hv.comp (f := fun s => (x,s)) (by fun_prop) fun _ h => ⟨mem_univ _,h⟩
  rw [derivWithin_of_mem_nhds (Ici_mem_nhds ht.1)]
  exact ((hh.contDiffAt (Ico_mem_nhds ht.1 ht.2)).differentiableAt (by simp)).hasDerivAt

open Real in
lemma clock_properties :
    let P := fun z : ℝ => log (1+log (1+z))
    ContinuousOn P (Ici 0) ∧ StrictMonoOn P (Ici 0) ∧ Tendsto P atTop atTop := by
  intro P
  have hpos {z : ℝ} (hz : z ∈ Ici 0) : 0 < 1+log (1+z) := by
    have : 0 ≤ z := hz
    linarith [Real.log_nonneg (show 1 ≤ 1+z by linarith)]
  refine ⟨?_,?_,?_⟩
  · have h : ContinuousOn (fun z : ℝ => log (1+z)) (Ici 0) :=
      ((continuousOn_const (c := (1:ℝ))).add (continuousOn_id' _)).log (fun z hz => by
        have : 0 ≤ z := hz
        dsimp
        positivity)
    exact (continuousOn_const.add h).log (fun _ hz => (hpos hz).ne')
  · intro x hx y _ h
    have : 0 ≤ x := hx
    exact log_lt_log (hpos hx) (by
      have := log_lt_log (by positivity : 0 < 1+x) (show 1+x < 1+y by linarith)
      linarith)
  have h : Tendsto (fun z : ℝ => 1+z) atTop atTop :=
    tendsto_atTop_mono (fun z => show z ≤ 1+z by linarith) tendsto_id
  exact (Real.tendsto_log_atTop.comp h).comp (Real.tendsto_log_atTop.comp h)

open Real in
lemma rising {u : ℝ → ℝ³} {t : ℝ} {w : ℝ³} (ht : 0 < t)
    (hu : HasDerivAt u w t) {A : ℝ → ℝ} (ha : DifferentiableAt ℝ A t)
    (hm : ∀ s ∈ Icc 0 t, log (1+log (1+‖u s‖^2)) - 2*A s - s ≤
      log (1+log (1+‖u t‖^2)) - 2*A t - t) :
    deriv A t * ((1+‖u t‖^2)*(1+log (1+‖u t‖^2))) < ⟪u t,w⟫ := by
  have h1 : 0 < 1+‖u t‖^2 := by positivity
  have h2 : 0 < 1+log (1+‖u t‖^2) := by
    linarith [Real.log_nonneg (show 1 ≤ 1+‖u t‖^2 by simp)]
  have h3 := (((((hu.norm_sq.const_add 1).log h1.ne').const_add 1).log h2.ne').sub
    (ha.hasDerivAt.const_mul 2)).sub (hasDerivAt_id' t)
  have h4 := left_test ht h3 hm
  have h5 : 2 * deriv A t < 2 * ⟪u t,w⟫ / (1+‖u t‖^2) / (1+log (1+‖u t‖^2)) := by linarith
  rw [lt_div_iff₀ h2,lt_div_iff₀ h1] at h5
  linarith

open Real in
/-- Any loss of boundedness forces strict speed records at which the
adverse pressure work exceeds both the full gradient dissipation and
a logarithmic growth allowance with finite time budget. -/
theorem pressure_record {T : ℝ} (hT : 0 < T) {v : ℝ³ → ℝ → ℝ³} {p : ℝ³ → ℝ → ℝ}
    (hNS : ∀ x, ∀ t ∈ Ico 0 T, derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
      Δ (v · t) x - gradient (p · t) x)
    (hv : ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T))
    (hper : ∀ t ∈ Ico 0 T, IsOnePeriodic (v · t))
    (hu : ∀ M : ℝ, ∃ x, ∃ t ∈ Ico 0 T, M < ‖v x t‖)
    (A : ℝ → ℝ) (hA : ContinuousOn A (Ico 0 T)) (ha : MonotoneOn A (Ico 0 T))
    (hd : ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ A t)
    {C : ℝ} (hc : ∀ t ∈ Ico 0 T, A t ≤ C) {τ : ℝ} (hτ : τ ∈ Ico 0 T) (R : ℝ) :
    ∃ x, ∃ t ∈ Ioo τ T, R < ‖v x t‖ ∧
      (∀ y, ‖v y t‖ ≤ ‖v x t‖) ∧ (∀ y, ∀ s ∈ Ico 0 t, ‖v y s‖ < ‖v x t‖) ∧
      (∑ i : Fin 3, ‖fderiv ℝ (v · t) x (EuclideanSpace.basisFun (Fin 3) ℝ i)‖^2) +
        deriv A t * ((1+‖v x t‖^2)*(1+log (1+‖v x t‖^2))) < -⟪v x t,gradient (p · t) x⟫ := by
  obtain ⟨L,hL⟩ := periodic_compact_slab_bound hτ hv hper
  obtain ⟨h1,h2,h3⟩ := clock_properties
  obtain ⟨x,t,ht,hr,hm,hprev,hpen⟩ := select_record hT hv hper hu (fun s => 2*A s)
    (continuousOn_const.mul hA) (fun _ hi _ hj h => mul_le_mul_of_nonneg_left (ha hi hj h) (by norm_num))
    (C := 2*C) (fun s hs => mul_le_mul_of_nonneg_left (hc s hs) (by norm_num))
    _ h1 h2 h3 (max R L)
  have ht' : t ∈ Ico 0 T := ⟨ht.1.le,ht.2⟩
  have hl : τ < t := by
    by_contra! h
    exact hr.not_ge ((hL x t ⟨ht.1.le,h⟩).trans (le_max_right _ _))
  refine ⟨x,t,⟨hl,ht.2⟩,(le_max_left _ _).trans_lt hr,hm,hprev,?_⟩
  have htime := rising ht.1 (time_deriv hv ht x) (hd t ht) hpen
  obtain ⟨htr,hvis⟩ := spatial (slice hv ht') hm
  have hwork := congrArg (fun z => ⟪v x t,z⟫) (hNS x t ht')
  simp only [inner_add_right,inner_sub_right] at hwork
  linarith

open Real in
/-- At arbitrarily high records and arbitrarily late times, every
forward displacement has either a large pressure drop or a point
of large positive curvature. The direction is frozen at the record. -/
theorem all_radii {T : ℝ} (hT : 0 < T) {v : ℝ³ → ℝ → ℝ³} {p : ℝ³ → ℝ → ℝ}
    (hNS : ∀ x, ∀ t ∈ Ico 0 T, derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
      Δ (v · t) x - gradient (p · t) x)
    (hv : ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T))
    (hp : ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 T))
    (hper : ∀ t ∈ Ico 0 T, IsOnePeriodic (v · t))
    (hu : ∀ M : ℝ, ∃ x, ∃ t ∈ Ico 0 T, M < ‖v x t‖)
    (A B : ℝ → ℝ) (hA : ContinuousOn A (Ico 0 T)) (hB : ContinuousOn B (Ico 0 T))
    (ha : MonotoneOn A (Ico 0 T)) (hb : MonotoneOn B (Ico 0 T))
    (ha' : ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ A t)
    (hb' : ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ B t)
    {C D : ℝ} (hc : ∀ t ∈ Ico 0 T, A t ≤ C) (hd : ∀ t ∈ Ico 0 T, B t ≤ D)
    {τ : ℝ} (hτ : τ ∈ Ico 0 T) (R : ℝ) :
    ∃ x, ∃ t ∈ Ioo τ T, R < ‖v x t‖ ∧
      (∀ y, ‖v y t‖ ≤ ‖v x t‖) ∧ (∀ y, ∀ s ∈ Ico 0 t, ‖v y s‖ < ‖v x t‖) ∧
      let u := v x t
      let W := (1+‖u‖^2)*(1+log (1+‖u‖^2))
      let G := ∑ i : Fin 3, ‖fderiv ℝ (v · t) x (EuclideanSpace.basisFun (Fin 3) ℝ i)‖^2
      let q := fun z : ℝ => p (x+z • u) t
      ∀ r : ℝ, 0 < r → r * (deriv A t * W) < p x t - q r ∨
        ∃ s ∈ Ioo 0 r, 2 * (G + deriv B t * W) < r * deriv (deriv q) s := by
  obtain ⟨x,t,ht,hr,hm,hprev,hpwork⟩ := pressure_record hT hNS hv hper hu
    (fun s => A s + B s) (hA.add hB)
    (fun _ hi _ hj h => add_le_add (ha hi hj h) (hb hi hj h))
    (fun s hs => (ha' s hs).add (hb' s hs))
    (C := C+D) (fun s hs => add_le_add (hc s hs) (hd s hs)) hτ R
  have ht' : t ∈ Ioo 0 T := ⟨hτ.1.trans_lt ht.1,ht.2⟩
  rw [deriv_fun_add (ha' t ht') (hb' t ht')] at hpwork
  refine ⟨x,t,ht,hr,hm,hprev,?_⟩
  intro u W G q r hr'
  by_contra! h
  have hv' := drop (slice hp (t := t) ⟨ht'.1.le,ht'.2⟩) x u hr' h.1 h.2
  change G + (deriv A t + deriv B t) * W < -⟪u,gradient (p · t) x⟫ at hpwork
  linarith

open Real in
/-- At the specific forward displacement u/(1+‖u‖²), the normalized
pressure drop or positive directional curvature has to exceed any
prescribed multiplier, arbitrarily late and at arbitrarily high speeds.
The curvature here is taken along the unnormalized direction u. -/
theorem inverse_speed {T : ℝ} (hT : 0 < T) {v : ℝ³ → ℝ → ℝ³} {p : ℝ³ → ℝ → ℝ}
    (hNS : ∀ x, ∀ t ∈ Ico 0 T, derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
      Δ (v · t) x - gradient (p · t) x)
    (hv : ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T))
    (hp : ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 T))
    (hper : ∀ t ∈ Ico 0 T, IsOnePeriodic (v · t))
    (hu : ∀ M : ℝ, ∃ x, ∃ t ∈ Ico 0 T, M < ‖v x t‖)
    {τ : ℝ} (hτ : τ ∈ Ico 0 T) (R k : ℝ) (hk : 0 ≤ k) :
    ∃ x, ∃ t ∈ Ioo τ T, R < ‖v x t‖ ∧
      (∀ y, ‖v y t‖ ≤ ‖v x t‖) ∧ (∀ y, ∀ s ∈ Ico 0 t, ‖v y s‖ < ‖v x t‖) ∧
      let u := v x t
      let m := 1+‖u‖^2
      let q := fun z : ℝ => p (x+z • u) t
      k * (1+log m) < p x t - q m⁻¹ ∨
        ∃ s ∈ Ioo 0 m⁻¹, 2*k*m^2*(1+log m) < deriv (deriv q) s := by
  let A := fun t : ℝ => k*t
  have hc : ContinuousOn A (Ico 0 T) := by unfold A; fun_prop
  have hm : MonotoneOn A (Ico 0 T) := fun _ _ _ _ h => mul_le_mul_of_nonneg_left h hk
  have hder (s : ℝ) : HasDerivAt A k s := by
    simpa using (hasDerivAt_id' s).const_mul k
  have hd : ∀ s ∈ Ioo 0 T, DifferentiableAt ℝ A s := fun s _ => (hder s).differentiableAt
  have hb : ∀ s ∈ Ico 0 T, A s ≤ k*T := fun _ h => mul_le_mul_of_nonneg_left h.2.le hk
  obtain ⟨x,t,ht,hr,hmax,hearly,h⟩ := all_radii hT hNS hv hp hper hu A A hc hc hm hm
    hd hd hb hb hτ R
  refine ⟨x,t,ht,hr,hmax,hearly,?_⟩
  intro u m q
  have hm' : 0 < m := by unfold m; positivity
  let G := ∑ i : Fin 3, ‖fderiv ℝ (v · t) x (EuclideanSpace.basisFun (Fin 3) ℝ i)‖^2
  have hg : 0 ≤ G := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hs := h m⁻¹ (inv_pos.mpr hm')
  change m⁻¹ * (deriv A t * (m*(1+log m))) < p x t - q m⁻¹ ∨
    ∃ s ∈ Ioo 0 m⁻¹, 2*(G+deriv A t*(m*(1+log m))) < m⁻¹ * deriv (deriv q) s at hs
  rw [(hder t).deriv] at hs
  rcases hs with h|⟨s,hs,h⟩
  · left
    rwa [show m⁻¹ * (k * (m*(1+log m))) = k*(1+log m) by field_simp] at h
  · right
    refine ⟨s,hs,?_⟩
    rw [lt_inv_mul_iff₀ hm'] at h
    nlinarith [mul_nonneg hm'.le hg]

/-- A one-sided bound on the pressure drop at some distance on the
inverse speed scale. Only strict records above a threshold matter. -/
def H1 : Prop := ∀ u₀ : ℝ³ → ℝ³, InitialVelocityConditionPeriodic u₀ →
    ∀ T > (0 : ℝ), ∀ (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ),
      ((∀ x, ∀ t ∈ Ico 0 T, derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
          Δ (v · t) x - gradient (p · t) x) ∧
        (∀ x, ∀ t ∈ Ico 0 T, ∇⬝ (v · t) x = 0) ∧ (∀ x, v x 0 = u₀ x) ∧
        ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T) ∧ ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 T) ∧
        (∀ t ∈ Ico 0 T, IsOnePeriodic (v · t)) ∧ (∀ t ∈ Ico 0 T, IsOnePeriodic (p · t))) →
    ∃ (A : ℝ → ℝ) (C R : ℝ), ContinuousOn A (Ico 0 T) ∧ MonotoneOn A (Ico 0 T) ∧
      (∀ t ∈ Ioo 0 T, DifferentiableAt ℝ A t) ∧ (∀ t ∈ Ico 0 T, A t ≤ C) ∧
      ∀ x, ∀ t ∈ Ioo 0 T, R < ‖v x t‖ → (∀ y, ‖v y t‖ ≤ ‖v x t‖) →
        (∀ y, ∀ s ∈ Ico 0 t, ‖v y s‖ < ‖v x t‖) →
        let u := v x t
        let W := (1+‖u‖^2)*(1+Real.log (1+‖u‖^2))
        ∃ r : ℝ, 0 < r ∧ 1 ≤ r*(1+‖u‖^2) ∧ r*(1+‖u‖^2) ≤ 2 ∧
          p x t - p (x+r • u) t ≤ r * (deriv A t * W)

/-- A one-sided upper bound on positive pressure curvature along the
same forward ray. The allowance includes the full gradient dissipation.
The time budget and threshold may differ from those for the drop. -/
def H2 : Prop := ∀ u₀ : ℝ³ → ℝ³, InitialVelocityConditionPeriodic u₀ →
    ∀ T > (0 : ℝ), ∀ (v : ℝ³ → ℝ → ℝ³) (p : ℝ³ → ℝ → ℝ),
      ((∀ x, ∀ t ∈ Ico 0 T, derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
          Δ (v · t) x - gradient (p · t) x) ∧
        (∀ x, ∀ t ∈ Ico 0 T, ∇⬝ (v · t) x = 0) ∧ (∀ x, v x 0 = u₀ x) ∧
        ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T) ∧ ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 T) ∧
        (∀ t ∈ Ico 0 T, IsOnePeriodic (v · t)) ∧ (∀ t ∈ Ico 0 T, IsOnePeriodic (p · t))) →
    ∃ (A : ℝ → ℝ) (C R : ℝ), ContinuousOn A (Ico 0 T) ∧ MonotoneOn A (Ico 0 T) ∧
      (∀ t ∈ Ioo 0 T, DifferentiableAt ℝ A t) ∧ (∀ t ∈ Ico 0 T, A t ≤ C) ∧
      ∀ x, ∀ t ∈ Ioo 0 T, R < ‖v x t‖ → (∀ y, ‖v y t‖ ≤ ‖v x t‖) →
        (∀ y, ∀ s ∈ Ico 0 t, ‖v y s‖ < ‖v x t‖) →
        let u := v x t
        let W := (1+‖u‖^2)*(1+Real.log (1+‖u‖^2))
        let G := ∑ i : Fin 3, ‖fderiv ℝ (v · t) x (EuclideanSpace.basisFun (Fin 3) ℝ i)‖^2
        let q := fun z : ℝ => p (x+z • u) t
        ∀ r : ℝ, 0 < r → 1 ≤ r*(1+‖u‖^2) → r*(1+‖u‖^2) ≤ 2 →
          ∀ s ∈ Ioo 0 r, r * deriv (deriv q) s ≤ 2 * (G + deriv A t * W)

theorem main : H1 → H2 → OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R1.H2 := by
  intro h1 h2 u₀ h0 T hT v p h
  obtain ⟨A,C,R,hA,ha,ha',hc,hf⟩ := h1 u₀ h0 T hT v p h
  obtain ⟨B,D,S,hB,hb,hb',hd,hg⟩ := h2 u₀ h0 T hT v p h
  obtain ⟨he,_,_,hv,hp,hper,_⟩ := h
  by_contra! hu
  obtain ⟨x,t,ht,hr,hm,hprev,hfail⟩ := all_radii hT he hv hp hper hu A B hA hB ha hb ha' hb'
    hc hd (τ := 0) ⟨le_rfl,hT⟩ (max R S)
  obtain ⟨r,hr',hl,hu',hf'⟩ := hf x t ht ((le_max_left _ _).trans_lt hr) hm hprev
  obtain ⟨s,hs,hs'⟩ := (hfail r hr').resolve_left hf'.not_gt
  exact hs'.not_ge (hg x t ht ((le_max_right _ _).trans_lt hr) hm hprev r hr' hl hu' s hs)

theorem exact_reduction : (H1 ∧ H2) ↔ OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R1.H2 := by
  refine ⟨fun h => main h.1 h.2,?_⟩
  intro h
  constructor
  all_goals
    intro u₀ h0 T hT v p hsol
    obtain ⟨M,hM⟩ := h u₀ h0 T hT v p hsol
    refine ⟨fun _ => 0,0,M,continuousOn_const,monotoneOn_const,
      fun _ _ => differentiableAt_const _,fun _ _ => le_rfl,?_⟩
    intro x t ht hr
    exact False.elim (hr.not_ge (hM x t ⟨ht.1.le,ht.2⟩))

end OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R1_H2_R3
