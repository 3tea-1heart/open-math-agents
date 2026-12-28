import OMAReductions.R_mo_162776_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_162776_R1_H1_R1_H1_R1_H2

open OMA.S_mo_162776 Filter Topology Set MeasureTheory

private theorem transition_half_deriv :
    HasDerivAt Real.smoothTransition 2 (1 / 2) := by
  have hh : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have hvalue : expNegInvGlue (1 / 2) = Real.exp (-2) := by norm_num [expNegInvGlue]
  have he : HasDerivAt expNegInvGlue (4 * Real.exp (-2)) (1 / 2) := by
    have hp := expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 (1 / 2)
    simp only [Polynomial.eval_one, one_mul, Polynomial.derivative_one, sub_zero, mul_one,
      Polynomial.eval_pow, Polynomial.eval_X, hvalue] at hp
    norm_num at hp ⊢
    exact hp
  have he0 : HasDerivAt expNegInvGlue (4 * Real.exp (-2)) ((1 : ℝ) - 1 / 2) := by
    rw [hh]
    exact he
  have hs : HasDerivAt (fun x : ℝ => 1 - x) (-1) (1 / 2) := by
    simpa only [id_eq] using (hasDerivAt_id (1 / 2 : ℝ)).const_sub (1 : ℝ)
  have he' : HasDerivAt (fun x : ℝ => expNegInvGlue (1 - x))
      (-(4 * Real.exp (-2))) (1 / 2) := by
    simpa only [mul_neg, mul_one, Function.comp_def] using he0.comp (1 / 2) hs
  have hq := he.div (he.add he') (Real.smoothTransition.pos_denom (1 / 2)).ne'
  change HasDerivAt Real.smoothTransition _ _ at hq
  simp only [Pi.add_apply, hh, hvalue, add_neg_cancel, mul_zero, sub_zero] at hq
  convert hq using 1
  field_simp [ne_of_gt (Real.exp_pos (-2))]
  ring

private theorem transition_half_value : Real.smoothTransition (1 / 2) = 1 / 2 := by
  have hh : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  unfold Real.smoothTransition
  rw [hh]
  have hp := expNegInvGlue.pos_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
  field_simp
  ring

private theorem transition_eq_half {x : ℝ} :
    Real.smoothTransition x = 1 / 2 ↔ x = 1 / 2 := by
  refine ⟨fun h => ?_, fun h => h ▸ transition_half_value⟩
  by_contra! hn
  have h' : Real.smoothTransition x = Real.smoothTransition (1 / 2) :=
    h.trans transition_half_value.symm
  have hbad {l u : ℝ} (hl : l < u)
      (heq : Real.smoothTransition l = Real.smoothTransition u)
      (hmid : 1 / 2 ∈ Icc l u) : False := by
    have hconst (z : ℝ) (hz : z ∈ Icc l u) :
        Real.smoothTransition z = Real.smoothTransition l :=
      le_antisymm (heq ▸ Real.smoothTransition.monotone hz.2)
        (Real.smoothTransition.monotone hz.1)
    have hc : HasDerivWithinAt Real.smoothTransition 0 (Icc l u) (1 / 2) :=
      (hasDerivWithinAt_const (1 / 2) (Icc l u) (Real.smoothTransition l)).congr
        hconst (hconst _ hmid)
    have hu := (uniqueDiffOn_Icc hl) _ hmid
    have hh := (hc.derivWithin hu).symm.trans (transition_half_deriv.hasDerivWithinAt.derivWithin hu)
    norm_num at hh
  rcases lt_or_gt_of_ne hn with hlt | hgt
  · exact hbad hlt h' ⟨hlt.le, le_rfl⟩
  · exact hbad hgt h'.symm ⟨le_rfl, hgt.le⟩

private lemma abs_min_left_sub_le (c u v : ℝ) : |min c u - min c v| ≤ |u - v| := by
  rw [abs_le]
  constructor <;>
  · rcases le_total c u with h1 | h1 <;> rcases le_total c v with h2 | h2 <;>
    simp only [min_eq_left, min_eq_right, h1, h2] <;>
    linarith [le_abs_self (u - v), neg_le_abs (u - v)]

private lemma abs_min_right_sub_le (u v c : ℝ) : |min u c - min v c| ≤ |u - v| := by
  simpa only [min_comm] using abs_min_left_sub_le c u v

private theorem exists_lipschitz_bound_closedBall {d : ℕ} {w : Space d → Space d}
    (hw : ContDiff ℝ 1 w) (R : ℝ) :
    ∃ (L : NNReal) (M : ℝ), 1 ≤ M ∧
      LipschitzOnWith L w (Metric.closedBall (0 : Space d) R) ∧
      ∀ x ∈ Metric.closedBall (0 : Space d) R, ‖w x‖ ≤ M := by
  have hcomp : IsCompact (Metric.closedBall (0 : Space d) R) := isCompact_closedBall 0 R
  have hDw : Continuous (fun x => ‖fderiv ℝ w x‖) := (hw.continuous_fderiv (by simp)).norm
  obtain ⟨C1, hC1⟩ := hcomp.exists_bound_of_continuousOn hDw.continuousOn
  obtain ⟨C2, hC2⟩ := hcomp.exists_bound_of_continuousOn hw.continuous.continuousOn
  let L : NNReal := ⟨max C1 0, le_max_right _ _⟩
  let M : ℝ := max C2 1
  refine ⟨L, M, le_max_right _ _, ?_, fun x hx => ?_⟩
  · refine Convex.lipschitzOnWith_of_nnnorm_fderiv_le
      (fun x _ => hw.differentiable (by simp) x)
      (fun x hx => ?_) (convex_closedBall (0 : Space d) R)
    have h1 := hC1 x hx
    rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
    exact_mod_cast h1.trans (le_max_left _ _)
  · exact (hC2 x hx).trans (le_max_left _ _)

private theorem continuousOn_Ici_of_flow {d : ℕ} {w : Space d → Space d} {γ : ℝ → Space d}
    (hγ : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt γ (w (γ t)) (Ici 0) t) :
    ContinuousOn γ (Ici 0) :=
  fun t ht => (hγ t ht).continuousWithinAt

private theorem hasDerivWithinAt_Ici_of_flow {d : ℕ} {w : Space d → Space d} {γ : ℝ → Space d}
    (hγ : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt γ (w (γ t)) (Ici 0) t)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt γ (w (γ t)) (Ici t) t :=
  (hγ t ht).mono (Ici_subset_Ici.mpr ht)

private theorem flow_add {d : ℕ} {w : Space d → Space d} {U : Set (Space d)}
    {L : NNReal} {Φ : Space d → ℝ → Space d}
    (hLip : LipschitzOnWith L w (closure U))
    (hΦcl : ∀ x ∈ closure U, Φ x 0 = x ∧
      ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (Φ x) (w (Φ x t)) (Ici 0) t ∧ Φ x t ∈ closure U)
    {x : Space d} (hx : x ∈ closure U) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    Φ x (t + s) = Φ (Φ x t) s := by
  have hxt : Φ x t ∈ closure U := ((hΦcl x hx).2 t ht).2
  let f : ℝ → Space d := fun u => Φ x (t + u)
  let g : ℝ → Space d := fun u => Φ (Φ x t) u
  have hf_cont : ContinuousOn f (Icc 0 s) := by
    have h1 : ContinuousOn (Φ x) (Ici 0) :=
      continuousOn_Ici_of_flow (fun u hu => ((hΦcl x hx).2 u hu).1)
    exact h1.comp (continuous_const.add continuous_id).continuousOn
      (fun u hu => by show 0 ≤ t + u; linarith [hu.1])
  have hg_cont : ContinuousOn g (Icc 0 s) :=
    (continuousOn_Ici_of_flow (fun u hu => ((hΦcl _ hxt).2 u hu).1)).mono (fun u hu => hu.1)
  have hf_deriv : ∀ u ∈ Ico 0 s, HasDerivWithinAt f (w (f u)) (Ici u) u := by
    intro u hu
    have htu : 0 ≤ t + u := by linarith [hu.1]
    have h1 : HasDerivWithinAt (Φ x) (w (Φ x (t + u))) (Ici (t + u)) (t + u) :=
      hasDerivWithinAt_Ici_of_flow (fun τ hτ => ((hΦcl x hx).2 τ hτ).1) htu
    have h2 : HasDerivWithinAt (fun τ : ℝ => t + τ) 1 (Ici u) u :=
      ((hasDerivAt_id u).const_add t).hasDerivWithinAt
    have hmaps : MapsTo (fun τ : ℝ => t + τ) (Ici u) (Ici (t + u)) := by
      intro τ hτ; show t + u ≤ t + τ; linarith [mem_Ici.mp hτ]
    simpa only [f, Function.comp_def, one_smul] using h1.scomp u h2 hmaps
  have hg_deriv : ∀ u ∈ Ico 0 s, HasDerivWithinAt g (w (g u)) (Ici u) u :=
    fun u hu => hasDerivWithinAt_Ici_of_flow (fun τ hτ => ((hΦcl _ hxt).2 τ hτ).1) hu.1
  have heq := ODE_solution_unique_of_mem_Icc_right (v := fun _ => w) (s := fun _ => closure U)
    (fun _ _ => hLip) hf_cont hf_deriv
    (fun u hu => ((hΦcl x hx).2 (t + u) (mem_Ici.mpr (by linarith [ht, hu.1]))).2)
    hg_cont hg_deriv (fun u hu => ((hΦcl _ hxt).2 u hu.1).2)
    (by simp only [f, g, add_zero, (hΦcl _ hxt).1])
  exact heq ⟨hs, le_rfl⟩

private theorem flow_dist_le {d : ℕ} {w : Space d → Space d} {U : Set (Space d)}
    {L : NNReal} {Φ : Space d → ℝ → Space d}
    (hLip : LipschitzOnWith L w (closure U))
    (hΦcl : ∀ x ∈ closure U, Φ x 0 = x ∧
      ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (Φ x) (w (Φ x t)) (Ici 0) t ∧ Φ x t ∈ closure U)
    {x y : Space d} (hx : x ∈ closure U) (hy : y ∈ closure U) {t : ℝ} (ht : 0 ≤ t) :
    dist (Φ x t) (Φ y t) ≤ dist x y * Real.exp ((L : ℝ) * t) := by
  have h1 := dist_le_of_trajectories_ODE_of_mem (v := fun _ => w) (s := fun _ => closure U)
    (a := 0) (b := t) (K := L) (δ := dist x y)
    (fun _ _ => hLip)
    ((continuousOn_Ici_of_flow (fun u hu => ((hΦcl x hx).2 u hu).1)).mono (fun u hu => hu.1))
    (fun u hu => hasDerivWithinAt_Ici_of_flow (fun τ hτ => ((hΦcl x hx).2 τ hτ).1) hu.1)
    (fun u hu => ((hΦcl x hx).2 u hu.1).2)
    ((continuousOn_Ici_of_flow (fun u hu => ((hΦcl y hy).2 u hu).1)).mono (fun u hu => hu.1))
    (fun u hu => hasDerivWithinAt_Ici_of_flow (fun τ hτ => ((hΦcl y hy).2 τ hτ).1) hu.1)
    (fun u hu => ((hΦcl y hy).2 u hu.1).2)
    (by rw [(hΦcl x hx).1, (hΦcl y hy).1])
    t ⟨ht, le_rfl⟩
  simpa only [sub_zero] using h1

private theorem flow_speed_le {d : ℕ} {w : Space d → Space d} {U : Set (Space d)}
    {M : ℝ} {Φ : Space d → ℝ → Space d}
    (hM : ∀ x ∈ closure U, ‖w x‖ ≤ M)
    (hΦcl : ∀ x ∈ closure U, Φ x 0 = x ∧
      ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (Φ x) (w (Φ x t)) (Ici 0) t ∧ Φ x t ∈ closure U)
    {x : Space d} (hx : x ∈ closure U) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    ‖Φ x t - Φ x s‖ ≤ M * (t - s) := by
  have h := (convex_Icc s t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := Φ x) (f' := fun u => w (Φ x u)) (C := M)
    (fun u hu => ((hΦcl x hx).2 u (hs.trans hu.1)).1.mono (fun τ hτ => hs.trans hτ.1))
    (fun u hu => hM _ ((hΦcl x hx).2 u (hs.trans hu.1)).2)
    ⟨le_rfl, hst⟩ ⟨hst, le_rfl⟩
  simpa only [Real.norm_of_nonneg (sub_nonneg.mpr hst)] using h

private theorem flow_taylor_le {d : ℕ} {w : Space d → Space d} {U : Set (Space d)}
    {L : NNReal} {M : ℝ} {Φ : Space d → ℝ → Space d}
    (hLip : LipschitzOnWith L w (closure U))
    (hM : ∀ x ∈ closure U, ‖w x‖ ≤ M)
    (hΦcl : ∀ x ∈ closure U, Φ x 0 = x ∧
      ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (Φ x) (w (Φ x t)) (Ici 0) t ∧ Φ x t ∈ closure U)
    {x : Space d} (hx : x ∈ closure U) {h : ℝ} (hh : 0 ≤ h) :
    ‖Φ x h - x - h • w x‖ ≤ (L : ℝ) * M * h ^ 2 := by
  let α : ℝ → Space d := fun s => Φ x s - x - s • w x
  have hα0 : α 0 = 0 := by simp [α, (hΦcl x hx).1]
  have hα_deriv : ∀ s ∈ Icc 0 h, HasDerivWithinAt α (w (Φ x s) - w x) (Icc 0 h) s := by
    intro s hs
    have h1 : HasDerivWithinAt (Φ x) (w (Φ x s)) (Icc 0 h) s :=
      ((hΦcl x hx).2 s hs.1).1.mono (fun τ hτ => hτ.1)
    have h2 : HasDerivWithinAt (fun _ : ℝ => x) 0 (Icc 0 h) s := hasDerivWithinAt_const s _ x
    have h3 : HasDerivWithinAt (fun τ : ℝ => τ • w x) (w x) (Icc 0 h) s := by
      simpa only [one_smul, id_eq] using ((hasDerivAt_id s).smul_const (w x)).hasDerivWithinAt
    have h4 : HasDerivWithinAt (fun τ : ℝ => Φ x τ - x - τ • w x) (w (Φ x s) - 0 - w x) (Icc 0 h) s :=
      (h1.sub h2).sub h3
    simpa only [α, sub_zero] using h4
  have hα_bound : ∀ s ∈ Icc 0 h, ‖w (Φ x s) - w x‖ ≤ (L : ℝ) * M * h := by
    intro s hs
    have h1 : dist (w (Φ x s)) (w x) ≤ (L : ℝ) * dist (Φ x s) x :=
      hLip.dist_le_mul (Φ x s) ((hΦcl x hx).2 s hs.1).2 x hx
    rw [dist_eq_norm, dist_eq_norm] at h1
    have h2 : ‖Φ x s - x‖ ≤ M * s := by
      have := flow_speed_le hM hΦcl hx le_rfl hs.1
      rwa [(hΦcl x hx).1, sub_zero] at this
    have h3 : M * s ≤ M * h :=
      mul_le_mul_of_nonneg_left hs.2 (le_trans (norm_nonneg (w x)) (hM x hx))
    calc ‖w (Φ x s) - w x‖ ≤ (L : ℝ) * ‖Φ x s - x‖ := h1
      _ ≤ (L : ℝ) * (M * s) := mul_le_mul_of_nonneg_left h2 L.coe_nonneg
      _ ≤ (L : ℝ) * (M * h) := mul_le_mul_of_nonneg_left h3 L.coe_nonneg
      _ = (L : ℝ) * M * h := by ring
  have hmvt := (convex_Icc 0 h).norm_image_sub_le_of_norm_hasDerivWithin_le
    hα_deriv hα_bound ⟨le_rfl, hh⟩ ⟨hh, le_rfl⟩
  rw [hα0, sub_zero, sub_zero, Real.norm_of_nonneg hh] at hmvt
  calc ‖Φ x h - x - h • w x‖ ≤ (L : ℝ) * M * h * h := hmvt
    _ = (L : ℝ) * M * h ^ 2 := by ring

-- Step 1: Compact positively invariant core A ⊆ U with separation radius η > 0.
private theorem exists_invariant_core {d : ℕ} {w : Space d → Space d}
    {a b T : ℝ} {U : Set (Space d)} {Φ : Space d → ℝ → Space d} {L : NNReal} {M : ℝ}
    (ha : 0 ≤ a) (hT : 0 < T) (hMpos : 0 < M)
    (hUo : IsOpen U) (haU : Metric.closedBall (0 : Space d) a ⊆ U) (hUb : U ⊆ Metric.ball (0 : Space d) b)
    (hLip : LipschitzOnWith L w (closure U)) (hM : ∀ x ∈ closure U, ‖w x‖ ≤ M)
    (hΦcl : ∀ x ∈ closure U, Φ x 0 = x ∧
      ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (Φ x) (w (Φ x t)) (Ici 0) t ∧ Φ x t ∈ closure U)
    (hΦU : ∀ x ∈ U, ∀ t ∈ Ici (0 : ℝ), Φ x t ∈ U)
    (hcont : closure ((fun x => Φ x T) '' closure U) ⊆ U) :
    ∃ (A : Set (Space d)) (η : ℝ), 0 < η ∧ A.Nonempty ∧
      Metric.closedBall (0 : Space d) a ⊆ A ∧ A ⊆ U ∧
      ((fun x => Φ x T) '' closure U) ⊆ A ∧
      (∀ y ∈ A, ∀ s ∈ Ici (0 : ℝ), Φ y s ∈ A) ∧
      (∀ x, x ∉ U → 2 * η ≤ Metric.infDist x A) := by
  have hclU_sub : closure U ⊆ Metric.closedBall (0 : Space d) b :=
    closure_minimal (hUb.trans Metric.ball_subset_closedBall) Metric.isClosed_closedBall
  have hclU_compact : IsCompact (closure U) :=
    (isCompact_closedBall (0 : Space d) b).of_isClosed_subset isClosed_closure hclU_sub
  have hΦ_cont : ContinuousOn (fun p : Space d × ℝ => Φ p.1 p.2) (closure U ×ˢ Icc 0 T) := by
    rw [Metric.continuousOn_iff]
    intro ⟨x0, t0⟩ ⟨hx0, ht0⟩ ε hε
    let K : ℝ := Real.exp ((L : ℝ) * T)
    have hKpos : 0 < K := Real.exp_pos _
    refine ⟨min (ε / (2 * K)) (ε / (2 * M)), lt_min (by positivity) (by positivity), ?_⟩
    intro ⟨x, t⟩ ⟨hx, ht⟩ hdist
    have hx_dist : dist x x0 < ε / (2 * K) :=
      lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hdist (min_le_left _ _))
    have ht_dist : dist t t0 < ε / (2 * M) :=
      lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hdist (min_le_right _ _))
    have h1 : dist (Φ x t) (Φ x0 t) ≤ dist x x0 * K := by
      have := flow_dist_le hLip hΦcl hx hx0 ht.1
      have hexp : Real.exp ((L : ℝ) * t) ≤ K :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 L.coe_nonneg)
      exact this.trans (mul_le_mul_of_nonneg_left hexp dist_nonneg)
    have h2 : dist (Φ x0 t) (Φ x0 t0) ≤ M * dist t t0 := by
      rw [dist_eq_norm, Real.dist_eq]
      rcases le_total t0 t with hle | hle
      · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
        exact flow_speed_le hM hΦcl hx0 ht0.1 hle
      · rw [norm_sub_rev, abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
        exact flow_speed_le hM hΦcl hx0 ht.1 hle
    calc dist (Φ x t) (Φ x0 t0)
        ≤ dist (Φ x t) (Φ x0 t) + dist (Φ x0 t) (Φ x0 t0) := dist_triangle _ _ _
      _ ≤ dist x x0 * K + M * dist t t0 := add_le_add h1 h2
      _ < (ε / (2 * K)) * K + M * (ε / (2 * M)) := by gcongr
      _ = ε := by field_simp; ring
  let A1 : Set (Space d) := (fun p : Space d × ℝ => Φ p.1 p.2) '' (Metric.closedBall 0 a ×ˢ Icc 0 T)
  let A2 : Set (Space d) := closure ((fun x => Φ x T) '' closure U)
  let A : Set (Space d) := A1 ∪ A2
  have ha_sub_clU : Metric.closedBall (0 : Space d) a ⊆ closure U := haU.trans subset_closure
  have hA1_compact : IsCompact A1 :=
    ((isCompact_closedBall (0 : Space d) a).prod isCompact_Icc).image_of_continuousOn
      (hΦ_cont.mono (prod_mono ha_sub_clU Subset.rfl))
  have hA2_sub_clU : A2 ⊆ closure U :=
    closure_minimal (by rintro _ ⟨x, hx, rfl⟩; exact ((hΦcl x hx).2 T hT.le).2) isClosed_closure
  have hA2_compact : IsCompact A2 := hclU_compact.of_isClosed_subset isClosed_closure hA2_sub_clU
  have hA_compact : IsCompact A := hA1_compact.union hA2_compact
  have hA_sub_U : A ⊆ U := by
    rintro y (⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩ | hy)
    · exact hΦU x (haU hx) t ht.1
    · exact hcont hy
  have ha_sub_A : Metric.closedBall (0 : Space d) a ⊆ A := fun x hx =>
    Or.inl ⟨⟨x, 0⟩, ⟨hx, le_rfl, hT.le⟩, (hΦcl x (ha_sub_clU hx)).1⟩
  have hA_nonempty : A.Nonempty := ⟨0, ha_sub_A (Metric.mem_closedBall_self ha)⟩
  have hA_inv : ∀ y ∈ A, ∀ s ∈ Ici (0 : ℝ), Φ y s ∈ A := by
    intro y hy s hs
    rcases hy with ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩ | hy
    · rw [← flow_add hLip hΦcl (ha_sub_clU hx) ht.1 hs]
      by_cases hts : t + s ≤ T
      · left; exact ⟨⟨x, t + s⟩, ⟨hx, by linarith [ht.1, mem_Ici.mp hs], hts⟩, rfl⟩
      · right
        have hts' : T < t + s := not_le.mp hts
        have hsub : 0 ≤ t + s - T := by linarith
        have hrew : t + s = (t + s - T) + T := by ring
        rw [hrew, flow_add hLip hΦcl (ha_sub_clU hx) hsub hT.le]
        exact subset_closure ⟨Φ x (t + s - T), ((hΦcl x (ha_sub_clU hx)).2 _ hsub).2, rfl⟩
    · right
      have hcont_s : ContinuousOn (fun z => Φ z s) (closure U) := by
        rw [Metric.continuousOn_iff]
        intro z0 hz0 ε hε
        let Ks : ℝ := Real.exp ((L : ℝ) * s)
        have hKs : 0 < Ks := Real.exp_pos _
        refine ⟨ε / Ks, by positivity, fun z hz hdz => ?_⟩
        calc dist (Φ z s) (Φ z0 s) ≤ dist z z0 * Ks := flow_dist_le hLip hΦcl hz hz0 hs
          _ < (ε / Ks) * Ks := by gcongr
          _ = ε := by field_simp
      have hsub1 : (fun z => Φ z s) '' A2 ⊆ closure ((fun z => Φ z s) '' ((fun x => Φ x T) '' closure U)) :=
        (hcont_s.mono hA2_sub_clU).image_closure
      have hsub2 : (fun z => Φ z s) '' ((fun x => Φ x T) '' closure U) ⊆ (fun x => Φ x T) '' closure U := by
        rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        dsimp only
        rw [← flow_add hLip hΦcl hx hT.le hs, add_comm T s, flow_add hLip hΦcl hx hs hT.le]
        exact ⟨Φ x s, ((hΦcl x hx).2 s hs).2, rfl⟩
      exact closure_mono hsub2 (hsub1 ⟨y, hy, rfl⟩)
  obtain ⟨r_sep, hr_sep_pos, hr_sep⟩ := hA_compact.exists_thickening_subset_open hUo hA_sub_U
  let η : ℝ := r_sep / 3
  have hη_pos : 0 < η := by positivity
  refine ⟨A, η, hη_pos, hA_nonempty, ha_sub_A, hA_sub_U,
    fun y hy => Or.inr (subset_closure hy), hA_inv, fun x hx => ?_⟩
  by_contra! hlt
  have hlt' : Metric.infDist x A < r_sep := by linarith [show r_sep = 3 * η by ring]
  exact hx (hr_sep ((Metric.mem_thickening_iff_infDist_lt hA_nonempty).mpr hlt'))

-- Step 2: Globally Lipschitz Lyapunov function Fext with strict flow-decrease estimate.
private theorem exists_lipschitz_lyapunov {d : ℕ} {w : Space d → Space d}
    {T : ℝ} {U A : Set (Space d)} {Φ : Space d → ℝ → Space d} {L : NNReal} {M η : ℝ}
    (hT : 0 < T) (hMpos : 0 < M) (hη_pos : 0 < η)
    (hA_nonempty : A.Nonempty) (hA_sub_U : A ⊆ U)
    (hΦT_A : ((fun x => Φ x T) '' closure U) ⊆ A)
    (hA_inv : ∀ y ∈ A, ∀ s ∈ Ici (0 : ℝ), Φ y s ∈ A)
    (h_notU_dist : ∀ x, x ∉ U → 2 * η ≤ Metric.infDist x A)
    (hLip : LipschitzOnWith L w (closure U)) (hM : ∀ x ∈ closure U, ‖w x‖ ≤ M)
    (hΦcl : ∀ x ∈ closure U, Φ x 0 = x ∧
      ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (Φ x) (w (Φ x t)) (Ici 0) t ∧ Φ x t ∈ closure U)
    (hΦU : ∀ x ∈ U, ∀ t ∈ Ici (0 : ℝ), Φ x t ∈ U) :
    ∃ (Fext : Space d → ℝ) (Kext c0 m : ℝ),
      0 < Kext ∧ 0 < c0 ∧ 0 < m ∧
      Continuous Fext ∧
      (∀ x y, |Fext x - Fext y| ≤ Kext * dist x y) ∧
      (∀ x ∈ A, Fext x = 0) ∧
      (∀ x, η ≤ Metric.infDist x A → Fext x = c0) ∧
      (∀ x z h, z ∈ U → 0 < h → h < T →
        Fext z < 3 * c0 / 4 → Fext (Φ z h) < 7 * c0 / 8 →
        c0 / 4 ≤ Fext x → dist z x ≤ min (2 * η) (c0 / (4 * Kext)) / 2 →
        Fext (Φ z h) - Fext z ≤ -h * (m - M * h / η)) := by
  let g : Space d → ℝ := fun x => min 1 (Metric.infDist x A / η)
  have hg_nonneg : ∀ x, 0 ≤ g x := fun x =>
    le_min zero_le_one (div_nonneg Metric.infDist_nonneg hη_pos.le)
  have hg_zero : ∀ x ∈ A, g x = 0 := fun x hx => by
    simp only [g, Metric.infDist_zero_of_mem hx, zero_div]
    exact min_eq_right zero_le_one
  have hg_cont : Continuous g :=
    continuous_const.min ((Metric.continuous_infDist_pt A).div_const η)
  have hg_lip : ∀ x y, |g x - g y| ≤ (1 / η) * dist x y := by
    intro x y
    have h1 : |Metric.infDist x A - Metric.infDist y A| ≤ dist x y := by
      rw [abs_le]
      have hxy := Metric.infDist_le_infDist_add_dist (x := x) (y := y) (s := A)
      have hyx := Metric.infDist_le_infDist_add_dist (x := y) (y := x) (s := A)
      rw [dist_comm] at hyx
      exact ⟨by linarith, by linarith⟩
    have h2 : |g x - g y| ≤ |Metric.infDist x A / η - Metric.infDist y A / η| :=
      abs_min_left_sub_le 1 (Metric.infDist x A / η) (Metric.infDist y A / η)
    calc |g x - g y| ≤ |Metric.infDist x A / η - Metric.infDist y A / η| := h2
      _ = |Metric.infDist x A - Metric.infDist y A| / η := by
          rw [← sub_div, abs_div, abs_of_pos hη_pos]
      _ ≤ dist x y / η := div_le_div_of_nonneg_right h1 hη_pos.le
      _ = (1 / η) * dist x y := by ring
  let F : Space d → ℝ := fun x => ∫ s in (0 : ℝ)..T, g (Φ x s)
  have hgΦ_cont : ∀ x ∈ closure U, ∀ R ≥ 0, ContinuousOn (fun s => g (Φ x s)) (Icc 0 R) := by
    intro x hx R _
    exact hg_cont.comp_continuousOn
      ((continuousOn_Ici_of_flow (fun t ht => ((hΦcl x hx).2 t ht).1)).mono (fun t ht => ht.1))
  have hF_nonneg : ∀ x ∈ closure U, 0 ≤ F x := fun x _ =>
    intervalIntegral.integral_nonneg hT.le (fun s _ => hg_nonneg _)
  have hF_zero : ∀ x ∈ A, F x = 0 := by
    intro x hx
    have hcongr : ∫ s in (0 : ℝ)..T, g (Φ x s) = ∫ _ in (0 : ℝ)..T, (0 : ℝ) :=
      intervalIntegral.integral_congr (fun s hs => by
        rw [uIcc_of_le hT.le] at hs; exact hg_zero _ (hA_inv x hx s hs.1))
    simp only [F, hcongr, intervalIntegral.integral_zero]
  let KF : ℝ := (T * Real.exp ((L : ℝ) * T)) / η
  have hKF_pos : 0 < KF := by positivity
  have hF_lip : ∀ x ∈ closure U, ∀ y ∈ closure U, |F x - F y| ≤ KF * dist x y := by
    intro x hx y hy
    have hix : IntervalIntegrable (fun s => g (Φ x s)) volume 0 T :=
      (hgΦ_cont x hx T hT.le).intervalIntegrable_of_Icc hT.le
    have hiy : IntervalIntegrable (fun s => g (Φ y s)) volume 0 T :=
      (hgΦ_cont y hy T hT.le).intervalIntegrable_of_Icc hT.le
    simp only [F]
    rw [← intervalIntegral.integral_sub hix hiy]
    have hpt : ∀ s ∈ Ioc (0 : ℝ) T, ‖g (Φ x s) - g (Φ y s)‖ ≤ (Real.exp ((L : ℝ) * T) / η) * dist x y := by
      intro s hs
      rw [Real.norm_eq_abs]
      have h1 := hg_lip (Φ x s) (Φ y s)
      have h2 := flow_dist_le hLip hΦcl hx hy hs.1.le
      have h3 : Real.exp ((L : ℝ) * s) ≤ Real.exp ((L : ℝ) * T) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 L.coe_nonneg)
      calc |g (Φ x s) - g (Φ y s)| ≤ (1 / η) * dist (Φ x s) (Φ y s) := h1
        _ ≤ (1 / η) * (dist x y * Real.exp ((L : ℝ) * s)) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ ≤ (1 / η) * (dist x y * Real.exp ((L : ℝ) * T)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 dist_nonneg) (by positivity)
        _ = (Real.exp ((L : ℝ) * T) / η) * dist x y := by ring
    have hbound := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := T)
      (C := (Real.exp ((L : ℝ) * T) / η) * dist x y) (fun s hs => by
        rw [uIoc_of_le hT.le] at hs; exact hpt s hs)
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos hT] at hbound
    calc |∫ s in (0 : ℝ)..T, (g (Φ x s) - g (Φ y s))|
        ≤ (Real.exp ((L : ℝ) * T) / η) * dist x y * T := hbound
      _ = KF * dist x y := by simp only [KF]; ring
  let t1 : ℝ := min T (η / (2 * M))
  have ht1_pos : 0 < t1 := lt_min hT (by positivity)
  have ht1_le_T : t1 ≤ T := min_le_left _ _
  let c0 : ℝ := t1 / 2
  have hc0_pos : 0 < c0 := by positivity
  have hF_ge_c0 : ∀ x ∈ closure U, η ≤ Metric.infDist x A → c0 ≤ F x := by
    intro x hx hd_ge
    have hix : IntervalIntegrable (fun s => g (Φ x s)) volume 0 T :=
      (hgΦ_cont x hx T hT.le).intervalIntegrable_of_Icc hT.le
    have hix1 : IntervalIntegrable (fun s => g (Φ x s)) volume 0 t1 :=
      hix.mono_set (uIcc_subset_uIcc_left (uIcc_of_le hT.le ▸ ⟨ht1_pos.le, ht1_le_T⟩))
    have hix2 : IntervalIntegrable (fun s => g (Φ x s)) volume t1 T :=
      hix.mono_set (uIcc_subset_uIcc_right (uIcc_of_le hT.le ▸ ⟨ht1_pos.le, ht1_le_T⟩))
    have hsplit : F x = (∫ s in (0 : ℝ)..t1, g (Φ x s)) + ∫ s in t1..T, g (Φ x s) :=
      (intervalIntegral.integral_add_adjacent_intervals hix1 hix2).symm
    have hpart2 : 0 ≤ ∫ s in t1..T, g (Φ x s) :=
      intervalIntegral.integral_nonneg ht1_le_T (fun s _ => hg_nonneg _)
    have hpart1 : c0 ≤ ∫ s in (0 : ℝ)..t1, g (Φ x s) := by
      have hge : ∀ s ∈ Icc (0 : ℝ) t1, (1 / 2 : ℝ) ≤ g (Φ x s) := by
        intro s hs
        have hmove : dist (Φ x s) x ≤ η / 2 := by
          rw [dist_eq_norm]
          have hsp := flow_speed_le hM hΦcl hx le_rfl hs.1
          rw [(hΦcl x hx).1, sub_zero] at hsp
          have hs_le : s ≤ η / (2 * M) := hs.2.trans (min_le_right _ _)
          calc ‖Φ x s - x‖ ≤ M * s := hsp
            _ ≤ M * (η / (2 * M)) := mul_le_mul_of_nonneg_left hs_le hMpos.le
            _ = η / 2 := by field_simp
        have hinf : η / 2 ≤ Metric.infDist (Φ x s) A := by
          have htri := Metric.infDist_le_infDist_add_dist (x := x) (y := Φ x s) (s := A)
          rw [dist_comm] at htri
          linarith
        exact le_min (by norm_num) (by rw [le_div_iff₀ hη_pos]; linarith)
      have := intervalIntegral.integral_mono_on ht1_pos.le intervalIntegrable_const hix1 hge
      simpa only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, c0,
        show t1 * (1 / 2 : ℝ) = t1 / 2 by ring] using this
    linarith
  classical
  let Fext : Space d → ℝ := fun x => if x ∈ U then min (F x) c0 else c0
  let Kext : ℝ := max KF (c0 / η)
  have hKext_pos : 0 < Kext := lt_of_lt_of_le hKF_pos (le_max_left _ _)
  have hFext_eq_c0 : ∀ x, η ≤ Metric.infDist x A → Fext x = c0 := by
    intro x hd_ge
    simp only [Fext]
    split_ifs with hxU
    · exact min_eq_right (hF_ge_c0 x (subset_closure hxU) hd_ge)
    · rfl
  have hFext_nonneg : ∀ x, 0 ≤ Fext x := fun x => by
    simp only [Fext]; split_ifs with hxU
    · exact le_min (hF_nonneg x (subset_closure hxU)) hc0_pos.le
    · exact hc0_pos.le
  have hFext_le_c0 : ∀ x, Fext x ≤ c0 := fun x => by
    simp only [Fext]; split_ifs
    · exact min_le_right _ _
    · exact le_rfl
  have hFext_zero : ∀ x ∈ A, Fext x = 0 := fun x hx => by
    simp only [Fext, if_pos (hA_sub_U hx), hF_zero x hx]
    exact min_eq_left hc0_pos.le
  have hFext_lip : ∀ x y, |Fext x - Fext y| ≤ Kext * dist x y := by
    intro x y
    by_cases hxU : x ∈ U <;> by_cases hyU : y ∈ U
    · simp only [Fext, if_pos hxU, if_pos hyU]
      calc |min (F x) c0 - min (F y) c0|
          ≤ |F x - F y| := abs_min_right_sub_le (F x) (F y) c0
        _ ≤ KF * dist x y := hF_lip x (subset_closure hxU) y (subset_closure hyU)
        _ ≤ Kext * dist x y := mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg
    · by_cases hxd : η ≤ Metric.infDist x A
      · rw [hFext_eq_c0 x hxd, show Fext y = c0 by simp [Fext, hyU], sub_self, abs_zero]
        exact mul_nonneg hKext_pos.le dist_nonneg
      · have hxd' : Metric.infDist x A < η := not_le.mp hxd
        have hyd : 2 * η ≤ Metric.infDist y A := h_notU_dist y hyU
        have hxy : η ≤ dist x y := by
          have := Metric.infDist_le_infDist_add_dist (x := y) (y := x) (s := A)
          rw [dist_comm] at this; linarith
        have habs : |Fext x - Fext y| ≤ c0 := by
          rw [show Fext y = c0 by simp [Fext, hyU], abs_of_nonpos (sub_nonpos.mpr (hFext_le_c0 x)), neg_sub]
          linarith [hFext_nonneg x]
        calc |Fext x - Fext y| ≤ c0 := habs
          _ = (c0 / η) * η := by field_simp
          _ ≤ Kext * dist x y := mul_le_mul (le_max_right _ _) hxy hη_pos.le hKext_pos.le
    · rw [abs_sub_comm, dist_comm]
      by_cases hyd : η ≤ Metric.infDist y A
      · rw [hFext_eq_c0 y hyd, show Fext x = c0 by simp [Fext, hxU], sub_self, abs_zero]
        exact mul_nonneg hKext_pos.le dist_nonneg
      · have hyd' : Metric.infDist y A < η := not_le.mp hyd
        have hxd : 2 * η ≤ Metric.infDist x A := h_notU_dist x hxU
        have hxy : η ≤ dist y x := by
          have := Metric.infDist_le_infDist_add_dist (x := x) (y := y) (s := A)
          rw [dist_comm] at this; linarith
        have habs : |Fext y - Fext x| ≤ c0 := by
          rw [show Fext x = c0 by simp [Fext, hxU], abs_of_nonpos (sub_nonpos.mpr (hFext_le_c0 y)), neg_sub]
          linarith [hFext_nonneg y]
        calc |Fext y - Fext x| ≤ c0 := habs
          _ = (c0 / η) * η := by field_simp
          _ ≤ Kext * dist y x := mul_le_mul (le_max_right _ _) hxy hη_pos.le hKext_pos.le
    · simp only [Fext, if_neg hxU, if_neg hyU, sub_self, abs_zero]
      exact mul_nonneg hKext_pos.le dist_nonneg
  have hFext_cont : Continuous Fext := by
    refine (LipschitzWith.of_dist_le_mul (K := ⟨Kext, hKext_pos.le⟩) (fun x y => ?_)).continuous
    rw [Real.dist_eq]; exact hFext_lip x y
  let r0 : ℝ := min (2 * η) (c0 / (4 * Kext))
  have hr0_pos : 0 < r0 := lt_min (by positivity) (by positivity)
  let m : ℝ := min 1 (r0 / (2 * η))
  have hm_pos : 0 < m := lt_min one_pos (by positivity)
  refine ⟨Fext, Kext, c0, m, hKext_pos, hc0_pos, hm_pos, hFext_cont, hFext_lip,
    hFext_zero, hFext_eq_c0, ?_⟩
  intro x z h hzU hh_pos hh_lt_T hz_Fext_lt hΦz_Fext_lt hx_ge hzx
  have hz_cl : z ∈ closure U := subset_closure hzU
  have hΦz_U : Φ z h ∈ U := hΦU z hzU h hh_pos.le
  have hz_eq : Fext z = F z := by
    simp only [Fext, if_pos hzU] at hz_Fext_lt ⊢
    exact min_eq_left (by by_contra! hge; rw [min_eq_right hge.le] at hz_Fext_lt; linarith)
  have hΦz_eq : Fext (Φ z h) = F (Φ z h) := by
    simp only [Fext, if_pos hΦz_U] at hΦz_Fext_lt ⊢
    exact min_eq_left (by by_contra! hge; rw [min_eq_right hge.le] at hΦz_Fext_lt; linarith)
  rw [hΦz_eq, hz_eq]
  have hshift : F (Φ z h) = ∫ u in h..(T + h), g (Φ z u) := by
    simp only [F]
    have hcong : ∫ s in (0 : ℝ)..T, g (Φ (Φ z h) s) = ∫ s in (0 : ℝ)..T, g (Φ z (h + s)) :=
      intervalIntegral.integral_congr (fun s hs => by
        rw [uIcc_of_le hT.le] at hs; rw [flow_add hLip hΦcl hz_cl hh_pos.le hs.1])
    rw [hcong]
    have := intervalIntegral.integral_comp_add_left (fun u => g (Φ z u)) h (a := 0) (b := T)
    simpa only [add_zero, add_comm h T] using this
  have hcont_Th : ContinuousOn (fun u => g (Φ z u)) (Icc 0 (T + h)) :=
    hgΦ_cont z hz_cl (T + h) (by linarith)
  have hi0h : IntervalIntegrable (fun u => g (Φ z u)) volume 0 h :=
    (hcont_Th.mono (Icc_subset_Icc le_rfl (by linarith))).intervalIntegrable_of_Icc hh_pos.le
  have hihT : IntervalIntegrable (fun u => g (Φ z u)) volume h T :=
    (hcont_Th.mono (Icc_subset_Icc hh_pos.le (by linarith))).intervalIntegrable_of_Icc hh_lt_T.le
  have hiTTh : IntervalIntegrable (fun u => g (Φ z u)) volume T (T + h) :=
    (hcont_Th.mono (Icc_subset_Icc hT.le le_rfl)).intervalIntegrable_of_Icc (by linarith)
  have hF1 : F (Φ z h) = (∫ u in h..T, g (Φ z u)) + ∫ u in T..(T + h), g (Φ z u) := by
    rw [hshift, intervalIntegral.integral_add_adjacent_intervals hihT hiTTh]
  have hF2 : F z = (∫ u in (0 : ℝ)..h, g (Φ z u)) + ∫ u in h..T, g (Φ z u) := by
    simp only [F]
    rw [intervalIntegral.integral_add_adjacent_intervals hi0h hihT]
  have htail_zero : ∫ u in T..(T + h), g (Φ z u) = 0 := by
    have hleT : T ≤ T + h := by linarith
    have hcongr : ∫ u in T..(T + h), g (Φ z u) = ∫ _ in T..(T + h), (0 : ℝ) :=
      intervalIntegral.integral_congr (fun u hu => by
        rw [uIcc_of_le hleT] at hu
        have huT : 0 ≤ u - T := by linarith [hu.1]
        have hrew : u = (u - T) + T := by ring
        have hmemA : Φ z u ∈ A := by
          rw [hrew, flow_add hLip hΦcl hz_cl huT hT.le]
          exact hΦT_A ⟨Φ z (u - T), ((hΦcl z hz_cl).2 (u - T) huT).2, rfl⟩
        exact hg_zero _ hmemA)
    rw [hcongr, intervalIntegral.integral_zero]
  have hxr0 : r0 ≤ Metric.infDist x A := by
    have hle : Fext x ≤ Kext * Metric.infDist x A := by
      have hdiv : Fext x / Kext ≤ Metric.infDist x A := by
        rw [Metric.le_infDist hA_nonempty]
        intro a0 ha0
        rw [div_le_iff₀ hKext_pos]
        have := hFext_lip x a0
        rw [hFext_zero a0 ha0, sub_zero, abs_of_nonneg (hFext_nonneg x)] at this
        linarith
      rwa [div_le_iff₀ hKext_pos, mul_comm] at hdiv
    have : c0 / (4 * Kext) ≤ Metric.infDist x A := by
      rw [div_le_iff₀ (by positivity)]; linarith
    exact (min_le_right _ _).trans this
  have hgz_ge_m : m ≤ g z := by
    have hzr0 : r0 / 2 ≤ Metric.infDist z A := by
      have := Metric.infDist_le_infDist_add_dist (x := x) (y := z) (s := A)
      rw [dist_comm] at this
      linarith
    exact min_le_min le_rfl (by rw [div_le_div_iff₀ (by positivity) hη_pos]; nlinarith)
  have hhead_ge : h * (m - M * h / η) ≤ ∫ u in (0 : ℝ)..h, g (Φ z u) := by
    have hpt : ∀ u ∈ Icc (0 : ℝ) h, m - M * h / η ≤ g (Φ z u) := by
      intro u hu
      have hlip := hg_lip z (Φ z u)
      have hsp : dist z (Φ z u) ≤ M * h := by
        rw [dist_comm, dist_eq_norm]
        have := flow_speed_le hM hΦcl hz_cl le_rfl hu.1
        rw [(hΦcl z hz_cl).1, sub_zero] at this
        exact this.trans (mul_le_mul_of_nonneg_left hu.2 hMpos.le)
      have h1 : g z - g (Φ z u) ≤ (1 / η) * (M * h) :=
        (le_abs_self _).trans (hlip.trans (mul_le_mul_of_nonneg_left hsp (by positivity)))
      linarith [show (1 / η) * (M * h) = M * h / η by ring]
    have := intervalIntegral.integral_mono_on hh_pos.le intervalIntegrable_const hi0h hpt
    simpa only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] using this
  linarith

-- Step 3: Mollify Fext to a C^1 function Fδ with strictly negative derivative on {Fδ = c0 / 2}.
private theorem exists_mollified_lyapunov {d : ℕ} {w : Space d → Space d}
    {a b T : ℝ} {U A : Set (Space d)} {Φ : Space d → ℝ → Space d}
    {L : NNReal} {M η Kext c0 m : ℝ} {Fext : Space d → ℝ}
    (hT : 0 < T) (hMpos : 0 < M) (hη_pos : 0 < η)
    (hKext_pos : 0 < Kext) (hc0_pos : 0 < c0) (hm_pos : 0 < m)
    (ha_sub_A : Metric.closedBall (0 : Space d) a ⊆ A)
    (hUb : U ⊆ Metric.ball (0 : Space d) b)
    (h_notU_dist : ∀ x, x ∉ U → 2 * η ≤ Metric.infDist x A)
    (hLip : LipschitzOnWith L w (closure U)) (hM : ∀ x ∈ closure U, ‖w x‖ ≤ M)
    (hΦcl : ∀ x ∈ closure U, Φ x 0 = x ∧
      ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (Φ x) (w (Φ x t)) (Ici 0) t ∧ Φ x t ∈ closure U)
    (hFext_cont : Continuous Fext)
    (hFext_lip : ∀ x y, |Fext x - Fext y| ≤ Kext * dist x y)
    (hFext_zero : ∀ x ∈ A, Fext x = 0)
    (hFext_eq_c0 : ∀ x, η ≤ Metric.infDist x A → Fext x = c0)
    (hFext_dec : ∀ x z h, z ∈ U → 0 < h → h < T →
      Fext z < 3 * c0 / 4 → Fext (Φ z h) < 7 * c0 / 8 →
      c0 / 4 ≤ Fext x → dist z x ≤ min (2 * η) (c0 / (4 * Kext)) / 2 →
      Fext (Φ z h) - Fext z ≤ -h * (m - M * h / η)) :
    ∃ Fδ : Space d → ℝ, ContDiff ℝ 1 Fδ ∧
      (∀ x, ‖x‖ ≤ a → Fδ x ≤ c0 / 8) ∧
      (∀ x, b ≤ ‖x‖ → Fδ x = c0) ∧
      (∀ x, Fδ x = c0 / 2 → fderiv ℝ Fδ x (w x) < 0) := by
  have h_dist_inU : ∀ x, Metric.infDist x A < 2 * η → x ∈ U := fun x hlt => by
    by_contra hx; linarith [h_notU_dist x hx]
  let r0 : ℝ := min (2 * η) (c0 / (4 * Kext))
  have hr0_pos : 0 < r0 := lt_min (by positivity) (by positivity)
  let δ : ℝ := min (min (η / 2) (r0 / 2)) (min (c0 / (16 * Kext)) (m / (4 * Kext * ((L : ℝ) + 1))))
  have hδ_pos : 0 < δ :=
    lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity))
  have hδ_η : δ ≤ η / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hδ_r0 : δ ≤ r0 / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ_c0 : δ ≤ c0 / (16 * Kext) := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_m : δ ≤ m / (4 * Kext * ((L : ℝ) + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  let φ : ContDiffBump (0 : Space d) := ⟨δ / 2, δ, by positivity, by linarith⟩
  let ρ : Space d → ℝ := φ.normed volume
  let Fδ : Space d → ℝ := convolution ρ Fext (ContinuousLinearMap.lsmul ℝ ℝ) volume
  have hFδ_contDiff : ContDiff ℝ 1 Fδ := by
    have h1 : ContDiff ℝ (1 : ℕ∞) Fδ :=
      (φ.hasCompactSupport_normed).contDiff_convolution_left (L := ContinuousLinearMap.lsmul ℝ ℝ)
        (φ.contDiff_normed) hFext_cont.locallyIntegrable
    exact h1
  have hρ_int : ∫ y, ρ y ∂volume = 1 := φ.integral_normed
  have hρ_nonneg : ∀ y, 0 ≤ ρ y := φ.nonneg_normed
  have hρ_zero : ∀ y, δ ≤ ‖y‖ → ρ y = 0 := fun y hy => by
    have hnot : y ∉ Metric.ball (0 : Space d) φ.rOut := by
      simp only [Metric.mem_ball, dist_zero_right, φ, not_lt]; exact hy
    exact Function.notMem_support.mp (fun h => hnot (φ.support_normed_eq (μ := volume) ▸ h))
  have hint_at : ∀ p : Space d, Integrable (fun y => ρ y * Fext (p - y)) volume := fun p => by
    have hcs : HasCompactSupport (fun y => ρ y * Fext (p - y)) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space d) δ)
        (fun y hy => by
          rw [Metric.mem_closedBall, dist_zero_right]
          by_contra! hgt; exact hy (by simp [hρ_zero y hgt.le]))
    exact (φ.continuous_normed.mul (hFext_cont.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport hcs
  have hFδ_eq_int : ∀ p : Space d, Fδ p = ∫ y, ρ y * Fext (p - y) ∂volume := fun p => by
    simp only [Fδ, convolution, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  have hFδ_close : ∀ x, |Fδ x - Fext x| ≤ Kext * δ := by
    intro x
    have hdiff : Fδ x - Fext x = ∫ y, ρ y * (Fext (x - y) - Fext x) ∂volume := by
      have h2 : ∫ y, ρ y * Fext x ∂volume = Fext x := by rw [integral_mul_const, hρ_int, one_mul]
      calc Fδ x - Fext x
          = (∫ y, ρ y * Fext (x - y) ∂volume) - ∫ y, ρ y * Fext x ∂volume := by rw [hFδ_eq_int x, h2]
        _ = ∫ y, (ρ y * Fext (x - y) - ρ y * Fext x) ∂volume :=
            (integral_sub (hint_at x) (φ.integrable_normed.mul_const _)).symm
        _ = ∫ y, ρ y * (Fext (x - y) - Fext x) ∂volume :=
            integral_congr_ae (ae_of_all _ fun y => by ring)
    rw [hdiff]
    have hle : ‖∫ y, ρ y * (Fext (x - y) - Fext x) ∂volume‖ ≤ ∫ y, ρ y * (Kext * δ) ∂volume := by
      refine norm_integral_le_of_norm_le (φ.integrable_normed.mul_const _) (ae_of_all _ fun y => ?_)
      by_cases hy : ‖y‖ < δ
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ_nonneg y)]
        have hlip := hFext_lip (x - y) x
        rw [dist_eq_norm, sub_sub_cancel_left, norm_neg] at hlip
        exact mul_le_mul_of_nonneg_left (hlip.trans (mul_le_mul_of_nonneg_left hy.le hKext_pos.le))
          (hρ_nonneg y)
      · rw [hρ_zero y (not_lt.mp hy), zero_mul, norm_zero, zero_mul]
    rw [Real.norm_eq_abs, integral_mul_const, hρ_int, one_mul] at hle
    exact hle
  have hKextδ_lt : Kext * δ ≤ c0 / 16 := by
    have := mul_le_mul_of_nonneg_left hδ_c0 hKext_pos.le
    have hrew : Kext * (c0 / (16 * Kext)) = c0 / 16 := by field_simp
    linarith
  refine ⟨Fδ, hFδ_contDiff, ?_, ?_, ?_⟩
  · intro x hx
    have hxA : x ∈ A := ha_sub_A (by simpa [Metric.mem_closedBall, dist_zero_right] using hx)
    have hcl := hFδ_close x
    rw [hFext_zero x hxA, sub_zero] at hcl
    linarith [(le_abs_self _).trans hcl]
  · intro x hx
    have hxnotU : x ∉ U := fun hxU => by
      have := Metric.mem_ball.mp (hUb hxU)
      rw [dist_zero_right] at this; linarith
    have hball : ∀ y ∈ Metric.ball x φ.rOut, Fext y = c0 := fun y hy => by
      have hdist : dist y x < δ := by simpa only [Metric.mem_ball, φ] using hy
      have hinf : η ≤ Metric.infDist y A := by
        have h1 := h_notU_dist x hxnotU
        have h2 := Metric.infDist_le_infDist_add_dist (x := x) (y := y) (s := A)
        rw [dist_comm] at h2; linarith
      exact hFext_eq_c0 y hinf
    have h1 := φ.normed_convolution_eq_right (μ := volume) (g := Fext) (x₀ := x)
      (fun y hy => by rw [hball y hy, hball x (Metric.mem_ball_self hδ_pos)])
    rw [hball x (Metric.mem_ball_self hδ_pos)] at h1
    exact h1
  · intro x hxval
    have hclx := hFδ_close x
    rw [hxval] at hclx
    have hFext_lo : 3 * c0 / 8 < Fext x := by linarith [(le_abs_self _).trans hclx]
    have hFext_hi : Fext x < 5 * c0 / 8 := by linarith [(neg_le_abs _).trans hclx]
    have hx_inf_lt : Metric.infDist x A < η := by
      by_contra! hge; linarith [hFext_eq_c0 x hge]
    have hxU : x ∈ U := h_dist_inU x (by linarith)
    have hx_cl : x ∈ closure U := subset_closure hxU
    have hderiv_comp : HasDerivWithinAt (fun h => Fδ (Φ x h)) (fderiv ℝ Fδ x (w x)) (Ici 0) 0 := by
      have h1 : HasFDerivAt Fδ (fderiv ℝ Fδ x) (Φ x 0) := by
        rw [(hΦcl x hx_cl).1]
        exact (hFδ_contDiff.differentiable (by simp) x).hasFDerivAt
      have h2 : HasDerivWithinAt (Φ x) (w x) (Ici 0) 0 := by
        have := ((hΦcl x hx_cl).2 0 (mem_Ici.mpr le_rfl)).1
        rwa [(hΦcl x hx_cl).1] at this
      exact h1.comp_hasDerivWithinAt 0 h2
    have htendsto : Tendsto (fun h : ℝ => h⁻¹ * (Fδ (Φ x h) - Fδ x)) (𝓝[>] 0) (𝓝 (fderiv ℝ Fδ x (w x))) := by
      have h1 := hasDerivWithinAt_iff_tendsto_slope.mp hderiv_comp
      have hset : Ici (0 : ℝ) \ {0} = Ioi 0 := by ext t; simp [lt_iff_le_and_ne, ne_comm]
      rw [hset] at h1
      refine h1.congr (fun h => ?_)
      simp only [slope_def_field, sub_zero, (hΦcl x hx_cl).1, div_eq_inv_mul]
    let h0 : ℝ := min T (c0 / (8 * Kext * M))
    have hh0_pos : 0 < h0 := lt_min hT (by positivity)
    have hupper : ∀ h ∈ Ioo (0 : ℝ) h0,
        h⁻¹ * (Fδ (Φ x h) - Fδ x) ≤ Kext * ((L : ℝ) * δ + 2 * (L : ℝ) * M * h) - (m - M * h / η) := by
      intro h hh
      have hh_pos : 0 < h := hh.1
      have hh_lt_T : h < T := lt_of_lt_of_le hh.2 (min_le_left _ _)
      have hh_lt_c0 : Kext * M * h < c0 / 8 := by
        have hlt : h < c0 / (8 * Kext * M) := lt_of_lt_of_le hh.2 (min_le_right _ _)
        have := mul_lt_mul_of_pos_left hlt (show 0 < Kext * M by positivity)
        have hrew : Kext * M * (c0 / (8 * Kext * M)) = c0 / 8 := by field_simp
        linarith
      have hdiff_int : Fδ (Φ x h) - Fδ x = ∫ y, ρ y * (Fext (Φ x h - y) - Fext (x - y)) ∂volume := by
        rw [hFδ_eq_int (Φ x h), hFδ_eq_int x, ← integral_sub (hint_at (Φ x h)) (hint_at x)]
        exact integral_congr_ae (ae_of_all _ fun y => by ring)
      have hbound_y : ∀ y, ρ y * (Fext (Φ x h - y) - Fext (x - y)) ≤
          ρ y * (h * (Kext * ((L : ℝ) * δ + 2 * (L : ℝ) * M * h) - (m - M * h / η))) := by
        intro y
        by_cases hy : ‖y‖ < δ
        · refine mul_le_mul_of_nonneg_left ?_ (hρ_nonneg y)
          let z : Space d := x - y
          have hz_dist_x : dist z x < δ := by
            rw [dist_eq_norm, show z - x = -y by simp [z], norm_neg]; exact hy
          have hzU : z ∈ U := h_dist_inU z (by
            have := Metric.infDist_le_infDist_add_dist (x := z) (y := x) (s := A); linarith)
          have hz_cl : z ∈ closure U := subset_closure hzU
          have hz_Fext_lt : Fext z < 3 * c0 / 4 := by
            have := (le_abs_self _).trans ((hFext_lip z x).trans (mul_le_mul_of_nonneg_left hz_dist_x.le hKext_pos.le))
            linarith
          have hΦz_Fext_lt : Fext (Φ z h) < 7 * c0 / 8 := by
            have hsp : dist (Φ z h) z ≤ M * h := by
              rw [dist_eq_norm]
              have := flow_speed_le hM hΦcl hz_cl le_rfl hh_pos.le
              rwa [(hΦcl z hz_cl).1, sub_zero] at this
            have := (le_abs_self _).trans ((hFext_lip (Φ z h) z).trans (mul_le_mul_of_nonneg_left hsp hKext_pos.le))
            linarith
          have hcomm : Fext (Φ x h - y) - Fext (Φ z h) ≤
              Kext * (h * (L : ℝ) * δ + 2 * (L : ℝ) * M * h ^ 2) := by
            have h1 : Fext (Φ x h - y) - Fext (Φ z h) ≤ Kext * ‖(Φ x h - y) - Φ z h‖ := by
              have := hFext_lip (Φ x h - y) (Φ z h); rw [dist_eq_norm] at this
              exact (le_abs_self _).trans this
            have hvec : (Φ x h - y) - Φ z h =
                (Φ x h - x - h • w x) - (Φ z h - z - h • w z) + h • (w x - w z) := by
              simp only [z, smul_sub]; abel
            have ht1 := flow_taylor_le hLip hM hΦcl hx_cl hh_pos.le
            have ht2 := flow_taylor_le hLip hM hΦcl hz_cl hh_pos.le
            have hwxz : ‖w x - w z‖ ≤ (L : ℝ) * δ := by
              have := hLip.dist_le_mul x hx_cl z hz_cl
              rw [dist_eq_norm, dist_eq_norm] at this
              have hxz : ‖x - z‖ < δ := by simpa only [z, sub_sub_cancel] using hy
              exact this.trans (mul_le_mul_of_nonneg_left hxz.le L.coe_nonneg)
            have hnorm : ‖(Φ x h - y) - Φ z h‖ ≤ h * (L : ℝ) * δ + 2 * (L : ℝ) * M * h ^ 2 := by
              rw [hvec]
              calc ‖(Φ x h - x - h • w x) - (Φ z h - z - h • w z) + h • (w x - w z)‖
                  ≤ ‖(Φ x h - x - h • w x) - (Φ z h - z - h • w z)‖ + ‖h • (w x - w z)‖ := norm_add_le _ _
                _ ≤ (‖Φ x h - x - h • w x‖ + ‖Φ z h - z - h • w z‖) + h * ‖w x - w z‖ := by
                    gcongr
                    · exact norm_sub_le _ _
                    · rw [norm_smul, Real.norm_of_nonneg hh_pos.le]
                _ ≤ ((L : ℝ) * M * h ^ 2 + (L : ℝ) * M * h ^ 2) + h * ((L : ℝ) * δ) := by gcongr
                _ = h * (L : ℝ) * δ + 2 * (L : ℝ) * M * h ^ 2 := by ring
            exact h1.trans (mul_le_mul_of_nonneg_left hnorm hKext_pos.le)
          have hdec := hFext_dec x z h hzU hh_pos hh_lt_T hz_Fext_lt hΦz_Fext_lt (by linarith)
            (hz_dist_x.le.trans hδ_r0)
          calc Fext (Φ x h - y) - Fext (x - y)
              = (Fext (Φ x h - y) - Fext (Φ z h)) + (Fext (Φ z h) - Fext z) := by simp only [z]; ring
            _ ≤ Kext * (h * (L : ℝ) * δ + 2 * (L : ℝ) * M * h ^ 2) + (-h * (m - M * h / η)) :=
                add_le_add hcomm hdec
            _ = h * (Kext * ((L : ℝ) * δ + 2 * (L : ℝ) * M * h) - (m - M * h / η)) := by ring
        · rw [hρ_zero y (not_lt.mp hy), zero_mul, zero_mul]
      have hint_diff : Integrable (fun y => ρ y * (Fext (Φ x h - y) - Fext (x - y))) volume :=
        ((hint_at (Φ x h)).sub (hint_at x)).congr (ae_of_all _ fun y => by simp only [Pi.sub_apply]; ring)
      have hle_int := integral_mono hint_diff (φ.integrable_normed.mul_const _) hbound_y
      rw [← hdiff_int, integral_mul_const, hρ_int, one_mul] at hle_int
      have hmul := mul_le_mul_of_nonneg_left hle_int (inv_nonneg.mpr hh_pos.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hh_pos.ne', one_mul] at hmul
    have htendsto_rhs : Tendsto (fun h : ℝ => Kext * ((L : ℝ) * δ + 2 * (L : ℝ) * M * h) - (m - M * h / η))
        (𝓝[>] 0) (𝓝 (Kext * ((L : ℝ) * δ) - m)) := by
      have hcont_rhs : Continuous (fun h : ℝ => Kext * ((L : ℝ) * δ + 2 * (L : ℝ) * M * h) - (m - M * h / η)) :=
        (continuous_const.mul (continuous_const.add (continuous_const.mul continuous_id))).sub
          (continuous_const.sub ((continuous_const.mul continuous_id).div_const η))
      have h0_val : Kext * ((L : ℝ) * δ + 2 * (L : ℝ) * M * 0) - (m - M * 0 / η) = Kext * ((L : ℝ) * δ) - m := by
        ring
      rw [← h0_val]
      exact hcont_rhs.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ h in 𝓝[>] (0 : ℝ),
        h⁻¹ * (Fδ (Φ x h) - Fδ x) ≤ Kext * ((L : ℝ) * δ + 2 * (L : ℝ) * M * h) - (m - M * h / η) := by
      filter_upwards [Ioo_mem_nhdsGT hh0_pos] with h hh
      exact hupper h hh
    have hlim : fderiv ℝ Fδ x (w x) ≤ Kext * ((L : ℝ) * δ) - m :=
      le_of_tendsto_of_tendsto htendsto htendsto_rhs hev
    have hKextLδ : Kext * ((L : ℝ) * δ) ≤ m / 4 := by
      have hLle : (L : ℝ) ≤ (L : ℝ) + 1 := by linarith
      have h1 : Kext * ((L : ℝ) * δ) ≤ Kext * (((L : ℝ) + 1) * (m / (4 * Kext * ((L : ℝ) + 1)))) := by
        gcongr
      have hrew : Kext * (((L : ℝ) + 1) * (m / (4 * Kext * ((L : ℝ) + 1)))) = m / 4 := by
        have hL1 : (L : ℝ) + 1 ≠ 0 := by positivity
        field_simp
      linarith
    linarith

theorem conley_wilson :
    ∀ (d : ℕ), 0 < d → ∀ (w : Space d → Space d), ContDiff ℝ 1 w →
      ∀ (a b T : ℝ) (U : Set (Space d)) (Φ : Space d → ℝ → Space d),
        0 ≤ a → a + 1 ≤ b → 0 < T →
        IsOpen U → Metric.closedBall (0 : Space d) a ⊆ U → U ⊆ Metric.ball (0 : Space d) b →
        (∀ x ∈ closure U, Φ x 0 = x ∧
          ∀ t ∈ Set.Ici (0 : ℝ),
            HasDerivWithinAt (Φ x) (w (Φ x t)) (Set.Ici 0) t ∧ Φ x t ∈ closure U) →
        (∀ x ∈ U, ∀ t ∈ Set.Ici (0 : ℝ), Φ x t ∈ U) →
        closure ((fun x => Φ x T) '' closure U) ⊆ U →
        ∃ f : Space d → ℝ, ContDiff ℝ 1 f ∧
          (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧
          (∀ x, ‖x‖ ≤ a → f x = 0) ∧
          (∀ x, b ≤ ‖x‖ → f x = 1) ∧
          (∀ x, f x = 1 / 2 → fderiv ℝ f x (w x) < 0) := by
  intro d _ w hw a b T U Φ ha _ hT hUo haU hUb hΦcl hΦU hcont
  have hclU_sub : closure U ⊆ Metric.closedBall (0 : Space d) b :=
    closure_minimal (hUb.trans Metric.ball_subset_closedBall) Metric.isClosed_closedBall
  obtain ⟨L, M, hM1, hLipB, hMB⟩ := exists_lipschitz_bound_closedBall hw b
  have hLip : LipschitzOnWith L w (closure U) := hLipB.mono hclU_sub
  have hM : ∀ x ∈ closure U, ‖w x‖ ≤ M := fun x hx => hMB x (hclU_sub hx)
  have hMpos : 0 < M := by linarith
  obtain ⟨A, η, hη_pos, hA_nonempty, ha_sub_A, hA_sub_U, hΦT_A, hA_inv, h_notU_dist⟩ :=
    exists_invariant_core ha hT hMpos hUo haU hUb hLip hM hΦcl hΦU hcont
  obtain ⟨Fext, Kext, c0, m, hKext_pos, hc0_pos, hm_pos, hFext_cont, hFext_lip,
      hFext_zero, hFext_eq_c0, hFext_dec⟩ :=
    exists_lipschitz_lyapunov hT hMpos hη_pos hA_nonempty hA_sub_U hΦT_A hA_inv
      h_notU_dist hLip hM hΦcl hΦU
  obtain ⟨Fδ, hFδ_contDiff, hFδ_inner, hFδ_outer, hFδ_deriv⟩ :=
    exists_mollified_lyapunov hT hMpos hη_pos hKext_pos hc0_pos hm_pos
      ha_sub_A hUb h_notU_dist hLip hM hΦcl hFext_cont hFext_lip hFext_zero hFext_eq_c0 hFext_dec
  let s : Space d → ℝ := fun x => (Fδ x - c0 / 8) / (3 * c0 / 4)
  let f : Space d → ℝ := fun x => Real.smoothTransition (s x)
  have hs_contDiff : ContDiff ℝ 1 s :=
    (hFδ_contDiff.sub contDiff_const).div_const (3 * c0 / 4)
  refine ⟨f, Real.smoothTransition.contDiff.comp hs_contDiff, ?_, ?_, ?_, ?_⟩
  · intro x
    exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  · intro x hx
    apply Real.smoothTransition.zero_of_nonpos
    show (Fδ x - c0 / 8) / (3 * c0 / 4) ≤ 0
    exact div_nonpos_of_nonpos_of_nonneg (by linarith [hFδ_inner x hx]) (by positivity)
  · intro x hx
    apply Real.smoothTransition.one_of_one_le
    show 1 ≤ (Fδ x - c0 / 8) / (3 * c0 / 4)
    rw [hFδ_outer x hx, le_div_iff₀ (by positivity)]
    linarith
  · intro x hfx
    have hsx : s x = 1 / 2 := transition_eq_half.mp hfx
    have hFδx : Fδ x = c0 / 2 := by
      have h3 : (Fδ x - c0 / 8) / (3 * c0 / 4) = 1 / 2 := hsx
      rw [div_eq_iff (show (3 * c0 / 4 : ℝ) ≠ 0 by positivity)] at h3
      linarith
    have hFδ_at : HasFDerivAt Fδ (fderiv ℝ Fδ x) x :=
      (hFδ_contDiff.differentiable (by simp) x).hasFDerivAt
    have hs_at : HasFDerivAt s ((3 * c0 / 4)⁻¹ • fderiv ℝ Fδ x) x := by
      have h1 : HasFDerivAt (fun y => Fδ y - c0 / 8) (fderiv ℝ Fδ x) x :=
        hFδ_at.sub_const (c0 / 8)
      simpa only [s, div_eq_inv_mul] using h1.const_mul (3 * c0 / 4)⁻¹
    have ht_at : HasDerivAt Real.smoothTransition 2 (s x) := hsx ▸ transition_half_deriv
    have hf_at : HasFDerivAt f ((2 : ℝ) • ((3 * c0 / 4)⁻¹ • fderiv ℝ Fδ x)) x :=
      ht_at.comp_hasFDerivAt x hs_at
    rw [hf_at.fderiv]
    simp only [smul_apply, smul_eq_mul]
    have hneg := hFδ_deriv x hFδx
    have hpos_coeff : 0 < 2 * (3 * c0 / 4)⁻¹ := by positivity
    nlinarith

end OMA.P_mo_162776_R1_H1_R1_H1_R1_H2

theorem OMA.solution : OMA.R_mo_162776_R1_H1_R1_H1_R1.H2 :=
  OMA.P_mo_162776_R1_H1_R1_H1_R1_H2.conley_wilson
