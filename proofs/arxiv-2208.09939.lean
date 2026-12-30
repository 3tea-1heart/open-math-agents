import OMAStatements.S_arxiv_2208_09939
open OMA.S_arxiv_2208_09939
open Set Function Filter Metric
open scoped ContDiff Topology NNReal

noncomputable section
namespace Cylindrical

/-!
A counterexample in dimension four.

* A compact saturated ball retracts onto its middle level by uniformly converging
  steps along the metric gradient. Thus that level must be contractible.
* In three dimensions we construct nested solid tori. No compact set between the
  first torus and a later one can be contractible, even after identifying points
  deep inside. We use logarithms and a two by two matrix to detect the linking.
* In four dimensions we shrink the intersection of the tori at height zero to
  a point. A rapidly converging series gives a smooth function on the quotient
  with precisely one critical point in the open set under consideration.
* The middle level of any proposed ball would give a forbidden quotient.

The final transfer to Euclidean coordinates is in isolated_wild_level.
-/

variable {n : ℕ} {U H : Set (Coordinates n)} {f : Coordinates n → ℝ}
  {p : Coordinates n} {X : Coordinates n → Coordinates n}

def flatMap (A : Matrix (Fin n) (Fin n) ℝ) :
    Coordinates n →L[ℝ] Coordinates n →L[ℝ] ℝ :=
  ∑ i, ∑ j, A i j • (EuclideanSpace.proj i).smulRight (EuclideanSpace.proj j)

lemma flatMap_apply (A : Matrix (Fin n) (Fin n) ℝ) (u v : Coordinates n) :
    flatMap A u v = ∑ i, ∑ j, u i * A i j * v j := by
  simp only [flatMap, sum_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, EuclideanSpace.coe_proj, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma flatMap_pos {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    {v : Coordinates n} (hv : v ≠ 0) : 0 < flatMap A v v := by
  have h : (fun i => v i) ≠ 0 := by
    intro he
    exact hv (PiLp.ext fun i => congrFun he i)
  rw [flatMap_apply]
  simpa only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Finset.mul_sum,
    mul_assoc] using hA.dotProduct_mulVec_pos h

lemma flatMap_inv {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    (flatMap A).IsInvertible := by
  have hi : Injective (flatMap A).toLinearMap := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    by_contra hne
    have h := flatMap_pos hA hne
    change flatMap A v = 0 at hv
    simp [hv] at h
  have hd : Module.finrank ℝ (Coordinates n) =
      Module.finrank ℝ (Coordinates n →L[ℝ] ℝ) :=
    (InnerProductSpace.toDual ℝ (Coordinates n)).toLinearEquiv.finrank_eq
  exact ⟨(LinearEquiv.ofInjectiveOfFinrankEq _ hi hd).toContinuousLinearEquiv, rfl⟩

lemma regular_gradient (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (hi : ∀ x ∈ U, x ≠ p → fderiv ℝ f x ≠ 0) (hg : IsMetricGradient U f X) :
    ContDiffOn ℝ ∞ X U ∧ (∀ x ∈ U, 0 ≤ fderiv ℝ f x (X x)) ∧
      ∀ x ∈ U, x ≠ p → 0 < fderiv ℝ f x (X x) := by
  obtain ⟨A, hA, hpos, he⟩ := hg
  have hm : ContDiffOn ℝ ∞ (fun x => flatMap (A x)) U := by
    apply contDiffOn_clm_apply.mpr
    intro u
    apply contDiffOn_clm_apply.mpr
    intro v
    simp only [flatMap_apply]
    exact ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
      (contDiffOn_const.mul (hA i j)).mul contDiffOn_const
  have heq (x) (hx : x ∈ U) : fderiv ℝ f x = flatMap (A x) (X x) := by
    apply ContinuousLinearMap.ext
    intro v
    rw [flatMap_apply, he x hx]
  refine ⟨?_, ?_, ?_⟩
  · have hinv : ContDiffOn ℝ ∞ (fun x => (flatMap (A x)).inverse) U := by
      intro x hx
      exact ((flatMap_inv (hpos x hx)).contDiffAt_map_inverse.comp x
        (hm.contDiffAt (hU.mem_nhds hx))).contDiffWithinAt
    exact (hinv.clm_apply ((contDiffOn_infty_iff_fderiv_of_isOpen hU).mp hf).2).congr
      fun x hx => ((flatMap_inv (hpos x hx)).inverse_apply_eq.mpr (heq x hx)).symm
  · intro x hx
    rw [heq x hx]
    by_cases h : X x = 0
    · simp [h]
    exact (flatMap_pos (hpos x hx) h).le
  · intro x hx hne
    rw [heq x hx]
    apply flatMap_pos (hpos x hx)
    intro h
    apply hi x hx hne
    rw [heq x hx, h, map_zero]

section LocalFlow
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {S V : Set E} {Y : E → E}

lemma extend_field (hV : IsOpen V) (hs : IsCompact S) (hsv : S ⊆ V)
    (hY : ContDiffOn ℝ ∞ Y V) :
    ∃ Z : E → E, ContDiff ℝ ∞ Z ∧ ∀ᶠ x in 𝓝ˢ S, Z x = Y x := by
  obtain ⟨W, hw, hsw, hwv, -⟩ := exists_open_between_and_isCompact_closure hs hV hsv
  obtain ⟨χ, hχ, hz, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (modelWithCornersSelf ℝ E) (n := ⊤) hs.isClosed (t := W) (by rwa [hw.interior_eq])
  refine ⟨fun x => χ x • Y x, contDiff_iff_contDiffAt.mpr ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ V
    · have hc : ContDiff ℝ ∞ (fun y => χ y) := χ.contMDiff.contDiff
      exact hc.contDiffAt.smul (hY.contDiffAt (hV.mem_nhds hx))
    apply (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq
    have hxw : x ∈ (closure W)ᶜ := fun h => hx (hwv h)
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hxw] with z hz'
    simp [hz z (fun h => hz' (subset_closure h))]
  · filter_upwards [hχ] with x hx
    simp [hx]

lemma uniform_short_flow (hV : IsOpen V) (hs : IsCompact S) (hsv : S ⊆ V)
    (hY : ContDiffOn ℝ ∞ Y V) :
    ∃ d : ℝ, 0 < d ∧ ∃ F : E × ℝ → E, ContinuousOn F (S ×ˢ Icc (-d) d) ∧
      ∀ x ∈ S, F (x, 0) = x ∧ ∀ t ∈ Icc (-d) d, F (x, t) ∈ V ∧
        HasDerivWithinAt (fun u => F (x, u)) (Y (F (x, t))) (Icc (-d) d) t := by
  obtain ⟨Z, hZ, hz⟩ := extend_field hV hs hsv hY
  obtain ⟨b, hb⟩ := hs.isBounded.subset_closedBall 0
  let r : ℝ≥0 := ⟨|b| + 1, by positivity⟩
  let a : ℝ≥0 := r + 1
  have hsr : S ⊆ ball 0 (r : ℝ) :=
    hb.trans (closedBall_subset_ball (show b < |b| + 1 by linarith [le_abs_self b]))
  obtain ⟨K, hK⟩ := hZ.contDiffOn.exists_lipschitzOnWith (by simp)
    (convex_closedBall (0 : E) a) (isCompact_closedBall _ _)
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : E) a).exists_bound_of_continuousOn
    hZ.continuous.continuousOn
  let L : ℝ≥0 := ⟨|B| + 1, by positivity⟩
  have hL : 0 < (L : ℝ) := by change 0 < |B| + 1; positivity
  let e : ℝ := (L : ℝ)⁻¹
  have he : 0 < e := inv_pos.mpr hL
  have hp : IsPicardLindelof (fun _ => Z) (tmin := -e) (tmax := e)
      ⟨0, by simp [he.le]⟩ 0 a r L K := by
    apply IsPicardLindelof.of_time_independent _ hK
    · change (L : ℝ) * max (e - 0) (0 - -e) ≤ (a : ℝ) - (r : ℝ)
      simp [e, hL.ne', a]
    · intro x hx
      exact (hB x hx).trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
  obtain ⟨F, hF, hc⟩ := hp.exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn
  let D := closedBall (0 : E) (r : ℝ) ×ˢ Icc (-e) e
  let W := {y | y ∈ V ∧ Z y = Y y}
  have hw : W ∈ 𝓝ˢ S := inter_mem (hV.mem_nhdsSet.mpr hsv) hz
  have hsubset : S ×ˢ ({0} : Set ℝ) ⊆ interior (F ⁻¹' W) := by
    rintro ⟨x,t⟩ ⟨hx, ht : t ∈ ({0} : Set ℝ)⟩
    obtain rfl : t = 0 := ht
    have hD : D ∈ 𝓝 (x, (0 : ℝ)) := prod_mem_nhds
      (mem_of_superset (isOpen_ball.mem_nhds (hsr hx)) ball_subset_closedBall)
      (Icc_mem_nhds (neg_lt_zero.mpr he) he)
    apply mem_interior_iff_mem_nhds.mpr
    apply (hc.continuousAt hD).preimage_mem_nhds
    rw [(hF x (ball_subset_closedBall (hsr hx))).1]
    exact nhds_le_nhdsSet hx hw
  obtain ⟨A, T, -, hT, hsa, ht0, ht⟩ :=
    generalized_tube_lemma hs isCompact_singleton isOpen_interior hsubset
  obtain ⟨q, hq, hqt⟩ := Metric.mem_nhds_iff.mp (hT.mem_nhds (singleton_subset_iff.mp ht0))
  let d := min e (q / 2)
  have hd : 0 < d := lt_min he (half_pos hq)
  have hde : Icc (-d) d ⊆ Icc (-e) e := Icc_subset_Icc
    (neg_le_neg (min_le_left _ _)) (min_le_left _ _)
  refine ⟨d, hd, F, hc.mono (prod_mono (hsr.trans ball_subset_closedBall) hde), ?_⟩
  intro x hx
  obtain ⟨h0, hder⟩ := hF x (ball_subset_closedBall (hsr hx))
  refine ⟨h0, fun t ht' => ?_⟩
  have hqt' : t ∈ T := by
    apply hqt
    rw [mem_ball, Real.dist_eq, sub_zero]
    exact lt_of_le_of_lt (abs_le.mpr ht') ((min_le_right _ _).trans_lt (half_lt_self hq))
  have hy : (x,t) ∈ F ⁻¹' W := interior_subset (ht (show (x,t) ∈ A ×ˢ T from ⟨hsa hx, hqt'⟩))
  refine ⟨hy.1, ?_⟩
  rw [← hy.2]
  exact (hder t (hde ht')).mono hde

end LocalFlow

lemma slope_segment {a : ℝ} {g v : ℝ → ℝ}
    (hd : ∀ t ∈ uIcc 0 a, HasDerivWithinAt g (v t) (uIcc 0 a) t) :
    ∃ t ∈ uIcc 0 a, g a - g 0 = a * v t := by
  have h : ∀ b c : ℝ, b < c → uIcc 0 a = Icc b c →
      ∃ t ∈ uIcc 0 a, g c - g b = (c-b) * v t := by
    intro b c hbc heq
    rw [heq] at hd ⊢
    obtain ⟨t, ht, hvt⟩ := exists_hasDerivAt_eq_slope g v hbc
      (fun t ht => (hd t ht).continuousWithinAt)
      (fun t ht => (hd t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    exact ⟨t, Ioo_subset_Icc_self ht, by rw [mul_comm, hvt,
      div_mul_cancel₀ _ (sub_ne_zero.mpr hbc.ne')]⟩
  rcases lt_trichotomy 0 a with ha|ha|ha
  · simpa using h 0 a ha (uIcc_of_lt ha)
  · subst a
    exact ⟨0, left_mem_uIcc, by simp⟩
  · obtain ⟨t, ht, he⟩ := h a 0 ha (uIcc_of_gt ha)
    exact ⟨t, ht, by linarith⟩

lemma energy_step {x c a B v t : ℝ} (ha : 0 < a) (hab : a * B ≤ 1 / 2)
    (hv : 0 ≤ v) (hvB : v ≤ B) (ht : t ∈ uIcc 0 ((c-x)*a)) :
    |x + t*v - c| = |x-c| - |t| *v ∧
      (|x-c| ≤ 2 * |x + t*v - c|) ∧ |t| ≤ |x-c| * a := by
  rcases mem_uIcc.mp ht with ⟨ht,ht'⟩|⟨ht',ht⟩
  · have hx : x ≤ c := by nlinarith
    have hle : t*v ≤ (c-x)*(a*B) := by rw [← mul_assoc]; gcongr
    have h0 : x+t*v ≤ c := by nlinarith
    rw [abs_of_nonpos (sub_nonpos.mpr h0), abs_of_nonpos (sub_nonpos.mpr hx),
      abs_of_nonneg ht]
    refine ⟨by ring, ?_, by linarith⟩
    nlinarith
  · have hx : c ≤ x := by nlinarith
    have hle : (c-x)*(a*B) ≤ t*v := by
      rw [← mul_assoc]
      exact (mul_le_mul_of_nonpos_left hvB (ht'.trans ht)).trans
        (mul_le_mul_of_nonneg_right ht' hv)
    have h0 : c ≤ x+t*v := by nlinarith
    rw [abs_of_nonneg (sub_nonneg.mpr h0), abs_of_nonneg (sub_nonneg.mpr hx),
      abs_of_nonpos ht]
    refine ⟨by ring, ?_, by linarith⟩
    nlinarith

section Descent
variable {E : Type} [MetricSpace E] {S : Set E} {b : E} {e G : E → ℝ}

/-- A short descent step with its mean-value point. -/
structure Step (S : Set E) (e G : E → ℝ) (P : E → E) : Prop where
  cont : ContinuousOn P S
  maps : MapsTo P S S
  fixed : ∀ x ∈ S, e x = 0 → P x = x
  strict : ∀ x ∈ S, 0 < e x → e (P x) < e x
  speed : ∃ L : ℝ, 0 < L ∧ ∀ x ∈ S, ∃ z ∈ S,
    e x ≤ 2 * e z ∧ dist x z ≤ L * e x ∧ dist x (P x) ≤ L * e x ∧
    dist x (P x) * G z ≤ L * (e x - e (P x))

end Descent

/- Use a signed flow time proportional to the difference in function values.
The bound on the time prevents overshoot, so saturation keeps the step in H.
The witness z records the rate of change somewhere along this short segment. -/
lemma descending_step (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (hc : IsCompact H) (hsub : H ⊆ U)
    {ε : ℝ} (he : 0 < ε)
    (hslab : H ⊆ {x ∈ U | f x ∈ Icc (f p - ε) (f p + ε)})
    (hsat : IsFlowSaturated {x ∈ U | f x ∈ Icc (f p - ε) (f p + ε)} H X)
    (hX : ContDiffOn ℝ ∞ X U)
    (hnn : ∀ x ∈ U, 0 ≤ fderiv ℝ f x (X x))
    (hpos : ∀ x ∈ U, x ≠ p → 0 < fderiv ℝ f x (X x)) :
    ∃ P, Step H (fun x => |f x - f p|) (fun x => fderiv ℝ f x (X x)) P := by
  obtain ⟨d, hd, F, hF, hflow⟩ := uniform_short_flow hU hc hsub hX
  let V := F '' (H ×ˢ Icc (-d) d)
  have hV : IsCompact V := (hc.prod isCompact_Icc).image_of_continuousOn hF
  have hVU : V ⊆ U := by
    rintro _ ⟨⟨x,t⟩, ⟨hx,ht⟩, rfl⟩
    exact ((hflow x hx).2 t ht).1
  let G := fun x => fderiv ℝ f x (X x)
  have hG : ContinuousOn G U :=
    ((contDiffOn_infty_iff_fderiv_of_isOpen hU).mp hf).2.continuousOn.clm_apply hX.continuousOn
  obtain ⟨B, hB⟩ := hV.exists_bound_of_continuousOn (hG.mono hVU)
  obtain ⟨M, hM⟩ := hV.exists_bound_of_continuousOn (hX.continuousOn.mono hVU)
  let a := min (d / ε) ((1/2) / (|B| + 1))
  have ha : 0 < a := by unfold a; positivity
  have hab : a * B ≤ 1/2 :=
    (mul_le_mul_of_nonneg_left (show B ≤ |B|+1 by linarith [le_abs_self B]) ha.le).trans
      ((le_div_iff₀ (by positivity : 0 < |B|+1)).mp (min_le_right _ _))
  let s := fun x => (f p - f x) * a
  have hs (x) (hx : x ∈ H) : s x ∈ Icc (-d) d := by
    have he' := (hslab hx).2
    have hfx : |f p - f x| ≤ ε := by
      rw [abs_le]; constructor <;> linarith [he'.1, he'.2]
    rw [mem_Icc, ← abs_le]
    unfold s
    rw [abs_mul, abs_of_pos ha, mul_comm]
    exact (mul_le_mul_of_nonneg_left hfx ha.le).trans ((le_div_iff₀ he).mp (min_le_left _ _))
  let P := fun x => F (x, s x)
  let L := (|M| + 1) * (a + 1)
  have hL : 0 < L := by unfold L; positivity
  have hLa : (|M|+1) * a ≤ L := by unfold L; nlinarith [abs_nonneg M]
  have hLm : |M|+1 ≤ L := by unfold L; nlinarith [abs_nonneg M]
  let e := fun x => |f x - f p|
  have aux (x) (hx : x ∈ H) : P x ∈ H ∧ ∃ z ∈ H,
      e x ≤ 2 * e z ∧ dist x z ≤ L * e x ∧ dist x (P x) ≤ L * e x ∧
      e x - e (P x) = |s x| * G z ∧ dist x (P x) ≤ L * |s x| := by
    let γ := fun t => F (x,t)
    have h0 : γ 0 = x := (hflow x hx).1
    have hi : uIcc 0 (s x) ⊆ Icc (-d) d := by
      have h0' : (0 : ℝ) ∈ Icc (-d) d := ⟨by linarith,hd.le⟩
      exact Icc_subset_Icc (le_min h0'.1 (hs x hx).1) (max_le h0'.2 (hs x hx).2)
    have hv (t) (ht : t ∈ uIcc 0 (s x)) : γ t ∈ V :=
      mem_image_of_mem _ (show (x,t) ∈ H ×ˢ Icc (-d) d from ⟨hx, hi ht⟩)
    have hder (t) (ht : t ∈ uIcc 0 (s x)) :
        HasDerivWithinAt γ (X (γ t)) (uIcc 0 (s x)) t :=
      (((hflow x hx).2 t (hi ht)).2).mono hi
    have hval (t) (ht : t ∈ uIcc 0 (s x)) :
        ∃ u ∈ uIcc 0 (s x), e (γ t) = e x - |t| * G (γ u) ∧
          e x ≤ 2 * e (γ t) ∧ |t| ≤ e x * a := by
      have ht' := uIcc_subset_uIcc_left ht
      obtain ⟨u, hu, heq⟩ := slope_segment (a := t) (g := f ∘ γ) (v := G ∘ γ)
        (fun r hr => (((contDiffOn_infty_iff_fderiv_of_isOpen hU).mp hf).1.differentiableAt
          (hU.mem_nhds (hVU (hv r (ht' hr))))).hasFDerivAt.comp_hasDerivWithinAt r
            ((hder r (ht' hr)).mono ht'))
      simp only [comp_apply, h0] at heq
      have huh := hv u (ht' hu)
      refine ⟨u, ht' hu, ?_⟩
      have eq : f (γ t) = f x + t * G (γ u) := by linarith
      unfold e
      rw [eq]
      exact energy_step ha hab (hnn _ (hVU huh))
        ((le_abs_self _).trans (hB _ huh)) ht
    have hall : MapsTo γ (uIcc 0 (s x)) H := by
      refine hsat γ _ _ (min_le_max) ?_ hder ⟨0, left_mem_uIcc, h0.symm ▸ hx⟩
      intro t ht
      obtain ⟨u, hu, h1, -⟩ := hval t ht
      have he' := (hslab hx).2
      have he'' : e x ≤ ε := abs_le.mpr ⟨by linarith [he'.1], by linarith [he'.2]⟩
      have ht'' : e (γ t) ≤ ε :=
        h1.le.trans ((sub_le_self _ (mul_nonneg (abs_nonneg _) (hnn _ (hVU (hv u hu))))).trans he'')
      obtain ⟨hl, hr⟩ := abs_le.mp ht''
      exact ⟨hVU (hv t ht), by constructor <;> linarith⟩
    have hdist (t) (ht : t ∈ uIcc 0 (s x)) : dist x (γ t) ≤ (|M|+1) * |t| := by
      have h := (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le
        hder (fun r hr => (hM _ (hv r hr)).trans
          (show M ≤ |M|+1 by linarith [le_abs_self M])) left_mem_uIcc ht
      rw [h0, sub_zero, Real.norm_eq_abs, ← dist_eq_norm, dist_comm] at h
      exact h
    have hdist' (t) (ht : t ∈ uIcc 0 (s x)) : dist x (γ t) ≤ L * e x := by
      obtain ⟨_, _, _, _, hta⟩ := hval t ht
      calc
        _ ≤ (|M|+1) * |t| := hdist t ht
        _ ≤ (|M|+1) * (e x * a) := by gcongr
        _ = ((|M|+1) * a) * e x := by ring
        _ ≤ L * e x := mul_le_mul_of_nonneg_right hLa (abs_nonneg _)
    obtain ⟨u, hu, h1, -⟩ := hval (s x) right_mem_uIcc
    obtain ⟨_, _, _, h2, -⟩ := hval u hu
    refine ⟨hall right_mem_uIcc, γ u, hall hu, h2, hdist' u hu, hdist' _ right_mem_uIcc,
      ?_, (hdist _ right_mem_uIcc).trans (mul_le_mul_of_nonneg_right hLm (abs_nonneg _))⟩
    change e x - e (γ (s x)) = _
    linarith
  refine ⟨P, ?_, fun x hx => (aux x hx).1, ?_, ?_, L, hL, ?_⟩
  · exact hF.comp (continuousOn_id.prodMk
      ((continuousOn_const.sub (hf.continuousOn.mono hsub)).mul continuousOn_const))
        (fun x hx => ⟨hx, hs x hx⟩)
  · intro x hx heq
    have heq' := sub_eq_zero.mp (abs_eq_zero.mp heq)
    simpa [P, s, heq'] using (hflow x hx).1
  · intro x hx hex
    obtain ⟨z, hz, hz', _, _, h1, -⟩ := (aux x hx).2
    have hne : z ≠ p := by
      intro h
      subst z
      simp [e] at hz'
      simp [hz'] at hex
    have hsp : 0 < |s x| := by
      unfold s
      rw [abs_mul, abs_sub_comm, abs_of_pos ha]
      exact mul_pos hex ha
    exact sub_pos.mp (h1.symm ▸ mul_pos hsp (hpos z (hsub hz) hne))
  · intro x hx
    obtain ⟨z,hz,hz',hdz,hdp,h1,h2⟩ := (aux x hx).2
    refine ⟨z,hz,hz',hdz,hdp,?_⟩
    change dist x (P x) * G z ≤ L * (e x - e (P x))
    rw [h1, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h2 (hnn z (hsub hz))

section Iteration
variable {E : Type} [MetricSpace E] {S : Set E} {b : E} {e G : E → ℝ} {P : E → E}

lemma Step.le (h : Step S e G P) (hn : ∀ x ∈ S, 0 ≤ e x) (x) (hx : x ∈ S) :
    e (P x) ≤ e x := by
  rcases (hn x hx).eq_or_lt with he|he
  · rw [h.fixed x hx he.symm]
  exact (h.strict x hx he).le

lemma Step.antitone (h : Step S e G P) (hn : ∀ x ∈ S, 0 ≤ e x) (x) (hx : x ∈ S) :
    Antitone (fun k : ℕ => e (P^[k] x)) := by
  apply antitone_nat_of_succ_le
  intro k
  rw [iterate_succ_apply']
  exact h.le hn _ (h.maps.iterate k hx)

lemma Step.uniform_drop (h : Step S e G P) (hk : IsCompact S)
    (he : ContinuousOn e S) (hn : ∀ x ∈ S, 0 ≤ e x) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ k ≥ N, ∀ x ∈ S, e (P^[k] x) < δ := by
  have hk' : IsCompact (S ∩ e ⁻¹' Ici δ) :=
    he.upperSemicontinuousOn.isCompact_inter_preimage_Ici hk δ
  obtain ⟨d, hd, hd'⟩ := hk'.exists_forall_le'
    ((he.sub (he.comp h.cont h.maps)).mono inter_subset_left)
    (a := 0) (fun x hx => sub_pos.mpr (h.strict x hx.1 (hδ.trans_le hx.2)))
  obtain ⟨B, hB⟩ := hk.exists_bound_of_continuousOn he
  obtain ⟨N, hN⟩ := exists_nat_gt (B / d)
  refine ⟨N, fun k hk x hx => ?_⟩
  by_contra! hlarge
  have ha := h.antitone hn x hx
  have hacc (j : ℕ) (hj : j ≤ k) : (j : ℝ) * d + e (P^[j] x) ≤ e x := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hj' := Nat.le_of_succ_le hj
      have hdec := hd' _ (show P^[j] x ∈ S ∩ e ⁻¹' Ici δ from
        ⟨h.maps.iterate j hx, hlarge.trans (ha hj')⟩)
      rw [iterate_succ_apply', Nat.cast_succ]
      change d ≤ e (P^[j] x) - e (P (P^[j] x)) at hdec
      linarith [ih hj']
  have hbound := (le_abs_self (e x)).trans (hB x hx)
  have hN' : B < (N : ℝ) * d := (div_lt_iff₀ hd).mp hN
  linarith [hacc N hk, hn _ (h.maps.iterate N hx)]

lemma Step.away (h : Step S e G P) (hk : IsCompact S)
    (he : ContinuousOn e S) (hn : ∀ x ∈ S, 0 ≤ e x)
    (h0 : e b = 0) (hg : ContinuousOn G S) (hp : ∀ x ∈ S, x ≠ b → 0 < G x)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ S, δ ≤ dist x b ∨ δ ≤ dist (P x) b →
      dist x (P x) ≤ C * (e x - e (P x)) := by
  obtain ⟨L,hL,hz⟩ := h.speed
  let r := fun x => dist x b + 4 * L * e x
  have hr : ContinuousOn r S :=
    (continuous_id.dist (continuous_const (y := b))).continuousOn.add (continuousOn_const.mul he)
  have hk' := hr.upperSemicontinuousOn.isCompact_inter_preimage_Ici hk δ
  have hpos (x) (hx : x ∈ S ∩ r ⁻¹' Ici δ) : 0 < G x := by
    apply hp x hx.1
    intro hxb
    have h' : δ ≤ r x := hx.2
    rw [hxb] at h'
    simp [r, h0, hδ.not_ge] at h'
  obtain ⟨d, hd, hd'⟩ := hk'.exists_forall_le' (hg.mono inter_subset_left) hpos
  refine ⟨L / d, div_pos hL hd, fun x hx hfar => ?_⟩
  obtain ⟨z,hzs,hez,hxz,hxy,hg'⟩ := hz x hx
  have hrz : δ ≤ r z := by
    have hmul := mul_le_mul_of_nonneg_left hez hL.le
    have hnn := mul_nonneg hL.le (hn x hx)
    unfold r
    rcases hfar with h1 | h1
    · linarith [dist_triangle x z b]
    · linarith [dist_triangle x z b, dist_triangle (P x) x b, dist_comm (P x) x]
  rw [div_mul_eq_mul_div, le_div_iff₀ hd]
  exact (mul_le_mul_of_nonneg_left (hd' z ⟨hzs, hrz⟩) dist_nonneg).trans hg'

/- Away from b, the length of a step is bounded by a constant times the energy
drop. Peel off steps from either end of the chain while an endpoint is far away.
If both endpoints are close to b, their distance is already small. -/
lemma Step.long_bound (h : Step S e G P) (hn : ∀ x ∈ S, 0 ≤ e x)
    (b : E) {δ C : ℝ} (hδ : 0 < δ) (hC : 0 < C)
    (hd : ∀ x ∈ S, δ ≤ dist x b ∨ δ ≤ dist (P x) b →
      dist x (P x) ≤ C * (e x - e (P x))) (k : ℕ) (x) (hx : x ∈ S) :
    dist x (P^[k] x) ≤ 2*δ + C * (e x - e (P^[k] x)) := by
  induction k generalizing x with
  | zero => simp; positivity
  | succ k ih =>
    by_cases h1 : δ ≤ dist x b
    · rw [iterate_succ_apply]
      linarith [hd x hx (.inl h1), ih (P x) (h.maps hx),
        dist_triangle x (P x) (P^[k] (P x))]
    rw [iterate_succ_apply']
    by_cases h2 : δ ≤ dist (P (P^[k] x)) b
    · linarith [hd _ (h.maps.iterate k hx) (.inr h2), ih x hx,
        dist_triangle x (P^[k] x) (P (P^[k] x))]
    have hmono : e (P (P^[k] x)) ≤ e x := by
      rw [← iterate_succ_apply' P k x]
      exact h.antitone hn x hx (Nat.zero_le (k + 1))
    have hnn := mul_nonneg hC.le (sub_nonneg.mpr hmono)
    linarith [dist_triangle_right x (P (P^[k] x)) b]

lemma Step.uniform_cauchy (h : Step S e G P) (hk : IsCompact S)
    (he : ContinuousOn e S) (hn : ∀ x ∈ S, 0 ≤ e x)
    (h0 : e b = 0) (hg : ContinuousOn G S) (hp : ∀ x ∈ S, x ≠ b → 0 < G x) :
    UniformCauchySeqOn (fun k : ℕ => P^[k]) atTop S := by
  rw [Metric.uniformCauchySeqOn_iff]
  intro ε hε
  have hδ : 0 < ε / 4 := by positivity
  obtain ⟨C,hC,hd⟩ := h.away hk he hn h0 hg hp hδ
  obtain ⟨N,hN⟩ := h.uniform_drop hk he hn (show 0 < (ε/2)/C by positivity)
  have aux (i j : ℕ) (hi : N ≤ i) (hij : i ≤ j) (x) (hx : x ∈ S) :
      dist (P^[i] x) (P^[j] x) < ε := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
    rw [Nat.add_comm, iterate_add_apply]
    have hsmall := (lt_div_iff₀ hC).mp (hN i hi x hx)
    have hnn := mul_nonneg hC.le (hn _ (h.maps.iterate k (h.maps.iterate i hx)))
    linarith [h.long_bound hn b hδ hC hd k _ (h.maps.iterate i hx)]
  refine ⟨N, fun i hi j hj x hx => ?_⟩
  rcases le_total i j with hle|hle
  · exact aux i j hi hle x hx
  rw [dist_comm]
  exact aux j i hj hle x hx

lemma retract_of_step [CompleteSpace E] (h : Step S e G P) (hk : IsCompact S)
    (he : ContinuousOn e S) (hn : ∀ x ∈ S, 0 ≤ e x)
    (h0 : e b = 0) (hg : ContinuousOn G S) (hp : ∀ x ∈ S, x ≠ b → 0 < G x) :
    ∃ R : E → E, ContinuousOn R S ∧ MapsTo R S {x ∈ S | e x = 0} ∧
      ∀ x ∈ S, e x = 0 → R x = x := by
  have hc := h.uniform_cauchy hk he hn h0 hg hp
  have ha (x) (hx : x ∈ S) : ∃ y, Tendsto (fun k : ℕ => P^[k] x) atTop (𝓝 y) :=
    cauchySeq_tendsto_of_complete (hc.cauchySeq hx)
  choose! R hR using ha
  refine ⟨R, (hc.tendstoUniformlyOn_of_tendsto hR).continuousOn
    (Eventually.frequently (Eventually.of_forall (h.cont.iterate h.maps))), ?_, ?_⟩
  · intro x hx
    have hm : ∀ᶠ k : ℕ in atTop, P^[k] x ∈ S := Eventually.of_forall
      (fun k => h.maps.iterate k hx)
    have hr := hk.isClosed.mem_of_tendsto (hR x hx) hm
    have ht := (he (R x) hr).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hR x hx, hm⟩)
    refine ⟨hr, le_antisymm (le_of_not_gt ?_) (hn _ hr)⟩
    intro hpos
    obtain ⟨N,hN⟩ := h.uniform_drop hk he hn (half_pos hpos)
    obtain ⟨j,hj,hj'⟩ := ((eventually_ge_atTop N).and
      (ht.eventually (lt_mem_nhds (half_lt_self hpos)))).exists
    exact (hN j hj x hx).not_ge (le_of_lt hj')
  · intro x hx hex
    have ht := hR x hx
    simp only [iterate_fixed (h.fixed x hx hex)] at ht
    exact tendsto_nhds_unique ht tendsto_const_nhds

end Iteration

lemma retract_contractible {E : Type} [TopologicalSpace E] {S T : Set E} [ContractibleSpace S]
    (hs : T ⊆ S) {R : E → E} (hc : ContinuousOn R S) (hm : MapsTo R S T)
    (hid : ∀ x ∈ T, R x = x) : ContractibleSpace T := by
  let i := ContinuousMap.inclusion hs
  let r : C(S, T) := ⟨fun x => ⟨R x, hm x.property⟩, hc.domRestrict.codRestrict _⟩
  have h : r.comp ((ContinuousMap.id S).comp i) = ContinuousMap.id T := by
    apply ContinuousMap.ext
    intro x
    exact Subtype.ext (hid x x.property)
  rw [contractible_iff_id_nullhomotopic, ← h]
  exact ((id_nullhomotopic S).comp_left i).comp_right r

lemma level_retraction (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (hi : ∀ x ∈ U, x ≠ p → fderiv ℝ f x ≠ 0) (hH : IsCylindricalBall U f p H) :
    ∃ R, ContinuousOn R H ∧ MapsTo R H (H ∩ f ⁻¹' {f p}) ∧ ∀ x ∈ H ∩ f ⁻¹' {f p}, R x = x := by
  obtain ⟨hc, -, hsub, -, -, ε, he, X, hslab, -, -, hg, hsat⟩ := hH
  obtain ⟨hX, hnn, hpos⟩ := regular_gradient hU hf hi hg
  obtain ⟨P,hP⟩ := descending_step hU hf hc hsub he hslab hsat hX hnn hpos
  have hG := ((contDiffOn_infty_iff_fderiv_of_isOpen hU).mp hf).2.continuousOn.clm_apply
    hX.continuousOn
  obtain ⟨R,hR,hm,hfix⟩ := retract_of_step hP hc
    (((hf.continuousOn.mono hsub).sub continuousOn_const).abs)
    (fun _ _ => abs_nonneg _) (b := p) (by simp) (hG.mono hsub)
    (fun x hx => hpos x (hsub hx))
  refine ⟨R,hR,fun x hx => ⟨(hm hx).1, sub_eq_zero.mp (abs_eq_zero.mp (hm hx).2)⟩, ?_⟩
  rintro x ⟨hx,hx'⟩
  exact hfix x hx (abs_eq_zero.mpr (sub_eq_zero.mpr hx'))

theorem contractible_level (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (hi : ∀ x ∈ U, x ≠ p → fderiv ℝ f x ≠ 0) (hH : IsCylindricalBall U f p H) :
    ContractibleSpace (H ∩ f ⁻¹' {f p} : Set (Coordinates n)) := by
  obtain ⟨R,hR,hm,hfix⟩ := level_retraction hU hf hi hH
  have : ContractibleSpace (closedBall (0 : Coordinates n) 1) :=
    contractibleSpace_closedBall zero_le_one
  have : ContractibleSpace H := hH.2.2.2.1.some.contractibleSpace
  exact retract_contractible inter_subset_left hR hm hfix

def WildLevel : Prop :=
  ∃ (m : ℕ) (V : Set (Coordinates m)) (g : Coordinates m → ℝ) (q : Coordinates m),
    IsOpen V ∧ q ∈ V ∧ ContDiffOn ℝ ∞ g V ∧ fderiv ℝ g q = 0 ∧
    (∀ x ∈ V, x ≠ q → fderiv ℝ g x ≠ 0) ∧
    ∀ K : Set (Coordinates m), IsCompact K → q ∈ interior K → K ⊆ V →
      ¬ ContractibleSpace (K ∩ g ⁻¹' {g q} : Set (Coordinates m))

theorem disproof_of_wild (hw : WildLevel) :
    ¬ (type_of% @OMA.S_arxiv_2208_09939.main) := by
  intro h
  obtain ⟨m, V, g, q, hV, hq, hg, h0, hi, hbad⟩ := hw
  obtain ⟨K, hK⟩ := h m V g q hV hq hg h0 hi
  have hmid := contractible_level hV hg hi hK
  exact hbad K hK.1 hK.2.1 hK.2.2.1 hmid

end Cylindrical
end

open scoped Real
noncomputable section
namespace Linked

variable {B D : Type} [TopologicalSpace B] [TopologicalSpace D]

def Logs (w : B → ℂ) : Prop := ∃ l : B → ℂ, Continuous l ∧ ∀ b, Complex.exp (l b) = w b

lemma log_of_power {w : B → ℂ} (hw : Continuous w) (hn : ∀ x, w x ≠ 0)
    (k : ℤ) (hk : k ≠ 0) (h : Logs (fun x => w x ^ k)) : Logs w := by
  obtain ⟨f,hf,he⟩ := h
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  let g := fun x => f x / (k : ℂ)
  let r := fun x => w x / Complex.exp (g x)
  have hg : Continuous g := hf.div_const _
  have hr : Continuous r := hw.div hg.cexp (fun _ => Complex.exp_ne_zero _)
  have hpow (x) : r x ^ k = 1 := by
    change ∀ x, Complex.exp (f x) = w x ^ k at he
    unfold r g
    rw [div_zpow, ← Complex.exp_int_mul, mul_div_cancel₀ _ hk', ← he x,
      div_self (Complex.exp_ne_zero _)]
  let T := (fun z : ℂ => z ^ k) ⁻¹' ({1} : Set ℂ)
  have hs : DiscreteTopology T := (isCoveringMapOn_zpow k hk' 1 (by simp)).1
  let ρ : B → T := fun x => ⟨r x, hpow x⟩
  have hρ : Continuous ρ := hr.codRestrict (s := T) (fun x => hpow x)
  have hl : Continuous (fun x => Complex.log (r x)) :=
    (continuous_of_discreteTopology (f := fun z : T => Complex.log z)).comp hρ
  refine ⟨fun x => Complex.log (r x) + g x, hl.add hg, fun x => ?_⟩
  rw [Complex.exp_add, Complex.exp_log (div_ne_zero (hn x) (Complex.exp_ne_zero _))]
  exact div_mul_cancel₀ _ (Complex.exp_ne_zero _)

/- Compare nonvanishing functions modulo exponentials of continuous functions.
If w has no continuous log, its powers act freely on these classes. Choose an
origin in each orbit. The resulting integer index is locally constant in any
continuous family over a compact domain. -/
def Shift (w f g : B → ℂ) (n : ℤ) : Prop :=
  ∃ a : B → ℂ, Continuous a ∧ ∀ b, f b = g b * Complex.exp (a b + n * Complex.log (w b))

variable {w f g j : B → ℂ} {m n : ℤ}

lemma Shift.refl (w f : B → ℂ) : Shift w f f 0 :=
  ⟨fun _ => 0, continuous_const, by simp⟩

lemma Shift.symm (u : Shift w f g n) : Shift w g f (-n) := by
  obtain ⟨a,ha,h⟩ := u
  refine ⟨fun x => -a x, ha.neg, fun x => ?_⟩
  rw [h x, mul_assoc, ← Complex.exp_add]
  push_cast
  ring_nf
  simp

lemma Shift.trans (u : Shift w f g m) (v : Shift w g j n) : Shift w f j (m+n) := by
  obtain ⟨a,ha,h⟩ := u
  obtain ⟨b,hb,h'⟩ := v
  refine ⟨fun x => a x + b x, ha.add hb, fun x => ?_⟩
  rw [h x, h' x, mul_assoc, ← Complex.exp_add]
  push_cast
  ring_nf

lemma Shift.unique (hw : Continuous w) (hn : ∀ x, w x ≠ 0) (ho : ¬ Logs w)
    (hf : ∀ x, f x ≠ 0) (u : Shift w f g m) (v : Shift w f g n) : m = n := by
  obtain ⟨a,ha,h⟩ := u.trans v.symm
  by_contra he
  apply ho
  apply log_of_power hw hn (m + -n) (by omega)
  refine ⟨fun x => -a x, ha.neg, fun x => ?_⟩
  have hc := mul_left_cancel₀ (hf x) ((mul_one (f x)).trans (h x))
  rw [Complex.exp_add, Complex.exp_int_mul, Complex.exp_log (hn x)] at hc
  rw [Complex.exp_neg]
  exact (inv_eq_of_mul_eq_one_right hc.symm)

def orbit (w f : B → ℂ) : Set (B → ℂ) := { g | ∃ n, Shift w f g n }

def reprMap (s : Set (B → ℂ)) := Classical.epsilon (fun g => g ∈ s)

def index (w f : B → ℂ) := Classical.epsilon (Shift w f (reprMap (orbit w f)))

lemma index_spec (w f : B → ℂ) : Shift w f (reprMap (orbit w f)) (index w f) := by
  have h : (orbit w f).Nonempty := ⟨f,0,Shift.refl _ _⟩
  have h' : reprMap (orbit w f) ∈ orbit w f := Classical.epsilon_spec h
  exact Classical.epsilon_spec h'

lemma index_shift (hw : Continuous w) (hn : ∀ x, w x ≠ 0) (ho : ¬ Logs w)
    (hf : ∀ x, f x ≠ 0) (u : Shift w f g m) :
    index w f = m + index w g := by
  have sub {f g : B → ℂ} {k} (v : Shift w f g k) : orbit w g ⊆ orbit w f := by
    rintro _ ⟨n,h⟩
    exact ⟨_, v.trans h⟩
  have he : orbit w f = orbit w g := subset_antisymm (sub u.symm) (sub u)
  apply Shift.unique hw hn ho hf (index_spec w f)
  rw [he]
  exact u.trans (index_spec w g)

lemma Shift.of_slit {w f g : B → ℂ} (hf : Continuous f) (hg : Continuous g)
    (hn : ∀ x, g x ≠ 0) (h : ∀ x, f x / g x ∈ Complex.slitPlane) :
    Shift w f g 0 := by
  refine ⟨_, (hf.div hg hn).clog h, fun x => ?_⟩
  simp only [Int.cast_zero, zero_mul, add_zero, Pi.div_apply, Complex.exp_log (Complex.slitPlane_ne_zero (h x))]
  exact (mul_div_cancel₀ _ (hn x)).symm

lemma tube [CompactSpace B] {P : D × B → Prop} {x : D}
    (h : ∀ b, ∀ᶠ y in 𝓝 (x,b), P y) : ∀ᶠ y in 𝓝 x, ∀ b, P (y,b) := by
  have hs : ({x} : Set D) ×ˢ (univ : Set B) ⊆ interior {y | P y} := by
    rintro ⟨z,b⟩ ⟨hz : z ∈ ({x} : Set D), _⟩
    obtain rfl : z = x := hz
    exact mem_interior_iff_mem_nhds.mpr (h b)
  obtain ⟨V,W,hV,_,hv,hw,hu⟩ := generalized_tube_lemma isCompact_singleton
    isCompact_univ isOpen_interior hs
  filter_upwards [hV.mem_nhds (singleton_subset_iff.mp hv)] with y hy b
  exact interior_subset (hu (show (y,b) ∈ V ×ˢ W from ⟨hy, hw trivial⟩))

lemma index_near [CompactSpace B] (hw : Continuous w) (hn : ∀ x, w x ≠ 0)
    (ho : ¬ Logs w) {F : D × B → ℂ} (hF : Continuous F) (x : D)
    (hx : ∀ b, F (x,b) ≠ 0) :
    ∀ᶠ y in 𝓝 x, index w (fun b => F (y,b)) = index w (fun b => F (x,b)) := by
  have hc (y : D) : Continuous (fun b => F (y,b)) := hF.comp (continuous_const.prodMk continuous_id)
  have hs : ∀ᶠ y in 𝓝 x, ∀ b, F (y,b) / F (x,b) ∈ Complex.slitPlane := by
    apply tube (P := fun y => F y / F (x,y.2) ∈ Complex.slitPlane)
    intro b
    have h1 : Continuous (fun y : D × B => F y / F (x,y.2)) :=
      hF.div ((hc x).comp continuous_snd) (fun y => hx _)
    exact h1.continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds
      (by simp [div_self (hx b)]))
  filter_upwards [hs] with y hy
  have hny (b) : F (y,b) ≠ 0 := fun h => Complex.slitPlane_ne_zero (hy b) (by simp [h])
  simpa using index_shift hw hn ho hny (Shift.of_slit (hc y) (hc x) hx hy)

open scoped ComplexConjugate
abbrev Three := ℂ × ℝ
abbrev Pair := ℂ × ℂ

def length3 (q : Three) := Real.sqrt (‖q.1‖^2 + q.2^2)
def top (q : Three) : ℂ := (length3 q : ℂ) + q.2
def bot (q : Three) : ℂ := (length3 q : ℂ) - q.2
/- For q ≠ 0 this matrix is a positive multiple of a rank-one projection.
The property spin asks for a continuous nonvanishing section of its image.
Projection onto nearby lines transports a section along a homotopy. -/
def project (q : Three) (v : Pair) : Pair :=
  (top q * v.1 + q.1 * v.2, conj q.1 * v.1 + bot q * v.2)

def spin (q : B → Three) : Prop := ∃ v : B → Pair, Continuous v ∧ ∀ x, project (q x) (v x) ≠ 0

lemma len_pos {q : Three} (hq : q ≠ 0) : 0 < length3 q := by
  apply Real.sqrt_pos_of_pos
  by_cases h : q.1 = 0
  · have : q.2 ≠ 0 := fun e => hq (Prod.ext h e)
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero this)
  positivity

lemma cont_length3 : Continuous length3 := by unfold length3; fun_prop
lemma cont_top : Continuous top := by unfold top; have := cont_length3; fun_prop
lemma cont_bot : Continuous bot := by unfold bot; have := cont_length3; fun_prop

lemma cont_project {q : B → Three} {v : B → Pair} (hq : Continuous q) (hv : Continuous v) :
    Continuous fun x => project (q x) (v x) := by
  have ha := cont_top.comp hq
  have hb := cont_bot.comp hq
  exact ((ha.mul hv.fst).add (hq.fst.mul hv.snd)).prodMk
    ((hq.fst.star.mul hv.fst).add (hb.mul hv.snd))

lemma tb (q : Three) : top q * bot q = q.1 * conj q.1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  unfold top bot length3
  rw [← Complex.ofReal_add, ← Complex.ofReal_sub, ← Complex.ofReal_mul,
    ← sq_sub_sq, Real.sq_sqrt (by positivity)]
  simp

lemma project_fst (q : Three) (v : Pair) :
    bot q * (project q v).1 = q.1 * (project q v).2 := by
  simp only [project]
  linear_combination v.1 * tb q

lemma project_snd (q : Three) (v : Pair) :
    top q * (project q v).2 = conj q.1 * (project q v).1 := by
  simp only [project]
  linear_combination v.2 * tb q

lemma top_ne {q : Three} (hq : q ≠ 0) (h : 0 ≤ q.2) : top q ≠ 0 := by
  rw [top, ← Complex.ofReal_add]
  exact_mod_cast (add_pos_of_pos_of_nonneg (len_pos hq) h).ne'

lemma bot_ne {q : Three} (hq : q ≠ 0) (h : q.2 ≤ 0) : bot q ≠ 0 := by
  rw [bot, ← Complex.ofReal_sub]
  exact_mod_cast (sub_pos.mpr (h.trans_lt (len_pos hq))).ne'

lemma first_ne {q : Three} {v : Pair} (hq : q ≠ 0) (hv : project q v ≠ 0)
    (h : 0 ≤ q.2) : (project q v).1 ≠ 0 := by
  intro he
  apply hv
  refine Prod.ext he ((mul_eq_zero.mp ?_).resolve_left (top_ne hq h))
  rw [project_snd, he, mul_zero]

lemma second_ne {q : Three} {v : Pair} (hq : q ≠ 0) (hv : project q v ≠ 0)
    (h : q.2 ≤ 0) : (project q v).2 ≠ 0 := by
  intro he
  apply hv
  refine Prod.ext ((mul_eq_zero.mp ?_).resolve_left (bot_ne hq h)) he
  rw [project_fst, he, mul_zero]

def test (q r : Three) : ℂ :=
  (bot q + top r) * (top q + bot r) - (r.1 - q.1) * (conj r.1 - conj q.1)

lemma test_self {q : Three} (hq : q ≠ 0) : test q q ≠ 0 := by
  have hn : bot q + top q ≠ 0 := by
    unfold top bot
    rw [sub_add_add_cancel, ← Complex.ofReal_add]
    exact_mod_cast (add_pos (len_pos hq) (len_pos hq)).ne'
  simpa [test, add_comm (top q) (bot q)] using mul_ne_zero hn hn

lemma project_twice {q r : Three} (ht : test q r ≠ 0) {v : Pair}
    (hv : project q v ≠ 0) : project r (project q v) ≠ 0 := by
  intro hz
  set w := project q v
  have h1 : top r * w.1 + r.1 * w.2 = 0 := congrArg Prod.fst hz
  have h2 : conj r.1 * w.1 + bot r * w.2 = 0 := congrArg Prod.snd hz
  have h3 : bot q * w.1 = q.1 * w.2 := project_fst _ _
  have h4 : top q * w.2 = conj q.1 * w.1 := project_snd _ _
  apply hv
  apply Prod.ext
  · change w.1 = 0
    refine (mul_eq_zero.mp (show test q r * w.1 = 0 from ?_)).resolve_left ht
    unfold test
    linear_combination (top q + bot r) * (h1 + h3) - (r.1 - q.1) * (h2 + h4)
  · change w.2 = 0
    refine (mul_eq_zero.mp (show test q r * w.2 = 0 from ?_)).resolve_left ht
    unfold test
    linear_combination (bot q + top r) * (h2 + h4) - (conj r.1 - conj q.1) * (h1 + h3)

lemma spin.comp {q : B → Three} (hs : spin q) {i : D → B} (hi : Continuous i) :
    spin (q ∘ i) := by
  obtain ⟨v,hv,h⟩ := hs
  exact ⟨v ∘ i,hv.comp hi,fun x => h (i x)⟩

lemma spin.move {q r : B → Three} (hs : spin q) (hq : Continuous q)
    (hr : ∀ x, test (q x) (r x) ≠ 0) : spin r := by
  obtain ⟨v,hv,h⟩ := hs
  exact ⟨_, cont_project hq hv, fun x => project_twice (hr x) (h x)⟩

set_option maxHeartbeats 800000 in
lemma spin_transport [CompactSpace B] [PreconnectedSpace D] {q : D × B → Three}
    (hq : Continuous q) (hn : ∀ y, q y ≠ 0) (a b : D) :
    spin (fun x => q (a,x)) → spin (fun x => q (b,x)) := by
  let f := fun t x => q (t,x)
  have hc (t) : Continuous (f t) := hq.comp (continuous_const.prodMk continuous_id)
  apply PreconnectedSpace.induction₂' (fun i j => spin (f i) → spin (f j))
    _ ⟨fun i j k u v h => v (u h)⟩ a b
  intro t
  have h : ∀ᶠ s in 𝓝 t, ∀ x, test (q (t,x)) (q (s,x)) ≠ 0 ∧
      test (q (s,x)) (q (t,x)) ≠ 0 := by
    apply tube (P := fun y => test (q (t,y.2)) (q y) ≠ 0 ∧ test (q y) (q (t,y.2)) ≠ 0)
    have htest {u v : D × B → Three} (hu : Continuous u) (hv : Continuous v) :
        Continuous (fun y => test (u y) (v y)) :=
      (((cont_bot.comp hu).add (cont_top.comp hv)).mul
        ((cont_top.comp hu).add (cont_bot.comp hv))).sub
        ((hv.fst.sub hu.fst).mul (hv.fst.star.sub hu.fst.star))
    intro x
    have hq' : Continuous (fun y : D × B => q (t,y.2)) := (hc t).comp continuous_snd
    apply Eventually.and
    · exact ((htest hq' hq).continuousAt (x := (t,x))).eventually_ne (test_self (hn (t,x)))
    · exact ((htest hq hq').continuousAt (x := (t,x))).eventually_ne (test_self (hn (t,x)))
  filter_upwards [h] with s hs
  exact ⟨fun h => h.move (hc t) (fun x => (hs x).1),
    fun h => h.move (hc s) (fun x => (hs x).2)⟩

def tau : ℂ := 2 * π * Complex.I
def upper (z : ℂ) := Complex.log (-(Complex.I * z)) + π/2 * Complex.I
def lower (z : ℂ) := Complex.log (Complex.I * z) - π/2 * Complex.I + tau

lemma exp_upper {z : ℂ} (hz : z ≠ 0) : Complex.exp (upper z) = z := by
  rw [upper, Complex.exp_add, Complex.exp_log (neg_ne_zero.mpr (mul_ne_zero Complex.I_ne_zero hz)),
    Complex.exp_pi_div_two_mul_I]
  linear_combination -z * Complex.I_sq

lemma exp_lower {z : ℂ} (hz : z ≠ 0) : Complex.exp (lower z) = z := by
  rw [lower, tau, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, Complex.exp_sub,
    Complex.exp_log (mul_ne_zero Complex.I_ne_zero hz), Complex.exp_pi_div_two_mul_I]
  exact mul_div_cancel_left₀ _ Complex.I_ne_zero

lemma seam_eq {z : ℂ} (hz : z.re ≠ 0) :
    upper z + (if 0 < z.re then tau else 0) = lower z := by
  have hi : (Complex.I * z).im = z.re := by simp
  unfold upper lower tau Complex.log
  rw [norm_neg]
  rcases lt_or_gt_of_ne hz with h|h
  · rw [if_neg h.not_gt, Complex.arg_neg_eq_arg_add_pi_of_im_neg (by rwa [hi])]
    push_cast
    ring
  · rw [if_pos h, Complex.arg_neg_eq_arg_sub_pi_of_im_pos (by rwa [hi])]
    push_cast
    ring

lemma proj_shift {u : B → Three} {v : B → Pair} (hu : Continuous u)
    (hn : ∀ x, u x ≠ 0) (hy : ∀ x, (u x).2 = 0) (hw : Continuous w)
    (hw0 : ∀ x, w x ≠ 0) (k : ℤ)
    (hsl : ∀ x, -(u x).1 / w x ^ k ∈ Complex.slitPlane) :
    Shift w (fun x => (project (u x) (v x)).1) (fun x => (project (u x) (v x)).2) k := by
  have hc : Continuous (fun x => -(u x).1 / w x ^ k) :=
    hu.fst.neg.div (hw.zpow₀ k (fun x => Or.inl (hw0 x))) (fun x => zpow_ne_zero _ (hw0 x))
  have hl : Continuous (fun x => (Real.log (length3 (u x)) : ℂ)) :=
    Complex.continuous_ofReal.comp ((cont_length3.comp hu).log (fun x => (len_pos (hn x)).ne'))
  refine ⟨fun x => Complex.log (-(u x).1 / w x ^ k) + π * Complex.I -
    (Real.log (length3 (u x)) : ℂ), ((hc.clog hsl).add continuous_const).sub hl, ?_⟩
  intro x
  rw [Complex.exp_add, Complex.exp_sub, Complex.exp_add,
    Complex.exp_log (Complex.slitPlane_ne_zero (hsl x)), Complex.exp_pi_mul_I,
    Complex.exp_int_mul, Complex.exp_log (hw0 x), ← Complex.ofReal_exp,
    Real.exp_log (len_pos (hn x))]
  have h1 := project_fst (u x) (v x)
  rw [bot, hy, Complex.ofReal_zero, sub_zero] at h1
  have hx : (length3 (u x) : ℂ) ≠ 0 := by exact_mod_cast (len_pos (hn x)).ne'
  have hw' := zpow_ne_zero k (hw0 x)
  generalize w x ^ k = t at hw' ⊢
  field_simp
  linear_combination h1

/- View the two coordinates of a section as families of functions of b.
One is nonzero over the upper half of the a-space and the other over the lower.
At the two seams their indices differ by precisely the jump of the logarithm,
measured in full turns. Correcting both branches by these indices glues them. -/
set_option maxHeartbeats 800000 in
lemma log_from_spin [CompactSpace B] (hw : Continuous w) (hn : ∀ x, w x ≠ 0)
    {q : B × B → Three} (hq : Continuous q) (hq0 : ∀ x, q x ≠ 0)
    (hy : ∀ a b, (q (a,b)).2 = (w a).im)
    (hsl : ∀ a, (w a).im = 0 → ∀ b,
      -(q (a,b)).1 / w b ^ (if 0 < (w a).re then (1 : ℤ) else 0) ∈ Complex.slitPlane)
    (hs : spin q) : Logs w := by
  by_contra ho
  obtain ⟨v,hv,hp⟩ := hs
  let F := fun x => project (q x) (v x)
  have hF : Continuous F := cont_project hq hv
  let i := fun a => index w (fun b => (F (a,b)).1)
  let j := fun a => index w (fun b => (F (a,b)).2)
  have hplus (a) (ha : 0 ≤ (w a).im) (b) : (F (a,b)).1 ≠ 0 :=
    first_ne (hq0 _) (hp _) (by rwa [hy])
  have hminus (a) (ha : (w a).im ≤ 0) (b) : (F (a,b)).2 ≠ 0 :=
    second_ne (hq0 _) (hp _) (by rwa [hy])
  have hc : Continuous (fun x => (w x).im) := Complex.continuous_im.comp hw
  let l := fun a => upper (w a) + (i a : ℂ) * tau
  let r := fun a => lower (w a) + (j a : ℂ) * tau
  have hl : ContinuousOn l {a | 0 ≤ (w a).im} := by
    intro a ha
    have hi : ∀ᶠ x in 𝓝 a, i x = i a := index_near hw hn ho hF.fst a (hplus a ha)
    have hd : -(Complex.I * w a) ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]
      simp
      change 0 ≤ (w a).im at ha
      exact (ha.eq_or_lt.imp (fun h => fun h' => hn a (Complex.ext h' h.symm)) id).symm
    have h1 : ContinuousAt (fun x => upper (w x) + (i a : ℂ) * tau) a :=
      (((continuous_const.mul hw).neg.continuousAt.clog hd).add continuousAt_const).add
        continuousAt_const
    exact (h1.congr (hi.mono fun x hx => by simp [l,hx])).continuousWithinAt
  have hr : ContinuousOn r {a | (w a).im ≤ 0} := by
    intro a ha
    have hj : ∀ᶠ x in 𝓝 a, j x = j a := index_near hw hn ho hF.snd a (hminus a ha)
    have hd : Complex.I * w a ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]
      simp
      change (w a).im ≤ 0 at ha
      exact (ha.eq_or_lt.imp (fun h => fun h' => hn a (Complex.ext h' h)) id).symm
    have h1 : ContinuousAt (fun x => lower (w x) + (j a : ℂ) * tau) a :=
      ((((continuous_const.mul hw).continuousAt.clog hd).sub continuousAt_const).add
        continuousAt_const).add continuousAt_const
    exact (h1.congr (hj.mono fun x hx => by simp [r,hx])).continuousWithinAt
  have he (a) (ha : 0 = (w a).im) : l a = r a := by
    have hshift : i a = (if 0 < (w a).re then 1 else 0) + j a :=
      index_shift hw hn ho (hplus a ha.le)
        (proj_shift (v := fun b => v (a,b)) (u := fun b => q (a,b))
          (hq.comp (continuous_const.prodMk continuous_id)) (fun b => hq0 _)
          (fun b => (hy a b).trans ha.symm) hw hn _ (hsl a ha.symm))
    have hne : (w a).re ≠ 0 := fun h => hn a (Complex.ext h ha.symm)
    unfold l r
    rw [hshift, ← seam_eq hne]
    split_ifs <;> push_cast <;> ring
  apply ho
  refine ⟨_, continuous_if_le continuous_const hc hl hr he, fun a => ?_⟩
  split
  · unfold l
    rw [Complex.exp_add, exp_upper (hn a),
      tau, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  · unfold r
    rw [Complex.exp_add, exp_lower (hn a),
      tau, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/- The thickened circle and a child inside it. In the angular cover the child
has central curve (cos t, sin t, cos t * sin t). The next translate is shifted
by 3/2 in the first coordinate. At their two projected crossings, the sign of
the height difference agrees with the sign of the imaginary coordinate. -/
def torus : Set Three := {x | (99/100 : ℝ) ≤ ‖x.1‖ ∧ ‖x.1‖ ≤ 101/100 ∧ |x.2| ≤ 1}

lemma torus_compact : IsCompact torus := by
  refine (isCompact_closedBall (0 : Three) 2).of_isClosed_subset ?_ ?_
  · exact (isClosed_le continuous_const continuous_fst.norm).inter
      ((isClosed_le continuous_fst.norm continuous_const).inter
        (isClosed_le continuous_snd.abs continuous_const))
  · rintro x ⟨_,h1,h2⟩
    rw [mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs]
    exact max_le (by linarith) (by linarith)

lemma torus_nz {x : Three} (h : x ∈ torus) : x.1 ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) h.1)

lemma tr_bounds {x : Three} (h : x ∈ torus) :
    |x.1.re| ≤ 101/100 ∧ |x.1.im| ≤ 101/100 ∧ |x.2| ≤ 1 :=
  ⟨(Complex.abs_re_le_norm _).trans h.2.1, (Complex.abs_im_le_norm _).trans h.2.1, h.2.2⟩

lemma tr_square {x : Three} (h : x ∈ torus) :
    98/100 ≤ x.1.re^2 + x.1.im^2 ∧ x.1.re^2 + x.1.im^2 ≤ 103/100 := by
  have h1 := Complex.sq_norm_sub_sq_re x.1
  constructor <;> nlinarith [h.1, h.2.1]

def ht (x : Three) := x.1.re * x.1.im + x.2 / 100

lemma height_bound {x : Three} (h : x ∈ torus) : |ht x| ≤ 2 := by
  obtain ⟨h1,h2,h3⟩ := tr_bounds h
  unfold ht
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0:ℝ)<100)]
  nlinarith [abs_nonneg x.1.re, abs_nonneg x.1.im]

lemma crossing {x y : Three} (hx : x ∈ torus) (hy : y ∈ torus)
    (h : x.1 - y.1 - (3/2 : ℂ) = 0) :
    0 < x.1.im * (ht x - ht y) := by
  have hre : x.1.re - y.1.re = 3/2 := by
    simpa using congrArg Complex.re (sub_eq_zero.mp h)
  have him : x.1.im = y.1.im := by simpa [sub_eq_zero] using congrArg Complex.im (sub_eq_zero.mp h)
  obtain ⟨lx,ux⟩ := tr_square hx
  obtain ⟨ly,uy⟩ := tr_square hy
  rw [← him] at ly uy
  have hx2 : x.1.re ≤ 4/5 := by
    have he : y.1.re = x.1.re - 3/2 := by linarith
    rw [he] at ly
    nlinarith
  have hx1 : 7/10 ≤ x.1.re := by
    have he : y.1.re = x.1.re - 3/2 := by linarith
    rw [he] at uy
    nlinarith
  have hi : 1/4 < x.1.im ^ 2 := by nlinarith
  have hix := abs_le.mp (tr_bounds hx).2.1
  have hr := abs_le.mp hx.2.2
  have hs := abs_le.mp hy.2.2
  have hmul (z : ℝ) (hz : |z| ≤ 1) : |x.1.im * z| ≤ 2 := by
    rw [abs_mul]
    nlinarith [(tr_bounds hx).2.1, abs_nonneg x.1.im, abs_nonneg z]
  have hmain : ht x - ht y = 3/2*x.1.im + (x.2 - y.2)/100 := by
    unfold ht
    rw [← him, show y.1.re = x.1.re - 3/2 by linarith]
    ring
  rw [hmain]
  linarith [(abs_le.mp (hmul x.2 hx.2.2)).1,(abs_le.mp (hmul y.2 hy.2.2)).2]

lemma crossing_seam {x y : Three} (hx : x ∈ torus) (hy : y ∈ torus)
    (h : x.1.im = 0) :
    -(x.1 - y.1 - (3/2 : ℂ)) / y.1 ^ (if 0 < x.1.re then (1 : ℤ) else 0) ∈
      Complex.slitPlane := by
  apply Complex.mem_slitPlane_iff.mpr
  left
  split
  · rename_i hpos
    rw [zpow_one, Complex.div_re, ← add_div]
    apply div_pos _ (Complex.normSq_pos.mpr (torus_nz hy))
    simp [h]
    have hh : 9/10 ≤ x.1.re := by nlinarith [(tr_square hx).1]
    have hy' := (abs_le.mp (tr_bounds hy).1).1
    have hdx := (abs_le.mp (tr_bounds hx).1).2
    nlinarith [(tr_square hy).1]
  · rename_i hneg
    simp
    linarith [(abs_le.mp (tr_bounds hy).1).1]

def freq := 4 * Real.pi / 3

lemma freq_pos : 0 < freq := by unfold freq; positivity

def radians (t : ℝ) := ((freq * t : ℝ) : ℂ) * Complex.I

def wind (x : Three) : Three :=
  (((1 + x.1.im / 1000 : ℝ) : ℂ) * Complex.exp (radians x.1.re), x.2 / 10)

def child (x : Three) := wind (x.1, ht x)

lemma wind_norm {x : Three} (hx : 0 ≤ 1 + x.1.im / 1000) :
    ‖(wind x).1‖ = 1 + x.1.im / 1000 := by
  unfold wind
  dsimp only
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx, Complex.norm_exp]
  simp [radians]

lemma inner_tr {x : Three} (hl : 99/100 < ‖x.1‖) (hu : ‖x.1‖ < 101/100)
    (h : |x.2| < 1) : x ∈ interior torus := by
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [continuous_fst.norm.continuousAt.eventually (lt_mem_nhds hl),
    continuous_fst.norm.continuousAt.eventually (gt_mem_nhds hu),
    continuous_snd.abs.continuousAt.eventually (gt_mem_nhds h)] with y h1 h2 h3
  exact ⟨le_of_lt h1, le_of_lt h2, le_of_lt h3⟩

lemma child_inner {x : Three} (hx : x ∈ torus) : child x ∈ interior torus := by
  have hi := abs_le.mp (tr_bounds hx).2.1
  have hn : ‖(child x).1‖ = 1 + x.1.im/1000 :=
    wind_norm (x := (x.1, ht x)) (by dsimp; linarith)
  apply inner_tr (by linarith [hi.1]) (by linarith [hi.2])
  change |ht x / 10| < 1
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<10)]
  linarith [height_bound hx]

lemma child_maps : MapsTo child torus torus := fun _ hx => interior_subset (child_inner hx)

lemma cont_child : ContDiff ℝ ∞ child := by
  change ContDiff ℝ ∞ (fun x : Three =>
    (Complex.ofRealCLM (1 + Complex.imCLM x.1 / 1000) *
      Complex.exp (Complex.ofRealCLM (freq * Complex.reCLM x.1) * Complex.I),
     (Complex.reCLM x.1 * Complex.imCLM x.1 + x.2 / 100) / 10))
  fun_prop

def naturalLog (x : Three) :=
  (Real.log (1 + x.1.im/1000) : ℂ) + radians x.1.re

lemma natExp {x : Three} (hx : x ∈ torus) :
    Complex.exp (naturalLog x) = (child x).1 := by
  have hi := (abs_le.mp (tr_bounds hx).2.1).1
  rw [naturalLog, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (by linarith)]
  rfl

lemma natCont : ContinuousOn naturalLog torus := by
  have h : Continuous (fun x : Three => 1 + x.1.im / 1000) := by fun_prop
  apply ContinuousOn.add
  · exact Complex.continuous_ofReal.comp_continuousOn (h.continuousOn.log (fun x hx => by
      have hi := (abs_le.mp (tr_bounds hx).2.1).1
      linarith))
  · unfold radians
    fun_prop

lemma child_inj : InjOn child torus := by
  have rel {x y : Three} (hx : x ∈ torus) (hy : y ∈ torus) (h : child x = child y) :
      x.1.im = y.1.im ∧ ht x = ht y ∧ x.1.re ≤ y.1.re := by
    have he := (natExp hx).trans ((congrArg Prod.fst h).trans (natExp hy).symm)
    have h1 : ht x = ht y := by
      have ht' : ht x / 10 = ht y / 10 := congrArg Prod.snd h
      linarith
    have im (z : Three) (hz : z ∈ torus) : ‖(child z).1‖ = 1 + z.1.im/1000 :=
      wind_norm (x := (z.1,ht z)) (by dsimp; linarith [(abs_le.mp (tr_bounds hz).2.1).1])
    have hi : x.1.im = y.1.im := by
      have h2 := im x hx
      rw [h, im y hy] at h2
      linarith
    refine ⟨hi,h1,?_⟩
    obtain ⟨n,hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp he
    have hh := congrArg Complex.im hn
    simp [naturalLog, radians, freq] at hh
    have hreal : x.1.re = y.1.re + n*(3/2 : ℝ) := by
      apply mul_left_cancel₀ Real.pi_ne_zero
      linarith
    by_contra! hlt
    have hn0 : (0 : ℝ) < n := by linarith
    have hn2 : (n : ℝ) < 2 := by
      linarith [(abs_le.mp (tr_bounds hx).1).2, (abs_le.mp (tr_bounds hy).1).1]
    have hn' : n = 1 := by
      have h' : 0 < n := by exact_mod_cast hn0
      have h'' : n < 2 := by exact_mod_cast hn2
      omega
    rw [hn'] at hreal
    norm_num at hreal
    have heq : x.1 - y.1 - (3/2 : ℂ) = 0 := by
      apply Complex.ext <;> simp <;> linarith
    have := crossing hx hy heq
    rw [h1, sub_self, mul_zero] at this
    exact lt_irrefl _ this
  intro x hx y hy hxy
  obtain ⟨hi,hh,h1⟩ := rel hx hy hxy
  have h2 := (rel hy hx hxy.symm).2.2
  have h3 := Complex.ext (le_antisymm h1 h2) hi
  refine Prod.ext h3 ?_
  unfold ht at hh
  rw [h3] at hh
  linarith

def unwind (l : ℂ) (z : Three) : Three :=
  (((l.im / freq : ℝ) : ℂ) + (((‖z.1‖ - 1)*1000 : ℝ) : ℂ) * Complex.I, z.2 * 10)

lemma wind_unwind {z : Three} {l : ℂ} (h : Complex.exp l = z.1) :
    wind (unwind l z) = z := by
  apply Prod.ext
  · have h1 : ‖z.1‖ = Real.exp l.re := by rw [← h, Complex.norm_exp]
    have h2 : (unwind l z).1.re = l.im / freq := by simp [unwind]
    have h3 : 1 + (unwind l z).1.im / 1000 = ‖z.1‖ := by simp [unwind]
    change ((1 + (unwind l z).1.im/1000 : ℝ) : ℂ) *
      Complex.exp (radians (unwind l z).1.re) = _
    rw [h3, h2, h1, Complex.ofReal_exp, ← Complex.exp_add, radians,
      mul_div_cancel₀ _ freq_pos.ne', Complex.re_add_im, h]
  · change z.2 * 10 / 10 = z.2
    ring

lemma unwind_child {x : Three} (hx : x ∈ torus) :
    unwind (naturalLog x) (child x) = (x.1, ht x) := by
  have hn : ‖(child x).1‖ = 1 + x.1.im/1000 :=
    wind_norm (x := (x.1,ht x)) (by dsimp; linarith [(abs_le.mp (tr_bounds hx).2.1).1])
  apply Prod.ext
  · apply Complex.ext
    · simp [unwind,naturalLog,radians, mul_div_cancel_left₀ _ freq_pos.ne']
    · simp [unwind,hn]
  · change ht x / 10 * 10 = ht x
    ring

lemma cont_wind : ContDiff ℝ ∞ wind := by
  change ContDiff ℝ ∞ (fun x : Three =>
    (Complex.ofRealCLM (1 + Complex.imCLM x.1 / 1000) *
      Complex.exp (Complex.ofRealCLM (freq * Complex.reCLM x.1) * Complex.I), x.2/10))
  fun_prop

lemma cont_unwind : Continuous (fun x : ℂ × Three => unwind x.1 x.2) := by
  unfold unwind
  fun_prop

def unchild (z : Three) : Three :=
  (z.1, (z.2 - z.1.re * z.1.im) * 100)

lemma unchild_ht (x : Three) : unchild (x.1,ht x) = x := by
  refine Prod.ext rfl ?_
  change (ht x - x.1.re * x.1.im)*100 = x.2
  unfold ht
  ring

lemma child_unchild (x : Three) : child (unchild x) = wind x := by
  unfold child
  congr 1
  refine Prod.ext rfl ?_
  unfold ht unchild
  dsimp
  ring

lemma local_wind {p : Three} {l : ℂ} (he : Complex.exp l = p.1) :
    ∃ a : Three → Three, ContDiffAt ℝ ∞ a p ∧ a p = unwind l p ∧
      ∀ᶠ y in 𝓝 p, wind (a y) = y := by
  let m := fun x : Three => x.1 / p.1
  have hp : p.1 ≠ 0 := he ▸ Complex.exp_ne_zero _
  have hm : m p = 1 := div_self hp
  have cm : ContDiff ℝ ∞ m := by unfold m; fun_prop
  have hs : m p ∈ Complex.slitPlane := by simp [hm]
  let L := fun x => Complex.log (m x) + l
  have cl : ContDiffAt ℝ ∞ L p := by
    have cl' : ContDiffAt ℝ ∞ Complex.log (m p) :=
      ((analyticAt_clog hs).restrictScalars (𝕜 := ℝ)).contDiffAt
    exact (cl'.comp _ cm.contDiffAt).add contDiffAt_const
  refine ⟨fun x => unwind (L x) x, ?_, by simp [L,hm], ?_⟩
  · have hnorm : ContDiffAt ℝ ∞ (fun x : Three => ‖x.1‖) p :=
      contDiffAt_fst.norm ℝ hp
    change ContDiffAt ℝ ∞ (fun x : Three =>
      (Complex.ofRealCLM (Complex.imCLM (L x) / freq) +
        Complex.ofRealCLM ((‖x.1‖-1)*1000) * Complex.I, x.2*10)) p
    fun_prop
  · filter_upwards [cm.continuous.continuousAt.eventually
      (Complex.isOpen_slitPlane.mem_nhds hs)] with y hy
    apply wind_unwind
    rw [show L y = _ + l from rfl, Complex.exp_add,
      Complex.exp_log (Complex.slitPlane_ne_zero hy), he]
    exact div_mul_cancel₀ _ hp

def RegularAt (J : Three → Three) (x : Three) : Prop :=
  ∃ a : Three → Three, ContDiffAt ℝ ∞ a (J x) ∧ a (J x) = x ∧
    ∀ᶠ y in 𝓝 (J x), J (a y) = y

lemma child_regular {x : Three} (hx : x ∈ torus) : RegularAt child x := by
  obtain ⟨a,ha,he,hi⟩ := local_wind (natExp hx)
  have hc : ContDiff ℝ ∞ unchild := by
    change ContDiff ℝ ∞ (fun z : Three => (z.1, (z.2 - Complex.reCLM z.1 * Complex.imCLM z.1)*100))
    fun_prop
  refine ⟨unchild ∘ a, hc.contDiffAt.comp _ ha, ?_, ?_⟩
  · rw [comp_apply, he, unwind_child hx, unchild_ht]
  · filter_upwards [hi] with y hy
    rw [comp_apply, child_unchild, hy]

lemma iter_regular (n : ℕ) {x : Three} (hx : x ∈ torus) : RegularAt (child^[n]) x := by
  induction n with
  | zero => exact ⟨id,contDiffAt_id,rfl,Eventually.of_forall fun y => rfl⟩
  | succ n ih =>
    obtain ⟨a,ha,he,hi⟩ := ih
    obtain ⟨b,hb,hb',hb''⟩ := child_regular (child_maps.iterate n hx)
    rw [iterate_succ']
    have hab : ContDiffAt ℝ ∞ a (b (child (child^[n] x))) := by rwa [hb']
    refine ⟨a ∘ b, hab.comp _ hb, by simp [hb',he], ?_⟩
    have hhi : ∀ᶠ y in 𝓝 (b (child (child^[n] x))), child^[n] (a y) = y := by rwa [hb']
    filter_upwards [hb.continuousAt.eventually hhi,hb''] with y hy hy'
    simp only [comp_apply,hy,hy']

lemma RegularAt.image_mem {J : Three → Three} {x : Three} (h : RegularAt J x)
    {s : Set Three} (hs : s ∈ 𝓝 x) : J '' s ∈ 𝓝 (J x) := by
  obtain ⟨a,ha,he,hi⟩ := h
  rw [← he] at hs
  filter_upwards [ha.continuousAt.preimage_mem_nhds hs,hi] with y hy hy'
  exact ⟨a y, hy, hy'⟩

def stage (n : ℕ) := child^[n] '' torus

lemma iter_inj (k : ℕ) : InjOn (child^[k]) torus :=
  child_inj.iterate child_maps k

lemma stage_compact (k : ℕ) : IsCompact (stage k) :=
  torus_compact.image (cont_child.continuous.iterate k)

lemma child_interior (k : ℕ) {x : Three} (hx : x ∈ torus) :
    child^[k+1] x ∈ interior (stage k) := by
  rw [iterate_succ_apply]
  exact mem_interior_iff_mem_nhds.mpr ((iter_regular k (child_maps hx)).image_mem
    (mem_interior_iff_mem_nhds.mp (child_inner hx)))

lemma stage_nested (k : ℕ) : stage (k+1) ⊆ interior (stage k) := by
  rintro _ ⟨x,hx,rfl⟩
  exact child_interior k hx

lemma stage_anti : Antitone stage :=
  antitone_nat_of_succ_le fun k => (stage_nested k).trans interior_subset

lemma logs_of_contractible [ContractibleSpace B] {z : B → ℂ}
    (hz : Continuous z) (hn : ∀ b, z b ≠ 0) : Logs z := by
  obtain ⟨b,⟨H⟩⟩ := id_nullhomotopic B
  let h := H.symm
  let F : C(unitInterval × B, {z : ℂ // z ≠ 0}) :=
    ⟨fun x => ⟨z (h x), hn _⟩, (hz.comp h.continuous).subtype_mk _⟩
  let g := ContinuousMap.const B (Complex.log (z b))
  have he (a) : F (0,a) = (⟨Complex.exp (g a), Complex.exp_ne_zero _⟩ :
      {z : ℂ // z ≠ 0}) := by
    apply Subtype.ext
    change z (h (0,a)) = Complex.exp (Complex.log (z b))
    rw [h.apply_zero, Complex.exp_log (hn b)]
    rfl
  let L := Complex.isCoveringMap_exp.liftHomotopy F g he
  refine ⟨fun a => L (1,a), L.continuous.comp (continuous_const.prodMk continuous_id), ?_⟩
  intro a
  have hl := congrFun (Complex.isCoveringMap_exp.liftHomotopy_lifts F g he) (1,a)
  have hval : Complex.exp (L (1,a)) = z (h (1,a)) := congrArg Subtype.val hl
  rwa [h.apply_one] at hval

lemma no_torus_logs : ¬ Logs (fun b : torus => b.val.1) := by
  rintro ⟨L,hL,h⟩
  let c := fun t : ℝ => (Complex.exp (t * Complex.I), (0:ℝ))
  have cm (t) : c t ∈ torus := by norm_num [torus,c,Complex.norm_exp]
  let k := fun t => (⟨c t, cm t⟩ : torus)
  have ck : Continuous k := by unfold k c; fun_prop
  let r := fun t : ℝ => L (k t) - t * Complex.I
  have cr : Continuous r := (hL.comp ck).sub (by fun_prop)
  have hr (t) : Complex.exp (r t) = 1 := by
    rw [show r t = _ - _ from rfl, Complex.exp_sub, h]
    exact div_self (Complex.exp_ne_zero _)
  have e := Complex.isCoveringMap_exp.const_of_comp cr
    (fun a b => Subtype.ext ((hr a).trans (hr b).symm)) (2*π) 0
  have ke : k (2*π) = k 0 := by
    apply Subtype.ext
    simp [k,c, Complex.exp_two_pi_mul_I]
  have e' := congrArg Complex.im e
  simp [r,ke] at e'

lemma cont_ht : Continuous ht := by unfold ht; fun_prop

variable {A : Type} [TopologicalSpace A]

lemma spin_of_contractible [CompactSpace B] [ContractibleSpace A] {q : A × B → Three}
    (hq : Continuous q) (hn : ∀ y, q y ≠ 0)
    (i : B → A) (hi : Continuous i) (a : A) (hs : spin (fun x => q (a,x))) :
    spin (fun x : B × B => q (i x.1,x.2)) := by
  obtain ⟨b,⟨F⟩⟩ := id_nullhomotopic A
  have hb := spin_transport hq hn a b hs
  let Q := fun x : unitInterval × B × B => q (F (x.1,i x.2.1), x.2.2)
  have cQ : Continuous Q := by unfold Q; fun_prop
  have sQ : spin (fun x => Q (1,x)) := by
    simpa [Q, Function.comp_def] using (hb.comp (continuous_snd (X := B) (Y := B)))
  simpa [Q] using spin_transport cQ (fun _ => hn _) 1 0 sQ

/- The difference from the next translate never vanishes. Contracting the
first input gives a section, and the crossing estimate lets us deform the
vertical component to the imaginary coordinate. This yields a logarithm. -/
set_option maxHeartbeats 1000000 in
lemma linked_logs [CompactSpace B] [ContractibleSpace A]
    {x : B → Three} (cx : Continuous x) (hx : ∀ b, x b ∈ torus)
    {i : B → A} (hi : Continuous i)
    {U : A → Three} (cu : Continuous U) (hu : ∀ b, U (i b) = ((x b).1, ht (x b)))
    (hd : ∀ a b, U a ≠ ((x b).1 + 3/2, ht (x b))) :
    Logs (fun b => (x b).1) := by
  by_cases hpos : ∀ b, 0 < (x b).1.re
  · exact ⟨_, cx.fst.clog (fun b => Complex.mem_slitPlane_iff.mpr (.inl (hpos b))),
      fun b => Complex.exp_log (torus_nz (hx b))⟩
  push Not at hpos
  obtain ⟨b,hb⟩ := hpos
  let q := fun y : A × B => ((U y.1).1 - (x y.2).1 - 3/2, (U y.1).2 - ht (x y.2))
  have cq : Continuous q := by have := cont_ht; unfold q; fun_prop
  have hq (y) : q y ≠ 0 := by
    intro e
    apply hd y.1 y.2
    refine Prod.ext ?_ (sub_eq_zero.mp (congrArg Prod.snd e))
    have h : (U y.1).1 - (x y.2).1 - 3/2 = 0 := congrArg Prod.fst e
    linear_combination h
  have hs : spin (fun y => q (i b,y)) := by
    refine ⟨fun _ => (0,1),continuous_const,fun y e => ?_⟩
    have h := congrArg (fun z : Pair => z.1.re) e
    simp [project,q,hu] at h
    linarith [(abs_le.mp (tr_bounds (hx y)).1).1]
  have hl := spin_of_contractible cq hq i hi (i b) hs
  let R := fun y : unitInterval × B × B =>
    ((x y.2.1).1 - (x y.2.2).1 - (3/2:ℂ),
      (1 - (y.1:ℝ)) * (ht (x y.2.1) - ht (x y.2.2)) + y.1 * (x y.2.1).1.im)
  have cR : Continuous R := by have := cont_ht; unfold R; fun_prop
  have hR (y) : R y ≠ 0 := by
    rintro h
    have h' := crossing (hx y.2.1) (hx y.2.2) (congrArg Prod.fst h)
    have e : (1 - (y.1:ℝ)) * (ht (x y.2.1) - ht (x y.2.2)) +
        y.1 * (x y.2.1).1.im = 0 := congrArg Prod.snd h
    have hp : 0 < (x y.2.1).1.im ^ 2 := sq_pos_of_ne_zero
      (left_ne_zero_of_mul h'.ne')
    have h0 := y.1.property.1
    have h1 := y.1.property.2
    rcases h0.eq_or_lt with h0|h0
    · rw [← h0] at e
      simp at e
      rw [e,mul_zero] at h'
      exact lt_irrefl _ h'
    · have hh := mul_nonneg (sub_nonneg.mpr h1) h'.le
      nlinarith only [hh, mul_pos h0 hp, congrArg (fun t => (x y.2.1).1.im * t) e]
  have sR : spin (fun y => R (0,y)) := by simpa [R,q,hu] using hl
  have s1 := spin_transport cR hR 0 1 sR
  exact log_from_spin cx.fst (fun y => torus_nz (hx y))
    (cR.comp (continuous_const.prodMk continuous_id)) (fun y => hR (1,y))
    (by intros; simp [R]) (fun a h b => crossing_seam (hx a) (hx b) h) s1

lemma wind_shift (x : Three) : wind (x.1 + 3/2,ht x) = child x := by
  have e : radians (x.1.re + 3/2) = radians x.1.re + 2 * π * Complex.I := by
    unfold radians freq
    push_cast
    ring
  simp [child,wind,e,Complex.exp_add,Complex.exp_two_pi_mul_I]

abbrev Deck := Complex.exp ⁻¹' ({1} : Set ℂ)

lemma deck_discrete : DiscreteTopology Deck :=
  (Complex.isCoveringMapOn_exp 1 (by simp)).1

lemma logs_on_labels [CompactSpace B] [T2Space B] {z : B → ℂ}
    {d : B → Deck} (hd : Continuous d)
    (h : ∀ c, Logs (fun b : {b // d b = c} => z b.val)) : Logs z := by
  have := deck_discrete
  have he (c) : ∃ f : C(B,ℂ), ∀ b, d b = c → Complex.exp (f b) = z b := by
    obtain ⟨l,hl,h⟩ := h c
    have hc : IsClosed {b | d b = c} := isClosed_eq hd continuous_const
    obtain ⟨f,hf⟩ := ContinuousMap.exists_extension' hc.isClosedEmbedding_subtypeVal
      (⟨l,hl⟩ : C({b // d b = c},ℂ))
    refine ⟨f, fun b hb => ?_⟩
    have h' : f b = l ⟨b,hb⟩ := congrFun hf ⟨b,hb⟩
    rw [h']
    exact h _
  choose f hf using he
  exact ⟨fun b => f (d b) b,
    (continuous_of_discreteTopology (f := f) |>.comp hd).eval continuous_id,
    fun b => hf _ b rfl⟩

def traceAt (S : Set Three) (n : ℕ) : Set Three := torus ∩ (child^[n]) ⁻¹' S

lemma tr_compact {S : Set Three} (hs : IsCompact S) (n) :
    IsCompact (traceAt S n) := torus_compact.inter_right
      (hs.isClosed.preimage (cont_child.continuous.iterate n))

lemma wind_small {x : Three} (h1 : |x.1.im| ≤ 2) (h2 : |x.2| ≤ 2) :
    wind x ∈ interior torus := by
  have h := abs_le.mp h1
  have e := wind_norm (x := x) (by linarith)
  apply inner_tr (by rw [e]; linarith) (by rw [e]; linarith)
  change |x.2/10| < 1
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 10)]
  linarith

def damp (r : ℝ) (v : Three) : Three :=
  (((r * v.1.re : ℝ) : ℂ) + (v.1.im : ℂ) * Complex.I, v.2)

lemma damp_one (x : Three) : damp 1 x = x := by
  simp [damp]

lemma damp_shift {r : ℝ} {x v : Three} (hx : x ∈ torus)
    (h : damp r v = (x.1 + 3/2,ht x)) : r ≠ 0 ∧ |v.1.im| ≤ 2 ∧ |v.2| ≤ 2 := by
  have e : v.1.im = x.1.im := by simpa [damp] using congrArg (fun y => y.1.im) h
  have e' : v.2 = ht x := congrArg Prod.snd h
  rw [e,e']
  refine ⟨?_, by linarith [(tr_bounds hx).2.1], height_bound hx⟩
  rintro rfl
  have hr := congrArg (fun y => y.1.re) h
  simp [damp] at hr
  linarith [(abs_le.mp (tr_bounds hx).1).1]

set_option maxHeartbeats 800000 in
lemma extend_wind {S : Set Three} (hs : IsCompact S) {n : ℕ}
    {u : traceAt S n → Three} (hu : Continuous u) (hw : ∀ z, wind (u z) = z.val) :
    ∃ U : Three → Three, Continuous U ∧
    (∀ z, |(u z).1.im| ≤ 2 → |(u z).2| ≤ 2 → U (child^[n] z.val) = u z) ∧
    ∀ a ∈ S, ∀ x ∈ torus, U a = (x.1 + 3/2,ht x) →
      ∃ z : traceAt S n, z.val = child x ∧ U a = u z := by
  let J : traceAt S n → Three := fun z => child^[n] z.val
  have : CompactSpace (traceAt S n) := isCompact_iff_compactSpace.mp (tr_compact hs _)
  have cJ : Continuous J := (cont_child.continuous.iterate n).comp continuous_subtype_val
  have eJ : Topology.IsClosedEmbedding J := cJ.isClosedEmbedding
    (fun a b e => Subtype.ext (iter_inj n a.property.1 b.property.1 e))
  obtain ⟨v,hv⟩ := ContinuousMap.exists_extension' eJ (⟨u,hu⟩ : C(traceAt S n,Three))
  have ev (z) : v (J z) = u z := congrFun hv z
  let T := {z | |(u z).1.im| ≤ 2 ∧ |(u z).2| ≤ 2}
  have ct : IsClosed T := (isClosed_le (Complex.continuous_im.comp hu.fst).abs continuous_const).inter
    (isClosed_le hu.snd.abs continuous_const)
  have hi : Disjoint (interior (stage n))ᶜ (J '' T) := by
    apply disjoint_left.mpr
    rintro _ h ⟨z,hz,rfl⟩
    have hi := wind_small hz.1 hz.2
    rw [hw] at hi
    exact h (mem_interior_iff_mem_nhds.mpr ((iter_regular n z.property.1).image_mem
      (mem_interior_iff_mem_nhds.mp hi)))
  obtain ⟨χ,h0,h1,-⟩ := exists_continuous_zero_one_of_isClosed
    isOpen_interior.isClosed_compl (eJ.isClosedMap _ ct) hi
  let U := fun a => damp (χ a) (v a)
  have hU (z) (hz : z ∈ T) : U (J z) = u z := by
    have e : χ (J z) = 1 := h1 (mem_image_of_mem _ hz)
    rw [show U (J z) = damp _ _ from rfl, e, damp_one, ev]
  refine ⟨U,by unfold U damp; fun_prop,fun z h h' => hU z ⟨h,h'⟩,?_⟩
  intro a ha x hx e
  obtain ⟨hne,h1,h2⟩ := damp_shift (r := χ a) (v := v a) hx e
  have hi : a ∈ interior (stage n) := by by_contra h; exact hne (h0 h)
  obtain ⟨z,hz,rfl⟩ := interior_subset hi
  let b : traceAt S n := ⟨z,hz,ha⟩
  have hb : b ∈ T := by
    exact
      ⟨by rw [← ev]; exact h1,by rw [← ev]; exact h2⟩
  have eq := hU b hb
  refine ⟨b,?_,eq⟩
  rw [← hw b, ← eq]
  exact (congrArg wind e).trans (wind_shift x)

/- Pull S back to the nth torus. A chosen log on this trace differs on the
child from the explicit lift by a locally constant deck translation. Work
separately over each value of this translation, extending the lifted map to
all of S while missing the adjacent copy. Then glue the resulting logs. -/
set_option maxHeartbeats 1300000 in
lemma descend {S : Set Three} (hs : IsCompact S) [ContractibleSpace S] (n : ℕ)
    (h : Logs (fun z : traceAt S n => z.val.1)) :
    Logs (fun z : traceAt S (n+1) => z.val.1) := by
  obtain ⟨L,hL,eL⟩ := h
  let T := traceAt S (n+1)
  have : CompactSpace T := isCompact_iff_compactSpace.mp (tr_compact hs _)
  have hc (x : T) : child x.val ∈ traceAt S n :=
    ⟨child_maps x.property.1,x.property.2⟩
  let j := fun x : T => (⟨child x.val,hc x⟩ : traceAt S n)
  have cj : Continuous j := (cont_child.continuous.comp continuous_subtype_val).subtype_mk _
  let d := fun x : T => L (j x) - naturalLog x.val
  have cd : Continuous d := (hL.comp cj).sub
    (natCont.comp_continuous continuous_subtype_val (fun x => x.property.1))
  have dm (x) : d x ∈ Deck := by
    change Complex.exp (L (j x) - naturalLog x.val) = 1
    rw [Complex.exp_sub, eL, natExp x.property.1]
    exact div_self (torus_nz (hc x).1)
  let D := fun x => (⟨d x,dm x⟩ : Deck)
  have cD : Continuous D := cd.subtype_mk _
  apply logs_on_labels cD
  intro c
  let F := {x : T | D x = c}
  have := deck_discrete
  have : CompactSpace F := isCompact_iff_compactSpace.mp
    (isClosed_eq cD (continuous_const (y := c))).isCompact
  let x := fun b : F => b.val.val
  have cx : Continuous x := continuous_subtype_val.comp continuous_subtype_val
  have hx (b) : x b ∈ torus := b.val.property.1
  let u := fun z : traceAt S n => unwind (L z - c.val) z.val
  have cu : Continuous u := cont_unwind.comp
    ((hL.sub continuous_const).prodMk continuous_subtype_val)
  have hw (z) : wind (u z) = z.val := by
    apply wind_unwind
    rw [Complex.exp_sub,eL,show Complex.exp c.val = 1 from c.property,div_one]
  have hux (b : F) : u (j b.val) = ((x b).1,ht (x b)) := by
    have e : L (j b.val) - naturalLog (x b) = c.val := congrArg Subtype.val b.property
    unfold u
    rw [show L (j b.val) - c.val = naturalLog (x b) by linear_combination e]
    exact unwind_child (hx b)
  obtain ⟨U,cU,eU,eU'⟩ := extend_wind hs cu hw
  let i := fun b : F => (⟨child^[n+1] (x b),b.val.property.2⟩ : S)
  have ci : Continuous i := ((cont_child.continuous.iterate _).comp cx).subtype_mk _
  refine linked_logs (B := F) cx hx ci (cU.comp continuous_subtype_val) ?_ ?_
  · intro b
    refine (eU (j b.val) ?_ ?_).trans (hux b)
    · rw [hux]; dsimp; linarith [(tr_bounds (hx b)).2.1]
    · rw [hux]; exact height_bound (hx b)
  · intro a b e
    obtain ⟨z,hz,he⟩ := eU' a a.property (x b) (hx b) e
    have ez : z = j b.val := Subtype.ext hz
    rw [ez,hux] at he
    have h := congrArg (fun y => y.1.re) (he.symm.trans e)
    norm_num [x] at h

theorem no_container {S : Set Three} (hs : IsCompact S) (hts : S ⊆ torus)
    (k : ℕ) (hk : stage k ⊆ S) : ¬ ContractibleSpace S := by
  intro hS
  have hl (n) : Logs (fun z : traceAt S n => z.val.1) := by
    induction n with
    | zero =>
      obtain ⟨L,hL,e⟩ := logs_of_contractible (continuous_subtype_val (p := (· ∈ S))).fst
        (fun x => torus_nz (hts x.property))
      exact ⟨fun z => L ⟨z.val,z.property.2⟩,
        hL.comp (continuous_subtype_val.subtype_mk _),fun z => e _⟩
    | succ n ih => exact descend hs n ih
  have hh : traceAt S k = torus :=
    Subset.antisymm inter_subset_left fun x hx => ⟨hx,hk ⟨x,hx,rfl⟩⟩
  have := hl k
  rw [hh] at this
  exact no_torus_logs this

lemma wind_scale {x : Three} (hx : x ∈ torus) {t : ℝ} (ht' : t ∈ Icc (0:ℝ) 1) :
    wind (t • (x.1,ht x)) ∈ torus := by
  apply interior_subset
  apply wind_small
  · change |(t • x.1).im| ≤ 2
    rw [Complex.smul_im,smul_eq_mul,abs_mul,abs_of_nonneg ht'.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht'.2).trans
      (by linarith [(tr_bounds hx).2.1])
  · change |t * ht x| ≤ 2
    rw [abs_mul,abs_of_nonneg ht'.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht'.2).trans (height_bound hx)

lemma extend_coords (n : ℕ) :
    ∃ W : C(Three,Three), ∀ x ∈ torus, W (child^[n] x) = (x.1,ht x) := by
  have : CompactSpace torus := isCompact_iff_compactSpace.mp torus_compact
  let i : torus → Three := fun x => child^[n] x.val
  have ci : Continuous i := (cont_child.continuous.iterate n).comp continuous_subtype_val
  have ei := ci.isClosedEmbedding (fun a b e => Subtype.ext (iter_inj n a.property b.property e))
  let w : C(torus,Three) := ⟨fun x => (x.val.1,ht x.val),
    continuous_subtype_val.fst.prodMk (cont_ht.comp continuous_subtype_val)⟩
  obtain ⟨W,hW⟩ := ContinuousMap.exists_extension' ei w
  exact ⟨W, fun x hx => congrFun hW ⟨x,hx⟩⟩

/- Scaling in the angular cover contracts the next stage inside its parent.
Cut off the scaling away from the inner stages. The final map is constant on
the identified set and hence factors continuously through the quotient. -/
set_option maxHeartbeats 800000 in
lemma shrink_core {S : Set Three} (n : ℕ) (hk : stage n ⊆ S) :
    ∃ R : C(unitInterval × S,S), (∀ x, R (0,x) = x) ∧
      ∀ x y : S, x.val ∈ stage (n+2) → y.val ∈ stage (n+2) → R (1,x) = R (1,y) := by
  obtain ⟨W,hW⟩ := extend_coords (n+1)
  obtain ⟨χ,h0,h1,hχ⟩ := exists_continuous_zero_one_of_isClosed
    (isOpen_interior (s := stage (n+1))).isClosed_compl (stage_compact (n+2)).isClosed
    (disjoint_left.mpr fun _ hh h => hh (stage_nested (n+1) h))
  let J := child^[n] ∘ wind
  have cJ : Continuous J := (cont_child.continuous.iterate n).comp cont_wind.continuous
  let R := fun t : ℝ => fun y : Three =>
    J ((1 - t * χ y) • W y) + (y - J (W y))
  have eq (y) (hy : y ∈ stage (n+1)) : J (W y) = y := by
    obtain ⟨x,hx,rfl⟩ := hy
    rw [hW x hx]
    rfl
  have rm (z : unitInterval × S) : R z.1 z.2.val ∈ S := by
    let y := z.2.val
    by_cases hy : y ∈ stage (n+1)
    · have ht : 1 - (z.1 : ℝ) * χ y ∈ Icc (0:ℝ) 1 :=
        ⟨sub_nonneg.mpr (mul_le_one₀ z.1.property.2 (hχ y).1 (hχ y).2),
          sub_le_self _ (mul_nonneg z.1.property.1 (hχ y).1)⟩
      change J ((1 - (z.1:ℝ) * χ y) • W y) + (y - J (W y)) ∈ S
      rw [eq y hy,sub_self,add_zero]
      apply hk
      refine ⟨_, ?_,rfl⟩
      obtain ⟨x,hx,he⟩ := hy
      rw [show W y = (x.1,Linked.ht x) by rw [← he,hW x hx]]
      exact wind_scale hx ht
    · have e : χ z.2.val = 0 := h0 (fun h => hy (interior_subset h))
      simp [R,e]
  have cr : Continuous (fun z : unitInterval × S => R z.1 z.2.val) := by unfold R; fun_prop
  refine ⟨⟨_,cr.subtype_mk rm⟩,?_,?_⟩
  · intro x
    apply Subtype.ext
    change R 0 x.val = x.val
    simp [R]
  · have hh (x : S) (hx : x.val ∈ stage (n+2)) : R 1 x.val = J 0 := by
      have he : χ x.val = 1 := h1 hx
      simp [R,he,eq x.val (stage_anti (Nat.le_succ _) hx)]
    intro x y hx hy
    exact Subtype.ext ((hh x hx).trans (hh y hy).symm)

theorem no_quotient {S : Set Three} (hs : IsCompact S) (hts : S ⊆ torus)
    (k : ℕ) (hk : stage k ⊆ S) {Y : Type} [TopologicalSpace Y] [T2Space Y]
    (p : S → Y) (cp : Continuous p) (hp : Surjective p)
    (h : ∀ x y, p x = p y → x = y ∨ x.val ∈ stage (k+2) ∧ y.val ∈ stage (k+2)) :
    ¬ ContractibleSpace Y := by
  intro hY
  have : CompactSpace S := isCompact_iff_compactSpace.mp hs
  have hq := Topology.IsQuotientMap.of_surjective_continuous hp cp
  obtain ⟨R,h0,h1⟩ := shrink_core k hk
  choose s he using hp
  let r := fun y => R (1,s y)
  have er (x) : r (p x) = R (1,x) := by
    rcases h (s (p x)) x (he (p x)) with e|⟨ha,hb⟩
    · simp [r,e]
    · exact h1 _ _ ha hb
  have cr : Continuous r := by
    rw [hq.continuous_iff,show r ∘ p = fun x => R (1,x) from funext er]
    fun_prop
  let P : C(S,Y) := ⟨p,cp⟩
  let g : C(Y,S) := ⟨r,cr⟩
  have hR : (ContinuousMap.id S).Homotopic (g.comp P) :=
    ⟨{ toContinuousMap := R, map_zero_left := h0, map_one_left := fun x => (er x).symm }⟩
  obtain ⟨a,ha⟩ := ((id_nullhomotopic Y).comp_left P).comp_right g
  exact no_container hs hts k hk ((contractible_iff_id_nullhomotopic S).mpr ⟨a,hR.trans ha⟩)

end Linked
end

noncomputable section
namespace Linked

abbrev Four := Three × ℝ

def rad (n : ℕ) : ℝ := 1 / (n+1:ℝ)

lemma rad_pos (n) : 0 < rad n := by unfold rad; positivity

lemma rad_lim : Tendsto rad atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

lemma rad_strict : StrictAnti rad := by
  intro m n h
  exact one_div_lt_one_div_of_lt (by positivity : (0:ℝ) < m+1) (by exact_mod_cast Nat.succ_lt_succ h)

def block (n : ℕ) : Set Four := stage n ×ˢ Icc (-(rad n)) (rad n)
def kernel : Set Four := ⋂ n, block n

lemma block_compact (n) : IsCompact (block n) :=
  (stage_compact n).prod isCompact_Icc

lemma block_nested (n) : block (n+1) ⊆ interior (block n) := by
  intro x hx
  rw [block,interior_prod_eq,interior_Icc]
  have := rad_strict (Nat.lt_succ_self n)
  exact ⟨stage_nested n hx.1,lt_of_lt_of_le (neg_lt_neg this) hx.2.1,
    lt_of_le_of_lt hx.2.2 this⟩

lemma block_anti : Antitone block :=
  antitone_nat_of_succ_le fun n => (block_nested n).trans interior_subset

lemma kernel_sub (n) : kernel ⊆ block n := iInter_subset block n

lemma kernel_int (n) : kernel ⊆ interior (block n) :=
  (kernel_sub (n+1)).trans (block_nested n)

lemma kernel_compact : IsCompact kernel :=
  (block_compact 0).of_isClosed_subset
    (isClosed_iInter fun i => (block_compact i).isClosed) (kernel_sub 0)

lemma kernel_nonempty : kernel.Nonempty := by
  refine IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed _
    (fun n => block_anti (Nat.le_succ n)) ?_ (block_compact 0)
    (fun n => (block_compact n).isClosed)
  intro n
  have hp := rad_pos n
  have ht : ((1:ℂ),(0:ℝ)) ∈ torus := by norm_num [torus]
  exact ⟨(child^[n] (1,0), 0),⟨_,ht,rfl⟩,neg_nonpos.mpr hp.le,hp.le⟩

lemma kernel_height {x : Four} (hx : x ∈ kernel) : x.2 = 0 := by
  exact abs_eq_zero.mp (le_antisymm (ge_of_tendsto' rad_lim
    (fun n => abs_le.mpr (kernel_sub n hx).2)) (abs_nonneg _))

lemma block_inside {W : Set Four} (hW : IsOpen W) (h : kernel ⊆ W) :
    ∃ k, block k ⊆ W :=
  exists_subset_nhds_of_isCompact' block_anti.directed_ge block_compact
    (fun n => (block_compact n).isClosed) (fun _ hx => hW.mem_nhds (h hx))

def box : Set Four := {x | ‖x.1‖ < 3 ∧ |x.2| < 1/2}

lemma box_open : IsOpen box :=
  (isOpen_lt continuous_fst.norm continuous_const).inter
    (isOpen_lt continuous_snd.abs continuous_const)

lemma box_zero : (0:Four) ∈ box := by norm_num [box]

lemma box_shrink {x : Four} (hx : x ∈ box) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    t • x ∈ box := by
  change ‖t • x.1‖ < 3 ∧ |t*x.2| < 1/2
  rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg ht.1]
  exact ⟨lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ht.2) hx.1,
    lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) ht.2) hx.2⟩

lemma box_bound {x : Four} (hx : x ∈ box) :
    |x.1.1.re| < 3 ∧ |x.1.1.im| < 3 ∧ |x.1.2| < 3 := by
  have hz := lt_of_le_of_lt (norm_fst_le x.1) hx.1
  exact ⟨lt_of_le_of_lt (Complex.abs_re_le_norm _) hz,
    lt_of_le_of_lt (Complex.abs_im_le_norm _) hz,
    by rw [← Real.norm_eq_abs]; exact lt_of_le_of_lt (norm_snd_le x.1) hx.1⟩

lemma wind_box {x : Four} (hx : x ∈ box) :
    wind x.1 ∈ torus ∧ Complex.exp (naturalLog x.1) = (wind x.1).1 ∧
    unwind (naturalLog x.1) (wind x.1) = x.1 := by
  have hi := abs_lt.mp (box_bound hx).2.1
  have hp : 0 < 1 + x.1.1.im / 1000 := by linarith
  have e := wind_norm (x := x.1) hp.le
  refine ⟨⟨by linarith,by linarith,?_⟩,?_,?_⟩
  · change |x.1.2 / 10| ≤ 1
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 10)]
    linarith [(box_bound hx).2.2]
  · rw [naturalLog,Complex.exp_add,← Complex.ofReal_exp,Real.exp_log hp]
    rfl
  · apply Prod.ext
    · apply Complex.ext
      · simp [unwind,naturalLog,radians,mul_div_cancel_left₀ _ freq_pos.ne']
      · simp [unwind,e]
    · change x.1.2 / 10 * 10 = x.1.2
      ring

lemma angle_approx : ∃ L : Three → ℝ, ContDiff ℝ ∞ L ∧
    ∀ x ∈ torus, |L (child x) - x.1.re| < 1/2 := by
  have : CompactSpace torus := isCompact_iff_compactSpace.mp torus_compact
  let i := fun x : torus => child x.val
  have ci : Continuous i := cont_child.continuous.comp continuous_subtype_val
  have ei := ci.isClosedEmbedding (fun a b e => Subtype.ext (child_inj a.property b.property e))
  let f : C(torus,ℝ) := ⟨fun x => x.val.1.re,
    Complex.continuous_re.comp continuous_subtype_val.fst⟩
  obtain ⟨l,hl⟩ := ContinuousMap.exists_extension' ei f
  obtain ⟨L,hL,ha,-⟩ := l.continuous.exists_contDiff_approx ⊤
    (ε := fun _ => 1/2) continuous_const (fun _ => by norm_num)
  refine ⟨L,hL,fun x hx => ?_⟩
  have e : l (child x) = x.1.re := congrFun hl ⟨x,hx⟩
  rw [← e,← Real.dist_eq]
  exact ha _

/- In dimension four, use the extra coordinate to distinguish successive
angular sheets. L approximates the lifted angle on the child, so the chart
contains the collapsed set while its whole image fits in the chosen block. -/
def place (n : ℕ) (L : Three → ℝ) (r : ℝ) (x : Four) : Four :=
  (child^[n] (wind x.1), r * (x.2 + x.1.1.re - L (wind x.1)))

lemma smooth_iter {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → E}
    (hf : ContDiff ℝ ∞ f) (n : ℕ) : ContDiff ℝ ∞ (f^[n]) := by
  induction n with
  | zero => exact contDiff_id
  | succ n ih => exact ih.comp hf

lemma cont_place {L : Three → ℝ} (hL : ContDiff ℝ ∞ L) (n : ℕ) (r : ℝ) :
    ContDiff ℝ ∞ (place n L r) := by
  have hi := smooth_iter cont_child n
  have hw := cont_wind
  change ContDiff ℝ ∞ (fun x : Four =>
    (child^[n] (wind x.1), r * (x.2 + Complex.reCLM x.1.1 - L (wind x.1))))
  fun_prop

lemma place_inj (n : ℕ) (L : Three → ℝ) {r : ℝ} (hr : r ≠ 0) :
    InjOn (place n L r) box := by
  intro x hx y hy e
  obtain ⟨tx,ex,ux⟩ := wind_box hx
  obtain ⟨ty,ey,uy⟩ := wind_box hy
  have eq := iter_inj n tx ty (congrArg Prod.fst e)
  have h2 : x.2 + x.1.1.re - L (wind x.1) = y.2 + y.1.1.re - L (wind y.1) :=
    mul_left_cancel₀ hr (congrArg Prod.snd e)
  rw [eq] at h2
  obtain ⟨k,hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp (ex.trans (eq ▸ ey.symm))
  have hh := congrArg Complex.im hk
  simp [naturalLog,radians,freq] at hh
  have ha : x.1.1.re = y.1.1.re + k * (3/2 : ℝ) := by
    apply mul_left_cancel₀ Real.pi_ne_zero
    linarith
  have h1 := abs_lt.mp hx.2
  have h3 := abs_lt.mp hy.2
  have hb : (-1:ℝ) < k ∧ (k:ℝ) < 1 := by constructor <;> linarith
  have hi : (-1:ℤ) < k ∧ k < 1 := by exact_mod_cast hb
  have hk0 : k = 0 := by omega
  simp [hk0] at hk ha
  apply Prod.ext
  · rw [← ux,hk,eq,uy]
  · linarith

lemma place_regular {L : Three → ℝ} (hL : ContDiff ℝ ∞ L)
    (n : ℕ) {r : ℝ} (hr : r ≠ 0) {x : Four} (hx : x ∈ box) :
    ∃ a : Four → Four, ContDiffAt ℝ ∞ a (place n L r x) ∧ a (place n L r x) = x ∧
      ∀ᶠ y in 𝓝 (place n L r x), place n L r (a y) = y := by
  obtain ⟨tx,ex,ux⟩ := wind_box hx
  obtain ⟨b,hb,eb,ib⟩ := local_wind ex
  obtain ⟨c,hc,ec,ic⟩ := iter_regular n tx
  let p := place n L r x
  let w := fun z : Four => c z.1
  let u := b ∘ w
  have cw : ContDiffAt ℝ ∞ w p := hc.comp p contDiffAt_fst
  have ew : w p = wind x.1 := ec
  have cu : ContDiffAt ℝ ∞ u p := (show ContDiffAt ℝ ∞ b (w p) by rwa [ew]).comp _ cw
  have eu : u p = x.1 := by rw [show u p = b (w p) from rfl,ew,eb,ux]
  let a := fun z : Four => (u z, z.2 / r - (u z).1.re + L (w z))
  refine ⟨a,?_,?_,?_⟩
  · change ContDiffAt ℝ ∞ (fun z : Four =>
      (u z,z.2 / r - Complex.reCLM (u z).1 + L (w z))) p
    fun_prop
  · change (u p,p.2 / r - (u p).1.re + L (w p)) = x
    rw [eu,ew]
    refine Prod.ext rfl ?_
    change r * (x.2 + x.1.1.re - L (wind x.1)) / r - x.1.1.re + L (wind x.1) = x.2
    rw [mul_div_cancel_left₀ _ hr]
    ring
  · rw [← ew] at ib
    have ic' : ∀ᶠ z in 𝓝 p, child^[n] (w z) = z.1 :=
      (continuous_fst.continuousAt (x := p)).eventually ic
    filter_upwards [cw.continuousAt.eventually ib,ic'] with y hy hy'
    have e : wind (u y) = w y := hy
    change (child^[n] (wind (u y)),r * (y.2 / r - (u y).1.re + L (w y)
        + (u y).1.re - L (wind (u y)))) = y
    rw [e,hy']
    refine Prod.ext rfl ?_
    dsimp
    field_simp
    ring

structure Chart (C : Four → Four) : Prop where
  smooth : ContDiff ℝ ∞ C
  inj : InjOn C box
  regular : ∀ x ∈ box, ∃ a : Four → Four, ContDiffAt ℝ ∞ a (C x) ∧ a (C x) = x ∧
    ∀ᶠ y in 𝓝 (C x), C (a y) = y

lemma Chart.local_inv {C : Four → Four} (hc : Chart C) {y} (hy : y ∈ C '' box) :
    C '' box ∈ 𝓝 y ∧ ContDiffAt ℝ ∞ (invFunOn C box) y := by
  obtain ⟨x,hx,rfl⟩ := hy
  obtain ⟨a,ha,ea,ia⟩ := hc.regular x hx
  have hm := ha.continuousAt.eventually
    (box_open.mem_nhds (show a (C x) ∈ box by rwa [ea]))
  constructor
  · filter_upwards [hm,ia] with y hh he
    exact ⟨a y,hh,he⟩
  · apply ha.congr_of_eventuallyEq
    filter_upwards [hm,ia] with y hh he
    have hy : y ∈ C '' box := ⟨_,hh,he⟩
    exact hc.inj (invFunOn_mem hy) hh ((invFunOn_eq hy).trans he.symm)

set_option maxHeartbeats 800000 in
lemma chart_in (n : ℕ) : ∃ C, Chart C ∧ kernel ⊆ C '' box ∧ C '' box ⊆ block n := by
  obtain ⟨L,hL,ha⟩ := angle_approx
  obtain ⟨A,hA⟩ := torus_compact.exists_bound_of_continuousOn hL.continuous.continuousOn
  let r := rad n / (4 + |A|)
  have hp : 0 < r := div_pos (rad_pos _) (by positivity)
  refine ⟨place n L r, ⟨cont_place hL _ _, place_inj _ _ hp.ne',
    fun _ hx => place_regular hL n hp.ne' hx⟩,?_,?_⟩
  · intro p hp'
    obtain ⟨x,hx,he⟩ := (kernel_sub (n+1) hp').1
    refine ⟨((x.1,ht x),L (child x) - x.1.re),⟨?_,ha x hx⟩,?_⟩
    · change ‖(x.1,ht x)‖ < 3
      rw [Prod.norm_def,max_lt_iff,Real.norm_eq_abs]
      constructor
      · linarith [hx.2.1]
      · linarith [height_bound hx]
    · refine Prod.ext he ?_
      change r * (L (child x) - x.1.re + x.1.re - L (child x)) = p.2
      rw [kernel_height hp']
      ring
  · rintro _ ⟨x,hx,rfl⟩
    have tx := (wind_box hx).1
    refine ⟨⟨_,tx,rfl⟩,abs_le.mp ?_⟩
    change |r * (x.2 + x.1.1.re - L (wind x.1))| ≤ rad n
    rw [abs_mul,abs_of_pos hp]
    have hl : |L (wind x.1)| ≤ |A| := by
      rw [← Real.norm_eq_abs]; exact (hA _ tx).trans (le_abs_self _)
    have hb : |x.2 + x.1.1.re - L (wind x.1)| ≤ 4 + |A| := by
      apply (abs_sub _ _).trans
      gcongr
      linarith [abs_add_le x.2 x.1.1.re,hx.2,(box_bound hx).1]
    exact (mul_le_mul_of_nonneg_left hb hp.le).trans
      (le_of_eq (div_mul_cancel₀ _ (by positivity : (4:ℝ) + |A| ≠ 0)))

structure BiSmooth (H : Four ≃ₜ Four) : Prop where
  fwd : ContDiff ℝ ∞ H
  bwd : ContDiff ℝ ∞ H.symm

lemma BiSmooth.trans {H G : Four ≃ₜ Four} (hH : BiSmooth H) (hG : BiSmooth G) :
    BiSmooth (H.trans G) := ⟨hG.fwd.comp hH.fwd,hH.bwd.comp hG.bwd⟩

lemma perturb {g : Four → Four} (hg : ContDiff ℝ ∞ g) {c : ℝ≥0} (hl : LipschitzWith c g)
    (hc : c < 1) : ∃ H : Four ≃ₜ Four, BiSmooth H ∧ ∀ x, H x = x + g x := by
  let f := fun x => x + g x
  let I := ContinuousLinearEquiv.refl ℝ Four
  have hf : ContDiff ℝ ∞ f := contDiff_id.add hg
  have ha : ApproximatesLinearOn f (I : Four →L[ℝ] Four) univ c := by
    intro x _ y _
    change ‖x + g x - (y + g y) - (x-y)‖ ≤ _
    rw [show x + g x - (y + g y) - (x-y) = g x - g y by abel]
    exact lipschitzWith_iff_norm_sub_le.mp hl x y
  have hb : c < ‖(I.symm : Four →L[ℝ] Four)‖₊⁻¹ := by
    change c < ‖ContinuousLinearMap.id ℝ Four‖₊⁻¹
    simpa using hc
  let H := ha.toHomeomorph f (.inr hb)
  have hi (x) : (fderiv ℝ f x).IsInvertible := by
    have hD : fderiv ℝ f x = ContinuousLinearMap.id ℝ Four + fderiv ℝ g x :=
      ((hasFDerivAt_id (𝕜 := ℝ) x).add ((hg.differentiable (by simp) x).hasFDerivAt)).fderiv
    have hj : Injective (fderiv ℝ f x).toLinearMap := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro v hv
      change fderiv ℝ f x v = 0 at hv
      rw [hD,add_apply,ContinuousLinearMap.id_apply] at hv
      by_contra hn
      have h := (fderiv ℝ g x).le_of_opNorm_le (norm_fderiv_le_of_lipschitz ℝ hl) v
      rw [show fderiv ℝ g x v = -v by exact eq_neg_of_add_eq_zero_right hv, norm_neg] at h
      exact (mul_lt_of_lt_one_left (norm_pos_iff.mpr hn) (by exact_mod_cast hc)).not_ge h
    exact ⟨(LinearEquiv.ofInjectiveOfFinrankEq _ hj rfl).toContinuousLinearEquiv,rfl⟩
  refine ⟨H,⟨hf,contDiff_iff_contDiffAt.mpr ?_⟩,fun _ => rfl⟩
  intro y
  obtain ⟨e,he⟩ := hi (H.symm y)
  have hd : HasFDerivAt f (e : Four →L[ℝ] Four) (H.symm y) := by
    rw [he]
    exact (hf.differentiable (by simp) _).hasFDerivAt
  exact H.toOpenPartialHomeomorph.contDiffAt_symm (f₀' := e) (a := y)
    (by trivial) hd hf.contDiffAt

lemma small_step {v : Four → Four} (hv : ContDiff ℝ ∞ v) (hs : HasCompactSupport v) :
    ∃ (H : Four ≃ₜ Four) (t : ℝ), BiSmooth H ∧ 0 < t ∧ t < 1 ∧ ∀ x, H x = x - t • v x := by
  obtain ⟨c,hc⟩ := hv.lipschitzWith_of_hasCompactSupport hs (by simp)
  let t : ℝ := 1 / (c+2:ℝ)
  have ht : 0 < t := by unfold t; positivity
  have ht' : t < 1 := by unfold t; exact (div_lt_one (by positivity)).mpr (by linarith [c.2])
  have hl := (lipschitzWith_smul (β := Four) (-t)).comp hc
  have hlt : ‖-t‖₊ * c < 1 := by
    rw [← NNReal.coe_lt_coe,NNReal.coe_mul,NNReal.coe_one,coe_nnnorm,norm_neg,
      Real.norm_eq_abs,abs_of_pos ht]
    unfold t
    rw [div_mul_eq_mul_div,one_mul,div_lt_one (by positivity)]
    linarith
  have hg : ContDiff ℝ ∞ (fun x => (-t) • v x) := (contDiff_const (c := -t)).smul hv
  obtain ⟨H,hH,he⟩ := perturb hg hl hlt
  exact ⟨H,t,hH,ht,ht',fun x => by rw [he,neg_smul,sub_eq_add_neg]⟩

lemma smooth_cut {K W : Set Four} (hk : IsCompact K) (ho : IsOpen W) (hs : K ⊆ W) :
    ∃ (χ : Four → ℝ) (T : Set Four), ContDiff ℝ ∞ χ ∧ IsCompact T ∧ T ⊆ W ∧
      (∀ x ∈ K, χ x = 1) ∧ ∀ x ∉ T, χ x = 0 := by
  obtain ⟨V,hv,hkv,hvw,hc⟩ := exists_open_between_and_isCompact_closure hk ho hs
  obtain ⟨χ,hχ,hz,-⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    (modelWithCornersSelf ℝ Four) (n := ⊤) hk.isClosed (t := V) (by rwa [hv.interior_eq])
  refine ⟨χ,closure V,χ.contMDiff.contDiff,hc,hvw,?_,fun x hx => hz _ (fun h => hx (subset_closure h))⟩
  exact fun x hx => (eventually_nhdsSet_iff_forall.mp hχ _ hx).self_of_nhds

lemma box_step {K : Set Four} (hk : IsCompact K) (hs : K ⊆ box) :
    ∃ (H : Four ≃ₜ Four) (T : Set Four) (r : ℝ), BiSmooth H ∧
      IsCompact T ∧ T ⊆ box ∧ 0 < r ∧ r < 1 ∧ (∀ x ∉ T, H x = x) ∧
      ∀ x ∈ K, ∀ t ∈ Icc (0:ℝ) 1, H (t • x) = (r*t) • x := by
  let F := fun p : ℝ × Four => p.1 • p.2
  have cF : Continuous F := by unfold F; fun_prop
  have hsub : F '' (Icc (0:ℝ) 1 ×ˢ K) ⊆ box := by
    rintro _ ⟨p,hp,rfl⟩
    exact box_shrink (hs hp.2) hp.1
  obtain ⟨χ,T,hχ,hT,hb,h1,h0⟩ := smooth_cut ((isCompact_Icc.prod hk).image cF) box_open hsub
  let v := fun x => χ x • x
  have hv : ContDiff ℝ ∞ v := hχ.smul contDiff_id
  have hs' : HasCompactSupport v := HasCompactSupport.intro' hT hT.isClosed
    (fun x hx => by simp [v,h0 x hx])
  obtain ⟨H,u,hH,hu,hu',he⟩ := small_step hv hs'
  refine ⟨H,T,1-u,hH,hT,hb,sub_pos.mpr hu',by linarith,?_,?_⟩
  · intro x hx
    simp [he,v,h0 x hx]
  · intro x hx t ht
    have hh : χ (t • x) = 1 := h1 _ ⟨(t,x),⟨ht,hx⟩,rfl⟩
    rw [he,show v (t • x) = t • x by simp [v,hh],mul_smul,sub_smul,one_smul]

lemma smooth_power {H : Four ≃ₜ Four} (h : BiSmooth H) (n : ℕ) :
    ∃ G : Four ≃ₜ Four, BiSmooth G ∧ ∀ x, G x = H^[n] x := by
  induction n with
  | zero => exact ⟨Homeomorph.refl _,⟨contDiff_id,contDiff_id⟩,fun _ => rfl⟩
  | succ n ih =>
    obtain ⟨G,hG,e⟩ := ih
    exact ⟨H.trans G,h.trans hG,fun x => e (H x)⟩

lemma box_compress {K : Set Four} (hk : IsCompact K) (hs : K ⊆ box)
    {V : Set Four} (hv : V ∈ 𝓝 (0:Four)) :
    ∃ (G : Four ≃ₜ Four) (T : Set Four), BiSmooth G ∧
      IsCompact T ∧ T ⊆ box ∧ (∀ x ∉ T, G x = x) ∧ MapsTo G K V := by
  obtain ⟨H,T,r,hH,hT,hb,hr,hr',he,hx⟩ := box_step hk hs
  obtain ⟨ε,hε,hV⟩ := Metric.mem_nhds_iff.mp hv
  obtain ⟨N,hN⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr').eventually
    (gt_mem_nhds (show 0 < ε/3 by positivity))).exists
  obtain ⟨G,hG,hg⟩ := smooth_power hH N
  refine ⟨G,T,hG,hT,hb,fun x hx => (hg x).trans (iterate_fixed (he x hx) N),?_⟩
  intro x hx'
  have hp (n : ℕ) : H^[n] x = (r^n) • x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [iterate_succ_apply',ih,hx x hx' _ ⟨by positivity,pow_le_one₀ hr.le hr'.le⟩,pow_succ']
  have hb' : ‖x‖ < 3 := by
    rw [Prod.norm_def,max_lt_iff,Real.norm_eq_abs]
    exact ⟨(hs hx').1,by linarith [(hs hx').2]⟩
  apply hV
  rw [Metric.mem_ball,dist_zero_right,hg,hp,norm_smul,Real.norm_eq_abs,
    abs_of_pos (pow_pos hr N)]
  exact (mul_lt_mul_of_pos_left hb' (pow_pos hr _)).trans (by
    change r^N < ε/3 at hN
    linarith)

open scoped Classical in
def conjugate (C : Four → Four) (H : Four ≃ₜ Four) (x : Four) :=
  if x ∈ C '' box then C (H (invFunOn C box x)) else x

lemma conj_eq {C : Four → Four} (hc : Chart C) (H : Four ≃ₜ Four) {x} (hx : x ∈ box) :
    conjugate C H (C x) = C (H x) := by
  rw [conjugate,if_pos (mem_image_of_mem _ hx),hc.inj.leftInvOn_invFunOn hx]

lemma conj_fix {C : Four → Four} (hc : Chart C) {H : Four ≃ₜ Four} {T : Set Four}
    (hf : ∀ x ∉ T, H x = x) (y) (hy : y ∉ C '' T) : conjugate C H y = y := by
  by_cases h : y ∈ C '' box
  · obtain ⟨x,hx,rfl⟩ := h
    rw [conj_eq hc H hx,hf x (fun h => hy (mem_image_of_mem _ h))]
  · exact if_neg h

lemma conj_smooth {C : Four → Four} (hc : Chart C) {H : Four ≃ₜ Four} {T : Set Four}
    (hH : ContDiff ℝ ∞ H) (ht : IsCompact T) (hb : T ⊆ box)
    (hf : ∀ x ∉ T, H x = x) : ContDiff ℝ ∞ (conjugate C H) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ C '' box
  · obtain ⟨hm,hg⟩ := hc.local_inv hy
    apply (hc.smooth.contDiffAt.comp y (hH.contDiffAt.comp y hg)).congr_of_eventuallyEq
    filter_upwards [hm] with x hx
    exact if_pos hx
  · have h : y ∈ (C '' T)ᶜ := fun h => hy (image_mono hb h)
    apply contDiffAt_id.congr_of_eventuallyEq
    filter_upwards [(ht.image hc.smooth.continuous).isClosed.isOpen_compl.mem_nhds h] with x hx
    exact conj_fix hc hf _ hx

lemma conj_inv {C : Four → Four} (hc : Chart C) {H : Four ≃ₜ Four}
    (hf : ∀ x ∉ box, H x = x) : LeftInverse (conjugate C H.symm) (conjugate C H) := by
  intro y
  by_cases hy : y ∈ C '' box
  · obtain ⟨x,hx,rfl⟩ := hy
    have hm : H x ∈ box := by
      by_contra h
      apply h; rwa [H.injective (hf _ h)]
    rw [conj_eq hc H hx,conj_eq hc H.symm hm,H.symm_apply_apply]
  · simp [conjugate,hy]

/- Conjugate a compactly supported compression of the box by the chart.
Only the diameter after applying the previously constructed Q matters. -/
set_option maxHeartbeats 800000 in
lemma compress (n : ℕ) (Q : Four ≃ₜ Four) {ε : ℝ} (hε : 0 < ε) :
    ∃ (G : Four ≃ₜ Four) (p : Four), BiSmooth G ∧ (∀ x ∉ block n, G x = x) ∧
      ∀ x ∈ kernel, dist (Q (G x)) p < ε := by
  obtain ⟨C,hc,hK,hb⟩ := chart_in n
  let D := invFunOn C box
  have cd : ContinuousOn D kernel :=
    fun x hx => (hc.local_inv (hK hx)).2.continuousAt.continuousWithinAt
  have hdk : D '' kernel ⊆ box := by
    rintro _ ⟨x,hx,rfl⟩
    exact invFunOn_mem (hK hx)
  let V := (Q ∘ C) ⁻¹' ball (Q (C 0)) ε
  have hv : V ∈ 𝓝 (0:Four) :=
    (Q.continuous.comp hc.smooth.continuous).continuousAt.preimage_mem_nhds (ball_mem_nhds _ hε)
  obtain ⟨H,T,hH,hT,hb',hf,hm⟩ := box_compress (kernel_compact.image_of_continuousOn cd) hdk hv
  have hf' (x) (hx : x ∉ T) : H.symm x = x := H.symm_apply_eq.mpr (hf x hx).symm
  have h1 := conj_smooth hc hH.fwd hT hb' hf
  have h2 := conj_smooth hc hH.bwd hT hb' hf'
  let G : Four ≃ₜ Four :=
    { toFun := conjugate C H
      invFun := conjugate C H.symm
      left_inv := conj_inv hc (fun x hx => hf x (fun h => hx (hb' h)))
      right_inv := conj_inv hc (H := H.symm) (fun x hx => hf' x (fun h => hx (hb' h)))
      continuous_toFun := h1.continuous
      continuous_invFun := h2.continuous }
  refine ⟨G,Q (C 0),⟨h1,h2⟩,fun x hx => conj_fix hc hf x
    (fun h => hx (hb (image_mono hb' h))),?_⟩
  intro x hx
  have he : G x = C (H (D x)) := if_pos (hK hx)
  rw [he]
  exact hm (mem_image_of_mem _ hx)

structure Frame where
  k : ℕ
  q : Four ≃ₜ Four
  smooth : BiSmooth q

def NextFrame (n : ℕ) (a b : Frame) : Prop :=
  a.k < b.k ∧ (∀ x ∉ block a.k, b.q x = a.q x) ∧
  ∀ x ∈ block b.k, ∀ y ∈ block b.k, dist (b.q x) (b.q y) < rad n

lemma next_frame (n : ℕ) (a : Frame) : ∃ b, NextFrame n a b := by
  obtain ⟨G,p,hG,he,hd⟩ := compress a.k a.q (half_pos (rad_pos n))
  let Q := G.trans a.q
  have hs : kernel ⊆ Q ⁻¹' ball p (rad n / 2) := fun x hx => hd x hx
  obtain ⟨k,hk⟩ := block_inside (isOpen_ball.preimage Q.continuous) hs
  let m := max k (a.k+1)
  have hb : block m ⊆ Q ⁻¹' ball p (rad n / 2) := (block_anti (le_max_left _ _)).trans hk
  refine ⟨⟨m,Q,hG.trans a.smooth⟩,lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _),
    fun x hx => congrArg a.q (he x hx),?_⟩
  intro x hx y hy
  have h1 : dist (Q x) p < rad n / 2 := hb hx
  have h2 : dist (Q y) p < rad n / 2 := hb hy
  change dist (Q x) (Q y) < rad n
  linarith [dist_triangle_right (Q x) (Q y) p]

/- The supports shrink to the kernel. Later maps agree outside each old
block and take that block onto the same set. These image diameters tend to
zero, giving uniform convergence and a single nontrivial fiber. -/
structure Tower where
  F : ℕ → Frame
  step : ∀ n, NextFrame n (F n) (F (n+1))

lemma tower_exists : Nonempty Tower := by
  choose g hg using next_frame
  let start : Frame := ⟨0,Homeomorph.refl _,contDiff_id,contDiff_id⟩
  let F : ℕ → Frame := Nat.rec start g
  exact ⟨⟨F,fun n => hg n (F n)⟩⟩

namespace Tower

variable (A : Tower)

def B (i : ℕ) := block (A.F i).k
def Q (i : ℕ) := (A.F i).q
def rangeB (i : ℕ) := A.Q i '' A.B i

lemma mono : StrictMono (fun i => (A.F i).k) :=
  strictMono_nat_of_lt_succ fun i => (A.step i).1

lemma anti : Antitone A.B := block_anti.comp_monotone A.mono.monotone

lemma ksub (n : ℕ) : kernel ⊆ A.B n := kernel_sub _

lemma kint (n : ℕ) : kernel ⊆ interior (A.B n) := kernel_int _

lemma outside {x : Four} (hx : x ∉ kernel) : ∃ i, x ∉ A.B i := by
  by_contra! h
  exact hx (mem_iInter.mpr fun n => block_anti (A.mono.id_le n) (h n))

lemma agree {i j : ℕ} (h : i ≤ j) {x} (hx : x ∉ A.B i) : A.Q j x = A.Q i x := by
  induction j, h using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    exact ((A.step k).2.1 x (fun h' => hx (A.anti hk h'))).trans ih

lemma inside {i j : ℕ} (h : i ≤ j) {x} (hx : x ∈ A.B i) : A.Q j x ∈ A.rangeB i := by
  let y := (A.Q i).symm (A.Q j x)
  have e : A.Q i y = A.Q j x := (A.Q i).apply_symm_apply _
  refine ⟨y,?_,e⟩
  by_contra hy
  have eq := (A.Q j).injective ((A.agree h hy).trans e)
  exact hy (eq.symm ▸ hx)

lemma small (i : ℕ) {x y : Four} (hx : x ∈ A.rangeB (i+1)) (hy : y ∈ A.rangeB (i+1)) :
    dist x y < rad i := by
  obtain ⟨x,hx,rfl⟩ := hx
  obtain ⟨y,hy,rfl⟩ := hy
  exact (A.step i).2.2 x hx y hy

lemma uniform : UniformCauchySeqOn (fun i => (A.Q i : Four → Four)) atTop univ := by
  rw [Metric.uniformCauchySeqOn_iff]
  intro ε hε
  obtain ⟨n,hn⟩ := (rad_lim.eventually (gt_mem_nhds hε)).exists
  refine ⟨n+1,fun i hi j hj x _ => ?_⟩
  by_cases hx : x ∈ A.B (n+1)
  · exact (A.small n (A.inside hi hx) (A.inside hj hx)).trans hn
  rw [A.agree hi hx,A.agree hj hx,dist_self]
  exact hε

lemma limit : ∃ q : Four → Four, Continuous q ∧
    (∀ i x, x ∉ A.B i → q x = A.Q i x) ∧ ∀ i, MapsTo q (A.B i) (A.rangeB i) := by
  have hu := A.uniform
  have hl (x : Four) : ∃ y, Tendsto (fun i => A.Q i x) atTop (𝓝 y) :=
    cauchySeq_tendsto_of_complete (hu.cauchySeq (mem_univ x))
  choose q hq using hl
  refine ⟨q,continuousOn_univ.mp ?_,?_,?_⟩
  · exact (hu.tendstoUniformlyOn_of_tendsto (fun x _ => hq x)).continuousOn
      (Eventually.frequently (Eventually.of_forall fun i => (A.Q i).continuous.continuousOn))
  · intro i x hx
    exact tendsto_nhds_unique (hq x) (tendsto_const_nhds.congr'
      ((eventually_ge_atTop i).mono fun j hj => (A.agree hj hx).symm))
  · intro i x hx
    apply ((block_compact _).image (A.Q i).continuous).isClosed.mem_of_tendsto (hq x)
    exact (eventually_ge_atTop i).mono fun j hj => A.inside hj hx

end Tower

structure Collapse extends Tower where
  q : Four → Four
  p : Four
  cont : Continuous q
  fixed : ∀ i x, x ∉ toTower.B i → q x = toTower.Q i x
  maps : ∀ i, MapsTo q (toTower.B i) (toTower.rangeB i)
  center : ∀ x ∈ kernel, q x = p
  onto : Surjective q

theorem collapse_exists : Nonempty Collapse := by
  obtain ⟨A⟩ := tower_exists
  obtain ⟨q,cq,hq,hm⟩ := A.limit
  obtain ⟨x,hx⟩ := kernel_nonempty
  have hp (i) : q x ∈ A.rangeB i := hm i (A.ksub _ hx)
  have small {y} (hy : y ≠ q x) : ∃ i, y ∉ A.rangeB i := by
    obtain ⟨i,hi⟩ := (rad_lim.eventually (gt_mem_nhds (dist_pos.mpr hy))).exists
    exact ⟨i+1,fun h => (A.small i h (hp _)).not_ge (le_of_lt hi)⟩
  refine ⟨⟨A,q,q x,cq,hq,hm,?_,?_⟩⟩
  · intro y hy
    by_contra hn
    obtain ⟨i,hi⟩ := small hn
    exact hi (hm i (A.ksub i hy))
  · intro y
    by_cases hy : y = q x
    · exact ⟨x,hy.symm⟩
    obtain ⟨i,hi⟩ := small hy
    let z := (A.Q i).symm y
    have hz : A.Q i z = y := (A.Q i).apply_symm_apply _
    exact ⟨z,(hq i z (fun h => hi ⟨_,h,hz⟩)).trans hz⟩

namespace Collapse
variable (A : Collapse)

lemma inject {x y : Four} (h : A.q x = A.q y) (hx : x ∉ kernel) : x = y := by
  obtain ⟨i,hi⟩ := A.outside hx
  rw [A.fixed i x hi] at h
  have hy : y ∉ A.B i := by
    intro hy
    obtain ⟨z,hz,hz'⟩ := A.maps i hy
    exact hi (((A.Q i).injective (h.trans hz'.symm)).symm ▸ hz)
  exact (A.Q i).injective (h.trans (A.fixed i y hy))

lemma preimage_center {x : Four} : A.q x = A.p ↔ x ∈ kernel := by
  refine ⟨?_, A.center _⟩
  intro h
  by_contra hn
  obtain ⟨y,hy⟩ := kernel_nonempty
  have := A.inject (h.trans (A.center y hy).symm) hn
  exact hn (this.symm ▸ hy)

lemma pull {i : ℕ} {g : Four → ℝ} (hg : ∀ x ∈ A.B i, g x = 0) (x : Four) :
    g ((A.Q i).symm (A.q x)) = g x := by
  by_cases hx : x ∈ A.B i
  · obtain ⟨z,hz,he⟩ := A.maps i hx
    rw [← he,Homeomorph.symm_apply_apply,hg z hz,hg x hx]
  · rw [A.fixed i x hx,Homeomorph.symm_apply_apply]

lemma smooth_off {x : Four} (hx : x ∉ kernel) : ContDiffAt ℝ ∞ A.q x := by
  obtain ⟨i,hi⟩ := A.outside hx
  apply (A.F i).smooth.fwd.contDiffAt.congr_of_eventuallyEq
  filter_upwards [(block_compact _).isClosed.isOpen_compl.mem_nhds hi] with y hy
  exact A.fixed i y hy

lemma open_range (i : ℕ) : IsOpen (A.Q i '' interior (A.B i)) :=
  (A.Q i).isOpenMap _ isOpen_interior

lemma range_center (i : ℕ) : A.p ∈ A.Q i '' interior (A.B i) := by
  let x := (A.Q i).symm A.p
  have he : A.Q i x = A.p := (A.Q i).apply_symm_apply _
  refine ⟨x,?_,he⟩
  by_contra h
  have hc : x ∈ closure (A.B i)ᶜ := by rw [closure_compl]; exact h
  have hf : A.q x = A.Q i x :=
    closure_minimal (t := {z | A.q z = A.Q i z}) (fun z hz => A.fixed i z hz)
      (isClosed_eq A.cont (A.Q i).continuous) hc
  exact h (A.kint i (A.preimage_center.mp (hf.trans he)))

lemma pre_range {x : Four} {i : ℕ} (hx : A.q x ∈ A.rangeB i) : x ∈ A.B i := by
  obtain ⟨z,hz,he⟩ := hx
  by_contra h
  have e := (A.Q i).injective (he.trans (A.fixed i _ h))
  exact h (e ▸ hz)

end Collapse

def weighted (r : ℕ → ℝ) (g : ℕ → Four → ℝ) (x : Four) :=
  ∑' n, r n * g n x

/- Choose the nth weight to control the derivatives through order n+1.
This diagonal estimate gives smooth convergence and controls the first
derivative for every term, including the zeroth term. -/
lemma bound_order {g : Four → ℝ} (hg : ContDiff ℝ ∞ g) (hk : HasCompactSupport g)
    (n : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ ∀ i ≤ n+1, ∀ x, ‖iteratedFDeriv ℝ i (r • g) x‖ ≤ δ := by
  have h (i : ℕ) : ∃ d, ∀ x, ‖iteratedFDeriv ℝ i g x‖ ≤ d := by
    exact (hk.iteratedFDeriv (𝕜 := ℝ) i).exists_bound_of_continuous
      (hg.continuous_iteratedFDeriv (mod_cast le_top))
  choose d he using h
  let D := max ((Finset.range (n+2)).image d |>.max' (by simp)) 1
  have hp : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have bd (i) (hi : i ≤ n+1) : d i ≤ D :=
    (Finset.le_max' _ _ (Finset.mem_image_of_mem d (Finset.mem_range.mpr
      (Nat.lt_succ_of_le hi)))).trans (le_max_left _ _)
  refine ⟨δ / D,div_pos hd hp,fun i hi x => ?_⟩
  rw [iteratedFDeriv_const_smul_apply (hg.contDiffAt.of_le (mod_cast le_top)),
    norm_smul,Real.norm_of_nonneg (div_pos hd hp).le]
  exact (mul_le_mul_of_nonneg_left ((he i x).trans (bd i hi)) (div_pos hd hp).le).trans
    (le_of_eq (div_mul_cancel₀ _ hp.ne'))

lemma rescale {g : ℕ → Four → ℝ} (hg : ∀ i, ContDiff ℝ ∞ (g i))
    (hk : ∀ i, HasCompactSupport (g i)) :
    ∃ r : ℕ → ℝ, (∀ n, 0 < r n) ∧ ContDiff ℝ ∞ (weighted r g) ∧
      (∀ x, Summable fun n => r n * g n x) ∧
      ∀ x v, HasSum (fun n => r n * fderiv ℝ (g n) x v) (fderiv ℝ (weighted r g) x v) := by
  obtain ⟨δ,hp,c,hs,-⟩ := NNReal.exists_pos_sum_of_countable (one_ne_zero (α := ℝ≥0)) ℕ
  have hδ := (NNReal.hasSum_coe.2 hs).summable
  choose r hr h using fun n => bound_order (hg n) (hk n) n (NNReal.coe_pos.mpr (hp n))
  let f := fun n => r n • g n
  have hc (n) : ContDiff ℝ ∞ (f n) := (hg n).const_smul (r n)
  have s (x) : Summable (fun n => f n x) := by
    refine Summable.of_norm_bounded hδ fun n => ?_
    simpa only [norm_iteratedFDeriv_zero] using! h n 0 (Nat.zero_le _) x
  have hd (n x) : ‖fderiv ℝ (f n) x‖ ≤ δ n := by
    simpa only [norm_iteratedFDeriv_one] using! h n 1 (Nat.succ_le_succ (Nat.zero_le _)) x
  refine ⟨r,hr,?_,s,?_⟩
  · change ContDiff ℝ ∞ (fun x => ∑' n, f n x)
    refine contDiff_tsum_of_eventually hc (fun _ _ => hδ) ?_
    intro k _
    rw [Nat.cofinite_eq_atTop]
    exact (eventually_ge_atTop k).mono fun n hn => h n k (Nat.le_succ_of_le hn)
  · intro x v
    have hd' (n) := (hc n).differentiable (by simp)
    have H : Summable (fun n => fderiv ℝ (f n) x) :=
      Summable.of_norm_bounded hδ (fun n => hd n x)
    change HasSum _ (fderiv ℝ (fun y => ∑' n, f n y) x v)
    rw [fderiv_tsum_apply hδ hd' hd (s x)]
    have hsum := H.hasSum.mapL (ContinuousLinearMap.apply ℝ ℝ v)
    refine hsum.congr_fun fun n => ?_
    change _ = fderiv ℝ (r n • g n) x v
    rw [fderiv_const_smul (hg n |>.differentiable (by simp) x)]
    rfl

def vertical : Four := (0,1)

def timesHeight (a : Four → ℝ) (x : Four) := a x * x.2

structure Profile (K : Set Four) where
  a : Four → ℝ
  smooth : ContDiff ℝ ∞ (timesHeight a)
  zero : ∀ x ∈ K, a x = 0
  nonneg : ∀ x, 0 ≤ a x
  pos : ∀ x ∉ K, 0 < a x
  slope : ∀ x, a x ≤ fderiv ℝ (timesHeight a) x vertical

/- Multiply height t by a nonnegative factor vanishing exactly on the block.
Its dependence on t through an increasing function of t squared ensures
that the vertical derivative dominates the factor itself. -/
lemma profile_exists (n : ℕ) : Nonempty (Profile (block n)) := by
  obtain ⟨b,hs,hb,hr⟩ := (stage_compact n).isClosed.isOpen_compl.exists_contDiff_support_eq
    (n := ⊤)
  have hbn (x) : 0 ≤ b x := (hr (mem_range_self _)).1
  have hbe (x) : b x = 0 ↔ x ∈ stage n := by
    have he : b x ≠ 0 ↔ x ∉ stage n := Set.ext_iff.mp hs x
    exact not_iff_not.mp he
  let u := fun t : ℝ => t^2 - (rad n)^2
  let a := fun z : Four => b z.1 + Real.smoothTransition (u z.2)
  have cs : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have ca : ContDiff ℝ ∞ (timesHeight a) := by unfold timesHeight a u; fun_prop
  have hn (x) : 0 ≤ a x := add_nonneg (hbn _) (Real.smoothTransition.nonneg _)
  have ine (t : ℝ) : u t ≤ 0 ↔ t ∈ Icc (-rad n) (rad n) := by
    rw [show u t = t^2 - (rad n)^2 from rfl,sub_nonpos,sq_le_sq,
      abs_of_pos (rad_pos _),abs_le]
    rfl
  refine ⟨⟨a,ca,?_,hn,?_,?_⟩⟩
  · intro x hx
    unfold a
    rw [(hbe _).mpr hx.1,Real.smoothTransition.zero_of_nonpos ((ine _).mpr hx.2),add_zero]
  · intro x hx
    by_cases h : x.1 ∈ stage n
    · exact add_pos_of_nonneg_of_pos (hbn _) (Real.smoothTransition.pos_of_pos
        (lt_of_not_ge (fun h' => hx ⟨h,(ine _).mp h'⟩)))
    · exact add_pos_of_pos_of_nonneg (lt_of_le_of_ne (hbn _) (Ne.symm (mt (hbe _).mp h)))
        (Real.smoothTransition.nonneg _)
  · intro x
    let γ := fun t : ℝ => (x.1,t)
    have hγ : HasDerivAt γ vertical x.2 :=
      (hasDerivAt_const x.2 x.1).prodMk (hasDerivAt_id' _)
    have hd : HasDerivAt (timesHeight a ∘ γ) (fderiv ℝ (timesHeight a) x vertical) x.2 :=
      (ca.differentiable (by simp) x).hasFDerivAt.comp_hasDerivAt x.2 hγ
    have hu : HasDerivAt u (2*x.2) x.2 := by
      simpa [u] using (((hasDerivAt_id' x.2).fun_pow 2).sub_const ((rad n)^2))
    let d := deriv Real.smoothTransition (u x.2)
    have hp : 0 ≤ d := Real.smoothTransition.monotone.deriv_nonneg
    have h' : HasDerivAt (timesHeight a ∘ γ) (d*(2*x.2)*x.2 + a x * 1) x.2 :=
      ((((cs.differentiable (by simp) _).hasDerivAt.comp x.2 hu).const_add (b x.1))).mul
        (hasDerivAt_id' _)
    rw [hd.unique h']
    nlinarith [mul_nonneg hp (sq_nonneg x.2)]

namespace Collapse
variable (A : Collapse)
def V := A.Q 0 '' interior (A.B 0)
lemma openV : IsOpen A.V := A.open_range 0
lemma centerV : A.p ∈ A.V := A.range_center 0
lemma compactV : IsCompact (A.rangeB 0) := (block_compact _).image (A.Q _).continuous

lemma smallV : A.V ⊆ A.rangeB 0 := image_mono interior_subset

lemma proj_torus {x : Four} (hx : A.q x ∈ A.V) : x.1 ∈ torus := by
  obtain ⟨z,hz,h⟩ := (A.pre_range (A.smallV hx)).1
  rw [← h]
  exact child_maps.iterate _ hz

lemma terms (P : ∀ n, Profile (A.B n)) :
    ∃ g : ℕ → Four → ℝ, (∀ n, ContDiff ℝ ∞ (g n)) ∧ (∀ n, HasCompactSupport (g n)) ∧
      (∀ n, ∀ᶠ y in 𝓝 A.p, g n y = 0) ∧
      ∀ n x, A.q x ∈ A.V → g n (A.q x) = timesHeight (P n).a x := by
  obtain ⟨χ,T,hχ,hT,-,h1,h0⟩ := smooth_cut A.compactV isOpen_univ (subset_univ _)
  let w := fun n => timesHeight (P n).a
  let g := fun n y => χ y * w n ((A.Q n).symm y)
  have hz (n x) (hx : x ∈ A.B n) : w n x = 0 := by
    simp [w,timesHeight,(P n).zero x hx]
  refine ⟨g,fun n => hχ.mul ((P n).smooth.comp (A.F n).smooth.bwd),?_,?_,?_⟩
  · exact fun n => HasCompactSupport.intro' hT hT.isClosed (fun y hy => by simp [g,h0 y hy])
  · intro n
    filter_upwards [(A.open_range n).mem_nhds (A.range_center n)] with y hy
    obtain ⟨x,hx,rfl⟩ := hy
    simp [g,hz n x (interior_subset hx)]
  · intro n x hx
    unfold g
    rw [h1 _ (A.smallV hx),one_mul,A.pull (hz n)]

end Collapse

lemma strict_sum {u : ℕ → ℝ} {s : ℝ} (h : HasSum u s) (hn : ∀ i, 0 ≤ u i)
    (j : ℕ) (hj : 0 < u j) : 0 < s := by
  rw [← h.tsum_eq]
  exact h.summable.tsum_pos hn j hj

namespace Collapse

variable (A : Collapse)

/- Each term vanishes near the collapsed point. On pulling back by q, every
term has the sign of the height or is zero. Away from the kernel at least
one vertical derivative is positive, and all the others are nonnegative. -/
set_option maxHeartbeats 1200000 in
theorem level_function : ∃ f : Four → ℝ, ContDiff ℝ ∞ f ∧ f A.p = 0 ∧
    fderiv ℝ f A.p = 0 ∧ (∀ y ∈ A.V, y ≠ A.p → fderiv ℝ f y ≠ 0) ∧
    ∀ x, A.q x ∈ A.V → (f (A.q x) = 0 ↔ x.2 = 0) := by
  let P : ∀ n, Profile (A.B n) := fun n => Classical.choice (profile_exists (A.F n).k)
  obtain ⟨g,cg,hg,hz,he⟩ := A.terms P
  obtain ⟨r,hr,hf,hs,hd⟩ := rescale cg hg
  have h0 (i) : g i A.p = 0 := (hz i).self_of_nhds
  refine ⟨weighted r g,hf,by simp [weighted,h0],?_,?_,?_⟩
  · have dg (i) : fderiv ℝ (g i) A.p = 0 := by
      have h : g i =ᶠ[𝓝 A.p] (fun _ => 0) := hz i
      rw [h.fderiv_eq]
      simp
    apply ContinuousLinearMap.ext
    intro v
    exact (hd A.p v).unique (by simp [dg])
  · intro y hy hn
    obtain ⟨x,rfl⟩ := A.onto y
    have hx : x ∉ kernel := fun h => hn (A.center _ h)
    let v := fderiv ℝ A.q x vertical
    have ge (i) : (P i).a x ≤ fderiv ℝ (g i) (A.q x) v := by
      have eg : g i ∘ A.q =ᶠ[𝓝 x] timesHeight (P i).a := by
        filter_upwards [A.cont.continuousAt.preimage_mem_nhds (A.openV.mem_nhds hy)]
          with z hz'
        exact he i z hz'
      have ed : fderiv ℝ (g i ∘ A.q) x = fderiv ℝ (timesHeight (P i).a) x := eg.fderiv_eq
      rw [fderiv_comp x ((cg i).differentiable (by simp) _) ((A.smooth_off hx).differentiableAt
        (by simp))] at ed
      have s := (P i).slope x
      rw [← ed] at s
      exact s
    obtain ⟨j,hj⟩ := A.outside hx
    have e := strict_sum (hd (A.q x) v)
      (fun i => mul_nonneg (hr i).le (((P i).nonneg x).trans (ge i))) j
      (mul_pos (hr j) (lt_of_lt_of_le ((P j).pos x hj) (ge j)))
    intro h
    rw [h] at e
    exact lt_irrefl _ e
  · intro x hx
    have gg (i) : r i * g i (A.q x) * x.2 = (r i * (P i).a x) * x.2 ^ 2 := by
      rw [he _ _ hx,timesHeight]
      ring
    constructor
    · intro h
      by_contra hn
      obtain ⟨j,hj⟩ := A.outside (fun h => hn (kernel_height h))
      have s : HasSum (fun i => r i * g i (A.q x)) (weighted r g (A.q x)) :=
        (hs (A.q x)).hasSum
      have hh := strict_sum (s.mul_right x.2)
        (fun i => by rw [gg]; exact mul_nonneg (mul_nonneg (hr i).le ((P i).nonneg _)) (sq_nonneg _))
        j (by rw [gg]; exact mul_pos (mul_pos (hr _) ((P j).pos _ hj)) (sq_pos_of_ne_zero hn))
      rw [h,zero_mul] at hh
      exact lt_irrefl _ hh
    · intro h
      simp [weighted,fun i => he i x hx,timesHeight,h]

end Collapse

/- On the selected open neighborhood the middle level pulls back to height
zero. Compactness lets us fit a whole stage into the preimage of any proposed
neighborhood. Only points in all deeper stages can have the same image. -/
theorem isolated_wild_level : Cylindrical.WildLevel := by
  obtain ⟨A⟩ := collapse_exists
  obtain ⟨f,hf,hp,h0,hi,he⟩ := A.level_function
  have hdim : Module.finrank ℝ Four = Module.finrank ℝ (Coordinates 4) := by
    simp [Four,Three,Coordinates,Module.finrank_prod,Complex.finrank_real_complex]
  let e : Four ≃L[ℝ] Coordinates 4 := ContinuousLinearEquiv.ofFinrankEq hdim
  let U := e.symm ⁻¹' A.V
  let g := f ∘ e.symm
  have cg : ContDiff ℝ ∞ g := hf.comp e.symm.contDiff
  have hgp : g (e A.p) = 0 := by simp [g,hp]
  have hmem (x) : e x ∈ U ↔ x ∈ A.V := by simp [U]
  refine ⟨4,U,g,e A.p,A.openV.preimage e.symm.continuous,(hmem _).mpr A.centerV,
    cg.contDiffOn,?_,?_,?_⟩
  · unfold g
    rw [fderiv_comp _ (hf.differentiable (by simp) _) (e.symm.differentiable _),
      e.symm_apply_apply,h0]
    rfl
  · intro y hy hn h
    apply hi (e.symm y) hy (fun h' => hn (e.symm_apply_eq.mp h'))
    have eq : f = g ∘ e := by ext x; simp [g]
    rw [eq,fderiv_comp _ (cg.differentiable (by simp) _) (e.differentiable _),
      e.apply_symm_apply,h]
    rfl
  intro K hk hpk hu
  let Y := K ∩ g ⁻¹' {g (e A.p)}
  let R := fun z : Three => e (A.q (z,0))
  have cR : Continuous R := e.continuous.comp (A.cont.comp (continuous_id.prodMk continuous_const))
  let S := torus ∩ R ⁻¹' Y
  have hy : IsClosed Y := hk.isClosed.inter (isClosed_singleton.preimage cg.continuous)
  have hs : IsCompact S := torus_compact.inter_right (hy.preimage cR)
  have hm : kernel ⊆ (e ∘ A.q) ⁻¹' interior K := by
    intro x hx
    change e (A.q x) ∈ interior K
    rwa [A.center x hx]
  obtain ⟨k,hk'⟩ := block_inside
    (isOpen_interior.preimage (e.continuous.comp A.cont)) hm
  have hks : stage k ⊆ S := by
    intro z hz
    have hzt : z ∈ torus := by
      obtain ⟨x,hx,rfl⟩ := hz
      exact child_maps.iterate _ hx
    have hzp : R z ∈ K := interior_subset (hk' (show (z,0) ∈ block k from
      ⟨hz,neg_nonpos.mpr (rad_pos _).le,(rad_pos _).le⟩))
    have hv := (hmem (A.q (z,0))).mp (hu hzp)
    refine ⟨hzt,hzp,?_⟩
    change f (e.symm (e (A.q (z,0)))) = g (e A.p)
    rw [e.symm_apply_apply,hgp]
    exact (he _ hv).mpr rfl
  let u := fun x : S => (⟨R x.val,x.property.2⟩ : Y)
  have cu : Continuous u := (cR.comp continuous_subtype_val).subtype_mk _
  have sur : Surjective u := by
    rintro ⟨y,hy⟩
    obtain ⟨x,hx⟩ := A.onto (e.symm y)
    have hv : A.q x ∈ A.V := hx.symm ▸ (show e.symm y ∈ A.V from hu hy.1)
    have h' : f (e.symm y) = g (e A.p) := hy.2
    have ht : x.2 = 0 := (he x hv).mp (by rw [hx,h',hgp])
    have hr : R x.1 = y := by
      change e (A.q (x.1,0)) = y
      rw [← ht,Prod.mk.eta,hx,e.apply_symm_apply]
    refine ⟨⟨x.1,A.proj_torus hv,show R x.1 ∈ Y by rwa [hr]⟩,Subtype.ext hr⟩
  refine no_quotient hs inter_subset_left k hks u cu sur ?_
  intro x y h
  have hq : A.q (x.val,0) = A.q (y.val,0) :=
    e.injective (show R x.val = R y.val from congrArg Subtype.val h)
  by_cases hx : (x.val,0) ∈ kernel
  · have hy' := A.preimage_center.mp (hq.symm.trans (A.center _ hx))
    exact .inr ⟨(kernel_sub _ hx).1,(kernel_sub _ hy').1⟩
  exact .inl (Subtype.ext (congrArg Prod.fst (A.inject hq hx)))

end Linked
end

open OMA.S_arxiv_2208_09939 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2208_09939.main) := by
  exact Cylindrical.disproof_of_wild Linked.isolated_wild_level
