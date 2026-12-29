import OMAReductions.R_Mandelbrot_volume_frontier_mandelbrotSet_eq_zero_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_Mandelbrot_volume_frontier_mandelbrotSet_eq_zero_R1_H2_R1_H2_R1_H1_R1_H1

open MeasureTheory Metric Set Filter Topology Mandelbrot Function
noncomputable section

private def dyn (c : ℂ) (n : ℕ) := (fun z : ℂ => z ^ 2 + c)^[n]
private def orbit (n : ℕ) (c : ℂ) := dyn c n 0

private lemma joint (n : ℕ) : Continuous (fun p : ℂ × ℂ => dyn p.1 n p.2) := by
  induction n with
  | zero => exact continuous_snd
  | succ n ih =>
    simp only [dyn, iterate_succ_apply'] at *
    exact (ih.pow 2).add continuous_fst

private lemma pdiff (n : ℕ) : Differentiable ℂ (orbit n) := by
  induction n with
  | zero => exact differentiable_const _
  | succ n ih =>
    change Differentiable ℂ (fun c => (fun z : ℂ => z ^ 2 + c)^[n+1] 0)
    simp only [iterate_succ_apply']
    exact (ih.pow 2).add differentiable_id

private lemma zdiff (c : ℂ) (n : ℕ) : Differentiable ℂ (dyn c n) := by
  exact (show Differentiable ℂ (fun z : ℂ => z ^ 2 + c) by fun_prop).iterate n

private lemma bnd {c : ℂ} (hc : c ∈ frontier mandelbrotSet) (j : ℕ) :
    ‖orbit j c‖ ≤ 2 := by
  have hs : mandelbrotSet ⊆ {t : ℂ | ‖orbit j t‖ ≤ 2} := by
    rw [mandelbrotSet_eq]
    exact fun _ h => h j
  exact closure_minimal hs (isClosed_le (pdiff j).continuous.norm continuous_const)
    (frontier_subset_closure hc)

private lemma diverges {c : ℂ} (hc : c ∉ mandelbrotSet) :
    Tendsto (fun n => ‖orbit n c‖) atTop atTop := by
  rw [tendsto_norm_atTop_iff_cobounded]
  exact not_not.mp hc

private lemma trap {c : ℂ} {s : ℝ} (hs : 0 < s) {k : ℕ} (hk : 0 < k)
    (h : MapsTo (dyn c k) (closedBall 0 s) (ball 0 s)) : c ∈ interior mandelbrotSet := by
  obtain ⟨u,v,hu,_,hcu,hv,huv⟩ := generalized_tube_lemma (isCompact_singleton (x := c))
    (isCompact_closedBall (0 : ℂ) s) (show IsOpen ((fun p : ℂ × ℂ => dyn p.1 k p.2) ⁻¹' ball 0 s) from isOpen_ball.preimage (joint k))
    (show ({c} : Set ℂ) ×ˢ closedBall (0 : ℂ) s ⊆ _ by
      rintro ⟨d,z⟩ ⟨hd,hz⟩
      change d = c at hd
      subst d
      exact h hz)
  refine interior_maximal ?_ hu (hcu (mem_singleton c))
  intro d hd
  by_contra he
  have it (m : ℕ) : orbit (m*k) d ∈ closedBall 0 s := by
    induction m with
    | zero => simpa [orbit, dyn] using mem_closedBall_self (x := (0 : ℂ)) hs.le
    | succ m ih =>
      rw [Nat.succ_mul, add_comm, orbit, dyn, iterate_add_apply]
      exact ball_subset_closedBall (huv (show (d, orbit (m*k) d) ∈ u ×ˢ v from ⟨hd, hv ih⟩))
  obtain ⟨m, hm⟩ := eventually_atTop.1 ((diverges he).eventually (eventually_gt_atTop s))
  exact (hm _ (Nat.le_mul_of_pos_right m hk)).not_ge (mem_closedBall_zero_iff.mp (it m))

private lemma quad {f : ℂ → ℂ} {c z : ℂ} {R B : ℝ} (hf : Differentiable ℂ f)
    (hd : HasDerivAt f 0 c) (hb : MapsTo f (ball c R) (closedBall (f c) B))
    (hz : z ∈ ball c R) : dist (f z) (f c) ≤ B * (dist z c / R) ^ 2 := by
  apply Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO (n := 1)
    hf.differentiableOn hb _ hz
  simpa using hd.isLittleO.norm_right

private lemma zero_slope (c : ℂ) {k : ℕ} (hk : 0 < k) : HasDerivAt (dyn c k) 0 0 := by
  cases k with
  | zero => omega
  | succ n =>
    have h : HasDerivAt (fun z : ℂ => z ^ 2 + c) 0 0 := by
      simpa using (((hasDerivAt_id' (0 : ℂ)).pow 2).add_const c)
    simpa [dyn, iterate_succ] using ((zdiff c n _).hasDerivAt.comp 0 h)

private lemma escape {c : ℂ} (hc : c ∈ frontier mandelbrotSet)
    (recurs : ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ k ≥ N, ‖orbit k c‖ < ε)
    (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ y ∈ ball (orbit n c) δ, ∃ j, 2 < ‖dyn c j y‖ := by
  by_contra! he
  obtain ⟨R,hR,hm⟩ := Metric.continuousAt_iff.mp ((zdiff c n).continuous.continuousAt (x := 0))
    δ hδ
  let s := min (R/2) (R^2/16)
  have hs : 0 < s := by unfold s; positivity
  have hsR : s < R := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  obtain ⟨k,hk,hret⟩ := recurs (s/2) (by positivity) (n+1)
  have hp : 0 < k := by omega
  have hb : MapsTo (dyn c k) (ball 0 R) (closedBall (dyn c k 0) 4) := by
    intro z hz
    have b : ‖dyn c k z‖ ≤ 2 := by
      have b' := he _ (show dyn c n z ∈ ball (orbit n c) δ from hm hz) (k-n)
      unfold dyn at *
      rwa [← iterate_add_apply, Nat.sub_add_cancel (by omega : n ≤ k)] at b'
    rw [mem_closedBall, dist_eq_norm]
    exact (norm_sub_le _ _).trans (add_le_add b (bnd hc k) |>.trans (by norm_num))
  apply hc.2
  refine trap hs hp ?_
  intro z hz
  have hq := quad (zdiff c k) (zero_slope c hp) hb (closedBall_subset_ball hsR hz)
  have hle : 4 * (dist z 0 / R)^2 ≤ s/2 := by
    rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity : 0 < R^2)]
    have hz' := pow_le_pow_left₀ dist_nonneg (mem_closedBall.mp hz) 2
    have hsr : s ≤ R^2/16 := min_le_right _ _
    nlinarith [mul_le_mul_of_nonneg_left hsr hs.le]
  rw [mem_ball]
  change ‖dyn c k 0‖ < s/2 at hret
  have ht := dist_triangle (dyn c k z) (dyn c k 0) 0
  rw [dist_zero_right (dyn c k 0)] at ht
  linarith

private lemma diffBound {f : ℂ → ℂ} {c z : ℂ} (hc : ‖f c‖ ≤ 4) (hz : ‖f z‖ ≤ 4) :
    dist (f z) (f c) ≤ 8 := by
  rw [dist_eq_norm]
  linarith [norm_sub_le (f z) (f c)]

-- A bounded function omitting a point close to its central value must vary
-- very little on any smaller concentric disk. Apply Schwarz to a high root.
private lemma smallRoot {g : ℂ → ℂ} {c z : ℂ} {R t u : ℝ} {m : ℕ}
    (hg : Differentiable ℂ g) (hR : 0 < R) (ht : 0 < t) (ht' : t < 1)
    (hu : 0 < u) (hm : m ≠ 0)
    (hb : ∀ w ∈ ball c R, ‖g w‖ ≤ 1) (hn : 0 ∉ g '' ball c R)
    (hc : ‖g c‖ < u^m) (hz : dist z c < t * R) :
    ‖g z‖ ≤ (t + 2*u)^m := by
  have hsc : IsSimplyConnected (ball c R) := by
    let : ContractibleSpace (ball c R) :=
      (convex_ball c R).contractibleSpace ⟨c,mem_ball_self hR⟩
    unfold IsSimplyConnected
    infer_instance
  obtain ⟨f,hf,hpow⟩ := Complex.exists_continuousOn_pow_eq hsc isOpen_ball
    hg.continuous.continuousOn hn hm
  have hd : DifferentiableOn ℂ f (ball c R) := by
    intro w hw
    have hw' : f w ≠ 0 := by
      intro he
      exact hn ⟨w,hw,by rw [← hpow w,he,zero_pow hm]⟩
    exact (HasDerivAt.of_comp_left (hf.continuousAt (isOpen_ball.mem_nhds hw))
      (hasDerivAt_pow m (f w)) (hg w).hasDerivAt
      (mul_ne_zero (Nat.cast_ne_zero.mpr hm) (pow_ne_zero _ hw'))
      (.of_forall hpow)).differentiableAt.differentiableWithinAt
  have eq (w : ℂ) : ‖f w‖ ^ m = ‖g w‖ := by rw [← norm_pow,hpow]
  have fc : ‖f c‖ < u := by
    by_contra! h
    exact hc.not_ge ((pow_le_pow_left₀ hu.le h m).trans_eq (eq c))
  have hmap : MapsTo f (ball c R) (closedBall (f c) (1+u)) := by
    intro w hw
    have fw : ‖f w‖ ≤ 1 := by
      by_contra! hh
      have hp := one_lt_pow₀ hh hm
      rw [eq] at hp
      exact hp.not_ge (hb w hw)
    rw [mem_closedBall,dist_eq_norm]
    exact (norm_sub_le _ _).trans (add_le_add fw fc.le)
  have hz' : z ∈ ball c R := mem_ball.mpr (hz.trans (by nlinarith))
  have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball hd hmap hz'
  have hh := h.trans (mul_le_mul_of_nonneg_left hz.le
    (show 0 ≤ (1+u)/R by positivity))
  rw [show (1+u)/R*(t*R) = (1+u)*t by field_simp] at hh
  rw [← eq]
  apply pow_le_pow_left₀ (norm_nonneg _)
  have tri := dist_triangle (f z) (f c) 0
  simp only [dist_zero_right] at tri
  nlinarith

private lemma imageDisk {t a : ℝ} (ht : 0 < t) (ht' : t < 1) (ha : 0 < a) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (f : ℂ → ℂ) (c z : ℂ) (R : ℝ), Differentiable ℂ f →
      0 < R → ‖f c‖ ≤ 2 → (∀ w ∈ ball c R, ‖f w‖ ≤ 4) →
      dist z c < t*R → a ≤ dist (f z) (f c) →
      ball (f c) δ ⊆ f '' ball c R := by
  let u := (1-t)/4
  have hu : 0 < u := by unfold u; linarith
  have hq : t+2*u < 1 := by unfold u; linarith
  have lim := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hq
  obtain ⟨m,hm,hsmall⟩ := ((eventually_gt_atTop 0).and
    (lim.eventually (gt_mem_nhds (show 0 < a/16 by positivity)))).exists
  refine ⟨min 1 (min (a/2) (8*u^m)), by positivity, ?_⟩
  intro f c z R hf hR hc hb hz hosc y hy
  rw [mem_ball, lt_min_iff, lt_min_iff] at hy
  by_contra h
  let g := fun w => (f w-y)/8
  have hg : Differentiable ℂ g := by unfold g; fun_prop
  have eq (w : ℂ) : ‖g w‖ = dist (f w) y / 8 := by
    simp [g,dist_eq_norm]
  have hn : 0 ∉ g '' ball c R := by
    rintro ⟨w,hw,he⟩
    exact h ⟨w,hw,by simpa [g,sub_eq_zero] using he⟩
  have gb (w : ℂ) (hw : w ∈ ball c R) : ‖g w‖ ≤ 1 := by
    rw [eq]
    have h1 := dist_triangle_right (f w) y (f c)
    have h2 := norm_sub_le (f w) (f c)
    rw [← dist_eq_norm] at h2
    linarith [hb w hw,hy.1]
  have gc : ‖g c‖ < u^m := by rw [eq,dist_comm]; linarith [hy.2.2]
  have hs := smallRoot hg hR ht ht' hu hm.ne' gb hn gc hz
  rw [eq] at hs
  change (t+2*u)^m < a/16 at hsmall
  linarith [dist_triangle (f z) y (f c),hy.2.1]

private def denseAt (c : ℂ) : Prop :=
  ∀ (K : ℕ) (w : ℕ → ℂ) (r : ℕ → ℝ), Tendsto r atTop (𝓝[>] 0) →
    (∀ᶠ i in atTop, dist c (w i) ≤ K * r i) →
      ∀ᶠ i in atTop, ∃ d ∈ frontier mandelbrotSet, dist d (w i) ≤ r i

private lemma almost_dense :
    ∀ᵐ c ∂volume, c ∈ frontier mandelbrotSet → denseAt c := by
  rw [← ae_restrict_iff' isClosed_frontier.measurableSet]
  let S := frontier mandelbrotSet
  have density := ae_all_iff.mpr (fun K : ℕ =>
    IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div.{0, 0} volume S (K : ℝ))
  filter_upwards [density] with c h
  intro K w r hr hw
  have hl := h K w r hr hw
  filter_upwards [hl.eventually_ne one_ne_zero] with i hi
  by_contra he
  have empty : S ∩ closedBall (w i) (r i) = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    exact fun d hd => he ⟨d,hd.1,hd.2⟩
  exact hi (by rw [empty, measure_empty, ENNReal.zero_div])

private lemma shrink {c : ℂ} (hc : c ∈ frontier mandelbrotSet)
    {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) {r : ℕ → ℝ}
    (hr : ∀ i, 0 < r i) (hb : ∀ i, ∀ z ∈ ball c (r i), ‖orbit (n i) z‖ ≤ 4) :
    Tendsto r atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have cl : c ∈ closure mandelbrotSetᶜ := by
    rw [closure_compl]
    exact hc.2
  obtain ⟨d,hd,hdc⟩ := Metric.mem_closure_iff.mp cl ε hε
  filter_upwards [((diverges hd).comp hn).eventually (eventually_gt_atTop 4)] with i hi
  rw [Real.dist_eq, sub_zero, abs_of_pos (hr i)]
  by_contra! hh
  exact hi.not_ge (hb i d (mem_ball.mpr (by rw [dist_comm]; exact hdc.trans_le hh)))

private lemma stableEscape {c y : ℂ} {j : ℕ} (hy : 2 < ‖dyn c j y‖) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ d z : ℂ, dist d c < ε → dist z y < ε → 2 < ‖dyn d j z‖ := by
  have h : IsOpen {p : ℂ × ℂ | 2 < ‖dyn p.1 j p.2‖} :=
    isOpen_lt continuous_const (joint j).norm
  obtain ⟨ε,hε,hs⟩ := Metric.isOpen_iff.mp h (c,y) hy
  exact ⟨ε,hε, fun d z hd hz => hs (show (d,z) ∈ ball (c,y) ε by
    rw [mem_ball, Prod.dist_eq]; exact max_lt hd hz)⟩

private lemma nearby {c w d : ℂ} {r K ε q : ℝ} {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hb : ∀ z ∈ ball c r, ‖f z‖ ≤ 4)
    (hr : 0 < r) (he : r < ε) (hq : q < 1) (kp : 0 < K)
    (hk : 1 / (1-q) < K) (hK : (8 / (1-q)) / ε < K)
    (hw : dist w c < q*r) (hd : dist d w ≤ r/K) :
    dist d c < ε ∧ dist (f d) (f w) < ε := by
  have qp := sub_pos.mpr hq
  have hsmall : dist d w < (1-q)*r := by
    apply hd.trans_lt
    rw [div_lt_iff₀ kp, mul_right_comm]
    exact (lt_mul_iff_one_lt_left hr).mpr (by
      have := (div_lt_iff₀ qp).mp hk
      linarith)
  have sub : ball w ((1-q)*r) ⊆ ball c r := by
    intro z hz
    rw [mem_ball] at hz ⊢
    linarith [dist_triangle z w c]
  have hw' := hb w (mem_ball.mpr (by nlinarith))
  have hmap : MapsTo f (ball w ((1-q)*r)) (closedBall (f w) 8) :=
    fun z hz => diffBound hw' (hb z (sub hz))
  refine ⟨(mem_ball.mp (sub hsmall)).trans he, ?_⟩
  have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball hf.differentiableOn hmap
    (show d ∈ ball w ((1-q)*r) from hsmall)
  calc
    _ ≤ 8 / ((1-q)*r) * (r/K) := h.trans (mul_le_mul_of_nonneg_left hd (by positivity))
    _ = 8 / (1-q) / K := by field_simp
    _ < ε := (div_lt_iff₀ kp).mpr (by
      have := (div_lt_iff₀ (hr.trans he)).mp hK
      linarith)

private lemma excludes {c : ℂ} (hc : c ∈ frontier mandelbrotSet) (hd : denseAt c)
    (recurs : ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ k ≥ N, ‖orbit k c‖ < ε)
    {b a : ℝ} (hb0 : 0 < b) (hb1 : b < 1) (ha : 0 < a)
    (large : ∃ᶠ n in atTop, ∃ r : ℝ, 0 < r ∧
      (∀ z ∈ ball c r, ‖orbit n z‖ ≤ 4) ∧
      ∃ z ∈ ball c (b*r), a ≤ dist (orbit n z) (orbit n c)) : False := by
  obtain ⟨n,hn,good⟩ := exists_seq_forall_of_frequently large
  choose r hr hb z hz ha' using good
  have hl := shrink hc hn hr hb
  obtain ⟨p,_,φ,hφ,hp⟩ := (isCompact_closedBall (0 : ℂ) 2).tendsto_subseq
    (x := fun i => orbit (n i) c) fun i => mem_closedBall_zero_iff.mpr (bnd hc _)
  obtain ⟨q,hbq,hq⟩ := exists_between hb1
  have hq0 := hb0.trans hbq
  obtain ⟨δ,hδ,covering⟩ := imageDisk (div_pos hb0 hq0) ((div_lt_one hq0).mpr hbq) ha
  have close := hp.eventually (ball_mem_nhds p (show 0 < δ/4 by positivity))
  obtain ⟨i,hi⟩ := close.exists
  obtain ⟨y,hy,j,hj⟩ := escape hc recurs (n (φ i)) (show 0 < δ/4 by positivity)
  have hpy : dist y p < δ/2 := by
    have h1 : dist (orbit (n (φ i)) c) p < δ/4 := hi
    rw [mem_ball] at hy
    linarith [dist_triangle y (orbit (n (φ i)) c) p]
  obtain ⟨ε,hε,he⟩ := stableEscape hj
  obtain ⟨K,hK⟩ := exists_nat_gt (max (1/(1-q)) ((8/(1-q))/ε))
  obtain ⟨kp,ke⟩ := max_lt_iff.mp hK
  have kpos : 0 < (K : ℝ) := lt_trans (one_div_pos.mpr (sub_pos.mpr hq)) kp
  have pick (m : ℕ) (hm : dist (orbit (n (φ m)) c) p < δ/4) :
      ∃ w ∈ ball c (q*r (φ m)), orbit (n (φ m)) w = y := by
    have sub : ball c (q*r (φ m)) ⊆ ball c (r (φ m)) :=
      ball_subset_ball ((mul_lt_of_lt_one_left (hr _) hq).le)
    have hz' : dist (z (φ m)) c < b / q * (q * r (φ m)) := by
      rw [← mul_assoc, div_mul_cancel₀ _ hq0.ne']
      exact hz _
    apply covering _ _ _ _ (pdiff _) (mul_pos hq0 (hr _)) (bnd hc _)
      (fun w hw => hb _ w (sub hw)) hz' (ha' _)
    change dist y (orbit (n (φ m)) c) < δ
    linarith [dist_triangle_right y (orbit (n (φ m)) c) p]
  choose! w hw hw' using pick
  have ht : Tendsto (fun m => r (φ m) / K) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, .of_forall fun m => div_pos (hr _) kpos⟩
    simpa using (hl.comp hφ.tendsto_atTop).div_const (K : ℝ)
  have hnear := hd K w _ ht (by
    filter_upwards [close] with m hm
    rw [dist_comm, mul_div_cancel₀ _ kpos.ne']
    exact (mem_ball.mp (hw m hm)).le.trans (mul_lt_of_lt_one_left (hr _) hq).le)
  obtain ⟨m,⟨d,hdf,hdis⟩,hm,hs⟩ :=
    (hnear.and (close.and ((hl.comp hφ.tendsto_atTop).eventually (gt_mem_nhds hε)))).exists
  obtain ⟨h1,h2⟩ := nearby (pdiff _) (hb (φ m)) (hr _) hs hq kpos kp ke (hw m hm) hdis
  rw [hw' m hm] at h2
  have hh := he d _ h1 h2
  have hle := bnd hdf (j+n (φ m))
  unfold orbit dyn at hh hle
  rw [iterate_add_apply] at hle
  exact hh.not_ge hle

private theorem solved :
    ∀ᵐ c : ℂ ∂volume, c ∈ frontier mandelbrotSet →
      (∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ k ≥ N, ‖orbit k c‖ < ε) →
      ∀ b : ℝ, 0 < b → b < 1 → ∀ a : ℝ, 0 < a → ∀ᶠ n in atTop,
        ∀ r : ℝ, 0 < r → (∀ z ∈ ball c r, ‖orbit n z‖ ≤ 4) →
          ∀ z ∈ ball c (b*r), dist (orbit n z) (orbit n c) < a := by
  filter_upwards [almost_dense] with c hc
  intro hf recurs b hb hb' a ha
  have h := excludes hf (hc hf) recurs hb hb' ha
  simpa only [not_exists, not_and, not_le] using (not_frequently.mp h)

end
end OMA.P_Mandelbrot_volume_frontier_mandelbrotSet_eq_zero_R1_H2_R1_H2_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Mandelbrot_volume_frontier_mandelbrotSet_eq_zero_R1_H2_R1_H2_R1_H1_R1.H1 := by
  exact OMA.P_Mandelbrot_volume_frontier_mandelbrotSet_eq_zero_R1_H2_R1_H2_R1_H1_R1_H1.solved
