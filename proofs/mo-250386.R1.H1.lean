import OMAReductions.R_mo_250386_R1

-- Credit: @bigdegenenergy
open scoped Manifold ContDiff
open OMA.S_mo_250386

private theorem rotation_nontrivial (n k : ℕ) (M N : Type)
    [TopologicalSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin k)) N]
    [IsManifold (𝓡 k) ∞ N]
    (e : M ≃ₘ^∞⟮𝓡 n, (𝓡 1).prod (𝓡 k)⟯ (Circle × N)) :
    ¬ HasOnlyTrivialCircleAction n M := by
  let act : Circle × M → M := fun p => e.symm (p.1 * (e p.2).1, (e p.2).2)
  have he : ContMDiff ((𝓡 1).prod (𝓡 n)) ((𝓡 1).prod (𝓡 k)) ∞
      (fun p : Circle × M => e p.2) := e.contMDiff.comp contMDiff_snd
  have hfst : ContMDiff ((𝓡 1).prod (𝓡 n)) (𝓡 1) ∞
      (fun p : Circle × M => p.1) := contMDiff_fst
  have hm : ContMDiff ((𝓡 1).prod (𝓡 n)) (𝓡 1) ∞ (fun p : Circle × M => p.1 * (e p.2).1) :=
    hfst.mul he.fst
  have hs : ContMDiff ((𝓡 1).prod (𝓡 n)) (𝓡 n) ∞ act :=
    e.symm.contMDiff.comp (hm.prodMk he.snd)
  intro h
  have h₁ (x : M) : act (1, x) = x := by simp [act]
  have h₂ (z w : Circle) (x : M) : act (z * w, x) = act (z, act (w, x)) := by
    simp [act, mul_assoc]
  obtain ⟨x⟩ := (inferInstance : Nonempty M)
  let z : Circle := -1
  have hz : z ≠ 1 := Circle.neg_ne_self 1
  have hz' := congrArg (fun y : M => (e y).1) (h act hs h₁ h₂ z x)
  have : z * (e x).1 = 1 * (e x).1 := by simpa [act] using hz'
  exact hz (mul_right_cancel this)

open Filter Set Function
open scoped Topology

section Orientation
variable {n : ℕ} {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

private def coords (a b : OpenPartialHomeomorph M (E n)) (f : M → M) : E n → E n :=
  b ∘ f ∘ a.symm

private noncomputable def jac (a b : OpenPartialHomeomorph M (E n)) (f : M → M) (x : M) : ℝ :=
  (fderiv ℝ (coords a b f) (a x)).toLinearMap.det

private theorem coords_smooth (A : OrientedAtlas n M) {a b : OpenPartialHomeomorph M (E n)}
    (ha : a ∈ A.charts) (hb : b ∈ A.charts) {f : M → M} {x : M}
    (hx : x ∈ a.source) (hy : f x ∈ b.source) (hf : ContMDiffAt (𝓡 n) (𝓡 n) ∞ f x) :
    ContDiffAt ℝ ∞ (coords a b f) (a x) := by
  have hi := contMDiffAt_symm_of_mem_maximalAtlas (A.subset_maximalAtlas a ha) (a.map_source hx)
  have ho := contMDiffAt_of_mem_maximalAtlas (A.subset_maximalAtlas b hb) hy
  exact ((ho.comp x hf).comp_of_eq hi (a.left_inv hx)).contDiffAt

private theorem coords_comp_germ {a b c : OpenPartialHomeomorph M (E n)} {x : M}
    {f g : M → M} (hx : x ∈ a.source) (hy : f x ∈ b.source) (hf : ContinuousAt f x) :
    coords b c g ∘ coords a b f =ᶠ[𝓝 (a x)] coords a c (g ∘ f) := by
  have hi : ContinuousAt a.symm (a x) := a.symm.continuousAt (a.map_source hx)
  have h : ContinuousAt (f ∘ a.symm) (a x) := hf.comp_of_eq hi (a.left_inv hx)
  have hm : ∀ᶠ z in 𝓝 (a x), f (a.symm z) ∈ b.source :=
    h (b.open_source.mem_nhds (by simpa [a.left_inv hx] using hy))
  filter_upwards [hm] with z hz
  simp only [coords, comp_apply, b.left_inv hz]

private theorem jac_comp (A : OrientedAtlas n M) {a b c : OpenPartialHomeomorph M (E n)}
    (ha : a ∈ A.charts) (hb : b ∈ A.charts) (hc : c ∈ A.charts)
    {x : M} {f g : M → M} (hx : x ∈ a.source) (hy : f x ∈ b.source)
    (hz : g (f x) ∈ c.source) (hf : ContMDiffAt (𝓡 n) (𝓡 n) ∞ f x)
    (hg : ContMDiffAt (𝓡 n) (𝓡 n) ∞ g (f x)) :
    jac a c (g ∘ f) x = jac b c g (f x) * jac a b f x := by
  have hpt : coords a b f (a x) = b (f x) := by simp [coords, a.left_inv hx]
  have h₁ := (coords_smooth A ha hb hx hy hf).differentiableAt (by simp)
  have h₂ := (coords_smooth A hb hc hy hz hg).differentiableAt (by simp)
  rw [← hpt] at h₂
  unfold jac
  rw [← (coords_comp_germ hx hy hf.continuousAt (g := g) (c := c)).fderiv_eq,
    fderiv_comp (a x) h₂ h₁, hpt, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]

private theorem jac_id_same {a : OpenPartialHomeomorph M (E n)} {x : M} (hx : x ∈ a.source) :
    jac a a id x = 1 := by
  have h : coords a a id =ᶠ[𝓝 (a x)] id := by
    filter_upwards [a.open_target.mem_nhds (a.map_source hx)] with z hz
    simpa [coords] using a.right_inv hz
  simp [jac, h.fderiv_eq, fderiv_id]

private theorem jac_change (A : OrientedAtlas n M) {a b c d : OpenPartialHomeomorph M (E n)}
    (ha : a ∈ A.charts) (hb : b ∈ A.charts) (hc : c ∈ A.charts) (hd : d ∈ A.charts)
    {f : M → M} {x : M} (hx : x ∈ a.source) (hx' : x ∈ c.source)
    (hy : f x ∈ b.source) (hy' : f x ∈ d.source) (hf : ContMDiff (𝓡 n) (𝓡 n) ∞ f) :
    ∃ r s : ℝ, 0 < r ∧ 0 < s ∧ jac c d f x = r * (jac a b f x * s) := by
  have H₁ := jac_comp A hc ha hb hx' hx hy contMDiffAt_id hf.contMDiffAt
  have H₂ := jac_comp A hc hb hd hx' hy hy' hf.contMDiffAt contMDiffAt_id
  refine ⟨jac b d id (f x), jac c a id x, A.pos_det b hb d hd (f x) ⟨hy, hy'⟩,
    A.pos_det c hc a ha x ⟨hx', hx⟩, ?_⟩
  simp only [id, comp_id, id_comp] at H₁ H₂
  exact H₂.trans (congrArg (jac b d id (f x) * ·) H₁)

private theorem sign_in_chart (A : OrientedAtlas n M) {a b : OpenPartialHomeomorph M (E n)}
    (ha : a ∈ A.charts) (hb : b ∈ A.charts) {f : M → M} {x : M}
    (hx : x ∈ a.source) (hy : f x ∈ b.source) (hf : ContMDiff (𝓡 n) (𝓡 n) ∞ f) :
    localSign n M A f x = if 0 < jac a b f x then 1 else if jac a b f x < 0 then -1 else 0 := by
  classical
  have hp : HasPositiveJacobian n M A f x ↔ 0 < jac a b f x := by
    constructor
    · rintro ⟨c, hc, d, hd, hx', hy', h⟩
      obtain ⟨r, s, hr, hs, he⟩ := jac_change A hc hd ha hb hx' hx hy' hy hf
      rw [he]
      exact mul_pos hr (mul_pos h hs)
    · exact fun h => ⟨a, ha, b, hb, hx, hy, h⟩
  have hn : HasNegativeJacobian n M A f x ↔ jac a b f x < 0 := by
    constructor
    · rintro ⟨c, hc, d, hd, hx', hy', h⟩
      obtain ⟨r, s, hr, hs, he⟩ := jac_change A hc hd ha hb hx' hx hy' hy hf
      rw [he]
      exact mul_neg_of_pos_of_neg hr (mul_neg_of_neg_of_pos h hs)
    · exact fun h => ⟨a, ha, b, hb, hx, hy, h⟩
  simp only [localSign, hp, hn]

private theorem jac_continuousAt (A : OrientedAtlas n M) {a b : OpenPartialHomeomorph M (E n)}
    (ha : a ∈ A.charts) (hb : b ∈ A.charts) {f : M → M} {x : M}
    (hx : x ∈ a.source) (hy : f x ∈ b.source) (hf : ContMDiff (𝓡 n) (𝓡 n) ∞ f) :
    ContinuousAt (jac a b f) x := by
  have H := (coords_smooth A ha hb hx hy hf.contMDiffAt).continuousAt_fderiv (by simp)
  exact (ContinuousLinearMap.continuous_det.continuousAt.comp H).comp (a.continuousAt hx)

private theorem jac_ne_zero (A : OrientedAtlas n M) {a b : OpenPartialHomeomorph M (E n)}
    (ha : a ∈ A.charts) (hb : b ∈ A.charts) {f g : M → M} {x : M}
    (hx : x ∈ a.source) (hy : f x ∈ b.source) (hgx : g (f x) = x)
    (hf : ContMDiffAt (𝓡 n) (𝓡 n) ∞ f x) (hg : ContMDiffAt (𝓡 n) (𝓡 n) ∞ g (f x))
    (hinv : f ∘ g =ᶠ[𝓝 (f x)] id) : jac a b f x ≠ 0 := by
  have hgmem : g (f x) ∈ a.source := by rwa [hgx]
  have hh := jac_comp A hb ha hb (f := g) (g := f) hy hgmem (by simpa [hgx] using hy) hg
    (show ContMDiffAt (𝓡 n) (𝓡 n) ∞ f (g (f x)) by rwa [hgx])
  have hc : coords b b (f ∘ g) =ᶠ[𝓝 (b (f x))] coords b b id := by
    have ht := (b.symm.continuousAt (b.map_source hy)).tendsto
    rw [b.left_inv hy] at ht
    have H := hinv.comp_tendsto ht
    filter_upwards [H] with z hz
    exact congrArg b hz
  have he : jac b b (f ∘ g) (f x) = 1 := by
    rw [jac, hc.fderiv_eq, ← jac, jac_id_same hy]
  rw [he, hgx] at hh
  intro h
  simp [h] at hh

private theorem sign_constant [PreconnectedSpace M] (A : OrientedAtlas n M)
    {f : M → M} (hf : ContMDiff (𝓡 n) (𝓡 n) ∞ f)
    (hreg : ∀ x, ∃ g : M → M, g (f x) = x ∧ ContMDiffAt (𝓡 n) (𝓡 n) ∞ g (f x) ∧
      f ∘ g =ᶠ[𝓝 (f x)] id) :
    (∀ x, IsRegularPoint n M A f x) ∧ (∀ x, localSign n M A f x = 1 ∨ localSign n M A f x = -1) ∧
      ∀ x y, localSign n M A f x = localSign n M A f y := by
  classical
  have hj (x : M) (a b : OpenPartialHomeomorph M (E n)) (ha : a ∈ A.charts)
      (hb : b ∈ A.charts) (hx : x ∈ a.source) (hy : f x ∈ b.source) : jac a b f x ≠ 0 := by
    obtain ⟨g, hgx, hg, hi⟩ := hreg x
    exact jac_ne_zero A ha hb hx hy hgx hf.contMDiffAt hg hi
  have hn (x : M) : ∃ a ∈ A.charts, ∃ b ∈ A.charts, x ∈ a.source ∧ f x ∈ b.source := by
    obtain ⟨a, ha, hx⟩ := A.covers x
    obtain ⟨b, hb, hy⟩ := A.covers (f x)
    exact ⟨a, ha, b, hb, hx, hy⟩
  refine ⟨?_, ?_, ?_⟩
  · intro x
    obtain ⟨a, ha, b, hb, hx, hy⟩ := hn x
    rcases lt_or_gt_of_ne (hj x a b ha hb hx hy) with h | h
    · exact Or.inr ⟨a, ha, b, hb, hx, hy, h⟩
    · exact Or.inl ⟨a, ha, b, hb, hx, hy, h⟩
  · intro x
    obtain ⟨a, ha, b, hb, hx, hy⟩ := hn x
    rw [sign_in_chart A ha hb hx hy hf]
    rcases lt_or_gt_of_ne (hj x a b ha hb hx hy) with h | h
    · simp [h, not_lt_of_gt h]
    · simp [h]
  · apply IsLocallyConstant.apply_eq_of_preconnectedSpace
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    obtain ⟨a, ha, b, hb, hx, hy⟩ := hn x
    have H := jac_continuousAt A ha hb hx hy hf
    have hax := a.open_source.mem_nhds hx
    have hbx : ∀ᶠ z in 𝓝 x, f z ∈ b.source := hf.continuous.continuousAt (b.open_source.mem_nhds hy)
    rw [sign_in_chart A ha hb hx hy hf]
    rcases lt_or_gt_of_ne (hj x a b ha hb hx hy) with h | h
    · filter_upwards [hax, hbx, H.eventually_lt continuousAt_const h] with z hz hw hneg
      rw [sign_in_chart A ha hb hz hw hf]
      simp [h, hneg, not_lt_of_gt h, not_lt_of_gt hneg]
    · filter_upwards [hax, hbx, continuousAt_const.eventually_lt H h] with z hz hw hpos
      rw [sign_in_chart A ha hb hz hw hf]
      simp [h, hpos]

end Orientation

private noncomputable def rootAt (z w : Circle) : Circle :=
  z * Circle.exp (Complex.arg ((w / z ^ 2 : Circle) : ℂ) / 2)

private theorem exp_half_sq (t : ℝ) : Circle.exp (t / 2) ^ 2 = Circle.exp t := by
  rw [← Circle.exp_natCast_mul]
  push_cast
  congr 1 <;> ring

private theorem rootAt_sq (z w : Circle) : rootAt z w ^ 2 = w := by
  rw [rootAt, mul_pow, exp_half_sq, Circle.exp_arg, mul_div_cancel]

private theorem rootAt_self (z : Circle) : rootAt z (z ^ 2) = z := by
  simp [rootAt]

private theorem rootAt_smooth (z : Circle) : ContMDiffAt (𝓡 1) (𝓡 1) ∞ (rootAt z) (z ^ 2) := by
  have hlog : ContDiffAt ℝ ∞ Complex.log (1 : ℂ) :=
    (Complex.contDiffAt_log Complex.one_mem_slitPlane).restrict_scalars ℝ
  have him : ContDiff ℝ ∞ (fun w : ℂ => w.im / 2) :=
    Complex.imCLM.contDiff.div_const 2
  have harg : ContDiffAt ℝ ∞ (fun w : ℂ => w.arg / 2) 1 := by
    simpa only [Complex.log_im, comp_def] using him.contDiffAt.comp (1 : ℂ) hlog
  have hdiv : ContMDiff (𝓡 1) (𝓡 1) ∞ (fun w : Circle => w / z ^ 2) :=
    contMDiff_id.div contMDiff_const
  letI : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  have hc : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun w : Circle => (w : ℂ)) :=
    contMDiff_coe_sphere (E := ℂ) (n := 1)
  have hd : ContMDiffAt (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun w : Circle => ((w / z ^ 2 : Circle) : ℂ)) (z ^ 2) :=
    (hc.comp hdiv).contMDiffAt
  have ha : ContMDiffAt (𝓡 1) 𝓘(ℝ, ℝ) ∞ (fun w : Circle => Complex.arg ((w / z ^ 2 : Circle) : ℂ) / 2) (z ^ 2) :=
    harg.contMDiffAt.comp_of_eq hd (by simp)
  exact contMDiffAt_const.mul ((contMDiff_circleExp.contMDiffAt).comp (z ^ 2) ha)

private theorem circle_sq_fiber (r z : Circle) : z ^ 2 = r ^ 2 ↔ z = r ∨ z = -r := by
  simp only [← Circle.coe_inj, Circle.coe_pow, Circle.coe_neg, sq_eq_sq_iff_eq_or_eq_neg]

private theorem doubling_degree (n k : ℕ) (M N : Type)
    [TopologicalSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin k)) N]
    [IsManifold (𝓡 k) ∞ N]
    (A : OrientedAtlas n M)
    (e : M ≃ₘ^∞⟮𝓡 n, (𝓡 1).prod (𝓡 k)⟯ (Circle × N)) :
    ∃ f d, HasSmoothDegree n M A f d ∧ |d| = 2 := by
  classical
  let F : Circle × N → Circle × N := fun p => (p.1 ^ 2, p.2)
  let f : M → M := fun x => e.symm (F (e x))
  have hfst : ContMDiff ((𝓡 1).prod (𝓡 k)) (𝓡 1) ∞ (Prod.fst : Circle × N → Circle) := contMDiff_fst
  have hF : ContMDiff ((𝓡 1).prod (𝓡 k)) ((𝓡 1).prod (𝓡 k)) ∞ F :=
    (hfst.pow 2).prodMk contMDiff_snd
  have hf : ContMDiff (𝓡 n) (𝓡 n) ∞ f := e.symm.contMDiff.comp (hF.comp e.contMDiff)
  have hreg (x : M) : ∃ g : M → M, g (f x) = x ∧ ContMDiffAt (𝓡 n) (𝓡 n) ∞ g (f x) ∧
      f ∘ g =ᶠ[𝓝 (f x)] id := by
    let G : Circle × N → Circle × N := fun p => (rootAt (e x).1 p.1, p.2)
    have hG : ContMDiffAt ((𝓡 1).prod (𝓡 k)) ((𝓡 1).prod (𝓡 k)) ∞ G (F (e x)) :=
      ((rootAt_smooth (e x).1).comp (F (e x)) hfst.contMDiffAt).prodMk contMDiffAt_snd
    refine ⟨fun y => e.symm (G (e y)), ?_, ?_, ?_⟩
    · simp [f, F, G, rootAt_self]
    · have heq : e (f x) = F (e x) := by simp [f]
      exact e.symm.contMDiff.contMDiffAt.comp (f x) (hG.comp_of_eq e.contMDiff.contMDiffAt heq)
    · apply Eventually.of_forall
      intro y
      simp [f, F, G, rootAt_sq]
  obtain ⟨hr, hs, hc⟩ := sign_constant A hf hreg
  obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
  let s₀ := localSign n M A f x₀
  refine ⟨f, s₀ + s₀, ⟨hf, ⟨x₀, fun x _ => hr x⟩, ?_⟩, ?_⟩
  · intro y _
    let r := rootAt 1 (e y).1
    have hr' : r ^ 2 = (e y).1 := rootAt_sq _ _
    let u := e.symm (r, (e y).2)
    let v := e.symm (-r, (e y).2)
    have huv : u ≠ v := by
      intro h
      have h' := congrArg (fun w : M => (e w).1) h
      exact Circle.neg_ne_self r (by simpa [u, v] using h'.symm)
    refine ⟨{u, v}, ?_, ?_⟩
    · intro x
      have hxy : f x = y ↔ (e x).1 ^ 2 = (e y).1 ∧ (e x).2 = (e y).2 := by
        rw [← e.injective.eq_iff]
        simp [f, F, Prod.ext_iff]
      have hu : x = u ↔ (e x).1 = r ∧ (e x).2 = (e y).2 := by
        rw [← e.injective.eq_iff]
        simp [u, Prod.ext_iff]
      have hv : x = v ↔ (e x).1 = -r ∧ (e x).2 = (e y).2 := by
        rw [← e.injective.eq_iff]
        simp [v, Prod.ext_iff]
      rw [Finset.mem_insert, Finset.mem_singleton, hu, hv, hxy, ← hr', circle_sq_fiber]
      tauto
    · rw [Finset.sum_insert (by simpa using huv), Finset.sum_singleton, hc u x₀, hc v x₀]
  · rcases hs x₀ with h | h <;> change |localSign n M A f x₀ + localSign n M A f x₀| = 2 <;> norm_num [h]

theorem OMA.solution : OMA.R_mo_250386_R1.H1 := by
  intro n M _ _ _ _ _ _ _ A h
  obtain ⟨k, N, t, c, hm, ⟨e⟩⟩ := h
  letI := t
  letI := c
  letI := hm
  exact ⟨rotation_nontrivial n k M N e, doubling_degree n k M N A e⟩
