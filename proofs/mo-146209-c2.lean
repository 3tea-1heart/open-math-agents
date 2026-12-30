import OMAStatements.S_mo_146209_c2
import Mathlib

/-!
Embeddings of the open unit ball and frames.

Outline. `CF k` is the class of families of maps, depending on a point of a topological space, that have `k`
derivatives in the vector variable, all jointly continuous; it is stable under composition and under inverting maps.
With a partition of unity one builds centred coordinates `Hh (θ, ·) : M → E` for a frame `θ` at `p`: they vanish at
`p` and their derivative there is the inverse of `θ`. Their local inverses `G (θ, ·)` are defined on balls whose radius
`R θ` is a continuous positive function of `θ`; `x ↦ G (θ, R θ x)` is the homotopy inverse. An embedding `f` is joined
to `G (θ, R θ x)`, `θ` its frame at the origin, by shrinking the ball, then by the Alexander trick in the centred
coordinates, then by changing the radius.
-/

namespace OMA.Frames146209
open scoped Manifold ContDiff Topology
open Set Filter

/-! ### Families that are smooth in the second variable, with all derivatives jointly continuous -/

section calculus
variable {X : Type*} [TopologicalSpace X] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Derivative in the second variable. -/
noncomputable def dd {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (F : X × E → V) :
    X × E → (E →L[ℝ] V) := fun p => fderiv ℝ (fun y => F (p.1, y)) p.2

/-- `F` has `k` derivatives in the second variable on `Ω`, all jointly continuous. -/
def CF : (k : ℕ) → {V : Type} → [NormedAddCommGroup V] → [NormedSpace ℝ V] →
    (X × E → V) → Set (X × E) → Prop
  | 0, _, _, _, F, Ω => ContinuousOn F Ω
  | k + 1, _, _, _, F, Ω => ContinuousOn F Ω ∧
      (∀ p ∈ Ω, DifferentiableAt ℝ (fun y => F (p.1, y)) p.2) ∧ CF k (dd F) Ω

variable {V W Z : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem CF.cont {k : ℕ} {F : X × E → V} {Ω : Set (X × E)} (h : CF k F Ω) : ContinuousOn F Ω := by
  cases k with
  | zero => exact h
  | succ k => exact h.1

theorem CF.mono {k : ℕ} : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : X × E → V} {Ω Ω' : Set (X × E)}, CF k F Ω → Ω' ⊆ Ω → CF k F Ω' := by
  induction k with
  | zero => intro V _ _ F Ω Ω' h hs; exact ContinuousOn.mono h hs
  | succ k ih =>
    intro V _ _ F Ω Ω' h hs
    exact ⟨h.1.mono hs, fun p hp => h.2.1 p (hs hp), ih h.2.2 hs⟩

theorem CF.pred {k : ℕ} : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : X × E → V} {Ω : Set (X × E)}, CF (k + 1) F Ω → CF k F Ω := by
  induction k with
  | zero => intro V _ _ F Ω h; exact h.1
  | succ k ih => intro V _ _ F Ω h; exact ⟨h.1, h.2.1, ih h.2.2⟩

omit [NormedSpace ℝ E] in
theorem slice_nhds {Ω : Set (X × E)} (hΩ : IsOpen Ω) {p : X × E} (hp : p ∈ Ω) :
    ∀ᶠ y in 𝓝 p.2, (p.1, y) ∈ Ω :=
  (Continuous.prodMk_right p.1).continuousAt.eventually (hΩ.mem_nhds hp)

theorem dd_congr {F G : X × E → V} {Ω : Set (X × E)} (hΩ : IsOpen Ω) (h : EqOn F G Ω) :
    EqOn (dd F) (dd G) Ω := by
  intro p hp
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [slice_nhds hΩ hp] with y hy using h hy

theorem CF.congr {k : ℕ} : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F G : X × E → V} {Ω : Set (X × E)}, IsOpen Ω → CF k F Ω → EqOn G F Ω → CF k G Ω := by
  induction k with
  | zero => intro V _ _ F G Ω _ h e; exact ContinuousOn.congr h e
  | succ k ih =>
    intro V _ _ F G Ω hΩ h e
    refine ⟨h.1.congr e, fun p hp => ?_, ih hΩ h.2.2 (dd_congr hΩ e)⟩
    refine (h.2.1 p hp).congr_of_eventuallyEq ?_
    filter_upwards [slice_nhds hΩ hp] with y hy using e hy

theorem CF.of_local {k : ℕ} : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : X × E → V} {Ω : Set (X × E)},
    (∀ p ∈ Ω, ∃ O : Set (X × E), IsOpen O ∧ p ∈ O ∧ CF k F O) → CF k F Ω := by
  induction k with
  | zero =>
    intro V _ _ F Ω h p hp
    obtain ⟨O, hO, hpO, h⟩ := h p hp
    exact (ContinuousOn.continuousAt h (hO.mem_nhds hpO)).continuousWithinAt
  | succ k ih =>
    intro V _ _ F Ω h
    refine ⟨fun p hp => ?_, fun p hp => ?_, ih fun p hp => ?_⟩
    · obtain ⟨O, hO, hpO, h⟩ := h p hp
      exact (h.1.continuousAt (hO.mem_nhds hpO)).continuousWithinAt
    · obtain ⟨O, hO, hpO, h⟩ := h p hp
      exact h.2.1 p hpO
    · obtain ⟨O, hO, hpO, h⟩ := h p hp
      exact ⟨O, hO, hpO, h.2.2⟩

theorem CF.clm {k : ℕ} : ∀ {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (L : V →L[ℝ] W)
    {F : X × E → V} {Ω : Set (X × E)}, IsOpen Ω → CF k F Ω → CF k (fun p => L (F p)) Ω := by
  induction k with
  | zero => intro V W _ _ _ _ L F Ω _ h; exact L.continuous.comp_continuousOn h
  | succ k ih =>
    intro V W _ _ _ _ L F Ω hΩ h
    refine ⟨L.continuous.comp_continuousOn h.1,
      fun p hp => L.differentiableAt.comp _ (h.2.1 p hp), ?_⟩
    refine (ih (ContinuousLinearMap.compL ℝ E V W L) hΩ h.2.2).congr hΩ ?_
    intro p hp
    exact (L.hasFDerivAt.comp p.2 (h.2.1 p hp).hasFDerivAt).fderiv

theorem CF.add {k : ℕ} : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F G : X × E → V} {Ω : Set (X × E)}, IsOpen Ω → CF k F Ω → CF k G Ω →
    CF k (fun p => F p + G p) Ω := by
  induction k with
  | zero => intro V _ _ F G Ω _ h h'; exact ContinuousOn.add h h'
  | succ k ih =>
    intro V _ _ F G Ω hΩ h h'
    refine ⟨h.1.add h'.1, fun p hp => (h.2.1 p hp).add (h'.2.1 p hp), ?_⟩
    refine (ih hΩ h.2.2 h'.2.2).congr hΩ ?_
    intro p hp
    exact ((h.2.1 p hp).hasFDerivAt.add (h'.2.1 p hp).hasFDerivAt).fderiv

theorem CF.bilin {k : ℕ} : ∀ {V W Z : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (B : V →L[ℝ] W →L[ℝ] Z) {F : X × E → V} {G : X × E → W} {Ω : Set (X × E)}, IsOpen Ω →
    CF k F Ω → CF k G Ω → CF k (fun p => B (F p) (G p)) Ω := by
  induction k with
  | zero =>
    intro V W Z _ _ _ _ _ _ B F G Ω _ h h'
    exact (B.continuous.comp_continuousOn h).clm_apply h'
  | succ k ih =>
    intro V W Z _ _ _ _ _ _ B F G Ω hΩ h h'
    refine ⟨(B.continuous.comp_continuousOn h.1).clm_apply h'.1,
      fun p hp => (B.hasFDerivAt_of_bilinear (h.2.1 p hp).hasFDerivAt
        (h'.2.1 p hp).hasFDerivAt).differentiableAt, ?_⟩
    refine ((ih (B.precompR E) hΩ h.pred h'.2.2).add hΩ
      (ih (B.precompL E) hΩ h.2.2 h'.pred)).congr hΩ ?_
    intro p hp
    exact (B.hasFDerivAt_of_bilinear (h.2.1 p hp).hasFDerivAt (h'.2.1 p hp).hasFDerivAt).fderiv

/-- Functions of the parameter only. -/
theorem CF.param {k : ℕ} : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a : X → V} {Ω : Set (X × E)}, ContinuousOn (fun p : X × E => a p.1) Ω →
    CF k (fun p : X × E => a p.1) Ω := by
  induction k with
  | zero => intro V _ _ a Ω h; exact h
  | succ k ih =>
    intro V _ _ a Ω h
    refine ⟨h, fun p _ => differentiableAt_const (a p.1), ?_⟩
    have : dd (fun p : X × E => a p.1) = fun p => (fun _ : X => (0 : E →L[ℝ] V)) p.1 := by
      funext p; simp [dd]
    rw [this]
    exact ih (a := fun _ : X => (0 : E →L[ℝ] V)) continuousOn_const

/-- Smooth functions of the second variable only. -/
theorem CF.of_contDiffOn {k : ℕ} : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {φ : E → V} {O : Set E}, IsOpen O → ContDiffOn ℝ ∞ φ O →
    CF k (fun p : X × E => φ p.2) (Prod.snd ⁻¹' O) := by
  induction k with
  | zero =>
    intro V _ _ φ O _ h
    exact h.continuousOn.comp continuousOn_snd (fun p hp => hp)
  | succ k ih =>
    intro V _ _ φ O hO h
    refine ⟨h.continuousOn.comp continuousOn_snd (fun p hp => hp), fun p hp =>
      (h.contDiffAt (hO.mem_nhds hp)).differentiableAt (by simp), ?_⟩
    exact ih hO ((contDiffOn_infty_iff_fderiv_of_isOpen hO).1 h).2

theorem CF.snd {k : ℕ} {Ω : Set (X × E)} : CF k (fun p : X × E => p.2) Ω :=
  (CF.of_contDiffOn (φ := fun y : E => y) isOpen_univ contDiffOn_id).mono (by simp)

/-- Change of parameter. -/
theorem CF.reparam {Y : Type*} [TopologicalSpace Y] {k : ℕ} : ∀ {V : Type} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {F : X × E → V} {Ω : Set (X × E)} {q : Y → X} {Ω' : Set (Y × E)},
    CF k F Ω → ContinuousOn (fun p : Y × E => q p.1) Ω' → (∀ p ∈ Ω', (q p.1, p.2) ∈ Ω) →
    CF k (fun p : Y × E => F (q p.1, p.2)) Ω' := by
  induction k with
  | zero =>
    intro V _ _ F Ω q Ω' h hq hm
    exact ContinuousOn.comp h (hq.prodMk continuousOn_snd) hm
  | succ k ih =>
    intro V _ _ F Ω q Ω' h hq hm
    exact ⟨h.1.comp (hq.prodMk continuousOn_snd) hm, fun p hp => h.2.1 _ (hm p hp),
      ih h.2.2 hq hm⟩

/-- Composition in the second variable. -/
theorem CF.comp {k : ℕ} : ∀ {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {G : X × W → V} {F : X × E → W}
    {Ω : Set (X × E)} {O : Set (X × W)}, IsOpen Ω → IsOpen O → CF k G O → CF k F Ω →
    (∀ p ∈ Ω, (p.1, F p) ∈ O) → CF k (fun p => G (p.1, F p)) Ω := by
  induction k with
  | zero =>
    intro V W _ _ _ _ G F Ω O _ _ hG hF hm
    exact ContinuousOn.comp hG (continuousOn_fst.prodMk hF) hm
  | succ k ih =>
    intro V W _ _ _ _ G F Ω O hΩ hO hG hF hm
    have key : ∀ p ∈ Ω, HasFDerivAt (fun y => G (p.1, F (p.1, y)))
        ((dd G (p.1, F p)).comp (dd F p)) p.2 := fun p hp =>
      HasFDerivAt.comp (g := fun w => G (p.1, w)) p.2
        (hG.2.1 _ (hm p hp)).hasFDerivAt (hF.2.1 p hp).hasFDerivAt
    refine ⟨hG.1.comp (continuousOn_fst.prodMk hF.1) hm, fun p hp => (key p hp).differentiableAt, ?_⟩
    have h1 := ih hΩ hO hG.2.2 hF.pred hm
    refine (CF.bilin (ContinuousLinearMap.compL ℝ E W V) hΩ h1 hF.2.2).congr hΩ ?_
    intro p hp
    exact (key p hp).fderiv

theorem CF.contDiffOn_slice {k : ℕ} : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : X × E → V} {Ω : Set (X × E)}, IsOpen Ω → CF k F Ω → ∀ x : X,
    ContDiffOn ℝ k (fun y => F (x, y)) {y | (x, y) ∈ Ω} := by
  induction k with
  | zero =>
    intro V _ _ F Ω _ h x
    rw [Nat.cast_zero, contDiffOn_zero]
    exact ContinuousOn.comp (g := F) h (Continuous.prodMk_right x).continuousOn (fun y hy => hy)
  | succ k ih =>
    intro V _ _ F Ω hΩ h x
    have ho : IsOpen {y | (x, y) ∈ Ω} := hΩ.preimage (Continuous.prodMk_right x)
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen ho]
    refine ⟨fun y hy => (h.2.1 (x, y) hy).differentiableWithinAt, by simp, ih hΩ h.2.2 x⟩

theorem CF.iterated {k : ℕ} : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : X × E → V} {Ω : Set (X × E)}, CF k F Ω →
    ContinuousOn (fun p : X × E => iteratedFDeriv ℝ k (fun y => F (p.1, y)) p.2) Ω := by
  induction k with
  | zero =>
    intro V _ _ F Ω h
    simp only [iteratedFDeriv_zero_eq_comp]
    exact (LinearIsometryEquiv.continuous _).comp_continuousOn h
  | succ k ih =>
    intro V _ _ F Ω h
    simp only [iteratedFDeriv_succ_eq_comp_right]
    exact (LinearIsometryEquiv.continuous _).comp_continuousOn (ih h.2.2)

theorem CF.of_iterated {k : ℕ} : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : X × E → V} {Ω : Set (X × E)},
    (∀ j ≤ k, ContinuousOn (fun p : X × E => iteratedFDeriv ℝ j (fun y => F (p.1, y)) p.2) Ω) →
    (∀ p ∈ Ω, ContDiffAt ℝ ∞ (fun y => F (p.1, y)) p.2) → CF k F Ω := by
  have h0 : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : X × E → V} {Ω : Set (X × E)},
    ContinuousOn (fun p : X × E => iteratedFDeriv ℝ 0 (fun y => F (p.1, y)) p.2) Ω →
    ContinuousOn F Ω := by
    intro V _ _ F Ω h
    simp only [iteratedFDeriv_zero_eq_comp] at h
    have := (continuousMultilinearCurryFin0 ℝ E V).continuous.comp_continuousOn h
    refine this.congr fun p _ => ?_
    simp
  induction k with
  | zero => intro V _ _ F Ω h _; exact h0 (h 0 le_rfl)
  | succ k ih =>
    intro V _ _ F Ω h hs
    refine ⟨h0 (h 0 (by omega)), fun p hp => (hs p hp).differentiableAt (by simp),
      ih (fun j hj => ?_) (fun p hp => ?_)⟩
    · have := h (j + 1) (by omega)
      simp only [iteratedFDeriv_succ_eq_comp_right] at this
      have := (continuousMultilinearCurryRightEquiv' ℝ j E V).continuous.comp_continuousOn this
      refine this.congr fun p _ => ?_
      simp [dd]
    · exact (hs p hp).fderiv_right (by simp)

/-- All orders. -/
def CI (F : X × E → V) (Ω : Set (X × E)) : Prop := ∀ k, CF k F Ω

theorem CI.dd {F : X × E → V} {Ω : Set (X × E)} (h : CI F Ω) : CI (dd F) Ω := fun k => (h (k+1)).2.2

theorem CI.diff {F : X × E → V} {Ω : Set (X × E)} (h : CI F Ω) {p : X × E} (hp : p ∈ Ω) :
    HasFDerivAt (fun y => F (p.1, y)) (OMA.Frames146209.dd F p) p.2 :=
  ((h 1).2.1 p hp).hasFDerivAt

theorem CI.contDiffAt {F : X × E → V} {Ω : Set (X × E)} (hΩ : IsOpen Ω) (h : CI F Ω) {p : X × E}
    (hp : p ∈ Ω) : ContDiffAt ℝ ∞ (fun y => F (p.1, y)) p.2 := by
  rw [contDiffAt_infty]
  intro k
  exact ((h k).contDiffOn_slice hΩ p.1).contDiffAt
    ((hΩ.preimage (Continuous.prodMk_right p.1)).mem_nhds hp)

theorem CI.of_deriv {F : X × E → V} {F' : X × E → (E →L[ℝ] V)} {Ω : Set (X × E)} (hΩ : IsOpen Ω)
    (hc : ContinuousOn F Ω) (hd : ∀ p ∈ Ω, HasFDerivAt (fun y => F (p.1, y)) (F' p) p.2)
    (h : CI F' Ω) : CI F Ω := by
  intro k
  cases k with
  | zero => exact hc
  | succ k => exact ⟨hc, fun p hp => (hd p hp).differentiableAt,
      (h k).congr hΩ fun p hp => (hd p hp).fderiv⟩

/-- Joint continuity from joint continuity of the derivative, on a domain that is star-shaped
about `0` in the second variable. -/
theorem continuousOn_of_deriv {F : X × E → V} {F' : X × E → (E →L[ℝ] V)} {Ω : Set (X × E)}
    (hΩ : IsOpen Ω) (hstar : ∀ p ∈ Ω, ∀ s ∈ Icc (0:ℝ) 1, (p.1, s • p.2) ∈ Ω)
    (hd : ∀ p ∈ Ω, HasFDerivAt (fun y => F (p.1, y)) (F' p) p.2)
    (hc : ContinuousOn F' Ω) (h0 : ∀ x, F (x, 0) = 0) : ContinuousOn F Ω := by
  rintro ⟨x0, y0⟩ hp
  apply ContinuousAt.continuousWithinAt
  -- the difference of the two slices tends to zero
  have key : Tendsto (fun p : X × E => F p - F (x0, p.2)) (𝓝 (x0, y0)) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    set C : ℝ := ‖y0‖ + 1
    have hC : 0 < C := by positivity
    have hev : ∀ᶠ p : X × E in 𝓝 (x0, y0), ∀ s ∈ Icc (0:ℝ) 1,
        ((p.1, s • p.2) ∈ Ω ∧ (x0, s • p.2) ∈ Ω) ∧
          ‖F' (p.1, s • p.2) - F' (x0, s • p.2)‖ < ε / (2 * C) := by
      apply isCompact_Icc.eventually_forall_of_forall_eventually
      intro s hs
      have hm : (x0, s • y0) ∈ Ω := hstar _ hp s hs
      have c1 : ContinuousAt (fun z : (X × E) × ℝ => (z.1.1, z.2 • z.1.2)) ((x0, y0), s) := by
        fun_prop
      have c2 : ContinuousAt (fun z : (X × E) × ℝ => (x0, z.2 • z.1.2)) ((x0, y0), s) := by
        fun_prop
      have hF' : ContinuousAt F' (x0, s • y0) := hc.continuousAt (hΩ.mem_nhds hm)
      have d1 : ContinuousAt (fun z : (X × E) × ℝ => F' (z.1.1, z.2 • z.1.2)) ((x0, y0), s) :=
        ContinuousAt.comp (g := F') hF' c1
      have d2 : ContinuousAt (fun z : (X × E) × ℝ => F' (x0, z.2 • z.1.2)) ((x0, y0), s) :=
        ContinuousAt.comp (g := F') hF' c2
      have d3 := (d1.sub d2).norm
      have e3 : ∀ᶠ z : (X × E) × ℝ in 𝓝 ((x0, y0), s),
          ‖F' (z.1.1, z.2 • z.1.2) - F' (x0, z.2 • z.1.2)‖ < ε / (2 * C) := by
        apply d3.eventually_lt_const
        change ‖F' (x0, s • y0) - F' (x0, s • y0)‖ < _
        rw [sub_self, norm_zero]
        positivity
      filter_upwards [c1.eventually (hΩ.mem_nhds hm), c2.eventually (hΩ.mem_nhds hm), e3]
        with z h1 h2 h3 using ⟨⟨h1, h2⟩, h3⟩
    have hn : ∀ᶠ p : X × E in 𝓝 (x0, y0), ‖p.2‖ < C := by
      have : ContinuousAt (fun p : X × E => ‖p.2‖) (x0, y0) := by fun_prop
      exact this.eventually_lt_const (by simp [C])
    filter_upwards [hev, hn] with p h1 h2
    rw [dist_zero_right]
    have hder : ∀ s ∈ Icc (0:ℝ) 1, HasDerivWithinAt
        (fun s : ℝ => F (p.1, s • p.2) - F (x0, s • p.2))
        ((F' (p.1, s • p.2) - F' (x0, s • p.2)) p.2) (Icc 0 1) s := by
      intro s hs
      have hl : HasDerivAt (fun s : ℝ => s • p.2) p.2 s := by
        simpa using (hasDerivAt_id s).smul_const p.2
      have a1 := (hd _ (h1 s hs).1.1).comp_hasDerivAt s hl
      have a2 := (hd _ (h1 s hs).1.2).comp_hasDerivAt s hl
      exact (a1.sub a2).hasDerivWithinAt
    have hb := norm_image_sub_le_of_norm_deriv_le_segment_01' hder (C := ε / (2 * C) * C)
      (fun s hs => by
        have hs' : s ∈ Icc (0:ℝ) 1 := ⟨hs.1, hs.2.le⟩
        calc _ ≤ ‖F' (p.1, s • p.2) - F' (x0, s • p.2)‖ * ‖p.2‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ ε / (2 * C) * C := by
            gcongr
            exact (h1 s hs').2.le)
    simp only [one_smul, zero_smul, h0, sub_self, sub_zero] at hb
    have : ε / (2 * C) * C = ε / 2 := by field_simp
    calc _ ≤ ε / 2 := by rw [← this]; exact hb
      _ < ε := by linarith
  have h2 : Tendsto (fun p : X × E => F (x0, p.2)) (𝓝 (x0, y0)) (𝓝 (F (x0, y0))) := by
    have : ContinuousAt (fun y => F (x0, y)) y0 := (hd _ hp).continuousAt
    exact ContinuousAt.comp (g := fun y => F (x0, y)) (f := fun p : X × E => p.2) this
      continuousAt_snd
  have := key.add h2
  simp only [sub_add_cancel, zero_add] at this
  exact this

/-- The rescaled family `u (x, t y) / t`, with its limit at `t = 0`. -/
noncomputable def resc (u : X × E → V) : (X × ℝ) × E → V := fun p =>
  if p.1.2 = 0 then dd u (p.1.1, 0) p.2 else p.1.2⁻¹ • u (p.1.1, p.1.2 • p.2)

theorem resc_deriv {u : X × E → V} {Ω : Set (X × E)} (hu : CI u Ω) :
    ∀ p ∈ {p : (X × ℝ) × E | (p.1.1, p.1.2 • p.2) ∈ Ω},
      HasFDerivAt (fun y => resc u (p.1, y)) (dd u (p.1.1, p.1.2 • p.2)) p.2 := by
  rintro ⟨⟨x, t⟩, y⟩ hp
  by_cases ht : t = 0
  · subst ht
    simp only [resc, if_true, zero_smul]
    exact (dd u (x, 0)).hasFDerivAt
  · simp only [resc, ht, if_false]
    have hl : HasFDerivAt (fun y : E => t • y) (t • ContinuousLinearMap.id ℝ E) y :=
      (hasFDerivAt_id y).const_smul t
    have := ((hu.diff hp).comp y hl).const_smul t⁻¹
    refine this.congr_fderiv ?_
    ext v
    simp [ht]

theorem resc_CI {u : X × E → V} {Ω : Set (X × E)} (hΩ : IsOpen Ω)
    (hstar : ∀ p ∈ Ω, ∀ s ∈ Icc (0:ℝ) 1, (p.1, s • p.2) ∈ Ω)
    (hu : CI u Ω) (h0 : ∀ x, u (x, 0) = 0) :
    CI (resc u) {p : (X × ℝ) × E | (p.1.1, p.1.2 • p.2) ∈ Ω} := by
  have hO : IsOpen {p : (X × ℝ) × E | (p.1.1, p.1.2 • p.2) ∈ Ω} :=
    hΩ.preimage (by fun_prop)
  have hd := resc_deriv hu
  have hcd : CI (fun p : (X × ℝ) × E => dd u (p.1.1, p.1.2 • p.2))
      {p : (X × ℝ) × E | (p.1.1, p.1.2 • p.2) ∈ Ω} := by
    intro k
    have hG : CF k (fun p : (X × ℝ) × E => dd u (p.1.1, p.2)) {p | (p.1.1, p.2) ∈ Ω} :=
      (hu.dd k).reparam (q := fun z : X × ℝ => z.1) (by fun_prop) (fun p hp => hp)
    have hF : CF k (fun p : (X × ℝ) × E => p.1.2 • p.2)
        {p : (X × ℝ) × E | (p.1.1, p.1.2 • p.2) ∈ Ω} :=
      CF.bilin (ContinuousLinearMap.lsmul ℝ ℝ) hO
        (CF.param (a := fun z : X × ℝ => z.2) (by fun_prop)) CF.snd
    exact hG.comp hO (hΩ.preimage (by fun_prop)) hF (fun p hp => hp)
  refine CI.of_deriv hO (continuousOn_of_deriv hO ?_ hd (hcd 0) ?_) hd hcd
  · rintro ⟨⟨x, t⟩, y⟩ hp s hs
    have := hstar _ hp s hs
    simpa [smul_comm t s y] using this
  · rintro ⟨x, t⟩
    by_cases ht : t = 0 <;> simp [resc, ht, h0]

end calculus
end OMA.Frames146209

namespace OMA.Frames146209
open scoped Manifold ContDiff Topology
open Set Filter

section charts
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

theorem invertible_of_injective {T : E →L[ℝ] E} (h : Function.Injective T) : T.IsInvertible :=
  ⟨(LinearEquiv.ofInjectiveEndo (T : E →ₗ[ℝ] E) h).toContinuousLinearEquiv, by ext v; rfl⟩

omit [FiniteDimensional ℝ E] in
theorem inv_inj {T : E →L[ℝ] E} (h : T.IsInvertible) : Function.Injective T := by
  obtain ⟨e, rfl⟩ := h
  exact e.injective

omit [FiniteDimensional ℝ E] in
theorem chart_contMDiffAt [IsManifold 𝓘(ℝ, E) ∞ M] {c : OpenPartialHomeomorph M E}
    (hc : c ∈ atlas E M) {q : M} (hq : q ∈ c.source) : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c q :=
  contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc) hq

omit [FiniteDimensional ℝ E] in
theorem chart_symm_contMDiffAt [IsManifold 𝓘(ℝ, E) ∞ M] {c : OpenPartialHomeomorph M E}
    (hc : c ∈ atlas E M) {z : E} (hz : z ∈ c.target) :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c.symm z :=
  contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc) hz

theorem trans_diff [IsManifold 𝓘(ℝ, E) ∞ M] {c c' : OpenPartialHomeomorph M E}
    (hc : c ∈ atlas E M) (hc' : c' ∈ atlas E M) {q : M} (hq : q ∈ c.source) (hq' : q ∈ c'.source) :
    ∃ T : E →L[ℝ] E, T.IsInvertible ∧ HasFDerivAt (fun z => c (c'.symm z)) T (c' q) := by
  have diff : ∀ {c c' : OpenPartialHomeomorph M E}, c ∈ atlas E M → c' ∈ atlas E M →
      q ∈ c.source → q ∈ c'.source → DifferentiableAt ℝ (fun z => c (c'.symm z)) (c' q) := by
    intro c c' hc hc' hq hq'
    have h1 := chart_symm_contMDiffAt hc' (c'.map_source hq')
    have h2 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c (c'.symm (c' q)) := by
      rw [c'.left_inv hq']; exact chart_contMDiffAt hc hq
    exact (contMDiffAt_iff_contDiffAt.1 (h2.comp _ h1)).differentiableAt (by simp)
  have d1 := (diff hc hc' hq hq').hasFDerivAt
  have d2 := (diff hc' hc hq' hq).hasFDerivAt
  refine ⟨_, invertible_of_injective ?_, d1⟩
  have e : c (c'.symm (c' q)) = c q := by rw [c'.left_inv hq']
  have d3 := HasFDerivAt.comp (g := fun z => c' (c.symm z)) (c' q) (by rw [e]; exact d2) d1
  have h4 : (fun z => c' (c.symm (c (c'.symm z)))) =ᶠ[𝓝 (c' q)] fun z => z := by
    have ht : ∀ᶠ z in 𝓝 (c' q), z ∈ c'.target := c'.open_target.mem_nhds (c'.map_source hq')
    have hs : ∀ᶠ z in 𝓝 (c' q), c'.symm z ∈ c.source := by
      apply (c'.continuousAt_symm (c'.map_source hq')).eventually
      rw [c'.left_inv hq']; exact c.open_source.mem_nhds hq
    filter_upwards [ht, hs] with z h1 h2
    rw [c.left_inv h2, c'.right_inv h1]
  have h5 := (d3.congr_of_eventuallyEq h4.symm).unique (hasFDerivAt_id _)
  intro v w hvw
  have := congrArg (fun T : E →L[ℝ] E => T v) h5
  have h' := congrArg (fun T : E →L[ℝ] E => T w) h5
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at this h'
  rw [← this, ← h', hvw]

variable {Θ : Type*} [TopologicalSpace Θ]

/-- The family `H` read in a chart. -/
def loc (H : Θ × M → E) (c : OpenPartialHomeomorph M E) : Θ × E → E :=
  fun p => H (p.1, c.symm p.2)

/-- `H θ` is regular at `q`. -/
def Reg (H : Θ × M → E) (θ : Θ) (q : M) : Prop :=
  ∀ c ∈ atlas E M, q ∈ c.source → (dd (loc H c) (θ, c q)).IsInvertible

/-- Smooth family of maps from `M` to `E`. -/
def SF (H : Θ × M → E) : Prop := ∀ c ∈ atlas E M, CI (loc H c) (univ ×ˢ c.target)

variable [IsManifold 𝓘(ℝ, E) ∞ M] {H : Θ × M → E}

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem isOpen_dom (c : OpenPartialHomeomorph M E) : IsOpen ((univ : Set Θ) ×ˢ c.target) :=
  isOpen_univ.prod c.open_target

theorem Reg.of_one (hH : SF H) {θ : Θ} {q : M} {c : OpenPartialHomeomorph M E}
    (hc : c ∈ atlas E M) (hq : q ∈ c.source) (h : (dd (loc H c) (θ, c q)).IsInvertible) :
    Reg H θ q := by
  intro c' hc' hq'
  obtain ⟨T, hT, hd⟩ := trans_diff hc hc' hq hq'
  have e : c (c'.symm (c' q)) = c q := by rw [c'.left_inv hq']
  have h1 : HasFDerivAt (fun z => loc H c (θ, z)) (dd (loc H c) (θ, c q)) (c (c'.symm (c' q))) := by
    rw [e]; exact (hH c hc).diff (p := (θ, c q)) ⟨mem_univ _, c.map_source hq⟩
  have h2 := HasFDerivAt.comp (g := fun z => loc H c (θ, z)) (c' q) h1 hd
  have h3 : (fun z => loc H c' (θ, z)) =ᶠ[𝓝 (c' q)] (fun z => loc H c (θ, c (c'.symm z))) := by
    have hs : ∀ᶠ z in 𝓝 (c' q), c'.symm z ∈ c.source := by
      apply (c'.continuousAt_symm (c'.map_source hq')).eventually
      rw [c'.left_inv hq']; exact c.open_source.mem_nhds hq
    filter_upwards [hs] with z hz
    simp only [loc]
    rw [c.left_inv hz]
  have h4 : dd (loc H c') (θ, c' q) = (dd (loc H c) (θ, c q)).comp T :=
    (h2.congr_of_eventuallyEq h3).fderiv
  rw [h4]
  exact invertible_of_injective ((inv_inj h).comp (inv_inj hT))

theorem local_inverse (hH : SF H) {θ₀ : Θ} {q₀ : M} (hr : Reg H θ₀ q₀) :
    ∃ N : Set Θ, IsOpen N ∧ θ₀ ∈ N ∧ ∃ V : Set M, IsOpen V ∧ q₀ ∈ V ∧
      (∀ θ ∈ N, InjOn (fun q => H (θ, q)) V) ∧ (∀ θ ∈ N, ∀ q ∈ V, Reg H θ q) ∧
      ∃ R > 0, ∃ g : Θ × E → M, ContinuousOn g (N ×ˢ Metric.ball (H (θ₀, q₀)) R) ∧
        ∀ θ ∈ N, ∀ y ∈ Metric.ball (H (θ₀, q₀)) R, g (θ, y) ∈ V ∧ H (θ, g (θ, y)) = y := by
  classical
  set c := chartAt E q₀ with hcdef
  have hc : c ∈ atlas E M := chart_mem_atlas E q₀
  have hq : q₀ ∈ c.source := mem_chart_source E q₀
  set z₀ := c q₀ with hz₀
  have hz : z₀ ∈ c.target := c.map_source hq
  set h := loc H c with hh
  have hCI : CI h (univ ×ˢ c.target) := hH c hc
  have ho := isOpen_dom (Θ := Θ) c
  obtain ⟨L, hL⟩ := hr c hc hq
  set K : ℝ := ‖(L.symm : E →L[ℝ] E)‖ + 1 with hK
  have hK0 : 0 < K := by positivity
  have hLb : ∀ v : E, ‖v‖ ≤ K * ‖L v‖ := by
    intro v
    have := (L.symm : E →L[ℝ] E).le_opNorm (L v)
    simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] at this
    refine this.trans ?_
    gcongr
    simp [hK]
  set κ : ℝ := (2 * K)⁻¹ with hκ
  have hκ0 : 0 < κ := by positivity
  -- closeness of the derivative
  have hev : ∀ᶠ p in 𝓝 (θ₀, z₀), p.2 ∈ c.target ∧ ‖dd h p - (L : E →L[ℝ] E)‖ < κ := by
    have hm : (θ₀, z₀) ∈ (univ : Set Θ) ×ˢ c.target := ⟨mem_univ _, hz⟩
    have h1 : ContinuousAt (dd h) (θ₀, z₀) := (hCI.dd 0).cont.continuousAt (ho.mem_nhds hm)
    have h2 : ∀ᶠ p in 𝓝 (θ₀, z₀), ‖dd h p - (L : E →L[ℝ] E)‖ < κ := by
      apply (h1.sub continuousAt_const).norm.eventually_lt_const
      change ‖dd h (θ₀, z₀) - (L : E →L[ℝ] E)‖ < κ
      rw [show dd h (θ₀, z₀) = (L : E →L[ℝ] E) from hL.symm, sub_self, norm_zero]; exact hκ0
    filter_upwards [ho.mem_nhds hm, h2] with p a b using ⟨a.2, b⟩
  rw [nhds_prod_eq, Filter.eventually_prod_iff] at hev
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := hev
  obtain ⟨r, hr0, hrQ⟩ := Metric.eventually_nhds_iff_ball.1 hQ
  set s := Metric.ball z₀ r with hs
  have hst : s ⊆ c.target := fun z hz' => (hPQ hP.self_of_nhds (hrQ z hz')).1
  have hder : ∀ θ, P θ → ∀ z ∈ s, HasFDerivAt (fun z => h (θ, z)) (dd h (θ, z)) z :=
    fun θ _ z hz' => hCI.diff (p := (θ, z)) ⟨mem_univ _, hst hz'⟩
  have happ : ∀ θ, P θ → ∀ z ∈ s, ∀ w ∈ s,
      ‖h (θ, w) - h (θ, z) - L (w - z)‖ ≤ κ * ‖w - z‖ := by
    intro θ hθ z hz' w hw
    exact (convex_ball z₀ r).norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (φ := (L : E →L[ℝ] E))
      (fun x hx => (hder θ hθ x hx).hasFDerivWithinAt)
      (fun x hx => (hPQ hθ (hrQ x hx)).2.le) hz' hw
  have hκK : K * κ = 1 / 2 := by rw [hκ]; field_simp
  have hanti : ∀ θ, P θ → ∀ z ∈ s, ∀ w ∈ s, ‖w - z‖ ≤ 2 * K * ‖h (θ, w) - h (θ, z)‖ := by
    intro θ hθ z hz' w hw
    have a1 := happ θ hθ z hz' w hw
    have a2 := hLb (w - z)
    have a3 : ‖L (w - z)‖ ≤ ‖h (θ, w) - h (θ, z)‖ + κ * ‖w - z‖ := by
      have := norm_sub_norm_le (L (w - z)) (h (θ, w) - h (θ, z))
      rw [norm_sub_rev (L (w - z))] at this
      linarith
    have a4 : K * ‖L (w - z)‖ ≤ K * ‖h (θ, w) - h (θ, z)‖ + 1 / 2 * ‖w - z‖ := by
      calc _ ≤ K * (‖h (θ, w) - h (θ, z)‖ + κ * ‖w - z‖) := by gcongr
        _ = _ := by rw [mul_add, ← mul_assoc, hκK]
    linarith
  have hsurj : ∀ θ, P θ → SurjOn (fun z => h (θ, z)) (Metric.closedBall z₀ (r / 2))
      (Metric.closedBall (h (θ, z₀)) (κ * (r / 2))) := by
    intro θ hθ
    let S : (L : E →L[ℝ] E).NonlinearRightInverse :=
      { toFun := L.symm
        nnnorm := ⟨K, hK0.le⟩
        bound' := fun y => by
          have := (L.symm : E →L[ℝ] E).le_opNorm y
          refine this.trans ?_
          change _ ≤ K * ‖y‖
          gcongr
          simp [hK]
        right_inv' := fun y => L.apply_symm_apply y }
    have hA : ApproximatesLinearOn (fun z => h (θ, z)) (L : E →L[ℝ] E) s ⟨κ, hκ0.le⟩ := by
      intro w hw z hz'
      exact happ θ hθ z hz' w hw
    have := hA.surjOn_closedBall_of_nonlinearRightInverse S (ε := r / 2) (b := z₀) (by positivity)
      (Metric.closedBall_subset_ball (by linarith))
    refine this.mono Subset.rfl (Metric.closedBall_subset_closedBall ?_)
    change κ * (r / 2) ≤ (K⁻¹ - κ) * (r / 2)
    have : K⁻¹ - κ = κ := by rw [hκ]; field_simp; ring
    rw [this]
  -- the parameter neighbourhood
  set R := κ * (r / 2) / 2 with hR
  have hR0 : 0 < R := by positivity
  have hy : h (θ₀, z₀) = H (θ₀, q₀) := by simp only [hh, loc, hz₀]; rw [c.left_inv hq]
  have hcθ : ∀ z ∈ c.target, Continuous (fun θ => h (θ, z)) := by
    intro z hz'
    exact continuousOn_univ.1 (ContinuousOn.comp (g := h) (hCI 0).cont
      (Continuous.prodMk_left z).continuousOn (fun θ _ => ⟨mem_univ _, hz'⟩))
  have hN2 : ∀ᶠ θ in 𝓝 θ₀, dist (h (θ, z₀)) (H (θ₀, q₀)) < R := by
    have := (hcθ z₀ hz).continuousAt (x := θ₀)
    rw [ContinuousAt, hy] at this
    exact this.eventually (Metric.ball_mem_nhds _ hR0)
  obtain ⟨N, hN, hNo, hθN⟩ := eventually_nhds_iff.1 (hP.and hN2)
  set V := c.source ∩ c ⁻¹' s with hV
  have hVo : IsOpen V := c.isOpen_inter_preimage Metric.isOpen_ball
  have hsol : ∀ p : Θ × E, p ∈ N ×ˢ Metric.ball (H (θ₀, q₀)) R →
      ∃ z ∈ s, h (p.1, z) = p.2 := by
    rintro ⟨θ, y⟩ ⟨h1, h2⟩
    have : y ∈ Metric.closedBall (h (θ, z₀)) (κ * (r / 2)) := by
      rw [Metric.mem_closedBall]
      have a := (hN θ h1).2
      rw [Metric.mem_ball] at h2
      have := dist_triangle_right y (h (θ, z₀)) (H (θ₀, q₀))
      simp only [hR] at a h2 ⊢
      linarith
    obtain ⟨z, hz1, hz2⟩ := hsurj θ (hN θ h1).1 this
    exact ⟨z, Metric.closedBall_subset_ball (by linarith) hz1, hz2⟩
  choose! w hw1 hw2 using hsol
  refine ⟨N, hNo, hθN, V, hVo, ⟨hq, Metric.mem_ball_self hr0⟩, ?_, ?_, R, hR0,
    fun p => c.symm (w p), ?_, ?_⟩
  · intro θ hθ q hq1 q' hq2 he
    have e1 : h (θ, c q) = H (θ, q) := by simp only [hh, loc]; rw [c.left_inv hq1.1]
    have e2 : h (θ, c q') = H (θ, q') := by simp only [hh, loc]; rw [c.left_inv hq2.1]
    have := hanti θ (hN θ hθ).1 _ hq1.2 _ hq2.2
    have he' : H (θ, q) = H (θ, q') := he
    rw [e1, e2, he', sub_self, norm_zero, mul_zero] at this
    have : c q' = c q := by
      rw [← sub_eq_zero, ← norm_le_zero_iff]; exact this
    exact (c.injOn hq2.1 hq1.1 this).symm
  · intro θ hθ q hq1
    refine Reg.of_one hH hc hq1.1 (invertible_of_injective ?_)
    rw [injective_iff_map_eq_zero]
    intro v hv
    have a1 := (hPQ (hN θ hθ).1 (hrQ _ hq1.2)).2.le
    have a2 := ((dd h (θ, c q) - (L : E →L[ℝ] E)).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right a1 (norm_nonneg v))
    have hv' : dd h (θ, c q) v = 0 := hv
    rw [sub_apply, hv', zero_sub, norm_neg, ContinuousLinearEquiv.coe_coe] at a2
    have a3 := hLb v
    have a4 : K * ‖L v‖ ≤ 1 / 2 * ‖v‖ := by
      calc _ ≤ K * (κ * ‖v‖) := by gcongr
        _ = _ := by rw [← mul_assoc, hκK]
    have : ‖v‖ ≤ 0 := by linarith [norm_nonneg v]
    exact norm_le_zero_iff.1 this
  · have hwc : ContinuousOn w (N ×ˢ Metric.ball (H (θ₀, q₀)) R) := by
      rintro ⟨θ₁, y₁⟩ hp
      set w₁ := w (θ₁, y₁) with hw₁
      have hws : w₁ ∈ s := hw1 _ hp
      have ht : Tendsto (fun p : Θ × E => 2 * K * ‖p.2 - h (p.1, w₁)‖) (𝓝 (θ₁, y₁)) (𝓝 0) := by
        have : Continuous (fun p : Θ × E => 2 * K * ‖p.2 - h (p.1, w₁)‖) := by
          have := (hcθ w₁ (hst hws)).comp (continuous_fst (X := Θ) (Y := E))
          exact continuous_const.mul (continuous_snd.sub this).norm
        have h0 := this.tendsto (θ₁, y₁)
        have e : h (θ₁, w₁) = y₁ := hw2 _ hp
        simpa [e] using h0
      rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
        (ht.mono_left nhdsWithin_le_nhds)
      filter_upwards [self_mem_nhdsWithin] with p hp'
      have := hanti p.1 (hN _ hp'.1).1 _ hws _ (hw1 p hp')
      rwa [hw2 p hp'] at this
    exact c.continuousOn_symm.comp hwc fun p hp => hst (hw1 p hp)
  · intro θ hθ y hy'
    have hp : (θ, y) ∈ N ×ˢ Metric.ball (H (θ₀, q₀)) R := ⟨hθ, hy'⟩
    refine ⟨⟨c.map_target (hst (hw1 _ hp)), ?_⟩, hw2 _ hp⟩
    change c (c.symm _) ∈ s
    rw [c.right_inv (hst (hw1 _ hp))]
    exact hw1 _ hp

/-- Lifts through `H θ` are unique. -/
theorem lift_unique [T2Space M] (hH : SF H) {θ : Θ} {S : Set E} (hS : IsPreconnected S)
    {g₁ g₂ : E → M} (h1 : ContinuousOn g₁ S) (h2 : ContinuousOn g₂ S)
    (he : ∀ y ∈ S, H (θ, g₁ y) = H (θ, g₂ y)) (hr : ∀ y ∈ S, Reg H θ (g₁ y))
    {y₀ : E} (hy₀ : y₀ ∈ S) (h0 : g₁ y₀ = g₂ y₀) : EqOn g₁ g₂ S := by
  have := Subtype.preconnectedSpace hS
  have c1 : Continuous (S.domRestrict g₁) := h1.domRestrict
  have c2 : Continuous (S.domRestrict g₂) := h2.domRestrict
  have hcl : IsClopen {y : S | S.domRestrict g₁ y = S.domRestrict g₂ y} := by
    refine ⟨isClosed_eq c1 c2, isOpen_iff_mem_nhds.2 fun y hy => ?_⟩
    obtain ⟨N, _, hN, V, hV, hqV, hinj, _⟩ := local_inverse hH (hr y y.2)
    have e1 : ∀ᶠ z in 𝓝 y, S.domRestrict g₁ z ∈ V := c1.continuousAt.eventually (hV.mem_nhds hqV)
    have e2 : ∀ᶠ z in 𝓝 y, S.domRestrict g₂ z ∈ V := by
      apply c2.continuousAt.eventually (hV.mem_nhds _)
      have hy' : S.domRestrict g₁ y = S.domRestrict g₂ y := hy
      rw [← hy']; exact hqV
    filter_upwards [e1, e2] with z a b
    exact hinj θ hN a b (he z z.2)
  have := hcl.eq_univ ⟨⟨y₀, hy₀⟩, h0⟩
  intro y hy
  have h3 : (⟨y, hy⟩ : S) ∈ {y : S | S.domRestrict g₁ y = S.domRestrict g₂ y} := by rw [this]; trivial
  exact h3

/-- A global continuous family of local inverses, on balls of continuously varying radius. -/
theorem global_inverse [T2Space M] [NormalSpace Θ] [ParacompactSpace Θ] (hH : SF H) {p₀ : Θ → M}
    (hp : Continuous p₀) (h0 : ∀ θ, H (θ, p₀ θ) = 0) (hr : ∀ θ, Reg H θ (p₀ θ)) :
    ∃ (R : C(Θ, ℝ)) (G : Θ × E → M), (∀ θ, 0 < R θ) ∧
      ContinuousOn G {p | ‖p.2‖ < R p.1} ∧ (∀ θ, G (θ, 0) = p₀ θ) ∧
      ∀ θ y, ‖y‖ < R θ → H (θ, G (θ, y)) = y ∧ Reg H θ (G (θ, y)) := by
  let t : Θ → Set ℝ := fun θ => {r | 0 < r ∧ ∃ N ∈ 𝓝 θ, ∃ g : Θ × E → M,
    ContinuousOn g (N ×ˢ Metric.ball 0 r) ∧ ∀ θ' ∈ N, g (θ', 0) = p₀ θ' ∧
      ∀ y ∈ Metric.ball (0 : E) r, H (θ', g (θ', y)) = y ∧ Reg H θ' (g (θ', y))}
  have ht : ∀ θ, Convex ℝ (t θ) := by
    intro θ
    apply Set.OrdConnected.convex
    refine ⟨fun a ha b hb r hr => ⟨ha.1.trans_le hr.1, ?_⟩⟩
    obtain ⟨-, N, hN, g, hg, hg'⟩ := hb
    exact ⟨N, hN, g, hg.mono (prod_mono_right (Metric.ball_subset_ball hr.2)), fun θ' h' =>
      ⟨(hg' θ' h').1, fun y hy => (hg' θ' h').2 y (Metric.ball_subset_ball hr.2 hy)⟩⟩
  have hloc : ∀ θ, ∃ r : ℝ, ∀ᶠ θ' in 𝓝 θ, r ∈ t θ' := by
    intro θ
    obtain ⟨N, hNo, hN, V, hV, hqV, hinj, hreg, R, hR, g, hg, hg'⟩ := local_inverse hH (hr θ)
    rw [h0 θ] at hg hg'
    have hN' : IsOpen (N ∩ p₀ ⁻¹' V) := hNo.inter (hV.preimage hp)
    refine ⟨R, ?_⟩
    filter_upwards [hN'.mem_nhds ⟨hN, hqV⟩] with θ' hθ'
    refine ⟨hR, N ∩ p₀ ⁻¹' V, hN'.mem_nhds hθ', g, hg.mono (prod_mono_left inter_subset_left), ?_⟩
    intro θ'' h''
    refine ⟨?_, fun y hy => ⟨(hg' θ'' h''.1 y hy).2, hreg θ'' h''.1 _ (hg' θ'' h''.1 y hy).1⟩⟩
    have := hg' θ'' h''.1 0 (Metric.mem_ball_self hR)
    apply hinj θ'' h''.1 this.1 h''.2
    change H _ = H _
    rw [this.2, h0]
  obtain ⟨R, hR⟩ := exists_continuous_forall_mem_convex_of_local_const ht hloc
  choose hRpos N hN g hg hg' using hR
  refine ⟨R, fun p => g p.1 p, hRpos, ?_, fun θ => (hg' θ θ (mem_of_mem_nhds (hN θ))).1,
    fun θ y hy => (hg' θ θ (mem_of_mem_nhds (hN θ))).2 y (by simpa using hy)⟩
  rintro ⟨θ₁, y₁⟩ hy₁
  have hy₁' : ‖y₁‖ < R θ₁ := hy₁
  apply ContinuousAt.continuousWithinAt
  have hnb : N θ₁ ×ˢ Metric.ball (0 : E) (R θ₁) ∈ 𝓝 (θ₁, y₁) :=
    prod_mem_nhds (hN θ₁) (Metric.isOpen_ball.mem_nhds (by simpa using hy₁'))
  have h1 : ContinuousAt (g θ₁) (θ₁, y₁) := (hg θ₁).continuousAt hnb
  refine h1.congr ?_
  have hlt : ∀ᶠ p : Θ × E in 𝓝 (θ₁, y₁), ‖p.2‖ < R p.1 := by
    have : IsOpen {p : Θ × E | ‖p.2‖ < R p.1} :=
      isOpen_lt (by fun_prop) (R.continuous.comp continuous_fst)
    exact this.mem_nhds hy₁
  filter_upwards [hnb, hlt] with p hp1 hp2
  obtain ⟨θ, y⟩ := p
  have hθ : θ ∈ N θ₁ := hp1.1
  have hy : ‖y‖ < R θ₁ := by simpa using hp1.2
  have hmin : (0:ℝ) < min (R θ) (R θ₁) := lt_min (hRpos _) (hRpos _)
  have hb1 : Metric.ball (0:E) (min (R θ) (R θ₁)) ⊆ Metric.ball 0 (R θ₁) :=
    Metric.ball_subset_ball (min_le_right _ _)
  have hb2 : Metric.ball (0:E) (min (R θ) (R θ₁)) ⊆ Metric.ball 0 (R θ) :=
    Metric.ball_subset_ball (min_le_left _ _)
  have hθθ : θ ∈ N θ := mem_of_mem_nhds (hN θ)
  refine lift_unique hH (θ := θ) (S := Metric.ball (0:E) (min (R θ) (R θ₁)))
    (g₁ := fun y => g θ₁ (θ, y)) (g₂ := fun y => g θ (θ, y))
    (convex_ball _ _).isPreconnected
    ((hg θ₁).comp (Continuous.prodMk_right θ).continuousOn fun y hy => ⟨hθ, hb1 hy⟩)
    ((hg θ).comp (Continuous.prodMk_right θ).continuousOn fun y hy => ⟨hθθ, hb2 hy⟩)
    ?_ ?_ (Metric.mem_ball_self hmin) ?_ ?_
  · intro y hy
    rw [((hg' θ₁ θ hθ).2 y (hb1 hy)).1, ((hg' θ θ hθθ).2 y (hb2 hy)).1]
  · intro y hy
    exact ((hg' θ₁ θ hθ).2 y (hb1 hy)).2
  · rw [(hg' θ₁ θ hθ).1, (hg' θ θ hθθ).1]
  · simpa using lt_min hp2 hy

/-- The chart expressions of the inverse family. -/
theorem inverse_family (hH : SF H) {G : Θ × E → M} {Ω : Set (Θ × E)} (hΩ : IsOpen Ω)
    (hG : ContinuousOn G Ω) (h1 : ∀ p ∈ Ω, H (p.1, G p) = p.2) (h2 : ∀ p ∈ Ω, Reg H p.1 (G p))
    {c : OpenPartialHomeomorph M E} (hc : c ∈ atlas E M) :
    CI (fun p => c (G p)) (Ω ∩ G ⁻¹' c.source) ∧ ∀ p ∈ Ω ∩ G ⁻¹' c.source,
      (dd (loc H c) (p.1, c (G p))).comp (dd (fun p => c (G p)) p) = ContinuousLinearMap.id ℝ E := by
  have ho : IsOpen (Ω ∩ G ⁻¹' c.source) := hG.isOpen_inter_preimage hΩ c.open_source
  have hcont : ContinuousOn (fun p => c (G p)) (Ω ∩ G ⁻¹' c.source) :=
    c.continuousOn.comp (hG.mono inter_subset_left) fun p hp => hp.2
  have hinv : ∀ p ∈ Ω ∩ G ⁻¹' c.source, (dd (loc H c) (p.1, c (G p))).IsInvertible :=
    fun p hp => h2 p hp.1 c hc hp.2
  have hder : ∀ p ∈ Ω ∩ G ⁻¹' c.source, HasFDerivAt (fun y => c (G (p.1, y)))
      (ContinuousLinearMap.inverse (dd (loc H c) (p.1, c (G p)))) p.2 := by
    intro p hp
    obtain ⟨e, he⟩ := hinv p hp
    rw [← he, ContinuousLinearMap.inverse_equiv]
    apply HasFDerivAt.of_local_left_inverse (f := fun z => loc H c (p.1, z))
    · exact ContinuousAt.comp (g := fun p => c (G p)) (f := fun y => (p.1, y))
        (hcont.continuousAt (ho.mem_nhds hp)) (Continuous.prodMk_right p.1).continuousAt
    · rw [he]
      exact (hH c hc).diff (p := (p.1, c (G p))) ⟨mem_univ _, c.map_source hp.2⟩
    · filter_upwards [slice_nhds ho hp] with y hy
      simp only [loc]
      rw [c.left_inv hy.2, h1 _ hy.1]
  have hrange : IsOpen (range ((↑) : (E ≃L[ℝ] E) → E →L[ℝ] E)) := ContinuousLinearEquiv.isOpen
  have hinvs : ContDiffOn ℝ ∞ (ContinuousLinearMap.inverse : (E →L[ℝ] E) → E →L[ℝ] E)
      (range ((↑) : (E ≃L[ℝ] E) → E →L[ℝ] E)) := by
    rintro _ ⟨e, rfl⟩
    exact (contDiffAt_map_inverse e).contDiffWithinAt
  have hall : CI (fun p => c (G p)) (Ω ∩ G ⁻¹' c.source) := by
    intro k
    induction k with
    | zero => exact hcont
    | succ k ih =>
      refine ⟨hcont, fun p hp => (hder p hp).differentiableAt, ?_⟩
      have a1 : CF k (fun p => dd (loc H c) (p.1, c (G p))) (Ω ∩ G ⁻¹' c.source) :=
        ((hH c hc).dd k).comp ho (isOpen_dom c) ih
          fun p hp => ⟨mem_univ _, c.map_source hp.2⟩
      have a2 : CF k (fun p => ContinuousLinearMap.inverse (dd (loc H c) (p.1, c (G p))))
          (Ω ∩ G ⁻¹' c.source) :=
        CF.comp (G := fun p : Θ × (E →L[ℝ] E) => ContinuousLinearMap.inverse p.2) ho
          (hrange.preimage continuous_snd) (CF.of_contDiffOn hrange hinvs) a1
          fun p hp => hinv p hp
      exact a2.congr ho fun p hp => (hder p hp).fderiv
  refine ⟨hall, fun p hp => ?_⟩
  have e1 : dd (fun p => c (G p)) p = _ := (hder p hp).fderiv
  rw [e1]
  obtain ⟨e, he⟩ := hinv p hp
  rw [← he, ContinuousLinearMap.inverse_equiv]
  ext v
  simp

end charts
end OMA.Frames146209

namespace OMA.Frames146209
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace

section emb
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- Injective, smooth, with invertible derivatives in charts. -/
def Good (B : Set E) (F : E → M) : Prop := ContinuousOn F B ∧ InjOn F B ∧
  ∀ x ∈ B, ∀ c ∈ atlas E M, F x ∈ c.source →
    ContDiffAt ℝ ∞ (fun y => c (F y)) x ∧ (fderiv ℝ (fun y => c (F y)) x).IsInvertible

theorem Good.chart {B : Opens E} {F : E → M} (h : Good (B : Set E) F) (x : B)
    {c : OpenPartialHomeomorph M E} (hc : c ∈ atlas E M) (hx : F x ∈ c.source) :
    ∃ D : OpenPartialHomeomorph B E, x ∈ D.source ∧ D ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ B ∧
      ∀ z ∈ D.source, F z ∈ c.source ∧ D z = c (F z) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨hcd, e, he⟩ := h.2.2 x x.2 c hc hx
  have hfd : HasFDerivAt (fun y => c (F y)) (e : E →L[ℝ] E) x := by
    rw [he]; exact (hcd.differentiableAt (by simp)).hasFDerivAt
  let Φ₀ := hcd.toOpenPartialHomeomorph (fun y => c (F y)) hfd (by simp)
  have hΦ₀ : ∀ z, Φ₀ z = c (F z) := fun z => rfl
  have hO : IsOpen ((B : Set E) ∩ F ⁻¹' c.source) := h.1.isOpen_inter_preimage B.2 c.open_source
  let Φ := Φ₀.restrOpen _ hO
  have hΦ : ∀ z, Φ z = c (F z) := fun z => rfl
  have hΦs : Φ.source = Φ₀.source ∩ ((B : Set E) ∩ F ⁻¹' c.source) := rfl
  let ι := B.openPartialHomeomorphSubtypeCoe ⟨x⟩
  let D := ι.trans Φ
  have hDs : ∀ z : B, z ∈ D.source ↔ (z : E) ∈ Φ.source := by
    intro z; simp [D, ι]
  have hD : ∀ z : B, D z = c (F z) := fun z => rfl
  have hgood : ∀ z ∈ Φ.source, ContDiffAt ℝ ∞ Φ z ∧ (fderiv ℝ Φ z).IsInvertible := by
    intro z hz
    exact h.2.2 z hz.2.1 c hc hz.2.2
  refine ⟨D, ?_, ?_, fun z hz => ⟨((hDs z).1 hz).2.2, hD z⟩⟩
  · rw [hDs]
    exact ⟨hcd.mem_toOpenPartialHomeomorph_source hfd (by simp), x.2, hx⟩
  · apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
    · intro z hz
      apply ContMDiffAt.contMDiffWithinAt
      have h1 := (hgood z ((hDs z).1 hz)).1.contMDiffAt
      exact ContMDiffAt.comp (g := Φ) (f := (Subtype.val : B → E)) z h1
        (contMDiff_subtype_val.contMDiffAt)
    · intro w hw
      apply ContMDiffAt.contMDiffWithinAt
      have hcont : ContinuousAt D.symm w := D.continuousAt_symm hw
      rw [ContMDiffAt.iff_comp_isImmersionAt (φ := (Subtype.val : B → E)) (J := 𝓘(ℝ, E))
        (J' := 𝓘(ℝ, E)) (Manifold.IsImmersionAt.of_opens B (D.symm w).2)]
      refine ⟨hcont, ?_⟩
      have hwΦ : w ∈ Φ.target := by
        have := D.map_target hw
        rw [hDs] at this
        have h2 := Φ.map_source this
        have h3 : Φ (D.symm w) = w := D.right_inv hw
        rwa [h3] at h2
      obtain ⟨g1, e', he'⟩ := hgood _ (Φ.map_target hwΦ)
      have g2 : ContDiffAt ℝ ∞ Φ.symm w := by
        apply Φ.contDiffAt_symm hwΦ (f₀' := e') _ g1
        rw [he']; exact (g1.differentiableAt (by simp)).hasFDerivAt
      refine g2.contMDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [D.open_target.mem_nhds hw] with v hv
      have hs := (hDs _).1 (D.map_target hv)
      have h3 : Φ (D.symm v) = v := D.right_inv hv
      change ((D.symm v : B) : E) = Φ.symm v
      conv_rhs => rw [← h3]
      rw [Φ.left_inv hs]

theorem Good.isSmoothEmbedding {B : Opens E} {F : E → M} (h : Good (B : Set E) F) :
    Manifold.IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun x : B => F x) := by
  have hc : Continuous (fun x : B => F x) := continuousOn_iff_continuous_domRestrict.1 h.1
  constructor
  · apply Manifold.IsImmersionOfComplement.isImmersion (F := PUnit)
    intro x
    obtain ⟨D, hx, hD, hz⟩ := h.chart x (chart_mem_atlas E (F x)) (mem_chart_source E _)
    refine Manifold.IsImmersionAtOfComplement.mk_of_charts (.prodUnique ℝ E _) D (chartAt E (F x))
      hx (mem_chart_source E _) hD (IsManifold.chart_mem_maximalAtlas _) (fun z h' => (hz z h').1) ?_
    intro w hw
    have hw' : w ∈ D.target := by simpa using hw
    have := (hz _ (D.map_target hw')).2
    rw [D.right_inv hw'] at this
    simpa using this.symm
  · refine (Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hc
      (fun x y hxy => Subtype.ext (h.2.1 x.2 y.2 hxy)) ?_).isEmbedding
    rw [isOpenMap_iff_nhds_le]
    intro x
    set c := chartAt E (F x)
    obtain ⟨D, hx, hD, hz⟩ := h.chart x (chart_mem_atlas E (F x)) (mem_chart_source E _)
    have e1 : (fun x : B => F x) =ᶠ[𝓝 x] c.symm ∘ D := by
      filter_upwards [D.open_source.mem_nhds hx] with z hz'
      simp only [Function.comp]
      rw [(hz z hz').2, c.left_inv (hz z hz').1]
    rw [Filter.map_congr e1, ← Filter.map_map, D.map_nhds_eq hx, (hz x hx).2]
    have := c.symm.map_nhds_eq (x := c (F x)) (c.map_source (mem_chart_source E _))
    rw [this, c.left_inv (mem_chart_source E _)]

open Classical in
/-- Extension of a map on `B` to the whole space, with a junk value. -/
noncomputable def ex {B : Opens E} (o : B) (f : B → M) : E → M :=
  fun x => if h : x ∈ B then f ⟨x, h⟩ else f o

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem ex_coe {B : Opens E} (o : B) (f : B → M) (x : B) : ex o f x = f x := by simp [ex]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem ex_restrict {B : Opens E} (o : B) (f : B → M) : (fun x : B => ex o f x) = f :=
  funext (ex_coe o f)

/-- Smooth embeddings of an open set of the same dimension have invertible derivatives. -/
theorem good_of_isSmoothEmbedding {B : Opens E} {F : E → M}
    (h : Manifold.IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun x : B => F x)) :
    Good (B : Set E) F := by
  have hsm := h.contMDiff
  have hFs : ∀ x ∈ B, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ F x := by
    intro x hx
    exact (contMDiffAt_subtype_iff (U := B) (f := F) (x := ⟨x, hx⟩)).1 (hsm ⟨x, hx⟩)
  refine ⟨fun x hx => (hFs x hx).continuousAt.continuousWithinAt, ?_, ?_⟩
  · intro x hx y hy hxy
    exact congrArg Subtype.val (h.isEmbedding.injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) hxy)
  intro x hx c hc hxc
  have hcd : ContDiffAt ℝ ∞ (fun y => c (F y)) x :=
    contMDiffAt_iff_contDiffAt.1 ((chart_contMDiffAt hc hxc).comp x (hFs x hx))
  refine ⟨hcd, invertible_of_injective ?_⟩
  -- a smooth local left inverse coming from the immersion normal form
  have hi := h.isImmersion.isImmersionAt ⟨x, hx⟩
  set D := hi.domChart
  set c' := hi.codChart
  have hxD : (⟨x, hx⟩ : B) ∈ D.source := hi.mem_domChart_source
  have hxc' : F x ∈ c'.source := hi.mem_codChart_source
  let π : E →L[ℝ] E := (ContinuousLinearMap.fst ℝ E hi.complement).comp
    (hi.equiv.symm : E →L[ℝ] E × hi.complement)
  have hπ : ∀ z ∈ D.source, π (c' (F z)) = D z := by
    intro z hz
    have hw : D z ∈ (D.extend 𝓘(ℝ, E)).target := by simpa using D.map_source hz
    have := hi.writtenInCharts hw
    have h2 : c' (F z) = hi.equiv (D z, 0) := by
      simpa [D.left_inv hz, D, c'] using this
    simp [π, h2]
  have hD := hi.domChart_mem_maximalAtlas
  have hc' := hi.codChart_mem_maximalAtlas
  have hFc : c.symm (c (F x)) = F x := c.left_inv hxc
  have k1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c.symm (c (F x)) :=
    chart_symm_contMDiffAt hc (c.map_source hxc)
  have k2 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c' (c.symm (c (F x))) := by
    rw [hFc]; exact contMDiffAt_of_mem_maximalAtlas hc' hxc'
  have k3 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ π (c' (c.symm (c (F x)))) :=
    π.contDiff.contDiffAt.contMDiffAt
  have k4 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ D.symm (π (c' (c.symm (c (F x))))) := by
    rw [hFc, hπ ⟨x, hx⟩ hxD]
    exact contMDiffAt_symm_of_mem_maximalAtlas hD (D.map_source hxD)
  have k5 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (Subtype.val : B → E)
    (D.symm (π (c' (c.symm (c (F x)))))) := contMDiff_subtype_val.contMDiffAt
  have m1 := ContMDiffAt.comp (g := c') (f := c.symm) (c (F x)) k2 k1
  have m2 := ContMDiffAt.comp (g := π) (f := c' ∘ c.symm) (c (F x)) k3 m1
  have m3 := ContMDiffAt.comp (g := D.symm) (f := π ∘ c' ∘ c.symm) (c (F x)) k4 m2
  have k6 := ContMDiffAt.comp (g := (Subtype.val : B → E)) (f := D.symm ∘ π ∘ c' ∘ c.symm)
    (c (F x)) k5 m3
  have k7 := (contMDiffAt_iff_contDiffAt.1 k6).differentiableAt (by simp)
  have k8 := HasFDerivAt.comp x k7.hasFDerivAt (hcd.differentiableAt (by simp)).hasFDerivAt
  have hev : (fun y => ((D.symm (π (c' (c.symm (c (F y)))))) : E)) =ᶠ[𝓝 x] fun y => y := by
    have a1 : ∀ᶠ y in 𝓝 x, F y ∈ c.source :=
      (hFs x hx).continuousAt.eventually (c.open_source.mem_nhds hxc)
    have a2 : ∀ᶠ y in 𝓝 x, y ∈ (Subtype.val '' D.source : Set E) :=
      (B.2.isOpenMap_subtype_val _ D.open_source).mem_nhds ⟨_, hxD, rfl⟩
    filter_upwards [a1, a2] with y h1 h2
    obtain ⟨z, hz, rfl⟩ := h2
    rw [c.left_inv h1, hπ z hz, D.left_inv hz]
  have k9 := (k8.congr_of_eventuallyEq hev.symm).unique (hasFDerivAt_id _)
  intro v w hvw
  have a1 := congrArg (fun T : E →L[ℝ] E => T v) k9
  have a2 := congrArg (fun T : E →L[ℝ] E => T w) k9
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at a1 a2
  rw [← a1, ← a2, hvw]

/-! ### The space of embeddings -/

/-- Smooth embeddings of `B` in `M`. -/
def EmbT (B : Opens E) (M : Type*) [TopologicalSpace M] [ChartedSpace E M] :=
  {f : B → M // Manifold.IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f}

/-- The weak smooth topology. -/
def embTop (B : Opens E) (M : Type*) [TopologicalSpace M] [ChartedSpace E M] :
    TopologicalSpace (EmbT B M) := TopologicalSpace.generateFrom
      {S | ∃ (c : OpenPartialHomeomorph M E), c ∈ atlas E M ∧
        ∃ (K : Set E), IsCompact K ∧ K ⊆ Metric.ball 0 1 ∧
        ∃ (k : ℕ) (U : Set (ContinuousMultilinearMap ℝ (fun _ : Fin k => E) E)),
          IsOpen U ∧ S = {f : EmbT B M |
            (∀ x : B, x.val ∈ K → f.val x ∈ c.source) ∧
            ∃ g : E → E, (∀ x : B, g x.val = c (f.val x)) ∧
              Set.MapsTo (iteratedFDeriv ℝ k g) K U}}

/-- Smooth family of maps from `E` to `M`. -/
def SFam {Y : Type*} [TopologicalSpace Y] (K : Y × E → M) (Ω : Set (Y × E)) : Prop :=
  ContinuousOn K Ω ∧ ∀ c ∈ atlas E M, CI (fun p => c (K p)) (Ω ∩ K ⁻¹' c.source)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem iter_eq {B : Opens E} {f : B → M} {F : E → M} (hF : ∀ x : B, F x = f x)
    {c : OpenPartialHomeomorph M E} {g : E → E} (hg : ∀ x : B, g x.val = c (f x)) (k : ℕ)
    {x : E} (hx : x ∈ B) : iteratedFDeriv ℝ k g x = iteratedFDeriv ℝ k (fun y => c (F y)) x := by
  refine (Filter.EventuallyEq.iteratedFDeriv ℝ ?_ k).eq_of_nhds
  filter_upwards [B.2.mem_nhds hx] with y hy
  rw [hg ⟨y, hy⟩, ← hF ⟨y, hy⟩]

/-- Smooth families are continuous maps into the space of embeddings. -/
theorem continuous_toEmb {Y : Type*} [TopologicalSpace Y] {B : Opens E}
    (hB : (B : Set E) = Metric.ball 0 1) {K : Y × E → M} (hK : SFam K (univ ×ˢ (B : Set E)))
    (φ : Y → EmbT B M) (hφ : ∀ y, ∀ x : B, (φ y).val x = K (y, x)) :
    letI := embTop B M; Continuous φ := by
  letI := embTop B M
  refine continuous_generateFrom_iff.2 ?_
  rintro S ⟨c, hc, T, hT, hTB, k, U, hU, rfl⟩
  rw [← hB] at hTB
  have hO : IsOpen ((univ : Set Y) ×ˢ (B : Set E)) := isOpen_univ.prod B.2
  have hO' : IsOpen ((univ ×ˢ (B : Set E)) ∩ K ⁻¹' c.source) :=
    hK.1.isOpen_inter_preimage hO c.open_source
  have hit := ((hK.2 c hc) k).iterated
  rw [isOpen_iff_mem_nhds]
  rintro y₀ ⟨h1, g, hg, hgU⟩
  have hF : ∀ y, ∀ x : B, (fun z => K (y, z)) x = (φ y).val x := fun y x => (hφ y x).symm
  have hev : ∀ᶠ y in 𝓝 y₀, ∀ x ∈ T, (y, x) ∈ (univ ×ˢ (B : Set E)) ∩ K ⁻¹' c.source ∧
      iteratedFDeriv ℝ k (fun z => c (K (y, z))) x ∈ U := by
    apply hT.eventually_forall_of_forall_eventually
    intro x hx
    have hxB : x ∈ B := hTB hx
    have hm : (y₀, x) ∈ (univ ×ˢ (B : Set E)) ∩ K ⁻¹' c.source := by
      refine ⟨⟨mem_univ _, hxB⟩, ?_⟩
      change K (y₀, x) ∈ c.source
      rw [← hφ y₀ ⟨x, hxB⟩]; exact h1 ⟨x, hxB⟩ hx
    have hc1 := hit.continuousAt (hO'.mem_nhds hm)
    have hu : iteratedFDeriv ℝ k (fun z => c (K (y₀, z))) x ∈ U := by
      rw [← iter_eq (hF y₀) hg k hxB]; exact hgU hx
    filter_upwards [hO'.mem_nhds hm, hc1.eventually (hU.mem_nhds hu)] with z a b using ⟨a, b⟩
  filter_upwards [hev] with y hy
  refine ⟨fun x hx => ?_, fun z => c (K (y, z)), fun x => ?_, fun x hx => (hy x hx).2⟩
  · rw [hφ]; exact (hy x hx).1.2
  · simp only; rw [hφ]

/-- The evaluation family is smooth. -/
theorem ev_SFam {B : Opens E} (hB : (B : Set E) = Metric.ball 0 1) (o : B) :
    letI := embTop B M
    SFam (fun p : EmbT B M × E => ex o p.1.val p.2) (univ ×ˢ (B : Set E)) := by
  letI := embTop B M
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have good : ∀ f : EmbT B M, Good (B : Set E) (ex o f.val) := fun f =>
    good_of_isSmoothEmbedding (by rw [ex_restrict]; exact f.2)
  -- the subbasic neighbourhoods
  have key : ∀ c ∈ atlas E M, ∀ (k : ℕ) (U : Set (ContinuousMultilinearMap ℝ (fun _ : Fin k => E) E)),
      IsOpen U → ∀ (f₀ : EmbT B M) (x₀ : E), x₀ ∈ B → ex o f₀.val x₀ ∈ c.source →
      iteratedFDeriv ℝ k (fun y => c (ex o f₀.val y)) x₀ ∈ U →
      ∀ᶠ p : EmbT B M × E in 𝓝 (f₀, x₀), (p.2 ∈ B ∧ ex o p.1.val p.2 ∈ c.source) ∧
        iteratedFDeriv ℝ k (fun y => c (ex o p.1.val y)) p.2 ∈ U := by
    intro c hc k U hU f₀ x₀ hx₀ hs hu
    have e1 : ∀ᶠ y in 𝓝 x₀, y ∈ B ∧ ex o f₀.val y ∈ c.source := by
      have : IsOpen ((B : Set E) ∩ ex o f₀.val ⁻¹' c.source) :=
        (good f₀).1.isOpen_inter_preimage B.2 c.open_source
      exact this.mem_nhds ⟨hx₀, hs⟩
    have e2 : ∀ᶠ y in 𝓝 x₀, iteratedFDeriv ℝ k (fun y => c (ex o f₀.val y)) y ∈ U := by
      have h1 := ((good f₀).2.2 x₀ hx₀ c hc hs).1
      have h2 : ContinuousAt (iteratedFDeriv ℝ k (fun y => c (ex o f₀.val y))) x₀ :=
        (h1.iteratedFDeriv_right (m := 0) (i := k)
          (by rw [zero_add]; exact_mod_cast le_top)).continuousAt
      exact h2.eventually (hU.mem_nhds hu)
    obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (e1.and e2)
    have hT : IsCompact (Metric.closedBall x₀ r) := isCompact_closedBall _ _
    let S : Set (EmbT B M) := {f : EmbT B M |
            (∀ x : B, x.val ∈ Metric.closedBall x₀ r → f.val x ∈ c.source) ∧
            ∃ g : E → E, (∀ x : B, g x.val = c (f.val x)) ∧
              Set.MapsTo (iteratedFDeriv ℝ k g) (Metric.closedBall x₀ r) U}
    have hSo : IsOpen S := by
      apply TopologicalSpace.isOpen_generateFrom_of_mem
      exact ⟨c, hc, _, hT, fun x hx => by rw [← hB]; exact (hball hx).1.1, k, U, hU, rfl⟩
    have hfS : f₀ ∈ S := by
      refine ⟨fun x hx => ?_, fun y => c (ex o f₀.val y), fun x => by simp only [ex_coe], fun x hx => (hball hx).2⟩
      have := (hball hx).1.2
      rwa [ex_coe] at this
    filter_upwards [prod_mem_nhds (hSo.mem_nhds hfS) (Metric.closedBall_mem_nhds x₀ hr)]
    rintro ⟨f, x⟩ ⟨⟨h1, g, hg, hgU⟩, hx⟩
    have hxB : x ∈ B := (hball hx).1.1
    refine ⟨⟨hxB, ?_⟩, ?_⟩
    · have := h1 ⟨x, hxB⟩ hx
      change ex o f.val x ∈ c.source
      rw [show ex o f.val x = f.val ⟨x, hxB⟩ from ex_coe o f.val ⟨x, hxB⟩]
      exact this
    · have := hgU hx
      rwa [iter_eq (ex_coe o f.val) hg k hxB] at this
  have hopen : ∀ c ∈ atlas E M, IsOpen {p : EmbT B M × E | p.2 ∈ B ∧ ex o p.1.val p.2 ∈ c.source} := by
    intro c hc
    rw [isOpen_iff_mem_nhds]
    rintro ⟨f₀, x₀⟩ ⟨h1, h2⟩
    filter_upwards [key c hc 0 univ isOpen_univ f₀ x₀ h1 h2 (mem_univ _)] with p hp using hp.1
  have hset : ∀ c : OpenPartialHomeomorph M E, ((univ : Set (EmbT B M)) ×ˢ (B : Set E)) ∩
      (fun p : EmbT B M × E => ex o p.1.val p.2) ⁻¹' c.source =
      {p : EmbT B M × E | p.2 ∈ B ∧ ex o p.1.val p.2 ∈ c.source} := by
    intro c; ext p; simp
  have hCI : ∀ c ∈ atlas E M, CI (fun p : EmbT B M × E => c (ex o p.1.val p.2))
      {p : EmbT B M × E | p.2 ∈ B ∧ ex o p.1.val p.2 ∈ c.source} := by
    intro c hc k
    refine CF.of_iterated (fun j _ => ?_) fun p hp => ((good p.1).2.2 p.2 hp.1 c hc hp.2).1
    rintro ⟨f₀, x₀⟩ ⟨h1, h2⟩
    apply ContinuousAt.continuousWithinAt
    rw [ContinuousAt, tendsto_nhds]
    intro U hU hu
    filter_upwards [key c hc j U hU f₀ x₀ h1 h2 hu] with p hp using hp.2
  refine ⟨?_, fun c hc => by rw [hset]; exact hCI c hc⟩
  rintro ⟨f₀, x₀⟩ ⟨-, hx₀⟩
  apply ContinuousAt.continuousWithinAt
  set c := chartAt E (ex o f₀.val x₀)
  have hc : c ∈ atlas E M := chart_mem_atlas _ _
  have hs : ex o f₀.val x₀ ∈ c.source := mem_chart_source _ _
  have hm := (hopen c hc).mem_nhds (x := (f₀, x₀)) ⟨hx₀, hs⟩
  have h1 : ContinuousAt (fun p : EmbT B M × E => c (ex o p.1.val p.2)) (f₀, x₀) :=
    (hCI c hc 0).cont.continuousAt hm
  have h2 : ContinuousAt c.symm (c (ex o f₀.val x₀)) := c.continuousAt_symm (c.map_source hs)
  have h3 := ContinuousAt.comp (g := c.symm)
    (f := fun p : EmbT B M × E => c (ex o p.1.val p.2)) h2 h1
  refine h3.congr ?_
  filter_upwards [hm] with p hp
  exact c.left_inv hp.2

/-- Substitution in a smooth family. -/
theorem SFam.subst {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {K : X × E → M}
    {Ω : Set (X × E)} (hK : SFam K Ω) (hΩ : IsOpen Ω) {q : Y → X} (hq : Continuous q)
    {w : Y × E → E} {Ω' : Set (Y × E)} (hΩ' : IsOpen Ω') (hw : CI w Ω')
    (hm : ∀ p ∈ Ω', (q p.1, w p) ∈ Ω) : SFam (fun p => K (q p.1, w p)) Ω' := by
  have hcont : ContinuousOn (fun p => K (q p.1, w p)) Ω' :=
    hK.1.comp ((hq.comp continuous_fst).continuousOn.prodMk (hw 0).cont) hm
  refine ⟨hcont, fun c hc k => ?_⟩
  have ho := hcont.isOpen_inter_preimage hΩ' c.open_source
  have ho2 := hK.1.isOpen_inter_preimage hΩ c.open_source
  have h1 : CF k (fun p : Y × E => c (K (q p.1, p.2)))
      ((fun p : Y × E => (q p.1, p.2)) ⁻¹' (Ω ∩ K ⁻¹' c.source)) :=
    (hK.2 c hc k).reparam (hq.comp continuous_fst).continuousOn (fun p hp => hp)
  exact h1.comp ho (ho2.preimage (by fun_prop)) ((hw k).mono inter_subset_left)
    fun p hp => ⟨hm p hp.1, hp.2⟩

/-- Composition of a smooth family with a smooth family of functions on `M`. -/
theorem SFam.push {X Θ : Type*} [TopologicalSpace X] [TopologicalSpace Θ] {K : X × E → M}
    {Ω : Set (X × E)} (hK : SFam K Ω) (hΩ : IsOpen Ω) {H : Θ × M → E} (hH : SF H) {q : X → Θ}
    (hq : Continuous q) : CI (fun p => H (q p.1, K p)) Ω := by
  intro k
  apply CF.of_local
  intro p₀ hp₀
  set c := chartAt E (K p₀)
  have hc : c ∈ atlas E M := chart_mem_atlas _ _
  have ho := hK.1.isOpen_inter_preimage hΩ c.open_source
  refine ⟨_, ho, ⟨hp₀, mem_chart_source E (K p₀)⟩, ?_⟩
  have h1 : CF k (fun p : X × E => loc H c (q p.1, p.2)) (univ ×ˢ c.target) :=
    (hH c hc k).reparam (hq.comp continuous_fst).continuousOn (fun p hp => ⟨mem_univ _, hp.2⟩)
  refine (h1.comp ho (isOpen_dom c) (hK.2 c hc k)
    fun p hp => ⟨mem_univ _, c.map_source hp.2⟩).congr ho ?_
  intro p hp
  simp only [loc]
  rw [c.left_inv hp.2]

end emb
end OMA.Frames146209

namespace OMA.Frames146209
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace

section frames
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

omit [FiniteDimensional ℝ E] in
theorem CF.sum {X ι : Type*} [TopologicalSpace X] {V : Type} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {k : ℕ} (s : Finset ι) {F : ι → X × E → V} {Ω : Set (X × E)}
    (hΩ : IsOpen Ω) (h : ∀ i ∈ s, CF k (F i) Ω) : CF k (fun p => ∑ i ∈ s, F i p) Ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using CF.param (a := fun _ : X => (0 : V)) continuousOn_const
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add hΩ
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

omit [FiniteDimensional ℝ E] in
theorem triv_eq {i p : M} (hp : p ∈ (chartAt E i).source) (v : TangentSpace 𝓘(ℝ, E) p) :
    (trivializationAt E (TangentSpace 𝓘(ℝ, E)) i ⟨p, v⟩).2 =
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E i) p : E →L[ℝ] E) v := by
  have : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (n := ∞) (by simp)
  have h := TangentBundle.continuousLinearMapAt_trivializationAt (I := 𝓘(ℝ, E)) (𝕜 := ℝ) hp
  have h2 := congrArg (fun T : E →L[ℝ] E => T v) h
  simp only [mfld_simps] at h2
  exact (congrFun ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) i).coe_linearMapAt_of_mem
    (R := ℝ) hp) v).symm.trans h2

variable {n : ℕ}

variable (E M n) in
/-- The frame space. -/
abbrev FMT := {q : M × (Fin n → TangentBundle 𝓘(ℝ, E) M) //
      ∃ a : Module.Basis (Fin n) ℝ (TangentSpace 𝓘(ℝ, E) q.1), ∀ j, q.2 j = ⟨q.1, a j⟩}

/-- Base point of a frame. -/
def bp (θ : FMT E M n) : M := θ.val.1

omit [FiniteDimensional ℝ E] in
theorem bp_cont : Continuous (bp : FMT E M n → M) := continuous_fst.comp continuous_subtype_val

omit [FiniteDimensional ℝ E] in
theorem bp_proj (θ : FMT E M n) (j : Fin n) : (θ.val.2 j).proj = bp θ := by
  obtain ⟨a, ha⟩ := θ.2
  rw [ha j]; rfl

omit [FiniteDimensional ℝ E] in
theorem mem_src (i : M) (θ : FMT E M n) (j : Fin n) :
    θ.val.2 j ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) i).source ↔
      bp θ ∈ (chartAt E i).source := by
  rw [TangentBundle.trivializationAt_source, mem_preimage, bp_proj]

/-- The frame read in the chart at `i`, as a linear map. -/
noncomputable def Am (b : Module.Basis (Fin n) ℝ E) (i : M) (θ : FMT E M n) : E →L[ℝ] E :=
  LinearMap.toContinuousLinearMap
    (b.constr ℝ fun j => (trivializationAt E (TangentSpace 𝓘(ℝ, E)) i (θ.val.2 j)).2)

variable (b : Module.Basis (Fin n) ℝ E)

theorem Am_apply (i : M) (θ : FMT E M n) (j : Fin n) :
    Am b i θ (b j) = (trivializationAt E (TangentSpace 𝓘(ℝ, E)) i (θ.val.2 j)).2 := by
  simp [Am, Module.Basis.constr_basis]

theorem clm_ext {S T : E →L[ℝ] E} (h : ∀ j, S (b j) = T (b j)) : S = T := by
  have : (S : E →ₗ[ℝ] E) = T := b.ext h
  ext v; exact congrArg (fun L : E →ₗ[ℝ] E => L v) this

theorem Am_of_basis {i : M} {θ : FMT E M n} (hi : bp θ ∈ (chartAt E i).source)
    {a : Fin n → E} (ha : ∀ j, θ.val.2 j = ⟨bp θ, a j⟩) :
    Am b i θ = (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E i) (bp θ) : E →L[ℝ] E).comp
      (LinearMap.toContinuousLinearMap (b.constr ℝ a)) := by
  apply clm_ext b
  intro j
  rw [Am_apply, ha j]
  refine (triv_eq hi (a j)).trans ?_
  change _ = (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E i) (bp θ) : E →L[ℝ] E) (b.constr ℝ a (b j))
  rw [Module.Basis.constr_basis]

omit [FiniteDimensional ℝ E] in
theorem mfderiv_chart_trans {i i' p : M} (hi : p ∈ (chartAt E i).source)
    (hi' : p ∈ (chartAt E i').source) {T : E →L[ℝ] E}
    (hT : HasFDerivAt (fun z => chartAt E i ((chartAt E i').symm z)) T (chartAt E i' p)) :
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E i) p : E →L[ℝ] E) =
      T.comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E i') p : E →L[ℝ] E) := by
  have h1 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E i') p
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E i') p) :=
    ((chart_contMDiffAt (chart_mem_atlas E i') hi').mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 := HasMFDerivAt.comp p hT.hasMFDerivAt h1
  have h3 : (chartAt E i) =ᶠ[𝓝 p] (fun z => chartAt E i ((chartAt E i').symm z)) ∘ chartAt E i' := by
    filter_upwards [(chartAt E i').open_source.mem_nhds hi'] with q hq
    simp only [Function.comp]
    rw [(chartAt E i').left_inv hq]
  exact (h2.congr_of_eventuallyEq h3).mfderiv

theorem Am_trans {i i' : M} {θ : FMT E M n} (hi : bp θ ∈ (chartAt E i).source)
    (hi' : bp θ ∈ (chartAt E i').source) {T : E →L[ℝ] E}
    (hT : HasFDerivAt (fun z => chartAt E i ((chartAt E i').symm z)) T (chartAt E i' (bp θ))) :
    Am b i θ = T.comp (Am b i' θ) := by
  obtain ⟨a, ha⟩ := θ.2
  rw [Am_of_basis b hi (a := fun j => a j) ha, Am_of_basis b hi' (a := fun j => a j) ha,
    mfderiv_chart_trans hi hi' hT]
  rfl

omit [FiniteDimensional ℝ E] in
theorem mfderiv_chart_inj {i p : M} (hi : p ∈ (chartAt E i).source) :
    Function.Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E i) p : E →L[ℝ] E) := by
  have h1 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E i) p
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E i) p) :=
    ((chart_contMDiffAt (chart_mem_atlas E i) hi).mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 := ((chart_symm_contMDiffAt (chart_mem_atlas E i)
    ((chartAt E i).map_source hi)).mdifferentiableAt (by simp)).hasMFDerivAt
  have h3 := HasMFDerivAt.comp p h2 h1
  have h4 : (id : M → M) =ᶠ[𝓝 p] (chartAt E i).symm ∘ chartAt E i := by
    filter_upwards [(chartAt E i).open_source.mem_nhds hi] with q hq
    exact ((chartAt E i).left_inv hq).symm
  have h5 := hasMFDerivAt_unique (h3.congr_of_eventuallyEq h4) (hasMFDerivAt_id p)
  intro v w hvw
  have a1 := congrArg (fun T : E →L[ℝ] E => T v) h5
  have a2 := congrArg (fun T : E →L[ℝ] E => T w) h5
  have e : ∀ v : E, ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E i).symm (chartAt E i p)) : E →L[ℝ] E)
    ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E i) p : E →L[ℝ] E) v) = v :=
    fun v => congrArg (fun T : E →L[ℝ] E => T v) h5
  rw [← e v, ← e w, hvw]

theorem Am_invertible {i : M} {θ : FMT E M n} (hi : bp θ ∈ (chartAt E i).source) :
    (Am b i θ).IsInvertible := by
  obtain ⟨a, ha⟩ := θ.2
  rw [Am_of_basis b hi (a := fun j => a j) ha]
  apply invertible_of_injective
  refine (mfderiv_chart_inj hi).comp ?_
  let a' : Module.Basis (Fin n) ℝ E := a
  have : (b.constr ℝ fun j => a' j) = (b.equiv a' (Equiv.refl _) : E →ₗ[ℝ] E) := by
    apply b.ext; intro j; simp [Module.Basis.constr_basis]
  change Function.Injective (b.constr ℝ fun j => a' j)
  rw [this]
  exact (b.equiv a' (Equiv.refl _)).injective

theorem Am_cont (i : M) : ContinuousOn (Am b i) {θ : FMT E M n | bp θ ∈ (chartAt E i).source} := by
  have h1 : ∀ θ : FMT E M n, Am b i θ = ∑ j, (LinearMap.toContinuousLinearMap (b.coord j)).smulRight
      (trivializationAt E (TangentSpace 𝓘(ℝ, E)) i (θ.val.2 j)).2 := by
    intro θ
    apply clm_ext b
    intro j
    rw [Am_apply, sum_apply, Finset.sum_eq_single j]
    · simp
    · intro j' _ hj'
      simp [Finsupp.single_apply, hj'.symm]
    · simp
  rw [show Am b i = _ from funext h1]
  apply continuousOn_finsetSum
  intro j _
  have h2 : ContinuousOn (fun θ : FMT E M n =>
      (trivializationAt E (TangentSpace 𝓘(ℝ, E)) i (θ.val.2 j)).2)
      {θ | bp θ ∈ (chartAt E i).source} := by
    refine continuous_snd.comp_continuousOn
      ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) i).continuousOn.comp ?_ ?_)
    · exact ((continuous_apply j).comp (continuous_snd.comp continuous_subtype_val)).continuousOn
    · intro θ hθ
      exact (mem_src i θ j).2 hθ
  exact ((ContinuousLinearMap.smulRightL ℝ E E
    (LinearMap.toContinuousLinearMap (b.coord j))).continuous).comp_continuousOn h2

theorem FM_ext {θ θ' : FMT E M n} (h : bp θ = bp θ') (hA : Am b (bp θ) θ = Am b (bp θ) θ') :
    θ = θ' := by
  apply Subtype.ext
  apply Prod.ext h
  funext j
  set e := trivializationAt E (TangentSpace 𝓘(ℝ, E)) (bp θ) with he
  have h1 : θ.val.2 j ∈ e.source := (mem_src _ θ j).2 (mem_chart_source E _)
  have h2 : θ'.val.2 j ∈ e.source := (mem_src _ θ' j).2 (by rw [← h]; exact mem_chart_source E _)
  have h3 : e (θ.val.2 j) = e (θ'.val.2 j) := by
    apply Prod.ext
    · rw [e.coe_fst h1, e.coe_fst h2, bp_proj, bp_proj, h]
    · rw [he, ← Am_apply b, ← Am_apply b, hA]
  exact e.injOn h1 h2 h3

theorem FM_cont {Y : Type*} [TopologicalSpace Y] {φ : Y → FMT E M n}
    (h : Continuous fun y => bp (φ y))
    (hA : ∀ y₀, ContinuousAt (fun y => Am b (bp (φ y₀)) (φ y)) y₀) : Continuous φ := by
  refine Continuous.subtype_mk (h.prodMk (continuous_pi fun j => ?_)) _
  rw [continuous_iff_continuousAt]
  intro y₀
  rw [FiberBundle.continuousAt_totalSpace]
  constructor
  · simp only [bp_proj]; exact h.continuousAt
  · rw [bp_proj]
    simp only [← Am_apply b]
    exact (hA y₀).clm_apply continuousAt_const

/-- Rescaling a frame. -/
noncomputable def sc (θ : FMT E M n) (t : ℝ) (ht : t ≠ 0) : FMT E M n :=
  ⟨(θ.val.1, fun j => ⟨(θ.val.2 j).proj, t • (θ.val.2 j).snd⟩), by
    obtain ⟨a, ha⟩ := θ.2
    refine ⟨a.isUnitSMul (w := fun _ => t) (fun _ => isUnit_iff_ne_zero.2 ht), fun j => ?_⟩
    simp only [Module.Basis.isUnitSMul_apply]
    rw [ha j]⟩

theorem Am_sc {i : M} {θ : FMT E M n} (hi : bp θ ∈ (chartAt E i).source) {t : ℝ} (ht : t ≠ 0) :
    Am b i (sc θ t ht) = t • Am b i θ := by
  obtain ⟨a, ha⟩ := θ.2
  have hi' : bp (sc θ t ht) ∈ (chartAt E i).source := hi
  have ha' : ∀ j, (sc θ t ht).val.2 j = ⟨bp (sc θ t ht), t • (a j : E)⟩ := by
    intro j
    simp only [sc, bp]
    rw [ha j]
  rw [Am_of_basis b hi (a := fun j => a j) ha, Am_of_basis b hi' (a := fun j => t • (a j : E)) ha']
  apply clm_ext b
  intro j
  change (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E i) (bp θ) : E →L[ℝ] E)
      (b.constr ℝ (fun j => t • (a j : E)) (b j)) =
    t • (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E i) (bp θ) : E →L[ℝ] E)
      (b.constr ℝ (fun j => (a j : E)) (b j))
  rw [Module.Basis.constr_basis, Module.Basis.constr_basis]
  exact map_smul (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E i) (bp θ) : E →L[ℝ] E) t (a j : E)

/-! ### Topology of the frame space -/

omit [FiniteDimensional ℝ E] in
theorem TM_t2 [T2Space M] : T2Space (TangentBundle 𝓘(ℝ, E) M) := by
  refine ⟨fun x y hxy => ?_⟩
  by_cases h : x.proj = y.proj
  · set e := trivializationAt E (TangentSpace 𝓘(ℝ, E)) x.proj
    have hx : x ∈ e.source := by
      rw [TangentBundle.trivializationAt_source]; exact mem_chart_source E x.proj
    have hy : y ∈ e.source := by
      rw [TangentBundle.trivializationAt_source, mem_preimage]
      change y.proj ∈ (chartAt E x.proj).source
      rw [← h]; exact mem_chart_source E x.proj
    obtain ⟨u, v, hu, hv, hxu, hyv, huv⟩ := t2_separation (e.injOn.ne hx hy hxy)
    refine ⟨e.source ∩ e ⁻¹' u, e.source ∩ e ⁻¹' v, e.toOpenPartialHomeomorph.isOpen_inter_preimage hu,
      e.toOpenPartialHomeomorph.isOpen_inter_preimage hv, ⟨hx, hxu⟩, ⟨hy, hyv⟩, ?_⟩
    exact (huv.preimage e).mono inter_subset_right inter_subset_right
  · have hc : Continuous (Bundle.TotalSpace.proj : TangentBundle 𝓘(ℝ, E) M → M) :=
      FiberBundle.continuous_proj E _
    obtain ⟨u, v, hu, hv, hxu, hyv, huv⟩ := t2_separation h
    exact ⟨_, _, hu.preimage hc, hv.preimage hc, hxu, hyv, huv.preimage _⟩

theorem TM_sc [SecondCountableTopology M] :
    SecondCountableTopology (TangentBundle 𝓘(ℝ, E) M) := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨s, hs, hU⟩ := TopologicalSpace.countable_cover_nhds
    (fun x : M => (chartAt E x).open_source.mem_nhds (mem_chart_source E x))
  have : SecondCountableTopology (ModelProd E E) :=
    inferInstanceAs (SecondCountableTopology (E × E))
  refine ChartedSpace.secondCountable_of_countable_cover (ModelProd E E)
    (s := (fun x : M => (⟨x, 0⟩ : TangentBundle 𝓘(ℝ, E) M)) '' s) ?_ (hs.image _)
  rw [eq_univ_iff_forall]
  intro v
  have : v.proj ∈ ⋃ x ∈ s, (chartAt E x).source := by rw [hU]; trivial
  simp only [mem_iUnion, exists_prop] at this ⊢
  obtain ⟨x, hx, hv⟩ := this
  exact ⟨_, ⟨x, hx, rfl⟩, by rw [TangentBundle.mem_chart_source_iff]; exact hv⟩

theorem FM_metrizable [T2Space M] [SecondCountableTopology M] : MetrizableSpace (FMT E M n) := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have := TM_t2 (E := E) (M := M)
  have := TM_sc (E := E) (M := M)
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  have : LocallyCompactSpace (ModelProd E E) := inferInstanceAs (LocallyCompactSpace (E × E))
  have : LocallyCompactSpace (TangentBundle 𝓘(ℝ, E) M) :=
    ChartedSpace.locallyCompactSpace (ModelProd E E) _
  have : MetrizableSpace M := metrizableSpace_of_t3_secondCountable M
  have : MetrizableSpace (TangentBundle 𝓘(ℝ, E) M) := metrizableSpace_of_t3_secondCountable _
  have : MetrizableSpace (M × (Fin n → TangentBundle 𝓘(ℝ, E) M)) := inferInstance
  exact Topology.IsEmbedding.subtypeVal.metrizableSpace

end frames
end OMA.Frames146209

namespace OMA.Frames146209
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace

section centre
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {n : ℕ} (b : Module.Basis (Fin n) ℝ E) (ρ : SmoothPartitionOfUnity M 𝓘(ℝ, E) M univ)

/-- Sum of the squares of the partition of unity. -/
noncomputable def sq (p : M) : ℝ := ∑ᶠ i, ρ i p * ρ i p

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem locfin (p₀ : M) : ∃ I : Finset M, ∀ᶠ p in 𝓝 p₀, ∀ i ∉ I, ρ i p = 0 := by
  refine ⟨ρ.fintsupport p₀, ?_⟩
  filter_upwards [ρ.eventually_finsupport_subset p₀] with p hp i hi
  by_contra h
  exact hi (hp ((ρ.mem_finsupport p).2 h))

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem sq_eq {I : Finset M} {p : M} (h : ∀ i ∉ I, ρ i p = 0) : sq ρ p = ∑ i ∈ I, ρ i p * ρ i p := by
  apply finsum_eq_sum_of_support_subset
  intro i hi
  by_contra hI
  exact hi (by simp [h i hI])

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem sq_cont : Continuous (sq ρ) := by
  rw [continuous_iff_continuousAt]
  intro p₀
  obtain ⟨I, hI⟩ := locfin ρ p₀
  have : ContinuousAt (fun p => ∑ i ∈ I, ρ i p * ρ i p) p₀ := by
    apply Continuous.continuousAt
    exact continuous_finsetSum _ fun i _ => (ρ i).contMDiff.continuous.mul (ρ i).contMDiff.continuous
  refine this.congr ?_
  filter_upwards [hI] with p hp using (sq_eq ρ hp).symm

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem sq_pos (p : M) : 0 < sq ρ p := by
  obtain ⟨I, hI⟩ := locfin ρ p
  have hI := hI.self_of_nhds
  obtain ⟨i, hi⟩ := ρ.exists_pos_of_mem (mem_univ p)
  rw [sq_eq ρ hI]
  have hiI : i ∈ I := by
    by_contra h
    exact hi.ne' (hI i h)
  exact Finset.sum_pos' (fun i _ => mul_self_nonneg _) ⟨i, hiI, mul_pos hi hi⟩

/-- The coefficients of the centred coordinates. -/
noncomputable def Bc (i : M) (θ : FMT E M n) : E →L[ℝ] E :=
  (ρ i (bp θ) / sq ρ (bp θ)) • ContinuousLinearMap.inverse (Am b i θ)

variable (hρ : ρ.IsSubordinate fun i => (chartAt E i).source)

include hρ in
theorem Bc_cont (i : M) : Continuous (Bc b ρ i) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  rw [continuous_iff_continuousAt]
  intro θ₀
  by_cases h : bp θ₀ ∈ (chartAt E i).source
  · have ho : IsOpen {θ : FMT E M n | bp θ ∈ (chartAt E i).source} :=
      (chartAt E i).open_source.preimage bp_cont
    have h1 : ContinuousAt (Am b i) θ₀ := (Am_cont b i).continuousAt (ho.mem_nhds h)
    obtain ⟨e, he⟩ := Am_invertible b h
    have h2 : ContinuousAt (ContinuousLinearMap.inverse : (E →L[ℝ] E) → E →L[ℝ] E) (Am b i θ₀) := by
      rw [← he]
      exact (contDiffAt_map_inverse (𝕜 := ℝ) (n := 0) e).continuousAt
    have h3 : ContinuousAt (fun θ => ContinuousLinearMap.inverse (Am b i θ)) θ₀ :=
      ContinuousAt.comp (g := ContinuousLinearMap.inverse) h2 h1
    have h4 : Continuous (fun θ : FMT E M n => ρ i (bp θ) / sq ρ (bp θ)) :=
      ((ρ i).contMDiff.continuous.comp bp_cont).div ((sq_cont ρ).comp bp_cont) fun θ => (sq_pos ρ _).ne'
    exact h4.continuousAt.smul h3
  · have h1 : bp θ₀ ∈ (tsupport (ρ i))ᶜ := fun h' => h (hρ i h')
    have h2 : ∀ᶠ θ in 𝓝 θ₀, bp θ ∈ (tsupport (ρ i))ᶜ :=
      bp_cont.continuousAt.eventually ((isClosed_tsupport _).isOpen_compl.mem_nhds h1)
    have h3 : (fun _ => (0 : E →L[ℝ] E)) =ᶠ[𝓝 θ₀] Bc b ρ i := by
      filter_upwards [h2] with θ hθ
      rw [Bc, image_eq_zero_of_notMem_tsupport hθ, zero_div, zero_smul]
    exact continuousAt_const.congr h3

/-- Constant terms. -/
noncomputable def βc (i : M) (θ : FMT E M n) : E := Bc b ρ i θ (chartAt E i (bp θ))

include hρ in
theorem βc_cont (i : M) : Continuous (βc b ρ i) := by
  rw [continuous_iff_continuousAt]
  intro θ₀
  by_cases h : bp θ₀ ∈ (chartAt E i).source
  · have h1 : ContinuousAt (fun θ : FMT E M n => chartAt E i (bp θ)) θ₀ :=
      ContinuousAt.comp (g := chartAt E i) ((chartAt E i).continuousAt h) bp_cont.continuousAt
    exact (Bc_cont b ρ hρ i).continuousAt.clm_apply h1
  · have h1 : bp θ₀ ∈ (tsupport (ρ i))ᶜ := fun h' => h (hρ i h')
    have h2 : ∀ᶠ θ in 𝓝 θ₀, bp θ ∈ (tsupport (ρ i))ᶜ :=
      bp_cont.continuousAt.eventually ((isClosed_tsupport _).isOpen_compl.mem_nhds h1)
    have h3 : (fun _ => (0 : E)) =ᶠ[𝓝 θ₀] βc b ρ i := by
      filter_upwards [h2] with θ hθ
      rw [βc, Bc, image_eq_zero_of_notMem_tsupport hθ, zero_div, zero_smul]; rfl
    exact continuousAt_const.congr h3

/-- Centred coordinates: `Hh (θ, ·)` vanishes at the base point of `θ`, where its derivative is
inverse to the frame. -/
noncomputable def Hh (x : FMT E M n × M) : E :=
  ∑ᶠ i, ρ i x.2 • Bc b ρ i x.1 (chartAt E i x.2 - chartAt E i (bp x.1))

theorem Hh_eq {I : Finset M} {θ : FMT E M n} (h : ∀ i ∉ I, ρ i (bp θ) = 0) (q : M) :
    Hh b ρ (θ, q) = ∑ i ∈ I, ρ i q • Bc b ρ i θ (chartAt E i q - chartAt E i (bp θ)) := by
  apply finsum_eq_sum_of_support_subset
  intro i hi
  by_contra hI
  exact hi (by simp [Bc, h i hI])

theorem Hh_zero (θ : FMT E M n) : Hh b ρ (θ, bp θ) = 0 := by
  simp [Hh]

include hρ in
theorem Hh_SF : SF (Hh b ρ : FMT E M n × M → E) := by
  intro c hc k
  apply CF.of_local
  rintro ⟨θ₀, z₀⟩ ⟨-, hz₀⟩
  obtain ⟨I, hI⟩ := locfin ρ (bp θ₀)
  obtain ⟨W, hW, hWo, hθW⟩ := eventually_nhds_iff.1 hI
  have hO : IsOpen ((bp ⁻¹' W : Set (FMT E M n)) ×ˢ c.target) :=
    (hWo.preimage bp_cont).prod c.open_target
  refine ⟨_, hO, ⟨hθW, hz₀⟩, ?_⟩
  have hsymm : ∀ z ∈ c.target, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c.symm z :=
    fun z hz => chart_symm_contMDiffAt hc hz
  have h1 : ∀ i, ContDiffOn ℝ ∞ (fun z => ρ i (c.symm z)) c.target := by
    intro i z hz
    have : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun z => ρ i (c.symm z)) z :=
      ContMDiffAt.comp (g := ρ i) (f := c.symm) z (ρ i).contMDiff.contMDiffAt (hsymm z hz)
    exact (contMDiffAt_iff_contDiffAt.1 this).contDiffWithinAt
  have h2 : ∀ i, ContDiffOn ℝ ∞ (fun z => ρ i (c.symm z) • chartAt E i (c.symm z)) c.target := by
    intro i z hz
    have h3 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun q => ρ i q • chartAt E i q) :=
      ρ.contMDiff_smul fun x hx => chart_contMDiffAt (chart_mem_atlas E i) (hρ i hx)
    have : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun z => ρ i (c.symm z) • chartAt E i (c.symm z)) z :=
      ContMDiffAt.comp (g := fun q => ρ i q • chartAt E i q) (f := c.symm) z h3.contMDiffAt
        (hsymm z hz)
    exact (contMDiffAt_iff_contDiffAt.1 this).contDiffWithinAt
  have h4 : ∀ i, CF k (fun p : FMT E M n × E =>
      Bc b ρ i p.1 (ρ i (c.symm p.2) • chartAt E i (c.symm p.2)) +
        (ρ i (c.symm p.2)) • (-βc b ρ i p.1)) ((bp ⁻¹' W : Set (FMT E M n)) ×ˢ c.target) := by
    intro i
    have a1 : CF k (fun p : FMT E M n × E => ρ i (c.symm p.2) • chartAt E i (c.symm p.2))
        ((bp ⁻¹' W : Set (FMT E M n)) ×ˢ c.target) :=
      (CF.of_contDiffOn c.open_target (h2 i)).mono fun p hp => hp.2
    have a2 : CF k (fun p : FMT E M n × E => ρ i (c.symm p.2))
        ((bp ⁻¹' W : Set (FMT E M n)) ×ˢ c.target) :=
      (CF.of_contDiffOn c.open_target (h1 i)).mono fun p hp => hp.2
    have a3 : CF k (fun p : FMT E M n × E => Bc b ρ i p.1)
        ((bp ⁻¹' W : Set (FMT E M n)) ×ˢ c.target) :=
      CF.param ((Bc_cont b ρ hρ i).comp continuous_fst).continuousOn
    have a4 : CF k (fun p : FMT E M n × E => -βc b ρ i p.1)
        ((bp ⁻¹' W : Set (FMT E M n)) ×ˢ c.target) :=
      CF.param (a := fun θ => -βc b ρ i θ)
        ((βc_cont b ρ hρ i).neg.comp continuous_fst).continuousOn
    exact (CF.bilin (ContinuousLinearMap.id ℝ (E →L[ℝ] E)) hO a3 a1).add hO
      (CF.bilin (ContinuousLinearMap.lsmul ℝ ℝ) hO a2 a4)
  refine (CF.sum I hO fun i _ => h4 i).congr hO ?_
  rintro ⟨θ, z⟩ ⟨hθ, -⟩
  simp only [loc]
  rw [Hh_eq b ρ (hW _ hθ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [βc, map_sub, map_smul, smul_sub, smul_neg]
  abel

include hρ in
theorem Hh_deriv {i₀ : M} {θ : FMT E M n} (h₀ : bp θ ∈ (chartAt E i₀).source) :
    (dd (loc (Hh b ρ) (chartAt E i₀)) (θ, chartAt E i₀ (bp θ))).comp (Am b i₀ θ) =
      ContinuousLinearMap.id ℝ E := by
  classical
  obtain ⟨I, hI⟩ := locfin ρ (bp θ)
  have hI := hI.self_of_nhds
  set c := chartAt E i₀ with hcd
  have hc : c ∈ atlas E M := chart_mem_atlas E i₀
  have hcs : c.symm (c (bp θ)) = bp θ := c.left_inv h₀
  -- derivative of each term
  have key : ∀ i, ∃ T : E →L[ℝ] E, HasFDerivAt (fun z => ρ i (c.symm z) •
      Bc b ρ i θ (chartAt E i (c.symm z) - chartAt E i (bp θ))) T (c (bp θ)) ∧
      T.comp (Am b i₀ θ) = (ρ i (bp θ) * ρ i (bp θ) / sq ρ (bp θ)) • ContinuousLinearMap.id ℝ E := by
    intro i
    by_cases hi : bp θ ∈ (chartAt E i).source
    · obtain ⟨T, -, hT⟩ := trans_diff (chart_mem_atlas E i) hc hi h₀
      have h1 : DifferentiableAt ℝ (fun z => ρ i (c.symm z)) (c (bp θ)) := by
        have : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun z => ρ i (c.symm z)) (c (bp θ)) :=
          ContMDiffAt.comp (g := ρ i) (f := c.symm) _ (ρ i).contMDiff.contMDiffAt
            (chart_symm_contMDiffAt hc (c.map_source h₀))
        exact (contMDiffAt_iff_contDiffAt.1 this).differentiableAt (by simp)
      have h2 := (Bc b ρ i θ).hasFDerivAt.comp (c (bp θ)) (hT.sub_const (chartAt E i (bp θ)))
      refine ⟨_, h1.hasFDerivAt.smul h2, ?_⟩
      have hA := Am_trans b hi h₀ hT
      obtain ⟨e, he⟩ := Am_invertible b hi
      ext v
      have hv : T (Am b i₀ θ v) = e v := by
        have := congrArg (fun S : E →L[ℝ] E => S v) hA
        rw [← he] at this
        exact this.symm
      simp only [Function.comp, hcs, sub_self, map_zero, add_apply,
        ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
        smul_zero, add_zero, ContinuousLinearMap.id_apply]
      rw [hv, Bc, ← he, ContinuousLinearMap.inverse_equiv]
      simp only [smul_apply, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]
      rw [smul_smul, mul_div_assoc]
    · have h0 : ρ i (bp θ) = 0 := image_eq_zero_of_notMem_tsupport fun h' => hi (hρ i h')
      refine ⟨0, ?_, by simp [h0]⟩
      have : (fun z => ρ i (c.symm z) •
        Bc b ρ i θ (chartAt E i (c.symm z) - chartAt E i (bp θ))) = fun _ => 0 := by
        funext z; simp [Bc, h0]
      rw [this]; exact hasFDerivAt_const _ _
  choose T hT hTA using key
  have h1 : HasFDerivAt (fun z => loc (Hh b ρ) c (θ, z)) (∑ i ∈ I, T i) (c (bp θ)) := by
    have : (fun z => loc (Hh b ρ) c (θ, z)) = fun z => ∑ i ∈ I, ρ i (c.symm z) •
        Bc b ρ i θ (chartAt E i (c.symm z) - chartAt E i (bp θ)) := by
      funext z; exact Hh_eq b ρ hI _
    rw [this]
    exact HasFDerivAt.fun_sum fun i _ => hT i
  have h2 : dd (loc (Hh b ρ) c) (θ, c (bp θ)) = ∑ i ∈ I, T i := h1.fderiv
  rw [h2]
  have h3 : (∑ i ∈ I, T i).comp (Am b i₀ θ) = ∑ i ∈ I, (T i).comp (Am b i₀ θ) := by
    ext v; simp
  rw [h3, Finset.sum_congr rfl fun i _ => hTA i, ← Finset.sum_smul, ← Finset.sum_div, ← sq_eq ρ hI,
    div_self (sq_pos ρ _).ne', one_smul]

/-! ### The derivative at the origin of a map defined on `B` -/

theorem hasMFDerivAt_val {B : Opens E} (o : B) :
    HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : B → E) o (ContinuousLinearMap.id ℝ E) := by
  refine ⟨continuous_subtype_val.continuousAt, ?_⟩
  apply HasFDerivAt.hasFDerivWithinAt
  have hself : ∀ a y : E, chartAt E a y = y := fun _ _ => rfl
  have h1 : ∀ y : B, chartAt E o y = y.val := fun y => by
    rw [Opens.chartAt_eq]; rfl
  have h2 : writtenInExtChartAt 𝓘(ℝ, E) 𝓘(ℝ, E) o (Subtype.val : B → E) =ᶠ[𝓝 (extChartAt 𝓘(ℝ, E) o o)]
      id := by
    have : (chartAt E o).target ∈ 𝓝 (extChartAt 𝓘(ℝ, E) o o) := by
      simpa using (chartAt E o).open_target.mem_nhds ((chartAt E o).map_source (mem_chart_source E o))
    filter_upwards [this] with z hz
    simp only [writtenInExtChartAt, mfld_simps]
    rw [hself, ← h1, (chartAt E o).right_inv hz]
  exact (hasFDerivAt_id _).congr_of_eventuallyEq h2

theorem chart_mfderiv {B : Opens E} {F : E → M} (o : B) (hF : Good (B : Set E) F) {i : M}
    (hi : F o ∈ (chartAt E i).source) :
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E i) (F o) : E →L[ℝ] E).comp
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun x : B => F x) o : E →L[ℝ] E) =
      fderiv ℝ (fun y => chartAt E i (F y)) o := by
  have h1 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (fun x : B => F x) o :=
    (hF.isSmoothEmbedding.contMDiff o).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E i) (F o) :=
    (chart_contMDiffAt (chart_mem_atlas E i) hi).mdifferentiableAt (by simp)
  have h3 := HasMFDerivAt.comp o h2.hasMFDerivAt h1.hasMFDerivAt
  have h4 := ((hF.2.2 o o.2 _ (chart_mem_atlas E i) hi).1.differentiableAt (by simp)).hasFDerivAt
  have h5 := HasMFDerivAt.comp o h4.hasMFDerivAt (hasMFDerivAt_val o)
  have h6 := hasMFDerivAt_unique h3 h5
  refine h6.trans ?_
  exact ContinuousLinearMap.comp_id _

end centre
end OMA.Frames146209

namespace OMA.Frames146209
open scoped Manifold ContDiff Topology unitInterval
open Set Filter TopologicalSpace

section main
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {n : ℕ} {B : Opens E}

instance instTopEmbT (B : Opens E) (M : Type*) [TopologicalSpace M] [ChartedSpace E M] :
    TopologicalSpace (EmbT B M) := embTop B M

theorem EmbT.good (o : B) (f : EmbT B M) : Good (B : Set E) (ex o f.val) :=
  good_of_isSmoothEmbedding (by rw [ex_restrict]; exact f.2)

/-- A good map as an embedding. -/
def Good.toEmb {F : E → M} (h : Good (B : Set E) F) : EmbT B M :=
  ⟨fun x => F x, h.isSmoothEmbedding⟩

theorem invertible_of_comp {S T : E →L[ℝ] E} (h : S.comp T = ContinuousLinearMap.id ℝ E) :
    S.IsInvertible ∧ T.IsInvertible := by
  have hT : Function.Injective T := by
    intro v w hvw
    have a1 := congrArg (fun L : E →L[ℝ] E => L v) h
    have a2 := congrArg (fun L : E →L[ℝ] E => L w) h
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at a1 a2
    rw [← a1, ← a2, hvw]
  refine ⟨?_, invertible_of_injective hT⟩
  obtain ⟨e, rfl⟩ := invertible_of_injective hT
  refine ⟨e.symm, ?_⟩
  ext v
  have a1 := congrArg (fun L : E →L[ℝ] E => L (e.symm v)) h
  simpa using a1.symm

theorem frame_exists (o : B) (b : Module.Basis (Fin n) ℝ E) (f : EmbT B M) :
    ∃ a : Module.Basis (Fin n) ℝ (TangentSpace 𝓘(ℝ, E) (f.val o)), ∀ j,
      a j = (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f.val o : E →L[ℝ] E) (b j) := by
  have hg := f.good o
  have hs : ex o f.val o ∈ (chartAt E (ex o f.val o)).source := mem_chart_source _ _
  have h1 := chart_mfderiv o hg hs
  have h2 := (hg.2.2 o o.2 _ (chart_mem_atlas _ _) hs).2
  rw [← h1, ex_restrict] at h2
  have h3 : Function.Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f.val o : E →L[ℝ] E) :=
    Function.Injective.of_comp (f := (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E (ex o f.val o))
      (ex o f.val o) : E →L[ℝ] E)) (inv_inj h2)
  let D : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f.val o
  let a : Module.Basis (Fin n) ℝ E := b.map (LinearEquiv.ofInjectiveEndo D.toLinearMap h3)
  have ha : ∀ j, a j = D (b j) := fun j => by
    simp only [a, Module.Basis.map_apply]; rfl
  exact ⟨a, ha⟩

/-- The frame of an embedding at the origin. -/
noncomputable def Psi (o : B) (b : Module.Basis (Fin n) ℝ E) (f : EmbT B M) : FMT E M n :=
  ⟨(f.val o, fun j => ⟨f.val o, (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f.val o : E →L[ℝ] E) (b j)⟩), by
    obtain ⟨a, ha⟩ := frame_exists o b f
    exact ⟨a, fun j => by rw [ha j]⟩⟩

theorem Am_Psi (o : B) (b : Module.Basis (Fin n) ℝ E) (f : EmbT B M) {F : E → M}
    (hF : Good (B : Set E) F) (hFf : ∀ x : B, F x = f.val x) {i : M}
    (hi : f.val o ∈ (chartAt E i).source) :
    Am b i (Psi o b f) = fderiv ℝ (fun y => chartAt E i (F y)) o := by
  have h1 := Am_of_basis b (θ := Psi o b f) (i := i) hi
    (a := fun j => (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f.val o : E →L[ℝ] E) (b j)) (fun j => rfl)
  have h2 : f.val = fun x : B => F x := funext fun x => (hFf x).symm
  rw [h1, ← chart_mfderiv o hF (i := i) (by rw [hFf]; exact hi)]
  apply clm_ext b
  intro j
  change (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E i) (f.val o) : E →L[ℝ] E)
    (b.constr ℝ (fun j => (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f.val o : E →L[ℝ] E) (b j)) (b j)) =
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E i) (F o) : E →L[ℝ] E)
      ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun x : B => F x) o : E →L[ℝ] E) (b j))
  rw [Module.Basis.constr_basis, ← h2, hFf]

theorem Psi_cont (hB : (B : Set E) = Metric.ball 0 1) (o : B) (b : Module.Basis (Fin n) ℝ E) :
    Continuous (Psi o b : EmbT B M → FMT E M n) := by
  have hev := ev_SFam (M := M) hB o
  have hO : IsOpen ((univ : Set (EmbT B M)) ×ˢ (B : Set E)) := isOpen_univ.prod B.2
  have hbp : ∀ f : EmbT B M, bp (Psi o b f) = ex o f.val o := fun f => (ex_coe o f.val o).symm
  apply FM_cont b
  · simp only [hbp]
    exact continuousOn_univ.1 (hev.1.comp (f := fun f : EmbT B M => (f, (o : E)))
      (by fun_prop) (fun f _ => ⟨mem_univ _, o.2⟩))
  · intro f₀
    set i := bp (Psi o b f₀) with hi
    set c := chartAt E i with hcd
    have ho := hev.1.isOpen_inter_preimage hO c.open_source
    have hm : (f₀, (o : E)) ∈ (univ ×ˢ (B : Set E)) ∩
        (fun p : EmbT B M × E => ex o p.1.val p.2) ⁻¹' c.source := by
      refine ⟨⟨mem_univ _, o.2⟩, ?_⟩
      change ex o f₀.val o ∈ c.source
      rw [← hbp]; exact mem_chart_source E _
    have h1 := ((hev.2 c (chart_mem_atlas _ _)).dd 0).cont.continuousAt (ho.mem_nhds hm)
    have hc : ContinuousAt (fun f : EmbT B M => (f, (o : E))) f₀ := by fun_prop
    have h2 := ContinuousAt.comp (f := fun f : EmbT B M => (f, (o : E))) h1 hc
    refine h2.congr ?_
    filter_upwards [hc.eventually (ho.mem_nhds hm)] with f hf
    have hf' : f.val o ∈ c.source := by
      have hf2 : ex o f.val o ∈ c.source := hf.2
      rwa [ex_coe o f.val o] at hf2
    exact (Am_Psi o b f (f.good o) (ex_coe o f.val) hf').symm

theorem CI.smul_param {Y : Type*} [TopologicalSpace Y] {l : Y → ℝ} (hl : Continuous l)
    {w : Y × E → E} {Ω : Set (Y × E)} (hΩ : IsOpen Ω) (hw : CI w Ω) :
    CI (fun p => l p.1 • w p) Ω := fun k =>
  CF.bilin (ContinuousLinearMap.lsmul ℝ ℝ) hΩ
    (CF.param (hl.comp continuous_fst).continuousOn) (hw k)

/-- Rescaling an embedding. -/
theorem Good.scale (hB : (B : Set E) = Metric.ball 0 1) {F : E → M} (hF : Good (B : Set E) F)
    {μ : ℝ} (h0 : 0 < μ) (h1 : μ ≤ 1) : Good (B : Set E) (fun x => F (μ • x)) := by
  have hm : ∀ x ∈ (B : Set E), μ • x ∈ (B : Set E) := by
    intro x hx
    rw [hB, mem_ball_zero_iff] at hx ⊢
    rw [norm_smul, Real.norm_of_nonneg h0.le]
    nlinarith [norm_nonneg x]
  refine ⟨hF.1.comp (by fun_prop) hm, ?_, ?_⟩
  · intro x hx y hy hxy
    exact smul_right_injective E h0.ne' (hF.2.1 (hm x hx) (hm y hy) hxy)
  · intro x hx c hc hxc
    obtain ⟨a1, a2⟩ := hF.2.2 _ (hm x hx) c hc hxc
    have hl : HasFDerivAt (fun y : E => μ • y) (μ • ContinuousLinearMap.id ℝ E) x :=
      (hasFDerivAt_id x).const_smul μ
    refine ⟨ContDiffAt.comp (g := fun y => c (F y)) x a1 (by fun_prop), ?_⟩
    have h3 := HasFDerivAt.comp (g := fun y => c (F y)) x
      (a1.differentiableAt (by simp)).hasFDerivAt hl
    have h4 : fderiv ℝ (fun y => c (F (μ • y))) x = _ := h3.fderiv
    rw [h4]
    apply invertible_of_injective
    refine (inv_inj a2).comp ?_
    intro v w hvw
    exact smul_right_injective E h0.ne' hvw

theorem result [T2Space M] [SecondCountableTopology M] (hB : (B : Set E) = Metric.ball 0 1)
    (o : B) (ho : (o : E) = 0) (b : Module.Basis (Fin n) ℝ E) :
    ∃ ψ : ContinuousMap.HomotopyEquiv (EmbT B M) (FMT E M n), ∀ f, ψ f = Psi o b f := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  have hmet := FM_metrizable (E := E) (M := M) (n := n)
  letI := metrizableSpaceMetric (FMT E M n)
  have h0B : (0 : E) ∈ (B : Set E) := by rw [← ho]; exact o.2
  have hBn : ∀ x : E, x ∈ (B : Set E) ↔ ‖x‖ < 1 := fun x => by rw [hB, mem_ball_zero_iff]
  -- centred coordinates and their inverse
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate_chartAt_source 𝓘(ℝ, E) M
  set H : FMT E M n × M → E := Hh b ρ with hHdef
  have hSF : SF H := Hh_SF b ρ hρ
  have H0 : ∀ θ, H (θ, bp θ) = 0 := Hh_zero b ρ
  have Hd : ∀ (i : M) (θ : FMT E M n), bp θ ∈ (chartAt E i).source →
      (dd (loc H (chartAt E i)) (θ, chartAt E i (bp θ))).comp (Am b i θ) =
        ContinuousLinearMap.id ℝ E := fun i θ h => Hh_deriv b ρ hρ h
  have hReg : ∀ θ, Reg H θ (bp θ) := fun θ =>
    Reg.of_one hSF (chart_mem_atlas E (bp θ)) (mem_chart_source E _)
      (invertible_of_comp (Hd _ θ (mem_chart_source E _))).1
  obtain ⟨R, G, hR, hGc, hG0, hG⟩ := global_inverse hSF bp_cont H0 hReg
  set ΩG : Set (FMT E M n × E) := {p | ‖p.2‖ < R p.1} with hΩG
  have hΩGo : IsOpen ΩG := isOpen_lt (by fun_prop) (R.continuous.comp continuous_fst)
  have hinvf : ∀ c ∈ atlas E M, _ := fun c hc =>
    inverse_family hSF hΩGo hGc (fun p hp => (hG p.1 p.2 hp).1) (fun p hp => (hG p.1 p.2 hp).2)
      (c := c) hc
  have hGS : SFam G ΩG := ⟨hGc, fun c hc => (hinvf c hc).1⟩
  have hGo : ∀ c : OpenPartialHomeomorph M E, IsOpen (ΩG ∩ G ⁻¹' c.source) :=
    fun c => hGc.isOpen_inter_preimage hΩGo c.open_source
  have goodG : ∀ (θ : FMT E M n) (w : E → E), InjOn w B →
      (∀ x ∈ (B : Set E), ContDiffAt ℝ ∞ w x ∧ (fderiv ℝ w x).IsInvertible ∧ ‖w x‖ < R θ) →
      Good (B : Set E) (fun x => G (θ, w x)) := by
    intro θ w hwi hw
    refine ⟨?_, ?_, ?_⟩
    · refine hGc.comp (f := fun x => (θ, w x)) ?_ fun x hx => (hw x hx).2.2
      exact continuousOn_const.prodMk
        fun x hx => (hw x hx).1.continuousAt.continuousWithinAt
    · intro x hx y hy hxy
      apply hwi hx hy
      have a1 := (hG θ _ (hw x hx).2.2).1
      have a2 := (hG θ _ (hw y hy).2.2).1
      have hxy' : G (θ, w x) = G (θ, w y) := hxy
      rw [← a1, ← a2, hxy']
    · intro x hx c hc hxc
      have hm : (θ, w x) ∈ ΩG ∩ G ⁻¹' c.source := ⟨(hw x hx).2.2, hxc⟩
      have a1 := (hinvf c hc).1.contDiffAt (hGo c) hm
      have a2 := (hinvf c hc).1.diff hm
      refine ⟨ContDiffAt.comp (g := fun y => c (G (θ, y))) x a1 (hw x hx).1, ?_⟩
      have a3 := HasFDerivAt.comp (g := fun y => c (G (θ, y))) x a2
        ((hw x hx).1.differentiableAt (by simp)).hasFDerivAt
      have a4 : fderiv ℝ (fun y => c (G (θ, w y))) x = _ := a3.fderiv
      rw [a4]
      exact invertible_of_injective ((inv_inj (invertible_of_comp ((hinvf c hc).2 _ hm)).2).comp
        (inv_inj (hw x hx).2.1))
  have goodGs : ∀ (θ : FMT E M n) (l : ℝ), 0 < l → l ≤ R θ →
      Good (B : Set E) (fun x => G (θ, l • x)) := by
    intro θ l hl hlR
    apply goodG θ (fun x => l • x)
    · intro x _ y _ hxy
      exact smul_right_injective E hl.ne' hxy
    · intro x hx
      refine ⟨by fun_prop, ?_, ?_⟩
      · have hd : HasFDerivAt (fun y : E => l • y) (l • ContinuousLinearMap.id ℝ E) x :=
          (hasFDerivAt_id x).const_smul l
        rw [hd.fderiv]
        apply invertible_of_injective
        intro v w hvw
        exact smul_right_injective E hl.ne' hvw
      · rw [norm_smul, Real.norm_of_nonneg hl.le]
        have := (hBn x).1 hx
        nlinarith [norm_nonneg x]
  -- embeddings in centred coordinates
  have hev := ev_SFam (M := M) hB o
  have hO : IsOpen ((univ : Set (EmbT B M)) ×ˢ (B : Set E)) := isOpen_univ.prod B.2
  have hΨ : Continuous (Psi o b : EmbT B M → FMT E M n) := Psi_cont hB o b
  have hbp : ∀ f : EmbT B M, bp (Psi o b f) = ex o f.val 0 := fun f => by
    rw [← ho]; exact (ex_coe o f.val o).symm
  set u : EmbT B M × E → E := fun p => H (Psi o b p.1, ex o p.1.val p.2) with hu
  have uCI : CI u (univ ×ˢ (B : Set E)) := hev.push hO hSF hΨ
  have u0 : ∀ f, u (f, 0) = 0 := fun f => by
    simp only [hu]; rw [← hbp]; exact H0 _
  have du0 : ∀ f, dd u (f, 0) = ContinuousLinearMap.id ℝ E := by
    intro f
    set c := chartAt E (bp (Psi o b f)) with hcd
    have hs : ex o f.val 0 ∈ c.source := by rw [← hbp]; exact mem_chart_source E _
    have hs' : f.val o ∈ c.source := mem_chart_source E (bp (Psi o b f))
    have a1 := (((f.good o).2.2 0 h0B c (chart_mem_atlas _ _) hs).1.differentiableAt
      (by simp)).hasFDerivAt
    have a2 : HasFDerivAt (fun z => loc H c (Psi o b f, z)) _ (c (ex o f.val 0)) :=
      (hSF c (chart_mem_atlas _ _)).diff (p := (Psi o b f, c (ex o f.val 0)))
        ⟨mem_univ _, c.map_source hs⟩
    have a3 := HasFDerivAt.comp (g := fun z => loc H c (Psi o b f, z)) (0 : E) a2 a1
    have a4 : (fun y => u (f, y)) =ᶠ[𝓝 0] fun y => loc H c (Psi o b f, c (ex o f.val y)) := by
      have : IsOpen ((B : Set E) ∩ ex o f.val ⁻¹' c.source) :=
        (f.good o).1.isOpen_inter_preimage B.2 c.open_source
      filter_upwards [this.mem_nhds ⟨h0B, hs⟩] with y hy
      simp only [hu, loc]
      rw [c.left_inv hy.2]
    have a5 : dd u (f, 0) = _ := (a3.congr_of_eventuallyEq a4).fderiv
    rw [a5]
    have a6 := Am_Psi o b f (f.good o) (ex_coe o f.val) hs'
    rw [ho] at a6
    rw [← a6, ← hbp]
    exact Hd _ _ (mem_chart_source E _)
  have hstar : ∀ p ∈ (univ : Set (EmbT B M)) ×ˢ (B : Set E), ∀ s ∈ Icc (0:ℝ) 1,
      (p.1, s • p.2) ∈ (univ : Set (EmbT B M)) ×ˢ (B : Set E) := by
    rintro p ⟨-, hp⟩ s hs
    refine ⟨mem_univ _, ?_⟩
    rw [hBn] at hp ⊢
    rw [norm_smul, Real.norm_of_nonneg hs.1]
    nlinarith [norm_nonneg p.2, hs.1, hs.2]
  set v := resc u with hv
  have vCI := resc_CI hO hstar uCI u0
  have vd := resc_deriv uCI
  set Ωv : Set ((EmbT B M × ℝ) × E) :=
    {p | (p.1.1, p.1.2 • p.2) ∈ (univ : Set (EmbT B M)) ×ˢ (B : Set E)} with hΩv
  have hΩvo : IsOpen Ωv := hO.preimage (by fun_prop)
  have v0 : ∀ f x, v ((f, 0), x) = x := fun f x => by simp [hv, resc, du0]
  have vt : ∀ f (t : ℝ) x, t ≠ 0 → t • v ((f, t), x) = u (f, t • x) := fun f t x ht => by
    simp [hv, resc, ht]
  -- a bound for the rescaled maps
  have hvm : ∀ (f : EmbT B M) (t : ℝ) (x : E), t ∈ Icc (0:ℝ) (1/2) → ‖x‖ ≤ 1 →
      ((f, t), x) ∈ Ωv := by
    intro f t x ht hx
    refine ⟨mem_univ _, ?_⟩
    change t • x ∈ (B : Set E)
    rw [hBn, norm_smul, Real.norm_of_nonneg ht.1]
    nlinarith [norm_nonneg x, ht.1, ht.2]
  have : CompactSpace (Metric.closedBall (0:E) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  let h : EmbT B M → (Icc (0:ℝ) (1/2) × Metric.closedBall (0:E) 1) → ℝ := fun f z => ‖v ((f, z.1), z.2)‖
  have hh : Continuous ↿h := by
    have : Continuous fun z : EmbT B M × (Icc (0:ℝ) (1/2) × Metric.closedBall (0:E) 1) => v ((z.1, (z.2.1 : ℝ)), (z.2.2 : E)) :=
      (vCI 0).cont.comp_continuous (f := fun z : EmbT B M × (Icc (0:ℝ) (1/2) × Metric.closedBall (0:E) 1) => ((z.1, (z.2.1 : ℝ)), (z.2.2 : E)))
        (by fun_prop) fun z => hvm _ _ _ z.2.1.2 (mem_closedBall_zero_iff.1 z.2.2.2)
    exact this.norm
  let N : EmbT B M → ℝ := fun f => sSup (h f '' univ)
  have hN : Continuous N := isCompact_univ.continuous_sSup hh
  have hNle : ∀ f (t : ℝ) x, t ∈ Icc (0:ℝ) (1/2) → ‖x‖ ≤ 1 → ‖v ((f, t), x)‖ ≤ N f := by
    intro f t x ht hx
    have hcf : Continuous (h f) := hh.comp (Continuous.prodMk_right f)
    exact le_csSup (isCompact_univ.image hcf).bddAbove
      ⟨(⟨t, ht⟩, ⟨x, by simpa using hx⟩), mem_univ _, rfl⟩
  have hN0 : ∀ f, 0 ≤ N f := fun f =>
    (norm_nonneg _).trans (hNle f 0 0 ⟨le_rfl, by norm_num⟩ (by simp))
  -- the scale
  let r : EmbT B M → ℝ := fun f => R (Psi o b f)
  have hr : Continuous r := R.continuous.comp hΨ
  have hr0 : ∀ f, 0 < r f := fun f => hR _
  let δ : EmbT B M → ℝ := fun f => r f / (2 * (N f + 1 + r f))
  have hD : ∀ f, 0 < N f + 1 + r f := fun f => by linarith [hN0 f, hr0 f]
  have hδ : Continuous δ := hr.div (by fun_prop) fun f => by have := hD f; positivity
  have hδ0 : ∀ f, 0 < δ f := fun f => by have := hD f; have := hr0 f; positivity
  have hδD : ∀ f, δ f * (N f + 1 + r f) = r f / 2 := fun f => by
    have := (hD f).ne'
    simp only [δ]; field_simp
  have hδN : ∀ f, δ f * N f < r f := fun f => by
    nlinarith [hδD f, hδ0 f, hN0 f, hr0 f, mul_pos (hδ0 f) (hr0 f)]
  have hδr : ∀ f, δ f < r f := fun f => by
    nlinarith [hδD f, hδ0 f, mul_nonneg (hδ0 f).le (hN0 f), hr0 f, mul_pos (hδ0 f) (hr0 f)]
  have hδh : ∀ f, δ f ≤ 1 / 2 := fun f => by
    have h1 : δ f * r f ≤ r f / 2 := by
      nlinarith [hδD f, hδ0 f, mul_nonneg (hδ0 f).le (hN0 f)]
    by_contra hcon
    push Not at hcon
    nlinarith [hr0 f]
  -- small embeddings are recovered from their centred coordinates
  have hδB : ∀ f (y : E), ‖y‖ < δ f → y ∈ (B : Set E) := fun f y hy => by
    rw [hBn]; linarith [hδh f]
  have usmall : ∀ f (y : E), ‖y‖ < δ f → ‖u (f, y)‖ < r f := by
    intro f y hy
    have hne := (hδ0 f).ne'
    have e : y = δ f • ((δ f)⁻¹ • y) := by rw [smul_smul, mul_inv_cancel₀ hne, one_smul]
    have hx : ‖(δ f)⁻¹ • y‖ ≤ 1 := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg (hδ0 f).le, inv_mul_le_iff₀ (hδ0 f)]
      linarith
    rw [e, ← vt f _ _ hne, norm_smul, Real.norm_of_nonneg (hδ0 f).le]
    have := hNle f (δ f) _ ⟨(hδ0 f).le, hδh f⟩ hx
    nlinarith [hδN f, hδ0 f]
  have recover : ∀ f (y : E), ‖y‖ < δ f → G (Psi o b f, u (f, y)) = ex o f.val y := by
    intro f
    have hu' : ContinuousOn (fun y => u (f, y)) (Metric.ball 0 (δ f)) :=
      (uCI 0).cont.comp (f := fun y : E => (f, y)) (by fun_prop)
        fun y hy => ⟨mem_univ _, hδB f y (by simpa using hy)⟩
    have := lift_unique hSF (θ := Psi o b f) (S := Metric.ball (0:E) (δ f))
      (g₁ := fun y => G (Psi o b f, u (f, y))) (g₂ := ex o f.val)
      (convex_ball _ _).isPreconnected
      (hGc.comp (f := fun y => (Psi o b f, u (f, y))) (continuousOn_const.prodMk hu')
        fun y hy => usmall f y (by simpa using hy))
      ((f.good o).1.mono fun y hy => hδB f y (by simpa using hy))
      (fun y hy => (hG _ _ (usmall f y (by simpa using hy))).1)
      (fun y hy => (hG _ _ (usmall f y (by simpa using hy))).2)
      (Metric.mem_ball_self (hδ0 f))
      (by change G (Psi o b f, u (f, 0)) = ex o f.val 0; rw [u0, hG0, hbp])
    exact fun y hy => this (by simpa using hy)
  have uinj : ∀ f (y z : E), ‖y‖ < δ f → ‖z‖ < δ f → u (f, y) = u (f, z) → y = z := by
    intro f y z hy hz he
    apply (f.good o).2.1 (hδB f y hy) (hδB f z hz)
    rw [← recover f y hy, ← recover f z hz, he]
  have udinj : ∀ f (y : E), ‖y‖ < δ f → Function.Injective (dd u (f, y)) := by
    intro f y hy
    set c := chartAt E (ex o f.val y) with hcd
    have hc : c ∈ atlas E M := chart_mem_atlas _ _
    have hs : ex o f.val y ∈ c.source := mem_chart_source _ _
    have a0 := (f.good o).2.2 y (hδB f y hy) c hc hs
    have hm : (Psi o b f, u (f, y)) ∈ ΩG ∩ G ⁻¹' c.source :=
      ⟨usmall f y hy, by rw [mem_preimage, recover f y hy]; exact hs⟩
    have a1 := (hinvf c hc).1.diff hm
    have a2 := uCI.diff (p := (f, y)) ⟨mem_univ _, hδB f y hy⟩
    have a3 := HasFDerivAt.comp (g := fun z => c (G (Psi o b f, z))) y a1 a2
    have a4 : (fun y => c (ex o f.val y)) =ᶠ[𝓝 y] fun y => c (G (Psi o b f, u (f, y))) := by
      have : ∀ᶠ z in 𝓝 y, ‖z‖ < δ f := continuous_norm.continuousAt.eventually_lt_const hy
      filter_upwards [this] with z hz
      rw [recover f z hz]
    have a5 := (a3.congr_of_eventuallyEq a4).fderiv
    have a6 := inv_inj a0.2
    rw [a5] at a6
    exact Function.Injective.of_comp a6
  -- first homotopy
  have hμ : ∀ y : I × EmbT B M, 0 < (1 - (y.1:ℝ)) + y.1 * δ y.2 ∧
      (1 - (y.1:ℝ)) + y.1 * δ y.2 ≤ 1 := by
    rintro ⟨t, f⟩
    have h1 := t.2.1; have h2 := t.2.2; have h3 := hδ0 f; have h4 := hδh f
    constructor <;> simp only <;> nlinarith
  let φ₁ : I × EmbT B M → EmbT B M := fun y =>
    ((y.2.good o).scale hB (hμ y).1 (hμ y).2).toEmb
  have hφ₁ : Continuous φ₁ := by
    have hw : CI (fun p : (I × EmbT B M) × E => ((1 - (p.1.1:ℝ)) + p.1.1 * δ p.1.2) • p.2)
        (univ ×ˢ (B : Set E)) :=
      CI.smul_param (l := fun y : I × EmbT B M => (1 - (y.1:ℝ)) + y.1 * δ y.2) (by fun_prop)
        (isOpen_univ.prod B.2) (fun k => CF.snd)
    refine continuous_toEmb hB (K := fun p : (I × EmbT B M) × E =>
      ex o p.1.2.val (((1 - (p.1.1:ℝ)) + p.1.1 * δ p.1.2) • p.2)) ?_ φ₁ fun y x => rfl
    refine hev.subst hO (q := fun y : I × EmbT B M => y.2) continuous_snd
      (isOpen_univ.prod B.2) hw ?_
    rintro ⟨y, x⟩ ⟨-, hx⟩
    exact hstar (y.2, x) ⟨mem_univ _, hx⟩ _ ⟨(hμ y).1.le, (hμ y).2⟩
  -- second homotopy
  have hs : ∀ y : I × EmbT B M, 0 ≤ (1 - (y.1:ℝ)) * δ y.2 ∧ (1 - (y.1:ℝ)) * δ y.2 ≤ δ y.2 := by
    rintro ⟨t, f⟩
    have h1 := t.2.1; have h2 := t.2.2; have h3 := hδ0 f
    constructor <;> simp only <;> nlinarith
  have good₂ : ∀ (f : EmbT B M) (s : ℝ), 0 ≤ s → s ≤ δ f →
      Good (B : Set E) (fun x => G (Psi o b f, δ f • v ((f, s), x))) := by
    intro f s hs0 hs1
    have hsI : s ∈ Icc (0:ℝ) (1/2) := ⟨hs0, hs1.trans (hδh f)⟩
    have hsx : ∀ x ∈ (B : Set E), ‖s • x‖ < δ f := by
      intro x hx
      have := (hBn x).1 hx
      rw [norm_smul, Real.norm_of_nonneg hs0]
      nlinarith [norm_nonneg x, hδ0 f]
    apply goodG (Psi o b f) (fun x => δ f • v ((f, s), x))
    · intro x hx y hy hxy
      have hxy : v ((f, s), x) = v ((f, s), y) := smul_right_injective E (hδ0 f).ne' hxy
      rcases eq_or_ne s 0 with rfl | hne
      · simpa [v0] using hxy
      · have := congrArg (fun z => s • z) hxy
        simp only [vt f s _ hne] at this
        exact smul_right_injective E hne (uinj f _ _ (hsx x hx) (hsx y hy) this)
    · intro x hx
      have hx1 := ((hBn x).1 hx).le
      have hm := hvm f s x hsI hx1
      refine ⟨(vCI.contDiffAt hΩvo hm).const_smul (δ f), ?_, ?_⟩
      · have hd : HasFDerivAt (fun x => δ f • v ((f, s), x)) (δ f • dd u (f, s • x)) x :=
          (vd _ hm).const_smul (δ f)
        rw [hd.fderiv]
        apply invertible_of_injective
        intro z w hzw
        exact udinj f _ (hsx x hx) (smul_right_injective E (hδ0 f).ne' hzw)
      · rw [norm_smul, Real.norm_of_nonneg (hδ0 f).le]
        have := hNle f s x hsI hx1
        have h2 := hδN f
        change _ < r f
        nlinarith [hδ0 f]
  let φ₂ : I × EmbT B M → EmbT B M := fun y => (good₂ y.2 _ (hs y).1 (hs y).2).toEmb
  have hφ₂ : Continuous φ₂ := by
    have hq : Continuous fun y : I × EmbT B M => (y.2, (1 - (y.1:ℝ)) * δ y.2) := by fun_prop
    have hmem : ∀ p ∈ (univ : Set (I × EmbT B M)) ×ˢ (B : Set E),
        ((p.1.2, (1 - (p.1.1:ℝ)) * δ p.1.2), p.2) ∈ Ωv := by
      rintro ⟨y, x⟩ ⟨-, hx⟩
      exact hvm _ _ _ ⟨(hs y).1, (hs y).2.trans (hδh _)⟩ ((hBn x).1 hx).le
    have hw : CI (fun p : (I × EmbT B M) × E =>
        δ p.1.2 • v ((p.1.2, (1 - (p.1.1:ℝ)) * δ p.1.2), p.2)) (univ ×ˢ (B : Set E)) :=
      CI.smul_param (l := fun y : I × EmbT B M => δ y.2) (by fun_prop) (isOpen_univ.prod B.2)
        fun k => (vCI k).reparam
          (q := fun y : I × EmbT B M => (y.2, (1 - (y.1:ℝ)) * δ y.2)) (hq.comp continuous_fst).continuousOn hmem
    refine continuous_toEmb hB (K := fun p : (I × EmbT B M) × E =>
      G (Psi o b p.1.2, δ p.1.2 • v ((p.1.2, (1 - (p.1.1:ℝ)) * δ p.1.2), p.2))) ?_ φ₂
      fun y x => rfl
    refine hGS.subst hΩGo (q := fun y : I × EmbT B M => Psi o b y.2) (hΨ.comp continuous_snd)
      (isOpen_univ.prod B.2) hw ?_
    rintro ⟨y, x⟩ ⟨-, hx⟩
    change ‖_‖ < r y.2
    rw [norm_smul, Real.norm_of_nonneg (hδ0 _).le]
    have := hNle y.2 _ x ⟨(hs y).1, (hs y).2.trans (hδh _)⟩ ((hBn x).1 hx).le
    have h2 := hδN y.2
    simp only at this h2 ⊢
    nlinarith [hδ0 y.2]
  -- third homotopy
  have hl : ∀ y : I × EmbT B M, 0 < (1 - (y.1:ℝ)) * δ y.2 + y.1 * r y.2 ∧
      (1 - (y.1:ℝ)) * δ y.2 + y.1 * r y.2 ≤ r y.2 := by
    rintro ⟨t, f⟩
    have h1 := t.2.1; have h2 := t.2.2; have h3 := hδ0 f; have h4 := hδr f
    constructor <;> simp only <;> nlinarith
  let φ₃ : I × EmbT B M → EmbT B M := fun y =>
    (goodGs (Psi o b y.2) _ (hl y).1 (hl y).2).toEmb
  have hsm : ∀ (θ : FMT E M n) (l : ℝ) (x : E), 0 < l → l ≤ R θ → x ∈ (B : Set E) →
      ‖l • x‖ < R θ := by
    intro θ l x h1 h2 hx
    have := (hBn x).1 hx
    rw [norm_smul, Real.norm_of_nonneg h1.le]
    nlinarith [norm_nonneg x]
  have hφ₃ : Continuous φ₃ := by
    have hw : CI (fun p : (I × EmbT B M) × E =>
        ((1 - (p.1.1:ℝ)) * δ p.1.2 + p.1.1 * r p.1.2) • p.2) (univ ×ˢ (B : Set E)) :=
      CI.smul_param (l := fun y : I × EmbT B M => (1 - (y.1:ℝ)) * δ y.2 + y.1 * r y.2)
        (by fun_prop) (isOpen_univ.prod B.2) (fun k => CF.snd)
    refine continuous_toEmb hB (K := fun p : (I × EmbT B M) × E =>
      G (Psi o b p.1.2, ((1 - (p.1.1:ℝ)) * δ p.1.2 + p.1.1 * r p.1.2) • p.2)) ?_ φ₃ fun y x => rfl
    refine hGS.subst hΩGo (q := fun y : I × EmbT B M => Psi o b y.2) (hΨ.comp continuous_snd)
      (isOpen_univ.prod B.2) hw ?_
    rintro ⟨y, x⟩ ⟨-, hx⟩
    exact hsm _ _ _ (hl y).1 (hl y).2 hx
  -- the homotopy inverse
  let sec : FMT E M n → EmbT B M := fun θ => (goodGs θ (R θ) (hR θ) le_rfl).toEmb
  have hsec : Continuous sec := by
    have hw : CI (fun p : FMT E M n × E => R p.1 • p.2) (univ ×ˢ (B : Set E)) :=
      CI.smul_param (l := fun y : FMT E M n => R y) R.continuous
        (isOpen_univ.prod B.2) (fun k => CF.snd)
    refine continuous_toEmb hB (K := fun p : FMT E M n × E => G (p.1, R p.1 • p.2)) ?_ sec
      fun y x => rfl
    refine hGS.subst hΩGo (q := fun y : FMT E M n => y) continuous_id
      (isOpen_univ.prod B.2) hw ?_
    rintro ⟨y, x⟩ ⟨-, hx⟩
    exact hsm _ _ _ (hR y) le_rfl hx
  let Ψ : C(EmbT B M, FMT E M n) := ⟨Psi o b, hΨ⟩
  let secC : C(FMT E M n, EmbT B M) := ⟨sec, hsec⟩
  let m₁ : C(EmbT B M, EmbT B M) := ⟨fun f => φ₁ (1, f), hφ₁.comp (by fun_prop)⟩
  let m₂ : C(EmbT B M, EmbT B M) := ⟨fun f => φ₂ (1, f), hφ₂.comp (by fun_prop)⟩
  have H1 : (ContinuousMap.id (EmbT B M)).Homotopic m₁ := ⟨{
    toFun := φ₁
    continuous_toFun := hφ₁
    map_zero_left := fun f => by
      apply Subtype.ext; funext x
      change ex o f.val ((1 - ((0:I):ℝ) + ((0:I):ℝ) * δ f) • (x:E)) = f.val x
      simp [ex_coe]
    map_one_left := fun f => rfl }⟩
  have H2 : m₁.Homotopic m₂ := ⟨{
    toFun := φ₂
    continuous_toFun := hφ₂
    map_zero_left := fun f => by
      apply Subtype.ext; funext x
      change G (Psi o b f, δ f • v ((f, (1 - ((0:I):ℝ)) * δ f), (x:E))) =
        ex o f.val ((1 - ((1:I):ℝ) + ((1:I):ℝ) * δ f) • (x:E))
      have hx := (hBn x).1 x.2
      simp only [Icc.coe_zero, Icc.coe_one, sub_zero, one_mul, sub_self, zero_add]
      rw [vt f _ _ (hδ0 f).ne']
      apply recover
      rw [norm_smul, Real.norm_of_nonneg (hδ0 f).le]
      nlinarith [hδ0 f]
    map_one_left := fun f => rfl }⟩
  have H3 : m₂.Homotopic (secC.comp Ψ) := ⟨{
    toFun := φ₃
    continuous_toFun := hφ₃
    map_zero_left := fun f => by
      apply Subtype.ext; funext x
      change G (Psi o b f, ((1 - ((0:I):ℝ)) * δ f + ((0:I):ℝ) * r f) • (x:E)) =
        G (Psi o b f, δ f • v ((f, (1 - ((1:I):ℝ)) * δ f), (x:E)))
      simp [v0]
    map_one_left := fun f => by
      apply Subtype.ext; funext x
      change G (Psi o b f, ((1 - ((1:I):ℝ)) * δ f + ((1:I):ℝ) * r f) • (x:E)) =
        G (Psi o b f, R (Psi o b f) • (x:E))
      simp [r] }⟩
  -- the other composite only rescales the frame
  have hκ : ∀ y : I × FMT E M n, 0 < (1 - (y.1:ℝ)) * R y.2 + y.1 := by
    rintro ⟨t, θ⟩
    have h1 := t.2.1; have h2 := t.2.2; have h3 := hR θ
    simp only
    rcases eq_or_lt_of_le h1 with h | h
    · rw [← h]; simpa using h3
    · nlinarith
  let φ₄ : I × FMT E M n → FMT E M n := fun y => sc y.2 _ (hκ y).ne'
  have hφ₄ : Continuous φ₄ := by
    apply FM_cont b
    · have h1 : Continuous fun y : I × FMT E M n => bp y.2 := bp_cont.comp continuous_snd
      exact h1
    · intro y₀
      set i := bp (φ₄ y₀)
      have hi : bp y₀.2 ∈ (chartAt E i).source := mem_chart_source E (bp y₀.2)
      have hop : IsOpen {y : I × FMT E M n | bp y.2 ∈ (chartAt E i).source} :=
        (chartAt E i).open_source.preimage (bp_cont.comp continuous_snd)
      have h1 : ContinuousAt (Am b i) y₀.2 := (Am_cont b i).continuousAt
        (((chartAt E i).open_source.preimage bp_cont).mem_nhds hi)
      have h2 : ContinuousAt (fun y : I × FMT E M n => Am b i y.2) y₀ :=
        ContinuousAt.comp (g := Am b i) h1 continuousAt_snd
      have h3 : Continuous fun y : I × FMT E M n => (1 - (y.1:ℝ)) * R y.2 + y.1 := by fun_prop
      refine (h3.continuousAt.smul h2).congr ?_
      filter_upwards [hop.mem_nhds hi] with y hy
      exact (Am_sc b hy _).symm
  have H4 : (Ψ.comp secC).Homotopic (ContinuousMap.id (FMT E M n)) := ⟨{
    toFun := φ₄
    continuous_toFun := hφ₄
    map_zero_left := fun θ => by
      change sc θ ((1 - ((0:I):ℝ)) * R θ + ((0:I):ℝ)) _ = Psi o b (sec θ)
      have hb : bp (Psi o b (sec θ)) = bp θ := by
        change G (θ, R θ • (o:E)) = _
        rw [ho, smul_zero, hG0]
      have hb' : bp (sc θ ((1 - ((0:I):ℝ)) * R θ + ((0:I):ℝ)) (hκ (0, θ)).ne') =
        bp (Psi o b (sec θ)) := hb.symm
      refine FM_ext b hb' ?_
      change Am b (bp θ) _ = Am b (bp θ) _
      set c := chartAt E (bp θ) with hcd
      have hc : c ∈ atlas E M := chart_mem_atlas _ _
      have hθs : bp θ ∈ c.source := mem_chart_source E _
      have hsecs : (sec θ).val o ∈ c.source := by
        change bp (Psi o b (sec θ)) ∈ _; rw [hb]; exact hθs
      rw [Am_sc b hθs, Am_Psi o b (sec θ) (goodGs θ (R θ) (hR θ) le_rfl) (fun x => rfl) hsecs, ho]
      have hm : (θ, (0:E)) ∈ ΩG ∩ G ⁻¹' c.source := by
        refine ⟨by simpa [hΩG] using hR θ, ?_⟩
        rw [mem_preimage, hG0]; exact hθs
      have a1 := (hinvf c hc).2 _ hm
      have a2 := Hd _ θ hθs
      simp only [hG0] at a1
      have a3 : dd (fun p => c (G p)) (θ, 0) = Am b (bp θ) θ := by
        ext w
        apply inv_inj (invertible_of_comp a2).1
        exact (congrArg (fun L : E →L[ℝ] E => L w) a1).trans
          (congrArg (fun L : E →L[ℝ] E => L w) a2).symm
      have hd : HasFDerivAt (fun y : E => R θ • y) (R θ • ContinuousLinearMap.id ℝ E) 0 :=
        (hasFDerivAt_id (0:E)).const_smul (R θ)
      have a4 : HasFDerivAt (fun y => c (G (θ, y))) (dd (fun p => c (G p)) (θ, 0)) (R θ • (0:E)) := by
        rw [smul_zero]; exact (hinvf c hc).1.diff hm
      have a5 := HasFDerivAt.comp (g := fun y => c (G (θ, y))) (0:E) a4 hd
      have a6 : fderiv ℝ (fun y => c (G (θ, R θ • y))) 0 = _ := a5.fderiv
      rw [a6, a3]
      ext w
      simp
    map_one_left := fun θ => by
      change sc θ ((1 - ((1:I):ℝ)) * R θ + ((1:I):ℝ)) _ = θ
      refine FM_ext b rfl ?_
      change Am b (bp θ) _ = Am b (bp θ) θ
      rw [Am_sc b (mem_chart_source E _)]
      simp }⟩
  exact ⟨⟨Ψ, secC, ((H1.trans H2).trans H3).symm, H4⟩, fun f => rfl⟩

end main
end OMA.Frames146209

theorem OMA.solution : type_of% @OMA.S_mo_146209_c2.main := by
  intro n M _ _ _ _ _ b
  obtain ⟨ψ, hψ⟩ := OMA.Frames146209.result (M := M) (B := OMA.S_mo_146209_c2.ball n) rfl
    (OMA.S_mo_146209_c2.origin n) rfl b
  exact ⟨ψ, fun f => congrArg Subtype.val (hψ f)⟩
