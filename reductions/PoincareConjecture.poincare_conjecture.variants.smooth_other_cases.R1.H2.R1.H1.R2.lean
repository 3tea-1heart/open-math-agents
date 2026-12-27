import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R1_H2_R1

-- Reduction PoincareConjecture.poincare_conjecture.variants.smooth_other_cases.R1.H2.R1.H1.R2 of step PoincareConjecture.poincare_conjecture.variants.smooth_other_cases.R1.H2.R1.H1
-- Credit: @MonMothma1ABY

namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R1_H2_R1_H1_R2

/-!
## Smooth filling from a two-chart twist

The informal result for this dimension range is due to Behrens, Hill,
Hopkins and Mahowald, *Detecting exotic spheres in low dimensions using
coker J*, Corollary 1.3, https://arxiv.org/abs/1708.06854. We separate
a geometric construction from the outstanding dimension-dependent input.

* H1 concerns the extension of a smooth germ on an ordinary round sphere.
* H2 asks for one boundary diffeomorphism which cannot be the restriction
  of a global Euclidean diffeomorphism. This is the clutching obstruction.
  In particular it suffices to obstruct extension across the unit disk.

Given the boundary map, we form its homogeneous cone, prove continuity
at zero, and prove smoothness in both directions away from zero.
We postcompose one stereographic chart with this cone and use a second
ordinary chart omitting the cone point. The resulting two charts define
a smooth atlas on a homeomorphic copy of the sphere.

A diffeomorphism to the usual sphere would be standard-smooth near the
pole omitted from the twisted chart. Using H1 there, we normalize it to
agree with the reference identification on a neighborhood of the pole.
The complementary chart then produces a global Euclidean diffeomorphism
agreeing with the cone outside a bounded set. Rescaling gives a smooth
extension of the prescribed boundary map, contrary to H2.

The argument uses compactness in place of estimates on the derivative
at infinity. It does not assume that the reference identification is
differentiable at the cone point. Both extension problems remain as inputs.

The pointwise sphere calculation uses the method of Mathlib's
ContMDiff.codRestrict_sphere in Mathlib/Geometry/Manifold/Instances/Sphere.lean
(Heather Macbeth, 2021, Apache 2.0).
-/
open scoped Manifold ContDiff EuclideanGeometry ContinuousMap
open Set Filter Topology OpenPartialHomeomorph

variable {n : ℕ}

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

lemma goodAt [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [IsManifold (𝓡 n) ∞ X]
    {a : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n))} (ha : a ∈ atlas (EuclideanSpace ℝ (Fin n)) X)
    {x : X} (hx : x ∈ a.source) :
    ContMDiffAt (𝓡 n) (𝓡 n) ∞ a x :=
  (contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas ha)).contMDiffAt
    (a.open_source.mem_nhds hx)

lemma goodInv [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [IsManifold (𝓡 n) ∞ X]
    {a : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n))} (ha : a ∈ atlas (EuclideanSpace ℝ (Fin n)) X)
    {y : (EuclideanSpace ℝ (Fin n))} (hy : y ∈ a.target) :
    ContMDiffAt (𝓡 n) (𝓡 n) ∞ a.symm y :=
  (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas ha)).contMDiffAt
    (a.open_target.mem_nhds hy)

lemma twoChart (a b : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n)))
    (cover : ∀ x, x ∈ a.source ∨ x ∈ b.source)
    (hab : ∀ x ∈ (a.symm.trans b).source,
      ContMDiffAt (𝓡 n) (𝓡 n) ∞ (b ∘ a.symm) x)
    (hba : ∀ x ∈ (b.symm.trans a).source,
      ContMDiffAt (𝓡 n) (𝓡 n) ∞ (a ∘ b.symm) x) :
    ∃ _c : ChartedSpace (EuclideanSpace ℝ (Fin n)) X, IsManifold (𝓡 n) ∞ X ∧ a ∈ atlas (EuclideanSpace ℝ (Fin n)) X ∧ b ∈ atlas (EuclideanSpace ℝ (Fin n)) X := by
  classical
  let c : ChartedSpace (EuclideanSpace ℝ (Fin n)) X :=
    { atlas := {a,b}
      chartAt x := if x ∈ a.source then a else b
      mem_chart_source x := by split; assumption; exact (cover x).resolve_left (by assumption)
      chart_mem_atlas x := by split <;> simp }
  have ha : a ∈ atlas (EuclideanSpace ℝ (Fin n)) X := by change a ∈ ({a,b} : Set _); simp
  have hb : b ∈ atlas (EuclideanSpace ℝ (Fin n)) X := by change b ∈ ({a,b} : Set _); simp
  refine ⟨c, ?_, ha, hb⟩
  have ht : a.symm.trans b ∈ contDiffGroupoid ∞ (𝓡 n) := by
    constructor
    · intro x hx
      exact (contMDiffAt_iff_contDiffAt.mp (hab x hx.1)).contDiffWithinAt
    · intro x hx
      exact (contMDiffAt_iff_contDiffAt.mp (hba x hx.1)).contDiffWithinAt
  refine { compatible := ?_ }
  intro e f he hf
  change e ∈ ({a,b} : Set _) at he
  change f ∈ ({a,b} : Set _) at hf
  simp only [mem_insert_iff,mem_singleton_iff] at he hf
  rcases he with rfl | rfl <;> rcases hf with rfl | rfl
  · exact symm_trans_mem_contDiffGroupoid _
  · exact ht
  · exact (contDiffGroupoid ∞ (𝓡 n)).symm ht
  · exact symm_trans_mem_contDiffGroupoid _

lemma twistAtlas [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y] [IsManifold (𝓡 n) ∞ Y]
    (e : X ≃ₜ Y) (s t : OpenPartialHomeomorph Y (EuclideanSpace ℝ (Fin n))) (p : Y)
    (hs : s ∈ atlas (EuclideanSpace ℝ (Fin n)) Y) (ht : t ∈ atlas (EuclideanSpace ℝ (Fin n)) Y)
    (hsp : s.source = {p}ᶜ) (hst : s.target = univ)
    (hts : t.source = {s.symm 0}ᶜ)
    (T : (EuclideanSpace ℝ (Fin n)) ≃ₜ (EuclideanSpace ℝ (Fin n))) (hT : T 0 = 0)
    (hd : ∀ x ≠ 0, ContDiffAt ℝ ∞ T x) (hi : ∀ x ≠ 0, ContDiffAt ℝ ∞ T.symm x) :
    ∃ _c : ChartedSpace (EuclideanSpace ℝ (Fin n)) X, IsManifold (𝓡 n) ∞ X ∧
      ((e.transOpenPartialHomeomorph s).transHomeomorph T) ∈ atlas (EuclideanSpace ℝ (Fin n)) X ∧
      e.transOpenPartialHomeomorph t ∈ atlas (EuclideanSpace ℝ (Fin n)) X := by
  let a := (e.transOpenPartialHomeomorph s).transHomeomorph T
  let b := e.transOpenPartialHomeomorph t
  have h0 : s.symm 0 ∈ s.source := s.map_target (by rw [hst]; trivial)
  have hpt : p ∈ t.source := by
    rw [hts]
    rw [hsp] at h0
    exact Ne.symm h0
  apply twoChart a b
  · intro x
    change e x ∈ s.source ∨ e x ∈ t.source
    rw [hsp]
    by_cases h : e x = p
    · exact Or.inr (h.symm ▸ hpt)
    · exact Or.inl h
  · intro x hx
    have hmem : s.symm (T.symm x) ∈ t.source := by
      have h := hx.2
      change e (e.symm (s.symm (T.symm x))) ∈ t.source at h
      rwa [e.apply_symm_apply] at h
    have hx0 : x ≠ 0 := by
      intro hz
      rw [hts] at hmem
      rw [hz, show T.symm 0 = 0 from T.symm_apply_eq.mpr hT.symm] at hmem
      exact hmem rfl
    have hc := ((goodAt ht hmem).comp (T.symm x)
      (goodInv hs (by rw [hst];trivial))).comp x (contMDiffAt_iff_contDiffAt.mpr (hi x hx0))
    have heq : (b ∘ a.symm) = (t ∘ s.symm) ∘ T.symm := by
      funext z
      change t (e (e.symm (s.symm (T.symm z)))) = t (s.symm (T.symm z))
      rw [e.apply_symm_apply]
    rw [heq]
    exact hc
  · intro x hx
    have hmem : t.symm x ∈ s.source := by
      have h := hx.2
      change e (e.symm (t.symm x)) ∈ s.source at h
      rwa [e.apply_symm_apply] at h
    have hx0 : s (t.symm x) ≠ 0 := by
      intro hz
      have hm := t.map_target (show x ∈ t.target from hx.1)
      rw [hts] at hm
      apply hm
      rw [← hz, s.left_inv hmem]; rfl
    have hc := (contMDiffAt_iff_contDiffAt.mpr (hd _ hx0)).comp x
      ((goodAt hs hmem).comp x (goodInv ht hx.1))
    have heq : (a ∘ b.symm) = T ∘ (s ∘ t.symm) := by
      funext z
      change T (s (e (e.symm (t.symm z)))) = T (s (t.symm z))
      rw [e.apply_symm_apply]
    rw [heq]
    exact hc

lemma unchangedAt [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [IsManifold (𝓡 n) ∞ X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y] [IsManifold (𝓡 n) ∞ Y]
    (e : X ≃ₜ Y) (t : OpenPartialHomeomorph Y (EuclideanSpace ℝ (Fin n)))
    (ht : t ∈ atlas (EuclideanSpace ℝ (Fin n)) Y) (hb : e.transOpenPartialHomeomorph t ∈ atlas (EuclideanSpace ℝ (Fin n)) X)
    (p : Y) (hp : p ∈ t.source) :
    ContMDiffAt (𝓡 n) (𝓡 n) ∞ e.symm p ∧
      ContMDiffAt (𝓡 n) (𝓡 n) ∞ e (e.symm p) := by
  let b := e.transOpenPartialHomeomorph t
  have hb' : e.symm p ∈ b.source := by
    change e (e.symm p) ∈ t.source
    rwa [e.apply_symm_apply]
  constructor
  · have hf := (goodInv hb (show t p ∈ b.target from t.map_source hp)).comp p (goodAt ht hp)
    apply hf.congr_of_eventuallyEq
    filter_upwards [t.open_source.mem_nhds hp] with x hx
    change e.symm x = e.symm (t.symm (t x))
    rw [t.left_inv hx]
  · have hf := (goodInv ht (show b (e.symm p) ∈ t.target from b.map_source hb')).comp
      (e.symm p) (goodAt hb hb')
    apply hf.congr_of_eventuallyEq
    filter_upwards [b.open_source.mem_nhds hb'] with x hx
    exact (t.left_inv hx).symm

lemma conjugate [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [IsManifold (𝓡 n) ∞ X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y] [IsManifold (𝓡 n) ∞ Y]
    {s : OpenPartialHomeomorph Y (EuclideanSpace ℝ (Fin n))} {a : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n))}
    (hs : s ∈ atlas (EuclideanSpace ℝ (Fin n)) Y) (ha : a ∈ atlas (EuclideanSpace ℝ (Fin n)) X)
    (hst : s.target = univ) (hat : a.target = univ)
    (f : Y ≃ₘ⟮𝓡 n, 𝓡 n⟯ X)
    (hf : ∀ y, f y ∈ a.source ↔ y ∈ s.source) :
    ∃ F : (EuclideanSpace ℝ (Fin n)) ≃ₘ⟮𝓡 n, 𝓡 n⟯ (EuclideanSpace ℝ (Fin n)), ∀ z, F z = a (f (s.symm z)) := by
  have st (z : (EuclideanSpace ℝ (Fin n))) : z ∈ s.target := by rw [hst];trivial
  have at' (z : (EuclideanSpace ℝ (Fin n))) : z ∈ a.target := by rw [hat];trivial
  have h₁ (z : (EuclideanSpace ℝ (Fin n))) := (hf _).mpr (s.map_target (st z))
  have h₂ (z : (EuclideanSpace ℝ (Fin n))) : f.symm (a.symm z) ∈ s.source := by
    rw [← hf, f.apply_symm_apply]
    exact a.map_target (at' z)
  let d : (EuclideanSpace ℝ (Fin n)) ≃ (EuclideanSpace ℝ (Fin n)) :=
    { toFun := fun z => a (f (s.symm z))
      invFun := fun z => s (f.symm (a.symm z))
      left_inv := by
        intro z
        dsimp only
        rw [a.left_inv (h₁ z), f.symm_apply_apply,s.right_inv (st z)]
      right_inv := by
        intro z
        dsimp only
        rw [s.left_inv (h₂ z), f.apply_symm_apply,a.right_inv (at' z)] }
  refine ⟨⟨d,?_,?_⟩, fun _ => rfl⟩
  · intro z
    have he := (goodAt ha (h₁ z)).comp z
      ((f.contMDiff _).comp z (goodInv hs (st z)))
    exact he
  · intro z
    have he := (goodAt hs (h₂ z)).comp z
      ((f.symm.contMDiff _).comp z (goodInv ha (at' z)))
    exact he

/-- Agreement near the omitted pole is exact agreement off a bounded set
in coordinates. Compactness suffices, with no asymptotic calculation. -/
lemma outside [CompactSpace Y] (p : Y) (s : OpenPartialHomeomorph Y (EuclideanSpace ℝ (Fin n)))
    (hsp : s.source = {p}ᶜ) (hst : s.target = univ)
    (P : Y → Prop) (h : ∀ᶠ y in 𝓝 p, P y) :
    ∃ R : ℝ, ∀ z : (EuclideanSpace ℝ (Fin n)), R < ‖z‖ → P (s.symm z) := by
  obtain ⟨u, hu, ho, hp⟩ := mem_nhds_iff.mp h
  have hc : uᶜ ⊆ s.source := by
    intro y hy
    rw [hsp]
    exact fun (h : y = p) => hy (h.symm ▸ hp)
  have hk := ho.isClosed_compl.isCompact.image_of_continuousOn (s.continuousOn.mono hc)
  obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hk.isBounded
  refine ⟨R, fun z hz => hu ?_⟩
  by_contra hm
  have hmem : z ∈ s '' uᶜ := ⟨s.symm z, hm, s.right_inv (by rw [hst];trivial)⟩
  have hle := Metric.mem_closedBall.mp (hR hmem)
  rw [dist_zero_right] at hle
  exact hz.not_ge hle

lemma straighten [ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [IsManifold (𝓡 n) ∞ X]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y] [IsManifold (𝓡 n) ∞ Y]
    (e : X ≃ₜ Y) (t : OpenPartialHomeomorph Y (EuclideanSpace ℝ (Fin n))) (p : Y)
    (ht : t ∈ atlas (EuclideanSpace ℝ (Fin n)) Y) (hb : e.transOpenPartialHomeomorph t ∈ atlas (EuclideanSpace ℝ (Fin n)) X)
    (hp : p ∈ t.source)
    (extn : ∀ g : Y ≃ₜ Y,
      (∀ᶠ y in 𝓝 p, ContMDiffAt (𝓡 n) (𝓡 n) ∞ g y ∧
        ContMDiffAt (𝓡 n) (𝓡 n) ∞ g.symm (g y)) →
      ∃ d : Y ≃ₘ⟮𝓡 n, 𝓡 n⟯ Y, ⇑d =ᶠ[𝓝 p] ⇑g)
    (D : X ≃ₘ⟮𝓡 n, 𝓡 n⟯ Y) :
    ∃ F : Y ≃ₘ⟮𝓡 n, 𝓡 n⟯ X, ⇑F =ᶠ[𝓝 p] ⇑e.symm := by
  let g := e.symm.trans D.toHomeomorph
  have hg : ∀ᶠ y in 𝓝 p, ContMDiffAt (𝓡 n) (𝓡 n) ∞ g y ∧
      ContMDiffAt (𝓡 n) (𝓡 n) ∞ g.symm (g y) := by
    filter_upwards [t.open_source.mem_nhds hp] with y hy
    have h := unchangedAt e t ht hb y hy
    constructor
    · exact (D.contMDiff _).comp y h.1
    · have hs : ContMDiffAt (𝓡 n) (𝓡 n) ∞ e (D.symm (D (e.symm y))) := by
        rw [D.symm_apply_apply]; exact h.2
      exact hs.comp (D (e.symm y)) (D.symm.contMDiff _)
  obtain ⟨d, hd⟩ := extn g hg
  refine ⟨d.trans D.symm, ?_⟩
  filter_upwards [hd] with y hy
  change D.symm (d y) = e.symm y
  change d y = D (e.symm y) at hy
  rw [hy,D.symm_apply_apply]

section Cone

/-- Smoothness into the unit sphere may be checked in ambient coordinates.
This is the pointwise version of Mathlib's ContMDiff.codRestrict_sphere. -/
lemma intoSphere {f : (EuclideanSpace ℝ (Fin (n+1))) → (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1)} {x : (EuclideanSpace ℝ (Fin (n+1)))}
    (hf : ContDiffAt ℝ ∞ (fun y => (f y : (EuclideanSpace ℝ (Fin (n+1))))) x) :
    ContMDiffAt (𝓡 (n+1)) (𝓡 n) ∞ f x := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n+1))
  rw [contMDiffAt_iff_target]
  refine ⟨hf.continuousAt.codRestrict (fun y => (f y).property), ?_⟩
  let v := f x

  let U := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) n
    (ne_zero_of_mem_unit_sphere (-v))).repr
  have hv : innerSL ℝ (-v : (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1)).val v.val ≠ 1 := by
    intro h
    apply ne_neg_of_mem_unit_sphere ℝ v
    have : -v = v := (sphere_ext_iff (-v) v).mpr h
    exact this.symm
  have ho : IsOpen {y : (EuclideanSpace ℝ (Fin (n+1))) | innerSL ℝ (-v : (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1)).val y ≠ 1} :=
    isOpen_ne_fun (innerSL ℝ (-v : (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1)).val).continuous continuous_const
  have ht : ContDiffAt ℝ ∞ (stereoToFun (-v : (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1)).val) v.val :=
    contDiffOn_stereoToFun.contDiffAt (ho.mem_nhds hv)
  have hh := U.contDiff.contDiffAt.comp x (ht.comp x hf)
  apply contMDiffAt_iff_contDiffAt.mpr
  exact hh

lemma unitNorm {x : (EuclideanSpace ℝ (Fin (n+1)))} (hx : x ≠ 0) : ‖x‖⁻¹ • x ∈ Metric.sphere (0:(EuclideanSpace ℝ (Fin (n+1)))) 1 := by
  rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,
    abs_inv,abs_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

lemma normalization (v : (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1)) :
    ∃ u : (EuclideanSpace ℝ (Fin (n+1))) → (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1), (∀ x ≠ 0, (u x : (EuclideanSpace ℝ (Fin (n+1)))) = ‖x‖⁻¹ • x) ∧
      ∀ x ≠ 0, ContMDiffAt (𝓡 (n+1)) (𝓡 n) ∞ u x := by
  classical
  let u (x : (EuclideanSpace ℝ (Fin (n+1)))) : (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1) := if h : x ≠ 0 then ⟨_,unitNorm h⟩ else v
  have he : ∀ x ≠ 0, (u x : (EuclideanSpace ℝ (Fin (n+1)))) = ‖x‖⁻¹ • x := by
    intro x hx
    simp [u,hx]
  refine ⟨u,he,fun x hx => intoSphere ?_⟩
  have ht : ContDiffAt ℝ ∞ (fun y : (EuclideanSpace ℝ (Fin (n+1))) => ‖y‖) x := contDiffAt_id.norm ℝ hx
  have hb := (ht.inv (norm_ne_zero_iff.mpr hx)).smul
    (contDiffAt_id : ContDiffAt ℝ ∞ (id : (EuclideanSpace ℝ (Fin (n+1))) → (EuclideanSpace ℝ (Fin (n+1)))) x)
  apply hb.congr_of_eventuallyEq
  filter_upwards [isOpen_ne.mem_nhds hx] with z hz using he z hz

lemma coneMap (v : (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1)) (τ : (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1) ≃ₘ⟮𝓡 n,𝓡 n⟯ (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1)) :
    ∃ T : (EuclideanSpace ℝ (Fin (n+1))) ≃ₜ (EuclideanSpace ℝ (Fin (n+1))), T 0 = 0 ∧ (∀ x ≠ 0, ContDiffAt ℝ ∞ T x) ∧
      (∀ x ≠ 0, ContDiffAt ℝ ∞ T.symm x) ∧
      ∀ (r : ℝ), 0 < r → ∀ z : (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1), T (r • (z : (EuclideanSpace ℝ (Fin (n+1))))) = r • (τ z : (EuclideanSpace ℝ (Fin (n+1)))) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n+1))
  obtain ⟨u,hu,hdu⟩ := normalization v
  let C (f : (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1) ≃ₘ⟮𝓡 n,𝓡 n⟯ (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1)) (x : (EuclideanSpace ℝ (Fin (n+1)))) := ‖x‖ • (f (u x) : (EuclideanSpace ℝ (Fin (n+1))))
  have c0 (f) : C f 0 = 0 := by simp [C]
  have hc (f) (x : (EuclideanSpace ℝ (Fin (n+1)))) : ‖C f x‖ = ‖x‖ := by
    simp [C,norm_smul,norm_eq_of_mem_sphere]
  have hi (f : (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1) ≃ₘ⟮𝓡 n,𝓡 n⟯ (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1)) : Function.LeftInverse (C f.symm) (C f) := by
    intro x
    by_cases hx : x = 0
    · rw [hx,c0,c0]
    have hne : C f x ≠ 0 := norm_ne_zero_iff.mp (by rw [hc];exact norm_ne_zero_iff.mpr hx)
    have hz : u (C f x) = f (u x) := by
      apply Subtype.ext
      rw [hu _ hne,hc]
      exact inv_smul_smul₀ (norm_ne_zero_iff.mpr hx) _
    change ‖C f x‖ • (f.symm (u (C f x)) : (EuclideanSpace ℝ (Fin (n+1)))) = _
    rw [hc,hz,f.symm_apply_apply,hu x hx,smul_inv_smul₀ (norm_ne_zero_iff.mpr hx)]
  have hd (f : (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1) ≃ₘ⟮𝓡 n,𝓡 n⟯ (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1)) (x : (EuclideanSpace ℝ (Fin (n+1)))) (hx : x ≠ 0) :
      ContDiffAt ℝ ∞ (C f) x := by
    have he : ContMDiffAt (𝓡 (n+1)) (𝓡 (n+1)) ∞
        (fun y => (f (u y) : (EuclideanSpace ℝ (Fin (n+1))))) x :=
      (contMDiff_coe_sphere (n := n) (f (u x))).comp x
        ((f.contMDiff (u x)).comp x (hdu x hx))
    exact (contDiffAt_id.norm ℝ hx).smul (contMDiffAt_iff_contDiffAt.mp he)
  have ht (f) : Continuous (C f) := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x = 0
    · subst x
      rw [ContinuousAt,c0]
      exact squeeze_zero_norm (fun z => (hc f z).le)
        (by simpa using (continuous_norm.continuousAt (x := (0:(EuclideanSpace ℝ (Fin (n+1)))))).tendsto)
    exact (hd f x hx).continuousAt
  let T : (EuclideanSpace ℝ (Fin (n+1))) ≃ₜ (EuclideanSpace ℝ (Fin (n+1))) := ⟨⟨C τ, C τ.symm,hi τ, hi τ.symm⟩,ht τ,ht τ.symm⟩
  refine ⟨T,c0 τ,hd τ,hd τ.symm,?_⟩
  intro r hr z
  have he : ‖r • (z:(EuclideanSpace ℝ (Fin (n+1))))‖ = r := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr,norm_eq_of_mem_sphere,mul_one]
  have hx : r • (z:(EuclideanSpace ℝ (Fin (n+1)))) ≠ 0 := norm_ne_zero_iff.mp (he.trans_ne hr.ne')
  have hz : u (r • (z:(EuclideanSpace ℝ (Fin (n+1))))) = z := by
    apply Subtype.ext
    rw [hu _ hx, he,inv_smul_smul₀ hr.ne']
  change ‖r • (z:(EuclideanSpace ℝ (Fin (n+1))))‖ • (τ (u (r • (z:(EuclideanSpace ℝ (Fin (n+1)))))) : (EuclideanSpace ℝ (Fin (n+1)))) = _
  rw [he,hz]

lemma rescale (τ : (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1) ≃ₘ⟮𝓡 n,𝓡 n⟯ (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1))
    (T : (EuclideanSpace ℝ (Fin (n+1))) → (EuclideanSpace ℝ (Fin (n+1)))) (ht : ∀ (r : ℝ), 0 < r → ∀ z : (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1), T (r • (z:(EuclideanSpace ℝ (Fin (n+1))))) = r • (τ z : (EuclideanSpace ℝ (Fin (n+1)))))
    (D : (EuclideanSpace ℝ (Fin (n+1))) ≃ₘ⟮𝓡 (n+1),𝓡 (n+1)⟯ (EuclideanSpace ℝ (Fin (n+1))))
    (hD : ∃ R : ℝ, ∀ x : (EuclideanSpace ℝ (Fin (n+1))), R < ‖x‖ → D x = T x) :
    ∃ F : (EuclideanSpace ℝ (Fin (n+1))) ≃ₘ⟮𝓡 (n+1),𝓡 (n+1)⟯ (EuclideanSpace ℝ (Fin (n+1))), ∀ z : (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1), F z = (τ z : (EuclideanSpace ℝ (Fin (n+1)))) := by
  obtain ⟨R,hR⟩ := hD
  let r := max R 0 + 1
  have hr : 0 < r := by dsimp [r]; linarith [le_max_right R 0]
  have hr' : R < r := by dsimp [r];linarith [le_max_left R 0]
  let s : (EuclideanSpace ℝ (Fin (n+1))) ≃ₘ⟮𝓡 (n+1),𝓡 (n+1)⟯ (EuclideanSpace ℝ (Fin (n+1))) :=
    ⟨⟨fun x => r • x, fun x => r⁻¹ • x, fun x => inv_smul_smul₀ hr.ne' x,
      fun x => smul_inv_smul₀ hr.ne' x⟩,
      contMDiff_iff_contDiff.mpr (contDiff_const.smul contDiff_id),
      contMDiff_iff_contDiff.mpr (contDiff_const.smul contDiff_id)⟩
  refine ⟨(s.trans D).trans s.symm,?_⟩
  intro z
  have hz : R < ‖r • (z:(EuclideanSpace ℝ (Fin (n+1))))‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr,norm_eq_of_mem_sphere,mul_one]
    exact hr'
  change r⁻¹ • D (r • (z:(EuclideanSpace ℝ (Fin (n+1))))) = _
  rw [hR _ hz,ht r hr,inv_smul_smul₀ hr.ne']

end Cone

lemma smoothing [CompactSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin n)) Y] [IsManifold (𝓡 n) ∞ Y]
    (e : X ≃ₜ Y) (s t : OpenPartialHomeomorph Y (EuclideanSpace ℝ (Fin n))) (p : Y)
    (hs : s ∈ atlas (EuclideanSpace ℝ (Fin n)) Y) (ht : t ∈ atlas (EuclideanSpace ℝ (Fin n)) Y)
    (hsp : s.source = {p}ᶜ) (hst : s.target = univ)
    (hts : t.source = {s.symm 0}ᶜ)
    (T : (EuclideanSpace ℝ (Fin n)) ≃ₜ (EuclideanSpace ℝ (Fin n))) (hT : T 0 = 0)
    (hd : ∀ x ≠ 0, ContDiffAt ℝ ∞ T x) (hi : ∀ x ≠ 0, ContDiffAt ℝ ∞ T.symm x)
    (extn : ∀ g : Y ≃ₜ Y,
      (∀ᶠ y in 𝓝 p, ContMDiffAt (𝓡 n) (𝓡 n) ∞ g y ∧
        ContMDiffAt (𝓡 n) (𝓡 n) ∞ g.symm (g y)) →
      ∃ d : Y ≃ₘ⟮𝓡 n, 𝓡 n⟯ Y, ⇑d =ᶠ[𝓝 p] ⇑g)
    (unique : ∀ [_c : ChartedSpace (EuclideanSpace ℝ (Fin n)) X] [_m : IsManifold (𝓡 n) ∞ X],
      Nonempty (X ≃ₘ⟮𝓡 n, 𝓡 n⟯ Y)) :
    ∃ D : (EuclideanSpace ℝ (Fin n)) ≃ₘ⟮𝓡 n, 𝓡 n⟯ (EuclideanSpace ℝ (Fin n)), ∃ R : ℝ, ∀ z : (EuclideanSpace ℝ (Fin n)), R < ‖z‖ → D z = T z := by
  obtain ⟨c,hm,ha,hb⟩ := twistAtlas e s t p hs ht hsp hst hts T hT hd hi
  let a := (e.transOpenPartialHomeomorph s).transHomeomorph T
  have hat : a.target = univ := by
    ext y
    change T.symm y ∈ s.target ↔ y ∈ univ
    rw [hst]
    simp
  have hpt : p ∈ t.source := by
    have h0 : s.symm 0 ∈ s.source := s.map_target (by rw [hst];trivial)
    rw [hts]
    rw [hsp] at h0
    exact Ne.symm h0
  obtain ⟨D⟩ := unique
  obtain ⟨F,hF⟩ := straighten e t p ht hb hpt extn D
  have hf : ∀ y, F y ∈ a.source ↔ y ∈ s.source := by
    intro y
    change e (F y) ∈ s.source ↔ _
    rw [hsp]
    change e (F y) ≠ p ↔ y ≠ p
    have hfp : e (F p) = p := (congrArg e hF.eq_of_nhds).trans (e.apply_symm_apply _)
    apply not_congr
    exact ⟨fun h => F.injective (e.injective (h.trans hfp.symm)), fun h => h ▸ hfp⟩
  obtain ⟨Z,hZ⟩ := conjugate hs ha hst hat F hf
  obtain ⟨R,hR⟩ := outside p s hsp hst (fun y => F y = e.symm y) hF
  refine ⟨Z,R,fun z hz => ?_⟩
  rw [hZ]
  change T (s (e (F (s.symm z)))) = T z
  rw [hR z hz,e.apply_symm_apply,s.right_inv (by rw [hst];trivial)]

/-- Extension of a smooth local change of coordinates near just one point
of the *standard* sphere. Only a germ is prescribed. -/
def H1 : Prop :=
  ∀ n : ℕ,
    let Y := Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
    ∀ (p : Y) (f : Y ≃ₜ Y),
      (∀ᶠ y in 𝓝 p, ContMDiffAt (𝓡 n) (𝓡 n) ∞ f y ∧
        ContMDiffAt (𝓡 n) (𝓡 n) ∞ f.symm (f y)) →
      ∃ d : Y ≃ₘ⟮𝓡 n, 𝓡 n⟯ Y, ⇑d =ᶠ[𝓝 p] ⇑f

/-- The dimension-dependent clutching obstruction, stated entirely in
one Euclidean space and its unit sphere. No manifold classification,
homotopy equivalence, or smooth structure on a glued space is requested. -/
def H2 : Prop :=
  ∀ k : ℕ, 4 < k+1 → k+1 < 140 → (k+1) % 2 = 0 →
    k+1 ≠ 6 → k+1 ≠ 12 → k+1 ≠ 56 →
    let E := EuclideanSpace ℝ (Fin (k+1))
    let Z := Metric.sphere (0:E) 1
    ∃ τ : Z ≃ₘ⟮𝓡 k, 𝓡 k⟯ Z,
      ¬ ∃ F : E ≃ₘ⟮𝓡 (k+1), 𝓡 (k+1)⟯ E, ∀ z : Z, F z = (τ z : E)


lemma fillSphere (hext : H1) (h : PoincareConjecture.SmoothConjectureFor.{0} n)
    (T : (EuclideanSpace ℝ (Fin n)) ≃ₜ (EuclideanSpace ℝ (Fin n))) (h0 : T 0 = 0) (hd : ∀ x ≠ 0, ContDiffAt ℝ ∞ T x)
    (hi : ∀ x ≠ 0, ContDiffAt ℝ ∞ T.symm x) :
    ∃ D : (EuclideanSpace ℝ (Fin n)) ≃ₘ⟮𝓡 n, 𝓡 n⟯ (EuclideanSpace ℝ (Fin n)), ∃ R : ℝ, ∀ z : (EuclideanSpace ℝ (Fin n)), R < ‖z‖ → D z = T z := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n+1))
  let p : (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1) := ⟨EuclideanSpace.single 0 1, by simp⟩
  let s := stereographic' n p
  let t := stereographic' n (s.symm 0)
  have hs : s ∈ atlas (EuclideanSpace ℝ (Fin n)) (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1) := ⟨p,rfl⟩
  have ht : t ∈ atlas (EuclideanSpace ℝ (Fin n)) (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1) := ⟨s.symm 0,rfl⟩
  let e : ULift.{0} (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1) ≃ₜ (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1) := Homeomorph.ulift
  refine smoothing e s t p hs ht (stereographic'_source p) (stereographic'_target p)
    (stereographic'_source _) T h0 hd hi (hext n p) ?_
  intro c hm
  exact h (ULift.{0} (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n+1))) 1)) e.toHomotopyEquiv

theorem main : H1 → H2 → OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R1_H2_R1.H1 := by
  intro hext htw n hn4 hn140 he h6 h12 h56 h
  cases n with
  | zero => omega
  | succ k =>
    obtain ⟨τ, hτ⟩ := htw k hn4 hn140 he h6 h12 h56
    let v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k+1))) 1 :=
      ⟨EuclideanSpace.single 0 1, by simp⟩
    obtain ⟨T,h0,hd,hi,hc⟩ := coneMap v τ
    obtain ⟨D,hD⟩ := fillSphere hext h T h0 hd hi
    exact hτ (rescale τ T hc D hD)



end OMA.R_PoincareConjecture_poincare_conjecture_variants_smooth_other_cases_R1_H2_R1_H1_R2
