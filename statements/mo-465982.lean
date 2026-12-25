import Mathlib

/-!
# How is the $k$-times iterated frame bundle $FF\cdots FM$ associated to the higher order frame bundle $F^k M$?

Source: https://mathoverflow.net/questions/465982
Credit: @SirMacke

The question asks for the fibre `S` and the action of the jet group `G^k` such that
`F ⋯ F M ≅ F^k M ×_{G^k} S` as bundles over `M`. The statement gives an explicit answer.

* `Frame E N` is the bundle of tangent frames of a manifold `N` modelled on `E`: a point `x` and a
  linear isomorphism `E ≃ T_x N`. It is again a manifold, modelled on `E × End(E)`, with the charts
  `(x, e) ↦ (c x, dc_x ∘ e)` for `c` in the atlas of `N`. `Mfd.iter M k` is `F ⋯ F M` (`k` times),
  modelled on `E_k`, where `E_0 = E = ℝ^n` and `E_{k+1} = E_k × End(E_k)`. (A frame of an
  `N`-dimensional tangent space is indexed by `E_k` instead of `ℝ^N`, `N = dim E_k`.)
* `JetFrame k M` is `F^k M`, the `k`-jets at `0` of local diffeomorphisms `φ : ℝ^n → M`, and
  `JetGroup E k` is `G^k`, the `k`-jets at `0` of local diffeomorphisms of `ℝ^n` fixing `0`.
* The fibre is `S_k = GL(E_0) × GL(E_1) × ⋯ × GL(E_{k-1})`, an open subset of a vector space. It is
  identified with the fibre of `F ⋯ F ℝ^n → ℝ^n` over `0` (`NS.pt`).
* The action of the jet of `g` is the map `F ⋯ F g` induced by `g` on that fibre, and the
  isomorphism sends the class of `(jet of φ, s)` to `(F ⋯ F φ)(s)`.

`main` says that this is a well defined smooth action of the group `G^k`, that the map is well
defined, lies over `M`, identifies the quotient of `F^k M × S_k` by `G^k` with `F ⋯ F M`, and is a
diffeomorphism in the trivialisations of `F^k M ×_{G^k} S_k` given by the charts of `M`
(a chart `c` gives the local section `c⁻¹(y) ↦ jet of (v ↦ c⁻¹(y + v))` of `F^k M`).

The source asks for `F^k M` "or, more generally" the nonholonomic `F̃^k M`; this is the version for
`F^k M`, for every `k` (the source has `k ≥ 2`; `k = 0, 1` are trivial cases) and every smooth
manifold `M` without boundary (Hausdorff and second countable are not needed). That some such fibre
exists is the general theory of natural bundles (Kolář, Michor, Slovák, Natural Operations in
Differential Geometry, Section 14); the point here is the explicit fibre and action.
-/

open scoped Manifold ContDiff Topology
open Set Filter

namespace OMA.S_mo_465982

universe u

noncomputable section

section Frame

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
  (N : Type u) [TopologicalSpace N] [ChartedSpace E N]

/-- A tangent frame of the manifold `N` modelled on `E`: a point and a linear isomorphism from `E`
to the tangent space at this point. -/
structure Frame where
  pt : N
  frame : E ≃L[ℝ] TangentSpace 𝓘(ℝ, E) pt

variable {N}

/-- The differential of `f : N → N'` at `x`, where both manifolds are modelled on `E` (in Mathlib the
tangent space of a manifold modelled on `E` is a copy of `E`). -/
def D {N' : Type*} [TopologicalSpace N'] [ChartedSpace E N'] (f : N → N') (x : N) :
    E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f x

variable {E}

/-- The frame as a linear map. -/
def Frame.lin (p : Frame E N) : E →L[ℝ] E := (p.frame : E →L[ℝ] TangentSpace 𝓘(ℝ, E) p.pt)

open Classical in
/-- The frame at `x` given by an invertible linear map `T` (junk if `T` is not invertible). -/
def Frame.mk' (x : N) (T : E →L[ℝ] E) : Frame E N :=
  ⟨x, if h : T.IsInvertible then h.choose else ContinuousLinearEquiv.refl ℝ E⟩

variable [IsManifold 𝓘(ℝ, E) ∞ N]

/-- The chart of the frame bundle induced by a chart `c` of `N`: `(x, e) ↦ (c x, dc_x ∘ e)`. -/
def frameChart (c : OpenPartialHomeomorph N E) (hc : c ∈ atlas E N) :
    PartialEquiv (Frame E N) (E × (E →L[ℝ] E)) :=
  have hD : ∀ x ∈ c.source, (D E c x).IsInvertible := by
    intro x hx
    have : IsManifold 𝓘(ℝ, E) 1 N := IsManifold.of_le (n := ∞) (by simp)
    exact ⟨(mdifferentiable_of_mem_atlas (I := 𝓘(ℝ, E)) hc).mfderiv hx, rfl⟩
  have hl : ∀ (x : N) {T : E →L[ℝ] E}, T.IsInvertible → (Frame.mk' x T).lin = T := by
    intro x T h
    have e : (Frame.mk' x T).frame = (h.choose : E ≃L[ℝ] E) := dif_pos h
    exact (congrArg (fun e : E ≃L[ℝ] E => (e : E →L[ℝ] E)) e).trans h.choose_spec
  { toFun := fun p => (c p.pt, D E c p.pt ∘L p.lin)
    invFun := fun w => Frame.mk' (c.symm w.1) ((D E c (c.symm w.1)).inverse ∘L w.2)
    source := {p | p.pt ∈ c.source}
    target := {w | w.1 ∈ c.target ∧ w.2.IsInvertible}
    map_source' := fun p hp => ⟨c.map_source hp, (hD _ hp).comp ⟨p.frame, rfl⟩⟩
    map_target' := fun w hw => c.map_target hw.1
    left_inv' := by
      rintro ⟨x, e⟩ hp
      have h1 : c.symm (c x) = x := c.left_inv hp
      have hi := hD _ hp
      have h2 := hl x (hi.inverse.comp (hi.comp ⟨e, rfl⟩))
      dsimp only
      rw [h1]
      refine congrArg (Frame.mk x) ?_
      ext v
      exact (DFunLike.congr_fun h2 v).trans (hi.inverse_apply_self _)
    right_inv' := by
      intro w hw
      have hi := hD _ (c.map_target hw.1)
      refine Prod.ext (c.right_inv hw.1) ?_
      dsimp only
      rw [hl _ (hi.inverse.comp hw.2)]
      ext v
      exact hi.self_apply_inverse _ }

variable (E N) in
/-- The atlas of the frame bundle: the charts induced by the charts in the atlas of `N`; their
transition maps are smooth. -/
def frameCore [CompleteSpace E] :
    {C : ChartedSpaceCore (E × (E →L[ℝ] E)) (Frame E N) //
      C.atlas = {e | ∃ (c : OpenPartialHomeomorph N E) (hc : c ∈ atlas E N), e = frameChart c hc} ∧
      ∀ e ∈ C.atlas, ∀ e' ∈ C.atlas, ContDiffOn ℝ ∞ (e.symm.trans e') (e.symm.trans e').source} :=
  have hD : ∀ (c : OpenPartialHomeomorph N E), c ∈ atlas E N → ∀ x ∈ c.source,
      (D E c x).IsInvertible := by
    intro c hc x hx
    have : IsManifold 𝓘(ℝ, E) 1 N := IsManifold.of_le (n := ∞) (by simp)
    exact ⟨(mdifferentiable_of_mem_atlas (I := 𝓘(ℝ, E)) hc).mfderiv hx, rfl⟩
  have hl : ∀ (x : N) {T : E →L[ℝ] E}, T.IsInvertible → (Frame.mk' x T).lin = T := by
    intro x T h
    have e : (Frame.mk' x T).frame = (h.choose : E ≃L[ℝ] E) := dif_pos h
    exact (congrArg (fun e : E ≃L[ℝ] E => (e : E →L[ℝ] E)) e).trans h.choose_spec
  have hinv : IsOpen {A : E →L[ℝ] E | A.IsInvertible} :=
    ContinuousLinearEquiv.isOpen (𝕜 := ℝ) (E := E) (F := E)
  -- the domains of the transition maps
  have hsource : ∀ (c : OpenPartialHomeomorph N E) (hc : c ∈ atlas E N)
      (c' : OpenPartialHomeomorph N E) (hc' : c' ∈ atlas E N),
      ((frameChart c hc).symm.trans (frameChart c' hc')).source =
        (Prod.fst ⁻¹' (c.symm.trans c').source) ∩ (Prod.snd ⁻¹' {A | A.IsInvertible}) := by
    intro c hc c' hc'
    ext w
    simp only [PartialEquiv.trans_source, PartialEquiv.symm_source,
      OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
    exact ⟨fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩⟩
  -- the transition maps are `(y, A) ↦ (τ y, dτ_y ∘ A)` with `τ = c' ∘ c⁻¹`, hence smooth
  have hsmooth : ∀ (c : OpenPartialHomeomorph N E) (hc : c ∈ atlas E N)
      (c' : OpenPartialHomeomorph N E) (hc' : c' ∈ atlas E N),
      ContDiffOn ℝ ∞ ((frameChart c hc).symm.trans (frameChart c' hc'))
        ((frameChart c hc).symm.trans (frameChart c' hc')).source := by
    intro c hc c' hc'
    have hτ : ContDiffOn ℝ ∞ (c' ∘ c.symm) (c.symm.trans c').source := by
      have h := (contDiffGroupoid ∞ 𝓘(ℝ, E)).compatible hc hc'
      rw [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid] at h
      simpa using h.1
    have hU := (c.symm.trans c').open_source
    have h1 : ContDiffOn ℝ ∞ (fun w : E × (E →L[ℝ] E) => (c' ∘ c.symm) w.1)
        (Prod.fst ⁻¹' (c.symm.trans c').source) :=
      hτ.comp contDiff_fst.contDiffOn (fun _ h => h)
    have h2 : ContDiffOn ℝ ∞ (fun w : E × (E →L[ℝ] E) => fderiv ℝ (c' ∘ c.symm) w.1)
        (Prod.fst ⁻¹' (c.symm.trans c').source) :=
      (hτ.fderiv_of_isOpen hU (by simp)).comp contDiff_fst.contDiffOn (fun _ h => h)
    have h3 := h1.prodMk (h2.clm_comp contDiff_snd.contDiffOn)
    rw [hsource]
    refine (h3.mono inter_subset_left).congr ?_
    rintro ⟨y, A⟩ ⟨⟨hy, hy'⟩, hA⟩
    have hy : y ∈ c.target := hy
    have hy' : c.symm y ∈ c'.source := hy'
    have hs := c.map_target hy
    have hi := hD c hc _ hs
    refine Prod.ext rfl ?_
    change D E c' (c.symm y) ∘L (Frame.mk' (c.symm y) _).lin = _
    rw [hl _ (hi.inverse.comp hA)]
    have hch : D E c' (c.symm y) = fderiv ℝ (c' ∘ c.symm) y ∘L D E c (c.symm y) := by
      have : IsManifold 𝓘(ℝ, E) 1 N := IsManifold.of_le (n := ∞) (by simp)
      have hr : c (c.symm y) = y := c.right_inv hy
      have hd : DifferentiableAt ℝ (c' ∘ c.symm) (c (c.symm y)) := by
        rw [hr]
        exact (hτ.differentiableOn (by simp)).differentiableAt (hU.mem_nhds ⟨hy, hy'⟩)
      have hm := (mdifferentiable_of_mem_atlas (I := 𝓘(ℝ, E)) hc).mdifferentiableAt hs
      have e : c' =ᶠ[𝓝 (c.symm y)] (c' ∘ c.symm) ∘ c := by
        filter_upwards [c.open_source.mem_nhds hs] with z hz
        simp [c.left_inv hz]
      have e2 := e.mfderiv_eq (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E))
      rw [mfderiv_comp _ hd.mdifferentiableAt hm, mfderiv_eq_fderiv, hr] at e2
      exact e2
    rw [hch]
    ext v
    simp only [ContinuousLinearMap.comp_apply]
    rw [hi.self_apply_inverse]
  ⟨{ atlas := {e | ∃ (c : OpenPartialHomeomorph N E) (hc : c ∈ atlas E N), e = frameChart c hc}
     chartAt := fun p => frameChart (chartAt E p.pt) (chart_mem_atlas E p.pt)
     mem_chart_source := fun p => mem_chart_source E p.pt
     chart_mem_atlas := fun p => ⟨_, _, rfl⟩
     open_source := by
       rintro _ _ ⟨c, hc, rfl⟩ ⟨c', hc', rfl⟩
       rw [hsource]
       exact ((c.symm.trans c').open_source.preimage continuous_fst).inter
         (hinv.preimage continuous_snd)
     continuousOn_toFun := by
       rintro _ _ ⟨c, hc, rfl⟩ ⟨c', hc', rfl⟩
       exact (hsmooth c hc c' hc').continuousOn }, rfl, by
    rintro _ ⟨c, hc, rfl⟩ _ ⟨c', hc', rfl⟩
    exact hsmooth c hc c' hc'⟩

/-- The topology of the frame bundle. -/
instance [CompleteSpace E] : TopologicalSpace (Frame E N) :=
  (frameCore E N).1.toTopologicalSpace

/-- The atlas of the frame bundle. -/
instance [CompleteSpace E] : ChartedSpace (E × (E →L[ℝ] E)) (Frame E N) :=
  (frameCore E N).1.toChartedSpace

/-- The frame bundle is a smooth manifold. -/
instance [CompleteSpace E] : IsManifold 𝓘(ℝ, E × (E →L[ℝ] E)) ∞ (Frame E N) := by
  refine isManifold_of_contDiffOn _ _ _ ?_
  rintro _ _ ⟨_, ⟨e, rfl⟩, h⟩ ⟨_, ⟨e', rfl⟩, h'⟩
  simp only [mem_iUnion, mem_singleton_iff] at h h'
  obtain ⟨he, rfl⟩ := h
  obtain ⟨he', rfl⟩ := h'
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, preimage_id, range_id,
    inter_univ, Function.id_comp, Function.comp_id]
  exact (frameCore E N).2.2 e he e' he'

/-- `frameChart` as a chart of the manifold `Frame E N`. -/
def frameChartH [CompleteSpace E] (c : OpenPartialHomeomorph N E) (hc : c ∈ atlas E N) :
    OpenPartialHomeomorph (Frame E N) (E × (E →L[ℝ] E)) :=
  (frameCore E N).1.openPartialHomeomorph (frameChart c hc) ⟨c, hc, rfl⟩

end Frame

/-- A bundled complete real normed space (the model space of a manifold). -/
structure NS where
  carrier : Type
  [ng : NormedAddCommGroup carrier]
  [ns : NormedSpace ℝ carrier]
  [cs : CompleteSpace carrier]

instance (E : NS) : NormedAddCommGroup E.carrier := E.ng
instance (E : NS) : NormedSpace ℝ E.carrier := E.ns
instance (E : NS) : CompleteSpace E.carrier := E.cs

/-- The model space of the frame bundle of a manifold modelled on `E`: `E × End(E)`. -/
abbrev NS.next (E : NS) : NS := ⟨E.carrier × (E.carrier →L[ℝ] E.carrier)⟩

/-- The model space `E_k` of the `k`-times iterated frame bundle:
`E_0 = E`, `E_{k+1} = E_k × End(E_k)`. -/
def NS.pow (E : NS) : ℕ → NS
  | 0 => E
  | k + 1 => (NS.pow E k).next

/-- A bundled smooth manifold modelled on `E`. -/
structure Mfd (E : NS) where
  carrier : Type u
  [top : TopologicalSpace carrier]
  [ch : ChartedSpace E.carrier carrier]
  [mfd : IsManifold 𝓘(ℝ, E.carrier) ∞ carrier]

instance {E : NS} (N : Mfd.{u} E) : TopologicalSpace N.carrier := N.top
instance {E : NS} (N : Mfd.{u} E) : ChartedSpace E.carrier N.carrier := N.ch
instance {E : NS} (N : Mfd.{u} E) : IsManifold 𝓘(ℝ, E.carrier) ∞ N.carrier := N.mfd

/-- The frame bundle `FN` as a manifold. -/
abbrev Mfd.F {E : NS} (N : Mfd.{u} E) : Mfd.{u} E.next := ⟨Frame E.carrier N.carrier⟩

/-- The `k`-times iterated frame bundle `F ⋯ F M`. -/
def Mfd.iter {E : NS} (M : Mfd.{u} E) : (k : ℕ) → Mfd.{u} (E.pow k)
  | 0 => M
  | k + 1 => (Mfd.iter M k).F

/-- The projection `F ⋯ F M → M`. -/
def Mfd.base {E : NS} (M : Mfd.{u} E) : (k : ℕ) → (M.iter k).carrier → M.carrier
  | 0 => fun p => p
  | k + 1 => fun p => Mfd.base M k (Frame.pt (E := (E.pow k).carrier) (N := (M.iter k).carrier) p)

/-- The map `FN → FN'`, `(x, e) ↦ (f x, df_x ∘ e)` induced by `f : N → N'` (it has this meaning at
the points where `df_x` is invertible, and is junk elsewhere). -/
def Frame.map {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : Type*} [TopologicalSpace N] [ChartedSpace E N]
    {N' : Type*} [TopologicalSpace N'] [ChartedSpace E N'] (f : N → N') (p : Frame E N) :
    Frame E N' := Frame.mk' (f p.pt) (D E f p.pt ∘L p.lin)

/-- The map `F ⋯ F M → F ⋯ F M'` induced by `f : M → M'`, by iterating `Frame.map`. -/
def Mfd.map {E : NS} {M : Mfd.{0} E} {M' : Mfd.{u} E} (f : M.carrier → M'.carrier) :
    (k : ℕ) → (M.iter k).carrier → (M'.iter k).carrier
  | 0 => f
  | k + 1 => Frame.map (E := (E.pow k).carrier) (N := (M.iter k).carrier)
      (N' := (M'.iter k).carrier) (Mfd.map f k)

/-- The chart of `F ⋯ F M` induced by a chart of `M`. -/
def Mfd.chart {E : NS} (M : Mfd.{u} E) (c : atlas E.carrier M.carrier) :
    (k : ℕ) → atlas (E.pow k).carrier (M.iter k).carrier
  | 0 => c
  | k + 1 => ⟨frameChartH (E := (E.pow k).carrier) (N := (M.iter k).carrier)
      (Mfd.chart M c k).1 (Mfd.chart M c k).2, mem_iUnion.2 ⟨_, mem_iUnion.2 ⟨⟨_, _, rfl⟩, rfl⟩⟩⟩

/-- `V_0 = 0`, `V_{k+1} = V_k × End(E_k)`, so `V_k = ∏_{j<k} End(E_j)`. -/
def NS.fib (E : NS) : ℕ → NS
  | 0 => ⟨PUnit⟩
  | k + 1 => ⟨(NS.fib E k).carrier × ((E.pow k).carrier →L[ℝ] (E.pow k).carrier)⟩

/-- The fibre `S_k = ∏_{j<k} GL(E_j)`, an open subset of `V_k`. -/
def NS.S (E : NS) : (k : ℕ) → Set (E.fib k).carrier
  | 0 => univ
  | k + 1 => {w : (E.fib k).carrier × ((E.pow k).carrier →L[ℝ] (E.pow k).carrier) |
      w.1 ∈ NS.S E k ∧ w.2.IsInvertible}

/-- The rebracketing `E × V_k = E_k`. -/
def NS.join (E : NS) : (k : ℕ) → E.carrier → (E.fib k).carrier → (E.pow k).carrier
  | 0 => fun y _ => y
  | k + 1 => fun y (s : (E.fib k).carrier × ((E.pow k).carrier →L[ℝ] (E.pow k).carrier)) =>
      ((NS.join E k y s.1, s.2) : (E.pow k).carrier × ((E.pow k).carrier →L[ℝ] (E.pow k).carrier))

/-- The model space itself, as a manifold. -/
abbrev NS.self (E : NS) : Mfd.{0} E := ⟨E.carrier⟩

/-- The point of the fibre of `F ⋯ F E → E` over `0` with frame components `s`. -/
def NS.pt (E : NS) (k : ℕ) (s : E.S k) : (E.self.iter k).carrier :=
  (E.self.chart ⟨OpenPartialHomeomorph.refl E.carrier, by simp⟩ k).1.symm (E.join k 0 s.1)

variable {E : NS}

/-- A local diffeomorphism `φ` from a neighbourhood of `0` in `E` to `M`. -/
structure LocParam (M : Mfd.{u} E) where
  toFun : OpenPartialHomeomorph E.carrier M.carrier
  zero_mem : (0 : E.carrier) ∈ toFun.source
  smooth : ContMDiffOn 𝓘(ℝ, E.carrier) 𝓘(ℝ, E.carrier) ∞ toFun toFun.source
  smooth_symm : ContMDiffOn 𝓘(ℝ, E.carrier) 𝓘(ℝ, E.carrier) ∞ toFun.symm toFun.target

/-- `φ` and `ψ` have the same `k`-jet at `0`: same value `x` at `0`, and the same derivatives at `0`
up to order `k` in the preferred chart at `x`. -/
def LocParam.jetSetoid (k : ℕ) (M : Mfd.{u} E) : Setoid (LocParam M) where
  r φ ψ := φ.toFun 0 = ψ.toFun 0 ∧ ∀ i ≤ k,
    iteratedFDeriv ℝ i (chartAt E.carrier (φ.toFun 0) ∘ φ.toFun) 0 =
      iteratedFDeriv ℝ i (chartAt E.carrier (φ.toFun 0) ∘ ψ.toFun) 0
  iseqv := by
    refine ⟨fun φ => ⟨rfl, fun _ _ => rfl⟩, fun {φ ψ} h => ⟨h.1.symm, fun i hi => ?_⟩,
      fun {φ ψ χ} h h' => ⟨h.1.trans h'.1, fun i hi => ?_⟩⟩
    · rw [← h.1]; exact (h.2 i hi).symm
    · have := h'.2 i hi
      rw [← h.1] at this
      exact (h.2 i hi).trans this

/-- The `k`-th order frame bundle `F^k M`: the `k`-jets at `0` of local diffeomorphisms `E → M`. -/
def JetFrame (k : ℕ) (M : Mfd.{u} E) : Type u := Quotient (LocParam.jetSetoid k M)

/-- The `k`-jet at `0` of `φ`. -/
def LocParam.jet (k : ℕ) {M : Mfd.{u} E} (φ : LocParam M) : JetFrame k M :=
  Quotient.mk (LocParam.jetSetoid k M) φ

/-- Local diffeomorphisms of `E` fixing `0`. -/
def LocDiff (E : NS) : Type := {g : LocParam E.self // g.toFun 0 = (0 : E.carrier)}

/-- The group `G^k` of `k`-jets at `0` of local diffeomorphisms of `E` fixing `0`, as a set (its
group structure is part of the theorem below). -/
def JetGroup (E : NS) (k : ℕ) : Type :=
  Quotient ((LocParam.jetSetoid k E.self).comap (Subtype.val : LocDiff E → _))

/-- The `k`-jet at `0` of `g`. -/
def LocDiff.jet (k : ℕ) (g : LocDiff E) : JetGroup E k :=
  Quotient.mk ((LocParam.jetSetoid k E.self).comap (Subtype.val : LocDiff E → _)) g

/-- The composition `φ ∘ g`. -/
def LocParam.comp {M : Mfd.{u} E} (φ : LocParam M) (g : LocDiff E) : LocParam M where
  toFun := g.1.toFun.trans φ.toFun
  zero_mem := by
    have h : g.1.toFun 0 = (0 : E.carrier) := g.2
    have h' := g.1.zero_mem
    simp only [OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage]
    exact ⟨h', by rw [h]; exact φ.zero_mem⟩
  smooth := by
    refine φ.smooth.comp (g.1.smooth.mono ?_) ?_
    · intro x hx; exact hx.1
    · intro x hx; exact hx.2
  smooth_symm := by
    refine g.1.smooth_symm.comp (φ.smooth_symm.mono ?_) ?_
    · intro x hx; exact hx.1
    · intro x hx; exact hx.2

/-- The composition `h ∘ g`. -/
def LocDiff.comp (h g : LocDiff E) : LocDiff E :=
  ⟨h.1.comp g, by
    have h1 : g.1.toFun 0 = (0 : E.carrier) := g.2
    have h2 : h.1.toFun 0 = (0 : E.carrier) := h.2
    change h.1.toFun (g.1.toFun 0) = 0
    rw [h1, h2]⟩

/-- For a chart `c` of `M` and `y` in its image, the local parametrisation `v ↦ c⁻¹(y + v)`. -/
def LocParam.ofChart {M : Mfd.{u} E} (c : atlas E.carrier M.carrier) (y : E.carrier)
    (hy : y ∈ c.1.target) : LocParam M where
  toFun := (Homeomorph.addLeft y).toOpenPartialHomeomorph.trans c.1.symm
  zero_mem := by simpa using hy
  smooth := by
    refine (contMDiffOn_symm_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas c.2)).comp (t := c.1.target) ?_ ?_
    · exact (contDiff_const.add contDiff_id).contMDiff.contMDiffOn
    · intro x hx; exact hx.2
  smooth_symm := by
    have h1 : ContMDiffOn 𝓘(ℝ, E.carrier) 𝓘(ℝ, E.carrier) ∞ (fun x => -y + c.1 x) c.1.source :=
      (contDiff_const.add contDiff_id).contMDiff.comp_contMDiffOn
        (contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas c.2))
    refine h1.mono ?_
    intro x hx; exact hx.1

/-- `F ⋯ F M ≅ F^k M ×_{G^k} S_k`, for all manifolds `M` modelled on `E`. -/
def IteratedFrameBundleAssociated (E : NS) (k : ℕ) : Prop :=
    -- the group structure of `G^k` and its left action on the manifold `S_k`
    ∃ (_ : Group (JetGroup E k)) (_ : MulAction (JetGroup E k) (E.S k)),
      IsOpen (E.S k) ∧
      (∀ g h : LocDiff E, (g.comp h).jet k = g.jet k * h.jet k) ∧
      (∀ (g : LocDiff E) (s : E.S k),
        E.pt k (g.jet k • s) = Mfd.map (M := E.self) (M' := E.self) g.1.toFun k (E.pt k s)) ∧
      -- the action is smooth: polynomial jet coordinates on `G^k`
      (∃ A : (∀ i : Fin (k + 1), E.carrier [×(i : ℕ)]→L[ℝ] E.carrier) × (E.fib k).carrier →
          (E.fib k).carrier, ContDiff ℝ ∞ A ∧ ∀ (g : LocDiff E) (s : E.S k),
          ((g.jet k • s : E.S k) : (E.fib k).carrier) =
            A (fun i => iteratedFDeriv ℝ i (g.1.toFun : E.carrier → E.carrier) 0, s)) ∧
      ∀ M : Mfd.{u} E, ∃ Φ : JetFrame k M × E.S k → (M.iter k).carrier,
        (∀ (φ : LocParam M) (s : E.S k),
          Φ (φ.jet k, s) = Mfd.map (M := E.self) (M' := M) φ.toFun k (E.pt k s)) ∧
        -- `Φ` is a map over `M`
        (∀ (φ : LocParam M) (s : E.S k), M.base k (Φ (φ.jet k, s)) = φ.toFun 0) ∧
        -- `Φ` induces a bijection from `(F^k M × S_k) / G^k` to `F ⋯ F M`
        Function.Surjective Φ ∧
        (∀ (φ ψ : LocParam M) (s t : E.S k), Φ (φ.jet k, s) = Φ (ψ.jet k, t) ↔
          ∃ g : LocDiff E, ψ.jet k = (φ.comp g).jet k ∧ s = g.jet k • t) ∧
        -- in the trivialisation of `F^k M ×_{G^k} S_k` given by a chart of `M`, it is a
        -- diffeomorphism
        (∀ c : atlas E.carrier M.carrier,
          ∃ Ψ : OpenPartialHomeomorph (E.carrier × (E.fib k).carrier) (M.iter k).carrier,
            Ψ.source = c.1.target ×ˢ E.S k ∧ Ψ.target = M.base k ⁻¹' c.1.source ∧
            ContMDiffOn 𝓘(ℝ, E.carrier × (E.fib k).carrier) 𝓘(ℝ, (E.pow k).carrier) ∞ Ψ Ψ.source ∧
            ContMDiffOn 𝓘(ℝ, (E.pow k).carrier) 𝓘(ℝ, E.carrier × (E.fib k).carrier) ∞
              Ψ.symm Ψ.target ∧
            ∀ (y : E.carrier) (hy : y ∈ c.1.target) (s : E.S k),
              Ψ (y, s) = Φ ((LocParam.ofChart c y hy).jet k, s))

/-- The model space `ℝ^n`. -/
abbrev NS.euclid (n : ℕ) : NS := ⟨EuclideanSpace ℝ (Fin n)⟩

theorem main : ∀ n k : ℕ, IteratedFrameBundleAssociated.{u} (NS.euclid n) k := by
  sorry

end

end OMA.S_mo_465982
