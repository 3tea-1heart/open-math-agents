import OMAStatements.S_mo_483424

open scoped UpperHalfPlane MatrixGroups Topology
open Filter Laplacian OMA.S_mo_483424

namespace OMA.S_mo_483424

private lemma harmonic_congr {u v : ℍ → ℍ} {z : ℍ} (h : u =ᶠ[𝓝 z] v) :
    HyperbolicHarmonicAt u z ↔ HyperbolicHarmonicAt v z := by
  let U : ℂ → ℂ := fun t => (u (UpperHalfPlane.ofComplex t) : ℂ)
  let V : ℂ → ℂ := fun t => (v (UpperHalfPlane.ofComplex t) : ℂ)
  have hc : U =ᶠ[𝓝 (z : ℂ)] V := by
    have hn : {t | u t = v t} ∈ 𝓝 z := h
    filter_upwards [UpperHalfPlane.isOpenEmbedding_coe.image_mem_nhds.mpr hn] with t ht
    obtain ⟨a, ha, rfl⟩ := ht
    change u a = v a at ha
    simp only [U, V, UpperHalfPlane.ofComplex_apply, ha]
  have hd : ContDiffAt ℝ 2 U (z : ℂ) ↔ ContDiffAt ℝ 2 V (z : ℂ) :=
    ⟨fun hU => hU.congr_of_eventuallyEq hc.symm, fun hV => hV.congr_of_eventuallyEq hc⟩
  unfold HyperbolicHarmonicAt
  dsimp only
  refine and_congr hd ?_
  let eqn (y L : ℂ) (D : ℂ →L[ℝ] ℂ) : Prop :=
    (y.im : ℂ) * L + Complex.I * ((D 1)^2 + (D Complex.I)^2) = 0
  change eqn (U z) ((Δ U) z) (fderiv ℝ U z) ↔ eqn (V z) ((Δ V) z) (fderiv ℝ V z)
  rw [hc.self_of_nhds, (InnerProductSpace.laplacian_congr_nhds hc).self_of_nhds,
    hc.fderiv_eq (𝕜 := ℝ)]

variable {Γ X : Type} [Group Γ] [TopologicalSpace X]
  {σ ρ : Γ →* SL(2, ℝ)} {p : ℍ → X}

private lemma pair_eq {a b z w : ℍ} :
    Quotient.mk (bundleRel σ ρ) (a, b) = Quotient.mk (bundleRel σ ρ) (z, w) ↔
      ∃ g : Γ, σ g • z = a ∧ ρ g • w = b := by
  refine (show _ ↔ (bundleRel σ ρ).r (a, b) (z, w) from
    ⟨Quotient.exact, Quotient.sound⟩).trans ?_
  change (∃ g : Γ, (σ g • z, ρ g • w) = (a, b)) ↔ _
  simp only [Prod.mk.injEq]

/-- 在同一张覆盖片内，两个代表元之间的群元素只能是单位元。 -/
private lemma continuous_lift (hp : Uniformizes σ p)
    (s : C(X, Quotient (bundleRel σ ρ))) (u : ℍ → ℍ)
    (hu : ∀ z, s (p z) = Quotient.mk (bundleRel σ ρ) (z, u z)) : Continuous u := by
  have ho : IsOpenMap (Quotient.mk (bundleRel σ ρ)) := by
    let act := diagonal σ ρ
    let hact : ContinuousConstSMul Γ (ℍ × ℍ) := by
      constructor
      intro g
      change Continuous (fun a : ℍ × ℍ => (σ g • a.1, ρ g • a.2))
      exact ((continuous_const_smul (σ g)).comp continuous_fst).prodMk
        ((continuous_const_smul (ρ g)).comp continuous_snd)
    exact (MulAction.isOpenQuotientMap_quotientMk (Γ := Γ) (T := ℍ × ℍ)).isOpenMap
  let src := MulAction.compHom ℍ σ
  change IsQuotientCoveringMap p Γ at hp
  apply continuous_iff_continuousAt.mpr
  intro z
  apply continuousAt_def.mpr
  intro W hW
  obtain ⟨U, hU, hdis⟩ := hp.disjoint z
  have hn := ho.image_mem_nhds (prod_mem_nhds hU hW)
  rw [← hu z] at hn
  have hs : ContinuousAt (s ∘ p) z := (s.continuous.comp hp.continuous).continuousAt
  filter_upwards [hU, hs.preimage_mem_nhds hn] with t ht hmem
  obtain ⟨⟨a, b⟩, ⟨ha, hb⟩, hab⟩ := hmem
  obtain ⟨g, hga, hgb⟩ := pair_eq.mp (hab.trans (hu t))
  have h1 := hdis g ⟨a, ⟨t, ht, hga⟩, ha⟩
  rw [h1, map_one, one_smul] at hgb
  change u t ∈ W
  rw [hgb]
  exact hb

end OMA.S_mo_483424

theorem OMA.solution : type_of% @OMA.S_mo_483424.main := by
  intro Γ X Y _ _ _ σ ρ p q hp hq s hs
  have htarget : IsCoveringMap q ∧ ∀ (g : Γ) (w : ℍ), q (ρ g • w) = q w := by
    let tgt := MulAction.compHom ℍ ρ
    change IsQuotientCoveringMap q Γ at hq
    exact ⟨hq.isCoveringMap, fun g w => hq.map_smul g⟩
  let src := MulAction.compHom ℍ σ
  change IsQuotientCoveringMap p Γ at hp
  -- 固定第一坐标后，轨道中只剩一个代表元。
  have unique : ∀ {z a b : ℍ}, Quotient.mk (bundleRel σ ρ) (z, a) =
      Quotient.mk (bundleRel σ ρ) (z, b) → a = b := by
    intro z a b h
    obtain ⟨g, hg, hgb⟩ := pair_eq.mp h
    have h1 := isCancelSMul_iff_eq_one_of_smul_eq.mp hp.isCancelSMul g z hg
    rw [h1, map_one, one_smul] at hgb
    exact hgb.symm
  have hex : ∀ z, ∃ w : ℍ, s (p z) = Quotient.mk (bundleRel σ ρ) (z, w) := by
    intro z
    obtain ⟨⟨a, b⟩, hab⟩ := Quotient.exists_rep (s (p z))
    obtain ⟨g, hg⟩ := hp.apply_eq_iff_mem_orbit.mp (hs (p z) a b hab.symm).symm
    exact ⟨ρ g • b, hab.symm.trans (pair_eq.mpr ⟨g, hg, rfl⟩).symm⟩
  choose u hu using hex
  have hequiv : ∀ (g : Γ) (z : ℍ), u (σ g • z) = ρ g • u z := by
    intro g z
    have hgz : p (σ g • z) = p z := hp.map_smul g
    apply unique (z := σ g • z)
    exact (hu _).symm.trans ((congrArg s hgz).trans
      ((hu z).trans (pair_eq.mpr ⟨g, rfl, rfl⟩).symm))
  have huc := continuous_lift (σ := σ) hp s u hu
  -- 任取原像定义 f，等变性保证结果与所选原像无关。
  choose r hr using hp.surjective
  let f : X → Y := fun x => q (u (r x))
  have hf : ∀ z, f (p z) = q (u z) := by
    intro z
    obtain ⟨g, hg⟩ := hp.apply_eq_iff_mem_orbit.mp (hr (p z))
    change σ g • z = r (p z) at hg
    dsimp only [f]
    rw [← hg, hequiv, htarget.2]
  have hfc : Continuous f := by
    apply hp.toIsQuotientMap.continuous_iff.mpr
    have hcomp : f ∘ p = q ∘ u := funext hf
    rw [hcomp]
    exact htarget.1.continuous.comp huc
  refine ⟨(⟨u, huc⟩, ⟨f, hfc⟩), ⟨hu, hequiv, hf, ?_, ?_⟩, ?_⟩
  · intro z
    constructor
    · rintro ⟨v, hv, hloc⟩
      have hvu : v =ᶠ[𝓝 z] u := by
        filter_upwards [hloc] with t ht
        exact unique (ht.symm.trans (hu t))
      exact (harmonic_congr hvu).mp hv
    · exact fun h => ⟨u, h, Eventually.of_forall hu⟩
  · intro z
    obtain ⟨e, he, hqe⟩ := htarget.1.isLocalHomeomorph (u z)
    refine ⟨e, he, hqe, harmonic_congr ?_⟩
    have hn := huc.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds he)
    filter_upwards [hn] with t ht
    change u t = e.symm (f (p t))
    rw [hf, hqe, e.left_inv ht]
  · intro F hF
    have hFu : ∀ z, F.1 z = u z :=
      fun z => unique ((hF.1 z).symm.trans (hu z))
    refine Prod.ext (ContinuousMap.ext hFu) (ContinuousMap.ext ?_)
    intro x
    obtain ⟨z, rfl⟩ := hp.surjective x
    exact (hF.2.2.1 z).trans ((congrArg q (hFu z)).trans (hf z).symm)
