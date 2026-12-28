import OMAStatements.S_mo_55954_c2

namespace OMA.P_mo_55954_c2

open Topology Bundle OMA.S_mo_55954_c2

universe u v w z

variable {B : Type u} {F : Type v} {E : Type w} {ι : Type z}
  [TopologicalSpace B] [TopologicalSpace F] [TopologicalSpace E] {p : E → B}

section
variable (e : ι → Trivialization F p) (idx : B → ι) (hidx : ∀ b, b ∈ (e (idx b)).baseSet)
include hidx

theorem cont_p : Continuous p := by
  rw [continuous_iff_continuousAt]
  intro x
  exact (e (idx (p x))).continuousAt_proj ((e _).mem_source.2 (hidx _))

theorem compact_E [CompactSpace B] [T2Space B] [CompactSpace F] : CompactSpace E := by
  have hK : ∀ b : B, ∃ K : Set B, IsCompact K ∧ K ∈ 𝓝 b ∧ K ⊆ (e (idx b)).baseSet := by
    intro b
    obtain ⟨K, h1, h2, h3⟩ := local_compact_nhds ((e (idx b)).open_baseSet.mem_nhds (hidx b))
    exact ⟨K, h3, h1, h2⟩
  choose K hK1 hK2 hK3 using hK
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover K fun b _ => hK2 b
  refine ⟨?_⟩
  have hU : (Set.univ : Set E) =
      ⋃ b ∈ t, (e (idx b)).toOpenPartialHomeomorph.symm '' (K b ×ˢ Set.univ) := by
    symm
    rw [Set.eq_univ_iff_forall]
    intro x
    have hx := ht (Set.mem_univ (p x))
    simp only [Set.mem_iUnion] at hx ⊢
    obtain ⟨b, hb, hx⟩ := hx
    refine ⟨b, hb, (p x, (e (idx b) x).2), ⟨hx, Set.mem_univ _⟩, ?_⟩
    exact (e (idx b)).symm_apply_mk_proj ((e _).mem_source.2 (hK3 b hx))
  rw [hU]
  refine t.isCompact_biUnion fun b _ => ?_
  refine ((hK1 b).prod isCompact_univ).image_of_continuousOn
    ((e (idx b)).toOpenPartialHomeomorph.continuousOn_symm.mono ?_)
  intro q hq
  exact (e (idx b)).mem_target.2 (hK3 b hq.1)

theorem t2_E [T2Space B] [T2Space F] : T2Space E := by
  refine ⟨fun x y hxy => ?_⟩
  have hc := cont_p e idx hidx
  by_cases h : p x = p y
  · have hx : x ∈ (e (idx (p x))).source := (e _).mem_source.2 (hidx _)
    have hy : y ∈ (e (idx (p x))).source := (e _).mem_source.2 (h ▸ hidx _)
    have hne : e (idx (p x)) x ≠ e (idx (p x)) y := fun h' =>
      hxy ((e (idx (p x))).toOpenPartialHomeomorph.injOn hx hy h')
    obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := t2_separation hne
    refine ⟨_, _, (e (idx (p x))).toOpenPartialHomeomorph.isOpen_inter_preimage hU,
      (e (idx (p x))).toOpenPartialHomeomorph.isOpen_inter_preimage hV, ⟨hx, hxU⟩, ⟨hy, hyV⟩, ?_⟩
    exact ((hUV.preimage _).mono Set.inter_subset_right Set.inter_subset_right)
  · obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := t2_separation h
    exact ⟨_, _, hU.preimage hc, hV.preimage hc, hxU, hyV, hUV.preimage _⟩

end

variable [CompactSpace F] {e : ι → Trivialization F p} {idx : B → ι}
    {hidx : ∀ b, b ∈ (e (idx b)).baseSet}

theorem cont_iff (s : ∀ b, (functionBundle e idx hidx).Fiber b) (b₀ : B) :
    ContinuousAt (fun b => (⟨b, s b⟩ : (functionBundle e idx hidx).TotalSpace)) b₀ ↔
    ContinuousAt (fun b => (functionBundle e idx hidx).coordChange (idx b) (idx b₀) b (s b)) b₀ :=
  FiberBundle.continuousAt_section (F := C(F, ℂ)) b₀

theorem cc_apply {b b₀ : B} (h : b ∈ (e (idx b₀)).baseSet) (φ : C(F, ℂ)) (y : F) :
    (functionBundle e idx hidx).coordChange (idx b) (idx b₀) b φ y =
      φ ((e (idx b₀)).coordChange (e (idx b)) b y) := by
  have := hidx b
  simp [functionBundle, h, this]

theorem eval_cont (s : Sections e idx hidx) : Continuous s.eval := by
  have hc := cont_p e idx hidx
  rw [continuous_iff_continuousAt]
  intro x
  have h1 := (cont_iff s.1 (p x)).1 s.2.continuousAt
  have h2 : ContinuousAt (fun x' => (functionBundle e idx hidx).coordChange (idx (p x')) (idx (p x))
      (p x') (s.1 (p x'))) x := ContinuousAt.comp (f := p) h1 hc.continuousAt
  have h3 : ContinuousAt (fun x' => (e (idx (p x)) x').2) x :=
    continuousAt_snd.comp ((e _).continuousAt ((e _).mem_source.2 (hidx _)))
  have h4 : ContinuousAt (fun x' => ((functionBundle e idx hidx).coordChange (idx (p x'))
      (idx (p x)) (p x') (s.1 (p x')) : C(F, ℂ)) (e (idx (p x)) x').2) x :=
    (ContinuousEval.continuous_eval (F := C(F, ℂ))).continuousAt.comp (h2.prodMk h3)
  refine h4.congr ?_
  filter_upwards [((e (idx (p x))).open_baseSet.preimage hc).mem_nhds (hidx (p x))] with x' hx'
  refine (cc_apply (hidx := hidx) hx' (s.val (p x')) _).trans ?_
  rw [Trivialization.coordChange_apply_snd _ _ hx']
  rfl

omit [CompactSpace F] in
theorem symm_cont (f : C(E, ℂ)) (b₀ : B) :
    ContinuousOn (fun q : B × F => f ((e (idx b₀)).toOpenPartialHomeomorph.symm q))
      ((e (idx b₀)).baseSet ×ˢ Set.univ) := by
  refine f.continuous.comp_continuousOn
    ((e (idx b₀)).toOpenPartialHomeomorph.continuousOn_symm.mono ?_)
  intro q hq
  exact (e _).mem_target.2 hq.1

/-- The section attached to a function on `E`. -/
noncomputable def ofC (hidx : ∀ b, b ∈ (e (idx b)).baseSet) (f : C(E, ℂ)) :
    Sections e idx hidx := by
  let s : ∀ b : B, C(F, ℂ) := fun b =>
    ⟨fun y => f ((e (idx b)).toOpenPartialHomeomorph.symm (b, y)),
      (symm_cont f b).comp_continuous (by fun_prop) fun y => ⟨hidx b, Set.mem_univ _⟩⟩
  refine ⟨s, ?_⟩
  rw [continuous_iff_continuousAt]
  intro b₀
  refine (cont_iff (hidx := hidx) s b₀).2 ?_
  refine ContinuousOn.continuousAt (s := (e (idx b₀)).baseSet) ?_
    ((e _).open_baseSet.mem_nhds (hidx b₀))
  rw [continuousOn_iff_continuous_domRestrict]
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  have h1 : Continuous fun q : ↥(e (idx b₀)).baseSet × F =>
      f ((e (idx b₀)).toOpenPartialHomeomorph.symm (q.1.1, q.2)) :=
    (symm_cont f b₀).comp_continuous (by fun_prop) fun q => ⟨q.1.2, Set.mem_univ _⟩
  refine h1.congr fun q => ?_
  have h2 := cc_apply (hidx := hidx) q.1.2 (s q.1.1) q.2
  refine Eq.trans ?_ h2.symm
  refine congrArg f ?_
  rw [Trivialization.mk_coordChange _ _ q.1.2 (hidx _)]
  refine ((e (idx q.1.1)).toOpenPartialHomeomorph.left_inv ?_).symm
  refine (e (idx q.1.1)).mem_source.2 ?_
  rw [(e (idx b₀)).proj_symm_apply' q.1.2]
  exact hidx _

theorem val_eq (s : Sections e idx hidx) (b : B) (y : F) :
    s.val b y = s.eval ((e (idx b)).toOpenPartialHomeomorph.symm (b, y)) := by
  have h1 : p ((e (idx b)).toOpenPartialHomeomorph.symm (b, y)) = b := (e _).proj_symm_apply' (hidx b)
  have h2 : ((e (idx b)) ((e (idx b)).toOpenPartialHomeomorph.symm (b, y))).2 = y := by
    rw [(e _).apply_symm_apply' (hidx b)]
  unfold Sections.eval
  rw [h1, h2]

/-- Sections are the same as functions on `E`. -/
noncomputable def eqv (hidx : ∀ b, b ∈ (e (idx b)).baseSet) : Sections e idx hidx ≃ C(E, ℂ) where
  toFun s := ⟨s.eval, eval_cont s⟩
  invFun f := ofC hidx f
  left_inv s := by
    apply Subtype.ext
    funext b
    refine ContinuousMap.ext (X := F) (Y := ℂ) fun y => ?_
    exact (val_eq s b y).symm
  right_inv f := by
    ext x
    refine congrArg f ?_
    exact (e _).symm_apply_mk_proj ((e _).mem_source.2 (hidx _))

theorem norm_eq [CompactSpace E] (s : Sections e idx hidx) : ‖eqv hidx s‖ = ⨆ b, ‖s.val b‖ := by
  have hle : ∀ b, ‖s.val b‖ ≤ ‖eqv hidx s‖ := by
    intro b
    rw [ContinuousMap.norm_le _ (norm_nonneg _)]
    intro y
    rw [val_eq]
    exact (eqv hidx s).norm_coe_le_norm _
  apply le_antisymm
  · rw [ContinuousMap.norm_le _ (Real.iSup_nonneg fun _ => norm_nonneg _)]
    intro x
    refine le_trans ?_ (le_ciSup (f := fun b => ‖s.val b‖) ⟨_, by rintro _ ⟨b, rfl⟩; exact hle b⟩ (p x))
    exact (s.val (p x)).norm_coe_le_norm _
  · exact Real.iSup_le hle (norm_nonneg _)

/-- Transport of the C*-algebra structure along a bijection. -/
noncomputable abbrev transport {A : Type*} {C : Type*} [CommCStarAlgebra C] (f : A ≃ C) :
    CommCStarAlgebra A :=
  letI r : CommRing A := f.commRing
  letI a : Algebra ℂ A := f.algebra ℂ
  letI g : A ≃ₐ[ℂ] C := f.algEquiv ℂ
  letI n : NormedCommRing A := NormedCommRing.induced A C g g.injective
  letI na : NormedAlgebra ℂ A := NormedAlgebra.induced ℂ A C g
  haveI hi : Isometry g := AddMonoidHomClass.isometry_of_norm g fun _ => rfl
  have hg : ∀ c, g (f.symm c) = c := f.apply_symm_apply
  letI st : StarRing A :=
    { star := fun x => f.symm (star (g x))
      star_involutive := fun x => by
        apply g.injective
        rw [hg, hg, star_star]
      star_mul := fun x y => by
        apply g.injective
        rw [hg, map_mul, map_mul, hg, hg, star_mul]
      star_add := fun x y => by
        apply g.injective
        rw [hg, map_add, map_add, hg, hg, star_add] }
  have hst : ∀ x, g (star x) = star (g x) := fun x => hg _
  have hn : ∀ x : A, ‖x‖ = ‖g x‖ := fun _ => rfl
  { n, na, st with
    complete := by
      have : CompleteSpace A := (completeSpace_iff_isComplete_range hi.isUniformInducing).2 (by
        rw [g.surjective.range_eq]; exact isClosed_univ.isComplete)
      exact fun {_} h => this.complete h
    norm_mul_self_le := fun x => by
      rw [hn, hn, map_mul, hst]
      exact CStarRing.norm_mul_self_le _
    star_smul := fun c x => by
      apply g.injective
      rw [hst, map_smul, map_smul, hst, star_smul] }

end OMA.P_mo_55954_c2

open OMA.P_mo_55954_c2 OMA.S_mo_55954_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_55954_c2.main := by
  intro B F E ι _ _ _ _ _ _ _ p e idx hidx
  have := compact_E e idx hidx
  have := t2_E e idx hidx
  let inst : CommCStarAlgebra (Sections e idx hidx) := transport (eqv hidx)
  have hv : ∀ (s : Sections e idx hidx) (b : B) (y : F),
      s.val b y = eqv hidx s ((e (idx b)).toOpenPartialHomeomorph.symm (b, y)) := val_eq
  have h1 : eqv hidx 1 = 1 := (eqv hidx).apply_symm_apply _
  have hadd : ∀ s t, eqv hidx (s + t) = eqv hidx s + eqv hidx t :=
    fun s t => (eqv hidx).apply_symm_apply _
  have hmul : ∀ s t, eqv hidx (s * t) = eqv hidx s * eqv hidx t :=
    fun s t => (eqv hidx).apply_symm_apply _
  have hsmul : ∀ (c : ℂ) s, eqv hidx (c • s) = c • eqv hidx s :=
    fun c s => (eqv hidx).apply_symm_apply _
  have hstar : ∀ s, eqv hidx (star s) = star (eqv hidx s) :=
    fun s => (eqv hidx).apply_symm_apply _
  have hnorm : ∀ s, ‖s‖ = ‖eqv hidx s‖ := fun _ => rfl
  refine ⟨inst, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b; ext y; rw [hv, h1]; rfl
  · intro s t b; ext y; rw [hv, hadd, ContinuousMap.add_apply, ContinuousMap.add_apply, hv, hv]
  · intro s t b; ext y; rw [hv, hmul, ContinuousMap.mul_apply, ContinuousMap.mul_apply, hv, hv]
  · intro c s b; ext y; rw [hv, hsmul, ContinuousMap.smul_apply, ContinuousMap.smul_apply, hv]
  · intro s b; ext y; rw [hv, hstar, ContinuousMap.star_apply, ContinuousMap.star_apply, hv]
  · intro s; rw [hnorm, norm_eq]
  · let g : Sections e idx hidx ≃⋆ₐ[ℂ] C(E, ℂ) :=
      { eqv hidx with
        map_mul' := hmul
        map_add' := hadd
        map_smul' := hsmul
        map_star' := hstar }
    let H : WeakDual.characterSpace ℂ C(E, ℂ) ≃ₜ
        WeakDual.characterSpace ℂ (Sections e idx hidx) :=
      { toFun := WeakDual.CharacterSpace.compContinuousMap (g : Sections e idx hidx →⋆ₐ[ℂ] C(E, ℂ))
        invFun := WeakDual.CharacterSpace.compContinuousMap
          (g.symm : C(E, ℂ) →⋆ₐ[ℂ] Sections e idx hidx)
        left_inv := fun φ => by
          ext f
          exact congrArg φ (g.apply_symm_apply f)
        right_inv := fun φ => by
          ext f
          exact congrArg φ (g.symm_apply_apply f)
        continuous_toFun := map_continuous _
        continuous_invFun := map_continuous _ }
    exact ⟨(WeakDual.CharacterSpace.homeoEval E ℂ).trans H, fun x s => rfl⟩
