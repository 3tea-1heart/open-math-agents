import OMAStatements.S_mo_426007

section

open OMA.S_mo_426007
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace P426007

universe w v u

variable {C : Type u} [Category.{v} C] [Abelian C] (D : SlopeData C)

theorem ses_mono {X Y : C} (f : X ⟶ Y) [Mono f] :
    (ShortComplex.mk f (cokernel.π f) (cokernel.condition f)).ShortExact :=
  ⟨ShortComplex.exact_cokernel f⟩

/-- Rank and degree are additive along a monomorphism and its cokernel. -/
theorem add_of_mono {X Y : C} (f : X ⟶ Y) [Mono f] :
    D.rk Y = D.rk X + D.rk (cokernel f) ∧ D.deg Y = D.deg X + D.deg (cokernel f) :=
  ⟨D.rk_add _ (ses_mono f), D.deg_add _ (ses_mono f)⟩

theorem mono_le {X Y : C} (f : X ⟶ Y) [Mono f] (h : D.rk Y ≤ D.rk X) : D.rk X = D.rk Y ∧ D.deg X ≤ D.deg Y := by
  obtain ⟨h1, h2⟩ := add_of_mono D f
  have := D.deg_nonneg_of_rk_zero (cokernel f) (by omega)
  exact ⟨by omega, by linarith⟩

theorem iso_inv {X Y : C} (e : X ≅ Y) : D.rk X = D.rk Y ∧ D.deg X = D.deg Y := by
  have := (add_of_mono D e.hom).1
  have := (add_of_mono D e.inv).1
  obtain ⟨h1, h2⟩ := mono_le D e.hom (by omega)
  exact ⟨h1, h2.antisymm (mono_le D e.inv h1.le).2⟩

theorem tf_of_mono {X Y : C} (m : X ⟶ Y) [Mono m] (h : TorsionFree D Y) : TorsionFree D X :=
  fun T _ hT => zero_of_comp_mono m (h T _ hT)

theorem zero_of_comp {A B Y : C} (k : A ⟶ B) [Mono k] (hr : D.rk B ≤ D.rk A) (m : B ⟶ Y) (hm : k ≫ m = 0)
    (hY : TorsionFree D Y) : m = 0 := by
  have := (add_of_mono D k).1
  rw [← cokernel.π_desc k m hm, hY _ (cokernel.desc k m hm) (by omega), comp_zero]

theorem mono_of_ne_zero {X Y : C} (hX : TorsionFree D X) (hY : TorsionFree D Y) (hr : D.rk X = 1) (f : X ⟶ Y)
    (hf : f ≠ 0) : Mono f := by
  refine Preadditive.mono_of_kernel_zero
    (by_contra fun h => hf (zero_of_comp D (kernel.ι f) ?_ f (kernel.condition f) hY))
  have := mt (hX _ (kernel.ι f)) h
  omega

variable {E : C}

/-- A subobject killed by the quotient map of `L` lies in `L`. -/
theorem le_of_zero {L L' : Subobject E} (h : L'.arrow ≫ cokernel.π L.arrow = 0) : L' ≤ L :=
  Subobject.le_of_comm (Abelian.monoLift L.arrow _ h) (Abelian.monoLift_comp _ _ _)

theorem lineSub_mk {A : C} (f : A ⟶ E) [Mono f] (h : D.rk A = 1) (hf : TorsionFree D (cokernel f)) :
    IsLineSub D E (Subobject.mk f) ∧ D.deg (Subobject.mk f : C) = D.deg A := by
  have hi := iso_inv D (Subobject.underlyingIso f)
  exact ⟨⟨hi.1.trans h,
    tf_of_mono D (cokernel.mapIso _ f (Subobject.underlyingIso f) (Iso.refl _) (by simp)).hom hf⟩, hi.2⟩

/-- The saturation of a rank one subobject. -/
theorem saturate (hr : D.rk E = 2) (F : Subobject E) (hF : D.rk (F : C) = 1) :
    ∃ L : Subobject E, IsLineSub D E L ∧ F ≤ L ∧ D.deg (F : C) ≤ D.deg (L : C) := by
  obtain ⟨T, hT, hTf⟩ := D.exists_torsion (cokernel F.arrow)
  let g : E ⟶ cokernel T.arrow := cokernel.π F.arrow ≫ cokernel.π T.arrow
  have : Epi g := epi_comp _ _
  have := (add_of_mono D F.arrow).1
  have := (add_of_mono D T.arrow).1
  have h := D.rk_add _ (⟨ShortComplex.exact_kernel g⟩ : (ShortComplex.mk _ g (kernel.condition g)).ShortExact)
  dsimp only at h
  let k := kernel.lift g F.arrow (by simp [g])
  have : Mono k := mono_of_mono_fac (kernel.lift_ι _ _ _)
  obtain ⟨h1, h2⟩ := mono_le D k (by omega)
  obtain ⟨h3, h4⟩ := lineSub_mk D (kernel.ι g) (by omega) (tf_of_mono D (Abelian.factorThruCoimage g) hTf)
  exact ⟨_, h3, Subobject.le_mk_of_comm k (kernel.lift_ι _ _ _), h2.trans_eq h4.symm⟩

theorem exists_destab (hr : D.rk E = 2) (hs : ¬ IsStable D E) : ∃ L, IsDestabilising D E L := by
  simp only [IsStable, not_forall, not_lt] at hs
  obtain ⟨F, h0, h2, h⟩ := hs
  have h1 : D.rk (F : C) = 1 := by omega
  obtain ⟨L, hL, -, hd⟩ := saturate D hr F h1
  norm_num [h1, hr] at h
  exact ⟨L, hL, h.trans hd⟩

theorem not_stable (hr : D.rk E = 2) {L : Subobject E} (hL : IsDestabilising D E L) : ¬ IsStable D E := fun h => by
  have := h L (by simp [hL.1.1]) (by simp [hL.1.1, hr])
  norm_num [hL.1.1, hr] at this
  linarith [hL.2]

theorem destab_map {L : Subobject E} (hL : IsDestabilising D E L) {E' : C} (e : E ≅ E') :
    IsDestabilising D E' ((Subobject.map e.hom).obj L) := by
  have h : (Subobject.map e.hom).obj L = Subobject.mk (L.arrow ≫ e.hom) := by
    conv_lhs => rw [← Subobject.mk_arrow L]
    exact Subobject.map_mk _ _
  obtain ⟨h1, h2⟩ := lineSub_mk D (L.arrow ≫ e.hom) hL.1.1 (tf_of_mono D (cokernelCompIsIso _ _).hom hL.1.2)
  rw [h]
  refine ⟨h1, ?_⟩
  rw [← (iso_inv D e).2, h2]
  exact hL.2

/-- A section of the quotient by a saturated rank one subobject splits `E`. -/
theorem sum_of_section (hr : D.rk E = 2) {L : Subobject E} (hL : IsLineSub D E L) (s : cokernel L.arrow ⟶ E)
    (hs : s ≫ cokernel.π L.arrow = 𝟙 _) : IsSum D E := by
  have := (add_of_mono D L.arrow).1
  have := hL.1
  exact ⟨_, cokernel L.arrow, hL.1, by omega, ⟨(ShortComplex.Splitting.ofExactOfSection _ (ses_mono L.arrow).exact s hs
    (ses_mono L.arrow).mono_f).isoBinaryBiproduct⟩⟩

variable [HasExt.{w} C]

theorem split_of_extClass_zero {S : ShortComplex C} (hS : S.ShortExact)
    (h : (hS.extClass : Ext.{w} S.X₃ S.X₁ 1) = 0) : ∃ s : S.X₃ ⟶ S.X₂, s ≫ S.g = 𝟙 _ := by
  obtain ⟨x, hx⟩ := Ext.covariant_sequence_exact₃ S.X₃ hS (Ext.mk₀ (𝟙 S.X₃)) (zero_add 1)
    (by rw [h, Ext.comp_zero])
  obtain ⟨s, rfl⟩ := (Ext.mk₀_bijective _ _).2 x
  exact ⟨s, (Ext.mk₀_bijective _ _).1 (by rwa [← Ext.mk₀_comp_mk₀])⟩

/-- A monomorphism from a saturated rank one subobject of a bundle to a torsion free rank one object of no
larger degree is an isomorphism. -/
theorem iso_of_mono (hE : IsBundle.{w} D E) {L : Subobject E} (hL : IsLineSub D E L) {Q : C} (hQ : TorsionFree D Q)
    (hr : D.rk Q = 1) (f : (L : C) ⟶ Q) [Mono f] (hd : D.deg Q ≤ D.deg (L : C)) : IsIso f := by
  obtain ⟨h1, h2⟩ := add_of_mono D f
  have := hL.1
  have hT : D.rk (cokernel f) = 0 := by omega
  have := D.deg_nonneg_of_rk_zero _ hT
  have hx : ((ses_mono f).extClass : Ext.{w} (cokernel f) (L : C) 1) = 0 := by
    obtain ⟨x, hx⟩ := Ext.covariant_sequence_exact₁ _ (ses_mono L.arrow) (ses_mono f).extClass
      (hE.2 _ hT (by linarith) _) (zero_add 1)
    obtain ⟨g, rfl⟩ := (Ext.mk₀_bijective _ _).2 x
    rw [← hx, hL.2 _ g hT, Ext.mk₀_zero, Ext.zero_comp]
  obtain ⟨s, hs⟩ := split_of_extClass_zero (ses_mono f) hx
  dsimp only at s hs
  have : Epi f := epi_of_cokernel_π_eq_zero _
    (by rw [← Category.comp_id (cokernel.π f), ← hs, hQ _ s hT, zero_comp, comp_zero])
  exact isIso_of_mono_of_epi _

theorem nonsplit_of_not_sum (hr : D.rk E = 2) (hs : ¬ IsSum D E) {L : Subobject E}
    (hL : IsLineSub D E L) : IsNonsplit.{w} L := by
  refine ⟨ses_mono L.arrow, fun h => hs ?_⟩
  obtain ⟨s, h⟩ := split_of_extClass_zero (ses_mono L.arrow) h
  exact sum_of_section D hr hL s h

/-- Every other saturated rank one subobject has degree strictly less than `deg E - deg L`. -/
theorem deg_lt (hE : IsBundle.{w} D E) (hr : D.rk E = 2) (hs : ¬ IsSum D E) {L L' : Subobject E}
    (hL : IsLineSub D E L) (hL' : IsLineSub D E L') (hne : L' ≠ L) : D.deg (L' : C) < D.deg E - D.deg (L : C) := by
  let f := L'.arrow ≫ cokernel.π L.arrow
  have : Mono f := mono_of_ne_zero D (tf_of_mono D L'.arrow hE.1) hL.2 hL'.1 _ fun h => hne (by
    have h1 := le_of_zero h
    exact h1.antisymm (le_of_zero (zero_of_comp D (Subobject.ofLE _ _ h1) (by rw [hL.1, hL'.1]) _ (by simp) hL'.2)))
  obtain ⟨h1, h2⟩ := add_of_mono D L.arrow
  have := hL.1
  have := hL'.1
  have := (mono_le D f (by omega)).2
  by_contra h
  have := iso_of_mono D hE hL' hL.2 (by omega) f (by linarith)
  exact hs (sum_of_section D hr hL (inv f ≫ L'.arrow) (by simp [f]))

theorem not_sum (hE : IsBundle.{w} D E) (hr : D.rk E = 2) {L : Subobject E} (hL : IsDestabilising D E L)
    (hn : IsNonsplit.{w} L) : ¬ IsSum D E := by
  rintro ⟨A, B, hA, hB, ⟨e⟩⟩
  wlog h : D.deg B ≤ D.deg A generalizing A B
  · exact this B A hB hA (e ≪≫ biprod.braiding A B) (le_of_not_ge h)
  obtain ⟨hS, hne⟩ := hn
  have h1 := (iso_inv D e).2
  have h2 := D.deg_add _ (ShortComplex.Splitting.ofHasBinaryBiproduct A B).shortExact
  dsimp only at h2
  have := hL.2
  have := hL.1.1
  suffices ∃ r : E ⟶ (L : C), L.arrow ≫ r = 𝟙 _ by
    obtain ⟨r, hr⟩ := this
    have h := congrArg (·.comp (Ext.mk₀ r) (add_zero 1)) hS.extClass_comp
    simp [quotSeq, hr] at h
    exact hne (h.trans (Ext.zero_comp ..))
  by_cases h0 : L.arrow ≫ e.hom ≫ biprod.snd = 0
  · have hk : (L.arrow ≫ e.hom ≫ biprod.fst) ≫ biprod.inl ≫ e.inv = L.arrow := by
      rw [← cancel_mono e.hom]
      apply biprod.hom_ext <;> simp [h0]
    have := mono_of_mono_fac hk
    have hm := zero_of_comp D (L.arrow ≫ e.hom ≫ biprod.fst) (by omega) ((biprod.inl ≫ e.inv) ≫ cokernel.π L.arrow)
      (by rw [← Category.assoc, hk, cokernel.condition]) hL.1.2
    refine ⟨e.hom ≫ biprod.fst ≫ Abelian.monoLift L.arrow _ hm, ?_⟩
    rw [← cancel_mono L.arrow]
    simpa using hk
  · have hB' := tf_of_mono D (biprod.inr ≫ e.inv) hE.1
    have := mono_of_ne_zero D (tf_of_mono D L.arrow hE.1) hB' hL.1.1 _ h0
    have := iso_of_mono D hE hL.1 hB' hB (L.arrow ≫ e.hom ≫ biprod.snd) (by linarith)
    exact ⟨(e.hom ≫ biprod.snd) ≫ inv (L.arrow ≫ e.hom ≫ biprod.snd), by rw [← Category.assoc]; exact IsIso.hom_inv_id _⟩

end P426007

open P426007

theorem OMA.solution : type_of% @OMA.S_mo_426007.main := by
  intro C _ _ _ D E hE hr
  refine ⟨⟨fun ⟨h1, h2⟩ => ?_, fun ⟨L, hL, hn⟩ => ⟨not_stable D hr hL, not_sum D hE hr hL hn⟩⟩, fun h1 h2 => ?_⟩
  · obtain ⟨L, hL⟩ := exists_destab D hr h1
    exact ⟨L, hL, nonsplit_of_not_sum D hr h2 hL.1⟩
  · obtain ⟨L, hL⟩ := exists_destab D hr h1
    obtain ⟨hq, hd⟩ := add_of_mono D L.arrow
    have hlt := fun L' => deg_lt D hE hr h2 (L' := L') hL.1
    have hu : ∀ L', IsDestabilising D E L' → L' = L := fun L' hL' => by_contra fun hne => by
      have := hlt L' hL'.1 hne
      linarith [hL.2, hL'.2]
    refine ⟨L, hL, hu, nonsplit_of_not_sum D hr h2 hL.1, by have := hL.1.1; omega,
      by linarith [hL.2], fun F hF hFd => ?_, hlt, fun φ => hu _ (destab_map D hL φ), fun E' e => destab_map D hL e⟩
    obtain ⟨M, hM, hle, hMd⟩ := saturate D hr F hF
    rwa [hu M ⟨hM, hFd.trans hMd⟩] at hle

end
