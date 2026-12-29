import OMAStatements.S_mo_155219
import Mathlib

/-!
# A monomorphism of algebraic spaces to an affine scheme with nonschematic source

Question by user45795, https://mathoverflow.net/questions/155219.
See also the Stacks Project, https://stacks.math.columbia.edu/tag/0B89.
Formal statement by @chenyangsu. Counterexample and proof by @Cameron-Lyons.

The space is the étale sheaf image of one affine chart. To construct the chart,
take the rational balanced flows on the directed triangle. At vertex 0 the
outgoing weights must be nonnegative, and if both vanish then the incoming
weights must vanish too. Use coefficients in the field with eight elements.
Map the chart to the spectrum of the subring fixed by the simultaneous action
of rotation and Frobenius on the group algebra.

The self-pullback splits into the identity piece and two twisted pieces.
A transfer of small flows controls the identity piece even on nonreduced test
rings. The twisted pieces are the open obtained by inverting a strictly
positive monomial. If the image were a scheme, an affine neighborhood of a
boundary point would stay affine after extending the coefficient field.
The resulting open would give a table of fractions. The three rows require strict inequalities between
minimum incoming and outgoing weights, contradicting balance.
-/

/-! ## The étale sheaf image and its atlas -/

noncomputable section
namespace FlowSpace

universe u
open CategoryTheory Limits AlgebraicGeometry
open OMA.S_mo_155219

variable {U X V : Scheme.{u}} (f : U ⟶ X)

/-- The image in sheaves. -/
abbrev SieveImage := (Subfunctor.range (yoneda.map f)).sheafify Scheme.etaleTopology

abbrev Quot := (SieveImage f).toFunctor

abbrev toQuot : yoneda.obj U ⟶ Quot f :=
  Subfunctor.toRangeSheafify Scheme.etaleTopology (yoneda.map f)

abbrev emb : Quot f ⟶ yoneda.obj X := (SieveImage f).ι

theorem toQuot_emb : toQuot f ≫ emb f = yoneda.map f := rfl

theorem image_sheaf : Presieve.IsSheaf Scheme.etaleTopology (Quot f) := by
  have : Scheme.etaleTopology.{u}.Subcanonical :=
    GrothendieckTopology.Subcanonical.of_le (K := Scheme.fppfTopology)
      (Scheme.grothendieckTopology_monotone (P := @Etale)
        (Q := @Flat ⊓ @LocallyOfFinitePresentation) (fun _ _ _ h => ⟨inferInstance, inferInstance⟩))
  apply Subfunctor.sheafify_isSheaf
  exact GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _

theorem cancel_pb {C : Type*} [Category* C] {T A B D E : C}
    {i : T ⟶ A} {j : T ⟶ B} {a : A ⟶ D} {b : B ⟶ D} (m : D ⟶ E) [Mono m]
    (h : IsPullback i j (a ≫ m) (b ≫ m)) : IsPullback i j a b := by
  have he : i ≫ a = j ≫ b := by
    rw [← cancel_mono m, Category.assoc, Category.assoc]; exact h.w
  refine IsPullback.of_isLimit' ⟨he⟩ (PullbackCone.isLimitAux' _ ?_)
  intro s
  have e : s.fst ≫ a ≫ m = s.snd ≫ b ≫ m := by rw [← Category.assoc, s.condition, Category.assoc]
  refine ⟨h.lift s.fst s.snd e, h.lift_fst .., h.lift_snd .., ?_⟩
  intro r hr hs
  apply h.hom_ext
  · exact hr.trans (h.lift_fst ..).symm
  · exact hs.trans (h.lift_snd ..).symm

theorem rep_map {F : Scheme.{u}ᵒᵖ ⥤ Type u} (a : yoneda.obj U ⟶ F)
    (b : yoneda.obj V ⟶ F) (m : F ⟶ yoneda.obj X) [Mono m]
    {c : U ⟶ X} {d : V ⟶ X} (ha : a ≫ m = yoneda.map c) (hb : b ≫ m = yoneda.map d) :
    IsPullback (yoneda.map (pullback.fst c d)) (yoneda.map (pullback.snd c d)) a b := by
  apply cancel_pb m
  rw [ha, hb]
  exact yoneda.map_isPullback (IsPullback.of_hasPullback c d)

theorem image_diag :
    yoneda.relativelyRepresentable (Limits.diag (Quot f)) := by
  apply Functor.relativelyRepresentable.diag_of_map_from_obj
  intro A a B b
  obtain ⟨c, hc⟩ := yoneda.map_surjective (a ≫ emb f)
  obtain ⟨d, hd⟩ := yoneda.map_surjective (b ≫ emb f)
  exact ⟨_, _, _, rep_map a b (emb f) hc.symm hd.symm⟩

theorem local_factor {d : V ⟶ X} (hd : d ∈ (SieveImage f).obj (.op V)) :
    ∃ (E : Scheme.{u}) (e : E ⟶ V) (l : E ⟶ U),
      Etale e ∧ Surjective e ∧ e ≫ d = l ≫ f := by
  change (Subfunctor.range (yoneda.map f)).sieveOfSection d ∈
    Scheme.grothendieckTopology (@Etale) V at hd
  have hd := (Scheme.mem_grothendieckTopology_iff (P := @Etale) (X := V)).mp hd
  obtain ⟨𝒰, h⟩ := hd
  have hf (i : 𝒰.I₀) : ∃ l : 𝒰.X i ⟶ U, l ≫ f = 𝒰.f i ≫ d := h _ _ ⟨i⟩
  choose l hl using hf
  have : IsZariskiLocalAtSource (@Etale : MorphismProperty Scheme.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @Etale)
  have : Scheme.JointlySurjective (Scheme.precoverage (@Etale : MorphismProperty Scheme.{u})) :=
    Scheme.instJointlySurjectivePrecoverage (P := @Etale)
  refine ⟨_, Sigma.desc 𝒰.f, Sigma.desc l, IsZariskiLocalAtSource.sigmaDesc 𝒰.map_prop,
    ⟨fun x => ?_⟩, ?_⟩
  · obtain ⟨i, y, rfl⟩ := 𝒰.exists_eq x
    exact ⟨Sigma.ι 𝒰.X i y, by rw [← Scheme.Hom.comp_apply, Sigma.ι_desc]⟩
  · apply Sigma.hom_ext
    intro i
    simp only [Sigma.ι_desc_assoc, hl]

theorem pull_good (he : Etale (pullback.snd f f))
    {d : V ⟶ X} (hd : d ∈ (SieveImage f).obj (.op V)) :
    Etale (pullback.snd f d) ∧ Surjective (pullback.snd f d) := by
  obtain ⟨E,e,l,he',hs,hw⟩ := local_factor f hd
  have h := (IsPullback.of_hasPullback l (pullback.snd f f)).flip.paste_horiz
    (IsPullback.of_hasPullback f f)
  rw [← hw] at h
  have h' := h.of_right' (IsPullback.of_hasPullback f d)
  have : IsZariskiLocalAtTarget (@Etale : MorphismProperty Scheme.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtTarget _
  have : MorphismProperty.DescendsAlong (@Etale : MorphismProperty Scheme.{u})
      (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation) :=
    instDescendsAlongSchemeMinMorphismPropertySurjectiveFlatLocallyOfFinitePresentationOfQuasiCompactOfIsZariskiLocalAtTarget
      (@Etale)
  constructor
  · exact MorphismProperty.of_isPullback_of_descendsAlong
      (P := @Etale) (Q := @Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation)
      h'.flip ⟨⟨hs, inferInstance⟩, inferInstance⟩ (by infer_instance)
  · refine ⟨fun v => ?_⟩
    obtain ⟨y, rfl⟩ := e.surjective v
    exact ⟨(pullback.lift l e hw.symm) y, by rw [← Scheme.Hom.comp_apply, pullback.lift_snd]⟩

theorem image_atlas (he : Etale (pullback.snd f f)) : etaleSurjective.presheaf (toQuot f) := by
  change ((@Etale ⊓ @Surjective : MorphismProperty Scheme.{u}).relative yoneda) (toQuot f)
  have : MorphismProperty.RespectsIso (@Etale : MorphismProperty Scheme.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso (P := @Etale)
  have : MorphismProperty.RespectsIso (@Etale ⊓ @Surjective : MorphismProperty Scheme.{u}) :=
    MorphismProperty.RespectsIso.inf _ _
  apply MorphismProperty.relative.of_exists
  intro V b
  obtain ⟨d, hd⟩ := yoneda.map_surjective (b ≫ emb f)
  have hm : d ∈ (SieveImage f).obj (.op V) := by
    have eq := congrArg (fun r => r.app (.op V) (𝟙 V)) hd
    change 𝟙 V ≫ d = _ at eq
    rw [Category.id_comp] at eq
    rw [eq]
    exact (b.app (.op V) (𝟙 V)).property
  exact ⟨_, _, _, rep_map _ _ (emb f) (toQuot_emb f) hd.symm, pull_good f he hm⟩

theorem image_space (he : Etale (pullback.snd f f)) : IsAlgebraicSpace (Quot f) :=
  ⟨image_sheaf f, image_diag f, U, toQuot f, image_atlas f he⟩

theorem image_factor (he : Etale (pullback.snd f f)) (hr : (Quot f).IsRepresentable) :
    ∃ (Y : Scheme.{u}) (p : U ⟶ Y) (m : Y ⟶ X), Etale p ∧ Mono m ∧ p ≫ m = f := by
  let Y := (Quot f).reprX
  let e : yoneda.obj Y ≅ Quot f := (Quot f).representableBy.toIso
  obtain ⟨p, hp⟩ := yoneda.map_surjective (toQuot f ≫ e.inv)
  obtain ⟨m, hm⟩ := yoneda.map_surjective (e.hom ≫ emb f)
  have hpb : IsPullback (𝟙 _) (yoneda.map p) (toQuot f) e.hom :=
    IsPullback.of_horiz_isIso ⟨by rw [hp, Category.id_comp, Category.assoc, e.inv_hom_id,
      Category.comp_id]⟩
  have hat : etaleSurjective.presheaf (toQuot f) := by
    exact image_atlas f he
  refine ⟨Y, p, m, (hat.2 _ _ _ hpb).1, yoneda.mono_of_mono_map ?_, yoneda.map_injective ?_⟩
  · rw [hm]; infer_instance
  · rw [yoneda.map_comp, hp, hm, Category.assoc, e.inv_hom_id_assoc, toQuot_emb]

end FlowSpace
end

/-! ## Open pieces of the self-pullback -/

noncomputable section
namespace FlowSpace

universe u
open CategoryTheory Limits AlgebraicGeometry
open OMA.S_mo_155219

variable {U X A Z T : Scheme.{u}} {f : U ⟶ X}
  {a b : U ⟶ A} {q : A ⟶ Z}

theorem lift_open {P V : Scheme.{u}} (t : P ⟶ A) (w : P ⟶ A) (q : A ⟶ Z)
    [Etale q] (e : t ≫ q = w ≫ q)
    (l : V ⟶ P) [Mono l] (hl : l ≫ t = l ≫ w)
    (h : ∀ {D : Scheme.{u}} (d : D ⟶ P), d ≫ t = d ≫ w → ∃ x, x ≫ l = d) :
    IsOpenImmersion l := by
  let v := pullback.lift t w e
  have hd : IsPullback l (l ≫ t) v (pullback.diagonal q) := by
    have ww : l ≫ v = (l ≫ t) ≫ pullback.diagonal q := by
      apply pullback.hom_ext <;> simp [v, pullback.lift_fst, pullback.lift_snd, hl]
    refine IsPullback.of_isLimit' ⟨ww⟩ (PullbackCone.isLimitAux' _ ?_)
    intro s
    have h₁ : s.fst ≫ t = s.snd := by
      simpa [v, pullback.lift_fst, pullback.lift_snd] using congrArg (fun r => r ≫ pullback.fst q q) s.condition
    have h₂ : s.fst ≫ w = s.snd := by
      simpa [v, pullback.lift_fst, pullback.lift_snd] using congrArg (fun r => r ≫ pullback.snd q q) s.condition
    let x := (h s.fst (h₁.trans h₂.symm)).choose
    have hx : x ≫ l = s.fst := (h s.fst (h₁.trans h₂.symm)).choose_spec
    exact ⟨x, hx, by change x ≫ l ≫ t = s.snd; rw [← Category.assoc, hx, h₁], fun hr _ => (cancel_mono l).mp (hr.trans hx.symm)⟩
  exact MorphismProperty.of_isPullback (P := @IsOpenImmersion) hd.flip
    (inferInstanceAs (IsOpenImmersion (pullback.diagonal q)))

/-- One open piece of the kernel pair, cut out by agreement over an étale field. -/
def Piece (f : U ⟶ X) (a b : U ⟶ A) : Prop :=
  ∃ (V : Scheme.{u}) (i j : V ⟶ U), IsOpenImmersion j ∧ i ≫ f = j ≫ f ∧ i ≫ a = j ≫ b ∧
    ∀ {D : Scheme.{u}} (r s : D ⟶ U), r ≫ f = s ≫ f → r ≫ a = s ≫ b →
      ∃ l : D ⟶ V, l ≫ i = r ∧ l ≫ j = s

theorem piece_open (h : Piece f a b) (q : A ⟶ Z) [Etale q]
    (eq : pullback.fst f f ≫ a ≫ q = pullback.snd f f ≫ b ≫ q)
    {D : Scheme.{u}} (d : D ⟶ pullback f f)
    (ed : d ≫ pullback.fst f f ≫ a = d ≫ pullback.snd f f ≫ b) :
    ∃ (V : Scheme.{u}) (g : V ⟶ pullback f f),
     IsOpenImmersion g ∧ Etale (g ≫ pullback.snd f f) ∧ ∃ r, r ≫ g = d := by
  obtain ⟨V, i, j, hj, he, ha, hv⟩ := h
  let g := pullback.lift i j he
  have hg : Mono g := mono_of_mono_fac (pullback.lift_snd i j he)
  have lift (C : Scheme.{u}) (t : C ⟶ pullback f f)
      (ht : t ≫ pullback.fst f f ≫ a = t ≫ pullback.snd f f ≫ b) :
      ∃ r, r ≫ g = t := by
    obtain ⟨r,h₁,h₂⟩ := hv (t ≫ pullback.fst _ _) (t ≫ pullback.snd _ _)
      (by simp only [Category.assoc, pullback.condition]) (by simpa only [Category.assoc])
    refine ⟨r, ?_⟩
    apply pullback.hom_ext <;> simp only [g, Category.assoc, pullback.lift_fst, pullback.lift_snd,
      h₁, h₂]
  refine ⟨V,g,?_,?_,lift D d ed⟩
  · apply lift_open (pullback.fst f f ≫ a) (pullback.snd f f ≫ b) q (by simpa only [Category.assoc])
    · simpa only [g, ← Category.assoc, pullback.lift_fst, pullback.lift_snd] using ha
    · exact fun t h => lift _ t h
  · dsimp only [g]
    rw [pullback.lift_snd]
    infer_instance

theorem etale_self (f : U ⟶ X) (q : A ⟶ Z) [Etale q]
    (base : ∀ (a b : U ⟶ A), pullback.fst f f ≫ a ≫ q = pullback.snd f f ≫ b ≫ q)
    (parts : ∀ (L : Type u) [Field L] (r s : Spec (.of L) ⟶ U), r ≫ f = s ≫ f →
      ∃ (a b : U ⟶ A), r ≫ a = s ≫ b ∧ Piece f a b) :
    Etale (pullback.snd f f) := by
  let P := pullback f f
  have cov (x : P) : ∃ (V : Scheme.{u}) (g : V ⟶ P),
      IsOpenImmersion g ∧ Etale (g ≫ pullback.snd f f) ∧ ∃ y, g y = x := by
    let d := P.fromSpecResidueField x
    obtain ⟨a,b,hd,h⟩ := parts (P.residueField x) (d ≫ pullback.fst _ _)
      (d ≫ pullback.snd _ _) (by simp only [Category.assoc, pullback.condition])
    obtain ⟨V,g,hg,he,r,hr⟩ := piece_open h q (base a b) d (by simpa only [Category.assoc] using hd)
    let z : Spec (P.residueField x) := IsLocalRing.closedPoint _
    exact ⟨V,g,hg,he,r z, by rw [← Scheme.Hom.comp_apply, hr]; exact P.fromSpecResidueField_apply x z⟩
  choose V g hg hgg hcov using cov
  let 𝒰 : P.OpenCover := Scheme.Cover.mkOfCovers P V g (fun x => ⟨x, hcov x⟩) hg
  have : IsZariskiLocalAtSource (@Etale : MorphismProperty Scheme.{u}) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @Etale)
  exact IsZariskiLocalAtSource.of_openCover (P := @Etale) (f := pullback.snd f f) 𝒰 hgg

end FlowSpace
end

/-! ## Local fractions on an affine neighborhood -/

noncomputable section
namespace FlowSpace

universe u
open CategoryTheory Limits AlgebraicGeometry
open OMA.S_mo_155219

/-! Extract local fractions with simultaneous generic values. -/

abbrev sp {R S : Type u} [CommRing R] [CommRing S] (a : R →+* S) :
    Spec (.of S) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom a)

theorem sp_comp {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    (a : R →+* S) (b : S →+* T) : sp b ≫ sp a = sp (b.comp a) :=
  (Spec.map_comp (CommRingCat.ofHom a) (CommRingCat.ofHom b)).symm

theorem sp_inj {R S : Type u} [CommRing R] [CommRing S] {a b : R →+* S}
    (h : sp a = sp b) : a = b := congrArg CommRingCat.Hom.hom (Spec.map_injective h)

theorem sp_surj {R S : Type u} [CommRing R] [CommRing S] (f : Spec (.of S) ⟶ Spec (.of R)) :
    ∃ a : R →+* S, sp a = f := by
  obtain ⟨a,ha⟩ := Spec.map_surjective f
  exact ⟨a.hom, ha⟩

variable {B L : Type u} [CommRing B] [Field L] {P : Scheme.{u}} {H : P.Opens}

theorem loc_range (x : PrimeSpectrum B) :
    Set.range (sp (algebraMap B (Localization.AtPrime x.asIdeal))) =
      {y : PrimeSpectrum B | y ≤ x} := by
  change Set.range (PrimeSpectrum.comap (algebraMap B (Localization.AtPrime x.asIdeal))) = _
  rw [PrimeSpectrum.localization_comap_range (Localization.AtPrime x.asIdeal)
    x.asIdeal.primeCompl]
  ext y
  change Disjoint _ _ ↔ y.asIdeal ≤ x.asIdeal
  rw [Set.disjoint_left]
  exact ⟨fun h b hb => Classical.byContradiction fun h' => h h' hb, fun h b hb hy => hb (h hy)⟩

theorem fractions (x : PrimeSpectrum B) (r : Spec (.of B) ⟶ P)
    (a : B →+* L) (ha : Function.Injective a) (hh : IsAffineOpen H)
    (hx : r x ∈ H) (s : Γ(P,H)) :
    ∃ (n d : B) (t : Γ(P,H) →+* L), d ∉ x.asIdeal ∧
      (∀ y : PrimeSpectrum B, y ≤ x → (n ∉ y.asIdeal ↔ r y ∈ P.basicOpen s)) ∧
      sp t ≫ hh.fromSpec = sp a ≫ r ∧ t s * a d = a n := by
  let R := Localization.AtPrime x.asIdeal
  let j := algebraMap B R
  have hi : Set.range (sp j ≫ r) ⊆ Set.range hh.fromSpec := by
    rw [hh.range_fromSpec]
    rintro _ ⟨y, rfl⟩
    rw [Scheme.Hom.comp_apply]
    have hh' : @LE.le (PrimeSpectrum B) _ (sp j y) x := by
      have h' : sp j y ∈ Set.range (sp j) := ⟨y, rfl⟩
      rw [show Set.range (sp j) = _ from loc_range x] at h'
      exact h'
    exact ((PrimeSpectrum.le_iff_specializes (R := B) _ _).mp hh').mem_open (r ⁻¹ᵁ H).isOpen hx
  obtain ⟨p, hp⟩ := sp_surj (IsOpenImmersion.lift hh.fromSpec (sp j ≫ r) hi)
  have hw : sp p ≫ hh.fromSpec = sp j ≫ r :=
    hp ▸ IsOpenImmersion.lift_fac _ _ hi
  obtain ⟨⟨n,d⟩, hn⟩ := IsLocalization.surj x.asIdeal.primeCompl (p s)
  change p s * j d = j n at hn
  have hg (z : x.asIdeal.primeCompl) : IsUnit (a z) :=
    isUnit_iff_ne_zero.mpr (fun e => z.2 ((ha (e.trans (map_zero a).symm)).symm ▸ x.asIdeal.zero_mem))
  let l : R →+* L := IsLocalization.lift hg
  have hl : l.comp j = a := IsLocalization.lift_comp hg
  refine ⟨n,d,l.comp p,d.2,?_,?_,?_⟩
  · intro y hy
    obtain ⟨z,rfl⟩ : y ∈ Set.range (sp j) := by rw [show Set.range (sp j) = _ from loc_range x]; exact hy
    rw [← Scheme.Hom.comp_apply, ← hw, Scheme.Hom.comp_apply]
    change j n ∉ z.asIdeal ↔ sp p z ∈ hh.fromSpec ⁻¹ᵁ P.basicOpen s
    rw [hh.fromSpec_preimage_basicOpen, ← hn]
    change _ ↔ p s ∉ z.asIdeal
    have hd : j d ∉ z.asIdeal := fun hz => d.2 (hy hz)
    rw [z.isPrime.mul_mem_iff_mem_or_mem, or_iff_left hd]
  · rw [← sp_comp, Category.assoc, hw, ← Category.assoc, sp_comp, hl]
  · have e (b : B) : l (j b) = a b := DFunLike.congr_fun hl b
    simpa only [RingHom.comp_apply, map_mul, e] using congrArg l hn

/-- Simultaneous local fractions forced by a common affine neighbourhood. -/
structure Fractions {ι : Type} (z : PrimeSpectrum B) (c : B) (a : ι → B →+* L) where
  n : ι → ι → B
  d : ι → ι → B
  dn : ∀ i j, d i j ∉ z.asIdeal
  diag : ∀ i, n i i ∉ z.asIdeal
  off : ∀ i j, j ≠ i → ∀ y : PrimeSpectrum B, y ≤ z → c ∈ y.asIdeal → n i j ∈ y.asIdeal
  common : ∀ i j k, a j (n i j) * a k (d i k) = a k (n i k) * a j (d i j)

theorem extract {ι : Type} (z : PrimeSpectrum B) (c : B)
    (a : ι → B →+* L) (inj : ∀ i, Function.Injective (a i)) (hh : IsAffineOpen H)
    (r : ι → (Spec (.of B) ⟶ P)) (hr : ∀ i, r i z ∈ H) (ho : ∀ i, IsOpenMap (r i))
    (he : ∀ i j, sp (a i) ≫ r i = sp (a j) ≫ r j)
    (sep : ∀ i j, j ≠ i → ∀ y : PrimeSpectrum B, c ∈ y.asIdeal → r j y ∉ Set.range (r i)) :
    Nonempty (Fractions z c a) := by
  have hs (i : ι) : ∃ s : Γ(P,H), P.basicOpen s ≤
      (⟨Set.range (r i), (ho i).isOpen_range⟩ : P.Opens) ∧ r i z ∈ P.basicOpen s :=
    hh.exists_basicOpen_le (V := ⟨Set.range (r i), (ho i).isOpen_range⟩) ⟨r i z, z, rfl⟩ (hr i)
  choose s hs hz using hs
  choose n d t hd hm hw ht using fun i j => fractions z (r j) (a j) (inj j) hh (hr j) (s i)
  refine ⟨⟨n,d,hd,fun i => (hm i i z le_rfl).mpr (hz i), ?_, ?_⟩⟩
  · intro i j hj y hy h
    by_contra hy'
    exact sep i j hj y h (hs i ((hm i j y hy).mp hy'))
  · intro i j k
    have e : t i j = t i k := sp_inj ((cancel_mono hh.fromSpec).mp
      ((hw i j).trans ((he j k).trans (hw i k).symm)))
    rw [← ht i j, ← ht i k, e, mul_right_comm]

theorem prevent {ι : Type} {A Z X Y : Scheme.{u}} [IsAffine A] [IsAffine Z]
    (z : PrimeSpectrum B) (c : B) (a : ι → B →+* L) (ha : ∀ i, Function.Injective (a i))
    (f : Spec (.of B) ⟶ X) (e : ι → (Spec (.of B) ⟶ A))
    (q : A ⟶ Z) [Etale q] (base : X ⟶ Z) (hq : ∀ i, f ≫ base = e i ≫ q)
    (hf : ∀ i j, sp (a i) ≫ f = sp (a j) ≫ f)
    (he : ∀ i j, sp (a i) ≫ e i = sp (a j) ≫ e j)
    (sep : ∀ i j, j ≠ i → ∀ {D : Type u} [Field D] (r s : B →+* D),
      sp r ≫ f = sp s ≫ f → sp r ≫ e j = sp s ≫ e i → r c ≠ 0)
    (p : Spec (.of B) ⟶ Y) (m : Y ⟶ X) [Etale p] [Mono m] (hp : p ≫ m = f) :
    Nonempty (Fractions z c a) := by
  let b := m ≫ base
  let P := pullback b q
  let r (i : ι) : Spec (.of B) ⟶ P :=
    pullback.lift p (e i) (by dsimp only [b]; rw [← Category.assoc, hp, hq])
  have ep (i : ι) : r i ≫ pullback.fst b q = p := pullback.lift_fst ..
  have ea (i : ι) : r i ≫ pullback.snd b q = e i := pullback.lift_snd ..
  obtain ⟨H,hH,hz,_⟩ := exists_isAffineOpen_mem_and_subset (X := Y) (x := p z)
    (U := ⊤) (by trivial)
  have : IsAffineHom (pullback.fst b q) := MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsAffineHom)
    (IsPullback.of_hasPullback b q).flip (inferInstanceAs (IsAffineHom q))
  refine extract z c a ha (hH.preimage (pullback.fst b q)) r ?_ ?_ ?_ ?_
  · intro i
    change pullback.fst b q (r i z) ∈ H
    rwa [← Scheme.Hom.comp_apply (r i) (pullback.fst b q) z, ep]
  · intro i
    have : Etale (r i ≫ pullback.fst b q) := (ep i).symm ▸ ‹Etale p›
    have : Etale (r i) := Etale.of_comp (r i) (pullback.fst b q)
    exact (r i).isOpenMap
  · intro i j
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, ep, ep, ← cancel_mono m, Category.assoc, Category.assoc,
        hp, hf]
    · rw [Category.assoc, Category.assoc, ea, ea, he]
  · rintro i j h y hy ⟨w,hw⟩
    obtain ⟨u,hu,_⟩ := Scheme.Pullback.exists_preimage_pullback (f := r j) (g := r i) y w hw.symm
    let Q := pullback (r j) (r i)
    let d := Q.fromSpecResidueField u
    obtain ⟨v,hv⟩ := sp_surj (d ≫ pullback.fst (r j) (r i))
    obtain ⟨t,ht⟩ := sp_surj (d ≫ pullback.snd (r j) (r i))
    have ee : sp v ≫ r j = sp t ≫ r i := by
      erw [hv, ht, Category.assoc d (pullback.fst (r j) (r i)),
        Category.assoc d (pullback.snd (r j) (r i)), pullback.condition]
    apply sep i j h v t
    · rw [← hp, ← ep j, ← Category.assoc, ← Category.assoc, ee]
      rw [ep j, Category.assoc (sp t) (r i), ep i, Category.assoc]
    · rw [← ea j, ← ea i, ← Category.assoc, ← Category.assoc, ee]
    · let z' : PrimeSpectrum (Q.residueField u) := IsLocalRing.closedPoint _
      have hzy : sp v z' = y := by
        erw [hv, Scheme.Hom.comp_apply, show d z' = u from Q.fromSpecResidueField_apply u z', hu]
      have hh : v c ∈ z'.asIdeal := by
        change c ∈ (PrimeSpectrum.comap v z').asIdeal
        change c ∈ (sp v z' : PrimeSpectrum B).asIdeal
        rwa [hzy]
      rw [Ideal.eq_bot_of_prime z'.asIdeal] at hh
      exact hh

end FlowSpace
end

/-! ## A criterion in terms of commutative rings -/

noncomputable section
namespace FlowSpace

universe u
open CategoryTheory Limits AlgebraicGeometry
open OMA.S_mo_155219

variable {B R F K L T : Type u} [CommRing B] [CommRing R] [CommRing F] [CommRing K]
  [CommRing L] [CommRing T]

def fromRing (D : Scheme.{u}) (r : B →+* Γ(D,⊤)) : D ⟶ Spec (.of B) :=
  (ΓSpec.adjunction.homEquiv D (.op (.of B))) (CommRingCat.ofHom r).op

theorem fromRing_surj {D : Scheme.{u}} (r : D ⟶ Spec (.of B)) :
    ∃ h : B →+* Γ(D,⊤), fromRing D h = r := by
  obtain ⟨h,hh⟩ := (ΓSpec.adjunction.homEquiv D (.op (.of B))).surjective r
  exact ⟨h.unop.hom, hh⟩

theorem fromRing_inj {D : Scheme.{u}} {r s : B →+* Γ(D,⊤)}
    (h : fromRing D r = fromRing D s) : r = s := by
  have hh := (ΓSpec.adjunction.homEquiv D (.op (.of B))).injective h
  exact congrArg (fun f => f.unop.hom) hh

theorem fromRing_comp {D : Scheme.{u}} (r : B →+* Γ(D,⊤)) (f : R →+* B) :
    fromRing D r ≫ sp f = fromRing D (r.comp f) :=
  (ΓSpec.adjunction.homEquiv_naturality_right (CommRingCat.ofHom r).op
    (CommRingCat.ofHom f).op).symm

def RingPiece (f : R →+* B) (a b : K →+* B) (i j : B →+* T) : Prop :=
  IsOpenImmersion (sp j) ∧ i.comp f = j.comp f ∧ i.comp a = j.comp b ∧
    ∀ {D : Type u} [CommRing D] (r s : B →+* D), r.comp f = s.comp f → r.comp a = s.comp b →
      ∃ l : T →+* D, l.comp i = r ∧ l.comp j = s

theorem piece_of_ring {f : R →+* B} {a b : K →+* B} {i j : B →+* T}
    (h : RingPiece f a b i j) : Piece (sp f) (sp a) (sp b) := by
  refine ⟨_, sp i, sp j, h.1, by rw [sp_comp, sp_comp, h.2.1],
    by rw [sp_comp, sp_comp, h.2.2.1], ?_⟩
  intro D r s
  obtain ⟨r,rfl⟩ := fromRing_surj r
  obtain ⟨s,rfl⟩ := fromRing_surj s
  simp only [fromRing_comp]
  intro h₁ h₂
  obtain ⟨l, hl, hl'⟩ := h.2.2.2 r s (fromRing_inj h₁) (fromRing_inj h₂)
  exact ⟨fromRing D l, by rw [fromRing_comp, hl], by rw [fromRing_comp, hl']⟩

theorem etale_ring (f : R →+* B) (q : F →+* K) [Etale (sp q)]
    (initial : ∀ (D : Type u) [CommRing D], Subsingleton (F →+* D))
    (parts : ∀ {D : Type u} [Field D] (r s : B →+* D), r.comp f = s.comp f →
      ∃ (a b : K →+* B), r.comp a = s.comp b ∧ Piece (sp f) (sp a) (sp b)) :
    Etale (pullback.snd (sp f) (sp f)) := by
  apply etale_self (sp f) (sp q)
  · intro a b
    obtain ⟨r,hr⟩ := fromRing_surj (pullback.fst (sp f) (sp f) ≫ a ≫ sp q)
    obtain ⟨s,hs⟩ := fromRing_surj (pullback.snd (sp f) (sp f) ≫ b ≫ sp q)
    rw [← hr, ← hs, (initial _).elim r s]
  · intro D _ r s
    obtain ⟨r,rfl⟩ := sp_surj r
    obtain ⟨s,rfl⟩ := sp_surj s
    rw [sp_comp, sp_comp]
    intro h
    obtain ⟨a,b,he,hp⟩ := parts r s (sp_inj h)
    exact ⟨sp a, sp b, by rw [sp_comp, sp_comp, he], hp⟩

def AssertAll : Prop := ∀ (Y : Scheme.{u}ᵒᵖ ⥤ Type u) (X : Scheme.{u}) (f : Y ⟶ yoneda.obj X),
    IsAlgebraicSpace Y → Mono f → Y.IsRepresentable

/-- The scheme-theoretic obstruction expressed using only ring maps and a field of fractions. -/
theorem obstruction {ι : Type} {J : Type u} [Field J]
    (f : R →+* B) (q : F →+* K) [Etale (sp q)] (base : F →+* R)
    (initial : ∀ (D : Type u) [CommRing D], Subsingleton (F →+* D))
    (parts : ∀ {D : Type u} [Field D] (r s : B →+* D), r.comp f = s.comp f →
      ∃ (a b : K →+* B), r.comp a = s.comp b ∧ Piece (sp f) (sp a) (sp b))
    (z : PrimeSpectrum B) (c : B) (a : ι → B →+* J) (ha : ∀ i, Function.Injective (a i))
    (e : ι → K →+* B)
    (hf : ∀ i j, (a i).comp f = (a j).comp f)
    (he : ∀ i j, (a i).comp (e i) = (a j).comp (e j))
    (sep : ∀ i j, j ≠ i → ∀ {D : Type u} [Field D] (r s : B →+* D),
      r.comp f = s.comp f → r.comp (e j) = s.comp (e i) → r c ≠ 0)
    (impossible : Fractions z c a → False) : ¬ AssertAll.{u} := by
  intro h
  have hE := etale_ring f q initial parts
  obtain ⟨Y,p,m,hp,hm,hpm⟩ := image_factor (sp f) hE
    (h _ _ (emb (sp f)) (image_space (sp f) hE) (by infer_instance))
  apply (prevent z c a ha (sp f) (fun i => sp (e i)) (sp q) (sp base) ?_ ?_ ?_ ?_
    p m hpm).elim impossible
  · intro i; rw [sp_comp, sp_comp, (initial B).elim (f.comp base) ((e i).comp q)]
  · intro i j; rw [sp_comp, sp_comp, hf]
  · intro i j; rw [sp_comp, sp_comp, he]
  · intro i j hji D _ r s
    rw [sp_comp, sp_comp, sp_comp, sp_comp]
    exact fun e₁ e₂ => sep i j hji r s (sp_inj e₁) (sp_inj e₂)

end FlowSpace
end

/-! ## Balanced flows, the transfer argument and localization -/

noncomputable section
namespace FlowSpace

universe u

/-- Coordinates (a,b,c,d) give outgoing pairs (a+d,c), (b+d,a), (c+d,b).
Their sums agree with the respective incoming sums. -/
abbrev M := ℚ × ℚ × ℚ × ℚ
abbrev I := Fin 3
def X0 : M →+ ℚ where
  toFun w := w.1 + w.2.2.2
  map_zero' := by simp
  map_add' := by intro a b; simp; ring
def Y0 : M →+ ℚ where
  toFun w := w.2.2.1
  map_zero' := rfl
  map_add' := by intros; rfl

def turn : M →+ M where
  toFun w := (w.2.2.1, w.1, w.2.1, w.2.2.2)
  map_zero' := rfl
  map_add' := by intros; rfl

theorem turn3 (w : M) : turn (turn (turn w)) = w := rfl

def Good (w : M) : Prop :=
  0 ≤ w.1 ∧ 0 ≤ w.2.1 ∧ 0 ≤ w.2.2.1 ∧ 0 ≤ w.1 + w.2.2.2 ∧
    0 ≤ w.2.1 + w.2.2.2 ∧ 0 ≤ w.2.2.1 + w.2.2.2

theorem Good.turn {w : M} (h : Good w) : Good (FlowSpace.turn w) :=
  ⟨h.2.2.1,h.1,h.2.1,h.2.2.2.2.2,h.2.2.2.1,h.2.2.2.2.1⟩

def cone : AddSubmonoid M where
  carrier := {w | 0 ≤ X0 w ∧ 0 ≤ Y0 w ∧ (X0 w = 0 → Y0 w = 0 → w.2.2.2 = 0)}
  zero_mem' := by simp
  add_mem' := by
    rintro a b ⟨ha,hb,hc⟩ ⟨hd,he,hf⟩
    change 0 ≤ X0 (a+b) ∧ 0 ≤ Y0 (a+b) ∧ _
    rw [map_add,map_add]
    refine ⟨add_nonneg ha hd, add_nonneg hb he, ?_⟩
    intro h k
    change a.2.2.2 + b.2.2.2 = 0
    rw [hc (by linarith) (by linarith),hf (by linarith) (by linarith),add_zero]

theorem Good.mem {w : M} (h : Good w) : w ∈ cone := by
  refine ⟨h.2.2.2.1,h.2.2.1, ?_⟩
  change w.1 + w.2.2.2 = 0 → w.2.2.1 = 0 → w.2.2.2 = 0
  intro a b
  linarith [h.1,h.2.2.2.2.2]

theorem cone_pos {v : M} (a : 0 ≤ X0 v) (b : 0 ≤ Y0 v)
    (c : 0 < X0 v + Y0 v) : v ∈ cone :=
  ⟨a, b, fun x y => False.elim (by linarith)⟩

def allOnes : M := (1,1,1,0)

theorem allGood : Good allOnes := by norm_num [Good,allOnes]

abbrev B (K : Type u) [Field K] := AddMonoidAlgebra K cone
abbrev T (K : Type u) [Field K] := AddMonoidAlgebra K M

open AddMonoidAlgebra
variable (K : Type u) [Field K]

def inc : B K →+* T K := mapDomainRingHom K cone.subtype
def scalar : K →+* B K := singleZeroRingHom

def atom (v : M) (h : v ∈ cone) : B K := single ⟨v,h⟩ 1

theorem atom_zero : atom K 0 cone.zero_mem = 1 := rfl

theorem atom_mul {x y z : M} (hx : x ∈ cone) (hy : y ∈ cone)
    (hz : z ∈ cone) (e : x+y=z) :
    atom K x hx * atom K y hy = atom K z hz := by
  subst z
  unfold atom
  rw [single_mul_single,one_mul]
  rfl

theorem atom_unit {x : M} (h : x ∈ cone) (h' : -x ∈ cone) : IsUnit (atom K x h) :=
  isUnit_iff_exists_inv.mpr ⟨_, (atom_mul K h h' cone.zero_mem (add_neg_cancel x)).trans (atom_zero K)⟩

theorem inc_atom (x : M) (h : x ∈ cone) : inc K (atom K x h) = single x 1 := by
  simp [inc, atom]
theorem inc_scalar (a : K) : inc K (scalar K a) = single 0 a := by
  simp [inc, scalar]

theorem inc_inj : Function.Injective (inc K) := by
  exact mapDomain_injective (f := cone.subtype) Subtype.val_injective

def centre : B K := atom K allOnes allGood.mem

variable {K} {D : Type u} [CommRing D]

theorem expand_maps {r s : B K →+* D}
    (h : r.comp (scalar K) = s.comp (scalar K))
    (hm : ∀ (v : M) (hv : v ∈ cone), r (atom K v hv) = s (atom K v hv)) :
    r = s := by
  apply AddMonoidAlgebra.ringHom_ext
  · exact RingHom.congr_fun h
  · intro v
    exact hm v.val v.property

def Agree (r s : B K →+* D) : Prop :=
  ∀ (v : M) (h : Good v), r (atom K v h.mem) = s (atom K v h.mem)

theorem slide (r s : B K →+* D) (ag : Agree r s)
    {v a x y : M} (hv : v ∈ cone) (ha : Good a) (hx : Good x) (hy : Good y)
    (hv' : ∀ i : ℕ, a-y + i • (x-y) ∈ cone)
    (n : ℕ) (eq : v = a + n • (x-y) + a) :
    r (atom K v hv) = s (atom K v hv) := by
  let d (i : ℕ) := a-y + i • (x-y)
  let b (i : ℕ) := atom K (d i) (hv' i)
  let u (i : ℕ) := b i * atom K y hy.mem
  have u0 : u 0 = atom K a ha.mem := atom_mul K (hv' 0) hy.mem ha.mem (by simp)
  have us (i : ℕ) : u (i+1) = b i * atom K x hx.mem := by
    have hh : d (i+1) + y = d i + x := by unfold d; rw [succ_nsmul]; abel
    have hyi := cone.add_mem (hv' (i+1)) hy.mem
    exact (atom_mul K (hv' (i+1)) hy.mem hyi rfl).trans
      (atom_mul K (hv' i) hx.mem hyi hh.symm).symm
  have step (i j : ℕ) : r (u (i+1)) * s (u j) = r (u i) * s (u (j+1)) := by
    rw [us i, us j]
    change r (b i * _) * s (b j * atom K y hy.mem) =
      r (b i * atom K y hy.mem) * s (b j * _)
    rw [map_mul,map_mul,map_mul,map_mul,ag x hx,ag y hy]
    ac_rfl
  have across (i j : ℕ) : r (u i) * s (u j) = r (u 0) * s (u (i+j)) := by
    induction i generalizing j with
    | zero => simp
    | succ i ih => rw [step, ih, Nat.succ_add, Nat.add_succ]
  have hu : u n * u 0 = atom K v hv := by
    rw [u0]
    have h₁ := cone.add_mem (hv' n) hy.mem
    exact (congrArg (· * atom K a ha.mem) (atom_mul K (hv' n) hy.mem h₁ rfl)).trans
      (atom_mul K h₁ ha.mem hv (by rw [eq]; abel))
  have he : r (u 0) = s (u 0) := by rw [u0, ag a ha]
  rw [←hu,map_mul r (u n) (u 0),map_mul s (u n) (u 0),he,across,Nat.add_zero,he,mul_comm]

theorem tiny (t d : ℚ) (ht : 0 < t) :
    ∃ n : ℕ, 0 < (n : ℚ) ∧ -t < d/n ∧ d/n < t := by
  obtain ⟨n, hn⟩ := exists_nat_gt (|d| / t)
  have hn' := lt_of_le_of_lt (div_nonneg (abs_nonneg d) ht.le) hn
  have hu := (div_lt_iff₀ ht).mp hn
  refine ⟨n, hn', (lt_div_iff₀ hn').mpr ?_, (div_lt_iff₀ hn').mpr ?_⟩
  · linarith [neg_le_abs d]
  · linarith [le_abs_self d]

set_option maxHeartbeats 900000 in
theorem agree_pos (r s : B K →+* D) (ag : Agree r s)
    (v : M) (hv : v ∈ cone) (hp : 0 < X0 v + Y0 v) :
    r (atom K v hv) = s (atom K v hv) := by
  obtain ⟨A,L,C,d⟩ := v
  let P := A + d
  change 0 < P + C at hp
  have hP : 0 ≤ P := hv.1
  have hC : 0 ≤ C := hv.2.1
  let t := (P+C)/8
  have ht : 0 < t := by unfold t; linarith
  obtain ⟨n,hn,h₁,h₂⟩ := tiny t d ht
  let b := 2*t + |L/n|
  have hb : 2*t ≤ b := le_add_of_nonneg_right (abs_nonneg _)
  have hb' : 2*t ≤ b + L/n := by unfold b; linarith [neg_le_abs (L/(n:ℚ))]
  let a : M := (P/2,0,C/2,0)
  let y : M := (t, b, C/4, P/4-t)
  let x : M := (t-d/n, b+L/n, C/4, P/4-t+d/n)
  have ha : Good a := by simp [Good,a,div_nonneg hP,div_nonneg hC]
  have hy : Good y := by
    change 0 ≤ t ∧ 0 ≤ b ∧ 0 ≤ C/4 ∧ 0 ≤ t + (P/4-t) ∧
      0 ≤ b + (P/4-t) ∧ 0 ≤ C/4 + (P/4-t)
    unfold t at *
    exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩
  have hx : Good x := by
    change 0 ≤ t-d/n ∧ 0 ≤ b+L/n ∧ 0 ≤ C/4 ∧ 0 ≤ t-d/n + (P/4-t+d/n) ∧
      0 ≤ b+L/n + (P/4-t+d/n) ∧ 0 ≤ C/4 + (P/4-t+d/n)
    unfold t at *
    exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩
  refine slide r s ag hv ha hx hy ?_ n ?_
  · intro i
    have e1 : X0 x = X0 y := by simp [X0,x,y]
    have e2 : Y0 x = Y0 y := rfl
    apply cone_pos <;> simp only [map_add,map_sub,map_nsmul,e1,e2,sub_self,smul_zero,add_zero]
    all_goals simp only [X0,Y0,a,y,AddMonoidHom.coe_mk,ZeroHom.coe_mk]; linarith
  · have hn0 := hn.ne'
    ext <;> simp [a,x,y,P,nsmul_eq_mul] <;> field_simp
    ring

theorem equal_maps {r s : B K →+* D} (ag : Agree r s)
    (h : r.comp (scalar K) = s.comp (scalar K)) : r = s := by
  apply expand_maps h
  intro v hv
  by_cases e : 0 < X0 v + Y0 v
  · exact agree_pos r s ag v hv e
  have hx : X0 v = 0 := by linarith [hv.1,hv.2.1]
  have hy : Y0 v = 0 := by linarith [hv.1,hv.2.1]
  have hz := hv.2.2 hx hy
  have hw : v.1 = 0 := by change v.1 + v.2.2.2 = 0 at hx; linarith
  change v.2.2.1 = 0 at hy
  rcases le_total 0 v.2.1 with hl|hl
  · exact ag v (by simp [Good, hw, hy, hz, hl])
  have g : Good (-v) := by simp [Good, hw, hy, hz, hl]
  have inv := atom_mul K g.mem hv cone.zero_mem (neg_add_cancel v)
  apply ((atom_unit K g.mem (by simpa)).map s).mul_left_cancel
  rw [← ag _ g, ← map_mul, inv, atom_zero,map_one,ag _ g,← map_mul,inv,atom_zero,map_one]

open AlgebraicGeometry

theorem good_shift (v : M) : ∃ n : ℕ, Good (v + n • allOnes) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (|v.1| + |v.2.1| + |v.2.2.1| + |v.2.2.2|)
  refine ⟨n, ?_⟩
  simp only [Good, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    allOnes]
  simp only [nsmul_eq_mul,mul_one,mul_zero, add_zero]
  have ha := abs_nonneg v.1
  have hb := abs_nonneg v.2.1
  have hc := abs_nonneg v.2.2.1
  have hd := abs_nonneg v.2.2.2
  have ha' := neg_le_abs v.1
  have hb' := neg_le_abs v.2.1
  have hc' := neg_le_abs v.2.2.1
  have hd' := neg_le_abs v.2.2.2
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩

theorem mon_unit (K : Type u) [Field K] (v : M) : IsUnit (single v (1:K)) := by
  refine isUnit_iff_exists_inv.mpr ⟨single (-v) 1,?_⟩
  rw [single_mul_single,one_mul,add_neg_cancel]; rfl

theorem loc_aux (z : T K) : ∃ (n : ℕ) (a : B K),
    z * inc K (centre K) ^ n = inc K a := by
  induction z using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨0,0,by simp⟩
  | add x y hx hy =>
    obtain ⟨n,a,ha⟩ := hx
    obtain ⟨m,b,hb⟩ := hy
    refine ⟨n+m,a*centre K ^ m + b*centre K ^ n, ?_⟩
    rw [map_add,map_mul,map_mul,map_pow,map_pow,←ha,←hb,pow_add]; ring
  | single v k =>
    obtain ⟨n,h⟩ := good_shift v
    refine ⟨n, single ⟨_,h.mem⟩ k, ?_⟩
    simp [centre, single_pow, single_mul_single, inc, atom]

theorem localizes (K : Type u) [Field K] :
    let _ := (inc K).toAlgebra
    IsLocalization.Away (centre K) (T K) := by
  let _ := (inc K).toAlgebra
  apply IsLocalization.Away.mk
  · change IsUnit (inc K (atom K allOnes allGood.mem))
    rw [inc_atom]
    exact mon_unit K _
  · exact loc_aux
  · intro a b h
    exact ⟨0, by rw [inc_inj K h]⟩

theorem inc_open (K : Type u) [Field K] : IsOpenImmersion (sp (inc K)) := by
  let _ := (inc K).toAlgebra
  have : IsLocalization.Away (centre K) (T K) := localizes K
  exact IsOpenImmersion.of_isLocalization (S := T K) (centre K)

theorem extend (s : B K →+* D) (hs : IsUnit (s (centre K))) :
    ∃ l : T K →+* D, l.comp (inc K) = s := by
  let _ := (inc K).toAlgebra
  have : IsLocalization.Away (centre K) (T K) := localizes K
  refine ⟨IsLocalization.Away.lift (centre K) hs, ?_⟩
  exact RingHom.ext fun x => IsLocalization.Away.lift_eq (S := T K) (centre K) hs x

end FlowSpace
end

/-! ## Frobenius and rotation separate the three pieces -/

noncomputable section
namespace FlowSpace

universe u

structure Spin (K : Type u) [Field K] where
  σ : K →+* K
  cube : ∀ x, σ (σ (σ x)) = x
  sq : ∀ x, σ x = x^2
  α : K
  ne : α ≠ σ α

open AddMonoidAlgebra
variable {K : Type u} [Field K] (s : Spin K)

namespace Spin

theorem ne₂ : s.α ≠ s.σ (s.σ s.α) := by
  intro h
  have h' := congrArg s.σ h
  rw [s.cube] at h'
  exact s.ne h'.symm

def tau : T K →+* T K := (mapDomainRingHom K turn).comp (mapRingHom M s.σ)

theorem action (v : M) (x : K) : s.tau (single v x) = single (turn v) (s.σ x) := by
  simp [tau]

theorem order_three (f : T K) : s.tau (s.tau (s.tau f)) = f := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g a b => simp only [map_add, a, b]
  | single v x => rw [action,action,action,turn3,s.cube]

theorem tau_inj : Function.Injective s.tau := by
  intro x y e
  exact (s.order_three x).symm.trans ((congrArg (fun v => s.tau (s.tau v)) e).trans
    (s.order_three y))

def R : Subring (B K) := (s.tau.comp (inc K)).eqLocus (inc K)
def f : s.R →+* B K := s.R.subtype

theorem fixed (v : s.R) : s.tau (inc K (s.f v)) = inc K (s.f v) := v.property

theorem base_map {F : Type u} [Field F] (q : F →+* K)
    (init : ∀ (D : Type u) [CommRing D], Subsingleton (F →+* D)) :
    Nonempty (F →+* s.R) := by
  refine ⟨((scalar K).comp q).codRestrict s.R ?_⟩
  intro x
  exact RingHom.congr_fun ((init (T K)).elim
    (s.tau.comp ((inc K).comp ((scalar K).comp q))) ((inc K).comp ((scalar K).comp q))) x

def Triple (x y z : B K) : Prop :=
  s.tau (inc K x) = inc K y ∧ s.tau (inc K y) = inc K z ∧ s.tau (inc K z) = inc K x

theorem cyclic {x y z : B K} (h : s.Triple x y z) : s.Triple y z x :=
  ⟨h.2.1,h.2.2,h.1⟩

theorem triple_scalar (b : K) :
    s.Triple (scalar K b) (scalar K (s.σ b)) (scalar K (s.σ (s.σ b))) := by
  simp [Triple,inc_scalar,action,s.cube]

theorem triple_atom (w : M) (hw : Good w) :
    s.Triple (atom K w hw.mem) (atom K (turn w) hw.turn.mem)
      (atom K (turn (turn w)) hw.turn.turn.mem) := by
  simp [Triple,inc_atom,action,turn3]

theorem triple_mul {x y z x' y' z' : B K} (h : s.Triple x y z) (h' : s.Triple x' y' z') :
    s.Triple (x*x') (y*y') (z*z') := by
  simp [Triple,map_mul,h.1,h.2.1,h.2.2,h'.1,h'.2.1,h'.2.2]

variable {D : Type u} [CommRing D] {r t : B K →+* D}

theorem on_fixed (hr : r.comp s.f = t.comp s.f) (a : B K)
    (ha : s.tau (inc K a) = inc K a) : r a = t a :=
  RingHom.congr_fun hr ⟨a,ha⟩

theorem on_sum (hr : r.comp s.f = t.comp s.f) {x y z : B K} (h : s.Triple x y z) :
    r x + r y + r z = t x + t y + t z := by
  have e := s.on_fixed hr (x+y+z) (by
    simp only [map_add,h.1,h.2.1,h.2.2]
    ac_rfl)
  simpa only [map_add] using e

theorem vandermonde {A B' C x y z x' y' z' : D} (u : IsUnit (A - B')) (v : IsUnit (A - C))
    (h0 : x+y+z=x'+y'+z')
    (h1 : A*x+B'*y+C*z=A*x'+B'*y'+C*z')
    (h2 : A^2*x+B'^2*y+C^2*z=A^2*x'+B'^2*y'+C^2*z') :
    x = x' := by
  apply (u.mul v).mul_left_cancel
  linear_combination h2 - (B'+C)*h1 + (B'*C)*h0

theorem difference (r : B K →+* D) (a b : K) (h : a ≠ b) :
    IsUnit (r (scalar K a) - r (scalar K b)) := by
  rw [←map_sub,←map_sub]
  exact ((sub_ne_zero.mpr h).isUnit.map (scalar K)).map r

theorem read_same (hr : r.comp s.f = t.comp s.f)
    (he : r (scalar K s.α) = t (scalar K s.α))
    {x y z : B K} (h : s.Triple x y z) : r x = t x := by
  have he' : r (scalar K (s.σ s.α)) = t (scalar K (s.σ s.α)) := by
    rw [s.sq,map_pow,map_pow,map_pow,he]
  have he'' : r (scalar K (s.σ (s.σ s.α))) = t (scalar K (s.σ (s.σ s.α))) := by
    rw [s.sq,map_pow,map_pow,map_pow,he']
  apply vandermonde (difference t _ _ s.ne) (difference t _ _ s.ne₂) (s.on_sum hr h)
  · simpa only [map_mul,he,he',he''] using
      s.on_sum hr (s.triple_mul (s.triple_scalar s.α) h)
  · have e := s.on_sum hr (s.triple_mul (s.triple_scalar (s.α ^ 2)) h)
    simp only [map_mul,map_pow,he,he',he''] at e
    exact e

theorem read_other (hr : r.comp s.f = t.comp s.f)
    (he : r (scalar K s.α) = t (scalar K (s.σ s.α)))
    {x y z : B K} (h : s.Triple x y z) : r x = t y := by
  have he' : r (scalar K (s.σ s.α)) = t (scalar K (s.σ (s.σ s.α))) := by
    have e := congrArg (fun a : D => a^2) he
    simp only [s.sq,map_pow] at e ⊢
    exact e
  have he'' : r (scalar K (s.σ (s.σ s.α))) = t (scalar K s.α) := by
    have w : r (scalar K (s.σ (s.σ s.α))) = t (scalar K (s.σ (s.σ (s.σ s.α)))) := by
      have e := congrArg (fun a : D => a^2) he'
      simp only [s.sq,map_pow] at e ⊢
      exact e
    rwa [s.cube] at w
  apply vandermonde (difference r _ _ s.ne) (difference r _ _ s.ne₂)
    (y := r y) (z := r z) (y' := t z) (z' := t x)
  · rw [s.on_sum hr h]; ac_rfl
  · have e := s.on_sum hr (s.triple_mul (s.triple_scalar s.α) h)
    simp only [map_mul] at e
    rw [e,he,he',he'']; ac_rfl
  · have e := s.on_sum hr (s.triple_mul (s.triple_scalar (s.α^2)) h)
    simp only [map_mul,map_pow] at e
    rw [e,he,he',he'']; ac_rfl

theorem same (hr : r.comp s.f = t.comp s.f)
    (he : r (scalar K s.α) = t (scalar K s.α)) : r = t := by
  apply equal_maps
  · exact fun w hw => s.read_same hr he (s.triple_atom w hw)
  · exact RingHom.ext fun b => s.read_same hr he (s.triple_scalar b)

theorem read_prev (hr : r.comp s.f = t.comp s.f)
    (he : t (scalar K s.α) = r (scalar K (s.σ s.α)))
    {x y z : B K} (h : s.Triple x y z) : r x = t z :=
  (s.read_other hr.symm he (s.cyclic (s.cyclic h))).symm

theorem cases_of_cubic {E : Type u} [Field E] (a b c x y z : E)
    (e₁ : a+b+c=x+y+z) (e₂ : a*b+b*c+c*a=x*y+y*z+z*x) (e₃ : a*b*c=x*y*z) :
    a=x ∨ a=y ∨ a=z := by
  have e : (a-x)*(a-y)*(a-z)=0 := by
    linear_combination a^2*e₁ - a*e₂ + e₃
  simpa only [mul_eq_zero,sub_eq_zero,or_assoc] using e

theorem tri {E : Type u} [Field E] {p q : B K →+* E} (h : p.comp s.f = q.comp s.f) :
    p (scalar K s.α) = q (scalar K s.α) ∨
    p (scalar K s.α) = q (scalar K (s.σ s.α)) ∨
    q (scalar K s.α) = p (scalar K (s.σ s.α)) := by
  let a := scalar K s.α
  let b := scalar K (s.σ s.α)
  let c := scalar K (s.σ (s.σ s.α))
  have H : s.Triple a b c := s.triple_scalar s.α
  have h₁ := s.on_sum h H
  have h₂ := s.on_sum h (s.triple_mul H (s.cyclic H))
  simp only [map_mul] at h₂
  have h₃ := s.on_fixed h (a*b*c) (by
    simp only [map_mul,H.1,H.2.1,H.2.2]; ac_rfl)
  simp only [map_mul] at h₃
  rcases cases_of_cubic _ _ _ _ _ _ h₁ h₂ h₃ with hx|hx|hx
  · exact Or.inl hx
  · exact Or.inr (Or.inl hx)
  · right; right
    change p (scalar K s.α) = q (scalar K (s.σ (s.σ s.α))) at hx
    have e := congrArg (fun a : E => a^2) hx
    have he : p (scalar K (s.σ s.α)) = q (scalar K (s.σ (s.σ (s.σ s.α)))) := by
      simp only [s.sq,map_pow] at e ⊢
      exact e
    rwa [s.cube,eq_comm] at he

theorem unit_divisor {a b : M} (ha : a ∈ cone) (hb : b ∈ cone)
    (hc : b+b-a ∈ cone) (hu : IsUnit (r (atom K b hb))) :
    IsUnit (r (atom K a ha)) := by
  have he := atom_mul K ha hc (cone.add_mem hb hb) (by abel)
  have he' := atom_mul K hb hb (cone.add_mem hb hb) rfl
  exact isUnit_of_mul_isUnit_left (y := r (atom K _ hc)) (by
    rw [←map_mul,he,←he',map_mul]
    exact hu.mul hu)

theorem mixed_units (hr : r.comp s.f = t.comp s.f)
    (he : r (scalar K s.α) = t (scalar K (s.σ s.α))) :
    IsUnit (r (centre K)) ∧ IsUnit (t (centre K)) := by
  let b : M := (0,1,0,0)
  have hb : Good b := by norm_num [b,Good]
  have hbm : -b ∈ cone := by
    show 0 ≤ X0 (-b) ∧ 0 ≤ Y0 (-b) ∧ (X0 (-b) = 0 → Y0 (-b) = 0 → (-b).2.2.2 = 0)
    norm_num [b,X0,Y0]
  have ht := s.triple_atom b hb
  have u : IsUnit (t (atom K (turn b) hb.turn.mem)) := by
    rw [←s.read_other hr he ht]
    exact (atom_unit K hb.mem hbm).map r
  have v : IsUnit (r (atom K (turn (turn b)) hb.turn.turn.mem)) := by
    rw [s.read_other hr he (s.cyclic (s.cyclic ht))]
    exact (atom_unit K hb.mem hbm).map t
  let p : M := (0,0,0,1)
  let q : M := (1,1,1,-1)
  have hp : Good p := by norm_num [p,Good]
  have hq : Good q := by norm_num [q,Good]
  have up : IsUnit (r (atom K p hp.mem)) := by
    apply unit_divisor hp.mem hb.turn.turn.mem _ v
    apply cone_pos <;> norm_num [X0,Y0,b,p,turn]
  have uq : IsUnit (t (atom K q hq.mem)) := by
    apply unit_divisor hq.mem hb.turn.mem _ u
    apply cone_pos <;> norm_num [X0,Y0,b,q,turn]
  have cp : r (atom K p hp.mem) = t (atom K p hp.mem) :=
    s.read_other hr he (s.triple_atom p hp)
  have cq : r (atom K q hq.mem) = t (atom K q hq.mem) :=
    s.read_other hr he (s.triple_atom q hq)
  have c : centre K = atom K p hp.mem * atom K q hq.mem :=
    (atom_mul K hp.mem hq.mem allGood.mem (by norm_num [p,q,allOnes])).symm
  rw [c,map_mul,map_mul,←cp,cq]
  exact ⟨up.mul uq,up.mul uq⟩

def twist : K →+* B K := (scalar K).comp s.σ
def twice : K →+* B K := s.twist.comp s.σ

theorem identical :
    RingPiece s.f (scalar K) (scalar K) (RingHom.id (B K)) (RingHom.id (B K)) := by
  refine ⟨?_, rfl,rfl,?_⟩
  · change AlgebraicGeometry.IsOpenImmersion
      (AlgebraicGeometry.Spec.map (CommRingCat.ofHom (RingHom.id (B K))))
    have : CommRingCat.ofHom (RingHom.id (B K)) = CategoryTheory.CategoryStruct.id
        (CommRingCat.of (B K)) := rfl
    rw [this, AlgebraicGeometry.Spec.map_id]
    infer_instance
  · intro D _ r t hr he
    exact ⟨r,rfl,s.same hr (RingHom.congr_fun he _)⟩

theorem twisted_piece (i : B K →+* T K) (b : K →+* B K)
    (hf : i.comp s.f = (inc K).comp s.f) (hb : i.comp (scalar K) = (inc K).comp b)
    (hu : ∀ {E : Type u} [CommRing E] (p q : B K →+* E), p.comp s.f = q.comp s.f →
      p.comp (scalar K) = q.comp b → IsUnit (q (centre K))) :
    RingPiece s.f (scalar K) b i (inc K) := by
  refine ⟨inc_open K,hf,hb,?_⟩
  intro D _ p q hr he
  obtain ⟨l,hl⟩ := extend q (hu p q hr he)
  refine ⟨l, ?_, hl⟩
  apply s.same
  · rw [RingHom.comp_assoc,hf,←RingHom.comp_assoc,hl,hr]
  · have h : (l.comp i).comp (scalar K) = p.comp (scalar K) := by
      rw [RingHom.comp_assoc,hb,←RingHom.comp_assoc,hl,he]
    exact RingHom.congr_fun h _

theorem twisted : RingPiece s.f (scalar K) s.twist (s.tau.comp (inc K)) (inc K) := by
  apply s.twisted_piece
  · exact RingHom.ext s.fixed
  · exact RingHom.ext fun a => (s.triple_scalar a).1
  · intro E _ p q hr he
    exact (s.mixed_units hr (RingHom.congr_fun he _)).2

theorem double : RingPiece s.f (scalar K) s.twice
    (s.tau.comp (s.tau.comp (inc K))) (inc K) := by
  apply s.twisted_piece
  · exact RingHom.ext fun a => (congrArg s.tau (s.fixed a)).trans (s.fixed a)
  · exact RingHom.ext fun a => (congrArg s.tau (s.triple_scalar a).1).trans
      (s.triple_scalar a).2.1
  · intro E _ p q hr he
    have k : p (scalar K (s.σ s.α)) = q (scalar K (s.σ (s.σ (s.σ s.α)))) :=
      RingHom.congr_fun he (s.σ s.α)
    rw [s.cube] at k
    exact (s.mixed_units hr.symm k.symm).1

theorem parts {E : Type u} [Field E] (p q : B K →+* E) (h : p.comp s.f = q.comp s.f) :
    ∃ (a b : K →+* B K), p.comp a = q.comp b ∧ Piece (sp s.f) (sp a) (sp b) := by
  rcases s.tri h with h1|h2|h3
  · exact ⟨_,_,by rw [s.same h h1],piece_of_ring s.identical⟩
  · exact ⟨_,_,RingHom.ext fun x => s.read_other h h2 (s.triple_scalar x),
      piece_of_ring s.twisted⟩
  · exact ⟨_,_,RingHom.ext fun x => s.read_prev h h3 (s.triple_scalar x),
      piece_of_ring s.double⟩

def chart : I → B K →+* T K :=
  ![inc K, s.tau.comp (inc K), s.tau.comp (s.tau.comp (inc K))]
def e : I → K →+* B K := ![scalar K,s.twice,s.twist]

def frac (i : I) : B K →+* FractionRing (T K) :=
  (algebraMap _ _).comp (s.chart i)

theorem chart_inj (i : I) : Function.Injective (s.chart i) := by
  fin_cases i
  · exact inc_inj K
  · exact s.tau_inj.comp (inc_inj K)
  · exact s.tau_inj.comp (s.tau_inj.comp (inc_inj K))

theorem frac_inj (i : I) : Function.Injective (s.frac i) :=
  (IsFractionRing.injective _ _).comp (s.chart_inj i)

theorem chart_f (i : I) (x : s.R) : s.chart i (s.f x) = inc K (s.f x) := by
  fin_cases i
  · rfl
  · exact s.fixed x
  · exact (congrArg s.tau (s.fixed x)).trans (s.fixed x)

theorem chart_e (i : I) (a : K) : s.chart i (s.e i a) = inc K (scalar K a) := by
  fin_cases i
  · rfl
  · exact (s.triple_scalar a).2.2
  · exact (congrArg s.tau (s.triple_scalar a).2.1).trans (s.triple_scalar a).2.2

theorem frac_f (i j : I) : (s.frac i).comp s.f = (s.frac j).comp s.f :=
  RingHom.ext fun x => congrArg (algebraMap (T K) (FractionRing (T K)))
    ((s.chart_f i x).trans (s.chart_f j x).symm)

theorem frac_e (i j : I) : (s.frac i).comp (s.e i) = (s.frac j).comp (s.e j) :=
  RingHom.ext fun x => congrArg (algebraMap (T K) (FractionRing (T K)))
    ((s.chart_e i x).trans (s.chart_e j x).symm)

theorem distinct {E : Type u} [Field E] (p : B K →+* E) (i j : I)
    (h : p.comp (s.e j) = p.comp (s.e i)) : j = i := by
  have h₁ := RingHom.congr_fun h s.α
  have h₂ : s.σ s.α ≠ s.σ (s.σ s.α) := fun e => s.ne (s.σ.injective e)
  have h₃ := (p.comp (scalar K)).injective
  fin_cases i <;> fin_cases j
  · rfl
  · exact (s.ne₂ (h₃ h₁).symm).elim
  · exact (s.ne (h₃ h₁).symm).elim
  · exact (s.ne₂ (h₃ h₁)).elim
  · rfl
  · exact (h₂ (h₃ h₁)).elim
  · exact (s.ne (h₃ h₁)).elim
  · exact (h₂ (h₃ h₁).symm).elim
  · rfl

theorem sep (i j : I) (hne : j ≠ i) {E : Type u} [Field E] (p q : B K →+* E)
    (h : p.comp s.f = q.comp s.f) (he : p.comp (s.e j) = q.comp (s.e i)) :
    p (centre K) ≠ 0 := by
  rcases s.tri h with e₁|e₂|e₃
  · rw [s.same h e₁] at he
    exact (hne (s.distinct q i j he)).elim
  · exact (s.mixed_units h e₂).1.ne_zero
  · exact (s.mixed_units h.symm e₃).2.ne_zero

end Spin

end FlowSpace
end

/-! ## Lowest weights, face primes and the balance obstruction -/

noncomputable section
namespace FlowSpace

universe u

open AddMonoidAlgebra
open scoped Pointwise

variable {K : Type u} [Field K]
abbrev Wt := M →+ ℚ
abbrev supp (x : T K) := x.coeff.support

theorem supp_ne {x : T K} (hx : x ≠ 0) : (supp x).Nonempty := by
  exact Finsupp.support_nonempty_iff.mpr (fun h => hx (coeff_injective h))

def low (w : Wt) (x : T K) : ℚ := by
  classical
  exact if h : (supp x).Nonempty then ((supp x).image w).min' (h.image w) else 0

theorem hits (w : Wt) {x : T K} (hx : x ≠ 0) : ∃ v ∈ supp x, w v = low w x := by
  unfold low
  rw [dif_pos (supp_ne hx)]
  exact Finset.mem_image.mp (Finset.min'_mem _ _)

theorem low_le (w : Wt) {x : T K} {v : M} (hv : v ∈ supp x) : low w x ≤ w v := by
  unfold low
  rw [dif_pos (show (supp x).Nonempty from ⟨v,hv⟩)]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem w hv)

theorem low_single (w : Wt) (v : M) : low w (single v (1 : K)) = w v := by
  have he : supp (single v (1 : K)) = {v} := Finsupp.support_single _ one_ne_zero
  obtain ⟨a,ha,h⟩ := hits w (show single v (1 : K) ≠ 0 by simp)
  rw [he,Finset.mem_singleton] at ha
  exact h.symm.trans (congrArg w ha)

theorem low_mul (w : Wt) {x y : T K} (hx : x ≠ 0) (hy : y ≠ 0) :
    low w (x*y) = low w x + low w y := by
  let A := (supp x).filter (fun v => w v = low w x)
  let B' := (supp y).filter (fun v => w v = low w y)
  have ha : A.Nonempty := Finset.filter_nonempty_iff.mpr (hits w hx)
  have hb : B'.Nonempty := Finset.filter_nonempty_iff.mpr (hits w hy)
  obtain ⟨a,ha,b,hb,uniq⟩ := UniqueSums.uniqueAdd_of_nonempty ha hb
  obtain ⟨hax,wa⟩ := Finset.mem_filter.mp ha
  obtain ⟨hby,wb⟩ := Finset.mem_filter.mp hb
  have hu : UniqueAdd (supp x) (supp y) a b := by
    intro c d hcx hdy e
    have h := congrArg w e
    rw [map_add,map_add,wa,wb] at h
    have le₁ := low_le w hcx
    have le₂ := low_le w hdy
    exact uniq (Finset.mem_filter.mpr ⟨hcx,by linarith⟩)
      (Finset.mem_filter.mpr ⟨hdy,by linarith⟩) e
  apply le_antisymm
  · have hm : a+b ∈ supp (x*y) := by
      exact Finsupp.mem_support_iff.mpr (by
        rw [coeff_mul_add_of_uniqueAdd hu]
        exact mul_ne_zero (Finsupp.mem_support_iff.mp hax) (Finsupp.mem_support_iff.mp hby))
    simpa only [map_add,wa,wb] using low_le w hm
  · obtain ⟨v,hv,h⟩ := hits w (mul_ne_zero hx hy)
    obtain ⟨c,hc,d,hd,rfl⟩ := Finset.mem_add.mp (support_coeff_mul_subset x y hv)
    rw [←h, map_add]
    exact add_le_add (low_le w hc) (low_le w hd)

def X : I → Wt := ![X0,(X0.comp turn).comp turn,X0.comp turn]
def Y : I → Wt := ![Y0,(Y0.comp turn).comp turn,Y0.comp turn]

theorem low_sum (w w' : Wt) {x : T K} (h : x ≠ 0) :
    low w x + low w' x ≤ low (w+w') x := by
  obtain ⟨a,ha,e⟩ := hits (w+w') h
  rw [←e]
  exact add_le_add (low_le w ha) (low_le w' ha)

def gap (i : I) (x : T K) := low (X i + Y i) x - (low (X i) x + low (Y i) x)

theorem gap_nn (i : I) {x : T K} (h : x ≠ 0) : 0 ≤ gap i x :=
  sub_nonneg.mpr (low_sum _ _ h)

theorem gap_mul (i : I) {x y : T K} (hx : x ≠ 0) (hy : y ≠ 0) :
    gap i (x*y) = gap i x + gap i y := by
  simp only [gap,low_mul _ hx hy]
  ring

theorem gap_unit (i : I) (v : M) : gap i (single v (1 : K)) = 0 := by
  simp [gap, low_single]

theorem gap_factor (i : I) {x y : T K} (h : x ∣ y) (hy : y ≠ 0) (hg : gap i y = 0) :
    gap i x = 0 := by
  obtain ⟨c,rfl⟩ := h
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hy
  rw [gap_mul i h₁ h₂] at hg
  linarith [gap_nn i h₁, gap_nn i h₂]

theorem balance (i : I) : X i + Y i = Y (i+1) + X (i+2) := by
  ext w
  fin_cases i
  · change w.1 + w.2.2.2 + w.2.2.1 = w.1 + (w.2.2.1 + w.2.2.2)
    ring
  · change w.2.1 + w.2.2.2 + w.1 = w.2.1 + (w.1 + w.2.2.2)
    ring
  · change w.2.2.1 + w.2.2.2 + w.2.1 = w.2.2.1 + (w.2.1 + w.2.2.2)
    ring

theorem in_cone (x : B K) {v : M} (hv : v ∈ supp (inc K x)) : v ∈ cone := by
  have h : v ∈ Finset.image cone.subtype x.coeff.support :=
    Finsupp.mapDomain_support (s := x.coeff) (f := cone.subtype) hv
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp h
  exact a.property

def NN (w : Wt) : Prop := ∀ v ∈ cone, 0 ≤ w v

theorem nnX : NN X0 := fun _ h => h.1
theorem nnY : NN Y0 := fun _ h => h.2.1
theorem nnSum : NN (X0 + Y0) := fun _ h => add_nonneg h.1 h.2.1

theorem low_nn {w : Wt} (h : NN w) {x : B K} (hx : x ≠ 0) :
    0 ≤ low w (inc K x) := by
  obtain ⟨v,hv,e⟩ := hits w ((map_ne_zero_iff _ (inc_inj K)).mpr hx)
  exact e ▸ h v (in_cone x hv)

def face (K : Type u) [Field K] (w : Wt) (hw : NN w) : Ideal (B K) where
  carrier := {x | ∀ v ∈ supp (inc K x), 0 < w v}
  zero_mem' := by simp [supp]
  add_mem' := by
    intro x y hx hy v hv
    rw [map_add] at hv
    rcases Finset.mem_union.mp (Finsupp.support_add (g₁ := (inc K x).coeff)
      (g₂ := (inc K y).coeff) hv) with hv|hv
    · exact hx v hv
    · exact hy v hv
  smul_mem' := by
    intro x y hy v hv
    rw [smul_eq_mul, map_mul] at hv
    obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp
      (support_coeff_mul_subset (inc K x) (inc K y) hv)
    rw [map_add]
    exact add_pos_of_nonneg_of_pos (hw a (in_cone x ha)) (hy b hb)

theorem face_pos {w : Wt} (hw : NN w) {x : B K} (hx : x ≠ 0) :
    x ∈ face K w hw ↔ 0 < low w (inc K x) := by
  constructor
  · intro h
    obtain ⟨v,hv,e⟩ := hits w ((map_ne_zero_iff _ (inc_inj K)).mpr hx)
    exact e ▸ h v hv
  · exact fun h _ hv => h.trans_le (low_le w hv)

theorem face_zero {w : Wt} (hw : NN w) {x : B K} (h : x ∉ face K w hw) :
    x ≠ 0 ∧ low w (inc K x) = 0 := by
  have hx : x ≠ 0 := fun e => h (e.symm ▸ (face K w hw).zero_mem)
  exact ⟨hx,le_antisymm (le_of_not_gt (mt (face_pos hw hx).mpr h)) (low_nn hw hx)⟩

theorem prime_face (K : Type u) [Field K] {w : Wt} (hw : NN w) : (face K w hw).IsPrime := by
  refine ⟨?_,?_⟩
  · intro e
    have h : (1 : B K) ∈ face K w hw := e.symm ▸ Submodule.mem_top
    rw [face_pos hw one_ne_zero,map_one] at h
    change 0 < low w (single 0 (1 : K)) at h
    rw [low_single,map_zero] at h
    exact lt_irrefl _ h
  · intro x y h
    by_contra! e
    obtain ⟨hx,ex⟩ := face_zero hw e.1
    obtain ⟨hy,ey⟩ := face_zero hw e.2
    have hn := (map_ne_zero_iff _ (inc_inj K)).mpr hx
    have hm := (map_ne_zero_iff _ (inc_inj K)).mpr hy
    have hxy : x*y ≠ 0 := (map_ne_zero_iff _ (inc_inj K)).mp (by
      rw [map_mul]; exact mul_ne_zero hn hm)
    rw [face_pos hw hxy,map_mul,low_mul _ hn hm,ex,ey,add_zero] at h
    exact lt_irrefl _ h

def locus (K : Type u) [Field K] {w : Wt} (hw : NN w) : PrimeSpectrum (B K) :=
  ⟨face K w hw,prime_face K hw⟩

theorem locus_le (K : Type u) [Field K] {w : Wt} (hw : NN w)
    (h : ∀ v ∈ cone, w v ≤ (X0 + Y0) v) : locus K hw ≤ locus K nnSum :=
  fun x hx v hv => (hx v hv).trans_le (h v (in_cone x hv))

theorem centre_mem (K : Type u) [Field K] {w : Wt} (hw : NN w)
    (h : 0 < w allOnes) : centre K ∈ (locus K hw).asIdeal := by
  have he : inc K (centre K) = single allOnes 1 := inc_atom K _ _
  have hc : centre K ≠ 0 := by
    intro e
    rw [e,map_zero] at he
    exact (show single allOnes (1:K) ≠ 0 by simp) he.symm
  change centre K ∈ face K w hw
  rwa [face_pos hw hc,he,low_single]

namespace Spin
variable (s : Spin K)

theorem supp_tau (x : T K) : supp (s.tau x) = (supp x).image turn := by
  have hi : Function.Injective turn := by
    intro a b e
    exact congrArg (fun v => turn (turn v)) e
  have h : supp (mapRingHom M s.σ x) = supp x := by
    ext v
    simp only [supp,Finsupp.mem_support_iff,coeff_mapRingHom,map_ne_zero_iff _ s.σ.injective]
  simp only [tau,RingHom.comp_apply,mapDomainRingHom_apply,supp,coeff_mapDomain,
    Finsupp.mapDomain_support_of_injective hi]
  exact congrArg (Finset.image turn) h

theorem low_tau (w : Wt) {x : T K} (h : x ≠ 0) :
    low w (s.tau x) = low (w.comp turn) x := by
  apply le_antisymm
  · obtain ⟨a,ha,e⟩ := hits (w.comp turn) h
    rw [←e]
    exact low_le w ((s.supp_tau x).symm ▸ Finset.mem_image_of_mem turn ha)
  · obtain ⟨b,hb,e⟩ := hits w ((map_ne_zero_iff _ s.tau_inj).mpr h)
    rw [s.supp_tau x] at hb
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hb
    rw [←e]
    exact low_le (w.comp turn) ha

def transport (w : Wt) : I → Wt := ![w,(w.comp turn).comp turn,w.comp turn]

theorem chart_low (i : I) (w : Wt) {x : B K} (hx : x ≠ 0) :
    low (transport w i) (s.chart i x) = low w (inc K x) := by
  have h := (map_ne_zero_iff _ (inc_inj K)).mpr hx
  fin_cases i
  · rfl
  · exact s.low_tau _ h
  · exact (s.low_tau (w.comp turn) ((map_ne_zero_iff _ s.tau_inj).mpr h)).trans
      (s.low_tau _ h)

theorem chart_sum (i : I) {x : B K} (hx : x ≠ 0) :
    low (X i + Y i) (s.chart i x) = low (X0 + Y0) (inc K x) := by
  have e : X i + Y i = transport (X0+Y0) i := by fin_cases i <;> rfl
  rw [e,s.chart_low i _ hx]

theorem values_zero (i : I) {x : B K} (hx : x ∉ (locus K nnSum).asIdeal) :
    low (X i) (s.chart i x) = 0 ∧ low (Y i) (s.chart i x) = 0 ∧
    low (X i + Y i) (s.chart i x) = 0 := by
  obtain ⟨hx',e⟩ := face_zero nnSum hx
  have a := low_nn nnX hx'
  have b := low_nn nnY hx'
  have le := low_sum X0 Y0 ((map_ne_zero_iff _ (inc_inj K)).mpr hx')
  change low (transport X0 i) _ = _ ∧ low (transport Y0 i) _ = _ ∧ _
  rw [s.chart_low _ _ hx',s.chart_low _ _ hx',s.chart_sum _ hx']
  exact ⟨by linarith,by linarith,e⟩

end Spin

structure Table (K : Type u) [Field K] where
  n : I → I → T K
  d : I → I → T K
  hn : ∀ i j, n i j ≠ 0
  hd : ∀ i j, d i j ≠ 0
  joint : ∀ i j, gap j (d i j) = 0
  diagonal : ∀ i, low (X i + Y i) (n i i) = low (X i + Y i) (d i i)
  strict : ∀ i j, j ≠ i → low (X j) (d i j) < low (X j) (n i j) ∧
    low (Y j) (d i j) < low (Y j) (n i j)
  common : ∀ i j k, n i j * d i k = n i k * d i j

namespace Spin
variable (s : Spin K)

theorem to_table (H : Fractions (locus K nnSum) (centre K) s.frac) : Nonempty (Table K) := by
  have hd (i j : I) : s.chart j (H.d i j) ≠ 0 :=
    (map_ne_zero_iff _ (s.chart_inj j)).mpr (face_zero nnSum (H.dn i j)).1
  have common (i j k : I) :
      s.chart j (H.n i j) * s.chart k (H.d i k) =
      s.chart k (H.n i k) * s.chart j (H.d i j) := by
    apply IsFractionRing.injective (T K) (FractionRing (T K))
    rw [map_mul,map_mul]
    exact H.common i j k
  have hn (i j : I) : s.chart j (H.n i j) ≠ 0 := by
    have hn' : s.chart i (H.n i i) ≠ 0 :=
      (map_ne_zero_iff _ (s.chart_inj i)).mpr (face_zero nnSum (H.diag i)).1
    have eq := common i j i
    exact (mul_ne_zero_iff.mp (eq.symm ▸ mul_ne_zero hn' (hd i j) :
      s.chart j (H.n i j) * s.chart i (H.d i i) ≠ 0)).1
  refine ⟨⟨fun i j => s.chart j (H.n i j), fun i j => s.chart j (H.d i j),
    hn,hd,?_,?_,?_,common⟩⟩
  · intro i j
    obtain ⟨a,b,c⟩ := s.values_zero j (H.dn i j)
    simp only [gap,a,b,c,add_zero,sub_zero]
  · intro i
    exact (s.values_zero i (H.diag i)).2.2.trans (s.values_zero i (H.dn i i)).2.2.symm
  · intro i j hj
    obtain ⟨a,b,_⟩ := s.values_zero j (H.dn i j)
    have h : H.n i j ≠ 0 := (map_ne_zero_iff _ (s.chart_inj j)).mp (hn i j)
    have h₁ := H.off i j hj (locus K nnX)
      (locus_le K nnX fun _ hv => le_add_of_nonneg_right hv.2.1)
      (centre_mem K nnX (by norm_num [X0,allOnes]))
    have h₂ := H.off i j hj (locus K nnY)
      (locus_le K nnY fun _ hv => le_add_of_nonneg_left hv.1)
      (centre_mem K nnY (by norm_num [Y0,allOnes]))
    rw [a,b]
    change 0 < low (transport X0 j) _ ∧ 0 < low (transport Y0 j) _
    rw [s.chart_low _ _ h,s.chart_low _ _ h]
    exact ⟨(face_pos nnX h).mp h₁, (face_pos nnY h).mp h₂⟩
end Spin

namespace Table

variable (H : Table K)

theorem no_cycle (a b : I → ℚ) (h : ∀ i, b (i+1) + a (i+2) < a i + b i) : False := by
  have e₀ : b 1 + a 2 < a 0 + b 0 := h 0
  have e₁ : b 2 + a 0 < a 1 + b 1 := h 1
  have e₂ : b 0 + a 1 < a 2 + b 2 := h 2
  linarith

theorem no_common (Q : T K) (hQ : Q ≠ 0) (hg : ∀ i, gap i Q = 0)
    (frac : ∀ i, ∃ p : T K, p ≠ 0 ∧ ∀ j, p * H.d i j = Q * H.n i j) : False := by
  apply no_cycle (fun i => low (X i) Q) (fun i => low (Y i) Q)
  intro i
  obtain ⟨p,hp,e⟩ := frac i
  have add (j : I) (w : Wt) :
      low w p + low w (H.d i j) = low w Q + low w (H.n i j) := by
    rw [←low_mul w hp (H.hd i j),←low_mul w hQ (H.hn i j),e]
  have base : low (X i + Y i) p = low (X i) Q + low (Y i) Q := by
    have h := add i (X i + Y i)
    rw [H.diagonal] at h
    exact (add_right_cancel h).trans (sub_eq_zero.mp (hg i))
  have h₁ : low (Y (i+1)) Q < low (Y (i+1)) p := by
    have hh := (H.strict i (i+1) (by fin_cases i <;> decide)).2
    linarith [add (i+1) (Y (i+1))]
  have h₂ : low (X (i+2)) Q < low (X (i+2)) p := by
    have hh := (H.strict i (i+2) (by fin_cases i <;> decide)).1
    linarith [add (i+2) (X (i+2))]
  rw [balance i] at base
  exact (add_lt_add h₁ h₂).trans_le ((low_sum _ _ hp).trans_eq base)

theorem contradiction_of_rows (row : ∀ i, ∃ p q : T K,
    p ≠ 0 ∧ q ≠ 0 ∧ (∀ j, gap j q = 0) ∧ ∀ j, p * H.d i j = q * H.n i j) : False := by
  choose p q hp hq hg he using row
  have prod_ne (s : Finset I) : ∏ i ∈ s, q i ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => hq i
  apply H.no_common _ (prod_ne Finset.univ)
  · intro j
    have h (s : Finset I) : gap j (∏ i ∈ s, q i) = 0 := by
      induction s using Finset.induction_on with
      | empty =>
        rw [Finset.prod_empty]
        exact gap_unit j 0
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha,gap_mul _ (hq a) (prod_ne s),hg,ih,add_zero]
    exact h _
  · intro i
    let m := ∏ k ∈ Finset.univ.erase i, q k
    refine ⟨p i * m,mul_ne_zero (hp i) (prod_ne _),fun j => ?_⟩
    rw [← Finset.mul_prod_erase Finset.univ q (Finset.mem_univ i)]
    change p i * m * H.d i j = q i * m * H.n i j
    rw [mul_right_comm,he,mul_right_comm]
end Table

end FlowSpace
end

/-! ## Reduction to a polynomial ring on a finite set of exponents -/

noncomputable section
namespace FlowSpace

universe u

open AddMonoidAlgebra

variable {K : Type u} [Field K]

abbrev P (K : Type u) [Field K] := MvPolynomial (Fin 4) K

def scale (N : ℕ) : (Fin 4 →₀ ℕ) →+ M where
  toFun a := (a 0 / (N:ℚ), a 1 / (N:ℚ), a 2 / (N:ℚ), a 3 / (N:ℚ))
  map_zero' := by simp
  map_add' := by intro a b; ext <;> simp [add_div]

def poly (K : Type u) [Field K] (N : ℕ) : P K →+* T K :=
  mapDomainRingHom K (scale N)

theorem scale_inj {N : ℕ} (hN : 0 < N) : Function.Injective (scale N) := by
  have h : (N : ℚ) ≠ 0 := by positivity
  intro a b e
  simp only [scale,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Prod.mk.injEq,
    div_left_inj' h,Nat.cast_inj] at e
  ext i
  fin_cases i
  · exact e.1
  · exact e.2.1
  · exact e.2.2.1
  · exact e.2.2.2

theorem poly_inj {N : ℕ} (hN : 0 < N) : Function.Injective (poly K N) :=
  AddMonoidAlgebra.mapDomain_injective (scale_inj hN)

/-- A finite set of rational coordinates has a common mesh after a translation. -/
theorem rational_mesh (S : Finset ℚ) : ∃ (N : ℕ) (b : ℚ), 0 < N ∧
    ∀ x ∈ S, ∃ a : ℕ, (a:ℚ)/N = x+b := by
  let N := ∏ x ∈ S, x.den
  have hN : 0 < N := Finset.prod_pos fun x _ => x.den_pos
  have e (x : ℚ) (h : x ∈ S) : ∃ a : ℤ, (N:ℚ)*x = a := by
    obtain ⟨d,hd⟩ := Finset.dvd_prod_of_mem Rat.den h
    refine ⟨d*x.num,?_⟩
    change N = _ at hd
    rw [hd,Nat.cast_mul,mul_comm (x.den:ℚ),mul_assoc,x.den_mul_eq_num]
    push_cast
    rfl
  let b := ∑ x ∈ S, |(N:ℚ)*x|
  refine ⟨N,b/N,hN,fun x hx => ?_⟩
  choose z hz using e
  have hb : b = ((∑ x ∈ S, |if h : x ∈ S then z x h else 0| : ℤ):ℚ) := by
    push_cast
    refine Finset.sum_congr rfl ?_
    intro y hy
    simp [hy,hz y hy]
  have le : |(N:ℚ)*x| ≤ b :=
    Finset.single_le_sum (f := fun x => |(N:ℚ)*x|) (fun y _ => abs_nonneg _) hx
  let k : ℤ := ∑ x ∈ S, |if h : x ∈ S then z x h else 0|
  change b = (k:ℚ) at hb
  have hk : 0 ≤ z x hx + k := by
    have v := neg_le_abs ((N:ℚ)*x)
    rw [hz x hx,hb] at le
    rw [hz x hx] at v
    exact_mod_cast (show (0:ℚ) ≤ (z x hx:ℚ) + k by linarith)
  refine ⟨(z x hx + k).toNat,?_⟩
  have hN' : (N:ℚ) ≠ 0 := by positivity
  rw [←Int.cast_natCast,Int.toNat_of_nonneg hk,Int.cast_add,←hb,← hz x hx]
  field_simp

theorem mesh (S : Finset M) : ∃ (N : ℕ) (v : M), 0 < N ∧
    ∀ x ∈ S, x+v ∈ Set.range (scale N) := by
  let F (x : M) : Finset ℚ := {x.1,x.2.1,x.2.2.1,x.2.2.2}
  obtain ⟨N,b,hN,h⟩ := rational_mesh (S.biUnion F)
  refine ⟨N,(b,b,b,b),hN,fun x hx => ?_⟩
  have h' (t : ℚ) (ht : t ∈ F x) := h t (Finset.mem_biUnion.mpr ⟨x,hx,ht⟩)
  obtain ⟨a,ha⟩ := h' x.1 (by simp [F])
  obtain ⟨c,hc⟩ := h' x.2.1 (by simp [F])
  obtain ⟨d,hd⟩ := h' x.2.2.1 (by simp [F])
  obtain ⟨e,he⟩ := h' x.2.2.2 (by simp [F])
  refine ⟨Finsupp.equivFunOnFinite.symm ![a,c,d,e], ?_⟩
  ext <;> simp [scale,ha,hc,hd,he]

theorem polynomial_lift {N : ℕ} (hN : 0 < N) (v : M) (x : T K)
    (h : ∀ w ∈ supp x, w+v ∈ Set.range (scale N)) :
    ∃ a : P K, poly K N a = x * single v 1 := by
  let y := x * single v 1
  have hy : ↑(supp y) ⊆ Set.range (scale N) := by
    intro w hw
    obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp (support_coeff_mul_subset x (single v 1) hw)
    have h' : b = v := Finset.mem_singleton.mp (Finsupp.support_single_subset hb)
    rw [h']
    exact h a ha
  exact ⟨_,mapDomain_comapDomain hy (scale_inj hN)⟩

theorem together (n d : I → T K) :
    ∃ (N : ℕ) (v : M), 0 < N ∧ ∃ (a b : I → P K),
      (∀ j, poly K N (a j) = n j * single v 1) ∧ (∀ j, poly K N (b j) = d j * single v 1) := by
  obtain ⟨N,v,hN,h⟩ := mesh
    (Finset.univ.biUnion (fun j => supp (n j) ∪ supp (d j)))
  have h₁ (j : I) := polynomial_lift hN v (n j) (fun w hw =>
    h _ (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _, Finset.mem_union_left _ hw⟩))
  have h₂ (j : I) := polynomial_lift hN v (d j) (fun w hw =>
    h _ (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _, Finset.mem_union_right _ hw⟩))
  choose a ha using h₁
  choose b hb using h₂
  exact ⟨N,v,hN,a,b,ha,hb⟩

theorem reduce_row (a b : I → P K) (ha : a 0 ≠ 0) (hb : b 0 ≠ 0)
    (h : ∀ j, a 0 * b j = a j * b 0) :
    ∃ p q : P K, p ≠ 0 ∧ q ≠ 0 ∧ (∀ j, q ∣ b j) ∧ ∀ j, p * b j = q * a j := by
  obtain ⟨p,q,c,hpq,hp,hq⟩ := UniqueFactorizationMonoid.exists_reduced_factors (a 0) ha (b 0)
  have hc := mul_ne_zero_iff.mp (hp.symm ▸ ha : c*p ≠ 0)
  have hq' := mul_ne_zero_iff.mp (hq.symm ▸ hb : c*q ≠ 0)
  have he (j : I) : p * b j = q * a j := by
    apply mul_left_cancel₀ hc.1
    rw [←mul_assoc,←mul_assoc,hp,hq,h,mul_comm (b 0)]
  exact ⟨p,q,hc.2,hq'.2,fun j => hpq.symm.dvd_of_dvd_mul_left ⟨a j, he j⟩,he⟩

theorem Table.rows (H : Table K) (i : I) : ∃ p q : T K,
    p ≠ 0 ∧ q ≠ 0 ∧ (∀ j, gap j q = 0) ∧ ∀ j, p * H.d i j = q * H.n i j := by
  obtain ⟨N,v,hN,a,b,ha,hb⟩ := together (H.n i) (H.d i)
  have hu : single v (1 : K) ≠ 0 := (mon_unit K v).ne_zero
  have h₁ (j : I) : a j ≠ 0 := (map_ne_zero_iff _ (poly_inj hN)).mp (by
    rw [ha]; exact mul_ne_zero (H.hn _ _) hu)
  have h₂ (j : I) : b j ≠ 0 := (map_ne_zero_iff _ (poly_inj hN)).mp (by
    rw [hb]; exact mul_ne_zero (H.hd _ _) hu)
  have h (j : I) : a 0 * b j = a j * b 0 := by
    apply poly_inj hN
    rw [map_mul,map_mul,ha,ha,hb,hb]
    rw [mul_mul_mul_comm, H.common i 0 j, mul_mul_mul_comm]
  obtain ⟨p,q,hp,hq,hd,he⟩ := reduce_row a b (h₁ 0) (h₂ 0) h
  refine ⟨poly K N p,poly K N q,(map_ne_zero_iff _ (poly_inj hN)).mpr hp,
    (map_ne_zero_iff _ (poly_inj hN)).mpr hq,?_,?_⟩
  · intro j
    apply gap_factor j (map_dvd (poly K N) (hd j))
      ((map_ne_zero_iff _ (poly_inj hN)).mpr (h₂ j))
    rw [hb,gap_mul _ (H.hd i j) hu,H.joint,gap_unit,add_zero]
  · intro j
    have hh := congrArg (poly K N) (he j)
    rw [map_mul,map_mul,hb,ha,←mul_assoc,←mul_assoc] at hh
    exact mul_right_cancel₀ hu hh

theorem no_table (H : Table K) : False := H.contradiction_of_rows H.rows

open AlgebraicGeometry

theorem counterexample {F : Type u} [Field F] (q : F →+* K) [Etale (sp q)]
    (initial : ∀ D : Type u, ∀ [CommRing D], Subsingleton (F →+* D)) (s : Spin K) :
    ¬ AssertAll.{u} := by
  obtain ⟨base⟩ := s.base_map q initial
  apply obstruction s.f q base initial s.parts (locus K nnSum) (centre K) s.frac
    s.frac_inj s.e s.frac_f s.frac_e s.sep
  intro H
  exact (s.to_table H).elim no_table

end FlowSpace
end

/-! ## The cubic extension of the prime field -/

noncomputable section
namespace FlowSpace

universe u

open AlgebraicGeometry

abbrev Two := ULift.{u} (ZMod 2)
abbrev Eight := ULift.{u} (GaloisField 2 3)

theorem initial_two (D : Type u) [CommRing D] : Subsingleton (Two →+* D) := by
  constructor
  intro f g
  have e : f.comp ULift.ringEquiv.symm.toRingHom = g.comp ULift.ringEquiv.symm.toRingHom :=
    Subsingleton.elim _ _
  exact RingHom.ext fun x => RingHom.congr_fun e x.down

theorem finite_etale {F K : Type u} [Field F] [Field K] [Finite F] [Finite K] (q : F →+* K) :
    Etale (sp q) := by
  let _ := q.toAlgebra
  have : Module.Finite F K := Module.Finite.of_finite
  have h : Algebra.Etale F K :=
    ⟨Algebra.FormallyEtale.of_isSeparable _ _,Algebra.FinitePresentation.of_finiteType.mp
      (by infer_instance)⟩
  apply (HasRingHomProperty.Spec_iff (P := @Etale) (φ := CommRingCat.ofHom q)).mpr
  exact (RingHom.etale_algebraMap (R := F) (S := K)).mpr h

theorem spin_of_eight (K : Type u) [Field K] [Finite K] [CharP K 2] (h : Nat.card K = 8) :
    Nonempty (Spin K) := by
  classical
  let _ := Fintype.ofFinite K
  rw [Nat.card_eq_fintype_card] at h
  have e : ∃ x : K, x ≠ x^2 := by
    by_contra! he
    have hu : (Finset.univ : Finset K) ⊆ {0,1} := by
      intro x _
      simpa using eq_zero_or_one_of_sq_eq_self (he x).symm
    have ht := Finset.card_le_card hu
    simp [h] at ht
  obtain ⟨x,hx⟩ := e
  refine ⟨⟨frobenius K 2,?_,fun _ => rfl,x,hx⟩⟩
  intro a
  have k := FiniteField.pow_card a
  rw [h] at k
  simp only [frobenius_def, ←pow_mul]
  exact k

def prime_inclusion : Two.{u} →+* Eight.{u} :=
  ULift.ringEquiv.symm.toRingHom.comp
    ((algebraMap (ZMod 2) (GaloisField 2 3)).comp ULift.ringEquiv.toRingHom)

theorem final_result : ¬ AssertAll.{u} := by
  have he : Nat.card Eight.{u} = 8 := by
    rw [Eight,Nat.card_ulift,GaloisField.card _ _ (by decide)]
    decide
  obtain ⟨s⟩ := spin_of_eight Eight.{u} he
  have := finite_etale prime_inclusion.{u}
  exact counterexample prime_inclusion initial_two s

end FlowSpace
end

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_155219.main) := by
  exact FlowSpace.final_result
