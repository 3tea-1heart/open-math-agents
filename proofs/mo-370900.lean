import OMAStatements.S_mo_370900
/-
A proof in three steps.

1. For a region R, write tube R for the inverse image of its principal lower set.
   Call a complex regular if restriction from this tube to any convex open in it
   meeting R is an isomorphism in every degree. The lemma support_criterion
   characterizes the singular support condition by regularity and the crossing
   tests on tubes.
2. The lemma pull_regular proves regularity for the whole image of pullback.
   Its proof works by contracting toward a point of R, first along individual
   rays and then by combining compact sets of directions.
3. The lemma descent_universal resolves any regular complex using coproducts
   and cones of the principal generators on the poset. Applying it to objects
   already in the image gives full faithfulness. Finally cross_pull_iff
   transports the tests on tubes to the tests on the poset.

All arguments use arbitrary integer shifts. In particular, continuity under
increasing unions is proved by a telescope, including the possible obstruction
to uniqueness coming from the previous degree.
-/
open OMA.S_mo_370900
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

noncomputable section
namespace ArrangementProof

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {k : Type} [CommRing k] {n : ℕ} {ι : Type}
  {α : ι → Cov n} {c : ι → ℝ}

def Allowed (α : ι → Cov n) (c : ι → ℝ) (F : DSh k (V n)) : Prop :=
  ∀ p ∈ SS F, p.2 ≠ 0 → p ∈ Lam α c

section Restrictions
variable {X : TopCat.{0}} (F : DSh k X) (i : ℤ) {A B C : Opens X}

@[simp] lemma res_id (a : HH F i A) : res F i le_rfl a = a := by
  unfold res
  erw [show (homOfLE (le_refl A) : A ⟶ A) = 𝟙 A from Subsingleton.elim _ _,
    CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp]

lemma res_comp (h : A ≤ B) (g : B ≤ C) (a : HH F i C) :
    res F i h (res F i g a) = res F i (h.trans g) a := by
  unfold res
  erw [← Category.assoc, ← Functor.map_comp, ← Functor.map_comp] <;> rfl

@[simp] lemma res_zero (h : A ≤ B) : res F i h 0 = 0 := by
  unfold res
  exact Limits.comp_zero

lemma res_right {G : DSh k X} (h : A ≤ B) (a : HH F i B) (b : F⟦i⟧ ⟶ G⟦i⟧) :
    res G i h (a ≫ b) = res F i h a ≫ b :=
  (Category.assoc _ _ _).symm

lemma bijective_res_of_eq (h : A ≤ B) (e : A = B) :
    Function.Bijective (res F i h) := by
  subst B
  simpa only [show res F i h = id from funext (res_id F i)] using
    (Function.bijective_id : Function.Bijective (id : HH F i A → _))

lemma bijective_res_trans (h : A ≤ B) (g : B ≤ C)
    (ha : Function.Bijective (res F i h)) (hb : Function.Bijective (res F i g)) :
    Function.Bijective (res F i (h.trans g)) := by
  rw [show res F i (h.trans g) = res F i h ∘ res F i g from
    funext fun a => (res_comp F i h g a).symm]
  exact ha.comp hb
end Restrictions

lemma localVanishing_map {F G : DSh k (V n)} (e : F ≅ G) {ψ : E n → ℝ}
    {hψ : ContDiff ℝ 1 ψ} {x : E n} (h : LocalVanishing F hψ x) :
    LocalVanishing G hψ x := by
  intro i U hx
  let f := (shiftFunctor _ i).mapIso e
  obtain ⟨hi, hs⟩ := h i U hx
  constructor
  · intro a ha
    obtain ⟨W, hw, hxw, hzero⟩ := hi (a ≫ f.inv) (by
      erw [res_right G i (G := F), ha, zero_comp] <;> rfl)
    refine ⟨W, hw, hxw, ?_⟩
    rw [res_right G i (G := F)] at hzero
    exact (cancel_mono f.inv).mp (by erw [hzero, zero_comp] <;> rfl)
  · intro b
    obtain ⟨W, hw, hxw, a, ha⟩ := hs (b ≫ f.inv)
    refine ⟨W, hw, hxw, a ≫ f.hom, ?_⟩
    erw [res_right F i (G := G), ha, res_right G i (G := F),
      Category.assoc, Iso.inv_hom_id, Category.comp_id]

lemma ss_iso {F G : DSh k (V n)} (e : F ≅ G) : SS F = SS G := by
  have aux {A B : DSh k (V n)} (f : A ≅ B) : SS B ⊆ SS A := by
    intro p hp h
    obtain ⟨W, hw, hw', ht⟩ := h
    exact hp ⟨W, hw, hw', fun x ψ hψ h₀ hwx =>
      localVanishing_map f (ht x ψ hψ h₀ hwx)⟩
  exact Set.Subset.antisymm (aux e.symm) (aux e)

lemma allowed_iso {F G : DSh k (V n)} (e : F ≅ G) :
    Allowed α c F ↔ Allowed α c G := by
  unfold Allowed
  rw [ss_iso e]

variable [Finite ι]

def tube (R : Region α c) : Opens (V n) :=
  ⟨{x | ∀ j, j ∉ R.val → α j x < c j}, by
    refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
    change ∀ᶠ y in nhds x, ∀ j, j ∉ R.val → α j y < c j
    apply Filter.eventually_all.mpr
    intro j
    by_cases hj : j ∈ R.val
    · exact Filter.Eventually.of_forall fun _ h => (h hj).elim
    · filter_upwards [(α j).continuous.continuousAt.eventually_lt continuousAt_const
        (hx j hj)] with y hy h
      exact hy⟩

lemma mem_tube (R : Region α c) (x : E n) :
    x ∈ tube R ↔ ∀ j, j ∉ R.val → α j x < c j := Iff.rfl

lemma tube_mono {R S : Region α c} (h : R ≤ S) : tube R ≤ tube S :=
  fun _ hx j hj => hx j (fun hj' => hj (h hj'))

lemma tube_convex (R : Region α c) : Convex ℝ (tube R : Set (E n)) := by
  intro x hx y hy a b ha hb hab j hj
  simp only [map_add, map_smul, smul_eq_mul]
  exact (convex_Iio (c j)) (hx j hj) (hy j hj) ha hb hab

def Regular (α : ι → Cov n) (c : ι → ℝ) (F : DSh k (V n)) : Prop :=
  ∀ (R : Region α c) (U : Opens (V n)) (h : U ≤ tube R),
    Convex ℝ (U : Set (E n)) →
    (∃ x ∈ U, ∀ j ∈ R.val, c j < α j x) →
    ∀ i : ℤ, Function.Bijective (res F i h)

variable (v : E n) (hv : ∀ i, 0 < α i v)

lemma mem_tube_iff (R : Region α c) (x : E n) :
    x ∈ tube R ↔ upper α c v hv x ≤ R := by
  rw [mem_tube]
  exact ⟨fun h i hi => Classical.byContradiction fun hn => (not_lt.mpr hi) (h i hn),
    fun h j hj => lt_of_not_ge fun h' => hj (h h')⟩

lemma preimage_down (R : Region α c) :
    (Opens.map (regionMap α c v hv)).obj (down R) = tube R := by
  ext x
  exact (mem_tube_iff v hv R x).symm

lemma region_surjective : Function.Surjective (regionMap α c v hv) := by
  intro R
  obtain ⟨x, hx, hy⟩ := (Topology.WithLowerSet.ofLowerSet R).property
  refine ⟨x, Topology.WithLowerSet.ofLowerSet.injective (Subtype.ext ?_)⟩
  ext j
  change c j ≤ α j x ↔ j ∈ (Topology.WithLowerSet.ofLowerSet R).val
  exact ⟨fun h => Classical.byContradiction fun hn => (not_lt.mpr h) (hy j hn), fun h => (hx j h).le⟩

include hv in
lemma isClosed_lam_zero :
    IsClosed {p : E n × Cov n | p.2 = 0 ∨ p ∈ Lam α c} := by
  let Z : Set (E n × Cov n) := {p | p.2 = 0}
  let t (i : ι) (p : E n × Cov n) := p.2 v / α i v
  let K (i : ι) : Set (E n × Cov n) :=
    {p | α i p.1 = c i ∧ 0 ≤ t i p ∧ p.2 = t i p • α i}
  have hK (i : ι) : IsClosed (K i) := by
    have ht : Continuous (t i) := by unfold t; fun_prop
    exact (isClosed_eq ((α i).continuous.comp continuous_fst) continuous_const).inter
      ((isClosed_le continuous_const ht).inter
        (isClosed_eq continuous_snd (ht.smul continuous_const)))
  suffices {p : E n × Cov n | p.2 = 0 ∨ p ∈ Lam α c} = Z ∪ ⋃ i, K i by
    rw [this]
    exact (isClosed_eq continuous_snd continuous_const).union
      (isClosed_iUnion_of_finite hK)
  ext p
  constructor
  · rintro (hz | ⟨i, hi, r, hr, he⟩)
    · exact Or.inl hz
    · have te : t i p = r := by
        unfold t
        rw [he, ContinuousLinearMap.smul_apply, smul_eq_mul,
          mul_div_cancel_right₀ _ (hv i).ne']
      exact Or.inr (Set.mem_iUnion.mpr ⟨i, hi, te.symm ▸ hr.le, by rw [te, he]⟩)
  · rintro (hz | hu)
    · exact Or.inl hz
    · obtain ⟨i, hi, ht, he⟩ := Set.mem_iUnion.mp hu
      rcases ht.eq_or_lt with ht | ht
      · exact Or.inl (by rw [he, ← ht, zero_smul])
      · exact Or.inr ⟨i, hi, _, ht, he⟩

include hv in
lemma allowed_iff (F : DSh k (V n)) :
    Allowed α c F ↔
      ∀ (x : E n) (ψ : E n → ℝ) (hψ : ContDiff ℝ 1 ψ), ψ x = 0 →
        fderiv ℝ ψ x ≠ 0 → (x, fderiv ℝ ψ x) ∉ Lam α c → LocalVanishing F hψ x := by
  constructor
  · intro h x ψ hψ hx hd hl
    have hp : (x, fderiv ℝ ψ x) ∉ SS F := fun h' => hl (h _ h' hd)
    unfold SS at hp
    obtain ⟨W, _, hW, htest⟩ := not_not.mp
      (show ¬ ¬ ∃ W : Set (E n × Cov n), IsOpen W ∧ (x, fderiv ℝ ψ x) ∈ W ∧
        ∀ (y : E n) (φ : E n → ℝ) (hφ : ContDiff ℝ 1 φ), φ y = 0 →
          (y, fderiv ℝ φ y) ∈ W → LocalVanishing F hφ y from hp)
    exact htest x ψ hψ hx hW
  · intro h p hp hn
    by_contra hL
    refine hp ⟨_, (isClosed_lam_zero (c := c) v hv).isOpen_compl,
      not_or.mpr ⟨hn, hL⟩, ?_⟩
    intro x ψ hψ hx hmem
    exact h x ψ hψ hx (fun hz => hmem (Or.inl hz)) (fun hl => hmem (Or.inr hl))

lemma localVanishing_of_basis {F : DSh k (V n)} {ψ : E n → ℝ}
    {hψ : ContDiff ℝ 1 ψ} {x : E n}
    (h : ∀ U : Opens (V n), x ∈ U → ∃ W : Opens (V n), W ≤ U ∧ x ∈ W ∧
      ∀ i : ℤ, Function.Bijective (res F i (inf_le_left : W ⊓ below hψ ≤ W))) :
    LocalVanishing F hψ x := by
  intro i U hx
  obtain ⟨W, hw, hxw, hb⟩ := h U hx
  constructor
  · intro a ha
    refine ⟨W, hw, hxw, (hb i).injective ?_⟩
    rw [res_comp, res_zero, ← res_comp F i (inf_le_inf_right (below hψ) hw)
      (inf_le_left : U ⊓ below hψ ≤ U), ha, res_zero]
  · intro b
    exact ⟨W, hw, hxw, (hb i).surjective (res F i (inf_le_inf_right (below hψ) hw) b)⟩

/-
Precomposition with a morphism tests all shifted maps into a fixed target.
A triangle comparison and the short exact sequence of free sheaves on two
opens give the Mayer–Vietoris comparison used throughout the proof.
-/
section Triangles
open Pretriangulated Category Preadditive
variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ i : ℤ, (shiftFunctor D i).Additive] [Pretriangulated D]

def Tests (F : D) {A B : D} (f : A ⟶ B) : Prop :=
  ∀ i : ℤ, Function.Bijective (fun a : B ⟶ F⟦i⟧ => f ≫ a)

variable {F : D} {A B : D} {f : A ⟶ B}

lemma Tests.shift (h : Tests F f) (s : ℤ) : Tests F (((shiftFunctor _ s).map f)) := by
  intro i
  let e := (shiftFunctorAdd' D (i-s) s i (sub_add_cancel i s)).app F
  let l (Z : D) : (Z ⟶ F⟦i-s⟧) ≃ (Z⟦s⟧ ⟶ F⟦i⟧) :=
    (Functor.FullyFaithful.ofFullyFaithful (shiftFunctor D s)).homEquiv.trans
      (Iso.homCongr (Iso.refl _) e.symm)
  have hl (Z : D) (a : Z ⟶ F⟦i-s⟧) : l Z a = ((shiftFunctor _ s).map a) ≫ e.inv := by
    change 𝟙 _ ≫ ((shiftFunctor _ s).map a) ≫ e.inv = _
    rw [id_comp]
  refine (Function.Bijective.of_comp_iff _ (l B).bijective).mp ?_
  have eq : (fun a : B⟦s⟧ ⟶ F⟦i⟧ => ((shiftFunctor _ s).map f) ≫ a) ∘ l B =
      l A ∘ (fun a : B ⟶ F⟦i-s⟧ => f ≫ a) := by
    funext a
    simp only [Function.comp_apply, hl, Functor.map_comp, assoc]
  rw [eq]
  exact (l A).bijective.comp (h _)

lemma Tests.triangle {T T' : Triangle D} (u : T ⟶ T')
    (ht : T ∈ distTriang D) (ht' : T' ∈ distTriang D)
    (h₁ : Tests F u.hom₁) (h₂ : Tests F u.hom₂) : Tests F u.hom₃ := by
  intro i
  constructor
  · suffices ∀ a : T'.obj₃ ⟶ F⟦i⟧, u.hom₃ ≫ a = 0 → a = 0 by
      intro a b hab
      exact sub_eq_zero.mp (this (a - b) (by rw [comp_sub, show u.hom₃ ≫ a = u.hom₃ ≫ b from hab, sub_self]))
    intro a ha
    obtain ⟨b, rfl⟩ := T'.yoneda_exact₃ ht' a (by
      apply (h₂ i).injective
      change u.hom₂ ≫ T'.mor₂ ≫ a = u.hom₂ ≫ 0
      rw [← assoc, ← u.comm₂, assoc, ha, comp_zero, comp_zero])
    rw [← assoc, ← u.comm₃, assoc] at ha
    obtain ⟨d, hd⟩ := T.rotate.yoneda_exact₃ (rot_of_distTriang T ht)
      (((shiftFunctor _ (1 : ℤ)).map u.hom₁) ≫ b) ha
    obtain ⟨z, hz⟩ := (h₂.shift 1 i).surjective d
    have hb : b = T'.rotate.mor₃ ≫ z := by
      apply (h₁.shift 1 i).injective
      change ((shiftFunctor _ (1 : ℤ)).map u.hom₁) ≫ b = ((shiftFunctor _ (1 : ℤ)).map u.hom₁) ≫ T'.rotate.mor₃ ≫ z
      have he : T.rotate.mor₃ ≫ ((shiftFunctor _ (1 : ℤ)).map u.hom₂) =
          ((shiftFunctor _ (1 : ℤ)).map u.hom₁) ≫ T'.rotate.mor₃ := ((rotate D).map u).comm₃
      erw [hd, ← assoc, ← he, assoc, show ((shiftFunctor _ (1 : ℤ)).map u.hom₂) ≫ z = d from hz] <;> rfl
    erw [hb, ← assoc, show T'.mor₃ ≫ T'.rotate.mor₃ = 0 from
      comp_distTriang_mor_zero₂₃ _ (rot_of_distTriang T' ht'), zero_comp]
  · intro a
    obtain ⟨b, hb⟩ := (h₂ i).surjective (T.mor₂ ≫ a)
    change u.hom₂ ≫ b = T.mor₂ ≫ a at hb
    obtain ⟨c, hc⟩ := T'.yoneda_exact₂ ht' b (by
      apply (h₁ i).injective
      change u.hom₁ ≫ T'.mor₁ ≫ b = u.hom₁ ≫ 0
      rw [← assoc, ← u.comm₁, assoc, hb, ← assoc, comp_distTriang_mor_zero₁₂ _ ht,
        zero_comp, comp_zero])
    obtain ⟨d, hd⟩ := T.yoneda_exact₃ ht (a - u.hom₃ ≫ c)
      (by rw [comp_sub, ← assoc, u.comm₂, assoc, ← hc, hb, sub_self])
    obtain ⟨z, hz⟩ := (h₁.shift 1 i).surjective d
    refine ⟨T'.mor₃ ≫ z + c, ?_⟩
    change u.hom₃ ≫ (T'.mor₃ ≫ z + c) = a
    rw [comp_add, ← assoc, ← u.comm₃, assoc, show ((shiftFunctor _ (1 : ℤ)).map u.hom₁) ≫ z = d from hz,
      ← hd, sub_add_cancel]

lemma Tests.biprod_map {C : Type*} [Category C] [Preadditive C]
    [HasBinaryBiproducts C] (L : C ⥤ D) [L.Additive]
    {X Y X' Y' : C} {a : X ⟶ X'} {b : Y ⟶ Y'}
    (ha : Tests F (L.map a)) (hb : Tests F (L.map b)) :
    Tests F (L.map (biprod.map a b)) := by
  intro i
  have left (x : L.obj (X' ⊞ Y') ⟶ F⟦i⟧) :
      L.map (biprod.inl : X ⟶ X ⊞ Y) ≫ L.map (biprod.map a b) ≫ x =
        L.map a ≫ L.map biprod.inl ≫ x := by
    rw [← assoc, ← Functor.map_comp, biprod.inl_map, Functor.map_comp, assoc]
  have right (x : L.obj (X' ⊞ Y') ⟶ F⟦i⟧) :
      L.map (biprod.inr : Y ⟶ X ⊞ Y) ≫ L.map (biprod.map a b) ≫ x =
        L.map b ≫ L.map biprod.inr ≫ x := by
    rw [← assoc, ← Functor.map_comp, biprod.inr_map, Functor.map_comp, assoc]
  have ext {U V : C} (x y : L.obj (U ⊞ V) ⟶ F⟦i⟧)
      (hl : L.map biprod.inl ≫ x = L.map biprod.inl ≫ y)
      (hr : L.map biprod.inr ≫ x = L.map biprod.inr ≫ y) : x = y := by
    rw [← id_comp x, ← id_comp y, ← L.map_id, ← biprod.total,
      L.map_add, Functor.map_comp, Functor.map_comp, add_comp, add_comp,
      assoc, assoc, assoc, assoc, hl, hr]
  constructor
  · intro x y h
    change L.map (biprod.map a b) ≫ x = L.map (biprod.map a b) ≫ y at h
    refine ext x y ((ha i).injective ?_) ((hb i).injective ?_)
    · exact (left x).symm.trans ((congrArg (fun t => L.map biprod.inl ≫ t) h).trans (left y))
    · exact (right x).symm.trans ((congrArg (fun t => L.map biprod.inr ≫ t) h).trans (right y))
  · intro x
    obtain ⟨p, hp⟩ := (ha i).surjective (L.map biprod.inl ≫ x)
    obtain ⟨q, hq⟩ := (hb i).surjective (L.map biprod.inr ≫ x)
    refine ⟨L.map biprod.fst ≫ p + L.map biprod.snd ≫ q, ext _ _ ?_ ?_⟩
    · rw [left, comp_add, ← assoc, ← assoc, ← L.map_comp, ← L.map_comp,
        biprod.inl_fst, biprod.inl_snd, L.map_id, L.map_zero, id_comp, zero_comp, add_zero]
      exact hp
    · rw [right, comp_add, ← assoc, ← assoc, ← L.map_comp, ← L.map_comp,
        biprod.inr_fst, biprod.inr_snd, L.map_id, L.map_zero, id_comp, zero_comp, zero_add]
      exact hq
end Triangles

section MV
open Category Preadditive
variable {X : TopCat.{0}}
variable (k : Type) [CommRing k]

lemma free_mono {A B : Opens X} (f : A ⟶ B) :
    Mono ((freeSheaf k X).map f) := by
  let L := (yoneda (C := Opens X)) ⋙
    (Functor.whiskeringRight _ _ _).obj (ModuleCat.free k)
  have hL : Mono (L.map f) := by
    apply +allowSynthFailures NatTrans.mono_of_mono_app
    intro U
    change Mono ((ModuleCat.free k).map ((yoneda.map f).app U))
    rw [ModuleCat.mono_iff_injective]
    exact Finsupp.mapDomain_injective (f := ⇑((yoneda.map f).app U))
      (fun (i j : U.unop ⟶ A) _ => Subsingleton.elim i j)
  exact (presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} k)).map_mono (L.map f)

lemma free_square (U V : Opens X) :
    IsPushout
      ((freeSheaf k X).map (homOfLE (inf_le_left : U ⊓ V ≤ U)))
      ((freeSheaf k X).map (homOfLE (inf_le_right : U ⊓ V ≤ V)))
      ((freeSheaf k X).map (homOfLE (le_sup_left : U ≤ U ⊔ V)))
      ((freeSheaf k X).map (homOfLE (le_sup_right : V ≤ U ⊔ V))) := by
  let J := Opens.grothendieckTopology X
  let S := Opens.mayerVietorisSquare U V
  letI := (ModuleCat.adj k).isLeftAdjoint
  exact (S.isPushout.map (Sheaf.composeAndSheafify J (ModuleCat.free k))).of_iso
    ((Square.mapFunctor.mapIso
      (presheafToSheafCompComposeAndSheafifyIso J (ModuleCat.free k))).app
        (S.toSquare.map yoneda))

def mv (U V : Opens X) : ShortComplex (Sh k X) :=
  (free_square k U V).shortComplex

lemma mv_shortExact (U V : Opens X) : (mv k U V).ShortExact := by
  refine ShortComplex.ShortExact.mk' (free_square k U V).exact_shortComplex ?_
    (free_square k U V).epi_shortComplex_g
  have h : Mono ((mv k U V).f ≫ biprod.fst) := by
    change Mono (biprod.lift _ _ ≫ biprod.fst)
    erw [biprod.lift_fst]
    exact free_mono k _
  exact mono_of_mono _ biprod.fst

def mvMap {U V U' V' : Opens X} (u : U ≤ U') (v : V ≤ V') :
    mv k U V ⟶ mv k U' V' where
  τ₁ := (freeSheaf k X).map (homOfLE (inf_le_inf u v))
  τ₂ := biprod.map ((freeSheaf k X).map (homOfLE u)) ((freeSheaf k X).map (homOfLE v))
  τ₃ := (freeSheaf k X).map (homOfLE (sup_le_sup u v))
  comm₁₂ := by
    apply biprod.hom_ext
    · dsimp only [mv, CommSq.shortComplex_f]
      erw [assoc, biprod.lift_fst, assoc, biprod.map_fst, ← assoc, biprod.lift_fst,
        ← Functor.map_comp, ← Functor.map_comp] <;> rfl
    · dsimp only [mv, CommSq.shortComplex_f]
      erw [assoc, biprod.lift_snd, assoc, biprod.map_snd, ← assoc, biprod.lift_snd,
        comp_neg, neg_comp, ← Functor.map_comp, ← Functor.map_comp] <;> rfl
  comm₂₃ := by
    apply biprod.hom_ext'
    · dsimp only [mv, CommSq.shortComplex_g]
      erw [biprod.inl_map_assoc, biprod.inl_desc, biprod.inl_desc_assoc,
        ← Functor.map_comp, ← Functor.map_comp] <;> rfl
    · dsimp only [mv, CommSq.shortComplex_g]
      erw [biprod.inr_map_assoc, biprod.inr_desc, biprod.inr_desc_assoc,
        ← Functor.map_comp, ← Functor.map_comp] <;> rfl

variable {k}

def Good (F : DSh k X) {U V : Opens X} (u : U ≤ V) : Prop :=
  ∀ i : ℤ, Function.Bijective (res F i u)

variable {F : DSh k X} {A B C : Opens X}

lemma Good.trans {a : A ≤ B} {b : B ≤ C} (ha : Good F a) (hb : Good F b) :
    Good F (a.trans b) :=
  fun i => bijective_res_trans F i a b (ha i) (hb i)

lemma Good.refl (F : DSh k X) (A : Opens X) : Good F (le_refl A) :=
  fun i => bijective_res_of_eq F i _ rfl

lemma Good.of_left {a : A ≤ B} {b : B ≤ C} (ha : Good F a)
    (h : Good F (a.trans b)) : Good F b := by
  intro i
  apply (Function.Bijective.of_comp_iff' (ha i) _).mp
  rw [show res F i a ∘ res F i b = res F i (a.trans b) from
    funext (res_comp F i a b)]
  exact h i

lemma Good.of_right {a : A ≤ B} {b : B ≤ C} (hb : Good F b)
    (h : Good F (a.trans b)) : Good F a := by
  intro i
  apply (Function.Bijective.of_comp_iff _ (hb i)).mp
  rw [show res F i a ∘ res F i b = res F i (a.trans b) from
    funext (res_comp F i a b)]
  exact h i

lemma Good.union {U V U' V' : Opens X} {u : U ≤ U'} {v : V ≤ V'}
    (hu : Good F u) (hv : Good F v) (hi : Good F (inf_le_inf u v)) :
    Good F (sup_le_sup u v) := by
  let L := DerivedCategory.singleFunctor (Sh k X) 0
  let m := ShortComplex.ShortExact.singleTriangle.map (mv_shortExact k U V)
    (mv_shortExact k U' V') (mvMap k u v)
  have h₁ : Tests F (L.map ((freeSheaf k X).map (homOfLE u))) := hu
  have h₂ : Tests F (L.map ((freeSheaf k X).map (homOfLE v))) := hv
  exact Tests.triangle m (mv_shortExact k U V).singleTriangle_distinguished
    (mv_shortExact k U' V').singleTriangle_distinguished hi (Tests.biprod_map L h₁ h₂)

end MV

/-
The two extremal sign patterns at a face are its strict and weak positives.
For a nontrivial opposite pair, choose d into one chamber. Each active form
has a strict sign on d. A pair of opposite signs gives a positive combination
annihilating d. In rank two, all these combinations lie on the same positive
ray, since the kernel of evaluation at d in the active span is a line and
evaluation at v fixes the orientation. This yields the two-tube covering.
-/
section Faces

def posAt (α : ι → Cov n) (c : ι → ℝ) (x : E n) := {j | c j < α j x}
def weakAt (α : ι → Cov n) (c : ι → ℝ) (x : E n) := {j | c j ≤ α j x}

def lower (α : ι → Cov n) (c : ι → ℝ) (v : E n) (hv : ∀ i, 0 < α i v)
    (x : E n) : Region α c :=
  ⟨posAt α c x, by
    let T := upper (fun j => -α j) (fun j => -c j) (-v) (by simpa using hv) x
    obtain ⟨p, hp, hp'⟩ := T.property
    refine ⟨p, fun j hj => ?_, fun j hj => ?_⟩
    · have h : j ∉ T.val := by
        change ¬ -c j ≤ (-α j) x
        simpa using (show c j < α j x from hj)
      simpa using hp' j h
    · have h : j ∈ T.val := by
        change -c j ≤ (-α j) x
        simpa using le_of_not_gt (show ¬ c j < α j x from hj)
      simpa using hp j h⟩

lemma down_inter {R S B : Region α c} (h : R.val ∩ S.val = B.val) :
    down R ⊓ down S = down B := by
  ext Q
  let q := Topology.WithLowerSet.ofLowerSet Q
  change (q.val ⊆ R.val ∧ q.val ⊆ S.val) ↔ q.val ⊆ B.val
  rw [← h, Set.subset_inter_iff]

lemma tube_inter {R S B : Region α c} (h : R.val ∩ S.val = B.val) :
    tube R ⊓ tube S = tube B := by
  ext x
  change (x ∈ tube R ∧ x ∈ tube S) ↔ x ∈ tube B
  rw [mem_tube, mem_tube, mem_tube, ← h]
  constructor
  · rintro ⟨hr, hs⟩ j hj
    by_cases hj' : j ∈ R.val
    · exact hs j fun hjs => hj ⟨hj', hjs⟩
    · exact hr j hj'
  · intro hb
    exact ⟨fun j hj => hb j (fun h' => hj h'.1), fun j hj => hb j (fun h' => hj h'.2)⟩

lemma near_chamber {x : E n} {R : Region α c}
    (h₀ : posAt α c x ⊆ R.val) (h₁ : R.val ⊆ weakAt α c x)
    {U : Opens (V n)} (hx : x ∈ U) :
    ∃ y ∈ U, y ∈ tube R ∧ ∀ j ∈ R.val, c j < α j y := by
  obtain ⟨z, hz, hz'⟩ := R.property
  have hc : Continuous fun t : ℝ => x + t • (z - x) := by fun_prop
  have h : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), x + t • (z - x) ∈ U :=
    nhdsWithin_le_nhds (hc.continuousAt (U.isOpen.mem_nhds (by simpa using hx)))
  have ht' : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < t ∧ t < 1 := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with t ht ht'
    exact ⟨ht, ht'⟩
  obtain ⟨t, hy, ht, ht₁⟩ := (h.and ht').exists
  have hb : 0 ≤ 1 - t := sub_nonneg.mpr (le_of_lt ht₁)
  refine ⟨_, hy, fun j hj => ?_, fun j hj => ?_⟩
  · have hl : α j x ≤ c j := le_of_not_gt fun hg => hj (h₀ hg)
    have hp := mul_pos ht (sub_pos.mpr (hz' j hj))
    have hq := mul_nonneg hb (sub_nonneg.mpr hl)
    simp only [map_add, map_smul, map_sub, smul_eq_mul]
    linarith
  · have hl : c j ≤ α j x := h₁ hj
    have hp := mul_pos ht (sub_pos.mpr (hz j hj))
    have hq := mul_nonneg hb (sub_nonneg.mpr hl)
    simp only [map_add, map_smul, map_sub, smul_eq_mul]
    linarith

lemma kernel_rank {A : Type*} [AddCommGroup A] [Module ℝ A] [FiniteDimensional ℝ A]
    (f : Module.Dual ℝ A) (hf : f ≠ 0)
    {a : A} (ha : f a = 0) (ha' : a ≠ 0) :
    2 ≤ Module.finrank ℝ A ∧ (Module.finrank ℝ A = 2 →
      ∀ b : A, f b = 0 → ∃ t : ℝ, t • a = b) := by
  let w : LinearMap.ker f := ⟨a, ha⟩
  have hw : w ≠ 0 := fun h => ha' (congrArg Subtype.val h)
  have hk : 0 < Module.finrank ℝ (LinearMap.ker f) :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨w, hw⟩
  have hfk := Module.Dual.finrank_ker_add_one_of_ne_zero hf
  refine ⟨by omega, ?_⟩
  intro hr b hb
  have he : Module.finrank ℝ (LinearMap.ker f) = 1 := by omega
  obtain ⟨t, ht⟩ := exists_smul_eq_of_finrank_eq_one he hw (⟨b, hb⟩ : LinearMap.ker f)
  exact ⟨t, congrArg Subtype.val ht⟩

lemma rank_two_ray {W : Submodule ℝ (Cov n)} (hw : Module.finrank ℝ W = 2)
    {d u : E n} {a b r : Cov n} (ha : a ∈ W) (hb : b ∈ W) (hr : r ∈ W)
    (hd : r d ≠ 0) (had : a d = 0) (hbd : b d = 0)
    (hau : 0 < a u) (hbu : 0 < b u) :
    ∃ t : ℝ, 0 < t ∧ b = t • a := by
  let f : Module.Dual ℝ W :=
    { toFun := fun z => z.val d
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hf : f ≠ 0 := fun h => hd (congrArg (fun g : W →ₗ[ℝ] ℝ => g ⟨r, hr⟩) h)
  have hA : (⟨a, ha⟩ : W) ≠ 0 := fun h => hau.ne' (congrArg (fun g : W => g.val u) h)
  obtain ⟨t, ht⟩ := (kernel_rank (A := ↥W) (a := (⟨a, ha⟩ : W)) f hf had hA).2 hw (⟨b, hb⟩ : W) hbd
  have he : t • a = b := congrArg Subtype.val ht
  have htu : 0 < t * a u := by
    rw [← smul_eq_mul, ← ContinuousLinearMap.smul_apply, he]
    exact hbu
  exact ⟨t, pos_of_mul_pos_left htu hau.le, he.symm⟩

def blend (a b : Cov n) (d : E n) : Cov n := a d • b - b d • a

lemma blend_d (a b : Cov n) (d : E n) : blend a b d d = 0 := by
  simp only [blend, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

lemma blend_pos {a b : Cov n} {d u : E n} (ha : 0 < a d) (hb : b d < 0)
    (hau : 0 < a u) (hbu : 0 < b u) : 0 < blend a b d u := by
  simp only [blend, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  exact sub_pos.mpr ((mul_neg_of_neg_of_pos hb hau).trans (mul_pos ha hbu))

lemma blend_mem {a b : Cov n} {W : Submodule ℝ (Cov n)}
    (ha : a ∈ W) (hb : b ∈ W) (d : E n) : blend a b d ∈ W :=
  W.sub_mem (W.smul_mem _ hb) (W.smul_mem _ ha)

def AtFace (x : E n) (T L R : Region α c) : Prop :=
  Module.finrank ℝ (Submodule.span ℝ (α '' {j | α j x = c j})) = 2 ∧
    T.val = weakAt α c x ∧ L.val ∪ R.val = T.val ∧ L.val ∩ R.val = posAt α c x

lemma active_exclusive {x : E n} {T L R : Region α c} (h : AtFace x T L R)
    (j : ι) (hj : α j x = c j) : (j ∈ L.val ∧ j ∉ R.val) ∨ (j ∈ R.val ∧ j ∉ L.val) := by
  have hju : j ∈ L.val ∪ R.val := by
    rw [h.2.2.1, h.2.1]
    exact hj.ge
  have hji : j ∉ L.val ∩ R.val := by
    rw [h.2.2.2]
    exact not_lt.mpr hj.le
  rcases hju with hl | hr
  · exact Or.inl ⟨hl, fun hr => hji ⟨hl, hr⟩⟩
  · exact Or.inr ⟨hr, fun hl => hji ⟨hl, hr⟩⟩

lemma active_of_diff {x : E n} {T L R : Region α c} (h : AtFace x T L R)
    {j : ι} (hj : j ∈ T.val) (hl : j ∉ L.val ∩ R.val) : α j x = c j := by
  rw [h.2.1] at hj
  rw [h.2.2.2] at hl
  exact le_antisymm (le_of_not_gt hl) hj

lemma exists_active {x : E n} {T L R : Region α c} (h : AtFace x T L R)
    (hL : L ≠ T) (hR : R ≠ T) :
    (∃ j ∈ L.val, α j x = c j) ∧ ∃ j ∈ R.val, α j x = c j := by
  constructor
  · by_contra! hn
    apply hR
    apply Subtype.ext
    rw [← h.2.2.1]
    refine Set.Subset.antisymm Set.subset_union_right (Set.union_subset ?_ Set.Subset.rfl)
    intro j hj
    by_contra hj'
    exact hn j hj (active_of_diff h (by rw [← h.2.2.1]; exact Or.inl hj) (fun e => hj' e.2))
  · by_contra! hn
    apply hL
    apply Subtype.ext
    rw [← h.2.2.1]
    refine Set.Subset.antisymm Set.subset_union_left (Set.union_subset Set.Subset.rfl ?_)
    intro j hj
    by_contra hj'
    exact hn j hj (active_of_diff h (by rw [← h.2.2.1]; exact Or.inr hj) (fun e => hj' e.1))

include hv in
lemma separating_cover {x d : E n} {T L R : Region α c} (h : AtFace x T L R)
    {p : Cov n} (hp : 0 < p v) (hpd : p d = 0)
    (hpW : p ∈ Submodule.span ℝ (α '' {j | α j x = c j}))
    (hld : ∀ j, α j x = c j → j ∈ L.val → 0 < α j d)
    (hrd : ∀ j, α j x = c j → j ∈ R.val → α j d < 0) :
    ∀ y ∈ tube T, p y < p x → y ∈ tube L ⊔ tube R := by
  intro y hy hneg
  have fail {Q : Region α c} (hq : y ∉ tube Q) :
      ∃ j, j ∈ T.val ∧ j ∉ Q.val ∧ c j ≤ α j y := by
    rw [mem_tube] at hq
    push Not at hq
    obtain ⟨j, hj, hj'⟩ := hq
    exact ⟨j, Classical.byContradiction fun hn => (not_lt.mpr hj') (hy j hn), hj, hj'⟩
  by_contra hbad
  obtain ⟨i, hi, hir, hiy⟩ := fail (Q := R) (fun h' => hbad (Or.inr h'))
  obtain ⟨j, hj, hjl, hjy⟩ := fail (Q := L) (fun h' => hbad (Or.inl h'))
  have hix := active_of_diff h hi (fun e => hir e.2)
  have hjx := active_of_diff h hj (fun e => hjl e.1)
  have hid := hld i hix ((active_exclusive h i hix).resolve_right (fun e => hir e.1)).1
  have hjd := hrd j hjx ((active_exclusive h j hjx).resolve_left (fun e => hjl e.1)).1
  let W := Submodule.span ℝ (α '' {l | α l x = c l})
  have inW (l : ι) (hl : α l x = c l) : α l ∈ W :=
    Submodule.subset_span ⟨l, hl, rfl⟩
  obtain ⟨t, ht, he⟩ := rank_two_ray h.1
    hpW (blend_mem (inW i hix) (inW j hjx) d)
    (inW i hix) hid.ne' hpd (blend_d _ _ _) hp
    (blend_pos hid hjd (hv i) (hv j))
  have hn : blend (α i) (α j) d (y - x) < 0 := by
    rw [he, ContinuousLinearMap.smul_apply, smul_eq_mul, map_sub]
    exact mul_neg_of_pos_of_neg ht (sub_neg.mpr hneg)
  simp only [blend, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, map_sub, hix, hjx] at hn
  linarith [mul_nonpos_of_nonpos_of_nonneg hjd.le (sub_nonneg.mpr hiy),
    mul_nonneg hid.le (sub_nonneg.mpr hjy)]

include hv in
lemma separating_form {x : E n} {T L R : Region α c} (h : AtFace x T L R)
    (hL : L ≠ T) (hR : R ≠ T) :
    ∃ (p : Cov n) (d : E n), 0 < p v ∧ p d = 0 ∧ (x, p) ∉ Lam α c ∧
      (∀ j, α j x = c j → j ∈ L.val → 0 < α j d) ∧
      (∀ j, α j x = c j → j ∈ R.val → α j d < 0) ∧
      ∀ y ∈ tube T, p y < p x → y ∈ tube L ⊔ tube R := by
  obtain ⟨z, hz, hz'⟩ := L.property
  let d := z - x
  have hld (j : ι) (hj : α j x = c j) (hl : j ∈ L.val) : 0 < α j d := by
    rw [show d = z - x from rfl, map_sub, hj]
    exact sub_pos.mpr (hz j hl)
  have hrd (j : ι) (hj : α j x = c j) (hr : j ∈ R.val) : α j d < 0 := by
    have hn : j ∉ L.val := fun hl => by
      have he : j ∈ L.val ∩ R.val := ⟨hl, hr⟩
      rw [h.2.2.2] at he
      exact not_lt.mpr hj.le he
    rw [show d = z - x from rfl, map_sub, hj]
    exact sub_neg.mpr (hz' j hn)
  obtain ⟨⟨a, ha, ha'⟩, ⟨b, hb, hb'⟩⟩ := exists_active h hL hR
  let p := blend (α a) (α b) d
  have hp := blend_pos (hld a ha' ha) (hrd b hb' hb) (hv a) (hv b)
  have hpd : p d = 0 := blend_d _ _ _
  refine ⟨p, d, hp, hpd, ?_, hld, hrd, ?_⟩
  · rintro ⟨j, hj, t, ht, he⟩
    change α j x = c j at hj
    change p = t • α j at he
    rw [he, ContinuousLinearMap.smul_apply, smul_eq_mul] at hpd
    have hn := (mul_eq_zero.mp hpd).resolve_left ht.ne'
    rcases active_exclusive h j hj with hh | hh
    · exact (hld j hj hh.1).ne' hn
    · exact (hrd j hj hh.1).ne hn
  · have hw (j : ι) (hj : α j x = c j) : α j ∈ Submodule.span ℝ (α '' {j | α j x = c j}) :=
      Submodule.subset_span ⟨j, hj, rfl⟩
    exact separating_cover v hv h hp hpd (blend_mem (hw a ha') (hw b hb') d) hld hrd

end Faces

section Slices
def cut (p : Cov n) (x : E n) : Opens (V n) :=
  ⟨{y | p y < p x}, isOpen_lt p.continuous continuous_const⟩

lemma cut_convex (p : Cov n) (x : E n) : Convex ℝ (cut p x : Set (E n)) := by
  intro a ha b hb r s hr hs hrs
  change p (r • a + s • b) < p x
  rw [map_add, map_smul, map_smul]
  exact (convex_Iio (p x)) ha hb hr hs hrs

include hv in
lemma cut_vanish {F : DSh k (V n)} (h : Allowed α c F) {p : Cov n} {x : E n}
    (hp : p ≠ 0) (hxp : (x, p) ∉ Lam α c) :
    LocalVanishing F (ψ := fun y => p y - p x)
      (p.contDiff.sub contDiff_const) x := by
  have hd : fderiv ℝ (fun y => p y - p x) x = p := by
    rw [fderiv_sub_const, p.fderiv]
  apply (allowed_iff v hv F).mp h x _ _ (sub_self _)
  · rwa [hd]
  · rwa [hd]

lemma cut_eq (p : Cov n) (x : E n) :
    below (ψ := fun y => p y - p x) (p.contDiff.sub contDiff_const) = cut p x := by
  ext y
  exact (show p y - p x < 0 ↔ p y < p x from sub_neg)

def Meets (U : Opens (V n)) (R : Region α c) : Prop :=
  ∃ y ∈ U, y ∈ tube R ∧ ∀ j ∈ R.val, c j < α j y

lemma hits_chamber {x d : E n} {R : Region α c} {U : Opens (V n)} (hx : x ∈ U)
    {p : Cov n} (hp : p d < 0)
    (h₀ : posAt α c x ⊆ R.val) (h₁ : R.val ⊆ weakAt α c x)
    (hd : ∀ j, α j x = c j →
      (j ∈ R.val → 0 < α j d) ∧ (j ∉ R.val → α j d < 0)) :
    Meets (U ⊓ cut p x) R := by
  have hm : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), x + t • d ∈ U := by
    have hc : Continuous fun t : ℝ => x + t • d := by fun_prop
    exact nhdsWithin_le_nhds (hc.continuousAt (U.isOpen.mem_nhds (by simpa using hx)))
  have hs : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), ∀ j,
      (j ∈ R.val → c j < α j (x + t • d)) ∧ (j ∉ R.val → α j (x + t • d) < c j) := by
    refine Filter.eventually_all.mpr fun j => ?_
    have hc : Continuous fun t : ℝ => α j (x + t • d) := by fun_prop
    rcases lt_trichotomy (α j x) (c j) with h | h | h
    · have hn : j ∉ R.val := fun hj => not_le.mpr h (h₁ hj)
      have hz : α j (x + (0 : ℝ) • d) < c j := by simpa using h
      filter_upwards [nhdsWithin_le_nhds (hc.continuousAt.eventually_lt
        continuousAt_const hz)] with t ht
      exact ⟨fun hj => (hn hj).elim, fun _ => ht⟩
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : 0 < t := ht
      simp only [map_add, map_smul, smul_eq_mul, h, lt_add_iff_pos_right,
        add_lt_iff_neg_left]
      exact ⟨fun hj => mul_pos ht' ((hd j h).1 hj),
        fun hj => mul_neg_of_pos_of_neg ht' ((hd j h).2 hj)⟩
    · have hj : j ∈ R.val := h₀ h
      have hz : c j < α j (x + (0 : ℝ) • d) := by simpa using h
      filter_upwards [nhdsWithin_le_nhds (continuousAt_const.eventually_lt
        hc.continuousAt hz)] with t ht
      exact ⟨fun _ => ht, fun hn => (hn hj).elim⟩
  have ht : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, hu, ht', hs'⟩ := (hm.and (ht.and hs)).exists
  refine ⟨x + t • d, ⟨hu, ?_⟩, fun j hj => (hs' j).2 hj, fun j hj => (hs' j).1 hj⟩
  change p (x + t • d) < p x
  rw [map_add, map_smul, smul_eq_mul, add_lt_iff_neg_left]
  exact mul_neg_of_pos_of_neg ht' hp

include hv in
lemma hits_boundary {x d : E n} {R : Region α c} {U : Opens (V n)} (hx : x ∈ U)
    {p : Cov n} (hp : p d = 0) (hpv : 0 < p v)
    (h₀ : posAt α c x ⊆ R.val) (h₁ : R.val ⊆ weakAt α c x)
    (hd : ∀ j, α j x = c j →
      (j ∈ R.val → 0 < α j d) ∧ (j ∉ R.val → α j d < 0)) :
    Meets (U ⊓ cut p x) R := by
  have hs : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), ∀ j, α j x = c j →
      (j ∈ R.val → 0 < α j (d - t • v)) ∧ (j ∉ R.val → α j (d - t • v) < 0) := by
    refine Filter.eventually_all.mpr fun j => ?_
    by_cases hj : α j x = c j
    · have hc : Continuous fun t : ℝ => α j (d - t • v) := by fun_prop
      by_cases hm : j ∈ R.val
      · have hz : 0 < α j (d - (0 : ℝ) • v) := by simpa using (hd j hj).1 hm
        filter_upwards [nhdsWithin_le_nhds (continuousAt_const.eventually_lt
          hc.continuousAt hz)] with t ht _
        exact ⟨fun _ => ht, fun hn => (hn hm).elim⟩
      · have hz : α j (d - (0 : ℝ) • v) < 0 := by simpa using (hd j hj).2 hm
        filter_upwards [nhdsWithin_le_nhds (hc.continuousAt.eventually_lt
          continuousAt_const hz)] with t ht _
        exact ⟨fun h => (hm h).elim, fun _ => ht⟩
    · exact Filter.Eventually.of_forall fun _ h => (hj h).elim
  have ht : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht', hs'⟩ := (ht.and hs).exists
  refine hits_chamber hx (d := d - t • v) ?_ h₀ h₁ hs'
  rw [map_sub, map_smul, smul_eq_mul, hp, sub_neg]
  exact mul_pos ht' hpv

end Slices

section Transfer

lemma basis_inside {x : E n} {U : Opens (V n)} (hx : x ∈ U) :
    ∃ W : Opens (V n), W ≤ U ∧ x ∈ W ∧ Convex ℝ (W : Set (E n)) := by
  obtain ⟨r, hr, hru⟩ := Metric.isOpen_iff.mp U.isOpen x hx
  exact ⟨⟨Metric.ball x r, Metric.isOpen_ball⟩, hru, Metric.mem_ball_self hr,
    convex_ball x r⟩

lemma tests_from_germs {F : DSh k (V n)} {x : E n} {ψ : E n → ℝ}
    {hψ : ContDiff ℝ 1 ψ} (h : LocalVanishing F hψ x)
    {A B : Opens (V n)} (a : A ≤ B) (hx : x ∈ B)
    (hb : ∀ U : Opens (V n), U ≤ B → x ∈ U →
      ∃ W : Opens (V n), W ≤ U ∧ x ∈ W ∧
        ∃ (hw : W ≤ B) (hw' : W ⊓ below hψ ≤ A), Good F hw ∧ Good F hw') :
    Good F a := by
  intro i
  obtain ⟨W, _, hxw, hw, hw', hwg, _⟩ := hb B le_rfl hx
  obtain ⟨hi, hs⟩ := h i W hxw
  constructor
  · intro p q he
    have hpq : res F i a (p - q) = 0 := by
      unfold res at *
      erw [Preadditive.comp_sub, he, sub_self] <;> rfl
    have hz : res F i (inf_le_left : W ⊓ below hψ ≤ W) (res F i hw (p - q)) = 0 := by
      rw [res_comp, ← res_comp F i hw' a, hpq, res_zero]
    obtain ⟨D, hd, hxd, hd'⟩ := hi _ hz
    obtain ⟨Z, hz', _, hzB, _, hzg, _⟩ := hb D (hd.trans hw) hxd
    apply sub_eq_zero.mp
    apply (hzg i).injective
    rw [res_zero, ← res_comp F i hz' (hd.trans hw), ← res_comp F i hd hw, hd', res_zero]
  · intro p
    obtain ⟨D, hd, hxd, q, hq⟩ := hs (res F i hw' p)
    obtain ⟨Z, hz', _, hzB, hzA, hyg, hzg⟩ := hb D (hd.trans hw) hxd
    obtain ⟨r, hr⟩ := (hyg i).surjective (res F i hz' q)
    refine ⟨r, (hzg i).injective ?_⟩
    calc
      res F i hzA (res F i a r) =
          res F i (inf_le_left : Z ⊓ below hψ ≤ Z) (res F i hzB r) := by
            rw [res_comp, res_comp]
      _ = res F i (inf_le_inf_right (below hψ) hz')
          (res F i (inf_le_left : D ⊓ below hψ ≤ D) q) := by
            rw [hr, res_comp, res_comp]
      _ = res F i hzA p := by rw [hq, res_comp, res_comp]

lemma regular_restrict {F : DSh k (V n)} (h : Regular α c F)
    {U : Opens (V n)} {R : Region α c} (hc : Convex ℝ (U : Set (E n)))
    (hm : Meets U R) : Good F (inf_le_right : U ⊓ tube R ≤ tube R) := by
  obtain ⟨y, hu, hy, hs⟩ := hm
  exact h R _ _ (hc.inter (tube_convex R)) ⟨y, ⟨hu, hy⟩, hs⟩

lemma regular_union {F : DSh k (V n)} (h : Regular α c F) {U : Opens (V n)}
    {L R B : Region α c} (he : L.val ∩ R.val = B.val)
    (hc : Convex ℝ (U : Set (E n))) (hl : Meets U L) (hr : Meets U R)
    (hb : Meets U B) (hu : U ≤ tube L ⊔ tube R) : Good F hu := by
  have hi : Good F (inf_le_inf (inf_le_right : U ⊓ tube L ≤ tube L)
      (inf_le_right : U ⊓ tube R ≤ tube R)) := by
    have e : (U ⊓ tube L) ⊓ (U ⊓ tube R) = U ⊓ tube B := by
      rw [← tube_inter he]
      exact (inf_inf_distrib_left _ _ _).symm
    have hh : ∀ (A D : Opens (V n)), A = U ⊓ tube B → D = tube B →
        ∀ h' : A ≤ D, Good F h' := by
      rintro _ _ rfl rfl _
      exact regular_restrict h hc hb
    exact hh _ _ e (tube_inter he) _
  have hg := Good.union (regular_restrict h hc hl) (regular_restrict h hc hr) hi
  have e : (U ⊓ tube L) ⊔ (U ⊓ tube R) = U := by
    rw [← inf_sup_left, inf_eq_left.mpr hu]
  exact Good.of_left (a := e.le) (fun i => bijective_res_of_eq F i _ e) hg

def CrossOnSpace (α : ι → Cov n) (c : ι → ℝ) (F : DSh k (V n)) : Prop :=
  ∀ (x : E n) (T L R : Region α c) (hl : L ≤ T) (hr : R ≤ T),
    AtFace x T L R → Good F (sup_le (tube_mono hl) (tube_mono hr))

include hv in
lemma opposite_meets
    {x d : E n} {T L R : Region α c} (hl : L ≤ T) (hr : R ≤ T) (hf : AtFace x T L R)
    {p : Cov n} (hp : 0 < p v) (hpd : p d = 0)
    (hld : ∀ j, α j x = c j → j ∈ L.val → 0 < α j d)
    (hrd : ∀ j, α j x = c j → j ∈ R.val → α j d < 0)
    {W : Opens (V n)} (hxw : x ∈ W) :
    Meets (W ⊓ cut p x) L ∧ Meets (W ⊓ cut p x) R ∧
    Meets (W ⊓ cut p x) (lower α c v hv x) := by
  have hcl : Meets (W ⊓ cut p x) L := by
    apply hits_boundary v hv hxw hpd hp
      (fun j hj => (show j ∈ L.val ∩ R.val from by rw [hf.2.2.2]; exact hj).1)
      (fun j hj => by rw [← hf.2.1]; exact hl hj)
    intro j hj
    exact ⟨hld j hj, fun hn => hrd j hj
      ((active_exclusive hf j hj).resolve_left (fun e => hn e.1)).1⟩
  have hcr : Meets (W ⊓ cut p x) R := by
    have hpd' : p (-d) = 0 := by rw [map_neg, hpd, neg_zero]
    apply hits_boundary v hv hxw hpd' hp
      (fun j hj => (show j ∈ L.val ∩ R.val from by rw [hf.2.2.2]; exact hj).2)
      (fun j hj => by rw [← hf.2.1]; exact hr hj)
    intro j hj
    rw [map_neg]
    exact ⟨fun hjr => neg_pos.mpr (hrd j hj hjr), fun hn => neg_neg_of_pos (hld j hj
      ((active_exclusive hf j hj).resolve_right (fun e => hn e.1)).1)⟩
  have hcb : Meets (W ⊓ cut p x) (lower α c v hv x) := by
    refine hits_chamber (d := -v) hxw (by rw [map_neg]; exact neg_neg_of_pos hp)
      Set.Subset.rfl (fun j hj => le_of_lt (show c j < α j x from hj)) ?_
    intro j hj
    exact ⟨fun hm => (not_lt.mpr hj.le hm).elim, fun _ => by
      rw [map_neg]; exact neg_neg_of_pos (hv j)⟩
  exact ⟨hcl, hcr, hcb⟩

include hv in
lemma opposite_restrict {F : DSh k (V n)} (hF : Regular α c F)
    {x d : E n} {T L R : Region α c} (hl : L ≤ T) (hr : R ≤ T) (hf : AtFace x T L R)
    {p : Cov n} (hp : 0 < p v) (hpd : p d = 0)
    (hld : ∀ j, α j x = c j → j ∈ L.val → 0 < α j d)
    (hrd : ∀ j, α j x = c j → j ∈ R.val → α j d < 0)
    {W : Opens (V n)} (hxw : x ∈ W) (hc : Convex ℝ (W : Set (E n)))
    (ha : W ⊓ cut p x ≤ tube L ⊔ tube R) : Good F ha := by
  have hB : L.val ∩ R.val = (lower α c v hv x).val := hf.2.2.2
  obtain ⟨hcl, hcr, hcb⟩ := opposite_meets v hv hl hr hf hp hpd hld hrd hxw
  exact regular_union hF hB (hc.inter (cut_convex p x)) hcl hcr hcb ha

include hv in
lemma cross_of_allowed {F : DSh k (V n)} (hF : Regular α c F)
    (h : Allowed α c F) : CrossOnSpace α c F := by
  intro x T L R hl hr hf
  by_cases hL : L = T
  · subst L
    exact fun i => bijective_res_of_eq F i _ (sup_eq_left.mpr (tube_mono hr))
  by_cases hR : R = T
  · subst R
    exact fun i => bijective_res_of_eq F i _ (sup_eq_right.mpr (tube_mono hl))
  obtain ⟨p, d, hp, hpd, hxp, hld, hrd, hcover⟩ := separating_form v hv hf hL hR
  have hp' : p ≠ 0 := fun he => hp.ne' (by rw [he]; rfl)
  have hvan := cut_vanish v hv h hp' hxp
  have hx : x ∈ tube T := by
    intro j hj
    exact lt_of_not_ge fun h' => hj (by rw [hf.2.1]; exact h')
  have leT : posAt α c x ⊆ T.val := fun j hj => by
    rw [hf.2.1]
    exact le_of_lt (show c j < α j x from hj)
  refine tests_from_germs hvan _ hx ?_
  intro U hu hxu
  obtain ⟨W, hw, hxw, hc⟩ := basis_inside hxu
  have hwT := hw.trans hu
  have hcut : W ⊓ cut p x ≤ tube L ⊔ tube R :=
    fun y hy => hcover y (hwT hy.1) hy.2
  have hsub : W ⊓ below (ψ := fun y => p y - p x) (p.contDiff.sub contDiff_const) ≤
      tube L ⊔ tube R := by rw [cut_eq]; exact hcut
  refine ⟨W, hw, hxw, hwT, hsub, ?_, ?_⟩
  · obtain ⟨y, hy, _, hy'⟩ := near_chamber (R := T) leT hf.2.1.le hxw
    exact hF T W hwT hc ⟨y, hy, hy'⟩
  · have lift (A : Opens (V n)) (he : A = cut p x) (ha : W ⊓ A ≤ tube L ⊔ tube R) :
        Good F ha := by
      subst A
      exact opposite_restrict v hv hF hl hr hf hp hpd hld hrd hxw hc ha
    exact lift _ (cut_eq p x) hsub

end Transfer

section Pull
open Category
variable {X Y : TopCat.{0}}

def moduleAdj (k : Type) [CommRing k] (X : TopCat.{0}) :=
  ((ModuleCat.adj k).whiskerRight (Opens X)ᵒᵖ).comp
    (sheafificationAdjunction (Opens.grothendieckTopology X) (ModuleCat.{0} k))

def freeSections (U : Opens X) (F : Sh k X) :
    ((freeSheaf k X).obj U ⟶ F) ≃ F.obj.obj (op U) :=
  ((moduleAdj k X).homEquiv (yoneda.obj U) F).trans yonedaEquiv

lemma freeSections_left {U V : Opens X} {F : Sh k X}
    (g : U ⟶ V) (a : (freeSheaf k X).obj V ⟶ F) :
    freeSections U F ((freeSheaf k X).map g ≫ a) =
      F.obj.map g.op (freeSections V F a) := by
  change yonedaEquiv ((moduleAdj k X).homEquiv _ _
    ((freeSheaf k X).map g ≫ a)) = _
  erw [(moduleAdj k X).homEquiv_naturality_left (yoneda.map g) a, ← yonedaEquiv_naturality]
  rfl

lemma freeSections_right {U : Opens X} {F G : Sh k X}
    (a : (freeSheaf k X).obj U ⟶ F) (b : F ⟶ G) :
    freeSections U G (a ≫ b) = b.hom.app (op U) (freeSections U F a) := by
  change yonedaEquiv ((moduleAdj k X).homEquiv (yoneda.obj U) G (a ≫ b)) = _
  erw [Adjunction.homEquiv_naturality_right, yonedaEquiv_comp]

def inverseSections (f : X ⟶ Y) (U : Opens Y) (F : Sh k X) :
    ((TopCat.Sheaf.pullback (ModuleCat k) f).obj ((freeSheaf k Y).obj U) ⟶ F) ≃
      F.obj.obj (op ((Opens.map f).obj U)) :=
  ((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat k) f).homEquiv _ F).trans
    (freeSections U _)

lemma inverseSections_right (f : X ⟶ Y) {U : Opens Y} {F G : Sh k X}
    (a : (TopCat.Sheaf.pullback (ModuleCat k) f).obj ((freeSheaf k Y).obj U) ⟶ F)
    (b : F ⟶ G) :
    inverseSections f U G (a ≫ b) =
      b.hom.app (op ((Opens.map f).obj U)) (inverseSections f U F a) := by
  unfold inverseSections
  erw [Equiv.trans_apply, Adjunction.homEquiv_naturality_right, freeSections_right]

lemma inverseSections_left (f : X ⟶ Y) {U V : Opens Y} {F : Sh k X}
    (g : U ⟶ V)
    (a : (TopCat.Sheaf.pullback (ModuleCat k) f).obj ((freeSheaf k Y).obj V) ⟶ F) :
    inverseSections f U F ((TopCat.Sheaf.pullback (ModuleCat k) f).map
      ((freeSheaf k Y).map g) ≫ a) =
        F.obj.map ((Opens.map f).map g).op (inverseSections f V F a) := by
  unfold inverseSections
  erw [Equiv.trans_apply, Adjunction.homEquiv_naturality_left, freeSections_left]
  rfl

variable (k : Type) [CommRing k] (f : X ⟶ Y)

def freeInverse (U : Opens Y) :
    (freeSheaf k X).obj ((Opens.map f).obj U) ≅
      (TopCat.Sheaf.pullback (ModuleCat k) f).obj ((freeSheaf k Y).obj U) where
  hom := (freeSections _ _).symm (inverseSections f U _ (𝟙 _))
  inv := (inverseSections f U _).symm (freeSections _ _ (𝟙 _))
  hom_inv_id := by
    apply (freeSections _ _).injective
    rw [freeSections_right, Equiv.apply_symm_apply, ← inverseSections_right,
      id_comp, Equiv.apply_symm_apply]
  inv_hom_id := by
    apply (inverseSections f U _).injective
    rw [inverseSections_right, Equiv.apply_symm_apply, ← freeSections_right, id_comp,
      Equiv.apply_symm_apply]

lemma freeInverse_natural {U V : Opens Y} (g : U ⟶ V) :
    (freeSheaf k X).map ((Opens.map f).map g) ≫ (freeInverse k f V).hom =
      (freeInverse k f U).hom ≫
        (TopCat.Sheaf.pullback (ModuleCat k) f).map ((freeSheaf k Y).map g) := by
  apply (freeSections _ _).injective
  rw [freeSections_left, freeSections_right]
  dsimp only [freeInverse]
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply,
    ← inverseSections_left, ← inverseSections_right, id_comp, comp_id]

abbrev inverseD (f : X ⟶ Y) :=
  (TopCat.Sheaf.pullback (ModuleCat k) f).mapDerivedCategory

abbrev basisD (U : Opens X) :=
  (DerivedCategory.singleFunctor (Sh k X) 0).obj ((freeSheaf k X).obj U)

def basisInverse (U : Opens Y) :
    basisD k ((Opens.map f).obj U) ≅ (inverseD k f).obj (basisD k U) :=
  (DerivedCategory.singleFunctor (Sh k X) 0).mapIso (freeInverse k f U) ≪≫
    ((TopCat.Sheaf.pullback (ModuleCat k) f).mapDerivedCategorySingleFunctor 0).symm.app _

lemma basisInverse_natural {U V : Opens Y} (g : U ⟶ V) :
    (DerivedCategory.singleFunctor (Sh k X) 0).map
      ((freeSheaf k X).map ((Opens.map f).map g)) ≫ (basisInverse k f V).hom =
      (basisInverse k f U).hom ≫ (inverseD k f).map
        ((DerivedCategory.singleFunctor (Sh k Y) 0).map ((freeSheaf k Y).map g)) := by
  let P := TopCat.Sheaf.pullback (ModuleCat k) f
  let L := DerivedCategory.singleFunctor (Sh k X) 0
  have he := (P.mapDerivedCategorySingleFunctor 0).inv.naturality
    ((freeSheaf k Y).map g)
  dsimp only [Functor.comp_map] at he
  dsimp only [basisInverse, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Iso.symm_hom,
    inverseD]
  rw [← assoc, ← Functor.map_comp, freeInverse_natural, Functor.map_comp, assoc,
    assoc, he]

variable {k}

def mapHH [Functor.Full (inverseD k f)] [Functor.Faithful (inverseD k f)] (F : DSh k Y)
    (i : ℤ) (U : Opens Y) : HH F i U ≃ HH ((inverseD k f).obj F) i ((Opens.map f).obj U) :=
  (Functor.FullyFaithful.ofFullyFaithful (inverseD k f)).homEquiv.trans
    (Iso.homCongr (basisInverse k f U).symm ((inverseD k f).commShiftIso i |>.app F))

lemma mapHH_natural [Functor.Full (inverseD k f)] [Functor.Faithful (inverseD k f)]
    (F : DSh k Y) (i : ℤ) {U V : Opens Y} (g : U ≤ V) (a : HH F i V) :
    mapHH f F i U (res F i g a) = res ((inverseD k f).obj F) i
      (leOfHom ((Opens.map f).map (homOfLE g))) (mapHH f F i V a) := by
  unfold res
  change (basisInverse k f U).hom ≫ (inverseD k f).map
      ((DerivedCategory.singleFunctor (Sh k Y) 0).map ((freeSheaf k Y).map (homOfLE g)) ≫ a) ≫
      ((inverseD k f).commShiftIso i).hom.app F =
    (DerivedCategory.singleFunctor (Sh k X) 0).map
      ((freeSheaf k X).map ((Opens.map f).map (homOfLE g))) ≫
      (basisInverse k f V).hom ≫ (inverseD k f).map a ≫ ((inverseD k f).commShiftIso i).hom.app F
  erw [(inverseD k f).map_comp, assoc ((inverseD k f).map _) ((inverseD k f).map a),
    ← assoc (basisInverse k f U).hom, ← basisInverse_natural k f (homOfLE g),
    assoc ((DerivedCategory.singleFunctor (Sh k X) 0).map _) (basisInverse k f V).hom]

lemma good_inverse_iff [Functor.Full (inverseD k f)] [Functor.Faithful (inverseD k f)]
    (F : DSh k Y) {U V : Opens Y} (g : U ≤ V) :
    Good ((inverseD k f).obj F) (leOfHom ((Opens.map f).map (homOfLE g))) ↔
      Good F g := by
  apply forall_congr'
  intro i
  rw [← Function.Bijective.of_comp_iff _ (mapHH f F i V).bijective,
    ← Function.Bijective.of_comp_iff' (mapHH f F i U).bijective (res F i g)]
  have he : res ((inverseD k f).obj F) i (leOfHom ((Opens.map f).map (homOfLE g))) ∘
      (mapHH f F i V) = (mapHH f F i U) ∘ res F i g :=
    funext (fun a => (mapHH_natural f F i g a).symm)
  rw [he]

end Pull

lemma good_congr {X : TopCat.{0}} {F : DSh k X} {U V U' V' : Opens X}
    {h : U ≤ V} {h' : U' ≤ V'} (ha : U = U') (hb : V = V') : Good F h ↔ Good F h' := by
  subst U' V'
  rfl

lemma cross_pull_iff [Functor.Full (pull k α c v hv)] [Functor.Faithful (pull k α c v hv)]
    (M : DSh k (P α c)) :
    CrossOnSpace α c ((pull k α c v hv).obj M) ↔ CrossingExact M := by
  haveI : (inverseD k (regionMap α c v hv)).Full := ‹(pull k α c v hv).Full›
  haveI : (inverseD k (regionMap α c v hv)).Faithful := ‹(pull k α c v hv).Faithful›
  have he (T L R : Region α c) (hl : L ≤ T) (hr : R ≤ T) :
      Good ((pull k α c v hv).obj M) (sup_le (tube_mono hl) (tube_mono hr)) ↔
      Good M (sup_le (fun _ h => le_trans h hl) (fun _ h => le_trans h hr) :
        down L ⊔ down R ≤ down T) := by
    rw [← good_inverse_iff (regionMap α c v hv)]
    apply good_congr
    · rw [← preimage_down v hv L, ← preimage_down v hv R]
      rfl
    · exact (preimage_down v hv T).symm
  constructor
  · intro h x T L R hl hr ha ht hu hi
    exact (he T L R hl hr).mp (h x T L R hl hr ⟨ha, ht, hu, hi⟩)
  · intro h x T L R hl hr hf
    exact (he T L R hl hr).mpr (h x T L R hl hr hf.1 hf.2.1 hf.2.2.1 hf.2.2.2)

/-
A section class has a germ in degree-zero homology. To lift a germ, use
cycles of a representative complex. To kill a class with zero germ, apply
the same construction to its fiber triangle, obtaining an epimorphism
which kills it. Epimorphisms of module sheaves lift sections locally.
-/
section Homology
open Category DerivedCategory Pretriangulated
variable {C : Type*} [Category C] [Abelian C] [HasDerivedCategory C]

lemma cover_by_single (F : DerivedCategory C) :
    ∃ (A : C) (a : (singleFunctor C 0).obj A ⟶ F),
      Epi ((homologyFunctor C 0).map a) := by
  let K := Q.objPreimage F
  let g : (HomologicalComplex.single C (.up ℤ) 0).obj (K.cycles 0) ⟶ K :=
    HomologicalComplex.mkHomFromSingle (K.iCycles 0) fun j _ => K.iCycles_d 0 j
  have hg : HomologicalComplex.cyclesMap g 0 =
      (HomologicalComplex.singleObjCyclesSelfIso (.up ℤ) 0 (K.cycles 0)).hom := by
    rw [← cancel_mono (K.iCycles 0), HomologicalComplex.cyclesMap_i,
      HomologicalComplex.singleObjCyclesSelfIso_hom, assoc]
    dsimp only [g]
    rw [HomologicalComplex.mkHomFromSingle_f]
  have he : Epi (HomologicalComplex.homologyMap g 0) := by
    have h := HomologicalComplex.homologyπ_naturality g 0
    rw [hg] at h
    exact epi_of_epi_fac h
  have he' : Epi ((homologyFunctor C 0).map (Q.map g)) := by
    have h := homologyFunctorFactors_hom_naturality g 0
    rw [((homologyFunctorFactors C 0).app K).eq_comp_inv.mpr h]
    exact epi_comp' (epi_comp' (by infer_instance) he) (by infer_instance)
  refine ⟨K.cycles 0, Q.map g ≫ (Q.objObjPreimageIso F).hom, ?_⟩
  erw [(homologyFunctor C 0).map_comp]
  exact epi_comp' he' (by infer_instance)

lemma erase_on_cover {A : C} {F : DerivedCategory C}
    (a : (singleFunctor C 0).obj A ⟶ F)
    (ha : (homologyFunctor C 0).map a = 0) :
    ∃ (B : C) (q : B ⟶ A), Epi q ∧ (singleFunctor C 0).map q ≫ a = 0 := by
  obtain ⟨X, g, h, ht⟩ := distinguished_cocone_triangle₁ a
  have hg : Epi ((homologyFunctor C 0).map g) :=
    (ShortComplex.exact_iff_epi ((shortComplexOfDistTriangle _ ht).map
      (homologyFunctor C 0)) ha).mp ((homologyFunctor C 0).map_distinguished_exact _ ht)
  obtain ⟨B, b, hb⟩ := cover_by_single X
  obtain ⟨q, hq⟩ := (singleFunctor C 0).map_surjective (b ≫ g)
  have e : Epi ((homologyFunctor C 0).map ((singleFunctor C 0).map q)) := by
    rw [hq, Functor.map_comp]
    infer_instance
  have eq := (singleFunctorCompHomologyFunctorIso C 0).hom.naturality q
  dsimp only [Functor.comp_map, Functor.id_map] at eq
  refine ⟨B, q, epi_of_epi_fac eq.symm, ?_⟩
  have hga : g ≫ a = 0 := comp_distTriang_mor_zero₁₂ _ ht
  rw [hq, assoc, hga, comp_zero]

end Homology

section Germs
open Category DerivedCategory
variable {X : TopCat.{0}} {U V : Opens X} {F G : Sh k X}

lemma lift_on_neighbourhood (q : F ⟶ G) [Epi q]
    (s : (freeSheaf k X).obj U ⟶ G) {x : X} (hx : x ∈ U) :
    ∃ (W : Opens X) (hw : W ≤ U), x ∈ W ∧
      ∃ a : (freeSheaf k X).obj W ⟶ F,
        a ≫ q = (freeSheaf k X).map (homOfLE hw) ≫ s := by
  have h := (TopCat.Sheaf.isLocallySurjective_iff_epi q).mpr inferInstance
  obtain ⟨W, hw, ⟨a, ha⟩, hxw⟩ :=
    (TopCat.Presheaf.isLocallySurjective_iff q.hom).mp h U (freeSections U G s) x hx
  refine ⟨W, hw, hxw, (freeSections W F).symm a, (freeSections W G).injective ?_⟩
  rw [freeSections_right, Equiv.apply_symm_apply, freeSections_left]
  exact ha

abbrev H₀ (X : TopCat.{0}) (k : Type) [CommRing k] := homologyFunctor (Sh k X) 0
abbrev S₀ (X : TopCat.{0}) (k : Type) [CommRing k] := singleFunctor (Sh k X) 0

def edge (A : DSh k X) (U : Opens X) (a : basisD k U ⟶ A) :
    (freeSheaf k X).obj U ⟶ (H₀ X k).obj A :=
  (singleFunctorCompHomologyFunctorIso (Sh k X) 0).inv.app _ ≫ (H₀ X k).map a

lemma edge_natural {A : DSh k X} (a : basisD k U ⟶ A) (g : V ⟶ U) :
    edge A V ((S₀ X k).map ((freeSheaf k X).map g) ≫ a) =
      (freeSheaf k X).map g ≫ edge A U a := by
  unfold edge
  have e := (singleFunctorCompHomologyFunctorIso (Sh k X) 0).inv.naturality
    ((freeSheaf k X).map g)
  dsimp only [Functor.comp_map, Functor.id_map] at e
  erw [(H₀ X k).map_comp, ← assoc, ← e, assoc]

lemma edge_lift (A : DSh k X) (s : (freeSheaf k X).obj U ⟶ (H₀ X k).obj A)
    {x : X} (hx : x ∈ U) :
    ∃ (V : Opens X) (h : V ≤ U), x ∈ V ∧
      ∃ a : basisD k V ⟶ A, edge A V a = (freeSheaf k X).map (homOfLE h) ≫ s := by
  obtain ⟨B, b, hb⟩ := cover_by_single A
  obtain ⟨V, h, hxv, a, ha⟩ := lift_on_neighbourhood ((H₀ X k).map b) s hx
  let i := singleFunctorCompHomologyFunctorIso (Sh k X) 0
  refine ⟨V, h, hxv, (S₀ X k).map (a ≫ i.hom.app B) ≫ b, ?_⟩
  have e := i.inv.naturality (a ≫ i.hom.app B)
  dsimp only [Functor.comp_map, Functor.id_map] at e
  unfold edge
  erw [(H₀ X k).map_comp, ← assoc, ← e, assoc, assoc, Iso.hom_inv_id_app_assoc, ha]

lemma edge_erase {A : DSh k X} (a : basisD k U ⟶ A)
    (ha : edge A U a = 0) {x : X} (hx : x ∈ U) :
    ∃ (V : Opens X) (h : V ≤ U), x ∈ V ∧
      (S₀ X k).map ((freeSheaf k X).map (homOfLE h)) ≫ a = 0 := by
  have hz : (H₀ X k).map a = 0 := by
    rw [← cancel_epi ((singleFunctorCompHomologyFunctorIso (Sh k X) 0).inv.app
      ((freeSheaf k X).obj U)), comp_zero]
    exact ha
  obtain ⟨B, q, hq, he⟩ := erase_on_cover a hz
  obtain ⟨V, h, hxv, b, hb⟩ := lift_on_neighbourhood q (𝟙 _) hx
  rw [comp_id] at hb
  refine ⟨V, h, hxv, ?_⟩
  rw [← hb, Functor.map_comp, assoc, he, comp_zero]

end Germs

section LinearTests
include hv in
lemma generic_direction {x : E n} {p : Cov n} (hp : 0 < p v) (hl : (x, p) ∉ Lam α c) :
    ∃ d : E n, p d = 0 ∧ ∀ j, α j x = c j → α j d ≠ 0 := by
  let J := {j : ι // α j x = c j}
  let f : J → Module.Dual ℝ (E n) := fun i => (α i.val).toLinearMap
  have h (i : J) : ∃ d ∈ LinearMap.ker p.toLinearMap, f i d ≠ 0 := by
    by_contra! hn
    apply hl
    refine ⟨i.val, i.property, p v / α i.val v, div_pos hp (hv i.val), ?_⟩
    ext y
    have hy : p (p v • y - p y • v) = 0 := by
      simp only [map_sub, map_smul, smul_eq_mul]
      ring
    have h' : α i.val (p v • y - p y • v) = 0 := hn _ hy
    rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, sub_eq_zero] at h'
    rw [ContinuousLinearMap.smul_apply, smul_eq_mul, div_mul_eq_mul_div,
      eq_div_iff (hv i.val).ne']
    exact h'.symm
  obtain ⟨d, hd, hd'⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists
    (LinearMap.ker p.toLinearMap) f h
  exact ⟨d, hd, fun j hj => hd' ⟨j, hj⟩⟩

lemma local_signs (x d : E n) (hn : ∀ j, α j x = c j → α j d ≠ 0) :
    ∃ R : Region α c, posAt α c x ⊆ R.val ∧ R.val ⊆ weakAt α c x ∧
      ∀ j, α j x = c j → (j ∈ R.val ↔ 0 < α j d) := by
  let S : Set ι := {j | c j < α j x ∨ (α j x = c j ∧ 0 < α j d)}
  have h₀ : posAt α c x ⊆ S := fun _ h => Or.inl h
  have h₁ : S ⊆ weakAt α c x := by
    rintro j (hj | ⟨hj, _⟩)
    · exact le_of_lt hj
    · exact hj.ge
  have h₂ (j : ι) (hj : α j x = c j) : j ∈ S ↔ 0 < α j d := by
    simp [S, hj]
  have h : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), ∀ j,
      (j ∈ S → c j < α j (x + t • d)) ∧ (j ∉ S → α j (x + t • d) < c j) := by
    refine Filter.eventually_all.mpr fun j => ?_
    have hc : Continuous fun t : ℝ => α j (x + t • d) := by fun_prop
    rcases lt_trichotomy (α j x) (c j) with ha | ha | ha
    · have hz : α j (x + (0 : ℝ) • d) < c j := by simpa using ha
      filter_upwards [nhdsWithin_le_nhds (hc.continuousAt.eventually_lt
        continuousAt_const hz)] with t ht
      exact ⟨fun hj => (not_le.mpr ha (h₁ hj)).elim, fun _ => ht⟩
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : 0 < t := ht
      simp only [map_add, map_smul, smul_eq_mul, ha, lt_add_iff_pos_right,
        add_lt_iff_neg_left, h₂ j ha]
      exact ⟨fun hj => mul_pos ht' hj, fun hj => mul_neg_of_pos_of_neg ht'
        (lt_of_le_of_ne (le_of_not_gt hj) (hn j ha))⟩
    · have hz : c j < α j (x + (0 : ℝ) • d) := by simpa using ha
      filter_upwards [nhdsWithin_le_nhds (continuousAt_const.eventually_lt
        hc.continuousAt hz)] with t ht
      exact ⟨fun _ => ht, fun hj => (hj (h₀ ha)).elim⟩
  obtain ⟨t, ht⟩ := h.exists
  exact ⟨⟨S, x + t • d, fun j hj => (ht j).1 hj, fun j hj => (ht j).2 hj⟩, h₀, h₁, h₂⟩
end LinearTests

section Converse

def incident (α : ι → Cov n) (c : ι → ℝ) (x : E n) :=
  Submodule.span ℝ (α '' {j | α j x = c j})

lemma direction_outside {W : Submodule ℝ (Cov n)} {p : Cov n} (hp : p ∉ W) :
    ∃ z : E n, p z < 0 ∧ ∀ b ∈ W, b z = 0 := by
  let q : Cov n →ₗ[ℝ] Module.Dual ℝ (E n) :=
    { toFun := fun a => a.toLinearMap
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let J := W.map q
  have hp' : q p ∉ J.dualCoannihilator.dualAnnihilator := by
    rw [Subspace.dualCoannihilator_dualAnnihilator_eq]
    rintro ⟨b, hb, he⟩
    have : b = p := by
      ext x
      exact congrArg (fun l : Module.Dual ℝ (E n) => l x) he
    exact hp (this ▸ hb)
  rw [Submodule.mem_dualAnnihilator] at hp'
  push Not at hp'
  obtain ⟨d, hd, hd'⟩ := hp'
  have h (b : Cov n) (hb : b ∈ W) : b d = 0 :=
    (Submodule.mem_dualCoannihilator _).mp hd (q b) ⟨b, hb, rfl⟩
  rcases (show p d ≠ 0 from hd').lt_or_gt with hn | hn
  · exact ⟨d, hn, h⟩
  · exact ⟨-d, by rw [map_neg]; exact neg_neg_of_pos hn,
      fun b hb => by rw [map_neg, h b hb, neg_zero]⟩

include hv in
lemma top_direction {x : E n} {p : Cov n} (hp : p ≠ 0)
    (h : p v ≤ 0 ∨ p ∉ incident α c x) :
    ∃ d : E n, p d < 0 ∧ ∀ j, α j x = c j → 0 < α j d := by
  rcases h with h | h
  · obtain ⟨z, hz, _⟩ := direction_outside (W := ⊥) (p := p) (by simpa using hp)
    have ht : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), ∀ j, 0 < α j (v + t • z) := by
      refine Filter.eventually_all.mpr fun j => ?_
      have hc : Continuous fun t : ℝ => α j (v + t • z) := by fun_prop
      have h₀ : 0 < α j (v + (0 : ℝ) • z) := by simpa using hv j
      exact nhdsWithin_le_nhds (continuousAt_const.eventually_lt hc.continuousAt h₀)
    obtain ⟨t, ht', ht''⟩ := (ht.and self_mem_nhdsWithin).exists
    refine ⟨v + t • z, ?_, fun j _ => ht' j⟩
    rw [map_add, map_smul, smul_eq_mul]
    exact add_neg_of_nonpos_of_neg h (mul_neg_of_pos_of_neg ht'' hz)
  · obtain ⟨z, hz, he⟩ := direction_outside h
    let t := (-p v - 1) / p z
    refine ⟨v + t • z, ?_, fun j hj => ?_⟩
    · rw [map_add, map_smul, smul_eq_mul]
      dsimp [t]
      rw [div_mul_cancel₀ _ hz.ne]
      linarith
    · rw [map_add, map_smul, he _ (Submodule.subset_span ⟨j, hj, rfl⟩), smul_zero, add_zero]
      exact hv j

lemma rank_of_nonparallel {W : Submodule ℝ (Cov n)} {d u : E n} {p r : Cov n}
    (hm : p ∈ W) (hr : r ∈ W) (hd : r d ≠ 0) (hpd : p d = 0) (hp : 0 < p u) :
    2 ≤ Module.finrank ℝ W := by
  let f : Module.Dual ℝ W :=
    { toFun := fun z => z.val d
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hf : f ≠ 0 := fun h => hd (congrArg (fun g : W →ₗ[ℝ] ℝ => g ⟨r, hr⟩) h)
  have ha : (⟨p, hm⟩ : W) ≠ 0 := fun h => hp.ne' (congrArg (fun g : W => g.val u) h)
  exact (kernel_rank (A := ↥W) (a := (⟨p, hm⟩ : W)) f hf hpd ha).1

include hv in
lemma face_for_direction {x d : E n}
    (hr : Module.finrank ℝ (incident α c x) = 2)
    (hd : ∀ j, α j x = c j → α j d ≠ 0) :
    ∃ L R : Region α c, L ≤ upper α c v hv x ∧ R ≤ upper α c v hv x ∧
      AtFace x (upper α c v hv x) L R ∧
      (∀ j, α j x = c j → j ∈ L.val → 0 < α j d) ∧
      (∀ j, α j x = c j → j ∈ R.val → α j d < 0) := by
  obtain ⟨L, hl, hl', hL⟩ := local_signs x d hd
  have hd' (j : ι) (hj : α j x = c j) : α j (-d) ≠ 0 := by
    rw [map_neg]
    exact neg_ne_zero.mpr (hd j hj)
  obtain ⟨R, hr₀, hr', hR⟩ := local_signs x (-d) hd'
  have hR' (j : ι) (hj : α j x = c j) : j ∈ R.val ↔ α j d < 0 := by
    rw [hR j hj, map_neg, neg_pos]
  refine ⟨L, R, hl', hr', ⟨hr, rfl, ?_, ?_⟩, fun j hj => (hL j hj).mp,
    fun j hj => (hR' j hj).mp⟩
  · refine Set.Subset.antisymm (Set.union_subset hl' hr') ?_
    intro j hj
    rcases (show c j ≤ α j x from hj).eq_or_lt with he | he
    · rcases (hd j he.symm).lt_or_gt with h | h
      · exact Or.inr ((hR' j he.symm).mpr h)
      · exact Or.inl ((hL j he.symm).mpr h)
    · exact Or.inl (hl he)
  · refine Set.Subset.antisymm ?_ (Set.subset_inter hl hr₀)
    rintro j ⟨hj, hj'⟩
    rcases (show c j ≤ α j x from hl' hj).eq_or_lt with he | he
    · exact (lt_asymm ((hL j he.symm).mp hj) ((hR' j he.symm).mp hj')).elim
    · exact he

include hv in
lemma affine_good {F : DSh k (V n)} (hF : Regular α c F) (hh : CrossOnSpace α c F)
    {x : E n} (hr : Module.finrank ℝ (incident α c x) ≤ 2)
    {p : Cov n} (hp : p ≠ 0) (hl : (x, p) ∉ Lam α c)
    {U : Opens (V n)} (hx : x ∈ U) (hu : U ≤ tube (upper α c v hv x))
    (hc : Convex ℝ (U : Set (E n))) :
    Good F (inf_le_left : U ⊓ cut p x ≤ U) := by
  let T := upper α c v hv x
  have hmin : posAt α c x ⊆ T.val := fun j h => le_of_lt (show c j < α j x from h)
  obtain ⟨y, hy, _, hy'⟩ := near_chamber (R := T) hmin Set.Subset.rfl hx
  have h : Good F hu := hF T U hu hc ⟨y, hy, hy'⟩
  apply Good.of_right h
  by_cases hd : p v ≤ 0 ∨ p ∉ incident α c x
  · obtain ⟨d, hdp, hda⟩ := top_direction v hv hp hd
    obtain ⟨z, hz, _, hz'⟩ := hits_chamber (R := T) hx hdp hmin Set.Subset.rfl
      (fun j hj => ⟨fun _ => hda j hj, fun he => (he hj.ge).elim⟩)
    exact hF T _ _ (hc.inter (cut_convex p x)) ⟨z, hz, hz'⟩
  push Not at hd
  obtain ⟨hpv, hpW⟩ := hd
  obtain ⟨d, hpd, hd⟩ := generic_direction v hv hpv hl
  have he : ∃ j, α j x = c j := by
    by_contra! hn
    have : incident α c x = ⊥ := by
      simp [incident, Set.eq_empty_of_forall_notMem (s := {j | α j x = c j}) hn]
    rw [this, Submodule.mem_bot] at hpW
    exact hp hpW
  obtain ⟨j, hj⟩ := he
  have hjW : α j ∈ incident α c x := Submodule.subset_span ⟨j, hj, rfl⟩
  have he' := rank_of_nonparallel hpW hjW (hd j hj) hpd hpv
  obtain ⟨L, R, hL, hR, hf, hld, hrd⟩ := face_for_direction v hv (le_antisymm hr he') hd
  have hcov := separating_cover v hv hf hpv hpd hpW hld hrd
  have ht : U ⊓ cut p x ≤ tube L ⊔ tube R := fun z hz => hcov z (hu hz.1) hz.2
  exact (opposite_restrict v hv hF hL hR hf hpv hpd hld hrd hx hc ht).trans (hh x T L R hL hR hf)

include hv in
lemma affine_vanishing {F : DSh k (V n)} (hF : Regular α c F) (hh : CrossOnSpace α c F)
    {x : E n} (hr : Module.finrank ℝ (incident α c x) ≤ 2)
    {p : Cov n} (hp : p ≠ 0) (hl : (x, p) ∉ Lam α c) :
    LocalVanishing F (ψ := fun y => p y - p x)
      (p.contDiff.sub contDiff_const) x := by
  apply localVanishing_of_basis
  intro U hx
  have hxt : x ∈ tube (upper α c v hv x) := (mem_tube_iff v hv _ _).mpr le_rfl
  obtain ⟨W, hw, hxw, hc⟩ := basis_inside (U := U ⊓ tube (upper α c v hv x)) ⟨hx, hxt⟩
  refine ⟨W, hw.trans inf_le_left, hxw, ?_⟩
  rw [cut_eq]
  exact affine_good v hv hF hh hr hp hl hxw (hw.trans inf_le_right) hc

end Converse

section Comparison

lemma Good.replace {X : TopCat.{0}} {F : DSh k X} {A B C D : Opens X}
    {ha : A ≤ B} {hc : C ≤ D} (h : Good F ha) (e : A = C) (e' : B = D) : Good F hc := by
  subst C D
  exact h

lemma Good.cover {X : TopCat.{0}} {F : DSh k X} {A B C D : Opens X}
    (he : C ⊔ D = B)
    (hc : Good F (inf_le_right : A ⊓ C ≤ C))
    (hd : Good F (inf_le_right : A ⊓ D ≤ D))
    (hi : Good F (inf_le_right : A ⊓ (C ⊓ D) ≤ C ⊓ D)) :
    Good F (inf_le_right : A ⊓ B ≤ B) := by
  have h := Good.union hc hd (hi.replace (inf_inf_distrib_left _ _ _) rfl)
  exact h.replace (by rw [← inf_sup_left, he]) he

def missing (R : Region α c) : Opens (P α c) :=
  ⟨{Q | ¬ R ≤ Topology.WithLowerSet.ofLowerSet Q}, fun _ _ hab ha h => ha (le_trans h hab)⟩

include hv in
set_option maxHeartbeats 1200000 in
lemma finite_compare {F : DSh k (V n)} {A B : Opens (V n)} (ha : A ≤ B)
    (hh : ∀ R : Region α c, Meets B R →
      Good F (inf_le_inf_right (tube R) ha)) : Good F ha := by
  letI : Finite (Region α c) := by unfold Region; infer_instance
  let r := upper α c v hv
  let occ (U : Opens (V n)) := r '' (U : Set (E n))
  have step (m : ℕ) (U : Opens (V n))
      (hu : U ≤ B) (hd : ∀ x ∈ U, B ⊓ tube (r x) ≤ U) (hm : (occ U).ncard ≤ m) :
      Good F (inf_le_right : A ⊓ U ≤ U) := by
    induction m using Nat.strong_induction_on generalizing U with
    | h m ih =>
      by_cases he : (occ U).Nonempty
      · obtain ⟨R, ⟨x, hx, he⟩, hmax⟩ := (occ U).toFinite.exists_maximal he
        subst R
        let V' := (Opens.map (regionMap α c v hv)).obj (missing (r x))
        have hv' (y : E n) : y ∈ V' ↔ ¬r x ≤ r y := Iff.rfl
        let C := U ⊓ V'
        let D := B ⊓ tube (r x)
        have hDU : D ≤ U := hd x hx
        have heq : C ⊔ D = U := by
          apply le_antisymm (sup_le inf_le_left hDU)
          intro y hy
          by_cases hxy : r x ≤ r y
          · exact Or.inr ⟨hu hy, (mem_tube_iff v hv _ _).mpr (hmax ⟨y, hy, rfl⟩ hxy)⟩
          · exact Or.inl ⟨hy, (hv' y).mpr hxy⟩
        have shrink (Z : Opens (V n)) (hz : Z ≤ C)
            (hhz : ∀ z ∈ Z, B ⊓ tube (r z) ≤ Z) :
            Good F (inf_le_right : A ⊓ Z ≤ Z) := by
          have hss : occ Z ⊂ occ U := by
            refine ⟨Set.image_mono (hz.trans inf_le_left), ?_⟩
            intro h
            obtain ⟨y, hy, hy'⟩ := h (show r x ∈ occ U from ⟨x, hx, rfl⟩)
            exact (hv' y).mp (hz hy).2 (le_of_eq hy'.symm)
          exact ih _ ((Set.ncard_lt_ncard hss).trans_le hm) Z
            (hz.trans (inf_le_left.trans hu)) hhz le_rfl
        have hC (z : E n) (hz : z ∈ C) : B ⊓ tube (r z) ≤ C := by
          intro y hy
          exact ⟨hd z hz.1 hy, (hv' y).mpr fun h => (hv' z).mp hz.2
            (le_trans h ((mem_tube_iff v hv _ _).mp hy.2))⟩
        refine Good.cover heq (shrink C le_rfl hC) ?_ ?_
        · have hm' : Meets B (r x) :=
            near_chamber (x := x) (R := r x) (fun j h => le_of_lt (show c j < α j x from h)) Set.Subset.rfl (hu hx)
          exact (hh _ hm').replace (by
            dsimp [D]
            rw [← inf_assoc, inf_eq_left.mpr ha]) rfl
        · apply shrink _ inf_le_left
          intro z hz
          exact le_inf (hC z hz.1)
            (inf_le_inf_left B (tube_mono ((mem_tube_iff v hv _ _).mp hz.2.2)))
      · have hb : A ⊓ U = U := by
          apply le_antisymm inf_le_right
          intro x hx
          exact (he ⟨r x, x, hx, rfl⟩).elim
        exact fun i => bijective_res_of_eq F i _ hb
  exact (step _ B le_rfl (fun _ _ => inf_le_left) le_rfl).replace (inf_eq_left.mpr ha) rfl

include hv in
lemma same_chambers {F : DSh k (V n)} (hF : Regular α c F)
    {A B : Opens (V n)} (ha : A ≤ B)
    (hA : Convex ℝ (A : Set (E n))) (hB : Convex ℝ (B : Set (E n)))
    (hh : ∀ R : Region α c, Meets B R → Meets A R) : Good F ha := by
  refine finite_compare (c := c) v hv ha ?_
  intro R hr
  exact Good.of_right (regular_restrict hF hB hr) (regular_restrict hF hA (hh R hr))

lemma Meets.mono {U U' : Opens (V n)} {R : Region α c} (h : Meets U R) (hu : U ≤ U') :
    Meets U' R := by
  obtain ⟨x, hx, hx', h⟩ := h
  exact ⟨x, hu hx, hx', h⟩

lemma Meets.with_tube {U : Opens (V n)} {R S : Region α c} (h : Meets U R) (hs : R ≤ S) :
    Meets (U ⊓ tube S) R := by
  obtain ⟨x, hx, hx', h⟩ := h
  exact ⟨x, ⟨hx, tube_mono hs hx'⟩, hx', h⟩

lemma Meets.le {U : Opens (V n)} {R S : Region α c} (h : Meets U R) (hs : U ≤ tube S) :
    R ≤ S := by
  obtain ⟨x, hx, _, h⟩ := h
  intro j hj
  by_contra hj'
  exact (h j hj).not_ge (hs hx j hj').le

end Comparison

/-
The localization of complexes preserves small coproducts when these
coproducts are exact. First compare homology by passing through short
complexes in a diagram category. For existence of a map out of the sum,
take the sum of the denominators of right fractions. For uniqueness,
refine to nullhomotopic maps and assemble a homotopy degree by degree.
-/
section ExactSums
open Category HomologicalComplex CategoryTheory.Functor

variable {C : Type*} [Category C] [Abelian C] {J : Type} [Category J]
  [HasColimitsOfShape J C] [HasExactColimitsOfShape J C]

set_option maxHeartbeats 1000000 in
lemma short_diagram_quasi {S T : ShortComplex (J ⥤ C)} (f : S ⟶ T)
    (h : ∀ j : J, ShortComplex.QuasiIso (((evaluation J C).obj j).mapShortComplex.map f)) :
    ShortComplex.QuasiIso f := by
  apply (ShortComplex.quasiIso_iff f).mpr
  apply +allowSynthFailures NatIso.isIso_of_isIso_app
  intro j
  let E := (evaluation J C).obj j
  change IsIso (E.map (ShortComplex.homologyMap f))
  have h' : ShortComplex.QuasiIso (E.mapShortComplex.map f) := h j
  have hi : IsIso ((S.mapHomologyIso E).hom ≫ E.map (ShortComplex.homologyMap f)) := by
    rw [← ShortComplex.mapHomologyIso_hom_naturality]
    exact IsIso.comp_isIso' h'.isIso' (T.mapHomologyIso E).isIso_hom
  exact IsIso.of_isIso_comp_left (S.mapHomologyIso E).hom _

set_option maxHeartbeats 1000000 in
lemma short_colim_quasi {A B : J ⥤ ShortComplex C} (f : A ⟶ B)
    (h : ∀ j, ShortComplex.QuasiIso (f.app j)) :
    ∃ u : (ShortComplex.colimitCocone A).pt ⟶ (ShortComplex.colimitCocone B).pt,
      ShortComplex.QuasiIso u ∧ ∀ j, (ShortComplex.colimitCocone A).ι.app j ≫ u =
        f.app j ≫ (ShortComplex.colimitCocone B).ι.app j := by
  let D := ShortComplex.FunctorEquivalence.inverse J C
  have hi : ShortComplex.QuasiIso (D.map f) :=
    short_diagram_quasi (D.map f) h
  let L : (J ⥤ C) ⥤ C := colim
  letI : L.Additive := Functor.additive_of_preserves_binary_products L
  refine ⟨L.mapShortComplex.map (D.map f), ?_, ?_⟩
  · exact ShortComplex.quasiIso_map_of_preservesLeftHomology (φ := D.map f) (F := L)
  · intro j
    ext
    · exact ι_colimMap (whiskerRight f ShortComplex.π₁) j
    · exact ι_colimMap (whiskerRight f ShortComplex.π₂) j
    · exact ι_colimMap (whiskerRight f ShortComplex.π₃) j

set_option maxHeartbeats 1000000 in
lemma short_quasi_colimits {A B : J ⥤ ShortComplex C} (f : A ⟶ B)
    (h : ∀ j, ShortComplex.QuasiIso (f.app j))
    {a : Cocone A} {b : Cocone B} (ha : IsColimit a) (hb : IsColimit b)
    (p : a.pt ⟶ b.pt) (hp : ∀ j, a.ι.app j ≫ p = f.app j ≫ b.ι.app j) :
    ShortComplex.QuasiIso p := by
  obtain ⟨u, hu, he⟩ := short_colim_quasi f h
  let xa := ShortComplex.isColimitColimitCocone A
  let xb := ShortComplex.isColimitColimitCocone B
  let ea := xa.coconePointUniqueUpToIso ha
  let eb := xb.coconePointUniqueUpToIso hb
  have he' : ea.hom ≫ p = u ≫ eb.hom := by
    apply xa.hom_ext
    intro j
    dsimp only [ea, eb]
    rw [← assoc, IsColimit.comp_coconePointUniqueUpToIso_hom, hp,
      ← assoc, he, assoc, IsColimit.comp_coconePointUniqueUpToIso_hom]
  have h' : ShortComplex.QuasiIso (ea.hom ≫ p) := by
    rw [he']
    exact ShortComplex.quasiIso_comp _ _
  exact ShortComplex.quasiIso_of_comp_left ea.hom p

set_option maxHeartbeats 1000000 in
lemma quasi_colimits {A B : J ⥤ CochainComplex C ℤ} (f : A ⟶ B)
    (h : ∀ j, QuasiIso (f.app j)) {a : Cocone A} {b : Cocone B}
    (ha : IsColimit a) (hb : IsColimit b)
    (p : a.pt ⟶ b.pt) (hp : ∀ j, a.ι.app j ≫ p = f.app j ≫ b.ι.app j) :
    QuasiIso p := by
  apply (quasiIso_iff _).mpr
  intro i
  let K := shortComplexFunctor C (ComplexShape.up ℤ) i
  have hk {G : J ⥤ CochainComplex C ℤ} {g : Cocone G} (hg : IsColimit g) :
      IsColimit (K.mapCocone g) :=
    ShortComplex.isColimitOfIsColimitπ _
      (isColimitOfPreserves (eval C (ComplexShape.up ℤ) ((ComplexShape.up ℤ).prev i)) hg)
      (isColimitOfPreserves (eval C (ComplexShape.up ℤ) i) hg)
      (isColimitOfPreserves (eval C (ComplexShape.up ℤ) ((ComplexShape.up ℤ).next i)) hg)
  rw [quasiIsoAt_iff]
  refine short_quasi_colimits (whiskerRight f K)
    (fun j => ((h j).quasiIsoAt i).quasiIso) (hk ha) (hk hb) (K.map p) ?_
  intro j
  change K.map (a.ι.app j) ≫ K.map p = K.map (f.app j) ≫ K.map (b.ι.app j)
  rw [← K.map_comp, hp, K.map_comp]

end ExactSums

section DerivedSums
open Category DerivedCategory
variable {C : Type*} [Category C] [Abelian C] [HasDerivedCategory C]
  {I : Type} [HasColimitsOfShape (Discrete I) C] [HasExactColimitsOfShape (Discrete I) C]

lemma iso_sum_map {A B : I → CochainComplex C ℤ} (f : ∀ j, A j ⟶ B j)
    (h : ∀ j, IsIso (Q.map (f j))) : IsIso (Q.map (Limits.Sigma.map f)) := by
  rw [isIso_Q_map_iff_quasiIso]
  let g : Discrete.functor A ⟶ Discrete.functor B := Discrete.natTrans (fun j => f j.as)
  refine quasi_colimits g
    (fun j => (isIso_Q_map_iff_quasiIso C (f j.as)).mp (h j.as))
    (colimit.isColimit (Discrete.functor A)) (colimit.isColimit (Discrete.functor B)) _ ?_
  rintro ⟨j⟩
  exact Sigma.ι_map f j

set_option maxHeartbeats 1000000 in
lemma sum_homotopy {A : I → CochainComplex C ℤ} {Y : CochainComplex C ℤ}
    (f : (∐ A) ⟶ Y) (h : ∀ j, Homotopy (Sigma.ι A j ≫ f) 0) :
    Nonempty (Homotopy f 0) := by
  let e (i : ℤ) := isColimitOfHasCoproductOfPreservesColimit
    (HomologicalComplex.eval C (ComplexShape.up ℤ) i) A
  let t (i k : ℤ) : (∐ A).X i ⟶ Y.X k :=
    Cofan.IsColimit.desc (e i) fun j => (h j).hom i k
  have ht (j : I) (i k : ℤ) : (Sigma.ι A j).f i ≫ t i k = (h j).hom i k :=
    Cofan.IsColimit.fac (e i) (fun l => (h l).hom i k) j
  refine ⟨⟨t, ?_, ?_⟩⟩
  · intro i k hk
    apply Cofan.IsColimit.hom_ext (e i)
    intro j
    change (Sigma.ι A j).f i ≫ t i k = (Sigma.ι A j).f i ≫ 0
    rw [ht, (h j).zero i k hk, comp_zero]
  · intro i
    apply Cofan.IsColimit.hom_ext (e i)
    intro j
    let ip := (ComplexShape.up ℤ).next i
    let im := (ComplexShape.up ℤ).prev i
    change (Sigma.ι A j).f i ≫ f.f i =
      (Sigma.ι A j).f i ≫ ((∐ A).d i ip ≫ t ip i + t i im ≫ Y.d im i + 0)
    rw [add_zero, Preadditive.comp_add, ← assoc, (Sigma.ι A j).comm, assoc, ht,
      ← assoc ((Sigma.ι A j).f i) (t i im), ht]
    have hi := (h j).comm i
    rw [HomologicalComplex.zero_f, add_zero] at hi
    exact hi

lemma zero_refinement {A Y : CochainComplex C ℤ} {f : A ⟶ Y} (hf : Q.map f = 0) :
    ∃ (Z : CochainComplex C ℤ) (s : Z ⟶ A), IsIso (Q.map s) ∧ Nonempty (Homotopy (s ≫ f) 0) := by
  let L := HomotopyCategory.quotient C (ComplexShape.up ℤ)
  have he : Qh.map (L.map f) = Qh.map (0 : L.obj A ⟶ L.obj Y) := by
    rw [Functor.map_zero]
    exact hf
  obtain ⟨Z, s, hs, he'⟩ := (MorphismProperty.map_eq_iff_precomp Qh
    (HomotopyCategory.quasiIso C (ComplexShape.up ℤ)) _ _).mp he
  obtain ⟨Z, rfl⟩ := HomotopyCategory.quotient_obj_surjective Z
  obtain ⟨s, rfl⟩ := L.map_surjective s
  refine ⟨Z, s, (isIso_Qh_map_iff _).mpr hs, ?_⟩
  rw [comp_zero] at he'
  apply (HomotopyCategory.quotient_map_eq_zero_iff _).mp
  rw [Functor.map_comp]
  exact he'

set_option maxHeartbeats 1000000 in
lemma sum_zero {A : I → CochainComplex C ℤ} {Y : CochainComplex C ℤ}
    (f : ∐ A ⟶ Y) (h : ∀ j, Q.map (Sigma.ι A j ≫ f) = 0) : Q.map f = 0 := by
  choose Z s hs ht using fun j => zero_refinement (h j)
  have he (j : I) : Nonempty (Homotopy (Sigma.ι Z j ≫ Limits.Sigma.map s ≫ f) 0) := by
    rw [← assoc, Sigma.ι_map, assoc]
    exact ht j
  obtain ⟨H⟩ := sum_homotopy (Limits.Sigma.map s ≫ f) (fun j => (he j).some)
  have hi := iso_sum_map s hs
  rw [← cancel_epi (Q.map (Limits.Sigma.map s)), comp_zero, ← Q.map_comp,
    Q_map_eq_of_homotopy C H, Q.map_zero]

set_option maxHeartbeats 1000000 in
lemma derived_sum_unique {A : I → CochainComplex C ℤ} {Y : DerivedCategory C}
    (f : Q.obj (∐ A) ⟶ Y) (h : ∀ j, Q.map (Sigma.ι A j) ≫ f = 0) : f = 0 := by
  let e := Q.objObjPreimageIso Y
  obtain ⟨D, g, s, hs, he⟩ := left_fac (f ≫ e.inv)
  have hg : Q.map g = 0 := by
    refine sum_zero g ?_
    intro j
    rw [Q.map_comp, ← cancel_mono (inv (Q.map s)), zero_comp, assoc, ← he, ← assoc, h,
      zero_comp]
  rw [← cancel_mono e.inv, he, hg, zero_comp, zero_comp]

set_option maxHeartbeats 1000000 in
lemma derived_sum_exists {A : I → CochainComplex C ℤ} {Y : DerivedCategory C}
    (f : ∀ j, Q.obj (A j) ⟶ Y) :
    ∃ g : Q.obj (∐ A) ⟶ Y, ∀ j, Q.map (Sigma.ι A j) ≫ g = f j := by
  let e := Q.objObjPreimageIso Y
  choose Z s hs t ht using fun j => right_fac (f j ≫ e.inv)
  have hi := iso_sum_map s hs
  refine ⟨inv (Q.map (Limits.Sigma.map s)) ≫ Q.map (Sigma.desc t) ≫ e.hom, fun j => ?_⟩
  have hsj := hs j
  rw [← cancel_epi (Q.map (s j)), ← assoc, ← Q.map_comp, ← Sigma.ι_map,
    Q.map_comp, assoc, IsIso.hom_inv_id_assoc, ← assoc, ← Q.map_comp, Sigma.ι_desc]
  rw [← cancel_mono e.inv, assoc, Iso.hom_inv_id, comp_id, assoc, ht,
    IsIso.hom_inv_id_assoc]

set_option maxHeartbeats 1000000 in
def derived_sum_colimit (A : I → CochainComplex C ℤ) :
    IsColimit (Cofan.mk (Q.obj (∐ A)) (fun j => Q.map (Sigma.ι A j)) :
      Cofan (fun j => Q.obj (A j))) := by
  refine Cofan.IsColimit.mk _ (fun t => (derived_sum_exists (A := A) t.inj).choose)
    (fun t j => (derived_sum_exists (A := A) t.inj).choose_spec j) ?_
  intro t m hm
  apply sub_eq_zero.mp
  apply derived_sum_unique
  intro j
  rw [Preadditive.comp_sub, (derived_sum_exists (A := A) t.inj).choose_spec j]
  exact sub_eq_zero.mpr (hm j)

end DerivedSums

section SingleSums
open DerivedCategory
variable {C : Type*} [Category C] [Abelian C] [HasDerivedCategory C]
  {I : Type} [HasColimitsOfShape (Discrete I) C] [HasExactColimitsOfShape (Discrete I) C]

lemma Q_preserves_sum (A : I → CochainComplex C ℤ) :
    PreservesColimit (Discrete.functor A) Q :=
  preservesColimit_of_preserves_colimit_cocone (coproductIsCoproduct A)
    ((isColimitMapCoconeCofanMkEquiv Q A (Sigma.ι A)).symm (derived_sum_colimit A))

def single_sum (A : I → C) (n : ℤ) :
    IsColimit (Cofan.mk ((singleFunctor C n).obj (∐ A))
      (fun j => (singleFunctor C n).map (Sigma.ι A j)) :
      Cofan (fun j => (singleFunctor C n).obj (A j))) := by
  let S := HomologicalComplex.single C (ComplexShape.up ℤ) n
  have h := isColimitOfHasCoproductOfPreservesColimit S A
  letI := Q_preserves_sum (fun j => S.obj (A j))
  exact isColimitCofanMkObjOfIsColimit Q (fun j => S.obj (A j))
    (fun j => S.map (Sigma.ι A j)) h

end SingleSums

/-
The free sheaves on nested opens map monomorphically into the free
sheaf on the union. This embeds the telescope into the constant telescope,
whose first map is split monic. Ordinary sheaf gluing gives the cokernel.
-/
section Sequence
open Category Preadditive DerivedCategory
variable {C : Type*} [Category C] [Abelian C] [HasColimitsOfShape (Discrete ℕ) C]
  [HasExactColimitsOfShape (Discrete ℕ) C]
  {A : ℕ → C} (p : ∀ i, A i ⟶ A (i+1))

def telescope : (∐ A) ⟶ (∐ A) :=
  Sigma.desc fun i => Sigma.ι A i - p i ≫ Sigma.ι A (i+1)

lemma telescope_component (i : ℕ) :
    Sigma.ι A i ≫ telescope p = Sigma.ι A i - p i ≫ Sigma.ι A (i+1) :=
  Sigma.ι_desc _ _

lemma telescope_mono {Y : C} (q : ∀ i, A i ⟶ Y) (hq : ∀ i, Mono (q i))
    (hp : ∀ i, p i ≫ q (i+1) = q i) : Mono (telescope p) := by
  let B : ℕ → C := fun _ => Y
  let s : ∀ i, B i ⟶ B (i+1) := fun _ => 𝟙 _
  let r : ℕ → (Y ⟶ ∐ B) := Nat.rec (motive := fun _ => Y ⟶ ∐ B) 0 (fun i f => f - Sigma.ι B i)
  let d : (∐ B) ⟶ ∐ B := Sigma.desc r
  have hd : telescope s ≫ d = 𝟙 _ := by
    apply Sigma.hom_ext
    intro i
    rw [← assoc, telescope_component, sub_comp, assoc, comp_id]
    dsimp only [d, s]
    rw [Sigma.ι_desc, Sigma.ι_desc, id_comp]
    change r i - (r i - Sigma.ι B i) = _
    rw [sub_sub_cancel]
  have hm : Mono (telescope s) := mono_of_mono_fac hd
  let q' : Discrete.functor A ⟶ Discrete.functor B := Discrete.natTrans fun i => q i.as
  have mq (i : Discrete ℕ) : Mono (q'.app i) := hq i.as
  have m : Mono q' := NatTrans.mono_of_mono_app q'
  have he : Mono (Limits.Sigma.map (g := B) q) :=
    colim.map_mono' q' (colimit.isColimit _) (colimit.isColimit _) _
      (fun i => Sigma.ι_map q i.as)
  have eq : telescope p ≫ Limits.Sigma.map (g := B) q = Limits.Sigma.map (g := B) q ≫ telescope s := by
    apply Sigma.hom_ext
    intro i
    rw [← assoc, telescope_component, sub_comp, assoc, Sigma.ι_map, Sigma.ι_map, ← assoc,
      hp, ← assoc, Sigma.ι_map, assoc, telescope_component, comp_sub]
    dsimp only [s]
    rw [id_comp]
  exact mono_of_mono_fac eq

def telescopeComplex {Y : C} (q : ∀ i, A i ⟶ Y) (hp : ∀ i, p i ≫ q (i+1) = q i) :
    ShortComplex C :=
  ShortComplex.mk (telescope p) (Sigma.desc q) (by
    apply Sigma.hom_ext
    intro i
    rw [← assoc, telescope_component, sub_comp, assoc, Sigma.ι_desc, Sigma.ι_desc,
      hp, sub_self, comp_zero])

end Sequence

section ShortCokernel
open Category
variable {C : Type*} [Category C] [Abelian C]

lemma shortExact_unique (S : ShortComplex C) (hm : Mono S.f)
    (h : ∀ (Z : C) (g : S.X₂ ⟶ Z), S.f ≫ g = 0 → ∃! f : S.X₃ ⟶ Z, S.g ≫ f = g) :
    S.ShortExact := by
  have he : IsColimit (CokernelCofork.ofπ S.g S.zero) :=
    CokernelCofork.IsColimit.ofπ _ _
      (fun {_} g hg => (h _ g hg).exists.choose)
      (fun {_} g hg => (h _ g hg).exists.choose_spec)
      (fun {_} g hg _ hm' => (h _ g hg).unique hm' (h _ g hg).exists.choose_spec)
  exact ShortComplex.ShortExact.mk' (S.exact_of_g_is_cokernel he) hm (epi_of_isColimit_cofork he)

end ShortCokernel

section OpensSequence
open Category Preadditive DerivedCategory
variable {X : TopCat.{0}} {U : ℕ → Opens X}

lemma glue_free (hu : Monotone U)
    {Z : Sh k X} (a : ∀ j, (freeSheaf k X).obj (U j) ⟶ Z)
    (ha : ∀ j, (freeSheaf k X).map (homOfLE (hu (Nat.le_succ j))) ≫ a (j+1) = a j) :
    ∃! b : (freeSheaf k X).obj (⨆ j, U j) ⟶ Z,
      ∀ j, (freeSheaf k X).map (homOfLE (le_iSup U j)) ≫ b = a j := by
  let L := freeSheaf k X
  have hle (i j : ℕ) (h : i ≤ j) :
      L.map (homOfLE (hu h)) ≫ a j = a i := by
    induction j, h using Nat.le_induction with
    | base =>
      rw [show homOfLE (hu (le_refl i)) = 𝟙 (U i) from Subsingleton.elim _ _,
        L.map_id, id_comp]
    | succ j h ih =>
      rw [show homOfLE (hu (Nat.le_succ_of_le h)) =
        homOfLE (hu h) ≫ homOfLE (hu (Nat.le_succ j)) from Subsingleton.elim _ _,
        L.map_comp, assoc, ha, ih]
  let sf (i : ℕ) := freeSections (U i) Z (a i)
  have hsub (i j : ℕ) (h : i ≤ j) {W : Opens X} (s : W ⟶ U i) (t : W ⟶ U j) :
      Z.obj.map s.op (sf i) = Z.obj.map t.op (sf j) := by
    unfold sf
    rw [← freeSections_left, ← freeSections_left, ← hle i j h, ← assoc,
      ← Functor.map_comp, Subsingleton.elim (s ≫ _) t]
  have hs : TopCat.Presheaf.IsCompatible Z.obj U sf := by
    intro i j
    rcases le_total i j with hij | hji
    · exact hsub i j hij _ _
    · exact (hsub j i hji _ _).symm
  obtain ⟨b, hb, huniq⟩ := Z.existsUnique_gluing U sf hs
  let e := freeSections (⨆ j, U j) Z
  refine ⟨e.symm b, ?_, ?_⟩
  · intro j
    apply (freeSections _ _).injective
    rw [freeSections_left, show freeSections _ _ (e.symm b) = b from e.apply_symm_apply b]
    exact hb j
  · intro b' hb'
    apply e.injective
    rw [e.apply_symm_apply]
    apply huniq
    intro j
    have h := congrArg (freeSections (U j) Z) (hb' j)
    rw [freeSections_left] at h
    exact h

variable (k : Type) [CommRing k] (U : ℕ → Opens X) (hu : Monotone U)

abbrev pieces (i : ℕ) := (freeSheaf k X).obj (U i)

abbrev links (i : ℕ) : pieces k U i ⟶ pieces k U (i+1) :=
  (freeSheaf k X).map (homOfLE (hu (Nat.le_succ i)))

abbrev incs (i : ℕ) : pieces k U i ⟶ (freeSheaf k X).obj (⨆ j, U j) :=
  (freeSheaf k X).map (homOfLE (le_iSup U i))

lemma links_incs (i : ℕ) : links k U hu i ≫ incs k U (i+1) = incs k U i := by
  unfold links incs
  rw [← Functor.map_comp]
  congr 1

def sequence : ShortComplex (Sh k X) :=
  telescopeComplex (links k U hu) (incs k U) (links_incs k U hu)

set_option maxHeartbeats 1000000 in
lemma sequence_exact : (sequence k U hu).ShortExact := by
  refine shortExact_unique _ (telescope_mono (links k U hu) (incs k U)
    (fun i => free_mono k _) (links_incs k U hu)) ?_
  intro Z g hg
  change telescope (links k U hu) ≫ g = 0 at hg
  change (∐ pieces k U ⟶ Z) at g
  let a (i : ℕ) := Sigma.ι (pieces k U) i ≫ g
  have ha (i : ℕ) : links k U hu i ≫ a (i+1) = a i := by
    have h := congrArg (fun f => Sigma.ι (pieces k U) i ≫ f) hg
    rw [← assoc, telescope_component, sub_comp, assoc, comp_zero, sub_eq_zero] at h
    exact h.symm
  obtain ⟨b, hb, hb'⟩ := glue_free hu a ha
  refine ⟨b, ?_, ?_⟩
  · change Sigma.desc (incs k U) ≫ b = g
    apply Sigma.hom_ext
    intro j
    rw [← assoc, Sigma.ι_desc]
    exact hb j
  · intro b' he
    change Sigma.desc (incs k U) ≫ b' = g at he
    apply hb'
    intro j
    unfold a
    erw [← he, ← assoc, Sigma.ι_desc] <;> rfl

end OpensSequence

section SumTest
open DerivedCategory Category
variable {C : Type*} [Category C] [Abelian C] [HasDerivedCategory C]
  {I : Type} [HasColimitsOfShape (Discrete I) C] [HasExactColimitsOfShape (Discrete I) C]
  {A B : I → C} {F : DerivedCategory C}

set_option maxHeartbeats 1000000 in
lemma Tests.single_sum_map (p : ∀ j, A j ⟶ B j)
    (h : ∀ j, Tests F ((singleFunctor C 0).map (p j))) :
    Tests F ((singleFunctor C 0).map (Limits.Sigma.map p)) := by
  intro i
  let S := singleFunctor C 0
  have he (j : I) (f : S.obj (∐ B) ⟶ F⟦i⟧) :
      S.map (Sigma.ι A j) ≫ S.map (Limits.Sigma.map p) ≫ f =
      S.map (p j) ≫ S.map (Sigma.ι B j) ≫ f := by
    rw [← assoc, ← S.map_comp, Sigma.ι_map, S.map_comp, assoc]
  constructor
  · intro a b hab
    apply Cofan.IsColimit.hom_ext (single_sum B 0)
    intro j
    apply (h j i).injective
    change S.map (p j) ≫ S.map (Sigma.ι B j) ≫ a =
      S.map (p j) ≫ S.map (Sigma.ι B j) ≫ b
    rw [← he, ← he]
    exact congrArg (fun z => S.map (Sigma.ι A j) ≫ z) hab
  · intro a
    choose g hg using fun j => (h j i).surjective (S.map (Sigma.ι A j) ≫ a)
    let b := Cofan.IsColimit.desc (single_sum B 0) g
    refine ⟨b, ?_⟩
    apply Cofan.IsColimit.hom_ext (single_sum A 0)
    intro j
    have hb : S.map (Sigma.ι B j) ≫ b = g j := Cofan.IsColimit.fac (single_sum B 0) g j
    change S.map (Sigma.ι A j) ≫ S.map (Limits.Sigma.map p) ≫ b = S.map (Sigma.ι A j) ≫ a
    rw [he, hb]
    exact hg j

end SumTest

section UnionSequence
open Category Preadditive
variable {X : TopCat.{0}} {U V : ℕ → Opens X}
  (k : Type) [CommRing k] (hu : Monotone U) (hmv : Monotone V) (h : ∀ j, U j ≤ V j)

abbrev level (i : ℕ) : pieces k U i ⟶ pieces k V i :=
  (freeSheaf k X).map (homOfLE (h i))

lemma level_links (i : ℕ) :
    links k U hu i ≫ level k h (i+1) = level k h i ≫ links k V hmv i := by
  unfold links level
  rw [← Functor.map_comp, ← Functor.map_comp] <;> rfl

lemma level_incs (i : ℕ) :
    incs k U i ≫ (freeSheaf k X).map (homOfLE (iSup_mono h)) =
      level k h i ≫ incs k V i := by
  unfold incs level
  rw [← Functor.map_comp, ← Functor.map_comp] <;> rfl

set_option maxHeartbeats 1000000 in
def sequence_map : sequence k U hu ⟶ sequence k V hmv where
  τ₁ := Limits.Sigma.map (level k h)
  τ₂ := Limits.Sigma.map (level k h)
  τ₃ := (freeSheaf k X).map (homOfLE (iSup_mono h))
  comm₁₂ := by
    symm
    change telescope (links k U hu) ≫ Limits.Sigma.map (level k h) =
      Limits.Sigma.map (level k h) ≫ telescope (links k V hmv)
    apply Sigma.hom_ext
    intro i
    rw [← assoc, telescope_component, sub_comp, assoc, Sigma.ι_map, Sigma.ι_map,
      ← assoc, level_links k hu hmv h, assoc, ← assoc (Sigma.ι (pieces k U) i),
      Sigma.ι_map, assoc, telescope_component, comp_sub]
  comm₂₃ := by
    symm
    change Sigma.desc (incs k U) ≫ (freeSheaf k X).map (homOfLE (iSup_mono h)) =
      Limits.Sigma.map (level k h) ≫ Sigma.desc (incs k V)
    apply Sigma.hom_ext
    intro i
    rw [← assoc, Sigma.ι_desc, ← assoc, Sigma.ι_map, assoc, Sigma.ι_desc, level_incs k h]

variable {k}
include hu hmv in
set_option maxHeartbeats 1000000 in
lemma Good.mono_union {F : DSh k X} (hh : ∀ j, Good F (h j)) :
    Good F (iSup_mono h) := by
  let φ := ShortComplex.ShortExact.singleTriangle.map (sequence_exact k U hu)
    (sequence_exact k V hmv) (sequence_map k hu hmv h)
  have ht : Tests F ((DerivedCategory.singleFunctor (Sh k X) 0).map (Limits.Sigma.map (level k h))) :=
    Tests.single_sum_map (level k h) hh
  exact Tests.triangle φ (sequence_exact k U hu).singleTriangle_distinguished
    (sequence_exact k V hmv).singleTriangle_distinguished ht ht

end UnionSequence

section Glue
variable {F : DSh k (V n)} {A B C W : Opens (V n)}

lemma Good.join {a : A ≤ B} {b : A ≤ C} (ha : Good F a) (hb : Good F b)
    (hi : Good F (le_inf a b)) :
    Good F (a.trans (le_sup_left : B ≤ B ⊔ C)) := by
  have hg := Good.union ha hb (hi.replace (inf_idem A : A ⊓ A = A).symm rfl)
  exact hg.replace (sup_idem A) rfl

set_option maxHeartbeats 1000000 in
lemma Good.union_nat (h : ∀ {D : Opens (V n)} (hd : A ≤ D), D ≤ W →
      Convex ℝ (D : Set (E n)) → Good F hd)
    (U : ℕ → Opens (V n)) (hu : ∀ i, A ≤ U i) (hw : ∀ i, U i ≤ W)
    (hc : ∀ i, Convex ℝ (U i : Set (E n))) :
    Good F ((hu 0).trans (le_iSup U 0)) := by
  let Z : ℕ → Opens (V n) := Nat.rec (motive := fun _ => Opens (V n))
    (U 0) (fun j D => D ⊔ U (j+1))
  have hz (i : ℕ) : Z (i+1) = Z i ⊔ U (i+1) := rfl
  have hm : Monotone Z := monotone_nat_of_le_succ fun i => by rw [hz]; exact le_sup_left
  have haz (i : ℕ) : A ≤ Z i := (hu 0).trans (hm (Nat.zero_le i))
  have hstep (i : ℕ) {D : Opens (V n)} (hd : A ≤ D) (hD : Convex ℝ (D : Set (E n))) :
      Good F (le_inf (haz i) hd) := by
    induction i generalizing D with
    | zero => exact h _ (inf_le_left.trans (hw 0)) ((hc 0).inter hD)
    | succ i ih =>
      have h1 := ih hd hD
      have h2 := h (le_inf (hu (i+1)) hd) (inf_le_left.trans (hw (i+1))) ((hc (i+1)).inter hD)
      have h3 := ih (le_inf (hu (i+1)) hd) ((hc (i+1)).inter hD)
      have he : Z i ⊓ (U (i+1) ⊓ D) = (Z i ⊓ D) ⊓ (U (i+1) ⊓ D) := by
        apply le_antisymm
        · exact le_inf (le_inf inf_le_left (inf_le_right.trans inf_le_right)) inf_le_right
        · exact le_inf (inf_le_left.trans inf_le_left) inf_le_right
      have hg := Good.join h1 h2 (h3.replace rfl he)
      exact hg.replace rfl (by rw [hz, inf_sup_right])
  have hg (i : ℕ) : Good F (haz i) :=
    (hstep i (le_top : A ≤ ⊤) convex_univ).replace rfl (inf_top_eq _)
  have e : iSup Z = iSup U := by
    apply le_antisymm
    · apply iSup_le
      intro i
      induction i with
      | zero => exact le_iSup U 0
      | succ i ih => exact sup_le ih (le_iSup U (i+1))
    · apply iSup_le
      rintro (_ | i)
      · exact le_iSup Z 0
      · exact le_sup_right.trans (le_iSup Z (i+1))
  have hmono : Monotone (fun _ : ℕ => A) := monotone_const
  exact (Good.mono_union hmono hm haz hg).replace iSup_const e

set_option maxHeartbeats 1000000 in
lemma Good.union_open {I : Type} [Nonempty I]
    (h : ∀ {D : Opens (V n)} (hd : A ≤ D), D ≤ W →
      Convex ℝ (D : Set (E n)) → Good F hd)
    (U : I → Opens (V n)) (hu : ∀ i, A ≤ U i) (hw : ∀ i, U i ≤ W)
    (hc : ∀ i, Convex ℝ (U i : Set (E n))) (ha : A ≤ iSup U) : Good F ha := by
  classical
  obtain ⟨T, ht, he⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun i => (U i : Set (E n))) (fun i => (U i).isOpen)
  let i₀ := Classical.arbitrary I
  let S := insert i₀ T
  haveI : Nonempty S := ⟨⟨i₀, Set.mem_insert _ _⟩⟩
  haveI : Countable S := (ht.insert i₀).to_subtype
  obtain ⟨e, hs⟩ := exists_surjective_nat S
  let U' : ℕ → Opens (V n) := fun j => U (e j).val
  have hh := Good.union_nat h U' (fun i => hu _) (fun i => hw _) (fun i => hc _)
  apply hh.replace rfl
  apply le_antisymm (iSup_le fun _ => le_iSup U _)
  intro x hx
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
  have hx' : x ∈ ⋃ j ∈ T, (U j : Set (E n)) := by
    rw [he]
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  obtain ⟨j, hj, hj'⟩ := Set.mem_iUnion₂.mp hx'
  obtain ⟨m, hm⟩ := hs ⟨j, Set.mem_insert_of_mem _ hj⟩
  apply Opens.mem_iSup.mpr
  exact ⟨m, by rw [hm]; exact hj'⟩

lemma local_core {x : E n} {ψ : E n → ℝ} {hψ : ContDiff ℝ 1 ψ}
    (h : ∀ U : Opens (V n), x ∈ U →
      ∃ (W Z D : Opens (V n)) (hw : W ≤ U) (hz : Z ≤ W)
        (hd : D ≤ W ⊓ below hψ), x ∈ Z ∧ Z ⊓ below hψ ≤ D ∧
        Good F (hd.trans inf_le_left)) : LocalVanishing F hψ x := by
  intro i U hx
  obtain ⟨W, Z, D, hw, hz, hd, hxz, hsub, hg⟩ := h U hx
  constructor
  · intro a ha
    refine ⟨W, hw, hz hxz, (hg i).injective ?_⟩
    have hdu := hd.trans (inf_le_inf_right (below hψ) hw)
    rw [res_comp, ← res_comp F i hdu (inf_le_left : U ⊓ below hψ ≤ U), ha, res_zero, res_zero]
  · intro b
    have hdu := hd.trans (inf_le_inf_right (below hψ) hw)
    obtain ⟨a, ha⟩ := (hg i).surjective (res F i hdu b)
    refine ⟨Z, hz.trans hw, hxz, res F i hz a, ?_⟩
    rw [res_comp, ← res_comp F i hsub (hd.trans inf_le_left), ha, res_comp]

end Glue

/-
Near x, a small bound on the error in the derivative gives a common
convex open inside the negative set of the test function. Each sufficiently
nearby negative point lies with this open in a larger convex open still
inside the negative set. This allows smooth tests to use the chambers
visible in the open half-space of their differential.
-/
section Smooth

def narrow (p : Cov n) (a : ℝ) (x : E n) (r : ℝ) : Opens (V n) :=
  ⟨{y | p (y - x) + a * ‖y - x‖ < r},
    isOpen_lt (by fun_prop : Continuous (fun y => p (y - x) + a * ‖y - x‖)) continuous_const⟩

lemma narrow_convex (p : Cov n) {a : ℝ} (ha : 0 ≤ a) (x : E n) (r : ℝ) :
    Convex ℝ (narrow p a x r : Set (E n)) := by
  intro y hy z hz u w hu hw huw
  change p (y - x) + a * ‖y - x‖ < r at hy
  change p (z - x) + a * ‖z - x‖ < r at hz
  change p (u • y + w • z - x) + a * ‖u • y + w • z - x‖ < r
  have he : u • y + w • z - x = u • (y - x) + w • (z - x) := by
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, huw, one_smul]
  rw [he, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hb := mul_le_mul_of_nonneg_left (norm_add_le (u • (y-x)) (w • (z-x))) ha
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hu,
    abs_of_nonneg hw] at hb
  have hs : u * (p (y-x) + a * ‖y-x‖) + w * (p (z-x) + a * ‖z-x‖) < r :=
    (convex_Iio r) hy hz hu hw huw
  linarith

lemma narrow_le_below {ψ : E n → ℝ} (hψ : ContDiff ℝ 1 ψ)
    {W : Opens (V n)} (hc : Convex ℝ (W : Set (E n)))
    {p : Cov n} {a : ℝ} (hd : ∀ y ∈ W, ‖fderiv ℝ ψ y - p‖ ≤ a)
    {z : E n} (hz : z ∈ W) :
    W ⊓ narrow p a z (-ψ z) ≤ W ⊓ below hψ := by
  rintro y ⟨hy, ht⟩
  refine ⟨hy, ?_⟩
  change ψ y < 0
  change p (y - z) + a * ‖y - z‖ < -ψ z at ht
  have h := hc.norm_image_sub_le_of_norm_fderiv_le'
    (fun x _ => hψ.differentiable one_ne_zero x) hd hz hy
  rw [Real.norm_eq_abs] at h
  linarith [(le_abs_self _).trans h]

lemma narrow_add {p : Cov n} {a r : ℝ} (ha : 0 ≤ a) {x y z : E n}
    (hy : y ∈ narrow p a x (-r)) (hz : p (x - z) + a * ‖x - z‖ < r)
    {b : ℝ} (hb : 0 ≤ b) : y ∈ narrow p a z b := by
  change p (y - x) + a * ‖y - x‖ < -r at hy
  change p (y - z) + a * ‖y - z‖ < b
  have he : y - z = (y - x) + (x - z) := (sub_add_sub_cancel _ _ _).symm
  rw [he, map_add]
  linarith [mul_le_mul_of_nonneg_left (norm_add_le (y-x) (x-z)) ha]

lemma smooth_cover {F : DSh k (V n)} {ψ : E n → ℝ} (hψ : ContDiff ℝ 1 ψ)
    {W : Opens (V n)} (hc : Convex ℝ (W : Set (E n)))
    {x : E n} (hx : x ∈ W) (hx' : ψ x = 0)
    {p : Cov n} {a r : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hd : ∀ y ∈ W, ‖fderiv ℝ ψ y - p‖ ≤ a)
    (hh : ∀ {D : Opens (V n)}, W ⊓ narrow p a x (-r) ≤ D →
      ∀ h : D ≤ W, Convex ℝ (D : Set (E n)) → Good F h) :
    ∃ (Z D : Opens (V n)) (hz : Z ≤ W) (hd : D ≤ W ⊓ below hψ),
      x ∈ Z ∧ Z ⊓ below hψ ≤ D ∧ Good F (hd.trans inf_le_left) := by
  let A := W ⊓ narrow p a x (-r)
  have hA : Convex ℝ (A : Set (E n)) := hc.inter (narrow_convex p ha.le _ _)
  have hAW : A ≤ W ⊓ below hψ := by
    refine le_trans (inf_le_inf_left W ?_) (narrow_le_below hψ hc hd hx)
    intro y hy
    exact lt_of_lt_of_le (show p (y - x) + a * ‖y - x‖ < -r from hy)
      (neg_le_neg (hx'.trans_le hr.le))
  have gA : Good F (inf_le_left : A ≤ W) := hh le_rfl _ hA
  let O : Opens (V n) := ⟨{z | p (x-z) + a * ‖x-z‖ < r},
    isOpen_lt (by fun_prop : Continuous (fun z => p (x-z) + a * ‖x-z‖)) continuous_const⟩
  let Z := W ⊓ O
  let J := {z : E n // z ∈ Z ⊓ below hψ}
  let H : Option J → Opens (V n)
    | none => A
    | some z => W ⊓ narrow p a z.val (-ψ z.val)
  have hle (i : Option J) : A ≤ H i := by
    cases i with
    | none => exact le_rfl
    | some z =>
      have hz : ψ z.val < 0 := z.property.2
      exact fun _ hy => ⟨hy.1, narrow_add ha.le hy.2 z.property.1.2 (neg_nonneg.mpr hz.le)⟩
  have hsub (i : Option J) : H i ≤ W ⊓ below hψ := by
    cases i with
    | none => exact hAW
    | some z => exact narrow_le_below hψ hc hd z.property.1.1
  have hconv (i : Option J) : Convex ℝ (H i : Set (E n)) := by
    cases i with
    | none => exact hA
    | some z => exact hc.inter (narrow_convex p ha.le _ _)
  have hAD : A ≤ iSup H := (hle none).trans (le_iSup _ _)
  have hD := iSup_le hsub
  refine ⟨Z, iSup H, inf_le_left, hD, ⟨hx, ?_⟩, ?_, ?_⟩
  · change p (x - x) + a * ‖x - x‖ < r
    simpa using hr
  · intro z hz
    apply Opens.mem_iSup.mpr
    refine ⟨some ⟨z, hz⟩, hz.1.1, ?_⟩
    change p (z - z) + a * ‖z - z‖ < -ψ z
    simpa using (show ψ z < 0 from hz.2)
  · apply Good.of_left (a := hAD) _ gA
    exact Good.union_open (W := W) (fun ha h hc' => Good.of_right (hh ha h hc') gA)
      H (fun i => hle i) (fun i => (hsub i).trans inf_le_left) hconv hAD

end Smooth

section Visible
def Seen (x : E n) (p : Cov n) (R : Region α c) : Prop :=
  ∀ U : Opens (V n), x ∈ U → Meets (U ⊓ cut p x) R

def central (α : ι → Cov n) (c : ι → ℝ) (x : E n) : Opens (V n) :=
  ⟨{y | (∀ i, c i < α i x → c i < α i y) ∧ (∀ i, α i x < c i → α i y < c i)}, by
    refine isOpen_iff_mem_nhds.mpr fun y hy => ?_
    have h1 : ∀ᶠ z in nhds y, ∀ i, c i < α i x → c i < α i z := by
      refine Filter.eventually_all.mpr fun i => ?_
      by_cases h : c i < α i x
      · filter_upwards [continuousAt_const.eventually_lt (α i).continuous.continuousAt
          (hy.1 i h)] with z hz _
        exact hz
      · exact Filter.Eventually.of_forall fun _ he => (h he).elim
    have h2 : ∀ᶠ z in nhds y, ∀ i, α i x < c i → α i z < c i := by
      refine Filter.eventually_all.mpr fun i => ?_
      by_cases h : α i x < c i
      · filter_upwards [(α i).continuous.continuousAt.eventually_lt continuousAt_const
          (hy.2 i h)] with z hz _
        exact hz
      · exact Filter.Eventually.of_forall fun _ he => (h he).elim
    exact h1.and h2⟩

lemma central_self (α : ι → Cov n) (c : ι → ℝ) (x : E n) : x ∈ central α c x :=
  ⟨fun _ h => h, fun _ h => h⟩

lemma central_tube (x : E n) : central α c x ≤ tube (upper α c v hv x) :=
  fun _ hy i hi => hy.2 i (lt_of_not_ge hi)

lemma central_signs {x y : E n} {R : Region α c}
    (hy : y ∈ central α c x) (hr : y ∈ tube R)
    (hs : ∀ i ∈ R.val, c i < α i y) :
    posAt α c x ⊆ R.val ∧ R.val ⊆ weakAt α c x := by
  constructor
  · intro i hi
    by_contra hn
    exact (hy.1 i hi).not_ge (hr i hn).le
  · intro i hi
    exact le_of_not_gt fun hn => (hs i hi).not_ge (hy.2 i hn).le

lemma seen_narrow_aux {x y : E n} {R : Region α c} {p : Cov n} {a : ℝ}
    (hy : y ∈ central α c x) (hrt : y ∈ tube R)
    (hrs : ∀ i ∈ R.val, c i < α i y) (hp : p (y-x) + a * ‖y-x‖ < 0)
    {U : Opens (V n)} (hx : x ∈ U) : Meets (U ⊓ narrow p a x 0) R := by
  obtain ⟨h₀, h₁⟩ := central_signs hy hrt hrs
  have hc : Continuous fun t : ℝ => x + t • (y-x) := by fun_prop
  have h : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), x + t • (y-x) ∈ U :=
    nhdsWithin_le_nhds (hc.continuousAt (U.isOpen.mem_nhds (by simpa using hx)))
  have ht : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < t ∧ t < 1 := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with t ht ht'
    exact ⟨ht, ht'⟩
  obtain ⟨t, hu, ht', ht₁⟩ := (h.and ht).exists
  have hb := sub_nonneg.mpr ht₁.le
  refine ⟨_, ⟨hu, ?_⟩, fun j hj => ?_, fun j hj => ?_⟩
  · change p (x + t • (y - x) - x) + a * ‖x + t • (y - x) - x‖ < 0
    rw [add_sub_cancel_left, map_smul, smul_eq_mul, norm_smul, Real.norm_eq_abs,
      abs_of_pos ht']
    linarith [mul_neg_of_pos_of_neg ht' hp]
  · have hl : α j x ≤ c j := le_of_not_gt fun h' => hj (h₀ h')
    have h' := mul_pos ht' (sub_pos.mpr (hrt j hj))
    have h'' := mul_nonneg hb (sub_nonneg.mpr hl)
    simp only [map_add, map_smul, map_sub, smul_eq_mul]
    linarith
  · have hl : c j ≤ α j x := h₁ hj
    have h' := mul_pos ht' (sub_pos.mpr (hrs j hj))
    have h'' := mul_nonneg hb (sub_nonneg.mpr hl)
    simp only [map_add, map_smul, map_sub, smul_eq_mul]
    linarith

lemma seen_narrow (α : ι → Cov n) (c : ι → ℝ) (x : E n) (p : Cov n) :
    ∃ a : ℝ, 0 < a ∧ ∀ W : Opens (V n), x ∈ W →
      ∃ r : ℝ, 0 < r ∧ ∀ R : Region α c, Seen x p R → Meets (W ⊓ narrow p a x (-r)) R := by
  letI : Finite (Region α c) := by unfold Region; infer_instance
  have h : ∀ᶠ a : ℝ in nhdsWithin 0 (Set.Ioi 0), ∀ R : Region α c, Seen x p R →
      ∀ W : Opens (V n), x ∈ W → Meets (W ⊓ narrow p a x 0) R := by
    refine Filter.eventually_all.mpr fun R => ?_
    by_cases hr : Seen x p R
    · obtain ⟨y, ⟨hy, hp⟩, hrt, hrs⟩ := hr _ (central_self α c x)
      have hc : Continuous fun a : ℝ => p (y-x) + a * ‖y-x‖ := by fun_prop
      have h₀ : p (y-x) + (0 : ℝ) * ‖y-x‖ < 0 := by
        rw [zero_mul, add_zero, map_sub, sub_neg]
        exact hp
      filter_upwards [nhdsWithin_le_nhds (hc.continuousAt.eventually_lt
        continuousAt_const h₀)] with a ha _ W hw
      exact seen_narrow_aux hy hrt hrs ha hw
    · exact Filter.Eventually.of_forall fun _ h' => (hr h').elim
  obtain ⟨a, h', ha⟩ := (h.and self_mem_nhdsWithin).exists
  refine ⟨a, ha, fun W hw => ?_⟩
  have he : ∀ᶠ r : ℝ in nhdsWithin 0 (Set.Ioi 0), ∀ R : Region α c, Seen x p R →
      Meets (W ⊓ narrow p a x (-r)) R := by
    refine Filter.eventually_all.mpr fun R => ?_
    by_cases hr : Seen x p R
    · obtain ⟨y, ⟨hy, hyt⟩, hrt, hrs⟩ := h' R hr W hw
      have h₀ : p (y-x) + a * ‖y-x‖ < -(0 : ℝ) := by rw [neg_zero]; exact hyt
      have hc : Continuous fun r : ℝ => -r := by fun_prop
      filter_upwards [nhdsWithin_le_nhds (continuousAt_const.eventually_lt
        hc.continuousAt h₀)] with r he _
      exact ⟨y, ⟨hy, he⟩, hrt, hrs⟩
    · exact Filter.Eventually.of_forall fun _ h' => (hr h').elim
  obtain ⟨r, hh, hr⟩ := (he.and self_mem_nhdsWithin).exists
  exact ⟨r, hr, hh⟩

def Determines (α : ι → Cov n) (c : ι → ℝ) (F : DSh k (V n)) (x : E n) (p : Cov n) : Prop :=
  ∀ (W : Opens (V n)), W ≤ central α c x → x ∈ W → Convex ℝ (W : Set (E n)) →
    ∀ {D : Opens (V n)} (h : D ≤ W), Convex ℝ (D : Set (E n)) →
      (∀ R : Region α c, Seen x p R → Meets (D ⊓ cut p x) R) → Good F h

lemma Determines.vanish {F : DSh k (V n)} {ψ : E n → ℝ} (hψ : ContDiff ℝ 1 ψ)
    {x : E n} (hx : ψ x = 0) (h : Determines α c F x (fderiv ℝ ψ x)) :
    LocalVanishing F hψ x := by
  let p := fderiv ℝ ψ x
  obtain ⟨a, ha, hseen⟩ := seen_narrow α c x p
  let O : Opens (V n) := ⟨{y | ‖fderiv ℝ ψ y - p‖ < a},
    isOpen_lt ((hψ.continuous_fderiv one_ne_zero).sub continuous_const).norm continuous_const⟩
  have hxo : x ∈ O := by
    change ‖p - p‖ < a
    rwa [sub_self, norm_zero]
  apply local_core
  intro U hxU
  obtain ⟨W, hw, hxw, hc⟩ := basis_inside (U := U ⊓ (central α c x ⊓ O))
    ⟨hxU, central_self α c x, hxo⟩
  obtain ⟨r, hr, hs⟩ := hseen W hxw
  have hd (y : E n) (hy : y ∈ W) : ‖fderiv ℝ ψ y - p‖ ≤ a :=
    le_of_lt (hw hy).2.2
  have hn : W ⊓ narrow p a x (-r) ≤ cut p x := by
    rintro y ⟨_, hy⟩
    change p (y-x) + a * ‖y-x‖ < -r at hy
    change p y < p x
    rw [map_sub] at hy
    linarith [mul_nonneg ha.le (norm_nonneg (y-x))]
  obtain ⟨Z, D, hz, hd', hxz, hzd, hg⟩ := smooth_cover hψ hc hxw hx ha hr hd
    (fun ha hd' hc' => h W (hw.trans (inf_le_right.trans inf_le_left)) hxw hc hd' hc'
      (fun R hR => (hs R hR).mono (le_inf ha hn)))
  exact ⟨W, Z, D, hw.trans inf_le_left, hz, hd', hxz, hzd, hg⟩

end Visible

section Plane
include hv in
lemma common_height {i j : ι} {x d : E n}
    (hrank : Module.finrank ℝ (incident α c x) = 2)
    (hi : α i x = c i) (hj : α j x = c j)
    (hdi : 0 < α i d) (hdj : α j d < 0)
    {y : E n} {t : ℝ} (hi' : (α i y - c i) / α i v = t)
    (hj' : (α j y - c j) / α j v = t) (ht : 0 < t) :
    ∀ m, α m x = c m → c m < α m y := by
  intro m hm
  let u := y - x - t • v
  have hzero (l : ι) (hl : α l x = c l) (he : (α l y - c l) / α l v = t) :
      α l u = 0 := by
    dsimp [u]
    rw [map_sub, map_sub, map_smul, smul_eq_mul, hl, sub_eq_zero]
    exact (div_eq_iff (hv l).ne').mp he
  have hw (l : ι) (hl : α l x = c l) : α l ∈ incident α c x :=
    Submodule.subset_span ⟨l, hl, rfl⟩
  have hu : α m u = 0 := by
    by_contra hn
    obtain ⟨b, hb, he⟩ := rank_two_ray hrank (hw i hi) (hw j hj) (hw m hm) hn
      (hzero i hi hi') (hzero j hj hj') (hv i) (hv j)
    rw [he, ContinuousLinearMap.smul_apply, smul_eq_mul] at hdj
    exact hdj.not_ge (mul_pos hb hdi).le
  dsimp [u] at hu
  rw [map_sub, map_sub, map_smul, smul_eq_mul, hm] at hu
  linarith [mul_pos ht (hv m)]

include hv in
lemma equal_heights {U : Opens (V n)} (hc : Convex ℝ (U : Set (E n)))
    {i j : ι} {y z u : E n} (hy : y ∈ U) (hz : z ∈ U) (hu : u ∈ U)
    (hyi : c i < α i y) (hyj : α j y < c j)
    (hzi : α i z < c i) (hzj : c j < α j z)
    (hui : c i < α i u) (huj : c j < α j u) :
    ∃ w ∈ U, ∃ t : ℝ, 0 < t ∧ (α i w - c i) / α i v = t ∧
      (α j w - c j) / α j v = t := by
  let f (l : ι) (w : E n) := (α l w - c l) / α l v
  have hcont (l : ι) : Continuous (f l) := by unfold f; fun_prop
  have hconv (l : ι) : Convex ℝ ((U : Set (E n)) ∩ {w | c l < α l w}) :=
    hc.inter (convex_halfSpace_gt (α l).isLinear (c l))
  have h₁ : f j y ≤ f i y :=
    (div_neg_of_neg_of_pos (sub_neg.mpr hyj) (hv j)).le.trans
      (div_pos (sub_pos.mpr hyi) (hv i)).le
  have h₂ : f i z ≤ f j z :=
    (div_neg_of_neg_of_pos (sub_neg.mpr hzi) (hv i)).le.trans
      (div_pos (sub_pos.mpr hzj) (hv j)).le
  rcases le_total (f i u) (f j u) with he | he
  · obtain ⟨w, ⟨hw, hi⟩, hw'⟩ := (hconv i).isPreconnected.intermediate_value₂
      (a := u) (b := y) ⟨hu, hui⟩ ⟨hy, hyi⟩ (hcont i).continuousOn (hcont j).continuousOn he h₁
    exact ⟨w, hw, f i w, div_pos (sub_pos.mpr hi) (hv i), rfl, hw'.symm⟩
  · obtain ⟨w, ⟨hw, hj⟩, hw'⟩ := (hconv j).isPreconnected.intermediate_value₂
      (a := z) (b := u) ⟨hz, hzj⟩ ⟨hu, huj⟩ (hcont i).continuousOn (hcont j).continuousOn h₂ he
    exact ⟨w, hw, f j w, div_pos (sub_pos.mpr hj) (hv j), hw', rfl⟩

include hv in
lemma plane_cover {x d : E n} {T L R : Region α c} (hf : AtFace x T L R)
    (hld : ∀ j, α j x = c j → j ∈ L.val → 0 < α j d)
    (hrd : ∀ j, α j x = c j → j ∈ R.val → α j d < 0)
    {U : Opens (V n)} (hc : Convex ℝ (U : Set (E n))) (hu : U ≤ central α c x)
    (hL : Meets U L) (hR : Meets U R) (ht : ¬Meets U T) :
    U ≤ tube L ⊔ tube R := by
  have huT : U ≤ tube T := by
    have ht' : T = upper α c v hv x := Subtype.ext hf.2.1
    rw [ht']
    exact hu.trans (central_tube v hv x)
  intro a ha
  by_contra hn
  have fail (S : Region α c) (h : a ∉ tube S) :
      ∃ i ∈ T.val, i ∉ S.val ∧ c i ≤ α i a := by
    rw [mem_tube] at h
    push Not at h
    obtain ⟨i, hi, hi'⟩ := h
    exact ⟨i, Classical.byContradiction fun h' => hi'.not_gt (huT ha i h'), hi, hi'⟩
  obtain ⟨i, hi, hir, hia⟩ := fail R (fun h => hn (Or.inr h))
  obtain ⟨j, hj, hjl, hja⟩ := fail L (fun h => hn (Or.inl h))
  have hix := active_of_diff hf hi (fun e => hir e.2)
  have hjx := active_of_diff hf hj (fun e => hjl e.1)
  have hil := ((active_exclusive hf i hix).resolve_right (fun e => hir e.1)).1
  have hjr := ((active_exclusive hf j hjx).resolve_left (fun e => hjl e.1)).1
  obtain ⟨y, hy, hy', hy''⟩ := hL
  obtain ⟨z, hz, hz', hz''⟩ := hR
  obtain ⟨u, hu', _, hu''⟩ := near_chamber (R := upper α c v hv a)
    (fun j h => le_of_lt (show c j < α j a from h)) Set.Subset.rfl ha
  obtain ⟨w, hw, t, ht', hwi, hwj⟩ := equal_heights v hv hc hy hz hu'
    (hy'' i hil) (hy' j hjl) (hz' i hir) (hz'' j hjr) (hu'' i hia) (hu'' j hja)
  apply ht
  refine ⟨w, hw, huT hw, fun m hm => ?_⟩
  rw [hf.2.1] at hm
  rcases (show c m ≤ α m x from hm).eq_or_lt with he | he
  · exact common_height v hv hf.1 hix hjx (hld i hix hil) (hrd j hjx hjr)
      hwi hwj ht' m he.symm
  · exact (hu hw).1 m he

include hv in
lemma determines_top {x : E n} {p : Cov n} {F : DSh k (V n)}
    (hF : Regular α c F) (hh : Seen x p (upper α c v hv x)) :
    Determines α c F x p := by
  intro W hw hx hc D hd hD h
  let T := upper α c v hv x
  have hwt := hw.trans (central_tube v hv x)
  obtain ⟨y, hy, _, hy'⟩ := near_chamber (R := T)
    (fun j h => le_of_lt (show c j < α j x from h)) Set.Subset.rfl hx
  obtain ⟨z, ⟨hz, _⟩, _, hz'⟩ := h T hh
  exact Good.of_right (hF T W hwt hc ⟨y, hy, hy'⟩) (hF T D _ hD ⟨z, hz, hz'⟩)

include hv in
lemma determines_plane {F : DSh k (V n)} (hF : Regular α c F) (hh : CrossOnSpace α c F)
    {x : E n} (hr : Module.finrank ℝ (incident α c x) ≤ 2)
    {p : Cov n} (hp : p ≠ 0) (hl : (x, p) ∉ Lam α c) : Determines α c F x p := by
  let T := upper α c v hv x
  have hmin : posAt α c x ⊆ T.val := fun j h => le_of_lt (show c j < α j x from h)
  by_cases hd : p v ≤ 0 ∨ p ∉ incident α c x
  · obtain ⟨d, hdp, hda⟩ := top_direction v hv hp hd
    exact determines_top v hv hF (fun _ hx => hits_chamber (R := T) hx hdp hmin Set.Subset.rfl
      (fun j hj => ⟨fun _ => hda j hj, fun he => (he hj.ge).elim⟩))
  push Not at hd
  obtain ⟨hpv, hpW⟩ := hd
  obtain ⟨d, hpd, hd⟩ := generic_direction v hv hpv hl
  have he : ∃ j, α j x = c j := by
    by_contra! hn
    have : incident α c x = ⊥ := by
      simp [incident, Set.eq_empty_of_forall_notMem (s := {j | α j x = c j}) hn]
    rw [this, Submodule.mem_bot] at hpW
    exact hp hpW
  obtain ⟨j, hj⟩ := he
  have hjW : α j ∈ incident α c x := Submodule.subset_span ⟨j, hj, rfl⟩
  have he' := rank_of_nonparallel hpW hjW (hd j hj) hpd hpv
  obtain ⟨L, R, hL, hR, hf, hld, hrd⟩ := face_for_direction v hv (le_antisymm hr he') hd
  have hm := fun (U : Opens (V n)) (hx : x ∈ U) =>
    opposite_meets v hv hL hR hf hpv hpd hld hrd hx
  intro W hw hx hc D hsub hD h
  have hdl := (h L (fun U hu => (hm U hu).1)).mono inf_le_left
  have hdr := (h R (fun U hu => (hm U hu).2.1)).mono inf_le_left
  have hdb := (h (lower α c v hv x) (fun U hu => (hm U hu).2.2)).mono inf_le_left
  have hwt := hw.trans (central_tube v hv x)
  obtain ⟨y, hy, _, hy'⟩ := near_chamber (R := T) hmin Set.Subset.rfl hx
  apply Good.of_right (b := hwt) (hF T _ _ hc ⟨y, hy, hy'⟩)
  by_cases ht : Meets D T
  · obtain ⟨z, hz, _, hz'⟩ := ht
    exact hF T D _ hD ⟨z, hz, hz'⟩
  · have hcov := plane_cover v hv hf hld hrd hD (hsub.trans hw) hdl hdr ht
    have hB : L.val ∩ R.val = (lower α c v hv x).val := hf.2.2.2
    exact (regular_union hF hB hD hdl hdr hdb hcov).trans (hh x T L R hL hR hf)

include hv in
theorem allowed_iff_cross_of_rank {F : DSh k (V n)} (hF : Regular α c F)
    (hr : ∀ x : E n, Module.finrank ℝ (incident α c x) ≤ 2) :
    Allowed α c F ↔ CrossOnSpace α c F := by
  refine ⟨cross_of_allowed v hv hF, ?_⟩
  intro h
  apply (allowed_iff v hv F).mpr
  intro x ψ hψ hx hp hl
  exact Determines.vanish hψ hx (determines_plane v hv hF h (hr x) hp hl)

end Plane

/-
Induction on the rank of the active forms. Propagation below is the
geometric assertion proved later by deformation of compact sublevels.
At rank at least three, choose an auxiliary form q of negative evaluation
on v outside all the planes spanned by p and one active form. The two
open cuts intersect in a set meeting every required positive side. Both
cuts have smaller rank everywhere. Propagation compares them with their
intersection, and the auxiliary cut meets the top chamber.
-/
section HigherRank
def Tested (α : ι → Cov n) (c : ι → ℝ) (F : DSh k (V n)) (x : E n) : Prop :=
  ∀ (ψ : E n → ℝ) (hψ : ContDiff ℝ 1 ψ), ψ x = 0 →
    fderiv ℝ ψ x ≠ 0 → (x, fderiv ℝ ψ x) ∉ Lam α c → LocalVanishing F hψ x

def Reaches (α : ι → Cov n) (c : ι → ℝ) (x : E n) (A : Opens (V n)) : Prop :=
  (A : Set (E n)).Nonempty ∧ ∀ i ∈ weakAt α c x, ∃ y ∈ A, c i < α i y

def Propagation (α : ι → Cov n) (c : ι → ℝ) (F : DSh k (V n)) : Prop :=
  ∀ (A B : Opens (V n)) (h : A ≤ B),
    Convex ℝ (A : Set (E n)) → Convex ℝ (B : Set (E n)) →
    (A : Set (E n)).Nonempty →
    (∀ i, (∃ y ∈ B, c i < α i y) → ∃ y ∈ A, c i < α i y) →
    (∀ y ∈ B, Tested α c F y) → Good F h

lemma regular_of_propagation {F : DSh k (V n)} (h : Propagation α c F)
    (ht : ∀ x, Tested α c F x) : Regular α c F := by
  intro R U hu hc hm
  obtain ⟨x, hx, hs⟩ := hm
  apply h U (tube R) hu hc (tube_convex R) ⟨x, hx⟩ _ (fun y _ => ht y)
  rintro j ⟨y, hy, hj⟩
  exact ⟨x, hx, hs j (Classical.byContradiction fun hn => hj.not_ge (hy j hn).le)⟩

lemma incident_drop {x y : E n} (hy : y ∈ central α c x)
    {p : Cov n} (hp : p ∈ incident α c x) (hne : p y ≠ p x) :
    Module.finrank ℝ (incident α c y) < Module.finrank ℝ (incident α c x) := by
  have ht (j : ι) (hj : α j y = c j) : α j x = c j := by
    rcases lt_trichotomy (α j x) (c j) with h | h | h
    · exact ((hy.2 j h).ne hj).elim
    · exact h
    · exact ((hy.1 j h).ne' hj).elim
  have hle : incident α c y ≤ incident α c x :=
    Submodule.span_mono (Set.image_mono (fun j hj => ht j hj))
  have hn : p ∉ incident α c y := by
    intro hh
    apply hne
    clear hp hne
    induction hh using Submodule.span_induction with
    | mem q hq =>
      obtain ⟨j, hj, rfl⟩ := hq
      exact (show α j y = c j from hj).trans (ht j hj).symm
    | zero => rfl
    | add q r _ _ hq hr => simp [hq, hr]
    | smul t q _ hq => simp [hq]
  exact Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge hle (fun h => hn (h hp)))

include hv in
lemma drop_of_misses {x : E n} {D : Opens (V n)} (hd : D ≤ central α c x)
    (hm : ¬ Meets D (upper α c v hv x)) (y : E n) (hy : y ∈ D) :
    Module.finrank ℝ (incident α c y) < Module.finrank ℝ (incident α c x) := by
  have hn : ¬ (∀ i, α i x = c i → α i y = α i x) := by
    intro hh
    apply hm
    refine near_chamber (x := y) ?_ ?_ hy
    · intro i hi
      exact le_of_not_gt fun he => (show c i < α i y from hi).not_ge ((hd hy).2 i he).le
    · intro i hi
      rcases (show c i ≤ α i x from hi).eq_or_lt with he | he
      · exact (he.trans (hh i he.symm).symm).le
      · exact ((hd hy).1 i he).le
  push Not at hn
  obtain ⟨i, hi, hi'⟩ := hn
  have hW : α i ∈ incident α c x := Submodule.subset_span ⟨i, hi, rfl⟩
  exact incident_drop (hd hy) hW hi'

lemma propagate_near {F : DSh k (V n)} (h : Propagation α c F)
    {x : E n} {A B : Opens (V n)} (hc : B ≤ central α c x)
    (ha : A ≤ B) (hA : Convex ℝ (A : Set (E n))) (hB : Convex ℝ (B : Set (E n)))
    (hr : Reaches α c x A) (ht : ∀ y ∈ B, Tested α c F y) : Good F ha := by
  apply h A B ha hA hB hr.1 _ ht
  rintro i ⟨z, hz, hz'⟩
  apply hr.2 i
  exact le_of_not_gt fun hn => hz'.not_ge ((hc hz).2 i hn).le

lemma tangent_pair {W : Submodule ℝ (Cov n)} (hr : 2 < Module.finrank ℝ W)
    (p q : Cov n) : ∃ d : E n, p d = 0 ∧ q d = 0 ∧ ∃ a ∈ W, a d ≠ 0 := by
  classical
  let S : Finset (Cov n) := {p, q}
  have hs : S.card ≤ 2 := by
    simpa only [Finset.card_singleton] using (Finset.card_insert_le p ({q} : Finset (Cov n)))
  have h : ¬ W ≤ Submodule.span ℝ (S : Set (Cov n)) := by
    intro he
    have ha : Module.finrank ℝ (Submodule.span ℝ (S : Set (Cov n))) ≤ S.card :=
      finrank_span_finset_le_card S
    exact hr.not_ge ((Submodule.finrank_mono he).trans (ha.trans hs))
  obtain ⟨z, hz, hz'⟩ := Set.not_subset.mp h
  obtain ⟨d, hd, hq⟩ := direction_outside hz'
  exact ⟨d, hq p (Submodule.subset_span (by simp [S])),
    hq q (Submodule.subset_span (by simp [S])), z, hz, hd.ne⟩

include hv in
lemma auxiliary_cut {x : E n} {p : Cov n} (hm : p ∈ incident α c x)
    (hp : 0 < p v) (hr : 2 < Module.finrank ℝ (incident α c x)) :
    ∃ q ∈ incident α c x, q v < 0 ∧
      ∀ i, ∃ d : E n, p d = 0 ∧ α i d = 0 ∧ q d ≠ 0 := by
  let W := incident α c x
  choose d hd hi ha using fun i => tangent_pair hr p (α i)
  let g (i : ι) : Module.Dual ℝ (Cov n) :=
    { toFun := fun r => r (d i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  obtain ⟨s, hs, hs'⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists W g ha
  let t := (s v + 1) / p v
  refine ⟨s - t • p, W.sub_mem hs (W.smul_mem t hm), ?_, fun i => ⟨d i, hd i, hi i, ?_⟩⟩
  · rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    dsimp [t]
    rw [div_mul_cancel₀ _ hp.ne']
    linarith
  · rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, hd, smul_zero, sub_zero]
    exact hs' i

include hv in
lemma positive_ray_test {x : E n} {p : Cov n} (hp : 0 < p v)
    (hl : (x, p) ∉ Lam α c) (i : ι) (hi : α i x = c i) :
    ∃ d : E n, p d < 0 ∧ 0 < α i d := by
  obtain ⟨d, hd, ha⟩ := generic_direction v hv hp hl
  let z := (2 * α i v / α i d) • d - v
  refine ⟨z, ?_, ?_⟩
  · dsimp only [z]
    rw [map_sub, map_smul, hd, smul_zero, zero_sub]
    exact neg_neg_of_pos hp
  · dsimp only [z]
    rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ (ha i hi)]
    linarith [hv i]

lemma both_negative {p q a : Cov n}
    (ht : ∃ d : E n, p d = 0 ∧ a d = 0 ∧ q d ≠ 0)
    {y : E n} (hy : p y < 0) :
    ∃ z : E n, p z < 0 ∧ q z < 0 ∧ a z = a y := by
  obtain ⟨d, hd, ha, hq⟩ := ht
  let t := (q y + 1) / q d
  refine ⟨y - t • d, ?_, ?_, ?_⟩
  · rw [map_sub, map_smul, hd, smul_zero, sub_zero]
    exact hy
  · rw [map_sub, map_smul, smul_eq_mul]
    dsimp only [t]
    rw [div_mul_cancel₀ _ hq]
    linarith
  · rw [map_sub, map_smul, ha, smul_zero, sub_zero]

lemma ray_in_open {W : Opens (V n)} {x : E n} (hx : x ∈ W)
    {p q : Cov n} {d : E n} (hp : p d < 0) (hq : q d < 0) :
    ∃ t : ℝ, 0 < t ∧ x + t • d ∈ (W ⊓ cut p x) ⊓ cut q x := by
  have hc : Continuous fun t : ℝ => x + t • d := by fun_prop
  have hh : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), x + t • d ∈ W :=
    nhdsWithin_le_nhds (hc.continuousAt (W.isOpen.mem_nhds (by simpa using hx)))
  obtain ⟨t, hw, ht⟩ := (hh.and self_mem_nhdsWithin).exists
  have ht' : 0 < t := ht
  have he (r : Cov n) (hr : r d < 0) : x + t • d ∈ cut r x := by
    change r (x + t • d) < r x
    rw [map_add, map_smul, smul_eq_mul, add_lt_iff_neg_left]
    exact mul_neg_of_pos_of_neg ht' hr
  exact ⟨t, ht', ⟨hw, he p hp⟩, he q hq⟩

include hv in
lemma reach_two {x : E n} {p q : Cov n} (hp : 0 < p v)
    (hl : (x, p) ∉ Lam α c) (ht : ∀ i, ∃ d : E n, p d = 0 ∧ α i d = 0 ∧ q d ≠ 0)
    (hi : ∃ i, α i x = c i)
    {W : Opens (V n)} (hw : W ≤ central α c x) (hx : x ∈ W) :
    Reaches α c x ((W ⊓ cut p x) ⊓ cut q x) := by
  have h (j : ι) (hj : α j x = c j) :
      ∃ y ∈ (W ⊓ cut p x) ⊓ cut q x, c j < α j y := by
    obtain ⟨d, hdp, hdi⟩ := positive_ray_test v hv hp hl j hj
    obtain ⟨z, hz, hz', he⟩ := both_negative (ht j) hdp
    obtain ⟨t, ht', hmem⟩ := ray_in_open hx hz hz'
    refine ⟨_, hmem, ?_⟩
    rw [map_add, map_smul, smul_eq_mul, he, hj, lt_add_iff_pos_right]
    exact mul_pos ht' hdi
  obtain ⟨j, hj⟩ := hi
  obtain ⟨z, hz, _⟩ := h j hj
  refine ⟨⟨z, hz⟩, fun i h' => ?_⟩
  rcases (show c i ≤ α i x from h').eq_or_lt with he | he
  · exact h i he.symm
  · exact ⟨z, hz, (hw hz.1.1).1 i he⟩

include hv in
lemma regular_top {F : DSh k (V n)} (hF : Regular α c F)
    {x : E n} {W D : Opens (V n)} (hw : W ≤ central α c x) (hx : x ∈ W)
    (hc : Convex ℝ (W : Set (E n))) (hd : D ≤ W) (hD : Convex ℝ (D : Set (E n)))
    (hm : Meets D (upper α c v hv x)) : Good F hd := by
  let T := upper α c v hv x
  have hwt := hw.trans (central_tube v hv x)
  obtain ⟨y, hy, _, hy'⟩ := near_chamber (R := T)
    (fun j h => le_of_lt (show c j < α j x from h)) Set.Subset.rfl hx
  obtain ⟨z, hz, _, hz'⟩ := hm
  exact Good.of_right (hF T W hwt hc ⟨y, hy, hy'⟩) (hF T D _ hD ⟨z, hz, hz'⟩)

include hv in
lemma high_cut {F : DSh k (V n)} (hF : Regular α c F) (h : Propagation α c F)
    {x : E n} (hr : 2 < Module.finrank ℝ (incident α c x))
    (ih : ∀ y, Module.finrank ℝ (incident α c y) < Module.finrank ℝ (incident α c x) →
      Tested α c F y)
    {p : Cov n} (hp : 0 < p v) (hl : (x, p) ∉ Lam α c) (hm : p ∈ incident α c x)
    {W : Opens (V n)} (hw : W ≤ central α c x) (hx : x ∈ W)
    (hc : Convex ℝ (W : Set (E n))) : Good F (inf_le_left : W ⊓ cut p x ≤ W) ∧
      Reaches α c x (W ⊓ cut p x) := by
  obtain ⟨q, hq, hqv, ht⟩ := auxiliary_cut v hv hm hp hr
  have hi : ∃ i, α i x = c i := by
    by_contra! hn
    have h' : incident α c x = ⊥ := by
      simp [incident, Set.eq_empty_of_forall_notMem (s := {j | α j x = c j}) hn]
    rw [h', Submodule.mem_bot] at hm
    exact hp.ne' (by rw [hm]; rfl)
  have hreach := reach_two v hv hp hl ht hi hw hx
  have hm' : Meets (W ⊓ cut q x) (upper α c v hv x) := by
    refine hits_chamber hx hqv
      (fun j hj => le_of_lt (show c j < α j x from hj)) Set.Subset.rfl ?_
    intro j hj
    exact ⟨fun _ => hv j, fun hn => (hn hj.ge).elim⟩
  let A := (W ⊓ cut p x) ⊓ cut q x
  have ha : Convex ℝ (A : Set (E n)) := (hc.inter (cut_convex p x)).inter (cut_convex q x)
  have hq' : A ≤ W ⊓ cut q x := le_inf (inf_le_left.trans inf_le_left) inf_le_right
  have hgood {r : Cov n} (hmem : r ∈ incident α c x) (hsub : A ≤ W ⊓ cut r x) :
      Good F hsub :=
    propagate_near h (inf_le_left.trans hw) hsub ha (hc.inter (cut_convex r x)) hreach
      (fun y hy => ih y (incident_drop (hw hy.1) hmem
        (show r y < r x from hy.2).ne))
  constructor
  · exact Good.of_left (hgood hm inf_le_left)
      ((hgood hq hq').trans (regular_top v hv hF hw hx hc inf_le_left
        (hc.inter (cut_convex q x)) hm'))
  · obtain ⟨y, hy⟩ := hreach.1
    refine ⟨⟨y, hy.1⟩, fun i hi => ?_⟩
    obtain ⟨z, hz, hz'⟩ := hreach.2 i hi
    exact ⟨z, hz.1, hz'⟩

lemma seen_of_meets {x : E n} {W : Opens (V n)} (hw : W ≤ central α c x)
    {p : Cov n} {R : Region α c} (hm : Meets (W ⊓ cut p x) R) : Seen x p R := by
  obtain ⟨y, ⟨hy, hp⟩, ht, hs⟩ := hm
  intro U hx
  have he : narrow p 0 x 0 = cut p x := by
    ext z
    change p (z-x) + 0 * ‖z-x‖ < 0 ↔ p z < p x
    rw [zero_mul, add_zero, map_sub, sub_neg]
  rw [← he]
  refine seen_narrow_aux (hw hy) ht hs ?_ hx
  rw [zero_mul, add_zero, map_sub, sub_neg]
  exact hp

include hv in
lemma reach_visible {x : E n} {W D : Opens (V n)} (hw : W ≤ central α c x)
    {p : Cov n} (hr : Reaches α c x (W ⊓ cut p x))
    (hc : ∀ R : Region α c, Seen x p R → Meets D R) :
    Reaches α c x D := by
  have h (y : E n) (hy : y ∈ W ⊓ cut p x) : Meets D (upper α c v hv y) := by
    refine hc _ (seen_of_meets hw ?_)
    exact near_chamber (R := upper α c v hv y) (fun j h => le_of_lt (show c j < α j y from h)) Set.Subset.rfl hy
  obtain ⟨y, hy⟩ := hr.1
  obtain ⟨z, hz, _⟩ := h y hy
  refine ⟨⟨z, hz⟩, fun j hj => ?_⟩
  obtain ⟨y, hy, hy'⟩ := hr.2 j hj
  obtain ⟨b, hb, _, hb'⟩ := h y hy
  exact ⟨b, hb, hb' j hy'.le⟩

include hv in
lemma determines_high {F : DSh k (V n)} (hF : Regular α c F) (h : Propagation α c F)
    {x : E n} (hr : 2 < Module.finrank ℝ (incident α c x))
    (ih : ∀ y, Module.finrank ℝ (incident α c y) < Module.finrank ℝ (incident α c x) →
      Tested α c F y)
    {p : Cov n} (hp : p ≠ 0) (hl : (x, p) ∉ Lam α c) : Determines α c F x p := by
  by_cases hd : p v ≤ 0 ∨ p ∉ incident α c x
  · obtain ⟨d, hdp, hda⟩ := top_direction v hv hp hd
    refine determines_top v hv hF ?_
    intro U hx
    exact hits_chamber hx hdp (fun j hj => le_of_lt (show c j < α j x from hj))
      Set.Subset.rfl (fun j hj => ⟨fun _ => hda j hj, fun he => (he hj.ge).elim⟩)
  push Not at hd
  obtain ⟨hpv, hpW⟩ := hd
  intro W hw hx hc D hD hdc hm
  by_cases ht : Meets D (upper α c v hv x)
  · exact regular_top v hv hF hw hx hc hD hdc ht
  obtain ⟨hg, hreach⟩ := high_cut v hv hF h hr ih hpv hl hpW hw hx hc
  have hreach' := reach_visible v hv hw hreach hm
  have hconv := hdc.inter (cut_convex p x)
  have h1 : Good F (inf_le_left : D ⊓ cut p x ≤ D) :=
    propagate_near h (hD.trans hw) _ hconv hdc hreach'
      (fun y hy => ih y (drop_of_misses v hv (hD.trans hw) ht y hy))
  have h2 : Good F (inf_le_inf_right (cut p x) hD) :=
    propagate_near h (inf_le_left.trans hw) _ hconv (hc.inter (cut_convex p x)) hreach'
      (fun y hy => ih y (incident_drop (hw hy.1) hpW (show p y < p x from hy.2).ne))
  exact Good.of_left h1 (h2.trans hg)

include hv in
lemma allowed_of_cross {F : DSh k (V n)} (hF : Regular α c F)
    (h : Propagation α c F) (hh : CrossOnSpace α c F) : Allowed α c F := by
  apply (allowed_iff v hv F).mpr
  suffices ∀ x : E n, Tested α c F x from this
  intro x
  induction x using WellFounded.induction
    (measure (fun z => Module.finrank ℝ (incident α c z))).wf with
  | h x ih =>
    intro ψ hψ hx hp hl
    rcases le_or_gt (Module.finrank ℝ (incident α c x)) 2 with hr | hr
    · exact Determines.vanish hψ hx (determines_plane v hv hF hh hr hp hl)
    · exact Determines.vanish hψ hx (determines_high v hv hF h hr ih hp hl)

include hv in
lemma microlocal_criterion {F : DSh k (V n)} (h : Propagation α c F) :
    Allowed α c F ↔ Regular α c F ∧ CrossOnSpace α c F := by
  constructor
  · intro ha
    have hr := regular_of_propagation h ((allowed_iff v hv F).mp ha)
    exact ⟨hr, cross_of_allowed v hv hr ha⟩
  · exact fun hf => allowed_of_cross v hv hf.1 h hf.2

end HigherRank

section Point
open Category DerivedCategory Preadditive
variable {X : TopCat.{0}} {U V W : Opens X} {A B : DSh k X}

abbrev restrictTo (k : Type) [CommRing k] {U V : Opens X} (h : V ≤ U) :
    basisD k V ⟶ basisD k U :=
  (S₀ X k).map ((freeSheaf k X).map (homOfLE h))

lemma restrictTo_comp (k : Type) [CommRing k] (h : W ≤ V) (g : V ≤ U) :
    restrictTo k h ≫ restrictTo k g = restrictTo k (h.trans g) := by
  unfold restrictTo
  rw [← Functor.map_comp, ← Functor.map_comp] <;> rfl

lemma restrictTo_id (k : Type) [CommRing k] (U : Opens X) :
    restrictTo k (le_refl U) = 𝟙 _ := by
  unfold restrictTo
  rw [show homOfLE (le_refl U) = 𝟙 U from Subsingleton.elim _ _,
    CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]

def sectionGerm (F : Sh k X) {x : X} (hx : x ∈ U) (a : (freeSheaf k X).obj U ⟶ F) :
    F.presheaf.stalk x := F.presheaf.germ U x hx (freeSections U F a)

def stalkClass (A : DSh k X) {x : X} (hx : x ∈ U) (a : basisD k U ⟶ A) :
    ((H₀ X k).obj A).presheaf.stalk x :=
  sectionGerm _ hx (edge A U a)

lemma sectionGerm_comp {F G : Sh k X} {x : X} (hx : x ∈ U)
    (a : (freeSheaf k X).obj U ⟶ F) (b : F ⟶ G) :
    sectionGerm G hx (a ≫ b) =
      (TopCat.Presheaf.stalkFunctor _ x).map b.hom (sectionGerm F hx a) := by
  unfold sectionGerm
  rw [freeSections_right]
  exact (TopCat.Presheaf.stalkFunctor_map_germ_apply U x hx b.hom _).symm

lemma stalkClass_comp {x : X} (hx : x ∈ U) (a : basisD k U ⟶ A) (b : A ⟶ B) :
    stalkClass B hx (a ≫ b) =
      (TopCat.Presheaf.stalkFunctor _ x).map ((H₀ X k).map b).hom (stalkClass A hx a) := by
  unfold stalkClass edge
  erw [(H₀ X k).map_comp, ← assoc, sectionGerm_comp]

lemma stalkClass_res {x : X} (hx : x ∈ V) (h : V ≤ U) (a : basisD k U ⟶ A) :
    stalkClass A hx (restrictTo k h ≫ a) = stalkClass A (h hx) a := by
  unfold stalkClass sectionGerm restrictTo
  rw [edge_natural, freeSections_left, TopCat.Presheaf.germ_res_apply]

set_option maxHeartbeats 800000 in
lemma stalkClass_eq {x : X} (hx : x ∈ U) (a b : basisD k U ⟶ A)
    (he : stalkClass A hx a = stalkClass A hx b) :
    ∃ (V : Opens X) (h : V ≤ U), x ∈ V ∧ restrictTo k h ≫ a = restrictTo k h ≫ b := by
  let G := (H₀ X k).obj A
  obtain ⟨W, hxw, i, j, h⟩ := G.presheaf.germ_eq x hx hx
    (freeSections U G (edge A U a)) (freeSections U G (edge A U b)) he
  have h' : edge A W (restrictTo k i.le ≫ a) = edge A W (restrictTo k i.le ≫ b) := by
    apply (freeSections W G).injective
    unfold restrictTo
    rw [edge_natural, freeSections_left, edge_natural, freeSections_left]
    rw [Subsingleton.elim j i] at h
    exact h
  have hz : edge A W (restrictTo k i.le ≫ a - restrictTo k i.le ≫ b) = 0 := by
    unfold edge at *
    erw [(H₀ X k).map_sub, comp_sub, h', sub_self]
  obtain ⟨V, hv, hxv, hz'⟩ := edge_erase _ hz hxw
  change restrictTo k hv ≫ (restrictTo k i.le ≫ a - restrictTo k i.le ≫ b) = 0 at hz'
  rw [comp_sub, ← assoc, ← assoc, restrictTo_comp, sub_eq_zero] at hz'
  exact ⟨V, hv.trans i.le, hxv, hz'⟩

lemma stalkClass_exists {x : X} (t : ((H₀ X k).obj A).presheaf.stalk x) :
    ∃ (V : Opens X) (h : x ∈ V) (a : basisD k V ⟶ A), stalkClass A h a = t := by
  let G := (H₀ X k).obj A
  obtain ⟨W, hw, s, hs⟩ := G.presheaf.exists_germ_eq t
  obtain ⟨V, hv, hx, a, he⟩ := edge_lift A ((freeSections W G).symm s) hw
  refine ⟨V, hx, a, ?_⟩
  unfold stalkClass sectionGerm
  rw [he, freeSections_left, Equiv.apply_symm_apply, TopCat.Presheaf.germ_res_apply]
  exact hs

lemma stalkClass_bijective {x : X} (hx : x ∈ U)
    (h : ∀ W : Opens X, x ∈ W → ∃ V : Opens X, V ≤ W ∧ x ∈ V ∧
      ∃ e : V ≤ U, Function.Bijective (fun a : basisD k U ⟶ A => restrictTo k e ≫ a)) :
    Function.Bijective (stalkClass A hx) := by
  constructor
  · intro a b he
    obtain ⟨W, hw, hxw, h'⟩ := stalkClass_eq hx a b he
    obtain ⟨V, hv, _, e, hh⟩ := h W hxw
    apply hh.injective
    change restrictTo k e ≫ a = restrictTo k e ≫ b
    rw [← restrictTo_comp k hv hw, assoc, h', assoc]
  · intro t
    obtain ⟨W, hw, a, ha⟩ := stalkClass_exists t
    obtain ⟨V, hv, hxv, e, hh⟩ := h W hw
    obtain ⟨b, hb⟩ := hh.surjective (restrictTo k hv ≫ a)
    refine ⟨b, ?_⟩
    change restrictTo k e ≫ b = _ at hb
    rw [← stalkClass_res hxv e, hb, stalkClass_res, ha]

lemma at_minimal {x : X} (hx : x ∈ U) (h : ∀ W : Opens X, x ∈ W → U ≤ W) :
    Function.Bijective (stalkClass A hx) := by
  refine stalkClass_bijective hx (fun W hw => ⟨U, h W hw, hx, le_rfl, ?_⟩)
  simp only [restrictTo_id, id_comp]
  exact Function.bijective_id

lemma at_down {M : DSh k (P α c)} (R : Region α c) :
    Function.Bijective (stalkClass M
      (show Topology.WithLowerSet.toLowerSet R ∈ down R from le_refl R)) := by
  apply at_minimal
  intro W hw y hy
  exact W.isOpen hy hw

end Point

section ExactComparison
open Category DerivedCategory CategoryTheory.Functor
variable {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D]
  (L : C ⥤ D) [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]

set_option maxHeartbeats 800000 in
def homology_transfer (i : ℤ) :
    L.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ HomologicalComplex.homologyFunctor D _ i ≅
      HomologicalComplex.homologyFunctor C _ i ⋙ L :=
  NatIso.ofComponents (fun K => (K.sc i).mapHomologyIso L)
    (fun f => ShortComplex.mapHomologyIso_hom_naturality
      ((HomologicalComplex.shortComplexFunctor C (ComplexShape.up ℤ) i).map f) L)

set_option maxHeartbeats 800000 in
def derivedH (i : ℤ) :
    L.mapDerivedCategory ⋙ homologyFunctor D i ≅ homologyFunctor C i ⋙ L := by
  let hC := homologyFunctor C i
  let hD := homologyFunctor D i
  let L' := L.mapDerivedCategory
  let K := L.mapHomologicalComplex (ComplexShape.up ℤ)
  refine Localization.liftNatIso Q (HomologicalComplex.quasiIso C (ComplexShape.up ℤ))
    (Q ⋙ (L' ⋙ hD)) (Q ⋙ (hC ⋙ L)) (L' ⋙ hD) (hC ⋙ L) ?_
  exact (associator Q L' hD).symm ≪≫
    isoWhiskerRight L.mapDerivedCategoryFactors hD ≪≫
    associator K Q hD ≪≫ isoWhiskerLeft K (homologyFunctorFactors D i) ≪≫
    homology_transfer L i ≪≫ isoWhiskerRight (homologyFunctorFactors C i).symm L ≪≫
    associator Q hC L

end ExactComparison

section NormalBasis
open Category DerivedCategory
variable {X Y : TopCat.{0}}

def normalizeSingle {F : DSh k X} {G B : Sh k X}
    (e : F ≅ (S₀ X k).obj G) (σ : B ≅ (H₀ X k).obj F) :
    (S₀ X k).obj B ≅ F :=
  (S₀ X k).mapIso (σ ≪≫ (H₀ X k).mapIso e ≪≫
    (singleFunctorCompHomologyFunctorIso (Sh k X) 0).app G) ≪≫ e.symm

set_option maxHeartbeats 800000 in
lemma normalizeSingle_spec {F : DSh k X} {G : Sh k X} {U : Opens X}
    (e : F ≅ (S₀ X k).obj G) (σ : (freeSheaf k X).obj U ≅ (H₀ X k).obj F) :
    edge F U (normalizeSingle e σ).hom = σ.hom := by
  let i := singleFunctorCompHomologyFunctorIso (Sh k X) 0
  let a := σ ≪≫ (H₀ X k).mapIso e ≪≫ i.app G
  have he := i.inv.naturality a.hom
  dsimp only [Functor.comp_map, Functor.id_map] at he
  change i.inv.app _ ≫ (H₀ X k).map ((S₀ X k).map a.hom ≫ e.inv) = σ.hom
  erw [(H₀ X k).map_comp, ← assoc, ← he, assoc]
  dsimp only [a, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom]
  erw [assoc, assoc, Iso.hom_inv_id_app_assoc, ← Functor.map_comp, e.hom_inv_id,
    CategoryTheory.Functor.map_id, comp_id]

variable (k : Type) [CommRing k] (f : X ⟶ Y)

abbrev inverseSh (f : X ⟶ Y) := TopCat.Sheaf.pullback (ModuleCat.{0} k) f

def basisEdgeIso (U : Opens Y) :
    (freeSheaf k X).obj ((Opens.map f).obj U) ≅
      (H₀ X k).obj ((inverseD k f).obj (basisD k U)) :=
  freeInverse k f U ≪≫ (inverseSh k f).mapIso
    ((singleFunctorCompHomologyFunctorIso (Sh k Y) 0).symm.app _) ≪≫
      (derivedH (inverseSh k f) 0).symm.app _

def normBasis (U : Opens Y) :
    basisD k ((Opens.map f).obj U) ≅ (inverseD k f).obj (basisD k U) :=
  normalizeSingle (((inverseSh k f).mapDerivedCategorySingleFunctor 0).app _) (basisEdgeIso k f U)

variable {k}

set_option maxHeartbeats 800000 in
lemma edge_base_change {U : Opens Y} {A : DSh k Y} (a : basisD k U ⟶ A) :
    edge _ _ ((normBasis k f U).hom ≫ (inverseD k f).map a) ≫
      (derivedH (inverseSh k f) 0).hom.app A =
      (freeInverse k f U).hom ≫ (inverseSh k f).map (edge A U a) := by
  have e := (derivedH (inverseSh k f) 0).hom.naturality a
  dsimp only [Functor.comp_map] at e
  have h : edge _ _ (normBasis k f U).hom = (basisEdgeIso k f U).hom :=
    normalizeSingle_spec _ _
  unfold edge at h ⊢
  erw [(H₀ X k).map_comp, ← assoc, h, assoc, e]
  let i := singleFunctorCompHomologyFunctorIso (Sh k Y) 0
  let H := derivedH (inverseSh k f) 0
  change ((freeInverse k f U).hom ≫
    (inverseSh k f).map (i.inv.app ((freeSheaf k Y).obj U)) ≫ H.inv.app (basisD k U)) ≫
    H.hom.app (basisD k U) ≫ (inverseSh k f).map ((H₀ Y k).map a) = _
  erw [assoc (freeInverse k f U).hom, assoc ((inverseSh k f).map _),
    H.inv_hom_id_app_assoc, ← (inverseSh k f).map_comp] <;> rfl

end NormalBasis

section PullStalk
open Category TopCat.Presheaf
variable {X Y : TopCat.{0}} (f : X ⟶ Y)

def stalkPull (M : Sh k Y) (x : X) : M.presheaf.stalk (f x) ⟶ ((inverseSh k f).obj M).presheaf.stalk x :=
  (stalkFunctor _ (f x)).map
    ((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat k) f).unit.app M).hom ≫
    stalkPushforward _ f _ x

set_option maxHeartbeats 800000 in
lemma stalkPull_germ (M : Sh k Y) (x : X) (U : Opens Y) (hx : f x ∈ U) :
    M.presheaf.germ U (f x) hx ≫ stalkPull f M x =
      ((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat k) f).unit.app M).hom.app (op U) ≫
        ((inverseSh k f).obj M).presheaf.germ ((Opens.map f).obj U) x hx := by
  unfold stalkPull
  erw [← assoc, stalkFunctor_map_germ, assoc, stalkPushforward_germ] <;> rfl

set_option maxHeartbeats 1000000 in
lemma sheaf_pull_unit (M : Sh k Y) :
    ((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat k) f).unit.app M).hom ≫
      (TopCat.Presheaf.pushforward (ModuleCat k) f).map
        ((TopCat.Sheaf.pullbackIso (ModuleCat k) f).hom.app M).hom =
    (TopCat.Presheaf.pullbackPushforwardAdjunction (ModuleCat k) f).unit.app M.obj ≫
      (TopCat.Presheaf.pushforward (ModuleCat k) f).map
        (toSheafify (Opens.grothendieckTopology X)
          ((TopCat.Presheaf.pullback (ModuleCat k) f).obj M.obj)) := by
  let J := Opens.grothendieckTopology Y
  let K := Opens.grothendieckTopology X
  let L := Opens.map f
  let A := ModuleCat.{0} k
  let adj := L.sheafAdjunctionContinuous A J K
  let adj' := Functor.sheafPullbackConstruction.sheafAdjunctionContinuous L A J K
  have he := Adjunction.unit_leftAdjointUniq_hom_app adj adj' M
  change (sheafToPresheaf J A).map
    (adj.unit.app M ≫ (L.sheafPushforwardContinuous A J K).map
      ((Adjunction.leftAdjointUniq adj adj').hom.app M)) = _
  rw [he]
  dsimp only [adj', Functor.sheafPullbackConstruction.sheafAdjunctionContinuous]
  erw [Adjunction.map_restrictFullyFaithful_unit_app, Adjunction.comp_unit_app]
  simp only [Iso.refl_hom, NatTrans.id_app, CategoryTheory.Functor.map_id,
    Category.comp_id] <;> rfl

set_option maxHeartbeats 1000000 in
lemma stalkPull_iso (M : Sh k Y) (x : X) : IsIso (stalkPull f M x) := by
  let P := (TopCat.Presheaf.pullback (ModuleCat k) f).obj M.obj
  let s := toSheafify (Opens.grothendieckTopology X) P
  let e := (TopCat.Sheaf.pullbackIso (ModuleCat k) f).app M
  let u := ((TopCat.Sheaf.forget (ModuleCat k) X) ⋙ stalkFunctor _ x).mapIso e
  have h : stalkPull f M x ≫ u.hom =
      (stalkPullbackIso (ModuleCat k) f M.obj x).hom ≫ (stalkFunctor _ x).map s := by
    apply stalk_hom_ext
    intro U hU
    have he := NatTrans.congr_app (sheaf_pull_unit f M) (op U)
    change M.presheaf.germ U (f x) hU ≫ stalkPull f M x ≫
      (stalkFunctor _ x).map e.hom.hom =
      M.presheaf.germ U (f x) hU ≫ stalkPullbackHom (ModuleCat k) f M.obj x ≫
        (stalkFunctor _ x).map s
    erw [← assoc, stalkPull_germ, ← assoc, germ_stalkPullbackHom,
      assoc _ _ ((stalkFunctor _ x).map e.hom.hom), assoc _ _ ((stalkFunctor _ x).map s),
      stalkFunctor_map_germ _ x hU e.hom.hom, stalkFunctor_map_germ _ x hU s]
    let G : X.Presheaf (ModuleCat.{0} k) := sheafify (Opens.grothendieckTopology X) P
    let t := G.germ ((Opens.map f).obj U) x hU
    have hc := congrArg (fun m : M.obj.obj (op U) ⟶ G.obj (op ((Opens.map f).obj U)) =>
      m ≫ t) he
    erw [← assoc, ← assoc]
    exact hc
  have hi : IsIso (stalkPull f M x ≫ u.hom) := by
    rw [h]
    exact IsIso.comp_isIso' (stalkPullbackIso (ModuleCat k) f M.obj x).isIso_hom
      (stalkFunctor_map_unit_toSheafify_isIso x (ModuleCat k) P)
  letI : IsIso u.hom := u.isIso_hom
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ (stalkPull f M x) u.hom u.isIso_hom hi

set_option maxHeartbeats 800000 in
lemma base_sections {U : Opens Y} {M : Sh k Y} (a : (freeSheaf k Y).obj U ⟶ M) :
    freeSections _ _ ((freeInverse k f U).hom ≫ (inverseSh k f).map a) =
    ((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat k) f).unit.app M).hom.app (op U)
      (freeSections U M a) := by
  let adj := TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat k) f
  have h : adj.homEquiv _ _ ((inverseSh k f).map a) = a ≫ adj.unit.app M := by
    erw [Adjunction.homEquiv_unit, adj.unit.naturality a] <;> rfl
  rw [freeSections_right]
  dsimp only [freeInverse]
  erw [Equiv.apply_symm_apply, ← inverseSections_right, id_comp]
  change freeSections U _ (adj.homEquiv _ _ ((inverseSh k f).map a)) = _
  rw [h, freeSections_right]

set_option maxHeartbeats 800000 in
lemma base_germ {U : Opens Y} {M : Sh k Y} (a : (freeSheaf k Y).obj U ⟶ M)
    (x : X) (hx : f x ∈ U) :
    sectionGerm _ (U := (Opens.map f).obj U) (x := x) hx
      ((freeInverse k f U).hom ≫ (inverseSh k f).map a) =
    stalkPull f M x (sectionGerm M hx a) := by
  unfold sectionGerm
  rw [base_sections]
  have he := stalkPull_germ f M x U hx
  exact (ConcreteCategory.congr_hom he (freeSections U M a)).symm

end PullStalk

section Generator
open Category
variable {X Y : TopCat.{0}}

lemma bijective_square {A B C D : Type*} {u : A → B} {v : C → D} {f : A → C} {g : B → D}
    (hf : Function.Bijective f) (hg : Function.Bijective g) (hv : Function.Bijective v)
    (h : ∀ x, g (u x) = v (f x)) : Function.Bijective u := by
  apply (Function.Bijective.of_comp_iff' hg u).mp
  rw [show g ∘ u = v ∘ f from funext h]
  exact hv.comp hf

lemma stalk_iso_bijective {F G : Sh k X} (x : X) (e : F ≅ G) :
    Function.Bijective (fun s : F.presheaf.stalk x =>
      (TopCat.Presheaf.stalkFunctor _ x).map e.hom.hom s) := by
  let hi := ((TopCat.Sheaf.forget (ModuleCat k) X) ⋙ TopCat.Presheaf.stalkFunctor _ x).mapIso e
  exact (ConcreteCategory.isIso_iff_bijective hi.hom).mp hi.isIso_hom

set_option maxHeartbeats 1200000 in
lemma transfer_bijective (f : X ⟶ Y) {U : Opens Y} (A : DSh k Y)
    (x : X) (hx : f x ∈ U)
    (ha : Function.Bijective (stalkClass A hx))
    (hb : Function.Bijective (stalkClass ((inverseD k f).obj A)
      (show x ∈ (Opens.map f).obj U from hx))) :
    Function.Bijective (fun a : basisD k U ⟶ A => (inverseD k f).map a) := by
  let e := (derivedH (inverseSh k f) 0).app A
  let t := stalkPull f ((H₀ Y k).obj A) x
  have ht : Function.Bijective (fun s => t s) :=
    (ConcreteCategory.isIso_iff_bijective t).mp (stalkPull_iso f _ _)
  let q := normBasis k f U
  let m := Iso.homCongr q.symm (Iso.refl ((inverseD k f).obj A))
  refine bijective_square ha ((stalk_iso_bijective x e).comp (hb.comp m.bijective)) ht ?_
  intro a
  have he : m ((inverseD k f).map a) = q.hom ≫ (inverseD k f).map a := by
    change q.hom ≫ _ ≫ 𝟙 _ = _
    rw [comp_id]
  simp only [Function.comp_apply, he]
  change (TopCat.Presheaf.stalkFunctor _ x).map e.hom.hom
    (sectionGerm _ (U := (Opens.map f).obj U) (x := x) hx
      (edge _ _ ((normBasis k f U).hom ≫ (inverseD k f).map a))) = _
  erw [← sectionGerm_comp, edge_base_change]
  exact base_germ f (edge A U a) x hx

lemma Tests.unshifted {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
    [∀ i : ℤ, (shiftFunctor D i).Additive] [Pretriangulated D]
    {F A B : D} {f : A ⟶ B} (h : Tests F f) :
    Function.Bijective (fun a : B ⟶ F => f ≫ a) := by
  let e : F ≅ F⟦(0 : ℤ)⟧ := ((shiftFunctorZero D ℤ).app F).symm
  refine bijective_square (Iso.homCongr (Iso.refl B) e).bijective
    (Iso.homCongr (Iso.refl A) e).bijective (h 0) ?_
  intro a
  change 𝟙 _ ≫ (f ≫ a) ≫ e.hom = f ≫ 𝟙 _ ≫ a ≫ e.hom
  rw [id_comp, id_comp, assoc]

lemma regular_stalk {F : DSh k (V n)} (h : Regular α c F) (x : E n)
    {U : Opens (V n)} (hx : x ∈ U) (he : U = tube (upper α c v hv x)) :
    Function.Bijective (stalkClass F hx) := by
  subst U
  let T := upper α c v hv x
  refine stalkClass_bijective hx ?_
  intro W hw
  obtain ⟨D, hd, hxd, hc⟩ := basis_inside (U := W ⊓ tube T) ⟨hw, hx⟩
  obtain ⟨y, hy, _, hy'⟩ := near_chamber (R := T)
    (fun j hj => le_of_lt (show c j < α j x from hj)) Set.Subset.rfl hxd
  have ht : Tests F (restrictTo k (hd.trans inf_le_right)) := h T D _ hc ⟨y, hy, hy'⟩
  exact ⟨D, hd.trans inf_le_left, hxd, hd.trans inf_le_right, ht.unshifted⟩

lemma pull_generator (M : DSh k (P α c))
    (h : Regular α c ((pull k α c v hv).obj M)) (R : Region α c) :
    Function.Bijective (fun a : basisD k (down R) ⟶ M => (pull k α c v hv).map a) := by
  obtain ⟨x, hx⟩ := region_surjective v hv (c := c) (Topology.WithLowerSet.toLowerSet R)
  have hx' : upper α c v hv x = R := congrArg Topology.WithLowerSet.ofLowerSet hx
  have hm : regionMap α c v hv x ∈ down R := by rw [hx]; exact le_refl R
  refine transfer_bijective (regionMap α c v hv) M x hm ?_ ?_
  · apply at_minimal
    intro W hw y hy
    rw [hx] at hw
    exact W.isOpen hy hw
  · exact regular_stalk v hv h x _ ((preimage_down v hv R).trans (congrArg tube hx'.symm))

end Generator

/-
Agreement on an intersection suffices for existence of a glued class.
For vanishing on a union, a class zero on both pieces can still be a
connecting image from the overlap. Naturality shows that extending the
overlap class to one piece kills that image on the smaller union.
-/
section Patching
open Category Preadditive Pretriangulated
variable {X : TopCat.{0}} {U V W : Opens X}

abbrev Sec (F : DSh k X) (U : Opens X) := basisD k U ⟶ F

def restriction (e : V ≤ U) {F : DSh k X} (a : Sec F U) : Sec F V :=
  restrictTo k e ≫ a

lemma rr {F : DSh k X} (h : W ≤ V) (g : V ≤ U) (a : Sec F U) :
    restriction h (restriction g a) = restriction (h.trans g) a := by
  unfold restriction
  rw [← assoc, restrictTo_comp]

lemma rid {F : DSh k X} (a : Sec F U) : restriction le_rfl a = a := by
  unfold restriction
  rw [restrictTo_id, id_comp]

lemma rz {F : DSh k X} (h : V ≤ U) : restriction h (0 : Sec F U) = 0 :=
  comp_zero

lemma rsub {F : DSh k X} (h : V ≤ U) (a b : Sec F U) :
    restriction h (a-b) = restriction h a - restriction h b :=
  comp_sub _ _ _

lemma radd {F : DSh k X} (h : V ≤ U) (a b : Sec F U) :
    restriction h (a+b) = restriction h a + restriction h b :=
  comp_add _ _ _ _ _ _

set_option maxHeartbeats 800000 in
lemma mv_middle {C D : Type*} [Category C] [Abelian C] [Category D] [Preadditive D]
    [HasZeroObject D] [HasShift D ℤ] [∀ i : ℤ, (shiftFunctor D i).Additive] [Pretriangulated D]
    (L : C ⥤ D) [L.Additive] {A B E H : C} {m : A ⟶ B} {n : A ⟶ E}
    {p : B ⟶ H} {q : E ⟶ H} (δ : L.obj H ⟶ (L.obj A)⟦(1 : ℤ)⟧)
    (ht : Triangle.mk (L.map (biprod.lift m (-n))) (L.map (biprod.desc p q)) δ ∈ distTriang D)
    {Z : D} (a : L.obj B ⟶ Z) (b : L.obj E ⟶ Z) (h : L.map m ≫ a = L.map n ≫ b) :
    ∃ z : L.obj H ⟶ Z, L.map p ≫ z = a ∧ L.map q ≫ z = b := by
  let T := Triangle.mk (L.map (biprod.lift m (-n))) (L.map (biprod.desc p q)) δ
  let u := L.map (biprod.fst : B ⊞ E ⟶ B) ≫ a + L.map (biprod.snd : B ⊞ E ⟶ E) ≫ b
  have hu : T.mor₁ ≫ u = 0 := by
    change L.map (biprod.lift m (-n)) ≫ u = 0
    unfold u
    erw [comp_add, ← assoc, ← assoc, ← L.map_comp, ← L.map_comp, biprod.lift_fst, biprod.lift_snd,
      L.map_neg, neg_comp, h, add_neg_cancel]
  obtain ⟨z, hz⟩ := T.yoneda_exact₂ ht u hu
  change u = L.map (biprod.desc p q) ≫ z at hz
  refine ⟨z, ?_, ?_⟩
  · erw [← biprod.inl_desc p q, L.map_comp, assoc, ← hz]
    dsimp only [u]
    erw [comp_add, ← assoc, ← assoc, ← L.map_comp, ← L.map_comp, biprod.inl_fst,
      biprod.inl_snd, L.map_zero, CategoryTheory.Functor.map_id, zero_comp, id_comp, add_zero]
  · erw [← biprod.inr_desc p q, L.map_comp, assoc, ← hz]
    dsimp only [u]
    erw [comp_add, ← assoc, ← assoc, ← L.map_comp, ← L.map_comp, biprod.inr_fst,
      biprod.inr_snd, L.map_zero, CategoryTheory.Functor.map_id, zero_comp, id_comp, zero_add]

lemma mv_patch {F : DSh k X} (a : Sec F U) (b : Sec F V)
    (h : restriction (inf_le_left : U ⊓ V ≤ U) a = restriction inf_le_right b) :
    ∃ z : Sec F (U ⊔ V), restriction le_sup_left z = a ∧ restriction le_sup_right z = b := by
  let m := (freeSheaf k X).map (homOfLE (inf_le_left : U ⊓ V ≤ U))
  let n := (freeSheaf k X).map (homOfLE (inf_le_right : U ⊓ V ≤ V))
  let p := (freeSheaf k X).map (homOfLE (le_sup_left : U ≤ U ⊔ V))
  let q := (freeSheaf k X).map (homOfLE (le_sup_right : V ≤ U ⊔ V))
  exact mv_middle (S₀ X k) (m := m) (n := n) (p := p) (q := q)
    (mv_shortExact k U V).singleδ (mv_shortExact k U V).singleTriangle_distinguished a b h

set_option maxHeartbeats 800000 in
lemma mv_boundary {F : DSh k X} (a : Sec F (U ⊔ V))
    (ha : restriction le_sup_left a = (0 : Sec F U))
    (hb : restriction le_sup_right a = (0 : Sec F V)) :
    ∃ t : (basisD k (U ⊓ V))⟦(1 : ℤ)⟧ ⟶ F,
      a = (mv_shortExact k U V).singleδ ≫ t := by
  let S := S₀ X k
  let T := (mv_shortExact k U V).singleTriangle
  let p := (freeSheaf k X).map (homOfLE (le_sup_left : U ≤ U ⊔ V))
  let q := (freeSheaf k X).map (homOfLE (le_sup_right : V ≤ U ⊔ V))
  have hz : S.map (biprod.desc p q) ≫ a = 0 := by
    have he := biprod.total (X := (freeSheaf k X).obj U) (Y := (freeSheaf k X).obj V)
    have he' := congrArg S.map he
    rw [S.map_add, S.map_comp, S.map_comp, CategoryTheory.Functor.map_id] at he'
    change S.map p ≫ a = 0 at ha
    change S.map q ≫ a = 0 at hb
    rw [← id_comp (S.map (biprod.desc p q) ≫ a), ← he', add_comp, assoc, assoc,
      ← assoc (S.map biprod.inl), ← assoc (S.map biprod.inr), ← S.map_comp, ← S.map_comp,
      biprod.inl_desc, biprod.inr_desc, ha, hb, comp_zero, comp_zero, add_zero]
  exact T.yoneda_exact₃ (mv_shortExact k U V).singleTriangle_distinguished a hz

set_option maxHeartbeats 1000000 in
lemma mv_delta_zero (k : Type) [CommRing k] (U V : Opens X) :
    (mv_shortExact k U V).singleδ ≫
      ((shiftFunctor _ (1 : ℤ)).map (restrictTo k (inf_le_left : U ⊓ V ≤ U))) = 0 := by
  let T := (mv_shortExact k U V).singleTriangle
  let S := S₀ X k
  have hz := comp_distTriang_mor_zero₂₃ _ (rot_of_distTriang T
    (mv_shortExact k U V).singleTriangle_distinguished)
  change (mv_shortExact k U V).singleδ ≫ (-((shiftFunctor _ (1 : ℤ)).map (S.map (mv k U V).f))) = 0 at hz
  rw [comp_neg, neg_eq_zero] at hz
  have he : restrictTo k (inf_le_left : U ⊓ V ≤ U) =
      S.map (mv k U V).f ≫ S.map biprod.fst := by
    let m := (freeSheaf k X).map (homOfLE (inf_le_left : U ⊓ V ≤ U))
    let n := (freeSheaf k X).map (homOfLE (inf_le_right : U ⊓ V ≤ V))
    exact (congrArg S.map (biprod.lift_fst m (-n)).symm).trans
      (S.map_comp (biprod.lift m (-n)) biprod.fst)
  erw [he, Functor.map_comp, ← assoc, hz, zero_comp]

def upEquiv {D : Type*} [Category D] [HasShift D ℤ] (F Z : D) (i : ℤ) :
    (Z ⟶ F⟦i-1⟧) ≃ (Z⟦(1 : ℤ)⟧ ⟶ F⟦i⟧) :=
  (Functor.FullyFaithful.ofFullyFaithful (shiftFunctor D (1 : ℤ))).homEquiv.trans
    (Iso.homCongr (Iso.refl _)
      ((shiftFunctorAdd' D (i-1) 1 i (sub_add_cancel i 1)).app F).symm)

lemma up_natural {D : Type*} [Category D] [HasShift D ℤ] {F A B : D} (i : ℤ)
    (g : A ⟶ B) (a : B ⟶ F⟦i-1⟧) :
    upEquiv F A i (g ≫ a) = ((shiftFunctor _ (1 : ℤ)).map g) ≫ upEquiv F B i a := by
  let e := (shiftFunctorAdd' D (i-1) 1 i (sub_add_cancel i 1)).app F
  change 𝟙 _ ≫ ((shiftFunctor _ (1 : ℤ)).map (g ≫ a)) ≫ e.inv = _ ≫ 𝟙 _ ≫ ((shiftFunctor _ (1 : ℤ)).map a) ≫ e.inv
  rw [id_comp, id_comp, Functor.map_comp, assoc]

set_option maxHeartbeats 1200000 in
lemma mv_kill {F : DSh k X} {i : ℤ} (a : Sec (F⟦i⟧) (U ⊔ V))
    (ha : restriction le_sup_left a = (0 : Sec (F⟦i⟧) U))
    (hb : restriction le_sup_right a = (0 : Sec (F⟦i⟧) V)) :
    ∃ t : Sec (F⟦i-1⟧) (U ⊓ V), ∀ {U' V' : Opens X} (u : U' ≤ U) (v : V' ≤ V)
      (b : Sec (F⟦i-1⟧) U'),
      restriction (inf_le_left : U' ⊓ V' ≤ U') b = restriction (inf_le_inf u v) t →
      restriction (sup_le_sup u v) a = 0 := by
  obtain ⟨s, hs⟩ := mv_boundary a ha hb
  obtain ⟨t, ht⟩ := (upEquiv F (basisD k (U ⊓ V)) i).surjective s
  refine ⟨t, ?_⟩
  intro U' V' u v b he
  let d := (mv_shortExact k U V).singleδ
  let d' := (mv_shortExact k U' V').singleδ
  have hd : restrictTo k (sup_le_sup u v) ≫ d =
      d' ≫ ((shiftFunctor _ (1 : ℤ)).map (restrictTo k (inf_le_inf u v))) :=
    (ShortComplex.ShortExact.singleTriangle.map (mv_shortExact k U' V')
      (mv_shortExact k U V) (mvMap k u v)).comm₃.symm
  change a = d ≫ s at hs
  unfold restriction at he ⊢
  erw [hs, ← assoc, hd, assoc, ← ht, ← up_natural, ← he, up_natural, ← assoc]
  exact (congrArg (fun m => m ≫ upEquiv F _ i b) (mv_delta_zero k U' V')).trans zero_comp

end Patching

section Near
variable {X : TopCat.{0}} {F : DSh k X} {O U V : Opens X}
  {K L : Set X}

def Extends {O : Opens X} (a : Sec F O) (K : Set X) : Prop :=
  ∃ (W : Opens X) (h : O ≤ W), K ⊆ W ∧ ∃ b : Sec F W, restriction h b = a

def Erased {U : Opens X} (a : Sec F U) (O : Opens X) (K : Set X) : Prop :=
  ∃ (W : Opens X) (h : W ≤ U), O ≤ W ∧ K ⊆ W ∧ restriction h a = 0

def LiftsNear (F : DSh k X) (O : Opens X) (K : Set X) : Prop :=
  ∀ (i : ℤ) (a : Sec (F⟦i⟧) O), Extends a K

def KillsNear (F : DSh k X) (O : Opens X) (K : Set X) : Prop :=
  ∀ (i : ℤ) (U : Opens X) (h : O ≤ U), K ⊆ U →
    ∀ a : Sec (F⟦i⟧) U, restriction h a = 0 → Erased a O K

def Near (F : DSh k X) (O : Opens X) (K : Set X) : Prop :=
  LiftsNear F O K ∧ KillsNear F O K

lemma near_subset (h : K ⊆ O) : Near F O K := by
  constructor
  · exact fun _ a => ⟨O, le_rfl, h, a, rid a⟩
  · exact fun _ _ hu _ _ ha => ⟨O, hu, le_rfl, h, ha⟩

lemma vanishing_near {F : DSh k (OMA.S_mo_370900.V n)} {ψ : E n → ℝ} {hψ : ContDiff ℝ 1 ψ}
    {x : E n} (h : LocalVanishing F hψ x) :
    Near F (below hψ) {x} := by
  let O := below hψ
  constructor
  · intro i a
    obtain ⟨W, hw, hx, b, hb⟩ := (h i ⊤ (show x ∈ (⊤ : Opens (OMA.S_mo_370900.V n)) from trivial)).2
      (restriction (inf_le_right : ⊤ ⊓ O ≤ O) a)
    have he : restriction (inf_le_left : W ⊓ O ≤ W) b = restriction inf_le_right a :=
      hb.trans (rr (inf_le_inf_right O hw) inf_le_right a)
    obtain ⟨s, _, hs⟩ := mv_patch b a he
    exact ⟨W ⊔ O, le_sup_right, Set.singleton_subset_iff.mpr (Or.inl hx), s, hs⟩
  · intro i U hu hx a ha
    have hx' : x ∈ U := hx (Set.mem_singleton x)
    have hz : restriction (inf_le_left : U ⊓ O ≤ U) a = 0 := by
      rw [← rr (inf_le_right : U ⊓ O ≤ O) hu, ha, rz]
    obtain ⟨W, hw, hxw, hwa⟩ := (h i U hx').1 a hz
    let b := restriction (sup_le hw hu) a
    have h1 : restriction (le_sup_left : W ≤ W ⊔ O) b = 0 := (rr _ _ _).trans hwa
    have h2 : restriction (le_sup_right : O ≤ W ⊔ O) b = 0 := (rr _ _ _).trans ha
    obtain ⟨t, ht⟩ := mv_kill (F := F) (i := i) b h1 h2
    obtain ⟨D, hd, hxd, s, hs⟩ := (h (i-1) W hxw).2 t
    have he := ht hd (le_refl O) s hs
    unfold b at he
    rw [rr] at he
    exact ⟨D ⊔ O, sup_le (hd.trans hw) hu, le_sup_right, Set.singleton_subset_iff.mpr
      (Or.inl hxd), he⟩

lemma shrink_pair [NormalSpace X] (hk : IsClosed K) (hl : IsClosed L)
    (hu : O ≤ U) (hv : O ≤ V) (hku : K ⊆ U) (hlv : L ⊆ V)
    {W : Opens X} (ho : O ≤ W) (hw : K ∩ L ⊆ W) :
    ∃ (A B : Opens X), A ≤ U ∧ B ≤ V ∧ O ≤ A ∧ O ≤ B ∧ K ⊆ A ∧ L ⊆ B ∧ A ⊓ B ≤ W := by
  have hd : Disjoint (K \ (W : Set X)) (L \ (W : Set X)) :=
    Set.disjoint_left.mpr fun _ h h' => h.2 (hw ⟨h.1, h'.1⟩)
  obtain ⟨a, b, ha, hb, hka, hlb, hab⟩ :=
    normal_separation (hk.sdiff W.isOpen) (hl.sdiff W.isOpen) hd
  let A : Opens X := ⟨a, ha⟩
  let B : Opens X := ⟨b, hb⟩
  refine ⟨U ⊓ (A ⊔ W), V ⊓ (B ⊔ W), inf_le_left, inf_le_left,
    le_inf hu (ho.trans le_sup_right), le_inf hv (ho.trans le_sup_right), ?_, ?_, ?_⟩
  · intro y hy
    refine ⟨hku hy, ?_⟩
    by_cases hy' : y ∈ W
    · exact Or.inr hy'
    · exact Or.inl (hka ⟨hy, hy'⟩)
  · intro y hy
    refine ⟨hlv hy, ?_⟩
    by_cases hy' : y ∈ W
    · exact Or.inr hy'
    · exact Or.inl (hlb ⟨hy, hy'⟩)
  · intro y hy
    by_contra hn
    exact Set.disjoint_left.mp hab (hy.1.2.resolve_right hn) (hy.2.2.resolve_right hn)

lemma Extends.union [NormalSpace X] {i : ℤ} {a : Sec (F⟦i⟧) O}
    (hk : IsClosed K) (hl : IsClosed L) (hs : KillsNear F O (K ∩ L))
    (ha : Extends a K) (hb : Extends a L) : Extends a (K ∪ L) := by
  obtain ⟨U, hu, hku, b, he⟩ := ha
  obtain ⟨V, hv, hlv, d, he'⟩ := hb
  let e := restriction (inf_le_left : U ⊓ V ≤ U) b - restriction inf_le_right d
  have hz : restriction (le_inf hu hv) e = 0 := by
    unfold e
    rw [rsub, rr, rr, he, he', sub_self]
  obtain ⟨W, hw, ho, hi, hz'⟩ := hs i _ (le_inf hu hv)
    (fun _ h => ⟨hku h.1, hlv h.2⟩) e hz
  obtain ⟨A, B, hA, hB, hoA, hoB, hkA, hlB, hsub⟩ :=
    shrink_pair hk hl hu hv hku hlv ho hi
  have heq : restriction (inf_le_left : A ⊓ B ≤ A) (restriction hA b) =
      restriction inf_le_right (restriction hB d) := by
    have heq := congrArg (restriction hsub) hz'
    unfold e at heq
    rw [rr, rsub, rr, rr, rz, sub_eq_zero] at heq
    rw [rr, rr]
    exact heq
  obtain ⟨s, hs, _⟩ := mv_patch _ _ heq
  refine ⟨A ⊔ B, hoA.trans le_sup_left, Set.union_subset
    (fun _ h => Or.inl (hkA h)) (fun _ h => Or.inr (hlB h)), s, ?_⟩
  rw [← rr hoA le_sup_left, hs, rr, he]

lemma Erased.union [NormalSpace X] {i : ℤ} {a : Sec (F⟦i⟧) U}
    (hk : IsClosed K) (hl : IsClosed L) (hs : KillsNear F O (K ∩ L))
    (hL : LiftsNear F O K) (ha : Erased a O K) (hb : Erased a O L) :
    Erased a O (K ∪ L) := by
  obtain ⟨A, hA, hoA, hkA, he⟩ := ha
  obtain ⟨B, hB, hoB, hlB, he'⟩ := hb
  let b := restriction (sup_le hA hB) a
  have h1 : restriction (le_sup_left : A ≤ A ⊔ B) b = 0 := (rr _ _ _).trans he
  have h2 : restriction (le_sup_right : B ≤ A ⊔ B) b = 0 := (rr _ _ _).trans he'
  obtain ⟨t, ht⟩ := mv_kill (F := F) (i := i) b h1 h2
  obtain ⟨P, hoP, hkP, d, hd⟩ := hL (i-1) (restriction (le_inf hoA hoB) t)
  let e := restriction (inf_le_left : (A ⊓ B) ⊓ P ≤ A ⊓ B) t - restriction inf_le_right d
  have hz : restriction (le_inf (le_inf hoA hoB) hoP) e = 0 := by
    unfold e
    rw [rsub, rr, rr, hd, sub_self]
  obtain ⟨W, hw, ho, hi, hz'⟩ := hs (i-1) ((A ⊓ B) ⊓ P) _ (fun _ h => ⟨⟨hkA h.1, hlB h.2⟩, hkP h.1⟩) e hz
  obtain ⟨C, D, hC, hD, hoC, _, hkC, hlD, hsub⟩ :=
    shrink_pair hk hl (le_inf hoA hoP) hoB (fun _ h => ⟨hkA h, hkP h⟩) hlB ho hi
  have heq : restriction (inf_le_left : C ⊓ D ≤ C) (restriction (hC.trans inf_le_right) d) =
      restriction (inf_le_inf (hC.trans inf_le_left) hD) t := by
    have heq := congrArg (restriction hsub) hz'
    unfold e at heq
    rw [rr, rsub, rr, rr, rz, sub_eq_zero] at heq
    rw [rr]
    exact heq.symm
  have hzero := ht (hC.trans inf_le_left) hD _ heq
  unfold b at hzero
  rw [rr] at hzero
  exact ⟨C ⊔ D, sup_le ((hC.trans inf_le_left).trans hA) (hD.trans hB),
    hoC.trans le_sup_left, Set.union_subset (fun _ h => Or.inl (hkC h))
    (fun _ h => Or.inr (hlD h)), hzero⟩

end Near

/-
Extend and erase classes across compact sets by induction on the
number of coordinates allowed to vary. Slice along one coordinate
and take a finite subdivision into thin strips. Adjacent strips meet
in a slice, where the induction hypothesis controls the overlap.
Prove extension for all compact subsets before proving erasure.
-/
section Sweep
open Set

lemma compact_sweep {X : Type} [TopologicalSpace X] {K : Set X}
    (hK : IsCompact K) (f : X → ℝ) (hf : Continuous f) (P : Set X → Prop)
    (hop : ∀ L, P L → ∃ A : Set X, IsOpen A ∧ L ⊆ A ∧ ∀ B ⊆ A, P B)
    (hslice : ∀ L ⊆ K, IsCompact L → (∀ x ∈ L, ∀ y ∈ L, f x = f y) → P L)
    (hmerge : ∀ A ⊆ K, IsCompact A → ∀ B ⊆ K, IsCompact B →
      (∀ x ∈ A, ∀ y ∈ B, f x ≤ f y) → (∀ x ∈ A ∩ B, ∀ y ∈ A ∩ B, f x = f y) → P A → P B → P (A ∪ B)) :
    P K := by
  rcases K.eq_empty_or_nonempty with h | ⟨x, hx⟩
  · subst K
    exact hslice _ Subset.rfl hK (by simp)
  obtain ⟨a, ha⟩ := (hK.image hf).bddBelow
  obtain ⟨b, hb⟩ := (hK.image hf).bddAbove
  have hm : ∀ x ∈ K, f x ∈ Set.Icc a b :=
    fun x hx => ⟨ha (mem_image_of_mem f hx), hb (mem_image_of_mem f hx)⟩
  have ht : ∀ t : Set.Icc a b, ∃ A : Set X, IsOpen A ∧
      (K ∩ {x | f x = t.val}) ⊆ A ∧ ∀ B ⊆ A, P B := by
    intro t
    refine hop _ (hslice _ inter_subset_left
      (hK.inter_right (isClosed_eq hf continuous_const)) ?_)
    exact fun x hx y hy => Eq.trans hx.2 (Eq.symm hy.2)
  choose A ho hsub hP using ht
  let c (t : Set.Icc a b) := {s : Set.Icc a b | s.val ∉ f '' (K \ A t)}
  have hc : ∀ t, IsOpen (c t) := fun t =>
    ((hK.diff (ho t)).image hf).isClosed.isOpen_compl.preimage continuous_subtype_val
  have hcov : univ ⊆ ⋃ i, c i := by
    intro t _
    refine mem_iUnion.mpr ⟨t, ?_⟩
    rintro ⟨y, hy, he⟩
    exact hy.2 (hsub t ⟨hy.1, he⟩)
  obtain ⟨u, hu, hu', ⟨m, hm'⟩, hparts⟩ :=
    exists_monotone_Icc_subset_open_cover_Icc ((hm x hx).1.trans (hm x hx).2) hc hcov
  have main : ∀ i, P (K ∩ {y | f y ≤ (u i).val}) := by
    intro i
    induction i with
    | zero =>
      refine hslice _ inter_subset_left (hK.inter_right (isClosed_le hf continuous_const)) ?_
      intro y hy z hz
      have e : (u 0).val = a := hu
      exact le_antisymm (hy.2.trans (e.le.trans (hm z hz.1).1))
        (hz.2.trans (e.le.trans (hm y hy.1).1))
    | succ i ih =>
      let C := K ∩ {y | f y ≤ (u i).val}
      let D := K ∩ f ⁻¹' Set.Icc (u i).val (u (i+1)).val
      obtain ⟨j, hj⟩ := hparts i
      have hd : P D := by
        apply hP j
        intro y hy
        have hz : (⟨f y, hm y hy.1⟩ : Set.Icc a b) ∈ c j :=
          hj ⟨hy.2.1, hy.2.2⟩
        by_contra h
        exact hz ⟨y, ⟨hy.1, h⟩, rfl⟩
      have he : K ∩ {y | f y ≤ (u (i+1)).val} = C ∪ D := by
        ext y
        constructor
        · intro hy
          rcases le_total (f y) (u i).val with h | h
          · exact Or.inl ⟨hy.1, h⟩
          · exact Or.inr ⟨hy.1, h, hy.2⟩
        · rintro (hy | hy)
          · exact ⟨hy.1, le_trans hy.2 (show (u i).val ≤ (u (i+1)).val from
              hu' (Nat.le_succ _))⟩
          · exact ⟨hy.1, hy.2.2⟩
      rw [he]
      refine hmerge C inter_subset_left (hK.inter_right (isClosed_le hf continuous_const))
        D inter_subset_left (hK.inter_right (isClosed_Icc.preimage hf)) (fun _ hy _ hz => le_trans hy.2 hz.2.1) ?_ ih hd
      intro y hy z hz
      exact (le_antisymm hy.1.2 hy.2.2.1).trans (le_antisymm hz.1.2 hz.2.2.1).symm
  have e : K ∩ {y | f y ≤ (u m).val} = K :=
    inter_eq_self_of_subset_left fun y hy => (hm y hy).2.trans (hm' m le_rfl).ge
  exact e ▸ main m

variable {F : DSh k (V n)} {O : Opens (V n)}

def Varies (s : Finset (Fin n)) (K : Set (E n)) :=
  ∀ j ∉ s, ∀ x ∈ K, ∀ y ∈ K, x j = y j

lemma Varies.subset {s : Finset (Fin n)} {K L : Set (E n)}
    (h : Varies s K) (hl : L ⊆ K) : Varies s L :=
  fun j hj x hx y hy => h j hj x (hl hx) y (hl hy)

lemma Varies.slice {s : Finset (Fin n)} {j : Fin n} {K L : Set (E n)}
    (h : Varies (insert j s) K) (hl : L ⊆ K)
    (he : ∀ x ∈ L, ∀ y ∈ L, x j = y j) : Varies s L := by
  intro i hi
  by_cases hij : i = j
  · subst i
    exact he
  exact h.subset hl i (by simp [hij, hi])

set_option maxHeartbeats 1000000 in
lemma near_dimension (s : Finset (Fin n)) (K : Set (E n)) (hk : IsCompact K)
    (h : ∀ x ∈ K, Near F O {x}) (hv : Varies s K) : Near F O K := by
  induction s using Finset.induction_on generalizing K with
  | empty =>
    rcases K.eq_empty_or_nonempty with he | ⟨x,hx⟩
    · exact near_subset (he ▸ empty_subset _)
    have he : K = {x} := by
      refine Subset.antisymm ?_ (singleton_subset_iff.mpr hx)
      intro y hy
      show y = x
      ext j
      exact hv j (Finset.notMem_empty _) y hy x hx
    exact he.symm ▸ h x hx
  | @insert j s hj ih =>
    let f : E n → ℝ := fun x => x j
    have hf : Continuous f := by unfold f; fun_prop
    have hs : ∀ L ⊆ K, IsCompact L → (∀ x ∈ L, ∀ y ∈ L, f x = f y) → Near F O L :=
      fun L hL hcl he => ih L hcl (fun x hx => h x (hL hx)) (hv.slice hL he)
    have hext : ∀ L ⊆ K, IsCompact L → LiftsNear F O L := by
      intro L hL hcl i a
      refine compact_sweep hcl f hf (Extends a) ?_ ?_ ?_
      · rintro M ⟨U, hu, hmu, b, hb⟩
        exact ⟨U, U.isOpen, hmu, fun N hn => ⟨U, hu, hn, b, hb⟩⟩
      · exact fun M hm hc he => (hs M (hm.trans hL) hc he).1 i a
      · intro A ha hca B hb hcb _ he
        exact Extends.union (F := F) (i := i) hca.isClosed hcb.isClosed
          (hs _ (inter_subset_left.trans (ha.trans hL)) (hca.inter hcb) he).2
    refine ⟨hext _ Subset.rfl hk, ?_⟩
    intro i U hu hku a ha
    refine compact_sweep hk f hf (Erased a O) ?_ ?_ ?_
    · rintro M ⟨W, hw, how, hmw, hw'⟩
      exact ⟨W, W.isOpen, hmw, fun N hn => ⟨W, hw, how, hn, hw'⟩⟩
    · exact fun M hm hc he => (hs M hm hc he).2 i U hu (hm.trans hku) a ha
    · intro A hA hca B hB hcb _ he
      exact Erased.union (F := F) (i := i) hca.isClosed hcb.isClosed
        (hs _ (inter_subset_left.trans hA) (hca.inter hcb) he).2 (hext _ hA hca)

lemma near_compact {K : Set (E n)} (hk : IsCompact K)
    (h : ∀ x ∈ K, Near F O {x}) : Near F O K :=
  near_dimension Finset.univ K hk h (by simp [Varies])

end Sweep

/-
A compatible sequence always lifts to the union. For uniqueness, the
preceding degree only needs the images of restriction to stabilize after
one step. This also handles an exhaustion by relatively compact opens
where a class need only extend after restriction to the preceding open.
-/
section Milnor
open Category Preadditive Pretriangulated
variable {X : TopCat.{0}} {U : ℕ → Opens X} {F : DSh k X}

lemma telescope_eval (hu : Monotone U)
    (b : (S₀ X k).obj (∐ pieces k U) ⟶ F) (j : ℕ) :
    (S₀ X k).map (Sigma.ι (pieces k U) j) ≫ (S₀ X k).map (telescope (links k U hu)) ≫ b =
      (S₀ X k).map (Sigma.ι (pieces k U) j) ≫ b -
        restriction (hu (Nat.le_succ j)) ((S₀ X k).map (Sigma.ι (pieces k U) (j+1)) ≫ b) := by
  rw [← assoc, ← Functor.map_comp, telescope_component, Functor.map_sub,
    Functor.map_comp, sub_comp, assoc]
  rfl

set_option maxHeartbeats 1000000 in
lemma milnor_ex (hu : Monotone U) (a : ∀ j, Sec F (U j))
    (ha : ∀ j, restriction (hu (Nat.le_succ j)) (a (j+1)) = a j) :
    ∃ b : Sec F (⨆ j, U j), ∀ j, restriction (le_iSup U j) b = a j := by
  let S := S₀ X k
  let u := Cofan.IsColimit.desc (single_sum (pieces k U) 0) a
  have he (j : ℕ) : S.map (Sigma.ι (pieces k U) j) ≫ u = a j :=
    Cofan.IsColimit.fac (single_sum (pieces k U) 0) a j
  let T := (sequence_exact k U hu).singleTriangle
  have hz : T.mor₁ ≫ u = 0 := by
    change S.map (telescope (links k U hu)) ≫ u = 0
    apply Cofan.IsColimit.hom_ext (single_sum (pieces k U) 0)
    intro j
    change S.map (Sigma.ι (pieces k U) j) ≫ S.map (telescope (links k U hu)) ≫ u =
      S.map (Sigma.ι (pieces k U) j) ≫ 0
    rw [telescope_eval, he, he, ha, sub_self, comp_zero]
  obtain ⟨b, hb⟩ := T.yoneda_exact₂ (sequence_exact k U hu).singleTriangle_distinguished u hz
  change u = S.map (Sigma.desc (incs k U)) ≫ b at hb
  refine ⟨b, fun j => ?_⟩
  have h := he j
  erw [hb, ← assoc, ← S.map_comp, Sigma.ι_desc] at h
  exact h

def Stable (F : DSh k X) {U : ℕ → Opens X} (hu : Monotone U) :=
  ∀ j (a : Sec F (U (j+1))), ∃ b : Sec F (U (j+2)),
    restriction (hu (Nat.le_add_right j 2)) b = restriction (hu (Nat.le_succ j)) a

lemma telescope_solve (hu : Monotone U) (hs : Stable F hu)
    (t : (S₀ X k).obj (∐ pieces k U) ⟶ F) :
    ∃ b, (S₀ X k).map (telescope (links k U hu)) ≫ b = t := by
  let S := S₀ X k
  let w (j : ℕ) := S.map (Sigma.ι (pieces k U) j) ≫ t
  choose l hl using fun j (a : Sec F (U (j+1))) => hs j (a - w (j+1))
  let v : ∀ j, Sec F (U (j+1)) := Nat.rec (motive := fun j => Sec F (U (j+1))) 0 l
  let a (j : ℕ) : Sec F (U j) := w j + restriction (hu (Nat.le_succ j)) (v j)
  let b := Cofan.IsColimit.desc (single_sum (pieces k U) 0) a
  have he (j : ℕ) : S.map (Sigma.ι (pieces k U) j) ≫ b = a j :=
    Cofan.IsColimit.fac (single_sum (pieces k U) 0) a j
  refine ⟨b, ?_⟩
  apply Cofan.IsColimit.hom_ext (single_sum (pieces k U) 0)
  intro j
  change S.map (Sigma.ι (pieces k U) j) ≫ S.map (telescope (links k U hu)) ≫ b = w j
  rw [telescope_eval, he, he]
  have ha : restriction (hu (Nat.le_add_right j 2)) (v (j+1)) =
      restriction (hu (Nat.le_succ j)) (v j - w (j+1)) := hl j (v j)
  unfold a
  rw [radd, rr, ha, rsub]
  abel

set_option maxHeartbeats 1000000 in
lemma milnor_stable (hu : Monotone U) (i : ℤ) (hs : Stable (F⟦i-1⟧) hu)
    (a : Sec (F⟦i⟧) (⨆ j, U j)) (ha : ∀ j, restriction (le_iSup U j) a = 0) :
    a = 0 := by
  let S := S₀ X k
  let T := (sequence_exact k U hu).singleTriangle
  let hT := (sequence_exact k U hu).singleTriangle_distinguished
  have hz : T.mor₂ ≫ a = 0 := by
    change S.map (Sigma.desc (incs k U)) ≫ a = 0
    apply Cofan.IsColimit.hom_ext (single_sum (pieces k U) 0)
    intro j
    change S.map (Sigma.ι (pieces k U) j) ≫ S.map (Sigma.desc (incs k U)) ≫ a =
      S.map (Sigma.ι (pieces k U) j) ≫ 0
    rw [← assoc, ← S.map_comp, Sigma.ι_desc, comp_zero]
    exact ha j
  obtain ⟨s, hs'⟩ := T.yoneda_exact₃ hT a hz
  obtain ⟨t, ht⟩ := (upEquiv F T.obj₁ i).surjective s
  obtain ⟨b, hb⟩ := telescope_solve hu hs t
  have hd : T.mor₃ ≫ ((shiftFunctor _ (1 : ℤ)).map T.mor₁) = 0 := by
    have h := comp_distTriang_mor_zero₂₃ _ (rot_of_distTriang T hT)
    change T.mor₃ ≫ (-((shiftFunctor _ (1 : ℤ)).map T.mor₁)) = 0 at h
    rwa [comp_neg, neg_eq_zero] at h
  change T.mor₁ ≫ b = t at hb
  erw [hs', ← ht, ← hb, up_natural, ← assoc, hd, zero_comp] <;> rfl

lemma milnor_inj (hu : Monotone U) (i : ℤ)
    (hs : ∀ j, Function.Surjective
      (fun a : Sec (F⟦i-1⟧) (U (j+1)) => restriction (hu (Nat.le_succ j)) a))
    (a : Sec (F⟦i⟧) (⨆ j, U j)) (ha : ∀ j, restriction (le_iSup U j) a = 0) :
    a = 0 := by
  refine milnor_stable (F := F) hu i ?_ a ha
  intro j z
  obtain ⟨b, hb⟩ := hs (j+1) z
  refine ⟨b, ?_⟩
  change restriction _ b = z at hb
  rw [← rr (hu (Nat.le_succ j)) (hu (Nat.le_succ (j+1))), hb]

end Milnor

/-
Order extensions by agreement on the earlier open. A countable cofinal
sequence and the telescope give an upper bound for every nonempty chain.
Local extension to the right then gives surjectivity by maximality.
With that in hand, the last parameter at which a class vanishes is
attained, and local erasure pushes it to the right endpoint.
-/
section Deform
open Filter Set
variable {X : TopCat.{0}} {F : DSh k X} {U : ℝ → Opens X} {a b : ℝ}

def ContinuousBelow (U : ℝ → Opens X) :=
  ∀ t, ∀ x ∈ U t, ∃ s < t, x ∈ U s

lemma approach {S : Set ℝ} (hn : S.Nonempty) (hb : BddAbove S) :
    ∃ u : ℕ → ℝ, Monotone u ∧ (∀ i, u i ∈ S) ∧
      (∀ t ∈ S, ∃ i, t ≤ u i) ∧ ∀ t < sSup S, ∃ i, t < u i := by
  by_cases h : sSup S ∈ S
  · exact ⟨fun _ => sSup S, monotone_const, fun _ => h, fun _ ht => ⟨0, le_csSup hb ht⟩,
      fun _ ht => ⟨0, ht⟩⟩
  obtain ⟨u, hm, ht, hu⟩ := exists_seq_tendsto_sSup hn hb
  have e (t : ℝ) (h : t < sSup S) : ∃ i, t < u i := (ht.eventually (lt_mem_nhds h)).exists
  refine ⟨u, hm, hu, ?_, e⟩
  intro t ht'
  obtain ⟨i, hi⟩ := e t ((le_csSup hb ht').lt_of_ne (fun he => h (he ▸ ht')))
  exact ⟨i, hi.le⟩

lemma open_limit (hm : Monotone U) (hc : ContinuousBelow U) {u : ℕ → ℝ} {t : ℝ}
    (ht : ∀ i, u i ≤ t) (he : ∀ r < t, ∃ j, r < u j) :
    (⨆ j, U (u j)) = U t := by
  apply le_antisymm (iSup_le fun j => hm (ht j))
  intro x hx
  obtain ⟨r, hr, hx'⟩ := hc t x hx
  obtain ⟨j, hj⟩ := he r hr
  exact (le_iSup (fun j => U (u j)) j : U (u j) ≤ _) (hm hj.le hx')

lemma milnor_at {D : ℕ → Opens X} (hm : Monotone D) {W : Opens X} (he : iSup D = W)
    (a : ∀ j, Sec F (D j)) (ha : ∀ j, restriction (hm (Nat.le_succ j)) (a (j+1)) = a j) :
    ∃ b : Sec F W, ∀ j, ∃ h : D j ≤ W, restriction h b = a j := by
  subst W
  obtain ⟨b, hb⟩ := milnor_ex hm a ha
  exact ⟨b, fun j => ⟨le_iSup D j, hb j⟩⟩

lemma milnor_zero_at {D : ℕ → Opens X} (hm : Monotone D) {W : Opens X} (he : iSup D = W)
    (i : ℤ) (hs : ∀ j, Function.Surjective
      (fun a : Sec (F⟦i-1⟧) (D (j+1)) => restriction (hm (Nat.le_succ j)) a))
    (z : Sec (F⟦i⟧) W) (hz : ∀ j, ∃ h : D j ≤ W, restriction h z = 0) : z = 0 := by
  subst W
  exact milnor_inj hm i hs z (fun j => (hz j).choose_spec)

structure Stage (U : ℝ → Opens X) (hm : Monotone U) {a : ℝ} (b : ℝ) (z : Sec F (U a)) where
  t : ℝ
  ha : a ≤ t
  hb : t ≤ b
  val : Sec F (U t)
  start : restriction (hm ha) val = z

variable {hm : Monotone U} {z : Sec F (U a)}

def Advances (p q : Stage U hm b z) : Prop :=
  ∃ h : p.t ≤ q.t, restriction (hm h) q.val = p.val

lemma Advances.trans {p q r : Stage U hm b z} (h : Advances p q) (g : Advances q r) :
    Advances p r := by
  obtain ⟨h, he⟩ := h
  obtain ⟨g, ge⟩ := g
  refine ⟨h.trans g, ?_⟩
  rw [← rr (hm h) (hm g), ge, he]

lemma chain_stage {S : Set (Stage U hm b z)} (hc : IsChain Advances S)
    {p q : Stage U hm b z} (hp : p ∈ S) (hq : q ∈ S) (h : p.t ≤ q.t) :
    restriction (hm h) q.val = p.val := by
  by_cases he : p = q
  · subst p
    exact rid _
  rcases hc hp hq he with ⟨_,he'⟩ | ⟨h',he'⟩
  · exact he'
  · rw [← he', rr, rid]

set_option maxHeartbeats 1000000 in
lemma upper_stage (hc : ContinuousBelow U) (S : Set (Stage U hm b z))
    (hS : IsChain Advances S) (hn : S.Nonempty) :
    ∃ ub, ∀ p ∈ S, Advances p ub := by
  let T := Stage.t '' S
  have hnt : T.Nonempty := hn.image _
  have hbt : b ∈ upperBounds T := by
    rintro _ ⟨p, _, rfl⟩
    exact p.hb
  have hbd : BddAbove T := ⟨b, hbt⟩
  obtain ⟨u, hu, hmem, hcof, hlt⟩ := approach hnt hbd
  choose p hp he using fun j => (show ∃ q ∈ S, q.t = u j from hmem j)
  let v (i : ℕ) := (p i).t
  have hv : v = u := funext he
  have hv' : Monotone v := hv.symm ▸ hu
  have hle (j : ℕ) : v j ≤ sSup T := le_csSup hbd (mem_image_of_mem _ (hp j))
  have hlim : (⨆ j, U (v j)) = U (sSup T) :=
    open_limit hm hc hle (by rw [hv]; exact hlt)
  obtain ⟨w, hw⟩ := milnor_at (F := F) (hm.comp hv') hlim (fun j => (p j).val)
    (fun j => chain_stage hS (hp _) (hp _) (hv' (Nat.le_succ j)))
  have ha : a ≤ sSup T := (p 0).ha.trans (hle 0)
  have hw' : restriction (hm ha) w = z := by
    rw [← rr (hm (p 0).ha) (hm (hle 0)), (hw 0).choose_spec, (p 0).start]
  refine ⟨⟨sSup T, ha, csSup_le hnt hbt, w, hw'⟩, ?_⟩
  intro q hq
  obtain ⟨j, hj⟩ := hcof q.t (mem_image_of_mem _ hq)
  have hj' : q.t ≤ (p j).t := hj.trans (he j).ge
  refine ⟨hj'.trans (hle j), ?_⟩
  change restriction (hm (hj'.trans (hle j))) w = q.val
  rw [← rr (hm hj') (hm (hle j)), (hw j).choose_spec, chain_stage hS hq (hp j) hj']

def Extensible (F : DSh k X) {U : ℝ → Opens X} (hm : Monotone U) (a b : ℝ) :=
  ∀ t, a ≤ t → t < b → ∀ z : Sec F (U t),
    ∃ r, ∃ h : t < r, r ≤ b ∧ ∃ w : Sec F (U r), restriction (hm h.le) w = z

lemma deform_surj (hm : Monotone U) (hc : ContinuousBelow U) (hab : a ≤ b)
    (he : Extensible F hm a b) :
    Function.Surjective (fun w : Sec F (U b) => restriction (hm hab) w) := by
  intro z
  letI : Nonempty (Stage U hm b z) := ⟨⟨a, le_rfl, hab, z, rid _⟩⟩
  obtain ⟨p, hp⟩ := exists_maximal_of_nonempty_chains_bounded
    (r := fun p q : Stage U hm b z => Advances p q) (upper_stage hc) Advances.trans
  have hb : p.t = b := by
    by_contra h
    obtain ⟨r, hr, hbr, w, hw⟩ := he _ p.ha (p.hb.lt_of_ne h) p.val
    have hs : restriction (hm (p.ha.trans hr.le)) w = z := by
      rw [← rr (hm p.ha) (hm hr.le), hw, p.start]
    exact hr.not_ge (hp ⟨r, p.ha.trans hr.le, hbr, w, hs⟩ ⟨hr.le, hw⟩).choose
  refine ⟨restriction (hm hb.ge) p.val, ?_⟩
  exact (rr _ _ _).trans p.start

def RightExact (F : DSh k X) {U : ℝ → Opens X} (hm : Monotone U) (a b : ℝ) :=
  (∀ i : ℤ, Extensible (F⟦i⟧) hm a b) ∧
  ∀ t, a ≤ t → ∀ h : t < b, ∀ i : ℤ, ∀ z : Sec (F⟦i⟧) (U b),
    restriction (hm h.le) z = 0 → ∃ r, t < r ∧ ∃ hr : r ≤ b, restriction (hm hr) z = 0

lemma extensible_sub (h : Extensible F hm a b) {l r : ℝ} (hl : a ≤ l) (hr : r ≤ b) :
    Extensible F hm l r := by
  intro t ht ht' w
  obtain ⟨s, hts, hsb, v, he⟩ := h _ (hl.trans ht) (ht'.trans_le hr) w
  exact ⟨min r s, lt_min ht' hts, min_le_left _ _,
    restriction (hm (min_le_right r s)) v, (rr _ _ _).trans he⟩

set_option maxHeartbeats 1000000 in
lemma deform_inj (hm : Monotone U) (hc : ContinuousBelow U) (hab : a ≤ b)
    (he : RightExact F hm a b) (i : ℤ) (z : Sec (F⟦i⟧) (U b))
    (hz : restriction (hm hab) z = 0) : z = 0 := by
  let S := {t : ℝ | a ≤ t ∧ ∃ h : t ≤ b, restriction (hm h) z = 0}
  have hn : S.Nonempty := ⟨a, le_rfl, hab, hz⟩
  have hb : b ∈ upperBounds S := fun _ ht => ht.2.choose
  have hbd : BddAbove S := ⟨b, hb⟩
  obtain ⟨u, hu, hmem, _, hlt⟩ := approach hn hbd
  have hle (j : ℕ) := le_csSup hbd (hmem j)
  have hlim := open_limit hm hc hle hlt
  have hsb : sSup S ≤ b := csSup_le hn hb
  have hs : restriction (hm hsb) z = 0 := by
    refine milnor_zero_at (F := F) (hm.comp hu) hlim i ?_ _ ?_
    · intro j
      exact deform_surj hm hc (hu (Nat.le_succ j))
        (extensible_sub (he.1 _) (hmem j).1 (hb (hmem (j+1))))
    · intro j
      exact ⟨hm (hle j), (rr _ _ _).trans (hmem j).2.choose_spec⟩
  have ha : a ≤ sSup S := (hmem 0).1.trans (hle 0)
  have hbs : b ≤ sSup S := by
    by_contra! ht
    obtain ⟨r, hr, hrb, hz'⟩ := he.2 _ ha ht i z hs
    exact hr.not_ge (le_csSup hbd (show r ∈ S from ⟨ha.trans hr.le, hrb, hz'⟩))
  rw [← rid z, ← rr (hm hbs) (hm hsb), hs, rz]

lemma deformation (hm : Monotone U) (hc : ContinuousBelow U) (hab : a ≤ b)
    (he : RightExact F hm a b) : Good F (hm hab) := by
  intro i
  refine ⟨?_, deform_surj hm hc hab (he.1 i)⟩
  intro z w h
  apply sub_eq_zero.mp
  exact deform_inj hm hc hab he i (z - w) ((rsub _ _ _).trans (sub_eq_zero.mpr h))

end Deform

section Sublevel
open Set
variable {F : DSh k (V n)} {f : E n → ℝ} (hf : ContDiff ℝ 1 f)

def subopen (hf : ContDiff ℝ 1 f) (r : ℝ) : Opens (V n) :=
  ⟨{x | f x < r}, isOpen_lt hf.continuous continuous_const⟩

lemma submono : Monotone (subopen hf) :=
  fun _ _ h _ hx => lt_of_lt_of_le hx h

lemma subcont : ContinuousBelow (subopen hf) := by
  intro t x hx
  obtain ⟨r, h, h'⟩ := exists_between (show f x < t from hx)
  exact ⟨r, h', h⟩

lemma near_level {r : ℝ} (hk : IsCompact {x | f x ≤ r})
    (h : ∀ x, f x = r → LocalVanishing F
      (show ContDiff ℝ 1 (fun y => f y - r) from hf.sub contDiff_const) x) :
    Near F (subopen hf r) {x | f x ≤ r} := by
  apply near_compact hk
  intro x hx
  rcases lt_or_eq_of_le (show f x ≤ r from hx) with h' | h'
  · exact near_subset (singleton_subset_iff.mpr h')
  have hv := vanishing_near (h x h')
  have he : below (show ContDiff ℝ 1 (fun y => f y - r) from hf.sub contDiff_const) =
      subopen hf r := by
    ext x
    exact (sub_neg : f x - r < 0 ↔ f x < r)
  rwa [he] at hv

lemma larger_sublevel {r b : ℝ} (h : r < b) (hb : IsCompact {x | f x ≤ b})
    {W : Opens (V n)} (hw : {x | f x ≤ r} ⊆ W) :
    ∃ s, r < s ∧ s ≤ b ∧ subopen hf s ≤ W := by
  let K := {x | f x ≤ b} \ (W : Set (E n))
  rcases K.eq_empty_or_nonempty with he | hn
  · refine ⟨b, h, le_rfl, ?_⟩
    intro x hx
    by_contra hn
    exact (show x ∉ K by rw [he]; simp) ⟨(show f x < b from hx).le, hn⟩
  obtain ⟨x, hx, hx'⟩ := (hb.diff W.isOpen).exists_isMinOn hn hf.continuous.continuousOn
  refine ⟨f x, lt_of_not_ge (fun h => hx.2 (hw h)), hx.1, ?_⟩
  intro y hy
  by_contra h
  exact (show f y < f x from hy).not_ge (hx' ⟨le_trans (show f y ≤ f x from le_of_lt hy) (show f x ≤ b from hx.1), h⟩)

lemma good_sublevel {a b : ℝ} (hab : a ≤ b) (hb : IsCompact {x | f x ≤ b})
    (h : ∀ x, a ≤ f x → f x < b → LocalVanishing F
      (show ContDiff ℝ 1 (fun y => f y - f x) from hf.sub contDiff_const) x) :
    Good F (submono hf hab) := by
  have hn (t : ℝ) (hat : a ≤ t) (htb : t < b) :
      Near F (subopen hf t) {x | f x ≤ t} := by
    refine near_level hf (hb.of_isClosed_subset (isClosed_le hf.continuous continuous_const)
      (fun _ hx => le_trans hx htb.le)) ?_
    intro x he
    subst t
    exact h x hat htb
  refine deformation (submono hf) (subcont hf) hab ⟨?_, ?_⟩
  · intro i t hat htb z
    obtain ⟨W, hw, hs, u, hu⟩ := (hn t hat htb).1 i z
    obtain ⟨s, hts, hsb, hsw⟩ := larger_sublevel hf htb hb hs
    exact ⟨s, hts, hsb, restriction hsw u, (rr _ _ _).trans hu⟩
  · intro t hat htb i z hz
    obtain ⟨W, hw, _, hs, hu⟩ := (hn t hat htb).2 i _ (submono hf htb.le)
      (fun _ hx => lt_of_le_of_lt hx htb) z hz
    obtain ⟨s, hts, hsb, hsw⟩ := larger_sublevel hf htb hb hs
    exact ⟨s, hts, hsb, (rr hsw hw z).symm.trans (by rw [hu, rz])⟩

def Witnesses (α : ι → Cov n) (c : ι → ℝ) (K : Set (E n)) (B : Opens (V n)) :=
  K.Nonempty ∧ ∀ i, (∃ y ∈ B, c i < α i y) → ∃ y ∈ K, c i < α i y

include hv in
lemma active_witness {K : Set (E n)} {B : Opens (V n)} (hw : Witnesses α c K B)
    {x : E n} (hx : x ∈ B) (i : ι) (hi : α i x = c i) : ∃ y ∈ K, c i < α i y := by
  apply hw.2 i
  obtain ⟨y, hy, _, hy'⟩ := near_chamber (R := upper α c v hv x)
    (fun j hj => le_of_lt (show c j < α j x from hj)) Set.Subset.rfl hx
  exact ⟨y, hy, hy' i hi.ge⟩

include hv in
lemma good_witnesses {a b : ℝ} (hab : a ≤ b) (hb : IsCompact {x | f x ≤ b})
    {K : Set (E n)} {B : Opens (V n)} (hw : Witnesses α c K B)
    (hs : subopen hf b ≤ B) (ht : ∀ x ∈ B, Tested α c F x)
    (hd : ∀ x, a ≤ f x → ∀ y ∈ K, fderiv ℝ f x (y - x) < 0) :
    Good F (submono hf hab) := by
  apply good_sublevel hf hab hb
  intro x ha hx
  have he : fderiv ℝ (fun y => f y - f x) x = fderiv ℝ f x := by
    exact ((hf.differentiable_one x).hasFDerivAt.sub_const (f x)).fderiv
  apply ht x (hs hx) _ _ (sub_self _)
  · rw [he]
    intro hz
    obtain ⟨y, hy⟩ := hw.1
    have h := hd x ha y hy
    rw [hz, ContinuousLinearMap.zero_apply] at h
    exact lt_irrefl _ h
  · rw [he]
    rintro ⟨i, hi, t, hpos, hte⟩
    change fderiv ℝ f x = t • α i at hte
    obtain ⟨y, hy, hy'⟩ := active_witness v hv hw (hs hx) i hi
    have h := hd x ha y hy
    rw [hte, ContinuousLinearMap.smul_apply, smul_eq_mul, map_sub,
      show α i x = c i from hi] at h
    exact (mul_pos hpos (sub_pos.mpr hy')).not_ge h.le

end Sublevel

/-
For a compact convex body K, the square of distance to K is continuously
differentiable. The nearest point inequality gives both continuity of the
projection and a remainder between zero and the squared step length.
-/
section ConvexDistance
open Set Metric InnerProductSpace Filter
open scoped RealInnerProductSpace

structure Body (n : ℕ) where
  carrier : Set (E n)
  compact : IsCompact carrier
  convex : Convex ℝ carrier
  nonempty : carrier.Nonempty

namespace Body
variable (K : Body n)

def proj (x : E n) : E n :=
  (K.compact.exists_infDist_eq_dist K.nonempty x).choose

lemma proj_mem (x : E n) : K.proj x ∈ K.carrier :=
  (K.compact.exists_infDist_eq_dist K.nonempty x).choose_spec.1

lemma proj_norm (x : E n) : infDist x K.carrier = ‖x - K.proj x‖ :=
  (K.compact.exists_infDist_eq_dist K.nonempty x).choose_spec.2.trans (dist_eq_norm _ _)

lemma proj_le (x z : E n) (hz : z ∈ K.carrier) : ⟪x - K.proj x, z - K.proj x⟫_ℝ ≤ 0 := by
  apply (norm_eq_iInf_iff_real_inner_le_zero K.convex (K.proj_mem x)).mp _ z hz
  rw [← K.proj_norm, infDist_eq_iInf]
  simp only [dist_eq_norm]

lemma proj_cont : Continuous K.proj := by
  suffices LipschitzWith 1 K.proj from this.continuous
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  let d := K.proj x - K.proj y
  have hx := K.proj_le x _ (K.proj_mem y)
  have hy := K.proj_le y _ (K.proj_mem x)
  rw [← neg_sub (K.proj x) (K.proj y), inner_neg_right] at hx
  have hh : ‖d‖ ^ 2 ≤ ⟪x - y, d⟫_ℝ := by
    rw [show x - y = (x - K.proj x) - (y - K.proj y) + d by unfold d; abel,
      inner_add_left, inner_sub_left, real_inner_self_eq_norm_sq]
    unfold d
    linarith
  have hb := hh.trans (real_inner_le_norm _ _)
  change ‖d‖ ≤ ‖x - y‖
  nlinarith [norm_nonneg d, norm_nonneg (x-y)]

def sqdist (x : E n) := (infDist x K.carrier) ^ 2

def slope (x : E n) : Cov n := (2 : ℝ) • innerSL ℝ (x - K.proj x)

lemma slope_apply (x y : E n) : K.slope x y = 2 * ⟪x - K.proj x, y⟫_ℝ := by
  rw [slope, ContinuousLinearMap.smul_apply, smul_eq_mul, innerSL_apply_apply]

lemma sqerror (x y : E n) :
    0 ≤ K.sqdist y - K.sqdist x - K.slope x (y-x) ∧
    K.sqdist y - K.sqdist x - K.slope x (y-x) ≤ ‖y-x‖ ^ 2 := by
  rw [slope_apply]
  unfold sqdist
  rw [K.proj_norm x]
  constructor
  · rw [K.proj_norm y]
    have h := sq_nonneg ‖(x - K.proj x) - (y - K.proj y)‖
    rw [norm_sub_sq_real] at h
    have he : ⟪x - K.proj x, y - K.proj y⟫_ℝ =
        ‖x - K.proj x‖ ^ 2 + ⟪x - K.proj x, y-x⟫_ℝ -
          ⟪x - K.proj x, K.proj y - K.proj x⟫_ℝ := by
      rw [show y - K.proj y = (x - K.proj x) + (y-x) - (K.proj y - K.proj x) by abel,
        inner_sub_right, inner_add_right, real_inner_self_eq_norm_sq]
    linarith [K.proj_le x _ (K.proj_mem y)]
  · have h : infDist y K.carrier ≤ dist y (K.proj x) := infDist_le_dist_of_mem (K.proj_mem x)
    have he := pow_le_pow_left₀ infDist_nonneg h 2
    rw [dist_eq_norm, show y - K.proj x = (x - K.proj x) + (y-x) by abel,
      norm_add_sq_real] at he
    linarith

lemma deriv (x : E n) : HasFDerivAt K.sqdist (K.slope x) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [Metric.ball_mem_nhds (0 : E n) hε] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  have he := K.sqerror x (x+h)
  rw [add_sub_cancel_left] at he
  rw [Real.norm_eq_abs, abs_of_nonneg he.1]
  exact he.2.trans (by rw [sq]; exact mul_le_mul_of_nonneg_right hh.le (norm_nonneg _))

lemma smooth : ContDiff ℝ 1 K.sqdist := by
  refine contDiff_one_iff_fderiv.mpr ⟨fun x => (K.deriv x).differentiableAt, ?_⟩
  rw [show fderiv ℝ K.sqdist = K.slope from funext fun x => (K.deriv x).fderiv]
  exact (continuous_const (y := (2 : ℝ))).smul ((innerSL ℝ (E := E n)).continuous.comp
    (continuous_id.sub K.proj_cont))

lemma slope_bound (x y : E n) (hy : y ∈ K.carrier) :
    K.slope x (y - x) ≤ -2 * K.sqdist x := by
  rw [slope_apply, sqdist, proj_norm, show y-x = (y-K.proj x) - (x-K.proj x) by abel,
    inner_sub_right, real_inner_self_eq_norm_sq]
  linarith [K.proj_le x y hy]

lemma compact_below {g : E n → ℝ} (hg : Continuous g)
    (h : ∀ x, K.sqdist x ≤ g x) (b : ℝ) : IsCompact {x | g x ≤ b} := by
  obtain ⟨y, hy⟩ := K.nonempty
  refine (isCompact_closedBall y (b + 1 + diam K.carrier)).of_isClosed_subset
    (isClosed_le hg continuous_const) ?_
  intro x hx
  have he : (infDist x K.carrier)^2 ≤ b := le_trans (h x) hx
  exact (dist_le_infDist_add_diam K.compact.isBounded hy).trans
    (add_le_add_left (by nlinarith [sq_nonneg (infDist x K.carrier - 1)] :
      infDist x K.carrier ≤ b+1) _)

lemma sqzero {x : E n} (hx : x ∈ K.carrier) : K.sqdist x = 0 := by
  rw [sqdist, infDist_zero_of_mem hx, zero_pow (by decide : 2 ≠ 0)]

lemma sqsmall {B : Opens (V n)} (h : K.carrier ⊆ B) :
    ∃ a : ℝ, 0 < a ∧ {x | K.sqdist x ≤ a} ⊆ B := by
  obtain ⟨δ, hδ, hs⟩ := K.compact.exists_thickening_subset_open B.isOpen h
  refine ⟨(δ/2)^2, by positivity, ?_⟩
  intro x hx
  apply hs
  apply (mem_thickening_iff).mpr
  obtain ⟨y, hy, he⟩ := K.compact.exists_infDist_eq_dist K.nonempty x
  refine ⟨y, hy, ?_⟩
  rw [← he]
  change infDist x K.carrier ^ 2 ≤ (δ/2)^2 at hx
  nlinarith

end Body
end ConvexDistance

section Exhaust
open Set Topology

def Inside (W B : Opens (V n)) : Prop :=
  IsCompact (closure (W : Set (E n))) ∧ closure (W : Set (E n)) ⊆ B

lemma exhaust_by (B : Opens (V n)) (P : Opens (V n) → Prop)
    (h : ∀ K : Set (E n), IsCompact K → K ⊆ B →
      ∃ W : Opens (V n), K ⊆ W ∧ Inside W B ∧ P W) :
    ∃ U : ℕ → Opens (V n), Monotone U ∧ iSup U = B ∧ (∀ i, P (U i)) ∧
    (∀ i, Inside (U i) (U (i+1))) := by
  letI : LocallyCompactSpace ↥B := B.isOpen.locallyCompactSpace
  let C := CompactExhaustion.choice ↥B
  let H (i : ℕ) := Subtype.val '' C i
  have hc (i : ℕ) : IsCompact (H i) := (C.isCompact i).image continuous_subtype_val
  have hs (i : ℕ) : H i ⊆ B := by rintro _ ⟨x, _, rfl⟩; exact x.property
  let T := {W : Opens (V n) // Inside W B ∧ P W}
  have step (i : ℕ) (W : T) : ∃ W' : T, H i ⊆ W'.val ∧ Inside W.val W'.val := by
    obtain ⟨D, hd, hd', hp⟩ := h (H i ∪ closure (W.val : Set (E n)))
      ((hc i).union W.property.1.1) (union_subset (hs i) W.property.1.2)
    exact ⟨⟨D, hd', hp⟩, subset_union_left.trans hd,
      W.property.1.1, subset_union_right.trans hd⟩
  obtain ⟨D, hd, hd', hp⟩ := h (H 0) (hc 0) (hs 0)
  let W : ℕ → T := Nat.rec (motive := fun _ => T) ⟨D, hd', hp⟩
    (fun i w => (step (i+1) w).choose)
  let U (i : ℕ) := (W i).val
  have he (i : ℕ) : Inside (U i) (U (i+1)) := (step (i+1) (W i)).choose_spec.2
  refine ⟨U, monotone_nat_of_le_succ (fun i => subset_closure.trans (he i).2),
    ?_, fun i => (W i).property.2, he⟩
  refine le_antisymm (iSup_le fun i => ?_) ?_
  · exact subset_closure.trans (W i).property.1.2
  intro x hx
  obtain ⟨i, hi⟩ := C.exists_mem ⟨x, hx⟩
  have hm : x ∈ H i := ⟨⟨x, hx⟩, hi, rfl⟩
  apply (le_iSup U i : U i ≤ _)
  cases i with
  | zero => exact hd hm
  | succ i => exact (step (i+1) (W i)).choose_spec.1 hm

lemma compact_body {B : Opens (V n)} (hb : Convex ℝ (B : Set (E n)))
    {H : Set (E n)} (hc : IsCompact H) (hn : H.Nonempty) (hs : H ⊆ B) :
    ∃ L : Body n, H ⊆ L.carrier ∧ L.carrier ⊆ B := by
  let T := {s : Set (E n) | s.Finite ∧ s ⊆ B}
  have h : H ⊆ ⋃ s ∈ T, interior (convexHull ℝ s) := by
    intro x hx
    obtain ⟨u, hu, hu'⟩ := (convex_singleton x).exists_subset_interior_convexHull_finset_of_isCompact
      isCompact_singleton (B.isOpen.mem_nhdsSet.mpr (singleton_subset_iff.mpr (hs hx)))
    exact mem_iUnion₂.mpr ⟨u, ⟨u.finite_toSet, (subset_convexHull ℝ _).trans hu'⟩,
      hu (mem_singleton x)⟩
  obtain ⟨t, ht, hfin, hcov⟩ := hc.elim_finite_subcover_image
    (c := fun s => interior (convexHull ℝ s)) (fun _ _ => isOpen_interior) h
  let S := ⋃₀ t
  have hS : S.Finite := hfin.sUnion fun _ h => (ht h).1
  have he : H ⊆ convexHull ℝ S := by
    intro x hx
    obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.mp (hcov hx)
    exact convexHull_mono (subset_sUnion_of_mem hs) (interior_subset hxs)
  exact ⟨⟨_, hS.isCompact_convexHull ℝ, convex_convexHull _ _, hn.mono he⟩, he,
    convexHull_min (sUnion_subset fun _ h => (ht h).2) hb⟩

lemma exhaust_open (B : Opens (V n)) :
    ∃ U : ℕ → Opens (V n), Monotone U ∧ iSup U = B ∧
    (∀ i, Inside (U i) (U (i+1))) := by
  obtain ⟨U, hu, he, _, hs⟩ := exhaust_by B (fun _ => True) (by
    intro K hK hKB
    obtain ⟨r, hr, h⟩ := hK.exists_cthickening_subset_open B.isOpen hKB
    let W : Opens (V n) := ⟨Metric.thickening r K, Metric.isOpen_thickening⟩
    have hW : closure (W : Set (E n)) ⊆ Metric.cthickening r K :=
      Metric.closure_thickening_subset_cthickening _ _
    exact ⟨W, Metric.self_subset_thickening hr K,
      ⟨(Metric.isCompact_iff_isClosed_bounded.mpr
        ⟨isClosed_closure, hK.isBounded.cthickening.subset hW⟩), hW.trans h⟩, trivial⟩)
  exact ⟨U, hu, he, hs⟩

end Exhaust

/-
The compact body K contains a witness on each required positive side.
The function used for enlargement is squared distance to K plus a large
multiple of squared distance to a second body L. The second summand
vanishes throughout the initial sublevel and keeps the final sublevel
inside the prescribed open. At every intermediate boundary point the
derivative is strictly negative toward each witness. This excludes zero
and every allowed positive conormal, so the pointwise tests apply.
-/
section Propagate
open Set
variable {F : DSh k (V n)} {A B : Opens (V n)}

def penalize (K L : Body n) (r : ℝ) (x : E n) := K.sqdist x + r * L.sqdist x

lemma penalty_smooth (K L : Body n) (r : ℝ) : ContDiff ℝ 1 (penalize K L r) :=
  K.smooth.add (contDiff_const.mul L.smooth)

lemma penalty_bound (K L : Body n) (r : ℝ) (hr : 0 ≤ r) (x : E n) :
    K.sqdist x ≤ penalize K L r x := le_add_of_nonneg_right (mul_nonneg hr (sq_nonneg _))

lemma penalty_slope (K L : Body n) (r : ℝ) (hr : 0 ≤ r) (x y : E n)
    (hy : y ∈ K.carrier) (hy' : y ∈ L.carrier) :
    fderiv ℝ (penalize K L r) x (y-x) ≤ -2 * penalize K L r x := by
  have hf : HasFDerivAt (penalize K L r) (K.slope x + r • L.slope x) x :=
    (K.deriv x).add ((L.deriv x).const_smul r)
  rw [hf.fderiv, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    penalize]
  linarith [K.slope_bound x y hy, mul_le_mul_of_nonneg_left (L.slope_bound x y hy') hr]

include hv in
set_option maxHeartbeats 1000000 in
lemma enlarge (K : Body n) (hw : Witnesses α c K.carrier B)
    (hb : Convex ℝ (B : Set (E n))) (ht : ∀ x ∈ B, Tested α c F x)
    {a : ℝ} (ha : 0 < a) (hA : {x | K.sqdist x ≤ a} ⊆ B)
    (H : Set (E n)) (hc : IsCompact H) (hs : H ⊆ B) :
    ∃ W : Opens (V n), H ⊆ W ∧ Inside W B ∧
      ∃ h : subopen K.smooth a ≤ W, Good F h := by
  let C := {x | K.sqdist x ≤ a}
  have hC := K.compact_below K.smooth.continuous (fun _ => le_rfl) a
  have hk : K.carrier ⊆ C := fun x hx => (K.sqzero hx).le.trans ha.le
  obtain ⟨L, hL, hLB⟩ := compact_body hb (hC.union hc)
    ((K.nonempty.mono hk).mono subset_union_left) (union_subset hA hs)
  have hCL : C ⊆ L.carrier := subset_union_left.trans hL
  obtain ⟨d, hd, hd'⟩ := L.sqsmall hLB
  obtain ⟨t, ht'⟩ := (L.compact.image K.smooth.continuous).bddAbove
  let b := max a t + 1
  have hab : a ≤ b := le_trans (le_max_left _ _) (le_add_of_nonneg_right zero_le_one)
  have hb' : 0 < b := ha.trans_le hab
  let r := b / d
  have hr : 0 < r := div_pos hb' hd
  let g := penalize K L r
  let hg := penalty_smooth K L r
  have hcg : IsCompact {x | g x ≤ b} := K.compact_below hg.continuous
    (penalty_bound K L r hr.le) b
  have hsg : {x | g x ≤ b} ⊆ B := by
    intro x hx
    apply hd'
    apply le_of_mul_le_mul_left _ hr
    rw [show r * d = b from div_mul_cancel₀ b hd.ne']
    exact le_trans (le_add_of_nonneg_left (sq_nonneg _)) hx
  let W := subopen hg b
  have hw' : closure (W : Set (E n)) ⊆ {x | g x ≤ b} :=
    closure_minimal (fun _ hx => (show g _ < b from hx).le) (isClosed_le hg.continuous continuous_const)
  have he : subopen hg a = subopen K.smooth a := by
    apply le_antisymm
    · exact fun x hx => lt_of_le_of_lt (penalty_bound K L r hr.le x) hx
    · intro x hx
      change K.sqdist x < a at hx
      change K.sqdist x + r * L.sqdist x < a
      rwa [L.sqzero (hCL hx.le), mul_zero, add_zero]
  have hW : W ≤ B := fun x hx => hsg (show g x ≤ b from le_of_lt hx)
  have hgood := good_witnesses v hv hg hab hcg hw hW ht (by
    intro x hx y hy
    exact (penalty_slope K L r hr.le x y hy (hCL (hk hy))).trans_lt
      (mul_neg_of_neg_of_pos (by norm_num) (ha.trans_le hx)))
  refine ⟨W, ?_, ⟨hcg.of_isClosed_subset isClosed_closure hw', hw'.trans hsg⟩,
    he.ge.trans (submono hg hab), hgood.replace he rfl⟩
  intro x hx
  have hy : x ∈ L.carrier := hL (Or.inr hx)
  change K.sqdist x + r * L.sqdist x < b
  rw [L.sqzero hy, mul_zero, add_zero]
  exact lt_of_le_of_lt (le_trans (ht' (mem_image_of_mem _ hy)) (le_max_right _ _))
    (lt_add_one _)

include hv in
lemma propagate_body (K : Body n) (hw : Witnesses α c K.carrier B)
    (hb : Convex ℝ (B : Set (E n))) (ht : ∀ x ∈ B, Tested α c F x)
    {a : ℝ} (ha : 0 < a) (hA : {x | K.sqdist x ≤ a} ⊆ B) :
    ∃ h : subopen K.smooth a ≤ B, Good F h := by
  let D := subopen K.smooth a
  obtain ⟨U, hu, he, hp, _⟩ := exhaust_by B (fun W => ∃ h : D ≤ W, Good F h)
    (enlarge v hv K hw hb ht ha hA)
  choose h hh using hp
  have hmono : Monotone (fun _ : ℕ => D) := monotone_const
  exact ⟨fun x hx => hA (show K.sqdist x ≤ a from le_of_lt hx),
    (Good.mono_union hmono hu h hh).replace iSup_const he⟩

lemma finite_witnesses (ha : Convex ℝ (A : Set (E n)))
    (hh : Witnesses α c (A : Set (E n)) B) :
    ∃ K : Body n, K.carrier ⊆ A ∧ Witnesses α c K.carrier B := by
  obtain ⟨x, hx⟩ := hh.1
  let I := {i : ι // ∃ y ∈ B, c i < α i y}
  choose f hf hf' using fun i : I => hh.2 i.1 i.2
  let S := insert x (Set.range f)
  have hS : S.Finite := (Set.finite_range f).insert x
  have hA : S ⊆ A := insert_subset hx (range_subset_iff.mpr hf)
  have he : (convexHull ℝ S).Nonempty := ⟨x, subset_convexHull _ _ (mem_insert _ _)⟩
  refine ⟨⟨_, hS.isCompact_convexHull ℝ, convex_convexHull _ _, he⟩,
    convexHull_min hA ha, he, ?_⟩
  intro i hi
  let j : I := ⟨i, hi⟩
  exact ⟨f j, subset_convexHull ℝ S (Or.inr (mem_range_self j)), hf' j⟩

include hv in
lemma propagation (F : DSh k (V n)) : Propagation α c F := by
  intro A B h ha hb hn hh ht
  obtain ⟨K, hk, hw⟩ := finite_witnesses ha (show Witnesses α c (A : Set (E n)) B from ⟨hn, hh⟩)
  obtain ⟨a, ha', hs⟩ := K.sqsmall hk
  obtain ⟨u, hu⟩ := propagate_body v hv K
    (show Witnesses α c K.carrier A from
      ⟨hw.1, fun i ⟨x, hx, hx'⟩ => hw.2 i ⟨x, h hx, hx'⟩⟩)
    ha (fun _ hx => ht _ (h hx)) ha' hs
  obtain ⟨_, hg⟩ := propagate_body v hv K hw hb ht ha' (hs.trans h)
  exact Good.of_left hu hg

include hv in
lemma support_criterion (F : DSh k (V n)) :
    Allowed α c F ↔ Regular α c F ∧ CrossOnSpace α c F :=
  microlocal_criterion v hv (propagation v hv F)

end Propagate

section Erasure
open Category Preadditive Set
variable {X : TopCat.{0}} {F : DSh k X} {U V : Opens X} {K L : Set X}

def Gone (a : Sec F U) (K : Set X) :=
  ∃ (W : Opens X) (h : W ≤ U), K ⊆ W ∧ restriction h a = 0

lemma Gone.subset {a : Sec F U} (h : Gone a K) (hl : L ⊆ K) : Gone a L := by
  obtain ⟨W, hw, hs, he⟩ := h
  exact ⟨W, hw, hl.trans hs, he⟩

lemma section_empty (a : Sec F ⊥) : a = 0 := by
  let G := (freeSheaf k X).obj ⊥
  have h : 𝟙 G = 0 := by
    apply (freeSections _ _).injective
    have he : 𝟙 (G.obj.obj (op ⊥)) = 0 := (TopCat.Sheaf.isTerminalOfEmpty G).hom_ext _ _
    have hz (s : G.obj.obj (op ⊥)) : s = 0 := by
      exact ConcreteCategory.congr_hom he s
    exact (hz _).trans (hz _).symm
  have he : 𝟙 (basisD k (⊥ : Opens X)) = 0 := by
    exact ((S₀ X k).map_id G).symm.trans ((congrArg (S₀ X k).map h).trans ((S₀ X k).map_zero _ _))
  rw [← id_comp a, he, zero_comp]

lemma gone_empty (a : Sec F U) : Gone a ∅ :=
  ⟨⊥, bot_le, empty_subset _, section_empty _⟩

lemma stalk_zero {x : X} (hx : x ∈ U) (a : Sec F U) :
    Gone a {x} ↔ stalkClass F hx a = stalkClass F hx 0 := by
  constructor
  · rintro ⟨W, hw, hs, he⟩
    have h := hs (mem_singleton x)
    rw [← stalkClass_res h hw, ← stalkClass_res h hw (0 : Sec F U)]
    exact congrArg (stalkClass F h) (he.trans (rz _).symm)
  · intro h
    obtain ⟨W, hw, hs, he⟩ := stalkClass_eq hx a _ h
    exact ⟨W, hw, singleton_subset_iff.mpr hs, he.trans (rz _)⟩

lemma agree_germ {x : X} (hx : x ∈ U) (hy : x ∈ V) (a : Sec F U) (b : Sec F V)
    (he : stalkClass F hx a = stalkClass F hy b) :
    Gone (restriction (inf_le_left : U ⊓ V ≤ U) a - restriction inf_le_right b) {x} := by
  have h : x ∈ U ⊓ V := ⟨hx, hy⟩
  obtain ⟨W, hw, hs, hh⟩ := stalkClass_eq h
    (restriction (inf_le_left : U ⊓ V ≤ U) a) (restriction inf_le_right b) (by
      unfold restriction
      rw [stalkClass_res, stalkClass_res, he])
  refine ⟨W, hw, singleton_subset_iff.mpr hs, ?_⟩
  rw [rsub, sub_eq_zero]
  exact hh

lemma gone_open (a : Sec F U) (M : Set X) (h : Gone a M) :
    ∃ A : Set X, IsOpen A ∧ M ⊆ A ∧ ∀ B ⊆ A, Gone a B := by
  obtain ⟨W, hw, hs, he⟩ := h
  exact ⟨W, W.isOpen, hs, fun B hb => ⟨W, hw, hb, he⟩⟩

set_option maxHeartbeats 1200000 in
lemma Gone.combine [NormalSpace X] {i : ℤ} {a : Sec (F⟦i⟧) U}
    (hk : IsClosed K) (hl : IsClosed L) (ha : Gone a K) (hb : Gone a L)
    (he : ∀ (W : Opens X), K ∩ L ⊆ W → ∀ t : Sec (F⟦i-1⟧) W,
      ∃ P : Opens X, K ⊆ P ∧ ∃ d : Sec (F⟦i-1⟧) P,
        Gone (restriction (inf_le_left : W ⊓ P ≤ W) t - restriction inf_le_right d) (K ∩ L)) :
    Gone a (K ∪ L) := by
  obtain ⟨A, hA, hkA, hA'⟩ := ha
  obtain ⟨B, hB, hlB, hB'⟩ := hb
  let b := restriction (sup_le hA hB) a
  have h1 : restriction (le_sup_left : A ≤ A ⊔ B) b = 0 := (rr _ _ _).trans hA'
  have h2 : restriction (le_sup_right : B ≤ A ⊔ B) b = 0 := (rr _ _ _).trans hB'
  obtain ⟨t, ht⟩ := mv_kill (F := F) (i := i) b h1 h2
  obtain ⟨P, hkP, d, W, hw, hi, hz⟩ := he (A ⊓ B) (fun _ h => ⟨hkA h.1, hlB h.2⟩) t
  obtain ⟨C, D, hC, hD, _, _, hkC, hlD, hsub⟩ :=
    shrink_pair hk hl (bot_le : ⊥ ≤ A ⊓ P) (bot_le : ⊥ ≤ B)
      (fun _ h => ⟨hkA h, hkP h⟩) hlB bot_le hi
  have heq : restriction (inf_le_left : C ⊓ D ≤ C) (restriction (hC.trans inf_le_right) d) =
      restriction (inf_le_inf (hC.trans inf_le_left) hD) t := by
    have heq := congrArg (restriction hsub) hz
    rw [rr, rsub, rr, rr, rz, sub_eq_zero] at heq
    rw [rr]
    exact heq.symm
  have hzero := ht (hC.trans inf_le_left) hD _ heq
  unfold b at hzero
  rw [rr] at hzero
  exact ⟨C ⊔ D, sup_le ((hC.trans inf_le_left).trans hA) (hD.trans hB),
    union_subset (fun _ h => Or.inl (hkC h)) (fun _ h => Or.inr (hlD h)), hzero⟩

end Erasure

section Liftable
open Category
variable {X Y : TopCat.{0}}

lemma stalk_lift (f : X ⟶ Y) {U : Opens Y} (A : DSh k Y)
    (x : X) (hx : f x ∈ U)
    (ha : Function.Bijective (stalkClass A hx)) :
    Function.Bijective (fun z : Sec A U =>
      stalkClass ((inverseD k f).obj A) (U := (Opens.map f).obj U) (x := x) hx
        ((normBasis k f U).hom ≫ (inverseD k f).map z)) := by
  let e := (derivedH (inverseSh k f) 0).app A
  let t := stalkPull f ((H₀ Y k).obj A) x
  have ht : Function.Bijective (fun s => t s) :=
    (ConcreteCategory.isIso_iff_bijective t).mp (stalkPull_iso f _ _)
  refine bijective_square ha (stalk_iso_bijective x e) ht ?_
  intro z
  change (TopCat.Presheaf.stalkFunctor _ x).map e.hom.hom
    (sectionGerm _ (U := (Opens.map f).obj U) (x := x) hx
      (edge _ _ ((normBasis k f U).hom ≫ (inverseD k f).map z))) = _
  erw [← sectionGerm_comp, edge_base_change]
  exact base_germ f (edge A U z) x hx

lemma stalk_lift_iso (f : X ⟶ Y) {U : Opens Y} (A : DSh k Y)
    (x : X) (hx : f x ∈ U) (ha : Function.Bijective (stalkClass A hx))
    {F : DSh k X} (e : (inverseD k f).obj A ≅ F) :
    Function.Bijective (fun z : Sec A U =>
      stalkClass F (U := (Opens.map f).obj U) (x := x) hx
        (((normBasis k f U).hom ≫ (inverseD k f).map z) ≫ e.hom)) := by
  have h (z : Sec A U) := stalkClass_comp (A := (inverseD k f).obj A)
    (U := (Opens.map f).obj U) (x := x) hx ((normBasis k f U).hom ≫ (inverseD k f).map z) e.hom
  simp_rw [h]
  exact (stalk_iso_bijective x ((H₀ X k).mapIso e)).comp (stalk_lift f A x hx ha)

def Generated (α : ι → Cov n) (c : ι → ℝ) (v : E n) (hv : ∀ i, 0 < α i v)
    (F : DSh k (V n)) : Prop :=
  ∀ (i : ℤ) (U : Opens (V n)) (x : E n), x ∈ U → ∀ a : Sec (F⟦i⟧) U,
    ∃ t : Sec (F⟦i⟧) (tube (upper α c v hv x)),
      Gone (X := V n) (restriction (inf_le_left : U ⊓ tube (upper α c v hv x) ≤ U) a -
        restriction inf_le_right t) {x} ∧
      ∀ y, upper α c v hv y = upper α c v hv x → Gone t {y} → t = 0

set_option maxHeartbeats 1000000 in
lemma generated_pull (M : DSh k (P α c)) :
    Generated α c v hv ((pull k α c v hv).obj M) := by
  intro i U x hx a
  let f := regionMap α c v hv
  let A := M⟦i⟧
  let F := ((pull k α c v hv).obj M)⟦i⟧
  let R := upper α c v hv x
  let W := (Opens.map f).obj (down R)
  have he : W = tube R := preimage_down v hv R
  suffices ∃ t : Sec F W, Gone (X := V n) (restriction (inf_le_left : U ⊓ W ≤ U) a -
      restriction inf_le_right t) {x} ∧
      ∀ y, upper α c v hv y = R → Gone t {y} → t = 0 by
    rwa [he] at this
  let e : (inverseD k f).obj A ≅ F := ((inverseD k f).commShiftIso i).app M
  let g (z : Sec A (down R)) : Sec F W :=
    ((normBasis k f (down R)).hom ≫ (inverseD k f).map z) ≫ e.hom
  have h (y : E n) (hy : upper α c v hv y = R) :
      ∃ hw : y ∈ W, Function.Bijective (fun z => stalkClass F hw (g z)) := by
    have H : f y = Topology.WithLowerSet.toLowerSet R :=
      congrArg Topology.WithLowerSet.toLowerSet hy
    have hm : f y ∈ down R := by rw [H]; exact le_refl R
    refine ⟨hm, stalk_lift_iso f A y hm ?_ e⟩
    apply at_minimal
    intro D hd q hq
    rw [H] at hd
    exact D.isOpen hq hd
  obtain ⟨hw, hg⟩ := h x rfl
  obtain ⟨z, hz⟩ := hg.surjective (stalkClass F hx a)
  refine ⟨g z, agree_germ hx hw a _ hz.symm, ?_⟩
  intro y hy ht
  obtain ⟨hw', hg'⟩ := h y hy
  have h0 : g 0 = 0 := by
    unfold g
    erw [Functor.map_zero, comp_zero, zero_comp]
  have hzz : z = 0 := hg'.injective
    (((stalk_zero hw' _).mp ht).trans (congrArg (stalkClass F hw') h0.symm))
  rw [hzz, h0]

end Liftable

/-
On a radial segment from p in the top chamber, upper can only decrease
as the radius increases. At each point it agrees with the value just
before it. If a class vanished near p and had a nonzero germ, a closest
such germ on a compact radial set would contradict the existence of
a distinguished lift to the tube of its region.
-/
section Radial
open Set Filter
variable {F : DSh k (V n)} {U : Opens (V n)} {p : E n} {R : Region α c}

def TopPoint (R : Region α c) (p : E n) := p ∈ tube R ∧ ∀ i ∈ R.val, c i < α i p

include hv in
lemma upper_top (hp : TopPoint R p) : upper α c v hv p = R :=
  le_antisymm ((mem_tube_iff v hv _ _).mp hp.1) (fun i hi => (hp.2 i hi).le)

include hv in
lemma radial_le (hp : TopPoint R p) {x y : E n} (hx : x ∈ tube R)
    {s t : ℝ} {d : E n} (hx' : x - p = s • d) (hy' : y - p = t • d)
    (ht0 : 0 ≤ t) (ht : t ≤ s) :
    upper α c v hv x ≤ upper α c v hv y := by
  intro i hi
  have h := hp.2 i (((mem_tube_iff v hv _ _).mp hx) hi)
  change c i ≤ α i x at hi
  change c i ≤ α i y
  have e := congrArg (α i) hx'
  have e' := congrArg (α i) hy'
  rw [map_sub, map_smul, smul_eq_mul] at e e'
  by_cases hz : α i d ≤ 0
  · linarith [mul_le_mul_of_nonpos_right ht hz]
  · linarith [mul_nonneg ht0 (not_le.mp hz).le]

lemma zero_transfer {F : DSh k (V n)} {U W : Opens (V n)} {a : Sec F U} {b : Sec F W}
    {D : Opens (V n)} {h : D ≤ U ⊓ W}
    (he : restriction h (restriction (inf_le_left : U ⊓ W ≤ U) a -
      restriction inf_le_right b) = 0) {x : E n} (hx : x ∈ D) (ha : Gone a {x}) :
    Gone b {x} := by
  obtain ⟨V, hv, hxv, hv'⟩ := ha
  rw [rsub, rr, rr, sub_eq_zero] at he
  refine ⟨D ⊓ V, inf_le_left.trans (h.trans inf_le_right),
    singleton_subset_iff.mpr ⟨hx, hxv (mem_singleton x)⟩, ?_⟩
  rw [← rr (inf_le_left : D ⊓ V ≤ D) (h.trans inf_le_right), ← he, rr,
    ← rr (inf_le_right : D ⊓ V ≤ V) hv, hv', rz]

variable {v hv}

lemma Generated.points (hg : Generated α c v hv F) (hp : TopPoint R p) {K : Set (E n)}
    (hcompact : IsCompact K) (hstar : ∀ x ∈ K, ∀ r : ℝ, 0 < r → r < 1 →
      (1-r) • x + r • p ∈ K) (hk : K ⊆ U) (hu : U ≤ tube R)
    {i : ℤ} {a : Sec (F⟦i⟧) U} (ha : Gone a {p}) :
    ∀ x ∈ K, Gone a {x} := by
  let O := {x : E n | Gone a {x}}
  have ho : IsOpen O := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨W, hw, hx, he⟩
    exact Filter.mem_of_superset (W.isOpen.mem_nhds (hx (mem_singleton x)))
      (fun y hy => show Gone a {y} from ⟨W, hw, singleton_subset_iff.mpr hy, he⟩)
  intro y hy
  by_contra hn
  obtain ⟨x, hx, hmin⟩ := (hcompact.diff ho).exists_isMinOn
    (show (K \ O).Nonempty from ⟨y, hy, hn⟩)
    (show Continuous (fun x => ‖x - p‖) by fun_prop).continuousOn
  have hne : x ≠ p := fun h => hx.2 (h.symm ▸ ha)
  obtain ⟨b, ⟨D, hd, hxd, he⟩, hb⟩ := hg i U x (hk hx.1) a
  have h0 : x ∈ D := hxd (mem_singleton x)
  let z (r : ℝ) := (1-r) • x + r • p
  have hc : Continuous z := by unfold z; fun_prop
  have hpos : ∀ᶠ r : ℝ in nhdsWithin 0 (Ioi 0), z r ∈ D :=
    nhdsWithin_le_nhds (hc.continuousAt (D.isOpen.mem_nhds (by simpa [z] using h0)))
  have hlt : ∀ᶠ r : ℝ in nhdsWithin 0 (Ioi 0), r < 1 :=
    nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)
  have hself : ∀ᶠ r : ℝ in nhdsWithin 0 (Ioi 0), 0 < r := self_mem_nhdsWithin
  obtain ⟨r, hr, hzr, hr'⟩ := (hself.and (hpos.and hlt)).exists
  have hr0 : 0 < r := hr
  have hzK : z r ∈ K := hstar x hx.1 r hr0 hr'
  have hzr' : z r - p = (1-r) • (x-p) := by
    unfold z
    rw [smul_sub, sub_smul, sub_smul, one_smul, one_smul]
    abel
  have hzO : Gone a {z r} := by
    by_contra h
    have h' : ‖x-p‖ ≤ ‖z r-p‖ := hmin (show z r ∈ K \ O from ⟨hzK, h⟩)
    rw [hzr', norm_smul, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hr')] at h'
    nlinarith [norm_pos_iff.mpr (sub_ne_zero.mpr hne)]
  have hu' : upper α c v hv (z r) = upper α c v hv x :=
    le_antisymm ((mem_tube_iff v hv _ _).mp (hd hzr).2)
      (radial_le v hv hp (hu (hk hx.1)) (one_smul ℝ (x-p)).symm hzr'
        (sub_nonneg.mpr hr'.le) (sub_le_self _ hr0.le))
  have hb' := hb (z r) hu' (zero_transfer he hzr hzO)
  rw [hb', rz, sub_zero, rr] at he
  exact hx.2 (show Gone a {x} from ⟨D, _, hxd, he⟩)

end Radial

/-
On one ray, two consecutive pieces meet in at most one point. A germ
there lifts over the whole later piece. To combine different rays, slice
the set of directions. The sector of an intersection is the intersection
of the sectors, with the common vertex retained even for the empty set
of directions. An overlap class is compared with its lift at the vertex.
-/
section Angles
open Set Filter
variable {F : DSh k (V n)} {U : Opens (V n)} {p : E n} {R : Region α c}
  {K A B : Set (E n)}

def direction (p x : E n) := ‖x-p‖⁻¹ • (x-p)
def sectors (p : E n) (K A : Set (E n)) := {x ∈ K | x = p ∨ direction p x ∈ A}

lemma direction_cont {x : E n} (h : x ≠ p) : ContinuousAt (direction p) x := by
  have he : ‖x-p‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
  exact ((continuousAt_id.sub continuousAt_const).norm.inv₀ he).smul
    (continuousAt_id.sub continuousAt_const)

lemma sector_compact (p : E n) (hk : IsCompact K) (ha : IsCompact A) :
    IsCompact (sectors p K A) := by
  apply hk.inter_right
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have h : x ≠ p := fun he => hx (Or.inl he)
  have h' : direction p x ∉ A := fun ha' => hx (Or.inr ha')
  filter_upwards [isClosed_singleton.isOpen_compl.mem_nhds (show x ∈ ({p} : Set (E n))ᶜ from h),
    direction_cont h (ha.isClosed.isOpen_compl.mem_nhds h')] with y hy hy'
  exact fun hh => hy' (hh.resolve_left hy)

lemma sector_union : sectors p K (A ∪ B) = sectors p K A ∪ sectors p K B := by
  ext x
  simp only [sectors, mem_setOf_eq, mem_union]
  tauto

lemma sector_inter : sectors p K (A ∩ B) = sectors p K A ∩ sectors p K B := by
  ext x
  simp only [sectors, mem_setOf_eq, mem_inter_iff]
  tauto

lemma sector_ray {d : E n} {x : E n} (h : x ∈ sectors p K {d}) :
    x-p = ‖x-p‖ • d := by
  rcases h.2 with he | he
  · simp [he]
  change direction p x = d at he
  rw [← he, direction]
  by_cases hx : x = p
  · simp [hx]
  rw [smul_inv_smul₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx))]

lemma sector_full (p : E n) (K : Set (E n)) :
    sectors p K (Metric.sphere 0 1) = K := by
  refine Subset.antisymm (fun _ h => h.1) ?_
  intro x hx
  refine ⟨hx, or_iff_not_imp_left.mpr (fun h => ?_)⟩
  rw [Metric.mem_sphere, dist_zero_right, direction, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀
      (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h))]

lemma sector_open (hk : IsCompact K) (hp : p ∈ K) (a : Sec F U)
    (L : Set (E n)) (h : Gone a (sectors p K L)) :
    ∃ A : Set (E n), IsOpen A ∧ L ⊆ A ∧ ∀ B ⊆ A, Gone a (sectors p K B) := by
  obtain ⟨W, hw, hs, he⟩ := h
  have hpw : p ∈ W := hs ⟨hp, Or.inl rfl⟩
  have hc : ContinuousOn (direction p) (K \ (W : Set (E n))) :=
    fun x hx => (direction_cont (show x ≠ p from fun h => hx.2 (h.symm ▸ hpw))).continuousWithinAt
  refine ⟨_, ((hk.diff W.isOpen).image_of_continuousOn hc).isClosed.isOpen_compl, ?_, ?_⟩
  · rintro _ hl ⟨y, hy, rfl⟩
    exact hy.2 (hs ⟨hy.1, Or.inr hl⟩)
  · intro B hb
    refine ⟨W, hw, ?_, he⟩
    intro y hy
    rcases hy.2 with h | h
    · exact h.symm ▸ hpw
    · by_contra hn
      exact hb h ⟨y, ⟨hy.1, hn⟩, rfl⟩

lemma sector_star {K : Body n} (hp : p ∈ K.carrier) {d : E n} (x : E n)
    (hx : x ∈ sectors p K.carrier {d}) (r : ℝ) (hr : 0 < r) (hr' : r < 1) :
    (1-r) • x + r • p ∈ sectors p K.carrier {d} := by
  refine ⟨K.convex hx.1 hp (sub_nonneg.mpr hr'.le) hr.le (sub_add_cancel _ _), ?_⟩
  rcases hx.2 with h | h
  · left
    rw [h, ← add_smul, sub_add_cancel, one_smul]
  · right
    have he : (1-r) • x + r • p - p = (1-r) • (x-p) := by
      rw [smul_sub, sub_smul, sub_smul, one_smul, one_smul]
      abel
    have hpos := sub_pos.mpr hr'
    change direction p x = d at h
    show direction p _ = d
    rw [← h, direction, he, norm_smul, Real.norm_eq_abs, abs_of_pos hpos, mul_inv_rev,
      mul_smul, inv_smul_smul₀ hpos.ne']
    rfl

variable {v hv}

lemma Generated.ray (hg : Generated α c v hv F) (hp : TopPoint R p)
    (hk : IsCompact K) (hkU : K ⊆ U) (hu : U ≤ tube R)
    {i : ℤ} {a : Sec (F⟦i⟧) U} (ha : ∀ x ∈ K, Gone a {x}) (d : E n) :
    Gone a (sectors p K {d}) := by
  let f (x : E n) := ‖x-p‖
  have inj (x : E n) (hx : x ∈ sectors p K {d}) (y : E n) (hy : y ∈ sectors p K {d})
      (h : f x = f y) : x = y := by
    exact sub_left_inj.mp ((sector_ray hx).trans
      ((congrArg (fun r : ℝ => r • d) h).trans (sector_ray hy).symm))
  refine compact_sweep (sector_compact p hk isCompact_singleton) f (by unfold f; fun_prop)
    (Gone a) (gone_open a) ?_ ?_
  · intro L hl _ he
    rcases L.eq_empty_or_nonempty with h | ⟨x, hx⟩
    · rw [h]; exact gone_empty _
    exact (ha x (hl hx).1).subset (fun y hy => inj y (hl hy) x (hl hx) (he y hy x hx))
  · intro A hA hcA B hB hcB hle he ha' hb'
    rw [union_comm]
    apply Gone.combine (F := F) (i := i) hcB.isClosed hcA.isClosed hb' ha'
    intro W hw t
    rcases (B ∩ A).eq_empty_or_nonempty with h | ⟨x, hx⟩
    · exact ⟨⊤, subset_univ _, 0, h.symm ▸ gone_empty _⟩
    obtain ⟨s, hs, _⟩ := hg (i-1) W x (hw hx) t
    refine ⟨_, ?_, s, hs.subset ?_⟩
    · intro y hy
      exact (mem_tube_iff v hv _ _).mpr (radial_le v hv hp (hu (hkU (hB hy).1))
        (sector_ray (hB hy)) (sector_ray (hA hx.2)) (norm_nonneg _) (hle _ hx.2 _ hy))
    · intro y hy
      exact inj y (hB hy.1) x (hB hx.1) (he y ⟨hy.2, hy.1⟩ x ⟨hx.2, hx.1⟩)

set_option maxHeartbeats 1000000 in
lemma Generated.angular (hg : Generated α c v hv F) (hp : TopPoint R p)
    (K : Body n) (hpK : p ∈ K.carrier) (hKT : K.carrier ⊆ tube R) (s : Finset (Fin n)) (D : Set (E n))
    (hc : IsCompact D) (hd : Varies s D)
    {U : Opens (V n)} (hU : sectors p K.carrier D ⊆ U) (hu : U ≤ tube R)
    {i : ℤ} {a : Sec (F⟦i⟧) U} (ha : Gone a {p}) :
    Gone a (sectors p K.carrier D) := by
  induction s using Finset.induction_on generalizing D U i with
  | empty =>
    rcases D.eq_empty_or_nonempty with he | ⟨d, hh⟩
    · apply ha.subset
      rintro x ⟨_, hx | hx⟩
      · exact hx
      · exact (he ▸ hx : direction p x ∈ (∅ : Set (E n))).elim
    have he : D = {d} := by
      refine Subset.antisymm ?_ (singleton_subset_iff.mpr hh)
      intro y hy
      show y = d
      ext j
      exact hd j (Finset.notMem_empty _) y hy d hh
    subst D
    have hs := sector_compact p K.compact (isCompact_singleton (x := d))
    have hsp : p ∈ sectors p K.carrier {d} := ⟨hpK, Or.inl rfl⟩
    exact (hg.ray hp hs hU hu
      (hg.points hp hs (sector_star hpK) hU hu ha) d).subset (fun x hx => ⟨hx, hx.2⟩)
  | @insert j s hj ih =>
    let f (x : E n) := x j
    refine compact_sweep hc f (by unfold f; fun_prop)
      (fun M => Gone a (sectors p K.carrier M)) (sector_open K.compact hpK a) ?_ ?_
    · intro L hl hcl he
      exact ih L hcl (hd.slice hl he) (fun x hx => hU ⟨hx.1, hx.2.imp_right (fun h => hl h)⟩) hu ha
    · intro A hA hcA B hB hcB _ he ha' hb'
      rw [sector_union]
      apply Gone.combine (F := F) (i := i) (sector_compact p K.compact hcA).isClosed
        (sector_compact p K.compact hcB).isClosed ha' hb'
      rw [← sector_inter]
      intro W hw t
      have hx : p ∈ W := hw ⟨hpK, Or.inl rfl⟩
      obtain ⟨d, hd', _⟩ := hg (i-1) W p hx t
      have ht : K.carrier ⊆ tube (upper α c v hv p) := by
        rw [upper_top v hv hp]
        exact hKT
      refine ⟨_, fun _ h => ht h.1, d, ?_⟩
      exact ih (U := W ⊓ tube (upper α c v hv p)) (A ∩ B) (hcA.inter hcB) (hd.slice (inter_subset_left.trans hA) he)
        (fun _ h => ⟨hw h, ht h.1⟩) (inf_le_right.trans (tube_mono (upper_top v hv hp).le)) hd'

end Angles

section RegularPull
open Set
variable {F : DSh k (V n)} {U W : Opens (V n)} {p : E n} {R : Region α c}

lemma convex_exhaust (hc : Convex ℝ (U : Set (E n))) (hp : p ∈ U) :
    ∃ D : ℕ → Opens (V n), Monotone D ∧ iSup D = U ∧
      (∀ j, p ∈ D j ∧ Convex ℝ (D j : Set (E n))) ∧ (∀ j, Inside (D j) (D (j+1))) := by
  apply exhaust_by U (fun W => p ∈ W ∧ Convex ℝ (W : Set (E n)))
  intro H hh hs
  obtain ⟨K, hK, hKU⟩ := compact_body hc (hh.insert p) (insert_nonempty p H) (insert_subset hp hs)
  obtain ⟨s, hs, hs'⟩ := K.convex.exists_subset_interior_convexHull_finset_of_isCompact K.compact
    (U.isOpen.mem_nhdsSet.mpr hKU)
  let W : Opens (V n) := ⟨interior (convexHull ℝ (s : Set (E n))), isOpen_interior⟩
  have hk := s.finite_toSet.isCompact_convexHull ℝ
  have he : closure (W : Set (E n)) ⊆ convexHull ℝ (s : Set (E n)) :=
    closure_minimal interior_subset hk.isClosed
  exact ⟨W, (subset_insert _ _).trans (hK.trans hs),
    ⟨hk.of_isClosed_subset isClosed_closure he, he.trans hs'⟩,
    hs (hK (mem_insert _ _)), (convex_convexHull ℝ _).interior⟩

variable {v hv}

lemma Generated.lift_top (hg : Generated α c v hv F) (hp : TopPoint R p) (hpU : p ∈ U)
    {i : ℤ} (a : Sec (F⟦i⟧) U) : ∃ t : Sec (F⟦i⟧) (tube R),
      Gone (X := V n) (restriction (inf_le_left : U ⊓ tube R ≤ U) a -
        restriction inf_le_right t) {p} := by
  have he := upper_top v hv hp
  subst R
  obtain ⟨t, ht, _⟩ := hg i U p hpU a
  exact ⟨t, ht⟩

lemma Generated.erase_inside (hg : Generated α c v hv F) (hp : TopPoint R p)
    (hc : Convex ℝ (U : Set (E n))) (h : U ≤ tube R) (hpU : p ∈ U)
    (hw : Inside W U) {i : ℤ} {a : Sec (F⟦i⟧) U} (ha : Gone a {p}) :
    restriction (show W ≤ U from subset_closure.trans hw.2) a = 0 := by
  obtain ⟨K, hK, hKU⟩ := compact_body hc (hw.1.insert p)
    (insert_nonempty p _) (insert_subset hpU hw.2)
  have hh := hg.angular hp K (hK (mem_insert _ _)) (hKU.trans h) Finset.univ
    (Metric.sphere 0 1) (isCompact_sphere _ _) (by simp [Varies])
    (by rw [sector_full]; exact hKU) h ha
  rw [sector_full] at hh
  obtain ⟨D, hd, hs, he⟩ := hh
  have hwd : W ≤ D := subset_closure.trans ((subset_insert _ _).trans (hK.trans hs))
  rw [← rr hwd hd, he, rz]

lemma Generated.erase (hg : Generated α c v hv F) (hp : TopPoint R p)
    (hc : Convex ℝ (U : Set (E n))) (h : U ≤ tube R) (hpU : p ∈ U)
    {i : ℤ} {a : Sec (F⟦i⟧) U} (ha : Gone a {p}) : a = 0 := by
  obtain ⟨D, hm, he, hd, hs⟩ := convex_exhaust hc hpU
  have hdu (j : ℕ) : D j ≤ U := (le_iSup D j).trans he.le
  have hst : Stable (F⟦i-1⟧) hm := by
    intro j z
    obtain ⟨t, ht⟩ := hg.lift_top hp (hd (j+1)).1 z
    have hsub := (hdu (j+1)).trans h
    have hzero : Gone (z - restriction hsub t) {p} := by
      obtain ⟨V, hv, hh, hz⟩ := ht
      rw [rsub, rr, rr] at hz
      refine ⟨V, hv.trans inf_le_left, hh, ?_⟩
      rw [rsub, rr, hz]
    have he := hg.erase_inside hp (hd (j+1)).2 hsub (hd (j+1)).1 (hs j) hzero
    rw [rsub, rr, sub_eq_zero] at he
    refine ⟨restriction ((hdu (j+2)).trans h) t, ?_⟩
    rw [rr]
    exact he.symm
  have hr (j : ℕ) : restriction (hdu j) a = 0 :=
    hg.erase_inside hp hc h hpU ⟨(hs j).1, (hs j).2.trans (hdu (j+1))⟩ ha
  have hlim : ∀ (W : Opens (V n)) (hw : iSup D = W) (z : Sec (F⟦i⟧) W),
      (∀ j, ∃ hz : D j ≤ W, restriction hz z = 0) → z = 0 := by
    rintro _ rfl z hz
    exact milnor_stable (F := F) hm i hst z (fun j => (hz j).choose_spec)
  exact hlim U he a (fun j => ⟨_, hr j⟩)

lemma Generated.regular (hg : Generated α c v hv F) : Regular α c F := by
  rintro R U h hc ⟨p, hp, hp'⟩ i
  have ht : TopPoint R p := ⟨h hp, hp'⟩
  constructor
  · intro a b he
    apply sub_eq_zero.mp
    refine hg.erase (i := i) ht (tube_convex R) le_rfl (h hp) ?_
    exact ⟨U, h, singleton_subset_iff.mpr hp, (rsub _ _ _).trans (sub_eq_zero.mpr he)⟩
  · intro a
    change Sec (F⟦i⟧) U at a
    obtain ⟨t, ht'⟩ := hg.lift_top ht hp a
    have hzero : Gone (X := V n) (a - restriction h t) {p} := by
      obtain ⟨V, hv, hh, hz⟩ := ht'
      rw [rsub, rr, rr] at hz
      refine ⟨V, hv.trans inf_le_left, hh, ?_⟩
      rw [rsub, rr, hz]
    exact ⟨t, Eq.symm (sub_eq_zero.mp (hg.erase (i := i) ht hc h hp hzero))⟩

variable (v hv)

lemma pull_regular (M : DSh k (P α c)) : Regular α c ((pull k α c v hv).obj M) :=
  (generated_pull v hv M).regular

lemma principal_bijective (M : DSh k (P α c)) (R : Region α c) :
    Function.Bijective (fun a : basisD k (down R) ⟶ M => (pull k α c v hv).map a) :=
  pull_generator v hv M (pull_regular v hv M) R

end RegularPull

/-
For a fixed exact functor L, call X universal if L induces bijections
on all maps out of X. This property is stable under coproducts preserved
by L, shifts, isomorphisms and cones.
-/
section Universal
open Category Preadditive Pretriangulated
variable {C D : Type*} [Category C] [Category D] {L : C ⥤ D} {X Y Z : C}

def Universal (L : C ⥤ D) (X : C) : Prop :=
  ∀ Y : C, Function.Bijective (fun f : X ⟶ Y => L.map f)

lemma universal_congr (e : X ≅ Y) (h : Universal L X) : Universal L Y := by
  intro Z
  refine bijective_square (Iso.homCongr e.symm (Iso.refl Z)).bijective
    (Iso.homCongr (L.mapIso e).symm (Iso.refl _)).bijective (h Z) ?_
  intro f
  change L.map e.hom ≫ L.map f ≫ 𝟙 _ = L.map (e.hom ≫ f ≫ 𝟙 _)
  rw [comp_id, comp_id, Functor.map_comp]

lemma Universal.sum {I : Type} {A : I → C} [HasCoproduct A]
    [PreservesColimit (Discrete.functor A) L] (h : ∀ i, Universal L (A i)) :
    Universal L (∐ A) := by
  intro Y
  let hc := isColimitOfHasCoproductOfPreservesColimit L A
  constructor
  · intro f g he
    apply Sigma.hom_ext
    intro j
    apply (h j Y).injective
    change L.map (Sigma.ι A j ≫ f) = L.map (Sigma.ι A j ≫ g)
    rw [L.map_comp, L.map_comp, show L.map f = L.map g from he]
  · intro f
    choose g hg using fun j => (h j Y).surjective (L.map (Sigma.ι A j) ≫ f)
    refine ⟨Sigma.desc g, ?_⟩
    apply Cofan.IsColimit.hom_ext hc
    intro j
    change L.map (Sigma.ι A j) ≫ L.map (Sigma.desc g) = L.map (Sigma.ι A j) ≫ f
    rw [← L.map_comp, Sigma.ι_desc]
    exact hg j

variable [HasShift C ℤ] [HasShift D ℤ] [L.CommShift ℤ]

lemma Universal.shift (h : Universal L X) (i : ℤ) : Universal L (X⟦i⟧) := by
  intro Y
  let Z := Y⟦-i⟧
  let e : Z⟦i⟧ ≅ Y := (shiftEquiv C i).counitIso.app Y
  let s := (Functor.FullyFaithful.ofFullyFaithful (shiftFunctor C i)).homEquiv
    (X := X) (Y := Z)
  let t := (Functor.FullyFaithful.ofFullyFaithful (shiftFunctor D i)).homEquiv
    (X := L.obj X) (Y := L.obj Z)
  let u := s.trans (Iso.homCongr (Iso.refl _) e)
  let w := t.trans (Iso.homCongr ((L.commShiftIso i).symm.app X)
    (((L.commShiftIso i).symm.app Z) ≪≫ L.mapIso e))
  apply (Function.Bijective.of_comp_iff _ u.bijective).mp
  have he : (fun f : X⟦i⟧ ⟶ Y => L.map f) ∘ u = w ∘ (fun f : X ⟶ Z => L.map f) := by
    funext f
    change L.map (𝟙 _ ≫ ((shiftFunctor _ i).map f) ≫ e.hom) =
      (L.commShiftIso i).hom.app X ≫ ((shiftFunctor _ i).map (L.map f)) ≫ (L.commShiftIso i).inv.app Z ≫ L.map e.hom
    erw [id_comp, L.map_comp, ← assoc, ← L.commShiftIso_hom_naturality,
      assoc, Iso.hom_inv_id_app_assoc]
  rw [he]
  exact w.bijective.comp (h Z)

variable [Preadditive C] [HasZeroObject C] [∀ i : ℤ, (shiftFunctor C i).Additive]
  [Pretriangulated C] [Preadditive D] [HasZeroObject D] [∀ i : ℤ, (shiftFunctor D i).Additive]
  [Pretriangulated D] [L.IsTriangulated] [L.Additive]

lemma map_factor (L : C ⥤ D) [L.CommShift ℤ] [L.IsTriangulated]
    (T : Triangle C) (ht : T ∈ distTriang C) {Z : D}
    (f : L.obj T.obj₂ ⟶ Z) (hf : L.map T.mor₁ ≫ f = 0) :
    ∃ g : L.obj T.obj₃ ⟶ Z, f = L.map T.mor₂ ≫ g :=
  (L.mapTriangle.obj T).yoneda_exact₂ (L.map_distinguished T ht) f hf

set_option maxHeartbeats 1000000 in
lemma Universal.cone {T : Triangle C} (ht : T ∈ distTriang C)
    (ha : Universal L T.obj₁) (hb : Universal L T.obj₂) : Universal L T.obj₃ := by
  have hr := rot_of_distTriang T ht
  have hr' := rot_of_distTriang T.rotate hr
  have hA : Universal L T.rotate.obj₃ := ha.shift 1
  have hB : Universal L T.rotate.rotate.obj₃ := hb.shift 1
  intro Z
  constructor
  · suffices ∀ f : T.obj₃ ⟶ Z, L.map f = 0 → f = 0 by
      intro f g he
      exact sub_eq_zero.mp (this (f-g) (by rw [L.map_sub, show L.map f = L.map g from he, sub_self]))
    intro f hf
    have hz : T.mor₂ ≫ f = 0 := by
      apply (hb Z).injective
      change L.map (T.mor₂ ≫ f) = L.map 0
      rw [L.map_comp, hf, comp_zero, L.map_zero]
    obtain ⟨g, hg⟩ := T.rotate.yoneda_exact₂ hr f hz
    have hh : L.map T.rotate.rotate.mor₁ ≫ L.map g = 0 := by
      erw [← L.map_comp]
      exact (congrArg L.map hg.symm).trans hf
    obtain ⟨b, hb'⟩ := map_factor L _ hr' _ hh
    obtain ⟨a, ha'⟩ := (hB Z).surjective b
    have he : g = T.rotate.rotate.mor₂ ≫ a := by
      apply (hA Z).injective
      change L.map g = L.map (T.rotate.rotate.mor₂ ≫ a)
      erw [L.map_comp, show L.map a = b from ha', hb']
    erw [hg, he, ← assoc]
    exact (congrArg (fun m => m ≫ a) (comp_distTriang_mor_zero₁₂ _ hr')).trans zero_comp
  · intro f
    obtain ⟨g, hg⟩ := (hb Z).surjective (L.map T.mor₂ ≫ f)
    change L.map g = L.map T.mor₂ ≫ f at hg
    have hz : T.mor₁ ≫ g = 0 := by
      apply (ha Z).injective
      change L.map (T.mor₁ ≫ g) = L.map 0
      rw [L.map_comp, hg, ← assoc, ← L.map_comp, comp_distTriang_mor_zero₁₂ _ ht,
        L.map_zero, zero_comp, L.map_zero]
    obtain ⟨a, ha'⟩ := T.yoneda_exact₂ ht g hz
    obtain ⟨b, hb'⟩ := map_factor L T.rotate hr (f - L.map a) (by
      change L.map T.mor₂ ≫ (f - L.map a) = 0
      rw [comp_sub, ← L.map_comp, ← ha', hg, sub_self])
    obtain ⟨c, hc⟩ := (hA Z).surjective b
    change f - L.map a = L.map T.mor₃ ≫ b at hb'
    change T.obj₁⟦(1 : ℤ)⟧ ⟶ Z at c
    refine ⟨T.mor₃ ≫ c + a, ?_⟩
    change L.map (T.mor₃ ≫ c + a) = f
    erw [L.map_add, L.map_comp, show L.map c = b from hc, ← hb', sub_add_cancel]

end Universal

/-
Only finite dependence on the first summands of a countable sum is
needed. Backwards recursion gives a left inverse to the difference map
on those summands, and factors any map into its cone through one stage.
-/
section FiniteInput
open Category Preadditive Pretriangulated
variable {C : Type*} [Category C] {G : C}

def FiniteInput (G : C) : Prop :=
  ∀ (A : ℕ → C) (S : C) (q : ∀ i, A i ⟶ S), IsColimit (Cofan.mk S q : Cofan A) →
    ∀ f : G ⟶ S, ∃ N : ℕ, ∀ (Z : C) (a b : S ⟶ Z),
      (∀ j ≤ N, q j ≫ a = q j ≫ b) → f ≫ a = f ≫ b

lemma FiniteInput.shift [HasShift C ℤ] (h : FiniteInput G) (r : ℤ) : FiniteInput (G⟦r⟧) := by
  intro A S q hc f
  let E := shiftEquiv C r
  let e := E.toAdjunction
  let L := E.inverse
  obtain ⟨N, hn⟩ := h _ _ _ (isColimitCofanMkObjOfIsColimit L A q hc)
    (e.homEquiv G S f)
  refine ⟨N, ?_⟩
  intro Z a b he
  apply (e.homEquiv G Z).injective
  erw [e.homEquiv_naturality_right f a, e.homEquiv_naturality_right f b]
  exact hn _ _ _ (fun j hj => by
    change L.map (q j) ≫ L.map a = L.map (q j) ≫ L.map b
    rw [← L.map_comp, ← L.map_comp, he j hj])

variable [Preadditive C] {A : ℕ → C} {S : C}

lemma backwards (N : ℕ) (X : C) (z : A N ⟶ X)
    (step : ∀ i, (A (i+1) ⟶ X) → (A i ⟶ X)) :
    ∃ b : ∀ i, A i ⟶ X, b N = z ∧ ∀ i < N, b i = step i (b (i+1)) := by
  let b (j : ℕ) : A j ⟶ X := if h : j ≤ N then
      Nat.decreasingInduction (motive := fun i _ => A i ⟶ X) (fun i _ => step i) z h
    else 0
  refine ⟨b, ?_, ?_⟩
  · simp [b]
  · intro i hi
    unfold b
    rw [dif_pos hi.le, dif_pos (show i+1 ≤ N from hi), Nat.decreasingInduction_succ_left _ _ hi]

lemma FiniteInput.inject_delta (h : FiniteInput G)
    (q : ∀ i, A i ⟶ S) (hc : IsColimit (Cofan.mk S q : Cofan A))
    (p : ∀ i, A i ⟶ A (i+1)) (d : S ⟶ S)
    (he : ∀ i, q i ≫ d = q i - p i ≫ q (i+1))
    (f : G ⟶ S) (hf : f ≫ d = 0) : f = 0 := by
  obtain ⟨N, hn⟩ := h A S q hc f
  obtain ⟨r, _, hr⟩ := backwards (A := A) (N+1) S 0 (fun i a => q i + p i ≫ a)
  let g := Cofan.IsColimit.desc hc r
  have hg (i : ℕ) : q i ≫ g = r i := Cofan.IsColimit.fac hc r i
  have hfg := hn S (𝟙 S) (d ≫ g) (fun j hj => by
    rw [comp_id, ← assoc, he, sub_comp, assoc, hg, hg, hr j (Nat.lt_succ_of_le hj),
      add_sub_cancel_right])
  rw [comp_id, ← assoc, hf, zero_comp] at hfg
  exact hfg

lemma FiniteInput.factor_sequence (h : FiniteInput G) (q : ∀ i, A i ⟶ S)
    (hc : IsColimit (Cofan.mk S q : Cofan A)) (p : ∀ i, A i ⟶ A (i+1))
    {Y : C} (u : S ⟶ Y) (he : ∀ i, p i ≫ q (i+1) ≫ u = q i ≫ u)
    (f : G ⟶ S) : ∃ (N : ℕ) (g : G ⟶ A N), f ≫ u = g ≫ q N ≫ u := by
  obtain ⟨N, hn⟩ := h A S q hc f
  obtain ⟨r, hrN, hr⟩ := backwards (A := A) N (A N) (𝟙 _) (fun i a => p i ≫ a)
  let g := Cofan.IsColimit.desc hc r
  have hg (i : ℕ) : q i ≫ g = r i := Cofan.IsColimit.fac hc r i
  refine ⟨N, f ≫ g, ?_⟩
  rw [assoc]
  apply hn
  intro j hj
  rw [← assoc, hg]
  induction hj using Nat.decreasingInduction with
  | self => rw [hrN, id_comp]
  | of_succ j hj ih =>
    rw [hr j hj, assoc, ← ih, he]

variable [HasShift C ℤ] [HasZeroObject C] [∀ i : ℤ, (shiftFunctor C i).Additive]
  [Pretriangulated C] [HasCoproduct A]

def delta (p : ∀ i, A i ⟶ A (i+1)) : ∐ A ⟶ ∐ A :=
  Sigma.desc fun i => Sigma.ι A i - p i ≫ Sigma.ι A (i+1)

lemma delta_eval (p : ∀ i, A i ⟶ A (i+1)) (i : ℕ) :
    Sigma.ι A i ≫ delta p = Sigma.ι A i - p i ≫ Sigma.ι A (i+1) := Sigma.ι_desc _ _

lemma delta_compatible (p : ∀ i, A i ⟶ A (i+1)) {Y : C}
    (u : ∐ A ⟶ Y) (hu : delta p ≫ u = 0) (i : ℕ) :
    p i ≫ Sigma.ι A (i+1) ≫ u = Sigma.ι A i ≫ u := by
  have he := congrArg (fun a => Sigma.ι A i ≫ a) hu
  rw [← assoc, delta_eval, sub_comp, assoc, comp_zero, sub_eq_zero] at he
  exact he.symm

lemma FiniteInput.factor_cone (h : FiniteInput G) (p : ∀ i, A i ⟶ A (i+1))
    {Y : C} {u : ∐ A ⟶ Y} {d : Y ⟶ (∐ A)⟦(1 : ℤ)⟧}
    (ht : Triangle.mk (delta p) u d ∈ distTriang C)
    (f : G ⟶ Y) : ∃ (N : ℕ) (g : G ⟶ A N), f = g ≫ Sigma.ι A N ≫ u := by
  let T := Triangle.mk (delta p) u d
  let L := shiftFunctor C (1 : ℤ)
  have hd : f ≫ d = 0 := by
    refine h.inject_delta _ (isColimitOfHasCoproductOfPreservesColimit L A)
      (fun j => L.map (p j)) (L.map (delta p)) ?_ _ ?_
    · intro j
      rw [← L.map_comp, delta_eval, L.map_sub, L.map_comp]
    · have hz := comp_distTriang_mor_zero₂₃ _ (rot_of_distTriang T ht)
      change d ≫ (-L.map (delta p)) = 0 at hz
      rw [comp_neg, neg_eq_zero] at hz
      rw [assoc, hz, comp_zero]
  obtain ⟨b, hb⟩ := T.coyoneda_exact₃ ht f hd
  obtain ⟨N, g, hg⟩ := h.factor_sequence (Sigma.ι A) (coproductIsCoproduct A) p u
    (delta_compatible p u (comp_distTriang_mor_zero₁₂ _ ht)) b
  exact ⟨N, g, hb.trans hg⟩

end FiniteInput

/-
Start with one copy of a generator for each map into the target.
At each stage take the cone on all generator maps in the kernel and
extend the map to the target. The cone of the telescope difference
still maps to the target. Every generator map factors through a stage,
so the next stage kills it whenever it belongs to the kernel.
-/
section Resolution
open Category Preadditive Pretriangulated
variable {C D : Type*} [Category C] [Category D]
  {J : Type} {L : C ⥤ D} {G : J → C} {F : D}

structure Cover (L : C ⥤ D) (G : J → C) (F : D) where
  obj : C
  map : L.obj obj ⟶ F
  universal : Universal L obj
  onto : ∀ j, ∀ f : L.obj (G j) ⟶ F, ∃ a : G j ⟶ obj, L.map a ≫ map = f

def CarriesSums (L : C ⥤ D) :=
  ∀ (I : Type) (A : I → C), PreservesColimit (Discrete.functor A) L

variable [HasCoproducts.{0} C]

lemma initial_cover (hs : CarriesSums L) (hg : ∀ j, Universal L (G j))
    (hf : ∀ j, Small.{0} (L.obj (G j) ⟶ F)) : Nonempty (Cover L G F) := by
  letI := hf
  let I := Σ j, Shrink.{0} (L.obj (G j) ⟶ F)
  let A (i : I) := G i.1
  let g (i : I) : L.obj (A i) ⟶ F := (equivShrink.{0} (L.obj (G i.1) ⟶ F)).symm i.2
  letI := hs I A
  let hc := isColimitOfHasCoproductOfPreservesColimit L A
  let f := Cofan.IsColimit.desc hc g
  refine ⟨⟨∐ A, f, Universal.sum (A := A) (fun i => hg i.1), ?_⟩⟩
  intro j u
  let q : I := ⟨j, equivShrink.{0} _ u⟩
  refine ⟨Sigma.ι A q, ?_⟩
  exact (Cofan.IsColimit.fac hc g q).trans ((equivShrink.{0} _).symm_apply_apply u)

variable [HasShift C ℤ] [HasShift D ℤ] [L.CommShift ℤ]
  [Preadditive C] [HasZeroObject C] [∀ i : ℤ, (shiftFunctor C i).Additive]
  [Pretriangulated C] [Preadditive D] [HasZeroObject D] [∀ i : ℤ, (shiftFunctor D i).Additive]
  [Pretriangulated D] [L.IsTriangulated] [L.Additive]

lemma next_cover (hs : CarriesSums L) (hg : ∀ j, Universal L (G j))
    (hm : ∀ j (X : C), Small.{0} (G j ⟶ X)) (X : Cover L G F) :
    ∃ (Y : Cover L G F) (u : X.obj ⟶ Y.obj), L.map u ≫ Y.map = X.map ∧
      ∀ j (f : G j ⟶ X.obj), L.map f ≫ X.map = 0 → f ≫ u = 0 := by
  letI := hm
  let K (j : J) := {f : G j ⟶ X.obj // L.map f ≫ X.map = 0}
  letI hK (j : J) : Small.{0} (K j) :=
    small_of_injective (f := (Subtype.val : K j → (G j ⟶ X.obj))) Subtype.val_injective
  let I := Σ j, Shrink.{0} (K j)
  let A (i : I) := G i.1
  let g (i : I) : A i ⟶ X.obj := ((equivShrink.{0} (K i.1)).symm i.2).val
  letI := hs I A
  have hz : L.map (Sigma.desc g) ≫ X.map = 0 := by
    apply Cofan.IsColimit.hom_ext (isColimitOfHasCoproductOfPreservesColimit L A)
    intro i
    change L.map (Sigma.ι A i) ≫ L.map (Sigma.desc g) ≫ X.map = L.map (Sigma.ι A i) ≫ 0
    rw [← assoc, ← L.map_comp, Sigma.ι_desc, comp_zero]
    exact ((equivShrink.{0} (K i.1)).symm i.2).property
  obtain ⟨B, u, d, ht⟩ := distinguished_cocone_triangle (Sigma.desc g)
  obtain ⟨w, hw⟩ := map_factor L _ ht X.map hz
  change L.obj B ⟶ F at w
  change X.map = L.map u ≫ w at hw
  have hA : Universal L (∐ A) := Universal.sum (A := A) (fun i => hg i.1)
  have hB : Universal L B := Universal.cone ht hA X.universal
  have honto (j : J) (f : L.obj (G j) ⟶ F) : ∃ a : G j ⟶ B, L.map a ≫ w = f := by
    obtain ⟨a, ha⟩ := X.onto j f
    exact ⟨a ≫ u, by erw [L.map_comp, assoc, ← hw, ha]⟩
  refine ⟨⟨B, w, hB, honto⟩, u, hw.symm, ?_⟩
  intro j f hf
  let i : I := ⟨j, equivShrink.{0} (K j) ⟨f, hf⟩⟩
  have he : g i = f := congrArg Subtype.val ((equivShrink.{0} (K j)).symm_apply_apply ⟨f,hf⟩)
  have hz' : Sigma.desc g ≫ u = 0 := comp_distTriang_mor_zero₁₂ _ ht
  rw [← he, ← Sigma.ι_desc g i, assoc, hz', comp_zero]

set_option maxHeartbeats 1000000 in
lemma resolve (hs : CarriesSums L) (hg : ∀ j, Universal L (G j))
    (hm : ∀ j (X : C), Small.{0} (G j ⟶ X)) (hc : ∀ j, FiniteInput (G j))
    (hf : ∀ j, Small.{0} (L.obj (G j) ⟶ F)) :
    ∃ (Y : C) (w : L.obj Y ⟶ F), Universal L Y ∧
      ∀ j, Function.Bijective (fun a : G j ⟶ Y => L.map a ≫ w) := by
  obtain ⟨X⟩ := initial_cover hs hg hf
  choose N u hu hk using next_cover hs hg hm (F := F)
  let M : ℕ → Cover L G F := Nat.rec (motive := fun _ => Cover L G F) X (fun _ x => N x)
  let A (i : ℕ) := (M i).obj
  let p (i : ℕ) : A i ⟶ A (i+1) := u (M i)
  letI := hs ℕ A
  let hd := isColimitOfHasCoproductOfPreservesColimit L A
  let z := Cofan.IsColimit.desc hd (fun i => (M i).map)
  have hz (i : ℕ) : L.map (Sigma.ι A i) ≫ z = (M i).map :=
    Cofan.IsColimit.fac hd (fun j => (M j).map) i
  have he : L.map (delta p) ≫ z = 0 := by
    apply Cofan.IsColimit.hom_ext hd
    intro i
    change L.map (Sigma.ι A i) ≫ L.map (delta p) ≫ z = L.map (Sigma.ι A i) ≫ 0
    rw [← assoc, ← L.map_comp, delta_eval, L.map_sub, L.map_comp, sub_comp,
      assoc, hz, hz, comp_zero, sub_eq_zero]
    exact (hu (M i)).symm
  obtain ⟨Y, b, d, ht⟩ := distinguished_cocone_triangle (delta p)
  have hA : Universal L (∐ A) := Universal.sum (A := A) (fun i => (M i).universal)
  obtain ⟨w, hw⟩ := map_factor L _ ht z he
  change L.obj Y ⟶ F at w
  change z = L.map b ≫ w at hw
  have hb (i : ℕ) : L.map (Sigma.ι A i ≫ b) ≫ w = (M i).map := by
    erw [L.map_comp, assoc, ← hw, hz]
  have hY : Universal L Y := Universal.cone ht hA hA
  refine ⟨Y, w, hY, ?_⟩
  intro j
  constructor
  · suffices ∀ a : G j ⟶ Y, L.map a ≫ w = 0 → a = 0 by
      intro a a' ha
      apply sub_eq_zero.mp
      apply this
      erw [L.map_sub, sub_comp, sub_eq_zero]
      exact ha
    intro a ha
    obtain ⟨m, g, hg'⟩ := (hc j).factor_cone p ht a
    erw [hg', L.map_comp, assoc, hb] at ha
    have hgp : g ≫ p m = 0 := hk (M m) j g ha
    have hd' : delta p ≫ b = 0 := comp_distTriang_mor_zero₁₂ _ ht
    rw [hg', ← delta_compatible p b hd' m, ← assoc, hgp, zero_comp]
  · intro a
    obtain ⟨g, hga⟩ := (M 0).onto j a
    refine ⟨g ≫ Sigma.ι A 0 ≫ b, ?_⟩
    change L.map (g ≫ Sigma.ι A 0 ≫ b) ≫ w = a
    erw [L.map_comp, assoc, hb, hga]

end Resolution

section DerivedPreserves
open Category DerivedCategory
variable {C D : Type*} [Category C] [Abelian C] [HasDerivedCategory C]
  {I : Type} [HasColimitsOfShape (Discrete I) C] [HasExactColimitsOfShape (Discrete I) C]

lemma derived_has_sums : HasColimitsOfShape (Discrete I) (DerivedCategory C) := by
  constructor
  intro A
  let B (i : I) := Q.objPreimage (A.obj ⟨i⟩)
  have h : HasColimit (Discrete.functor (fun i => Q.obj (B i))) :=
    HasColimit.mk ⟨_, derived_sum_colimit B⟩
  exact hasColimit_of_iso (F := Discrete.functor (fun i => Q.obj (B i)))
    (Discrete.natIso (fun i => (Q.objObjPreimageIso (A.obj i)).symm))

lemma Q_preserves_shape : PreservesColimitsOfShape (Discrete I)
    (Q : CochainComplex C ℤ ⥤ DerivedCategory C) := by
  letI : ∀ A : I → CochainComplex C ℤ, PreservesColimit (Discrete.functor A) Q :=
    Q_preserves_sum
  exact preservesColimitsOfShape_of_discrete _

variable [Category D] [Abelian D] [HasDerivedCategory D]
  [HasColimitsOfShape (Discrete I) D] [HasExactColimitsOfShape (Discrete I) D]

set_option maxHeartbeats 1000000 in
lemma derived_preserves (L : C ⥤ D) [L.Additive] [PreservesFiniteLimits L]
    [PreservesFiniteColimits L] [PreservesColimitsOfShape (Discrete I) L]
    (A : I → DerivedCategory C) :
    PreservesColimit (Discrete.functor A) L.mapDerivedCategory := by
  let B (i : I) := Q.objPreimage (A i)
  let T := Discrete.functor B
  letI := Q_preserves_shape (C := D) (I := I)
  letI := Q_preserves_shape (C := C) (I := I)
  have hp : PreservesColimit T (Q ⋙ L.mapDerivedCategory) :=
    preservesColimit_of_natIso T L.mapDerivedCategoryFactors.symm
  have h : PreservesColimit (T ⋙ Q) L.mapDerivedCategory :=
    preservesColimit_of_preserves_colimit_cocone
      (isColimitOfPreserves Q (coproductIsCoproduct B))
      (isColimitOfPreserves (Q ⋙ L.mapDerivedCategory) (coproductIsCoproduct B))
  exact preservesColimit_of_iso_diagram _ (K₁ := T ⋙ Q)
    (Discrete.natIso (fun i => Q.objObjPreimageIso (A i.as)))

lemma sheaf_sums (X : TopCat.{0}) (k : Type) [CommRing k] :
    HasCoproducts.{0} (DSh k X) :=
  fun I => derived_has_sums

lemma inverse_sums {X Y : TopCat.{0}} (f : X ⟶ Y) (k : Type) [CommRing k] :
    CarriesSums (inverseD k f) :=
  fun I A => derived_preserves (inverseSh k f) A

end DerivedPreserves

section ModuleSupports
open Category
variable {A : ℕ → ModuleCat.{0} k} {S : ModuleCat.{0} k}

lemma cofan_fixed (q : ∀ i, A i ⟶ S) (hc : IsColimit (Cofan.mk S q : Cofan A))
    (P : ℕ → (S ⟶ S)) (he : ∀ i r, i ≤ r → q i ≫ P r = q i) (x : S) :
    ∃ N, ∀ r ≥ N, P r x = x := by
  let B : Submodule k S :=
    { carrier := {x | ∃ N, ∀ r ≥ N, P r x = x}
      zero_mem' := ⟨0, fun r _ => map_zero (P r).hom⟩
      add_mem' := by
        rintro x y ⟨i, hi⟩ ⟨j, hj⟩
        refine ⟨max i j, fun r hr => ?_⟩
        change (P r).hom (x+y) = x+y
        rw [map_add, show (P r).hom x = x from hi r (le_trans (le_max_left _ _) hr),
          show (P r).hom y = y from hj r (le_trans (le_max_right _ _) hr)]
      smul_mem' := by
        rintro c x ⟨i, hi⟩
        refine ⟨i, fun r hr => ?_⟩
        change (P r).hom (c • x) = c • x
        rw [map_smul, show (P r).hom x = x from hi r hr] }
  let g (i : ℕ) : A i ⟶ ModuleCat.of k B :=
    ModuleCat.ofHom ((q i).hom.codRestrict B (fun y => ⟨i, fun r hr =>
      ConcreteCategory.congr_hom (he i r hr) y⟩))
  let u : ModuleCat.of k B ⟶ S := ModuleCat.ofHom B.subtype
  let b := Cofan.IsColimit.desc hc g
  have hb : b ≫ u = 𝟙 S := by
    apply Cofan.IsColimit.hom_ext hc
    intro i
    have hi : q i ≫ b = g i := Cofan.IsColimit.fac hc g i
    change q i ≫ b ≫ u = q i ≫ 𝟙 S
    rw [← assoc, hi, comp_id]
    rfl
  have hx : u (b x) = x := ConcreteCategory.congr_hom hb x
  exact hx ▸ (show u (b x) ∈ B from (b x).property)

end ModuleSupports

/-
At a point of the poset, every element of degree-zero homology is
fixed by all sufficiently long finite truncations of a coproduct.
Lift to cycles and use finite support in the degree-zero module.
The minimal open identifies maps out of its free object with these
stalk elements, giving finite dependence in the derived category.
-/
section FiniteSupport
open Category DerivedCategory
variable {X : TopCat.{0}}

def EventuallyFixed {S : ModuleCat.{0} k} (d : ℕ → (S ⟶ S)) :=
  ∀ x : S, ∃ N : ℕ, ∀ r ≥ N, d r x = x

lemma EventuallyFixed.mono {S T : ModuleCat.{0} k} {d : ℕ → (S ⟶ S)} {e : ℕ → (T ⟶ T)}
    (he : EventuallyFixed e) (i : S ⟶ T) [Mono i] (h : ∀ r, d r ≫ i = i ≫ e r) :
    EventuallyFixed d := by
  intro x
  obtain ⟨N, hn⟩ := he (i x)
  refine ⟨N, fun r hr => (ModuleCat.mono_iff_injective i).mp inferInstance ?_⟩
  exact (ConcreteCategory.congr_hom (h r) x).trans (hn r hr)

lemma EventuallyFixed.epi {S T : ModuleCat.{0} k} {d : ℕ → (S ⟶ S)} {e : ℕ → (T ⟶ T)}
    (hd : EventuallyFixed d) (i : S ⟶ T) [Epi i] (h : ∀ r, i ≫ e r = d r ≫ i) :
    EventuallyFixed e := by
  intro y
  obtain ⟨x, rfl⟩ := (ModuleCat.epi_iff_surjective i).mp inferInstance y
  obtain ⟨N, hn⟩ := hd x
  exact ⟨N, fun r hr => (ConcreteCategory.congr_hom (h r) x).trans
    (congrArg (fun s => i s) (hn r hr))⟩

abbrev pointFunctor (k : Type) [CommRing k] (x : X) :=
  TopCat.Sheaf.forget (ModuleCat.{0} k) X ⋙ TopCat.Presheaf.stalkFunctor _ x

set_option maxHeartbeats 1000000 in
lemma fixed_homology (x : X) (B : CochainComplex (Sh k X) ℤ) (P : ℕ → (B ⟶ B))
    (h : EventuallyFixed (fun r => (pointFunctor k x).map ((P r).f 0))) :
    EventuallyFixed (fun r => (pointFunctor k x).map ((H₀ X k).map (Q.map (P r)))) := by
  let L := pointFunctor k x
  have hc : EventuallyFixed (fun r => L.map (HomologicalComplex.cyclesMap (P r) 0)) := by
    refine h.mono (L.map (B.iCycles 0)) ?_
    intro r
    change L.map (HomologicalComplex.cyclesMap (P r) 0) ≫ L.map (B.iCycles 0) =
      L.map (B.iCycles 0) ≫ L.map ((P r).f 0)
    rw [← L.map_comp, ← L.map_comp, HomologicalComplex.cyclesMap_i]
  have hh : EventuallyFixed (fun r => L.map (HomologicalComplex.homologyMap (P r) 0)) := by
    refine hc.epi (L.map (B.homologyπ 0)) ?_
    intro r
    rw [← L.map_comp, ← L.map_comp, HomologicalComplex.homologyπ_naturality]
  let e := (homologyFunctorFactors (Sh k X) 0).app B
  have mi : Mono (L.map e.hom) := mono_of_mono_fac (L.mapIso e).hom_inv_id
  refine @EventuallyFixed.mono k _ _ _ _ _ hh (L.map e.hom) mi ?_
  intro r
  change L.map ((H₀ X k).map (Q.map (P r))) ≫ L.map e.hom =
    L.map e.hom ≫ L.map (HomologicalComplex.homologyMap (P r) 0)
  exact (L.map_comp _ _).symm.trans ((congrArg L.map
    (homologyFunctorFactors_hom_naturality (P r) 0)).trans (L.map_comp _ _))

set_option maxHeartbeats 1000000 in
lemma principal_finite_aux (R : Region α c) (B : ℕ → CochainComplex (Sh k (P α c)) ℤ)
    (f : basisD k (down R) ⟶ Q.obj (∐ B)) :
    ∃ N : ℕ, ∀ (Z : DSh k (P α c)) (a b : Q.obj (∐ B) ⟶ Z),
      (∀ j ≤ N, Q.map (Sigma.ι B j) ≫ a = Q.map (Sigma.ι B j) ≫ b) → f ≫ a = f ≫ b := by
  let x : P α c := Topology.WithLowerSet.toLowerSet R
  have hx : x ∈ down R := le_refl R
  let L := pointFunctor k (X := P α c) x
  let H := HomologicalComplex.eval (Sh k (P α c)) (ComplexShape.up ℤ) 0 ⋙ L
  let p (r : ℕ) (i : ℕ) : B i ⟶ ∐ B := if i ≤ r then Sigma.ι B i else 0
  let d (r : ℕ) := Sigma.desc (p r)
  have he (i r : ℕ) (hi : i ≤ r) : H.map (Sigma.ι B i) ≫ H.map (d r) = H.map (Sigma.ι B i) := by
    unfold d
    rw [← H.map_comp, Sigma.ι_desc, show p r i = Sigma.ι B i from if_pos hi]
  have hfix : EventuallyFixed (fun r => H.map (d r)) :=
    cofan_fixed _ (isColimitOfHasCoproductOfPreservesColimit H B) _ he
  obtain ⟨N, hn⟩ := fixed_homology (X := P α c) (k := k) x (∐ B) d hfix (stalkClass _ hx f)
  have hd : f ≫ Q.map (d N) = f := by
    apply (at_down (M := Q.obj (∐ B)) R).injective
    rw [stalkClass_comp]
    exact hn N le_rfl
  refine ⟨N, ?_⟩
  intro Z a b h
  have hg : Q.map (d N) ≫ a = Q.map (d N) ≫ b := by
    apply Cofan.IsColimit.hom_ext (derived_sum_colimit B)
    intro j
    change Q.map (Sigma.ι B j) ≫ Q.map (d N) ≫ a = Q.map (Sigma.ι B j) ≫ Q.map (d N) ≫ b
    unfold d
    rw [← assoc, ← assoc, ← Q.map_comp, Sigma.ι_desc]
    by_cases hj : j ≤ N
    · rw [show p N j = Sigma.ι B j from if_pos hj, h j hj]
    · rw [show p N j = 0 from if_neg hj, Q.map_zero, zero_comp, zero_comp]
  rw [← hd, assoc, hg, assoc]

set_option maxHeartbeats 1000000 in
lemma principal_finite (k : Type) [CommRing k] (R : Region α c) :
    FiniteInput (basisD k (down R)) := by
  intro A S q hc f
  let B (i : ℕ) := Q.objPreimage (A i)
  let e (i : ℕ) : Q.obj (B i) ≅ A i := Q.objObjPreimageIso (A i)
  let hB := derived_sum_colimit B
  let u := Cofan.IsColimit.desc hB (fun i => (e i).hom ≫ q i)
  let v := Cofan.IsColimit.desc hc (fun i => (e i).inv ≫ Q.map (Sigma.ι B i))
  have hu (i : ℕ) : Q.map (Sigma.ι B i) ≫ u = (e i).hom ≫ q i :=
    Cofan.IsColimit.fac hB (fun j => (e j).hom ≫ q j) i
  have hv (i : ℕ) : q i ≫ v = (e i).inv ≫ Q.map (Sigma.ι B i) :=
    Cofan.IsColimit.fac hc (fun j => (e j).inv ≫ Q.map (Sigma.ι B j)) i
  have hvu : v ≫ u = 𝟙 _ := by
    apply Cofan.IsColimit.hom_ext hc
    intro j
    change q j ≫ v ≫ u = q j ≫ 𝟙 _
    rw [← assoc, hv, assoc, hu, Iso.inv_hom_id_assoc, comp_id]
  obtain ⟨N, hn⟩ := principal_finite_aux R B (f ≫ v)
  refine ⟨N, ?_⟩
  intro Z a b h
  have he := hn Z (u ≫ a) (u ≫ b) (by
    intro j hj
    rw [← assoc, ← assoc, hu, assoc, assoc, h j hj])
  rwa [assoc, assoc, ← assoc v u, hvu, id_comp, ← assoc v u, hvu, id_comp] at he

end FiniteSupport

section Detection
open Category DerivedCategory

lemma Regular.shift {F : DSh k (V n)} (h : Regular α c F) (s : ℤ) :
    Regular α c (F⟦s⟧) := by
  intro R U hu hc hm i
  let e := (shiftFunctorAdd (DSh k (V n)) s i).app F
  refine bijective_square (Iso.homCongr (Iso.refl _) e.symm).bijective
    (Iso.homCongr (Iso.refl _) e.symm).bijective (h R U hu hc hm (s+i)) ?_
  intro a
  change 𝟙 _ ≫ (restrictTo k hu ≫ a) ≫ e.inv =
    restrictTo k hu ≫ 𝟙 _ ≫ a ≫ e.inv
  erw [id_comp, id_comp, assoc]

variable {C : Type*} [Category C] {A B G H : C}

def Detect (G : C) (f : A ⟶ B) : Prop := Function.Bijective (fun a : G ⟶ A => a ≫ f)

lemma Detect.of_iso {f : A ⟶ B} (h : Detect G f) (e : H ≅ G) : Detect H f := by
  refine bijective_square (Iso.homCongr e (Iso.refl A)).bijective
    (Iso.homCongr e (Iso.refl B)).bijective h ?_
  intro x
  change e.inv ≫ (x ≫ f) ≫ 𝟙 _ = (e.inv ≫ x ≫ 𝟙 _) ≫ f
  rw [comp_id, comp_id, assoc]

lemma Detect.shifted [HasShift C ℤ] {f : A ⟶ B} (i : ℤ) (h : Detect (G⟦-i⟧) f) :
    Detect G (((shiftFunctor _ i).map f)) := by
  let e := (shiftEquiv' C (-i) i (neg_add_cancel _)).toAdjunction
  refine bijective_square (e.homEquiv G A).symm.bijective
    (e.homEquiv G B).symm.bijective h ?_
  intro x
  exact e.homEquiv_naturality_right_symm x f

lemma Detect.of_map {D : Type*} [Category D] {L : C ⥤ D} (hg : Universal L G)
    {f : A ⟶ B} (h : Detect (L.obj G) (L.map f)) : Detect G f := by
  exact bijective_square (hg _) (hg _) h (fun x => L.map_comp x f)

lemma small_precompose (A : C) (e : H ≅ G) (h : Small.{0} (G ⟶ A)) :
    Small.{0} (H ⟶ A) :=
  small_of_injective (Iso.homCongr e (Iso.refl A)).injective

lemma small_shift [HasShift C ℤ] (i : ℤ) (h : Small.{0} (G ⟶ A⟦-i⟧)) :
    Small.{0} (G⟦i⟧ ⟶ A) :=
  small_of_injective (β := G ⟶ A⟦-i⟧) ((shiftEquiv C i).toAdjunction.homEquiv G A).injective

variable {X : TopCat.{0}}

lemma stalk_detect {U : Opens X} {M N : DSh k X} (f : M ⟶ N) {x : X} (hx : x ∈ U)
    (hm : Function.Bijective (stalkClass M hx)) (hn : Function.Bijective (stalkClass N hx))
    (hd : Detect (basisD k U) f) : IsIso ((pointFunctor k x).map ((H₀ X k).map f)) := by
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  apply (Function.Bijective.of_comp_iff _ hm).mp
  have he : (fun t => (pointFunctor k x).map ((H₀ X k).map f) t) ∘ stalkClass M hx =
      stalkClass N hx ∘ (fun a => a ≫ f) :=
    funext fun a => (stalkClass_comp hx a f).symm
  exact (congrArg Function.Bijective he).mpr (hn.comp hd)

lemma detected_at_stalks {M N : DSh k X} (f : M ⟶ N)
    (h : ∀ i : ℤ, ∀ x : X, IsIso ((pointFunctor k x).map ((H₀ X k).map (((shiftFunctor _ i).map f))))) :
    IsIso f := by
  apply (DerivedCategory.isIso_iff (Sh k X) f).mpr
  intro i
  refine (NatIso.isIso_map_iff ((H₀ X k).isoShift i) f).mp ?_
  refine (TopCat.Presheaf.isIso_iff_stalkFunctor_map_iso ((H₀ X k).map (((shiftFunctor _ i).map f)))).mpr ?_
  exact h i

def basisFamily (k : Type) [CommRing k] (α : ι → Cov n) (c : ι → ℝ)
    (j : Region α c × ℤ) : DSh k (P α c) := (basisD k (down j.1))⟦j.2⟧

lemma poset_detect {M N : DSh k (P α c)} (f : M ⟶ N)
    (h : ∀ j, Detect (basisFamily k α c j) f) : IsIso f := by
  apply detected_at_stalks
  intro i x
  let R := Topology.WithLowerSet.ofLowerSet x
  have hx : x ∈ down R := le_refl R
  exact stalk_detect _ hx (at_down R) (at_down R) (Detect.shifted i (h (R,-i)))

def tubeIso (k : Type) [CommRing k] (R : Region α c) (i : ℤ) :
    (basisD k (tube R))⟦i⟧ ≅ (pull k α c v hv).obj (basisFamily k α c (R,i)) :=
  (shiftFunctor _ i).mapIso (eqToIso (congrArg (basisD k) (preimage_down v hv R).symm) ≪≫
    basisInverse k (regionMap α c v hv) (down R)) ≪≫
      ((inverseD k (regionMap α c v hv)).commShiftIso i).symm.app _

lemma space_detect {M N : DSh k (V n)} (hm : Regular α c M) (hn : Regular α c N)
    (f : M ⟶ N) (h : ∀ j, Detect ((pull k α c v hv).obj (basisFamily k α c j)) f) :
    IsIso f := by
  apply detected_at_stalks
  intro i x
  let R := upper α c v hv x
  have hx : x ∈ tube R := (mem_tube_iff v hv R x).mpr le_rfl
  exact stalk_detect _ hx (regular_stalk v hv (hm.shift i) x hx rfl)
    (regular_stalk v hv (hn.shift i) x hx rfl)
    (Detect.shifted i ((h (R,-i)).of_iso (tubeIso v hv k R (-i))))

lemma basis_small (j : Region α c × ℤ) (A : DSh k (P α c)) :
    Small.{0} (basisFamily k α c j ⟶ A) :=
  small_shift j.2 (small_of_injective (at_down (M := A⟦-j.2⟧) j.1).injective)

lemma tube_small (j : Region α c × ℤ) {F : DSh k (V n)} (h : Regular α c F) :
    Small.{0} ((pull k α c v hv).obj (basisFamily k α c j) ⟶ F) := by
  obtain ⟨x, hx⟩ := region_surjective v hv (c := c) (Topology.WithLowerSet.toLowerSet j.1)
  have e : j.1 = upper α c v hv x := (congrArg Topology.WithLowerSet.ofLowerSet hx).symm
  have ht : x ∈ tube j.1 := (mem_tube_iff v hv _ _).mpr e.ge
  exact small_precompose F (tubeIso v hv k j.1 j.2).symm (small_shift j.2
    (small_of_injective (regular_stalk v hv (h.shift (-j.2)) x ht (congrArg tube e)).injective))

lemma basis_universal (j : Region α c × ℤ) :
    Universal (pull k α c v hv) (basisFamily k α c j) :=
  Universal.shift (X := basisD k (down j.1)) (L := inverseD k (regionMap α c v hv))
    (fun M => principal_bijective v hv M j.1) j.2

lemma basis_finite (k : Type) [CommRing k] (j : Region α c × ℤ) :
    FiniteInput (basisFamily k α c j) :=
  (principal_finite k j.1).shift j.2

end Detection

/-
The resolution map is an isomorphism by detection on principal tubes.
For a target already pulled back, lift this isomorphism from the
universal source and detect the lift on the principal generators.
Thus every source on the poset is universal.
-/
section Descent
open Category

lemma is_detected {C : Type*} [Category C] {A B : C} (G : C) (f : A ⟶ B) [IsIso f] :
    Detect G f := by
  have e := (Iso.homCongr (Iso.refl G) (asIso f)).bijective
  change Function.Bijective (fun a : G ⟶ A => 𝟙 G ≫ a ≫ f) at e
  simp only [id_comp] at e
  exact e

lemma detect_post {C D : Type*} [Category C] [Category D] {L : C ⥤ D} {G X : C}
    (h : Universal L G) {F : D} {w : L.obj X ⟶ F}
    (hw : Function.Bijective (fun a : G ⟶ X => L.map a ≫ w)) : Detect (L.obj G) w :=
  (Function.Bijective.of_comp_iff _ (h X)).mp hw

set_option maxHeartbeats 1500000 in
lemma descent_universal (F : DSh k (V n)) (h : Regular α c F) :
    ∃ M : DSh k (P α c), Universal (pull k α c v hv) M ∧
      Nonempty ((pull k α c v hv).obj M ≅ F) := by
  letI := sheaf_sums (P α c) k
  let L := inverseD k (regionMap α c v hv)
  have hg (j : Region α c × ℤ) : Universal L (basisFamily k α c j) :=
    basis_universal v hv _
  obtain ⟨M, w, hu, hw⟩ := resolve (L := L) (G := basisFamily k α c) (F := F)
    (inverse_sums _ _) hg basis_small (basis_finite k) (fun j => tube_small v hv j h)
  have hi : IsIso w := space_detect v hv (pull_regular v hv M) h w
    (fun j => detect_post (hg j) (hw j))
  exact ⟨M, hu, ⟨@asIso _ _ _ _ w hi⟩⟩

lemma descent (F : DSh k (V n)) (h : Regular α c F) :
    ∃ M : DSh k (P α c), Nonempty ((pull k α c v hv).obj M ≅ F) := by
  obtain ⟨M, _, e⟩ := descent_universal v hv F h
  exact ⟨M, e⟩

lemma region_universal (X : DSh k (P α c)) : Universal (pull k α c v hv) X := by
  let L := pull k α c v hv
  obtain ⟨M, hm, ⟨e⟩⟩ := descent_universal v hv _ (pull_regular v hv X)
  obtain ⟨f, hf⟩ := (hm X).surjective e.hom
  change L.map f = e.hom at hf
  have hi : IsIso (L.map f) := hf.symm ▸ e.isIso_hom
  have hf' : IsIso f := poset_detect f
    (fun j => Detect.of_map (basis_universal v hv j) (is_detected _ (L.map f)))
  exact universal_congr (asIso f) hm

lemma region_full : (pull k α c v hv).Full :=
  ⟨fun {X Y} => (region_universal v hv X Y).surjective⟩

lemma region_faithful : (pull k α c v hv).Faithful :=
  ⟨fun {X Y} => (region_universal v hv X Y).injective⟩

end Descent

theorem region_criterion
    (hfull : (pull k α c v hv).Full) (hfaithful : (pull k α c v hv).Faithful)
    (hdescent : ∀ F : DSh k (V n), Regular α c F →
      ∃ M : DSh k (P α c), Nonempty ((pull k α c v hv).obj M ≅ F))
    (F : DSh k (V n)) :
    (∀ p ∈ SS F, p.2 ≠ 0 → p ∈ Lam α c) ↔
      ∃ M : DSh k (P α c), CrossingExact M ∧ Nonempty ((pull k α c v hv).obj M ≅ F) := by
  letI := hfull
  letI := hfaithful
  constructor
  · intro h
    obtain ⟨M, ⟨e⟩⟩ := hdescent F (((support_criterion v hv F).mp h).1)
    exact ⟨M, (cross_pull_iff v hv M).mp
      (cross_of_allowed v hv (pull_regular v hv M) ((allowed_iso e).mpr h)), ⟨e⟩⟩
  · rintro ⟨M, hM, ⟨e⟩⟩
    exact (allowed_iso e).mp ((support_criterion v hv _).mpr
      ⟨pull_regular v hv M, (cross_pull_iff v hv M).mpr hM⟩)

end ArrangementProof
end

open ArrangementProof

theorem OMA.solution : type_of% @OMA.S_mo_370900.main := by
  intro k inst n ι fin α c v hv
  have hfull : (pull k α c v hv).Full := region_full v hv
  have hfaithful : (pull k α c v hv).Faithful := region_faithful v hv
  have hdesc : ∀ F : DSh k (V n), Regular α c F →
      ∃ M : DSh k (P α c), Nonempty ((pull k α c v hv).obj M ≅ F) := descent v hv
  exact ⟨hfull, hfaithful, region_criterion v hv hfull hfaithful hdesc⟩
