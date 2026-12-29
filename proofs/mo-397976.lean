import OMAStatements.S_mo_397976

open AlgebraicGeometry CategoryTheory

namespace OMA.Contraction

variable {X Y Z : Scheme.{0}}

/-- 在整闭点，邻域上整的有理函数属于该点的局部环。 -/
private lemma germ_of_integral [AlgebraicGeometry.IsIntegral Y]
    {q y : Y} (hy : y = genericPoint Y) (h : y ⤳ q)
    (hn : IsIntegrallyClosed (Y.presheaf.stalk q))
    {U : Y.Opens} (hq : q ∈ U) (v : Y.presheaf.stalk y)
    (hv : (Y.presheaf.germ U y (h.mem_open U.isOpen hq)).hom.IsIntegralElem v) :
    ∃ a : Y.presheaf.stalk q, Y.presheaf.stalkSpecializes h a = v := by
  subst y
  rw [← Y.presheaf.germ_stalkSpecializes hq h, CommRingCat.hom_comp] at hv
  exact (isIntegrallyClosed_iff Y.functionField).mp hn hv.of_comp

section Integral

variable [AlgebraicGeometry.IsIntegral X]

/-- 若截面在泛点等于 a 的拉回，则它在 q 上方任意点的可逆性都由 a 决定。 -/
private lemma unit_over_fiber (f : X ⟶ Y) {q : Y} {U : Y.Opens} (hq : q ∈ U)
    (s : Γ(X, f ⁻¹ᵁ U)) (a : Y.presheaf.stalk q) (h : f (genericPoint X) ⤳ q)
    (he : f.stalkMap (genericPoint X) (Y.presheaf.stalkSpecializes h a) =
      X.presheaf.germ (f ⁻¹ᵁ U) (genericPoint X) (h.mem_open U.isOpen hq) s)
    (x : X) (hx : f x = q) : x ∈ X.basicOpen s ↔ IsUnit a := by
  subst q
  have hstalk : f.stalkMap x a = X.presheaf.germ (f ⁻¹ᵁ U) x hq s := by
    apply IsFractionRing.injective (X.presheaf.stalk x) X.functionField
    change X.presheaf.stalkSpecializes (genericPoint_specializes x) (f.stalkMap x a) =
      X.presheaf.stalkSpecializes (genericPoint_specializes x) _
    have hxU : x ∈ f ⁻¹ᵁ U := hq
    refine (f.stalkSpecializes_stalkMap_apply _ x (genericPoint_specializes x) a).symm.trans
      (he.trans ?_)
    exact (congrArg (fun t : Γ(X, f ⁻¹ᵁ U) ⟶ X.functionField => t s)
      (X.presheaf.germ_stalkSpecializes hxU (genericPoint_specializes x))).symm
  rw [X.mem_basicOpen s x hq, ← hstalk]
  exact isUnit_map_iff (f.stalkMap x).hom a

variable [AlgebraicGeometry.IsIntegral Y]

/-- 对双有理态射，在目标的整闭点上，整截面的基本开集不能分开纤维中的点。 -/
private lemma basicOpen_on_fiber (f : X ⟶ Y)
    (hg : f (genericPoint X) = genericPoint Y) (hi : IsIso (f.stalkMap (genericPoint X)))
    {q : Y} (hn : IsIntegrallyClosed (Y.presheaf.stalk q))
    {U : Y.Opens} (hq : q ∈ U) (s : Γ(X, f ⁻¹ᵁ U)) (hs : (f.app U).hom.IsIntegralElem s)
    {p r : X} (hp : f p = q) (hr : f r = q) :
    p ∈ X.basicOpen s ↔ r ∈ X.basicOpen s := by
  have h : f (genericPoint X) ⤳ q := hg.symm ▸ genericPoint_specializes q
  have hm := h.mem_open U.isOpen hq
  have hb := ConcreteCategory.bijective_of_isIso (f.stalkMap (genericPoint X))
  obtain ⟨v, hv⟩ := hb.surjective (X.presheaf.germ (f ⁻¹ᵁ U) (genericPoint X) hm s)
  have hv' : (Y.presheaf.germ U (f (genericPoint X)) hm).hom.IsIntegralElem v := by
    apply RingHom.IsIntegralElem.of_map (g := (f.stalkMap (genericPoint X)).hom) hb.injective
    rw [← CommRingCat.hom_comp, f.germ_stalkMap, CommRingCat.hom_comp]
    change RingHom.IsIntegralElem _ (f.stalkMap (genericPoint X) v)
    rw [hv]
    exact hs.map _
  obtain ⟨a, ha⟩ := germ_of_integral hg h hn hq v hv'
  rw [← ha] at hv
  exact (unit_over_fiber f hq s a h hv p hp).trans (unit_over_fiber f hq s a h hv r hr).symm

/-- 经过任意整态射的分解，在整闭点的纤维上只有一个中间像。 -/
private lemma same_image (f : X ⟶ Y)
    (hg : f (genericPoint X) = genericPoint Y) (hi : IsIso (f.stalkMap (genericPoint X)))
    {q : Y} (hn : IsIntegrallyClosed (Y.presheaf.stalk q))
    {p r : X} (hp : f p = q) (hr : f r = q)
    (g : X ⟶ Z) (k : Z ⟶ Y) [IsIntegralHom k] (fac : g ≫ k = f) :
    g p = g r := by
  subst f
  obtain ⟨_, ⟨U, hU, rfl⟩, hq, -⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ q) isOpen_univ
  have transfer (x y : X) (hx : (g ≫ k) x = q) (hy : (g ≫ k) y = q) :
      g y ⤳ g x := by
    apply specializes_iff_forall_open.mpr
    intro V hV hxV
    have hxU : g x ∈ k ⁻¹ᵁ U := show (g ≫ k) x ∈ U by rwa [hx]
    obtain ⟨s, hs, hxs⟩ := (hU.preimage k).exists_basicOpen_le
      (V := ⟨V, hV⟩) ⟨g x, hxV⟩ hxU
    have ht := basicOpen_on_fiber (g ≫ k) hg hi hn hq (g.app _ s)
      ((k.isIntegral_app U hU s).map (g.app _).hom) hx hy
    have eq := g.preimage_basicOpen s
    exact hs (eq.ge (ht.mp (eq.le (show x ∈ g ⁻¹ᵁ Z.basicOpen s from hxs))))
  exact ((transfer r p hr hp).antisymm (transfer p r hp hr)).eq

end Integral

/-- 纤维的孤立点是拟有限点。 -/
private lemma isolated_quasiFinite (f : X ⟶ Y) [LocallyOfFiniteType f]
    {C : Set X} {p : X} (hc : IsClosed C) (hp : p ∉ C)
    (hf : f ⁻¹' {f p} = insert p C) : f.QuasiFiniteAt p := by
  rw [Scheme.Hom.quasiFiniteAt_iff_isOpen_singleton_asFiber,
    ← (f.fiberHomeo (f p)).isOpen_image, Set.image_singleton]
  simp only [Scheme.Hom.asFiber, Homeomorph.apply_symm_apply]
  have he : ({⟨p, rfl⟩} : Set (f ⁻¹' {f p})) = Subtype.val ⁻¹' Cᶜ := by
    ext x
    change x = ⟨p, rfl⟩ ↔ x.val ∉ C
    have hx : x.val ∈ insert p C := hf ▸ x.property
    rw [Subtype.ext_iff]
    exact ⟨fun h => h.symm ▸ hp, fun h => hx.resolve_right h⟩
  rw [he]
  exact hc.isOpen_compl.preimage continuous_subtype_val

/-- Zariski 主定理保证拟有限点在相对正规化中的像没有第二个原像。 -/
private lemma unique_above (f : X ⟶ Y) [LocallyOfFiniteType f] [IsSeparated f] [QuasiCompact f]
    {p r : X} (hp : f.QuasiFiniteAt p) (he : f.toNormalization p = f.toNormalization r) :
    p = r := by
  obtain ⟨V, hpV, hi⟩ := f.exists_mem_and_isIso_morphismRestrict_toNormalization p hp
  have hrV : f.toNormalization r ∈ V := he ▸ hpV
  let a : f.toNormalization ⁻¹ᵁ V := ⟨p, hpV⟩
  let b : f.toNormalization ⁻¹ᵁ V := ⟨r, hrV⟩
  have hab : a = b := by
    apply (f.toNormalization ∣_ V).injective
    apply Subtype.ext
    exact (morphismRestrict_base_coe f.toNormalization V a).trans
      (he.trans (morphismRestrict_base_coe f.toNormalization V b).symm)
  exact congrArg Subtype.val hab

end OMA.Contraction

open OMA.Contraction in
theorem OMA.solution : type_of% @OMA.S_mo_397976.main := by
  intro X Y hX hY f hft hsep hqc hg hi q C p hc hne hpc hf hn
  obtain ⟨r, hr⟩ := hne
  have hpq : f p = q := show p ∈ f ⁻¹' {q} by rw [hf]; exact Set.mem_insert _ _
  have hrq : f r = q := show r ∈ f ⁻¹' {q} by rw [hf]; exact Set.mem_insert_of_mem _ hr
  have hfin := isolated_quasiFinite f hc hpc (by rw [hpq, hf])
  have he := same_image f hg hi hn hpq hrq f.toNormalization f.fromNormalization
    f.toNormalization_fromNormalization
  exact hpc ((unique_above f hfin he).symm ▸ hr)
