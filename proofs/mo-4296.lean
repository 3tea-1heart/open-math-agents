import OMAStatements.S_mo_4296

open CategoryTheory

namespace OMA.S_mo_4296

abbrev Circle := SingleObj (Multiplicative ℤ)

section Monodromy

variable (H : Type) [Group H]

/-- 共轭元给出两个绕行函子之间的自然变换。 -/
def winding : Conjugation H ⥤ (Circle ⥤ SingleObj H) where
  obj X := (zpowersHom H X.back).toFunctor
  map {X Y} f := SingleObj.natTrans (ConjAct.ofConjAct f.val) (by
    intro n
    have h : SemiconjBy (ConjAct.ofConjAct f.val) X.back Y.back :=
      mul_inv_eq_iff_eq_mul.mp f.property
    exact h.zpow_right n.toAdd)
  map_id _ := by apply NatTrans.ext; rfl
  map_comp _ _ := by apply NatTrans.ext; rfl

instance : (winding H).Faithful where
  map_injective := by
    intro X Y f g h
    apply Subtype.ext
    exact congrArg (fun t => t.app (SingleObj.star _)) h

instance : (winding H).Full where
  map_surjective := by
    intro X Y u
    let a : H := u.app (SingleObj.star _)
    have ha : a * X.back = Y.back * a := by
      have h := u.naturality (SingleObj.toEnd (Multiplicative ℤ) (Multiplicative.ofAdd 1))
      change a * X.back ^ (1 : ℤ) = Y.back ^ (1 : ℤ) * a at h
      simpa only [zpow_one] using h
    have hc : a * X.back * a⁻¹ = Y.back := mul_inv_eq_iff_eq_mul.mpr ha
    refine ⟨⟨ConjAct.toConjAct a, hc⟩, ?_⟩
    apply NatTrans.ext
    funext j
    cases j
    rfl

instance : (winding H).EssSurj where
  mem_essImage F := by
    obtain ⟨h, rfl⟩ := (SingleObj.mapHom (Multiplicative ℤ) H).surjective F
    obtain ⟨x, rfl⟩ := (zpowersHom H).surjective h
    exact ⟨ActionCategory.objEquiv (ConjAct H) H x, ⟨Iso.refl _⟩⟩

end Monodromy

variable {G : Type} [Group G] (B K : Subgroup G)

abbrev Segment := Comma K.subtype.toFunctor B.subtype.toFunctor

def transport (g : G) : Segment B K :=
  ⟨SingleObj.star K, SingleObj.star B, g⟩

/-- 区间态射的方块条件为 yk = bx，因此 b 唯一确定 k。 -/
lemma square {X Y : Segment B K} (f : X ⟶ Y) :
    (Y.hom : G) * (f.left : K).val = (f.right : B).val * (X.hom : G) :=
  f.w

lemma right_ext {X Y : Segment B K} (f g : X ⟶ Y) (h : f.right = g.right) : f = g := by
  apply Comma.hom_ext f g _ h
  apply Subtype.ext
  apply mul_left_cancel (a := (Y.hom : G))
  rw [square B K f, square B K g, h]

def atTransport (g : G) : SingleObj (isotropy B K g) ⥤ Segment B K where
  obj _ := transport B K g
  map f :=
    let a : isotropy B K g := f
    { left := (⟨g⁻¹ * a.val * g, a.property.2⟩ : K)
      right := (⟨a.val, a.property.1⟩ : B)
      w := by
        change g * (g⁻¹ * a.val * g) = a.val * g
        rw [← mul_assoc, mul_inv_cancel_left] }
  map_id _ := right_ext B K _ _ rfl
  map_comp _ _ := right_ext B K _ _ rfl

instance (g : G) : (atTransport B K g).Faithful where
  map_injective := by
    intro X Y f h he
    apply Subtype.ext
    exact congrArg (fun t => (t.right : B).val) he

instance (g : G) : (atTransport B K g).Full where
  map_surjective := by
    intro X Y f
    have hw : g * (f.left : K).val = (f.right : B).val * g := square B K f
    have hk : g⁻¹ * (f.right : B).val * g ∈ K := by
      rw [mul_assoc, ← hw, inv_mul_cancel_left]
      exact (f.left : K).property
    let a : isotropy B K g := ⟨(f.right : B).val, (f.right : B).property, hk⟩
    exact ⟨a, right_ext B K _ _ rfl⟩

lemma transport_class {X Y : Segment B K} (f : X ⟶ Y) :
    DoubleCoset.mk B K (X.hom : G) = DoubleCoset.mk B K (Y.hom : G) := by
  apply (DoubleCoset.eq B K _ _).mpr
  refine ⟨(f.right : B).val, (f.right : B).property,
    (f.left : K).val⁻¹, K.inv_mem (f.left : K).property, ?_⟩
  rw [← square B K f, mul_inv_cancel_right]

lemma transport_cover (X : Segment B K) :
    (atTransport B K (DoubleCoset.mk B K (X.hom : G)).out).essImage X := by
  let q := DoubleCoset.mk B K (X.hom : G)
  obtain ⟨b, hb, k, hk, h⟩ := (DoubleCoset.eq B K q.out (X.hom : G)).mp
    (DoubleCoset.out_eq' B K q)
  refine ⟨SingleObj.star _, ⟨Comma.isoMk (asIso (⟨k⁻¹, K.inv_mem hk⟩ : K))
    (asIso (⟨b, hb⟩ : B)) ?_⟩⟩
  change (X.hom : G) * k⁻¹ = b * q.out
  rw [h, mul_inv_cancel_right]

abbrev sector (g : G) : Conjugation (isotropy B K g) ⥤ (Circle ⥤ Segment B K) :=
  winding (isotropy B K g) ⋙ (Functor.whiskeringRight Circle _ _).obj (atTransport B K g)

abbrev Pieces :=
  Σ q : DoubleCoset.Quotient (B : Set G) K, Conjugation (isotropy B K q.out)

noncomputable def assemble : Pieces B K ⥤ (Circle ⥤ Segment B K) :=
  CategoryTheory.Sigma.desc (fun q => sector B K q.out)

instance : (assemble B K).Faithful where
  map_injective := by
    rintro ⟨q, X⟩ ⟨_, Y⟩ ⟨f⟩ ⟨g⟩ h
    have he : f = g := (sector B K q.out).map_injective h
    cases he
    rfl

instance : (assemble B K).Full where
  map_surjective := by
    rintro ⟨q, X⟩ ⟨r, Y⟩ f
    have h : DoubleCoset.mk B K q.out = DoubleCoset.mk B K r.out :=
      transport_class B K (f.app (SingleObj.star _))
    rw [DoubleCoset.out_eq', DoubleCoset.out_eq'] at h
    subst r
    obtain ⟨a, ha⟩ := (sector B K q.out).map_surjective (X := X) (Y := Y) f
    exact ⟨CategoryTheory.Sigma.SigmaHom.mk a, ha⟩

/-- 圆周群胚只有一个对象，整个函子都能提升至同一个双陪集分支。 -/
instance : (assemble B K).EssSurj where
  mem_essImage F := by
    let q := DoubleCoset.mk B K ((F.obj (SingleObj.star _)).hom : G)
    let A := atTransport B K q.out
    have h : ∀ j, A.essImage (F.obj j) := by
      rintro ⟨⟩
      exact transport_cover B K _
    have lifted : (sector B K q.out).essImage F := by
      unfold sector
      apply Functor.essImage_comp_apply_of_essSurj.mpr
      exact ⟨Functor.essImage.liftFunctor F A h,
        ⟨Functor.essImage.liftFunctorCompIso F A h⟩⟩
    obtain ⟨x, hx⟩ := lifted
    exact ⟨⟨q, x⟩, hx⟩

end OMA.S_mo_4296

open OMA.S_mo_4296 in
theorem OMA.solution : type_of% @OMA.S_mo_4296.main := by
  intro G _ B K
  have : (assemble B K).IsEquivalence := {}
  exact ⟨(assemble B K).asEquivalence, fun _ => ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩⟩
