import OMAStatements.S_mo_473527
import Mathlib
-- Credit: @pankajarm

namespace OMA.X473527
open OMA.S_mo_473527

theorem castHeq {C : SmallCat} {a b a' b' : C.Obj} {ha : a = a'} {hb : b = b'}
    {f : C.Hom a b} : HEq (C.castHom ha hb f) f := by
  subst_vars; rfl

theorem compHeq {C : SmallCat} {a b c a' b' c' : C.Obj} (ha : a = a') (hb : b = b')
    (hc : c = c') {g : C.Hom b c} {g' : C.Hom b' c'} {f : C.Hom a b} {f' : C.Hom a' b'}
    (hg : HEq g g') (hf : HEq f f') : HEq (C.comp g f) (C.comp g' f') := by
  subst_vars; rfl

theorem mapHeq {C D : SmallCat} (G : SmallFunctor C D) {a b a' b' : C.Obj} (ha : a = a')
    (hb : b = b') {u : C.Hom a b} {u' : C.Hom a' b'} (h : HEq u u') :
    HEq (G.map u) (G.map u') := by
  subst_vars; rfl

theorem idHeq {C : SmallCat} {a b : C.Obj} (h : a = b) : HEq (C.id a) (C.id b) := by
  subst h; rfl

def strictEquiv {K : StrictTwoCat} (X : K.Obj) (F : TwoPresheaf K) (x y : (F.obj X).Obj) :
    StrictMod (yonStrict X F x) (yonStrict X F y) ≃ (F.obj X).Hom x y where
  toFun m := (F.obj X).castHom (F.map1_id_obj X x) (F.map1_id_obj X y) (m.comp X (K.id1 X))
  invFun u := ⟨fun _ f => (F.map1 f).map u, fun _ _ _ θ => (F.map2_nat θ u).symm, fun f g =>
    eq_of_heq (castHeq.trans ((heq_of_eq (F.map1_comp_map g f u)).symm.trans castHeq))⟩
  left_inv m := by
    cases m with | mk c n h
    dsimp only
    congr 1
    funext A f
    exact eq_of_heq ((mapHeq (F.map1 f) (F.map1_id_obj X x).symm (F.map1_id_obj X y).symm
      castHeq).trans ((castHeq.symm.trans (heq_of_eq (h f (K.id1 X)))).trans
      (congr_arg_heq (c A) (K.id1_comp1 f))))
  right_inv u := F.map1_id_map X u

def laxOf {K : StrictTwoCat} (X : K.Obj) (F : TwoPresheaf K) (x : (F.obj X).Obj)
    (α : LaxNatTrans (yonedaObj K X) F) (u : (F.obj X).Hom x ((α.comp X).obj (K.id1 X))) :
    LaxMod (yonLax X F x) α where
  comp A f := (F.obj A).castHom rfl (congrArg (α.comp A).obj (K.id1_comp1 f))
    ((F.obj A).comp (α.nat f (K.id1 X)) ((F.map1 f).map u))
  nat := by
    intro A f f' θ
    apply eq_of_heq
    refine (compHeq rfl rfl (congrArg (α.comp A).obj (K.id1_comp1 f')).symm
      castHeq HEq.rfl).trans ?_
    refine HEq.trans (heq_of_eq ?_) (compHeq rfl
      (congrArg (α.comp A).obj (K.id1_comp1 f)) (congrArg (α.comp A).obj (K.id1_comp1 f'))
      (mapHeq (α.comp A) (K.id1_comp1 f) (K.id1_comp1 f')
        (castHeq.symm.trans (heq_of_eq (K.whiskerLeft_id1 θ))))
      castHeq.symm)
    erw [(F.obj A).assoc, ← F.map2_nat θ u, ← (F.obj A).assoc, ← α.nat_map2 θ (K.id1 X),
      (F.obj A).assoc]
  mod_coh := by
    intro A B f g
    apply eq_of_heq
    refine ((compHeq (F.map1_comp_obj g f x).symm rfl
      (congrArg (α.comp A).obj (K.id1_comp1 (K.comp1 g f))).symm castHeq
      ((castHeq (ha := rfl)).trans (idHeq (F.map1_comp_obj g f x).symm))).trans
      (heq_of_eq ((F.obj A).comp_id _))).trans (HEq.symm ?_)
    refine (compHeq rfl
      (congrArg (F.map1 f).obj (congrArg (α.comp B).obj (K.id1_comp1 g))).symm
      (congrArg (fun g' => (α.comp A).obj (K.comp1 g' f)) (K.id1_comp1 g)).symm
      (congr_arg_heq (α.nat f) (K.id1_comp1 g).symm)
      (mapHeq (F.map1 f) rfl (congrArg (α.comp B).obj (K.id1_comp1 g)).symm castHeq)).trans ?_
    erw [(F.map1 f).map_comp, ← (F.obj A).assoc]
    exact compHeq (F.map1_comp_obj g f x).symm
      (F.map1_comp_obj g f ((α.comp X).obj (K.id1 X))).symm
      (congrArg (α.comp A).obj ((yonedaObj K X).map1_comp_obj g f (K.id1 X))).symm
      ((heq_of_eq (α.nat_comp g f (K.id1 X))).symm.trans castHeq)
      ((heq_of_eq (F.map1_comp_map g f u)).symm.trans castHeq)

def laxEquiv {K : StrictTwoCat} (X : K.Obj) (F : TwoPresheaf K) (x : (F.obj X).Obj)
    (α : LaxNatTrans (yonedaObj K X) F) :
    LaxMod (yonLax X F x) α ≃ (F.obj X).Hom x ((α.comp X).obj (K.id1 X)) where
  toFun m := (F.obj X).castHom (F.map1_id_obj X x) rfl (m.comp X (K.id1 X))
  invFun u := laxOf X F x α u
  left_inv m := by
    cases m with | mk c n h
    dsimp only [laxOf]
    congr 1
    funext A f
    refine eq_of_heq (castHeq.trans ?_)
    refine (compHeq (congrArg (F.map1 f).obj (F.map1_id_obj X x)).symm rfl rfl
      HEq.rfl (mapHeq (F.map1 f) (F.map1_id_obj X x).symm rfl castHeq)).trans ?_
    refine (heq_of_eq (h f (K.id1 X)).symm).trans ?_
    refine ((compHeq (F.map1_comp_obj (K.id1 X) f x).symm rfl rfl HEq.rfl
      ((castHeq (ha := rfl)).trans (idHeq (F.map1_comp_obj (K.id1 X) f x).symm))).trans
      (heq_of_eq ((F.obj A).comp_id _))).trans ?_
    exact congr_arg_heq (c A) (K.id1_comp1 f)
  right_inv u := by
    dsimp only [laxOf]
    exact eq_of_heq (castHeq.trans (castHeq.trans ((compHeq (F.map1_id_obj X x)
    (F.map1_id_obj X _) (congrArg (α.comp X).obj (K.id1_comp1 (K.id1 X)))
    (castHeq.symm.trans (heq_of_eq (α.nat_id X (K.id1 X))))
    (castHeq.symm.trans (heq_of_eq (F.map1_id_map X u)))).trans
    (heq_of_eq ((F.obj X).id_comp u)))))

def colaxOf {K : StrictTwoCat} (X : K.Obj) (F : TwoPresheaf K) (x : (F.obj X).Obj)
    (α : ColaxNatTrans (yonedaObj K X) F) (u : (F.obj X).Hom ((α.comp X).obj (K.id1 X)) x) :
    ColaxMod α (yonColax X F x) where
  comp A f := (F.obj A).castHom (congrArg (α.comp A).obj (K.id1_comp1 f)) rfl
    ((F.obj A).comp ((F.map1 f).map u) (α.nat f (K.id1 X)))
  nat := by
    intro A f f' θ
    apply eq_of_heq
    refine (compHeq (congrArg (α.comp A).obj (K.id1_comp1 f)).symm
      (congrArg (α.comp A).obj (K.id1_comp1 f')).symm rfl castHeq
      (mapHeq (α.comp A) (K.id1_comp1 f).symm (K.id1_comp1 f').symm
        ((heq_of_eq (K.whiskerLeft_id1 θ)).symm.trans castHeq))).trans ?_
    refine HEq.trans (heq_of_eq ?_) (compHeq (congrArg (α.comp A).obj (K.id1_comp1 f)).symm
      rfl rfl HEq.rfl castHeq).symm
    erw [(F.obj A).assoc, ← α.nat_map2 θ (K.id1 X), ← (F.obj A).assoc, ← F.map2_nat θ u,
      (F.obj A).assoc]
    rfl
  mod_coh := by
    intro A B f g
    apply eq_of_heq
    refine HEq.trans ?_ ((compHeq (congrArg (α.comp A).obj (K.id1_comp1 (K.comp1 g f))).symm rfl
      (F.map1_comp_obj g f x).symm ((castHeq (hb := rfl)).trans (idHeq (F.map1_comp_obj g f x).symm))
      castHeq).trans (heq_of_eq ((F.obj A).id_comp _))).symm
    refine (compHeq (congrArg (fun g' => (α.comp A).obj (K.comp1 g' f)) (K.id1_comp1 g)).symm
      (congrArg (F.map1 f).obj (congrArg (α.comp B).obj (K.id1_comp1 g))).symm rfl
      (mapHeq (F.map1 f) (congrArg (α.comp B).obj (K.id1_comp1 g)).symm rfl castHeq)
      (congr_arg_heq (α.nat f) (K.id1_comp1 g).symm)).trans ?_
    erw [(F.map1 f).map_comp, (F.obj A).assoc]
    exact compHeq (congrArg (α.comp A).obj ((yonedaObj K X).map1_comp_obj g f (K.id1 X))).symm
      (F.map1_comp_obj g f ((α.comp X).obj (K.id1 X))).symm (F.map1_comp_obj g f x).symm
      ((heq_of_eq (F.map1_comp_map g f u)).symm.trans castHeq)
      ((heq_of_eq (α.nat_comp g f (K.id1 X))).symm.trans castHeq)

def colaxEquiv {K : StrictTwoCat} (X : K.Obj) (F : TwoPresheaf K)
    (α : ColaxNatTrans (yonedaObj K X) F) (x : (F.obj X).Obj) :
    ColaxMod α (yonColax X F x) ≃ (F.obj X).Hom ((α.comp X).obj (K.id1 X)) x where
  toFun m := (F.obj X).castHom rfl (F.map1_id_obj X x) (m.comp X (K.id1 X))
  invFun u := colaxOf X F x α u
  left_inv m := by
    cases m with | mk c n h
    dsimp only [colaxOf]
    congr 1
    funext A f
    refine eq_of_heq (castHeq.trans ?_)
    refine (compHeq rfl rfl (congrArg (F.map1 f).obj (F.map1_id_obj X x)).symm
      (mapHeq (F.map1 f) rfl (F.map1_id_obj X x).symm castHeq) HEq.rfl).trans ?_
    refine (heq_of_eq (h f (K.id1 X))).trans ?_
    refine ((compHeq rfl rfl (F.map1_comp_obj (K.id1 X) f x).symm
      ((castHeq (hb := rfl)).trans (idHeq (F.map1_comp_obj (K.id1 X) f x).symm)) HEq.rfl).trans
      (heq_of_eq ((F.obj A).id_comp _))).trans ?_
    exact congr_arg_heq (c A) (K.id1_comp1 f)
  right_inv u := by
    dsimp only [colaxOf]
    exact eq_of_heq (castHeq.trans (castHeq.trans ((compHeq
    (congrArg (α.comp X).obj (K.id1_comp1 (K.id1 X))) (F.map1_id_obj X _) (F.map1_id_obj X x)
    (castHeq.symm.trans (heq_of_eq (F.map1_id_map X u)))
    (castHeq.symm.trans (heq_of_eq (α.nat_id X (K.id1 X))))).trans
    (heq_of_eq ((F.obj X).comp_id u)))))

theorem isoConj {C : SmallCat} {a b c d : C.Obj} {n : C.Hom a b} {i : C.Hom b a}
    {n' : C.Hom c d} {i' : C.Hom d c} {m : C.Hom a c} {w : C.Hom b d}
    (h1 : C.comp n i = C.id b) (h2 : C.comp i' n' = C.id c)
    (h : C.comp w n = C.comp n' m) : C.comp i' w = C.comp m i := by
  rw [← C.id_comp (C.comp m i), ← h2, C.assoc, ← C.assoc n', ← h, C.assoc, h1, C.comp_id]

def isoOf {K : StrictTwoCat} {F G : TwoPresheaf K} {α β : PseudoNatTrans F G}
    (m : LaxMod α.toLaxNatTrans β.toLaxNatTrans)
    (i : ∀ A x, (G.obj A).Hom ((β.comp A).obj x) ((α.comp A).obj x))
    (h1 : ∀ A x, (G.obj A).comp (i A x) (m.comp A x) = (G.obj A).id _)
    (h2 : ∀ A x, (G.obj A).comp (m.comp A x) (i A x) = (G.obj A).id _) : PseudoModIso α β :=
  ⟨m, ⟨i, fun A _ _ u => isoConj (h2 A _) (h1 A _) (m.nat A u).symm,
    fun f x => isoConj (by rw [← (G.map1 f).map_comp, h2, (G.map1 f).map_id]) (h1 _ _)
      (m.mod_coh f x).symm⟩, h1, h2⟩

def pseudoIso {K : StrictTwoCat} (X : K.Obj) (F : TwoPresheaf K)
    (α : PseudoNatTrans (yonedaObj K X) F) :
    PseudoModIso (yonPseudo X F ((α.comp X).obj (K.id1 X))) α :=
  isoOf (laxOf X F _ α.toLaxNatTrans ((F.obj X).id _))
    (fun A f => (F.obj A).castHom (congrArg (α.comp A).obj (K.id1_comp1 f)) rfl
      (α.natInv f (K.id1 X)))
    (fun A f => by
      refine eq_of_heq ((compHeq rfl (congrArg (α.comp A).obj (K.id1_comp1 f)).symm rfl
        castHeq (castHeq (ha := rfl))).trans ?_)
      erw [(F.map1 f).map_id, (F.obj A).comp_id, α.nat_inv_left]
      rfl)
    (fun A f => by
      refine eq_of_heq ((compHeq (congrArg (α.comp A).obj (K.id1_comp1 f)).symm rfl
        (congrArg (α.comp A).obj (K.id1_comp1 f)).symm (castHeq (ha := rfl)) castHeq).trans ?_)
      erw [(F.map1 f).map_id, (F.obj A).comp_id, α.nat_inv_right]
      exact idHeq (congrArg (α.comp A).obj (K.id1_comp1 f)))

theorem wsub {A B : Bool} {f g : W1 A B} (u v : W2 f g) : u = v := by
  cases A <;> cases B <;> cases f <;> cases g <;> first | rfl | cases u

abbrev yT : TwoPresheaf walkingTwoCell := yonedaObj walkingTwoCell true

def compB (b : Bool) : (A : Bool) → SmallFunctor (yT.obj A) (yT.obj A)
  | false => ⟨fun _ => b, fun _ => w2Id (A := false) (B := true) b, fun _ => wsub _ _,
      fun _ _ => wsub _ _⟩
  | true => ⟨fun x => x, fun u => u, fun _ => rfl, fun _ _ => rfl⟩

def laxBad : LaxNatTrans yT yT :=
  ⟨compB true, fun {A B} f _ => by cases A <;> cases B <;> cases f <;> exact (),
    fun _ _ _ _ => wsub _ _, fun _ _ => wsub _ _, fun _ _ => wsub _ _, fun _ _ _ => wsub _ _⟩

def colaxBad : ColaxNatTrans yT yT :=
  ⟨compB false, fun {A B} f _ => by cases A <;> cases B <;> cases f <;> exact (),
    fun _ _ _ _ => wsub _ _, fun _ _ => wsub _ _, fun _ _ => wsub _ _, fun _ _ _ => wsub _ _⟩

def walkIso (α : PseudoNatTrans yT yT) : PseudoModIso (strictToPseudo (idStrictNat yT)) α :=
  ⟨⟨fun A x => by cases A; exacts [α.nat (A := false) (B := true) x (), ()],
      fun _ _ _ _ => wsub _ _, fun _ _ => wsub _ _⟩,
    ⟨fun A x => by cases A; exacts [α.natInv (A := false) (B := true) x (), ()],
      fun _ _ _ _ => wsub _ _, fun _ _ => wsub _ _⟩,
    fun _ _ => wsub _ _, fun _ _ => wsub _ _⟩

end OMA.X473527

theorem OMA.solution : type_of% @OMA.S_mo_473527.main := by
  refine ⟨fun K X F => ⟨fun _ => rfl, fun α A f => ?_,
    fun x y => ⟨OMA.X473527.strictEquiv X F x y⟩⟩,
    fun K X F α => ⟨OMA.X473527.pseudoIso X F α⟩,
    fun K X F x α => ⟨OMA.X473527.laxEquiv X F x α⟩,
    fun K X F α x => ⟨OMA.X473527.colaxEquiv X F α x⟩,
    ⟨false, true, Bool.false_ne_true, ⟨()⟩, ⟨nofun⟩⟩,
    fun α => ⟨OMA.X473527.walkIso α⟩,
    ⟨OMA.X473527.laxBad, ⟨fun m => nomatch m.comp false false⟩⟩,
    ⟨OMA.X473527.colaxBad, ⟨fun m => nomatch m.comp false true⟩⟩⟩
  exact (α.nat_obj f (K.id1 X)).trans (congrArg (α.comp A).obj (K.id1_comp1 f))
