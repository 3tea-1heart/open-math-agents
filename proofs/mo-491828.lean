import OMAStatements.S_mo_491828

section

open OMA.S_mo_491828

namespace OMA.P_mo_491828

variable {A : SymMonCat}

lemma sh_ext {F G : SmallPSh A} {f g : SmallPShHom F G}
    (h : ∀ a x, f.app a x = g.app a x) : f = g := by
  cases f
  cases g
  congr
  exact funext₂ h

lemma lh_ext {F G : LargePSh A} {f g : LargePShHom F G}
    (h : ∀ a x, f.app a x = g.app a x) : f = g := by
  cases f
  cases g
  congr
  exact funext₂ h

lemma mh_ext {F G : MetaPSh A} {f g : MetaPShHom F G}
    (h : ∀ a x, f.app a x = g.app a x) : f = g := by
  cases f
  cases g
  congr
  exact funext₂ h

/-- The map out of a representable presheaf given by an element. -/
def elem {F : SmallPSh A} {a : A.Obj} (x : F.obj a) : SmallPShHom (smallYoneda A a) F where
  app _ f := F.map f x
  nat f g := F.map_comp g f x

lemma elem_eval {F : SmallPSh A} {a : A.Obj} (f : SmallPShHom (smallYoneda A a) F) :
    elem (f.app a (A.id a)) = f :=
  sh_ext fun _ g => (f.nat g _).symm.trans (congrArg _ (A.id_comp g))

lemma elem_comp {F G : SmallPSh A} {a : A.Obj} (f : SmallPShHom F G) (x : F.obj a) :
    SmallPShHom.comp f (elem x) = elem (f.app a x) :=
  sh_ext fun _ g => f.nat g x

lemma elem_map {F : SmallPSh A} {a b : A.Obj} (f : A.Hom a b) (x : F.obj b) :
    elem (F.map f x) = SmallPShHom.comp (elem x) (smallYonedaMap f) :=
  sh_ext fun _ g => (F.map_comp f g x).symm

lemma elem_id (a : A.Obj) : elem (F := smallYoneda A a) (A.id a) = SmallPShHom.id _ :=
  elem_eval (SmallPShHom.id _)

def dayInner (X Y : MetaPSh A) {F G : SmallPSh A} {a : A.Obj} (x : X.obj F) (y : Y.obj G) :
    (smallDayConv A F G).obj a → (largeDayConv A (precompYoneda A X) (precompYoneda A Y)).obj a :=
  Quot.lift (fun d => Quot.mk _ ⟨d.a₁, d.a₂, X.map (elem d.x₁) x, Y.map (elem d.x₂) y, d.mor⟩)
    fun _ _ h => by
      cases h
      simp only [elem_map, X.map_comp, Y.map_comp]
      exact Quot.sound (.step _ _ _ _ _)

end OMA.P_mo_491828

open OMA.P_mo_491828

theorem OMA.solution : type_of% @OMA.S_mo_491828.main := by
  refine ⟨fun _ F _ => Function.bijective_iff_has_inverse.2 ⟨fun x => ⟨elem x.down⟩,
      fun x => congrArg ULift.up (elem_eval x.down), fun x => congrArg ULift.up (F.map_id _ _)⟩,
    fun A a => Function.bijective_iff_has_inverse.2 ⟨fun x => ⟨x.down.app a (A.id a)⟩,
      fun x => congrArg ULift.up (A.comp_id x.down), fun x => congrArg ULift.up (elem_eval x.down)⟩,
    fun A X Y a => Function.bijective_iff_has_inverse.2
      ⟨Quot.lift (fun d => dayInner X Y d.x₁ d.x₂ (d.mor.app a (A.id a))) fun _ _ h => ?_,
        Quot.ind fun d => ?_, Quot.ind fun ⟨F, G, x, y, φ⟩ => ?_⟩,
    fun A H X => ⟨⟨fun f => ⟨fun a x => f.app _ ((lanUnit A H).app a x),
          fun g x => (congrArg (f.app _) ((lanUnit A H).nat g x)).trans (f.nat _ ((lanUnit A H).app _ x))⟩,
        fun f => ⟨fun _ => Quot.lift (fun d => X.map d.mor (f.app d.a d.val))
            fun _ _ ⟨g, x, _⟩ => (congrArg _ (f.nat g x)).trans (X.map_comp _ _ _).symm,
          fun _ => Quot.ind fun _ => X.map_comp _ _ _⟩,
        fun f => mh_ext fun _ => Quot.ind fun d => (f.nat d.mor (Quot.mk _ ⟨d.a, d.val, SmallPShHom.id _⟩)).symm,
        fun _ => lh_ext fun _ _ => X.map_id _ _⟩⟩,
    fun A H a => Function.bijective_iff_has_inverse.2
      ⟨Quot.lift (fun d => H.map (d.mor.app a (A.id a)) d.val) fun _ _ ⟨_, _, _⟩ => (H.map_comp _ _ _).symm,
        H.map_id a, Quot.ind fun d => ?_⟩,
    fun A X H => ⟨⟨fun f => ⟨fun _ x => ⟨fun a y => f.app a (X.map (elem y.down) x), fun g y =>
              (congrArg (f.app _) ((congrArg (X.map · x) (elem_map g y.down)).trans (X.map_comp _ _ _))).trans
                (f.nat g _)⟩,
            fun g x => lh_ext fun a y => congrArg (f.app a)
              ((X.map_comp _ _ _).symm.trans (congrArg (X.map · x) (elem_comp g y.down)))⟩,
        fun f => ⟨fun a x => (ranCounit A H).app a (f.app _ x), fun g x =>
          (congrArg ((ranCounit A H).app _) (f.nat _ _)).trans ((ranCounit A H).nat _ _)⟩,
        fun f => lh_ext fun a x => congrArg (f.app a) ((precompYoneda A X).map_id a x),
        fun f => mh_ext fun F x => lh_ext fun a y =>
          (congrArg ((ranCounit A H).app a) (f.nat (elem y.down) x)).trans
            (congrArg (fun z => (f.app F x).app a ⟨z⟩) (F.map_id a y.down))⟩⟩,
    fun A H a => Function.bijective_iff_has_inverse.2
      ⟨fun x => ⟨fun _ g => H.map g.down x, fun _ _ => H.map_comp _ _ _⟩,
        fun ψ => lh_ext fun b g =>
          (ψ.nat g.down ⟨A.id a⟩).symm.trans (congrArg (fun z => ψ.app b ⟨z⟩) (A.id_comp g.down)),
        H.map_id a⟩⟩
  · cases h with
    | step p q x y φ =>
      dsimp only [SmallPShHom.comp]
      generalize φ.app a (A.id a) = z
      induction z using Quot.ind
      show Quot.mk _ _ = Quot.mk _ _
      simp only [← X.map_comp, ← Y.map_comp, elem_comp]
  · simp [precompDayMap, dayInner, elem_id, A.comp_id]
    erw [X.map_id, Y.map_id]
  · dsimp only
    have e := elem_eval φ
    generalize φ.app a (A.id a) = z at e ⊢
    subst e
    obtain ⟨⟨b, c, p, q, m⟩, rfl⟩ := Quot.exists_rep z
    refine (Quot.sound (MetaDayRel.step (elem p) (elem q) x y _)).trans ?_
    congr 2
    exact sh_ext fun _ g => by simp [SmallPShHom.comp, smallDayMap, elem, smallDayConv, F.map_id, G.map_id]
  · exact (Quot.sound (LanRel.step _ _ (SmallPShHom.id _))).trans
      (congrArg (fun φ => Quot.mk _ (LanGen.mk _ d.val φ)) (elem_eval d.mor))

end
