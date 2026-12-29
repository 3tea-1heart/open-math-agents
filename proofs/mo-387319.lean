import OMAStatements.S_mo_387319
import Mathlib

-- Credit: @pankajarm

namespace OMA.S_mo_387319

theorem ntExt {C : SmallCat} {P Q : Presheaf C} {α β : NatTrans P Q}
    (h : ∀ c x, α.app c x = β.app c x) : α = β := by
  cases α
  cases β
  congr
  ext
  apply h

def yEquiv (C : SmallCat) (c : C.Obj) (P : Presheaf C) : NatTrans (yoneda C c) P ≃ P.obj c :=
  ⟨fun α => α.app c (C.id c), fun x => ⟨fun _ f => P.map f x, fun f g => P.map_comp f g x⟩,
    fun α => ntExt fun a f => (α.natural f _).symm.trans (congrArg (α.app a) (C.comp_id f)),
    P.map_id⟩

theorem sol387319 : type_of% @main :=
  ⟨fun C c P => ⟨yEquiv C c P⟩,
  fun _ C F P =>
    ⟨⟨fun d α => α.app (F.mapObj d) (C.id _), fun g α =>
        (congrArg (α.app _) ((C.id_comp (F.mapHom g)).trans (C.comp_id _).symm)).trans
          (α.natural (F.mapHom g) _)⟩,
      ⟨fun _ x => (yEquiv C _ P).symm x, fun _ x => ntExt fun _ f => (P.map_comp f _ x).symm⟩,
      ntExt fun _ => (yEquiv C _ P).left_inv, ntExt fun _ => P.map_id⟩,
  fun _ C F =>
    ⟨⟨fun Q P =>
        ⟨fun φ => NatTrans.comp (lanUnit F Q) (resPshMap F φ),
          fun ψ => ⟨fun c => Quot.lift (fun r => P.map r.2.2 (ψ.app r.1 r.2.1)) fun _ _ ⟨g, q, h⟩ =>
              (congrArg (P.map h) (ψ.natural g q)).trans (P.map_comp h _ _).symm,
            fun f => Quot.ind fun ⟨_, _, h⟩ => P.map_comp f h _⟩,
          fun φ => ntExt fun c => Quot.ind fun ⟨d, q, h⟩ =>
            (φ.natural h _).symm.trans
              (congrArg (fun k => φ.app c (Quot.mk _ ⟨d, q, k⟩)) (C.comp_id h)),
          fun _ => ntExt fun _ _ => P.map_id _⟩,
      fun _ _ => rfl, fun _ _ => rfl⟩,
    ⟨fun Q P =>
        ⟨fun φ => ⟨fun d q => ⟨fun c h => φ.app c (Quot.mk _ ⟨d, q, h⟩),
              fun f h => φ.natural f (Quot.mk _ ⟨d, q, h⟩)⟩,
            fun g q => ntExt fun c h => congrArg (φ.app c) (Quot.sound (LanRel.slide g q h))⟩,
          fun ψ => ⟨fun c => Quot.lift (fun r => (ψ.app r.1 r.2.1).app c r.2.2) fun _ _ ⟨g, q, h⟩ =>
              congrArg (NatTrans.app · c h) (ψ.natural g q),
            fun f => Quot.ind fun ⟨d, q, h⟩ => (ψ.app d q).natural f h⟩,
          fun _ => ntExt fun _ => Quot.ind fun _ => rfl,
          fun _ => ntExt fun _ _ => ntExt fun _ _ => rfl⟩,
      fun _ _ => rfl, fun _ _ => rfl⟩,
    fun P Q =>
      ⟨fun φ => ⟨fun _ x => ⟨fun d h => φ.app d (P.map h x), fun g h =>
              (congrArg (φ.app _) (P.map_comp _ h x)).trans (φ.natural g _)⟩,
            fun f x => ntExt fun d h => congrArg (φ.app d) (P.map_comp h f x).symm⟩,
        fun ψ => ⟨fun d x => (ψ.app _ x).app d (C.id _), @fun d _ g x =>
          (congrFun (congrFun (congrArg NatTrans.app (ψ.natural (F.mapHom g) x)) d) _).trans <|
            (congrArg ((ψ.app _ x).app _) ((C.id_comp (F.mapHom g)).trans (C.comp_id _).symm)).trans
              ((ψ.app _ x).natural g _)⟩,
        fun φ => ntExt fun d _ => congrArg (φ.app d) (P.map_id _),
        fun ψ => ntExt fun c x => ntExt fun d h =>
          (congrFun (congrFun (congrArg NatTrans.app (ψ.natural h x)) d) _).trans
            (congrArg ((ψ.app c x).app d) (C.id_comp h))⟩,
    fun α φ => ntExt fun _ x => ntExt fun d h => congrArg (φ.app d) (α.natural h x),
    fun _ _ => rfl⟩,
  fun D C F d =>
    ⟨⟨fun c => Quot.lift (fun r => C.comp r.2.2 (F.mapHom r.2.1)) fun _ _ ⟨g, q, h⟩ =>
          (congrArg (C.comp h) (F.map_comp g q)).trans (C.comp_assoc h _ _).symm,
        fun f => Quot.ind fun ⟨_, _, h⟩ => C.comp_assoc f h _⟩,
      ⟨fun _ h => Quot.mk _ ⟨d, D.id d, h⟩, fun _ _ => rfl⟩,
      ntExt fun c => Quot.ind fun ⟨_, g, h⟩ => by
        conv_rhs => rw [← D.comp_id g]
        exact (Quot.sound (LanRel.slide (Q := yoneda D d) g (D.id d) h)).symm,
      ntExt fun _ h => (congrArg (C.comp h) (F.map_id d)).trans (C.comp_id h)⟩,
  fun _ _ F Q₁ Q₂ =>
    ⟨⟨fun c => Quot.lift (fun r => Sum.map (Quot.mk _ ⟨r.1, ·, r.2.2⟩) (Quot.mk _ ⟨r.1, ·, r.2.2⟩) r.2.1)
          fun _ _ ⟨g, q, h⟩ => by cases q <;> exact congrArg _ (Quot.sound (LanRel.slide g _ h)),
        fun f => Quot.ind fun ⟨_, q, _⟩ => by cases q <;> rfl⟩,
      ⟨fun c => Sum.elim ((lanPshMap F (Q₂ := coprodPsh Q₁ Q₂) ⟨fun _ => .inl, fun _ _ => rfl⟩).app c)
          ((lanPshMap F (Q₂ := coprodPsh Q₁ Q₂) ⟨fun _ => .inr, fun _ _ => rfl⟩).app c),
        fun f => by rintro (⟨_, _⟩ | ⟨_, _⟩) <;> rfl⟩,
      ntExt fun _ => Quot.ind fun ⟨_, q, _⟩ => by cases q <;> rfl,
      ntExt fun _ => by rintro (⟨_, _⟩ | ⟨_, _⟩) <;> rfl⟩,
  fun D C F ff Q => by
    have m {a b} h : F.mapHom ((ff.homEquiv a b).symm h) = h := by simp [← ff.toFun_eq]
    have e {a b} {f g : D.Hom a b} {q} (h : F.mapHom f = F.mapHom g) : Q.map f q = Q.map g q :=
      congrArg (Q.map · q) ((ff.homEquiv a b).injective (by simpa [ff.toFun_eq]))
    refine ⟨⟨fun d => Quot.lift (fun r => Q.map ((ff.homEquiv d r.1).symm r.2.2) r.2.1) fun _ _ ⟨g, q, h⟩ =>
        (Q.map_comp _ _ _).symm.trans (e ?_),
      fun g => Quot.ind fun ⟨_, q, h⟩ => (e ?_).trans (Q.map_comp _ _ _)⟩,
      ntExt fun _ _ => (e ?_).trans (Q.map_id _),
      ntExt fun d => Quot.ind fun ⟨d', q, h⟩ => ?_⟩
    iterate 3 simp [m, F.map_comp, F.map_id]
    exact (Quot.sound (LanRel.slide ((ff.homEquiv d d').symm h) q (C.id _))).trans
      (congrArg (fun k => Quot.mk (LanRel F Q _) ⟨d', q, k⟩) ((C.id_comp _).trans (m h))),
  ⟨fun ⟨⟨G, adj⟩⟩ => Bool.not_ne_self _ (adj.homEquiv (!G.mapObj ()) () ()).down,
    fun ⟨⟨_, adj⟩⟩ => (nomatch ((adj.homEquiv () false).symm ()).down),
    fun _ _ => ⟨fun _ => ⟨rfl⟩, fun _ => (), fun _ => rfl, fun _ => rfl⟩, fun _ => rfl⟩,
  fun ⟨β, _⟩ => nomatch (β.app false (Quot.mk _ ⟨true, ⟨rfl⟩, ()⟩)).down⟩

end OMA.S_mo_387319

theorem OMA.solution : type_of% @OMA.S_mo_387319.main := OMA.S_mo_387319.sol387319
