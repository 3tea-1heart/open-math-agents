import OMAStatements.S_mo_402258

/-
Crux: ∀ (k : HomFlavor) (C : Strict2Cat),
  Nonempty (Strict2Functor (Square2Cat k) C ≃ SquareData k C).
Restriction reads the boundary edges and filler. Extension interprets the diagonal
paths and their 2-cells. The maps are inverse to each other.
-/

namespace OMA.S_mo_402258
open SqObj

private def obj {k C} (s : SquareData k C) (a : SqObj) : C.Obj :=
  a.casesOn s.c00 s.c01 s.c10 s.c11

private def diagonal {C} : ∀ {k} (s : SquareData k C), SqHom1 k v00 v11 → C.Hom1 s.c00 s.c11
  | .cartesian, s, _ => C.comp1 s.g s.u
  | .funny, s, x | .pseudoGray, s, x | .laxGray, s, x | .oplaxGray, s, x =>
    cond x (C.comp1 s.v s.f) (C.comp1 s.g s.u)

private def extend1 {k C} (s : SquareData k C) : ∀ {a b}, SqHom1 k a b → C.Hom1 (obj s a) (obj s b)
  | v00, v00, _ | v01, v01, _ | v10, v10, _ | v11, v11, _ => C.id1 _
  | v00, v01, _ => s.f
  | v00, v10, _ => s.u
  | v00, v11, x => diagonal s x
  | v01, v11, _ => s.v
  | v10, v11, _ => s.g

private def extend2 {k C} (s : SquareData k C) {a b : SqObj} {f g : SqHom1 k a b}
    (α : SqHom2 k f g) : C.Hom2 (extend1 s f) (extend1 s g) := by
  cases a <;> cases b <;> first
  | exact C.id2 _
  | exact PEmpty.elim f
  | cases k <;> first
    | exact C.id2 _
    | cases f <;> cases g <;> first
      | exact C.id2 _
      | exact s.fill
      | exact s.fill.fwd
      | exact s.fill.bwd
      | exact nomatch α.down

private theorem cast2_heq {C : Strict2Cat} {a b : C.Obj} {p q p' q' : C.Hom1 a b}
    (e : p = p') (f : q = q') (α : C.Hom2 p q) : HEq (cast2 C e f α) α := by
  subst e f; rfl

private theorem idLeft {C : Strict2Cat} {a b : C.Obj} {f g : C.Hom1 a b} (α : C.Hom2 f g) :
    HEq α (C.hcomp (C.id2 (C.id1 b)) α) :=
  (heq_of_eq (C.hcomp_id1_left α).symm).trans (cast2_heq _ _ _)

private theorem idRight {C : Strict2Cat} {a b : C.Obj} {f g : C.Hom1 a b} (α : C.Hom2 f g) :
    HEq α (C.hcomp α (C.id2 (C.id1 a))) :=
  (heq_of_eq (C.hcomp_id1_right α).symm).trans (cast2_heq _ _ _)

private def extend {k C} (s : SquareData k C) : Strict2Functor (Square2Cat k) C where
  onObj := obj s
  onHom1 := extend1 s
  onHom2 := extend2 s
  map_id1 a := by cases a <;> rfl
  map_comp1 {a b c} g f := by
    cases a <;> cases b <;> cases c <;> first
    | exact PEmpty.elim f
    | exact PEmpty.elim g
    | exact (C.comp1_id_left _).symm
    | exact (C.comp1_id_right _).symm
    | cases k <;> first | rfl | exact s.fill.down
  map_id2 {a b} f := by
    cases a <;> cases b <;> first
    | rfl
    | exact PEmpty.elim f
    | cases k <;> first | rfl | cases f <;> rfl
  map_vcomp {a b f g h} β α := by
    cases a <;> cases b <;> try exact PEmpty.elim f
    all_goals try exact (C.vcomp_id_left _).symm
    cases k <;> cases f <;> cases g <;> cases h <;> first
    | exact (C.vcomp_id_left _).symm
    | exact (C.vcomp_id_right _).symm
    | exact s.fill.bwd_fwd.symm
    | exact s.fill.fwd_bwd.symm
    | exact nomatch α.down, β.down
  map_hcomp {a b c f₁ f₂ g₁ g₂} β α := by
    refine eq_of_heq ((cast2_heq _ _ _).trans ?_)
    cases a <;> cases b <;> cases c <;> first
    | exact PEmpty.elim f₁
    | exact PEmpty.elim g₁
    | exact idLeft _
    | exact idRight _
    | cases k <;> first
      | exact heq_of_eq (C.hcomp_id2 _ _).symm
      | exact (congr_arg_heq C.id2 s.fill.down).trans (heq_of_eq (C.hcomp_id2 _ _).symm)

private theorem isoInv {C} (F : Strict2Functor (Square2Cat .pseudoGray) C)
    {p q : (Square2Cat .pseudoGray).Hom1 v00 v11} {p' q'} (e : F.onHom1 p = p') (f : F.onHom1 q = q') :
    C.vcomp (cast2 C f e (F.onHom2 ⟨⟩)) (cast2 C e f (F.onHom2 ⟨⟩)) = C.id2 p' := by
  subst e f
  exact (F.map_vcomp _ _).symm.trans (F.map_id2 _)

private def restrict {C k} (F : Strict2Functor (Square2Cat k) C) : SquareData k C where
  c00 := F.onObj v00
  c01 := F.onObj v01
  c10 := F.onObj v10
  c11 := F.onObj v11
  f := F.onHom1 (A := v00) (B := v01) ⟨⟩
  u := F.onHom1 (A := v00) (B := v10) ⟨⟩
  v := F.onHom1 (A := v01) (B := v11) ⟨⟩
  g := F.onHom1 (A := v10) (B := v11) ⟨⟩
  fill := by
    have l := F.map_comp1 (A := v00) (B := v10) (C := v11) ⟨⟩ ⟨⟩
    have h := F.map_comp1 (A := v00) (B := v01) (C := v11) ⟨⟩ ⟨⟩
    cases k
    exacts [⟨l.symm.trans h⟩, ⟨⟩,
      ⟨cast2 C l h (F.onHom2 ⟨⟩), cast2 C h l (F.onHom2 ⟨⟩), isoInv F l h, isoInv F h l⟩,
      cast2 C l h (F.onHom2 ⟨.inl rfl⟩),
      cast2 C h l (F.onHom2 ⟨.inl rfl⟩)]

private theorem recover1 {k C} (F : Strict2Functor (Square2Cat k) C)
    {a b : SqObj} (f : SqHom1 k a b) : HEq (extend1 (restrict F) f) (F.onHom1 f) := by
  cases a <;> cases b <;> try exact PEmpty.elim f
  all_goals
    refine heq_of_eq ?_
    cases k <;> cases f <;> first
    | rfl
    | exact (F.map_id1 _).symm
    | exact (F.map_comp1 _ _).symm

private theorem recover2 {k C} (F : Strict2Functor (Square2Cat k) C)
    {a b : SqObj} {f g : SqHom1 k a b} (α : SqHom2 k f g) :
    HEq (extend2 (restrict F) α) (F.onHom2 α) := by
  cases a <;> cases b <;> try exact PEmpty.elim f
  all_goals
    have e := eq_of_heq (recover1 F f)
    cases k <;> cases f <;> cases g <;> first
    | exact (congr_arg_heq C.id2 e).trans (heq_of_eq (F.map_id2 _).symm)
    | exact cast2_heq _ _ _
    | exact nomatch α.down

private theorem functorExt {K C} {F G : Strict2Functor K C}
    (obj : F.onObj = G.onObj)
    (hom1 : ∀ {a b : K.Obj} (f : K.Hom1 a b), HEq (F.onHom1 f) (G.onHom1 f))
    (hom2 : ∀ {a b : K.Obj} {f g : K.Hom1 a b} (α : K.Hom2 f g),
      HEq (F.onHom2 α) (G.onHom2 α)) : F = G := by
  obtain ⟨O, F1, F2⟩ := F
  obtain ⟨_, G1, G2⟩ := G
  cases obj
  obtain rfl : @F1 = @G1 := by funext a b f; exact eq_of_heq (hom1 f)
  obtain rfl : @F2 = @G2 := by funext a b f g α; exact eq_of_heq (hom2 α)
  rfl

private theorem extend_restrict {k C} (F : Strict2Functor (Square2Cat k) C) :
    extend (restrict F) = F :=
  functorExt (funext fun a => by cases a <;> rfl) (recover1 F) (recover2 F)

private theorem restrict_extend {k C} (s : SquareData k C) : restrict (extend s) = s := by
  cases k <;> rfl

private theorem boundaryFlavor {k l : HomFlavor} (B : BoundarySquareBiMap k l) : k = l := by
  have fill : ∀ {k l} (F : Strict2Functor (Square2Cat k) (Square2Cat l)), (∀ a, F.onObj a = a) →
      SquareFiller k (Square2Cat l) ((Square2Cat l).comp1 (A := v00) (B := v10) (C := v11) () ())
        ((Square2Cat l).comp1 (A := v00) (B := v01) (C := v11) () ()) := by
    intro k l F h
    have x := (restrict F).fill
    obtain ⟨O⟩ := F
    obtain rfl : O = id := funext h
    exact x
  have x := fill B.toFun B.to_onObj
  have y := fill B.invFun B.inv_onObj
  cases k <;> cases l <;> first
  | rfl
  | exact nomatch x.down
  | exact nomatch y.down
  | exact nomatch x.fwd.down, x.bwd.down
  | exact nomatch y.fwd.down, y.bwd.down

private def reFill {k l C} (e : ∀ {a b : C.Obj} (p q : C.Hom1 a b),
    SquareFiller k C p q ≃ SquareFiller l C p q) : SquareData k C ≃ SquareData l C where
  toFun s := { s with fill := e _ _ s.fill }
  invFun s := { s with fill := (e _ _).symm s.fill }
  left_inv s := by simp
  right_inv s := by simp

end OMA.S_mo_402258

open OMA.S_mo_402258 SqObj in
theorem OMA.solution : type_of% @OMA.S_mo_402258.main := by
  refine ⟨fun k C => ⟨⟨restrict, extend, extend_restrict, restrict_extend⟩⟩, fun k C => ⟨?_⟩,
    fun k l h => h.elim boundaryFlavor, fun C d => ?_, ?_, ?_⟩
  · have t : SquareData .laxGray C ≃ SquareData .oplaxGray C :=
      ⟨fun s => ⟨s.c00, s.c10, s.c01, s.c11, s.u, s.f, s.g, s.v, s.fill⟩,
        fun s => ⟨s.c00, s.c10, s.c01, s.c11, s.u, s.f, s.g, s.v, s.fill⟩, fun _ => rfl, fun _ => rfl⟩
    cases k
    exacts [.refl _, .refl _, .refl _, t, t.symm]
  · have uniq {a b} {p q : C.Hom1 a b} (α β : C.Hom2 p q) : α = β := by
      cases d.1 α; rw [d.2 α, d.2 β]
    have iso {a b} {p q : C.Hom1 a b} (α β : Iso2Cell C p q) : α = β := by
      cases α; cases β; congr <;> apply uniq
    exact ⟨⟨reFill fun p q => ⟨fun α => ⟨d.1 α⟩, fun ⟨h⟩ => h ▸ C.id2 p, fun _ => uniq _ _, fun _ => rfl⟩⟩,
      ⟨reFill fun p q => ⟨fun α => ⟨(d.1 α).symm⟩, fun ⟨h⟩ => h ▸ C.id2 p, fun _ => uniq _ _, fun _ => rfl⟩⟩,
      ⟨reFill fun p q => ⟨fun α => ⟨d.1 α.fwd⟩,
        fun ⟨h⟩ => h ▸ ⟨C.id2 p, C.id2 p, C.vcomp_id_left _, C.vcomp_id_left _⟩,
        fun _ => iso _ _, fun _ => rfl⟩⟩⟩
  · exact ⟨fun d => (nomatch d.1 (A := v00) (B := v11) (f := false) (g := true) ⟨.inl rfl⟩),
      ⟨v00, v01, v10, v11, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨.inl rfl⟩⟩, ⟨fun x => nomatch x.down⟩⟩
  · refine ⟨⟨fun {a b f g} α => ?_, fun {a b f} α => ?_⟩,
      ⟨v00, v01, v10, v11, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩, ⟨⟩⟩, ⟨fun x => nomatch x.down⟩⟩ <;>
      cases a <;> cases b <;> first | rfl | exact α.down | exact PEmpty.elim f
