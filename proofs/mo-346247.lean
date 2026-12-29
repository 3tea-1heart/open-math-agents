import OMAStatements.S_mo_346247
import Mathlib

-- Credit: @pankajarm

section

open OMA.S_mo_346247

section
variable {D : SmallCat} {a b c : D.Obj}

def castHom (m : CatMor D) (ha : m.dom = a) (hb : m.cod = b) : D.Hom a b :=
  ha ▸ hb ▸ m.hom

theorem mk_castHom (m : CatMor D) (ha : m.dom = a) (hb : m.cod = b) :
    (⟨a, b, castHom m ha hb⟩ : CatMor D) = m := by
  subst ha hb
  rfl

theorem catMor_hom_eq {f g : D.Hom a b} (h : (⟨a, b, f⟩ : CatMor D) = ⟨a, b, g⟩) : f = g := by
  cases h; rfl

theorem comp_mk (m₂ m₁ : CatMor D) (h : m₁.cod = m₂.dom) (g : D.Hom b c) (f : D.Hom a b)
    (h₂ : m₂ = ⟨b, c, g⟩) (h₁ : m₁ = ⟨a, b, f⟩) : CatMor.comp m₂ m₁ h = ⟨a, c, D.comp g f⟩ := by
  subst h₂ h₁
  rfl

end

theorem endoTrans_ext {E₁ E₂ : LaxSpanEndo} (τ σ : LaxEndoTrans E₁ E₂)
    (h1 : ∀ X a, τ.vcomp X a = σ.vcomp X a)
    (h2 : ∀ {X Y : Type} (S : Span X Y) e, τ.hcomp S e = σ.hcomp S e) : τ = σ := by
  cases τ
  cases σ
  congr
  · funext X a
    exact h1 X a
  · funext X Y S e
    exact h2 S e

section
variable {C D : SmallCat} (τ : LaxEndoTrans (embedCat C) (embedCat D))

def tFo (c : C.Obj) : D.Obj := (τ.vcomp Unit (c, ())).1

def tG (m : CatMor C) : CatMor D := (τ.hcomp (idSpan Unit) (m, ())).1

theorem t_hh {X Y : Type} (S : Span X Y) (m : CatMor C) (s : S.Apex) :
    τ.hcomp S (m, s) = (tG τ m, s) :=
  τ.hcomp_nat (⟨fun _ => s, fun _ => rfl, fun _ => rfl⟩ :
    SpanSquare (fun _ : Unit => S.left s) (fun _ : Unit => S.right s) (idSpan Unit) S) (m, ())

def tMap {x y : C.Obj} (f : C.Hom x y) : D.Hom (tFo τ x) (tFo τ y) :=
  castHom (tG τ ⟨x, y, f⟩) (congrArg Prod.fst (τ.hcomp_left (idSpan Unit) (⟨x, y, f⟩, ())))
    (congrArg Prod.fst (τ.hcomp_right (idSpan Unit) (⟨x, y, f⟩, ())))

theorem tG_eq {x y : C.Obj} (f : C.Hom x y) : tG τ ⟨x, y, f⟩ = ⟨tFo τ x, tFo τ y, tMap τ f⟩ :=
  (mk_castHom _ _ _).symm

def tFun : CatFunctor C D :=
  ⟨tFo τ, tMap τ,
    fun c => catMor_hom_eq ((mk_castHom _ _ _).trans (congrArg Prod.fst (τ.hcomp_unit Unit (c, ())))),
    fun {x y z} g f => by
      have h := congrArg Prod.fst
        (τ.hcomp_mul (idSpan Unit) (idSpan Unit) (⟨y, z, g⟩, ()) (⟨x, y, f⟩, ()) rfl)
      have h2 := congrArg Prod.fst
        (t_hh τ (compSpan (idSpan Unit) (idSpan Unit)) ⟨x, z, C.comp g f⟩ ⟨((), ()), rfl⟩)
      exact catMor_hom_eq ((mk_castHom _ _ _).trans
        (h2.symm.trans (h.trans (comp_mk _ _ _ _ _ (tG_eq τ g) (tG_eq τ f)))))⟩

end

theorem endoMod_ext {E₁ E₂ : LaxSpanEndo} {τ₁ τ₂ : LaxEndoTrans E₁ E₂} (μ ν : LaxEndoMod τ₁ τ₂)
    (h : ∀ X a, μ.mcomp X a = ν.mcomp X a) : μ = ν := by
  cases μ
  cases ν
  congr
  funext X a
  exact h X a

section
variable {C D : SmallCat} {F G : CatFunctor C D} (μ : LaxEndoMod (embedFunctor F) (embedFunctor G))

def mApp (c : C.Obj) : D.Hom (F.obj c) (G.obj c) :=
  castHom (μ.mcomp Unit (c, ())).1 (congrArg Prod.fst (μ.mcomp_left Unit (c, ())))
    (congrArg Prod.fst (μ.mcomp_right Unit (c, ())))

theorem m_eq (c : C.Obj) : (μ.mcomp Unit (c, ())).1 = ⟨F.obj c, G.obj c, mApp μ c⟩ :=
  (mk_castHom _ _ _).symm

def mNat : NatTrans F G :=
  ⟨mApp μ, fun {x y} f => by
    have h := congrArg Prod.fst (μ.mcomp_hnat (idSpan Unit) (⟨x, y, f⟩, ()))
    exact catMor_hom_eq ((comp_mk _ _ _ _ _ rfl (m_eq μ x)).symm.trans
      (h.trans (comp_mk _ _ _ _ _ (m_eq μ y) rfl)))⟩

end

theorem catFunctor_ext {C D : SmallCat} (F G : CatFunctor C D) (hobj : ∀ x, F.obj x = G.obj x)
    (hmap : ∀ (x y : C.Obj) (f : C.Hom x y), HEq (F.map f) (G.map f)) : F = G := by
  cases F
  cases G
  cases funext hobj
  congr
  funext x y f
  exact eq_of_heq (hmap x y f)

section
variable {D C : SmallCat} (F : CatFunctor D C)

theorem total_hom_ext {x y : (totalCat (displayFunctor F)).Obj}
    (f g : (totalCat (displayFunctor F)).Hom x y) (h : f.1.2.1 = g.1.2.1) : f = g := by
  rcases f with ⟨⟨_, _, _, _, rfl⟩, _⟩
  rcases g with ⟨⟨_, _, _, _, rfl⟩, _⟩
  cases h
  rfl

def p1To : CatFunctor (totalCat (displayFunctor F)) D :=
  ⟨fun x => x.2.1, fun f => castHom f.1.2.1 (congrArg Subtype.val f.2.1) (congrArg Subtype.val f.2.2),
    fun _ => catMor_hom_eq (mk_castHom _ _ _),
    fun _ _ => catMor_hom_eq ((mk_castHom _ _ _).trans
      (comp_mk _ _ _ _ _ (mk_castHom _ _ _).symm (mk_castHom _ _ _).symm))⟩

def p1Inv : CatFunctor D (totalCat (displayFunctor F)) :=
  ⟨fun d => ⟨F.obj d, d, rfl⟩, fun h => ⟨⟨F.map h, ⟨_, _, h⟩, rfl, rfl, rfl⟩, rfl, rfl⟩,
    fun _ => total_hom_ext F _ _ rfl, fun _ _ => total_hom_ext F _ _ rfl⟩

end

theorem OMA.solution : type_of% @OMA.S_mo_346247.main := by
  refine ⟨fun _ _ F => ⟨⟨p1To F, p1Inv F, fun ⟨_, _, rfl⟩ => rfl, fun _ => rfl,
      @fun ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ _ => total_hom_ext F _ _ (mk_castHom _ _ _), fun _ => rfl, ?_, rfl⟩⟩,
    fun _ Φ => ⟨⟨fun x => ⟨fun ⟨⟨_, a⟩, rfl⟩ => a, fun a => ⟨⟨x, a⟩, rfl⟩, fun ⟨⟨_, _⟩, rfl⟩ => rfl,
        fun _ => rfl⟩,
      fun {x y} f => ⟨fun m => cast (by obtain ⟨_, rfl, rfl, rfl⟩ := m; rfl) m.1.hom.1.2,
        fun e => ⟨⟨⟨x, (Φ.map f).left e⟩, ⟨y, (Φ.map f).right e⟩, ⟨⟨f, e⟩, rfl, rfl⟩⟩, rfl, rfl, rfl⟩,
        fun m => by
          obtain ⟨⟨⟨_, _⟩, ⟨_, _⟩, h⟩, rfl, rfl, rfl⟩ := m; dsimp only [totalCat] at h; obtain ⟨⟨_, _⟩, rfl, rfl⟩ := h; rfl,
        fun _ => rfl⟩,
      fun _ m => by obtain ⟨m, rfl, rfl, rfl⟩ := m; exact m.hom.2.1,
      fun _ m => by obtain ⟨m, rfl, rfl, rfl⟩ := m; exact m.hom.2.2,
      fun _ ⟨⟨_, _⟩, rfl⟩ => rfl, ?_⟩⟩,
    fun _ _ => ⟨⟨embedFunctor, tFun, fun _ => rfl, fun τ => endoTrans_ext _ _
      (fun _ a => (τ.vcomp_nat (fun _ : Unit => a.2) (a.1, ())).symm)
      fun S e => (congrArg (·, e.2) (tG_eq τ e.1.hom).symm).trans (t_hh τ S e.1 e.2).symm⟩,
      fun _ => rfl, fun _ _ _ => rfl⟩,
    fun _ _ _ _ => ⟨⟨embedNatTrans, mNat, fun _ => rfl, fun μ => endoMod_ext _ _ fun _ a =>
      (congrArg (·, a.2) (m_eq μ a.1).symm).trans (μ.mcomp_vnat (fun _ : Unit => a.2) (a.1, ()))⟩,
      fun _ => rfl⟩,
    ?_, fun _ _ => ?_,
    ⟨fun h => Bool.false_ne_true (congrArg (fun F => F.obj ()) h),
      ⟨⟨fun _ p => (⟨false, true, ()⟩, p.2), fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
        fun _ _ => rfl⟩⟩,
      ⟨fun μ => Empty.elim (castHom _ (congrArg Prod.fst (μ.mcomp_left Unit ((), ())))
        (congrArg Prod.fst (μ.mcomp_right Unit ((), ()))))⟩⟩,
    fun C => ⟨fun μ => ?_⟩⟩
  · apply catFunctor_ext
    · exact fun x => x.2.2
    · rintro ⟨_, _, rfl⟩ ⟨_, _, rfl⟩ ⟨⟨_, ⟨_, _, _⟩, _, _, hu⟩, hl, hr⟩
      cases congrArg Subtype.val hl
      cases congrArg Subtype.val hr
      subst hu
      rfl
  · rintro _ _ _ _ _ ⟨⟨_, _, _⟩, rfl, rfl, rfl⟩ ⟨⟨_, _, _⟩, rfl, _, rfl⟩ h
    cases h
    rfl
  · refine ⟨⟨⟨fun _ p => p.2, ?_, fun _ p => p.2, ?_, ?_, ?_, ?_, ?_⟩,
      ⟨fun _ x => ((), x), ?_, fun _ s => (CatMor.id terminalCat (), s), ?_, ?_, ?_, ?_, ?_⟩,
      ?_, ?_, ?_, ?_⟩⟩
    all_goals intros; rfl
  · refine ⟨⟨⟨fun _ p => (p.1.1, p.1.2, p.2), ?_,
      fun _ p => (⟨p.1.dom.1, p.1.cod.1, p.1.hom.1⟩, ⟨p.1.dom.2, p.1.cod.2, p.1.hom.2⟩, p.2), fun _ _ => rfl,
      fun _ _ => rfl, ?_, ?_,
      fun _ _ ⟨⟨_, _, _⟩, _⟩ ⟨⟨_, _, _⟩, _⟩ h => by cases congrArg Prod.fst h; exact rfl⟩,
      ⟨fun _ p => ((p.1, p.2.1), p.2.2), ?_,
      fun _ p => (⟨(p.1.dom, p.2.1.dom), (p.1.cod, p.2.1.cod), (p.1.hom, p.2.1.hom)⟩, p.2.2), fun _ _ => rfl,
      fun _ _ => rfl, ?_, ?_,
      fun _ _ ⟨⟨_, _, _⟩, ⟨_, _, _⟩, _⟩ ⟨⟨_, _, _⟩, ⟨_, _, _⟩, _⟩ h => by
        cases congrArg Prod.fst h; cases congrArg (·.2.1) h; exact rfl⟩,
      ?_, ?_, ?_, ?_⟩⟩
    all_goals intros; rfl
  · have : Subsingleton C.Obj := ⟨fun c d => congrArg Prod.fst
      (Function.LeftInverse.injective (μ.left_inv_v Unit) (a₁ := (c, ())) (a₂ := (d, ()))
        (Subsingleton.elim (α := Unit × Unit) _ _))⟩
    obtain ⟨p, q, h, e⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun p : Bool × Bool => (μ.invTrans.vcomp Bool p).2) (by decide)
    exact h (Function.LeftInverse.injective (μ.right_inv_v Bool) (Prod.ext (Subsingleton.elim _ _) e))

end
