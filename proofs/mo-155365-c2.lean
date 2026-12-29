import OMAStatements.S_mo_155365_c2

namespace OMA.P_mo_155365_c2

open CategoryTheory Opposite Bicategory OMA.S_mo_155365_c2

universe v u v' u'

section general

variable {A B : Type*} [Category* A] [Category* B]

lemma heq_conj {a b c d : A} (h : a = b) (g : b ⟶ c) (h' : c = d) :
    (eqToHom h ≫ g ≫ eqToHom h') ≍ g := by
  subst h h'; simp

lemma heq_right {b c d : A} (g : b ⟶ c) (h' : c = d) : (g ≫ eqToHom h') ≍ g := by
  subst h'; simp

lemma comp_heq {a a' b b' c c' : A} (ha : a = a') (hb : b = b') (hc : c = c')
    {f : a ⟶ b} {f' : a' ⟶ b'} {g : b ⟶ c} {g' : b' ⟶ c'} (hf : f ≍ f') (hg : g ≍ g') :
    (f ≫ g) ≍ (f' ≫ g') := by
  subst ha hb hc
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hg
  rfl

lemma map_heq {G G' : A ⥤ B} (e : G = G') {a a' b b' : A} (ha : a = a') (hb : b = b')
    {f : a ⟶ b} {f' : a' ⟶ b'} (hf : f ≍ f') : G.map f ≍ G'.map f' := by
  subst e ha hb
  obtain rfl := eq_of_heq hf
  rfl

lemma natTrans_heq {G H : A ⥤ B} (τ : G ⟶ H) {X Y : A} (e : X = Y) : τ.app X ≍ τ.app Y := by
  subst e; rfl

end general

lemma cat_conj {A B : Cat.{v, u}} {G G' H H' : A ⟶ B} (h : G = G') (η : G' ⟶ H') (h' : H' = H)
    (X : A) : (eqToHom h ≫ η ≫ eqToHom h').toNatTrans.app X ≍ η.toNatTrans.app X := by
  subst h h'; simp

variable {C : Type u} [Category.{v} C] {F : Cᵒᵖ ⥤ Cat.{v, v}}

lemma modif_ext {P Q : Cᵒᵖ ⥤ Cat.{v, v}} {α β : P ⟶ Q} {m n : Modification α β}
    (h : m.app = n.app) : m = n := by
  cases m; cases n; cases h; rfl

/-- value at the identity -/
def ev {c : C} (α : (catYoneda C).obj c ⟶ F) : F.obj (op c) :=
  (α.app (op c)).toFunctor.obj ⟨𝟙 c⟩

def evm {c : C} {α β : (catYoneda C).obj c ⟶ F} (m : α ⟶ β) : ev α ⟶ ev β :=
  (m.app (op c)).toNatTrans.app ⟨𝟙 c⟩

lemma evm_eqToHom {c : C} {α β : (catYoneda C).obj c ⟶ F} (h : α = β) :
    evm (eqToHom h) ≍ 𝟙 (ev α) := by
  subst h; rfl

lemma app_obj {c : C} (α : (catYoneda C).obj c ⟶ F) {d : Cᵒᵖ} (g : d.unop ⟶ c) :
    (α.app d).toFunctor.obj ⟨g⟩ = (F.map g.op).toFunctor.obj (ev α) := by
  have h := congrArg (fun t => t.toFunctor.obj ⟨𝟙 c⟩) (α.naturality g.op)
  have e : (⟨g⟩ : Discrete (d.unop ⟶ c)) = ⟨g ≫ 𝟙 c⟩ := by rw [Category.comp_id]
  exact (congrArg (α.app d).toFunctor.obj e).trans h

lemma app_app {c : C} {α β : (catYoneda C).obj c ⟶ F} (m : α ⟶ β) {d : Cᵒᵖ} (g : d.unop ⟶ c) :
    (m.app d).toNatTrans.app ⟨g⟩ ≍ (F.map g.op).toFunctor.map (evm m) := by
  have h := congrArg (fun t => t.toNatTrans.app ⟨𝟙 c⟩) (m.naturality g.op)
  have e : (⟨g⟩ : Discrete (d.unop ⟶ c)) = ⟨g ≫ 𝟙 c⟩ := by rw [Category.comp_id]
  exact (natTrans_heq (m.app d).toNatTrans e).trans ((heq_of_eq h).trans (cat_conj _ _ _ _))

lemma evm_inj {c : C} {α β : (catYoneda C).obj c ⟶ F} {m n : α ⟶ β} (h : evm m = evm n) :
    m = n := by
  refine modif_ext (funext fun d => Cat.Hom₂.ext (NatTrans.ext (funext ?_)))
  intro (x : Discrete (d.unop ⟶ c))
  obtain ⟨g⟩ := x
  refine eq_of_heq ((app_app m g).trans (HEq.trans ?_ (app_app n g).symm))
  rw [h]

lemma disc_ext {J : Type v} {D : Type*} [Category* D] {G H : Discrete J ⥤ D}
    (h : ∀ j, G.obj ⟨j⟩ = H.obj ⟨j⟩) : G = H := by
  refine CategoryTheory.Functor.ext (fun x => h x.as) ?_
  rintro ⟨g⟩ ⟨g'⟩ f
  obtain rfl : g = g' := Discrete.eq_of_hom f
  obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
  simp

lemma ev_inj {c : C} {α β : (catYoneda C).obj c ⟶ F} (h : ev α = ev β) : α = β := by
  refine NatTrans.ext (funext fun d => Cat.ext (disc_ext (J := d.unop ⟶ c) fun g => ?_))
  exact (app_obj α g).trans ((congrArg _ h).trans (app_obj β g).symm)

lemma ev_comp {c c' : C} (f : c ⟶ c') (α : (catYoneda C).obj c' ⟶ F) :
    ev ((catYoneda C).map f ≫ α) = (F.map f.op).toFunctor.obj (ev α) := by
  have e : (⟨𝟙 c ≫ f⟩ : Discrete (c ⟶ c')) = ⟨f⟩ := by rw [Category.id_comp]
  exact (congrArg (α.app (op c)).toFunctor.obj e).trans (app_obj α (d := op c) f)

lemma evm_precomp {c c' : C} (f : c ⟶ c') {α β : (catYoneda C).obj c' ⟶ F} (m : α ⟶ β) :
    evm (precomp ((catYoneda C).map f) m) ≍ (F.map f.op).toFunctor.map (evm m) := by
  have e : (⟨𝟙 c ≫ f⟩ : Discrete (c ⟶ c')) = ⟨f⟩ := by rw [Category.id_comp]
  exact (natTrans_heq (m.app (op c)).toNatTrans e).trans (app_app m (d := op c) f)

/-- composition of cells, seen at the identity -/
lemma evm_comp_precomp {c c' : C} (f : c ⟶ c') {α : (catYoneda C).obj c ⟶ F}
    {β δ : (catYoneda C).obj c' ⟶ F} (m : α ⟶ (catYoneda C).map f ≫ β) (n : β ⟶ δ)
    {a : F.obj (op c)} {b d : F.obj (op c')} (p : a ⟶ (F.map f.op).toFunctor.obj b) (q : b ⟶ d)
    (ha : ev α = a) (hb : ev β = b) (hd : ev δ = d) (hm : evm m ≍ p) (hn : evm n ≍ q) :
    evm (m ≫ precomp ((catYoneda C).map f) n) ≍ p ≫ (F.map f.op).toFunctor.map q := by
  subst ha hb hd
  obtain rfl := eq_of_heq hn
  exact comp_heq rfl (ev_comp f β) (ev_comp f δ) hm (evm_precomp f n)

lemma evm_comp_eqToHom {c : C} {α β γ : (catYoneda C).obj c ⟶ F} (m : α ⟶ β) (h : β = γ) :
    evm (m ≫ eqToHom h) ≍ evm m := by
  subst h; simp

lemma evm_heq {c : C} {α β α' β' : (catYoneda C).obj c ⟶ F} (h : α = α') (h' : β = β')
    {m : α ⟶ β} {n : α' ⟶ β'} : m ≍ n ↔ evm m ≍ evm n := by
  subst h h'
  exact ⟨fun e => heq_of_eq (congrArg evm (eq_of_heq e)),
    fun e => heq_of_eq (evm_inj (eq_of_heq e))⟩

lemma F_id (F : Cᵒᵖ ⥤ Cat.{v, v}) (c : C) : (F.map (𝟙 c).op).toFunctor = 𝟭 _ := by
  rw [op_id, F.map_id]; rfl

lemma F_comp (F : Cᵒᵖ ⥤ Cat.{v, v}) {c d e : C} (f : c ⟶ d) (g : d ⟶ e) :
    (F.map (f ≫ g).op).toFunctor = (F.map g.op).toFunctor ⋙ (F.map f.op).toFunctor := by
  rw [op_comp, F.map_comp]; rfl

/-- the transformation with a given value at the identity -/
def mk {c : C} (a : F.obj (op c)) : (catYoneda C).obj c ⟶ F where
  app d := Cat.Hom.ofFunctor
    (Discrete.functor fun g : d.unop ⟶ c => (F.map g.op).toFunctor.obj a)
  naturality {d _} f := Cat.ext (disc_ext (J := d.unop ⟶ c) fun g =>
    Functor.congr_obj (F_comp F f.unop g) a)

lemma ev_mk {c : C} (a : F.obj (op c)) : ev (mk a) = a := Functor.congr_obj (F_id F c) a

/-- the modification with a given value at the identity -/
def mkm {c : C} {α β : (catYoneda C).obj c ⟶ F} (h : ev α ⟶ ev β) : α ⟶ β :=
  Modification.mk (fun d => Cat.Hom₂.ofNatTrans (Discrete.natTrans fun ⟨g⟩ =>
      eqToHom (app_obj α g) ≫ (F.map g.op).toFunctor.map h ≫ eqToHom (app_obj β g).symm)) (by
    intro d d' f
    refine Cat.Hom₂.ext (NatTrans.ext (funext ?_))
    intro (x : Discrete (d.unop ⟶ c))
    obtain ⟨g⟩ := x
    refine eq_of_heq (HEq.trans ?_ (cat_conj _ _ _ _).symm)
    refine (heq_conj (app_obj α (d := d') (f.unop ≫ g)) _
      (app_obj β (d := d') (f.unop ≫ g)).symm).trans ?_
    refine (map_heq (F_comp F f.unop g) rfl rfl HEq.rfl).trans ?_
    exact map_heq (G := (F.map f).toFunctor) rfl (app_obj α g).symm (app_obj β g).symm
      (heq_conj (app_obj α g) _ (app_obj β g).symm).symm)

lemma evm_mkm {c : C} {α β : (catYoneda C).obj c ⟶ F} (h : ev α ⟶ ev β) : evm (mkm h) = h :=
  eq_of_heq ((heq_conj (app_obj α (d := op c) (𝟙 c)) _ (app_obj β (d := op c) (𝟙 c)).symm).trans
    (map_heq (F_id F c) rfl rfl HEq.rfl))

abbrev El (F : Cᵒᵖ ⥤ Cat.{v, v}) := Pseudofunctor.CoGrothendieck F.toPseudofunctor'

def mkEl (b : C) (a : F.obj (op b)) : El F := ⟨b, a⟩

def fib (e : El F) : F.obj (op e.base) := e.fiber

def fibm {e e' : El F} (f : e ⟶ e') : fib e ⟶ (F.map f.base.op).toFunctor.obj (fib e') := f.fiber

def mkElm {e e' : El F} (f : e.base ⟶ e'.base) (g : fib e ⟶ (F.map f.op).toFunctor.obj (fib e')) :
    e ⟶ e' := Pseudofunctor.CoGrothendieck.Hom.mk f g

lemma fibm_id (e : El F) : fibm (𝟙 e) ≍ 𝟙 (fib e) := by
  have h : (eqToHom (show 𝟙 (F.obj (op e.base)) = F.map (𝟙 e.base).op from
      (F.map_id (op e.base)).symm)).toNatTrans.app (fib e) ≍ 𝟙 (fib e) := by
    rw [Cat.eqToHom_app]
    exact eqToHom_heq_id_dom _ _ _
  exact h

lemma fibm_comp {e e' e'' : El F} (f : e ⟶ e') (g : e' ⟶ e'') :
    fibm (f ≫ g) ≍ fibm f ≫ (F.map f.base.op).toFunctor.map (fibm g) := by
  have h : (eqToHom (show F.map g.base.op ≫ F.map f.base.op = F.map (f.base ≫ g.base).op from
      (F.map_comp g.base.op f.base.op).symm)).toNatTrans.app (fib e'') =
        eqToHom (Functor.congr_obj (F_comp F f.base g.base) (fib e'')).symm := by
    rw [Cat.eqToHom_app]
  have h2 : fibm (f ≫ g) = fibm f ≫ (F.map f.base.op).toFunctor.map (fibm g) ≫
    (eqToHom (show F.map g.base.op ≫ F.map f.base.op = F.map (f.base ≫ g.base).op from
      (F.map_comp g.base.op f.base.op).symm)).toNatTrans.app (fib e'') := rfl
  rw [h2, h, ← Category.assoc]
  exact heq_right _ _

lemma El_ext {e₁ e₂ : El F} (hb : e₁.base = e₂.base) (hf : fib e₁ ≍ fib e₂) : e₁ = e₂ :=
  Pseudofunctor.CoGrothendieck.ext hb hf

lemma El_heq {e₁ e₂ e₁' e₂' : El F} (h : e₁ = e₂) (h' : e₁' = e₂') (f : e₁ ⟶ e₁') (g : e₂ ⟶ e₂')
    (hb : f.base ≍ g.base) (hf : fibm f ≍ fibm g) : f ≍ g := by
  subst h h'
  obtain ⟨fb, ff⟩ := f
  obtain ⟨gb, gf⟩ := g
  obtain rfl : fb = gb := eq_of_heq hb
  obtain rfl : ff = gf := eq_of_heq hf
  rfl

lemma ev_comp_mk {e e' : El F} (f : e.base ⟶ e'.base) :
    (F.map f.op).toFunctor.obj (fib e') = ev ((catYoneda C).map f ≫ mk (fib e')) :=
  ((ev_comp f (mk (fib e'))).trans (congrArg _ (ev_mk (fib e')))).symm

def canMap {e e' : El F} (f : e ⟶ e') : mk (fib e) ⟶ (catYoneda C).map f.base ≫ mk (fib e') :=
  mkm (eqToHom (ev_mk (fib e)) ≫ fibm f ≫ eqToHom (ev_comp_mk f.base))

lemma evm_canMap {e e' : El F} (f : e ⟶ e') : evm (canMap f) ≍ fibm f :=
  (heq_of_eq (evm_mkm _)).trans (heq_conj _ _ _)

/-- the canonical lax cell -/
def can (F : Cᵒᵖ ⥤ Cat.{v, v}) :
    LaxCell (Pseudofunctor.CoGrothendieck.forget F.toPseudofunctor' ⋙ catYoneda C) F where
  app e := mk (fib e)
  map {e e'} f := canMap f
  map_id e := by
    refine evm_inj (c := e.base) (eq_of_heq ?_)
    refine (evm_canMap (𝟙 e)).trans ((fibm_id e).trans (HEq.trans ?_ (evm_eqToHom _).symm))
    exact (congr_arg_heq (fun t => 𝟙 t) (ev_mk (fib e))).symm
  map_comp {e e' e''} f g := by
    refine evm_inj (c := e.base) (eq_of_heq ?_)
    refine (evm_canMap (f ≫ g)).trans ((fibm_comp f g).trans ?_)
    refine HEq.trans ?_ (heq_of_eq (congrArg (evm (c := e.base)) (Category.assoc _ _ _)))
    refine HEq.trans ?_ (evm_comp_eqToHom (c := e.base) _ _).symm
    exact (evm_comp_precomp f.base (canMap f) (canMap g) (fibm f) (fibm g) (ev_mk _) (ev_mk _)
      (ev_comp_mk g.base).symm (evm_canMap f) (evm_canMap g)).symm

lemma ev_can (e : El F) : ev (c := e.base) ((can F).app e) = fib e := ev_mk _

lemma evm_can {e e' : El F} (f : e ⟶ e') : evm (c := e.base) ((can F).map f) ≍ fibm f :=
  evm_canMap f

lemma cell_ext {X : Type u'} [Category.{v'} X] {P : X ⥤ Cᵒᵖ ⥤ Cat.{v, v}} {s t : LaxCell P F}
    (h : ∀ x, s.app x = t.app x) (h' : ∀ {x y : X} (f : x ⟶ y), s.map f ≍ t.map f) : s = t := by
  obtain ⟨a, m, _, _⟩ := s
  obtain ⟨a', m', _, _⟩ := t
  obtain rfl : a = a' := funext h
  have : @m = @m' := by
    funext x y f
    exact eq_of_heq (h' f)
  subst this
  rfl

lemma hom_ext {X : Type u'} [Category.{v'} X] {s t : LaxSquare F X} {p q : LaxSquare.Hom s t}
    (h : p.base = q.base) (h' : ∀ x, p.cell x ≍ q.cell x) : p = q := by
  obtain ⟨a, m, _⟩ := p
  obtain ⟨a', m', _⟩ := q
  dsimp only at h
  subst h
  obtain rfl : m = m' := funext fun x => eq_of_heq (h' x)
  rfl

def recObj {X : Type u'} [Category.{v'} X] (s : LaxSquare F X) (x : X) : El F :=
  mkEl (s.proj.obj x) (ev (c := s.proj.obj x) (s.cell.app x))

def recMap {X : Type u'} [Category.{v'} X] (s : LaxSquare F X) {x y : X} (f : x ⟶ y) :
    recObj s x ⟶ recObj s y :=
  mkElm (e := recObj s x) (e' := recObj s y) (s.proj.map f)
    (evm (c := s.proj.obj x) (s.cell.map f) ≫ eqToHom (ev_comp (s.proj.map f) (s.cell.app y)))

lemma fibm_recMap {X : Type u'} [Category.{v'} X] (s : LaxSquare F X) {x y : X} (f : x ⟶ y) :
    evm (c := s.proj.obj x) (s.cell.map f) ≍ fibm (recMap s f) := (heq_right _ _).symm

/-- the functor into the Grothendieck construction defined by a lax square -/
def recover {X : Type u'} [Category.{v'} X] (s : LaxSquare F X) : X ⥤ El F where
  obj x := recObj s x
  map {x y} f := recMap s f
  map_id x := by
    refine eq_of_heq (El_heq rfl rfl _ _ (heq_of_eq (s.proj.map_id x)) ?_)
    refine (fibm_recMap s (𝟙 x)).symm.trans (HEq.trans ?_ (fibm_id _).symm)
    exact (heq_of_eq (congrArg (evm (c := s.proj.obj x)) (s.cell.map_id x))).trans
      (evm_eqToHom (c := s.proj.obj x) _)
  map_comp {x y z} f g := by
    refine eq_of_heq (El_heq rfl rfl _ _ (heq_of_eq (s.proj.map_comp f g)) ?_)
    refine (fibm_recMap s (f ≫ g)).symm.trans (HEq.trans ?_ (fibm_comp _ _).symm)
    refine (heq_of_eq (congrArg (evm (c := s.proj.obj x)) ((s.cell.map_comp f g).trans
      (Category.assoc _ _ _).symm))).trans ?_
    refine (evm_comp_eqToHom (c := s.proj.obj x) _ _).trans ?_
    exact evm_comp_precomp (s.proj.map f) (s.cell.map f) (s.cell.map g) (fibm (recMap s f))
      (fibm (recMap s g)) rfl rfl (ev_comp (s.proj.map g) (s.cell.app z)) (fibm_recMap s f)
      (fibm_recMap s g)

theorem bij_obj (X : Type u') [Category.{v'} X] :
    Function.Bijective (fun H : X ⥤ El F => LaxSquare.restrict ⟨_, can F⟩ H) := by
  refine Function.bijective_iff_has_inverse.2 ⟨recover, fun H => ?_, fun s => ?_⟩
  · have ho : ∀ x, recObj (LaxSquare.restrict ⟨_, can F⟩ H) x = H.obj x := fun x =>
      El_ext rfl (heq_of_eq (ev_can (H.obj x)))
    refine Functor.hext ho (fun x y f => ?_)
    refine El_heq (ho x) (ho y) _ _ HEq.rfl ?_
    exact (fibm_recMap (LaxSquare.restrict ⟨_, can F⟩ H) f).symm.trans (evm_can (H.map f))
  · have h : ∀ x, (can F).app ((recover s).obj x) = s.cell.app x := fun x =>
      ev_inj (c := s.proj.obj x) (ev_can ((recover s).obj x))
    refine congrArg (LaxSquare.mk s.proj) (cell_ext h (fun {x y} f => ?_))
    refine (evm_heq (c := s.proj.obj x) (h x)
      (congrArg (fun t => (catYoneda C).map (s.proj.map f) ≫ t) (h y))).2 ?_
    exact (evm_can ((recover s).map f)).trans (fibm_recMap s f).symm

/-- the square restricted from the canonical one -/
abbrev res {X : Type u'} [Category.{v'} X] (H : X ⥤ El F) : LaxSquare F X :=
  LaxSquare.restrict ⟨_, can F⟩ H

def homRecApp {X : Type u'} [Category.{v'} X] {H K : X ⥤ El F}
    (Θ : LaxSquare.Hom (res H) (res K)) (x : X) : H.obj x ⟶ K.obj x :=
  mkElm (Θ.base.app x) (eqToHom (ev_can (H.obj x)).symm ≫
    evm (c := (H.obj x).base) (Θ.cell x) ≫
      eqToHom (ev_comp_mk (e := H.obj x) (e' := K.obj x) (Θ.base.app x)).symm)

lemma fibm_homRecApp {X : Type u'} [Category.{v'} X] {H K : X ⥤ El F}
    (Θ : LaxSquare.Hom (res H) (res K)) (x : X) :
    evm (c := (H.obj x).base) (Θ.cell x) ≍ fibm (homRecApp Θ x) :=
  (heq_conj (ev_can (H.obj x)).symm _
    (ev_comp_mk (e := H.obj x) (e' := K.obj x) (Θ.base.app x)).symm).symm

lemma homRec_nat {X : Type u'} [Category.{v'} X] {H K : X ⥤ El F}
    (Θ : LaxSquare.Hom (res H) (res K)) {x y : X} (f : x ⟶ y) :
    H.map f ≫ homRecApp Θ y = homRecApp Θ x ≫ K.map f := by
  refine eq_of_heq (El_heq rfl rfl _ _ (heq_of_eq (Θ.base.naturality f)) ?_)
  have h1 := evm_comp_precomp (H.map f).base ((can F).map (H.map f)) (Θ.cell y)
    (fibm (H.map f)) (fibm (homRecApp Θ y)) (ev_can _) (ev_can _)
    (ev_comp_mk (e := H.obj y) (e' := K.obj y) (Θ.base.app y)).symm (evm_can _)
    (fibm_homRecApp Θ y)
  have h2 := evm_comp_precomp (Θ.base.app x) (Θ.cell x) ((can F).map (K.map f))
    (fibm (homRecApp Θ x)) (fibm (K.map f)) (ev_can _) (ev_can _) (ev_comp_mk (K.map f).base).symm
    (fibm_homRecApp Θ x) (evm_can _)
  have h := congrArg (evm (c := (H.obj x).base)) ((Θ.naturality f).trans
    (Category.assoc _ _ _).symm)
  refine (fibm_comp _ _).trans (HEq.trans ?_ (fibm_comp _ _).symm)
  exact h1.symm.trans ((heq_of_eq h).trans
    ((evm_comp_eqToHom (c := (H.obj x).base) _ _).trans h2))

def homRec {X : Type u'} [Category.{v'} X] {H K : X ⥤ El F}
    (Θ : LaxSquare.Hom (res H) (res K)) : H ⟶ K where
  app := homRecApp Θ
  naturality _ _ f := homRec_nat Θ f

lemma homRec_spec {X : Type u'} [Category.{v'} X] {H K : X ⥤ El F}
    (Θ : LaxSquare.Hom (res H) (res K)) :
    LaxSquare.restrictHom ⟨_, can F⟩ (homRec Θ) = Θ :=
  hom_ext rfl fun x => (evm_heq (c := (H.obj x).base) rfl rfl).2
    ((evm_can (homRecApp Θ x)).trans (fibm_homRecApp Θ x).symm)

lemma homRec_restrict {X : Type u'} [Category.{v'} X] {H K : X ⥤ El F} (γ : H ⟶ K) :
    homRec (LaxSquare.restrictHom ⟨_, can F⟩ γ) = γ :=
  NatTrans.ext (funext fun x => eq_of_heq (El_heq rfl rfl _ _ HEq.rfl
    ((fibm_homRecApp (LaxSquare.restrictHom ⟨_, can F⟩ γ) x).symm.trans (evm_can (γ.app x)))))

theorem bij_hom (X : Type u') [Category.{v'} X] (H K : X ⥤ El F) :
    Function.Bijective (fun γ : H ⟶ K => LaxSquare.restrictHom ⟨_, can F⟩ γ) :=
  Function.bijective_iff_has_inverse.2 ⟨homRec, homRec_restrict, homRec_spec⟩

end OMA.P_mo_155365_c2

open OMA.P_mo_155365_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_155365_c2.main := by
  intro C _ F
  exact ⟨can F, ev_can, evm_can, fun X _ => ⟨bij_obj X, bij_hom X⟩⟩
