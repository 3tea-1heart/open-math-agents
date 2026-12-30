import OMAStatements.S_mo_409060_c2

open CategoryTheory CategoryTheory.Limits

universe v w v' w' u

namespace OMA.P_mo_409060_c2
open OMA.S_mo_409060_c2

/-- an equivalence with matching object bijection gives an isomorphism of categories -/
theorem strict {C : Type w} [Category.{v} C] {D : Type w'} [Category.{v'} D] (F : C ⥤ D)
    [F.IsEquivalence] (φ : C ≃ D) (i : ∀ c, φ c ≅ F.obj c) :
    ∃ (G : C ⥤ D) (E : D ⥤ C), G ⋙ E = 𝟭 C ∧ E ⋙ G = 𝟭 D := by
  let G : C ⥤ D :=
    { obj := φ
      map := fun {a b} f => (i a).hom ≫ F.map f ≫ (i b).inv }
  let j : G ≅ F := NatIso.ofComponents i (by intro a b f; simp [G])
  have : G.IsEquivalence := Functor.isEquivalence_of_iso j.symm
  have hG : ∀ d, G.obj (φ.symm d) = d := fun d => φ.apply_symm_apply d
  let E : D ⥤ C :=
    { obj := φ.symm
      map := fun {a b} g => G.preimage (eqToHom (hG a) ≫ g ≫ eqToHom (hG b).symm)
      map_id := fun a => G.map_injective (by simp)
      map_comp := fun f g => G.map_injective (by simp) }
  refine ⟨G, E, ?_, ?_⟩
  · refine CategoryTheory.Functor.ext (fun c => φ.symm_apply_apply c) ?_
    intro a b f
    apply G.map_injective
    simp [E, eqToHom_map]
  · refine CategoryTheory.Functor.ext (fun c => φ.apply_symm_apply c) ?_
    intro a b f
    simp [E]

theorem hom_ext {A B : InternalGroup ZSet.{u}} {f g : A ⟶ B} (h : f.hom = g.hom) : f = g :=
  (InternalGroup.Hom.mk.injEq _ _ _ _).mpr h

/-- the one point set -/
abbrev pt : ZSet.{u} := ⟨{∅}⟩
def star : (pt.{u}).set := ⟨∅, ZFSet.mem_singleton.2 rfl⟩

section
variable (A : InternalGroup ZSet.{u})

def pr (a b : A.X.set) : A.P.set :=
  A.isProduct.lift (BinaryFan.mk (P := pt) (fun _ => a) (fun _ => b)) star

theorem fst_lift {T : ZSet.{u}} (f g : T ⟶ A.X) (t : T.set) :
    A.fst (A.isProduct.lift (BinaryFan.mk f g) t) = f t :=
  congrFun (A.isProduct.fac (BinaryFan.mk f g) ⟨WalkingPair.left⟩) t
theorem snd_lift {T : ZSet.{u}} (f g : T ⟶ A.X) (t : T.set) :
    A.snd (A.isProduct.lift (BinaryFan.mk f g) t) = g t :=
  congrFun (A.isProduct.fac (BinaryFan.mk f g) ⟨WalkingPair.right⟩) t

theorem fst_pr (a b : A.X.set) : A.fst (pr A a b) = a := fst_lift A _ _ _
theorem snd_pr (a b : A.X.set) : A.snd (pr A a b) = b := snd_lift A _ _ _

theorem ext_P {p q : A.P.set} (h1 : A.fst p = A.fst q) (h2 : A.snd p = A.snd q) : p = q := by
  have := BinaryFan.IsLimit.hom_ext A.isProduct (W := pt) (f := fun _ => p) (g := fun _ => q)
    (funext fun _ => h1) (funext fun _ => h2)
  exact congrFun this star

theorem lift_eq {T : ZSet.{u}} (f g : T ⟶ A.X) (t : T.set) :
    A.isProduct.lift (BinaryFan.mk f g) t = pr A (f t) (g t) :=
  ext_P A ((fst_lift A f g t).trans (fst_pr A _ _).symm)
    ((snd_lift A f g t).trans (snd_pr A _ _).symm)

theorem pr_eta (p : A.P.set) : pr A (A.fst p) (A.snd p) = p :=
  ext_P A (fst_pr A _ _) (snd_pr A _ _)

def e : A.X.set := A.one (A.isTerminal.from pt star)

theorem from_eq {T : ZSet.{u}} (t : T.set) : A.one (A.isTerminal.from T t) = e A := by
  have := A.isTerminal.hom_ext (Y := pt) (fun _ => A.isTerminal.from T t) (A.isTerminal.from pt)
  exact congrArg A.one (congrFun this star)

theorem one_eq (t : A.I.set) : A.one t = e A := by
  have := A.isTerminal.hom_ext (Y := pt) (fun _ => t) (A.isTerminal.from pt)
  exact congrArg A.one (congrFun this star)

def toGroup : ZGroup.{u} where
  set := A.X.set
  group :=
    { mul := fun a b => A.mul (pr A a b)
      one := e A
      inv := A.inv
      mul_assoc := fun a b c =>
        (congrArg A.mul (lift_eq A _ _ star)).symm.trans
          ((congrFun (A.mul_assoc (T := pt) (fun _ => a) (fun _ => b) (fun _ => c)) star).trans
            (congrArg A.mul (lift_eq A _ _ star)))
      one_mul := fun a => (congrArg A.mul (lift_eq A _ _ star)).symm.trans
          (congrFun (A.one_mul (T := pt) (fun _ => a)) star)
      mul_one := fun a => (congrArg A.mul (lift_eq A _ _ star)).symm.trans
          (congrFun (A.mul_one (T := pt) (fun _ => a)) star)
      inv_mul_cancel := fun a => (congrArg A.mul (lift_eq A _ _ star)).symm.trans
          (congrFun (A.inv_mul (T := pt) (fun _ => a)) star) }

theorem toGroup_mul (a b : (toGroup A).set) : a * b = A.mul (pr A a b) := rfl

end

theorem hom_mul {A B : InternalGroup ZSet.{u}} (f : A ⟶ B) (p : A.P.set) :
    f.hom (A.mul p) = B.mul (pr B (f.hom (A.fst p)) (f.hom (A.snd p))) :=
  (congrFun f.mul_hom p).trans (congrArg B.mul (lift_eq B _ _ p))

def mkHom {A B : InternalGroup ZSet.{u}} (f : A.X.set → B.X.set)
    (h : ∀ p : A.P.set, f (A.mul p) = B.mul (pr B (f (A.fst p)) (f (A.snd p)))) : A ⟶ B :=
  ⟨f, funext fun p => (h p).trans (congrArg B.mul (lift_eq B (A.fst ≫ f) (A.snd ≫ f) p)).symm⟩

theorem pr_ofGroup (G : ZGroup.{u}) (a b : G.set) :
    pr (ofGroup.obj G) a b = (pairs G.set).symm (a, b) := by
  apply (pairs G.set).injective
  rw [Equiv.apply_symm_apply]
  exact Prod.ext (fst_pr (ofGroup.obj G) a b) (snd_pr (ofGroup.obj G) a b)

theorem mul_ofGroup (G : ZGroup.{u}) (a b : G.set) :
    (ofGroup.obj G).mul (pr (ofGroup.obj G) a b) = a * b := by
  rw [pr_ofGroup]
  change (pairs G.set ((pairs G.set).symm (a, b))).1 *
    (pairs G.set ((pairs G.set).symm (a, b))).2 = a * b
  rw [Equiv.apply_symm_apply]

theorem toGroup_ofGroup (G : ZGroup.{u}) : toGroup (ofGroup.obj G) = G := by
  obtain ⟨s, g⟩ := G
  have : (toGroup (ofGroup.obj ⟨s, g⟩)).group = g := by
    apply Group.ext
    funext a b
    exact mul_ofGroup ⟨s, g⟩ a b
  exact congrArg (ZGroup.mk s) this

theorem ofGroup_inj : Function.Injective ofGroup.{u}.obj :=
  Function.LeftInverse.injective toGroup_ofGroup

noncomputable def counit (A : InternalGroup ZSet.{u}) : ofGroup.obj (toGroup A) ≅ A where
  hom := mkHom (fun x => x) (fun _ => rfl)
  inv := mkHom (fun x => x) (fun p =>
    (congrArg A.mul (pr_eta A p)).symm.trans
      (mul_ofGroup (toGroup A) (A.fst p) (A.snd p)).symm)
  hom_inv_id := hom_ext rfl
  inv_hom_id := hom_ext rfl

instance : ofGroup.{u}.IsEquivalence where
  faithful := ⟨fun {G H} f g h => by
    have h' := congrArg InternalGroup.Hom.hom h
    exact DFunLike.ext (F := G.set →* H.set) f g (fun x => congrFun h' x)⟩
  full := ⟨fun {G H} f => by
    refine ⟨(MonoidHom.mk' f.hom (fun a b => ?_) : G.set →* H.set), hom_ext rfl⟩
    exact (congrArg f.hom (mul_ofGroup G a b)).symm.trans
      ((hom_mul f (pr (ofGroup.obj G) a b)).trans
        ((congrArg₂ (fun x y => (ofGroup.obj H).mul (pr (ofGroup.obj H) (f.hom x) (f.hom y)))
          (fst_pr (ofGroup.obj G) a b) (snd_pr (ofGroup.obj G) a b)).trans
          (mul_ofGroup H (f.hom a) (f.hom b))))⟩
  essSurj := ⟨fun A => ⟨toGroup A, ⟨counit A⟩⟩⟩

/-! ### The image -/

theorem pairs_spec {x : ZFSet.{u}} (p : (x.prod x : ZFSet.{u})) :
    (p : ZFSet) = ZFSet.pair (pairs x p).1 (pairs x p).2 := by
  obtain ⟨q, rfl⟩ := (pairs x).symm.surjective p
  rw [Equiv.apply_symm_apply]
  rfl

theorem mk_congr {C : Type w} [Category.{v} C] {A B : InternalGroup C}
    (hX : A.X = B.X) (hP : A.P = B.P) (hI : A.I = B.I) (h1 : A.fst ≍ B.fst) (h2 : A.snd ≍ B.snd)
    (h3 : A.mul ≍ B.mul) (h4 : A.one ≍ B.one) (h5 : A.inv ≍ B.inv) : A = B := by
  obtain ⟨X, P, I, f, s, hp, ht, m, o, i, _, _, _, _, _⟩ := A
  obtain ⟨X', P', I', f', s', hp', ht', m', o', i', _, _, _, _, _⟩ := B
  dsimp only at hX hP hI h1 h2 h3 h4 h5
  subst hX hP hI
  cases h1; cases h2; cases h3; cases h4; cases h5
  obtain rfl := Subsingleton.elim hp hp'
  obtain rfl := Subsingleton.elim ht ht'
  rfl

theorem standard_ofGroup (G : ZGroup.{u}) : IsStandard (ofGroup.obj G) :=
  ⟨rfl, fun p => pairs_spec p, rfl⟩

theorem of_standard (A : InternalGroup ZSet.{u}) (h : IsStandard A) :
    ofGroup.obj (toGroup A) = A := by
  obtain ⟨hP, hp, hI⟩ := h
  have hP' : (ofGroup.obj (toGroup A)).P = A.P := congrArg ZSet.mk hP.symm
  have hI' : (ofGroup.obj (toGroup A)).I = A.I := congrArg ZSet.mk hI.symm
  have key : ∀ (p : (ofGroup.obj (toGroup A)).P.set) (q : A.P.set), p ≍ q →
      (ofGroup.obj (toGroup A)).fst p = A.fst q ∧ (ofGroup.obj (toGroup A)).snd p = A.snd q := by
    intro p q hpq
    have hv : (p : ZFSet) = q := by
      have : ∀ (s t : ZFSet.{u}) (_ : s = t) (p : s) (q : t), p ≍ q → (p : ZFSet) = q := by
        intro s t h p q h'
        subst h
        cases h'
        rfl
      exact this _ _ hP.symm p q hpq
    have h1 := (pairs_spec p).symm.trans (hv.trans (hp q))
    exact ⟨Subtype.ext (ZFSet.pair_injective h1).1, Subtype.ext (ZFSet.pair_injective h1).2⟩
  have fn : ∀ {P Q Y : ZSet.{u}} (_ : P = Q) (f : P ⟶ Y) (g : Q ⟶ Y),
      (∀ (p : P.set) (q : Q.set), p ≍ q → f p = g q) → f ≍ g := by
    intro P Q Y h f g hfg
    subst h
    exact heq_of_eq (funext fun p => hfg p p HEq.rfl)
  refine mk_congr rfl hP' hI' (fn hP' _ _ fun p q h => (key p q h).1)
    (fn hP' _ _ fun p q h => (key p q h).2) (fn hP' _ _ fun p q h => ?_)
    (fn hI' _ _ fun p q _ => (one_eq A q).symm) HEq.rfl
  obtain ⟨h1, h2⟩ := key p q h
  refine Eq.trans (?_ : _ = A.mul (pr A (A.fst q) (A.snd q))) (congrArg A.mul (pr_eta A q))
  rw [← h1, ← h2]
  rfl

/-! ### The example -/

/-- an internal group with a prescribed domain of multiplication -/
def withDomain (G : ZGroup.{u}) (P : ZFSet.{u}) (q : P ≃ G.set × G.set) : InternalGroup ZSet.{u} where
  X := ⟨G.set⟩
  P := ⟨P⟩
  I := ⟨{∅}⟩
  fst := fun p => (q p).1
  snd := fun p => (q p).2
  isProduct := BinaryFan.IsLimit.mk _ (fun f g t => q.symm (f t, g t))
    (fun f g => funext fun t => congrArg Prod.fst (q.apply_symm_apply (f t, g t)))
    (fun f g => funext fun t => congrArg Prod.snd (q.apply_symm_apply (f t, g t)))
    (fun f g m hf hg => funext fun t => q.injective (by
      subst hf hg
      exact (q.apply_symm_apply _).symm))
  isTerminal := pointIsTerminal
  mul := fun p => (q p).1 * (q p).2
  one := fun _ => 1
  inv := fun x => x⁻¹
  mul_assoc := fun a b c => funext fun t => by
    have h := q.apply_symm_apply
    change (q (q.symm ((q (q.symm (a t, b t))).1 * (q (q.symm (a t, b t))).2, c t))).1 *
      (q (q.symm (_, c t))).2 = (q (q.symm (a t, _))).1 *
      (q (q.symm (a t, (q (q.symm (b t, c t))).1 * (q (q.symm (b t, c t))).2))).2
    simp only [h, _root_.mul_assoc]
  one_mul := fun a => funext fun t => by
    change (q (q.symm (1, a t))).1 * (q (q.symm (1, a t))).2 = a t
    simp only [Equiv.apply_symm_apply, _root_.one_mul]
  mul_one := fun a => funext fun t => by
    change (q (q.symm (a t, 1))).1 * (q (q.symm (a t, 1))).2 = a t
    simp only [Equiv.apply_symm_apply, _root_.mul_one]
  inv_mul := fun a => funext fun t => by
    change (q (q.symm ((a t)⁻¹, a t))).1 * (q (q.symm ((a t)⁻¹, a t))).2 = 1
    simp only [Equiv.apply_symm_apply, inv_mul_cancel]
  mul_inv := fun a => funext fun t => by
    change (q (q.symm (a t, (a t)⁻¹))).1 * (q (q.symm (a t, (a t)⁻¹))).2 = 1
    simp only [Equiv.apply_symm_apply, mul_inv_cancel]

theorem ne_of_mem' {x y : ZFSet.{u}} (h : x ∈ y) : x ≠ y := fun e => by
  subst e
  exact ZFSet.mem_irrefl _ h

theorem two_equiv : Nonempty (Fin 2 ≃ (two.{u} : ZFSet.{u})) := by
  have h01 : (∅ : ZFSet.{u}) ≠ {∅} := ne_of_mem' (by simp)
  refine ⟨Equiv.ofBijective ![⟨∅, by simp [two]⟩, ⟨{∅}, by simp [two]⟩] ⟨?_, ?_⟩⟩
  · intro i j h
    have h' := congrArg Subtype.val h
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h' h01 | exact absurd h' h01.symm
  · rintro ⟨x, hx⟩
    have hx' : x = ∅ ∨ x = {∅} := by simpa [two] using hx
    rcases hx' with rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

theorem four_equiv : Nonempty (Fin 4 ≃ (four.{u} : ZFSet.{u})) := by
  have h01 : (∅ : ZFSet.{u}) ≠ {∅} := ne_of_mem' (by simp)
  have h02 : (∅ : ZFSet.{u}) ≠ two := ne_of_mem' (by simp [two])
  have h12 : ({∅} : ZFSet.{u}) ≠ two := ne_of_mem' (by simp [two])
  have h03 : (∅ : ZFSet.{u}) ≠ {∅, {∅}, two} := ne_of_mem' (by simp)
  have h13 : ({∅} : ZFSet.{u}) ≠ {∅, {∅}, two} := ne_of_mem' (by simp)
  have h23 : (two : ZFSet.{u}) ≠ {∅, {∅}, two} := ne_of_mem' (by simp)
  refine ⟨Equiv.ofBijective ![⟨∅, by simp [four]⟩, ⟨{∅}, by simp [four]⟩, ⟨two, by simp [four]⟩,
    ⟨{∅, {∅}, two}, by simp [four]⟩] ⟨?_, ?_⟩⟩
  · intro i j h
    have h' := congrArg Subtype.val h
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact absurd h' h01 | exact absurd h' h02 | exact absurd h' h03
      | exact absurd h' h12 | exact absurd h' h13 | exact absurd h' h23
      | exact absurd h' h01.symm | exact absurd h' h02.symm | exact absurd h' h03.symm
      | exact absurd h' h12.symm | exact absurd h' h13.symm | exact absurd h' h23.symm
  · rintro ⟨x, hx⟩
    have hx' : x = ∅ ∨ x = {∅} ∨ x = two ∨ x = {∅, {∅}, two} := by
      simpa only [four, ZFSet.mem_insert_iff, ZFSet.mem_singleton] using hx
    rcases hx' with rfl | rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩

theorem example_exists : ∃ A : InternalGroup ZSet.{u}, A.X.set = two ∧ A.P.set = four := by
  obtain ⟨a⟩ := two_equiv.{u}
  obtain ⟨b⟩ := four_equiv.{u}
  let g : Group (two.{u} : ZFSet.{u}) :=
    (a.symm.trans (Multiplicative.ofAdd : Fin 2 ≃ Multiplicative (Fin 2))).group
  exact ⟨withDomain ⟨two, g⟩ four
    (b.symm.trans ((finProdFinEquiv (m := 2) (n := 2)).symm.trans (a.prodCongr a))), rfl, rfl⟩

theorem example_not_standard (A : InternalGroup ZSet.{u}) (hX : A.X.set = two)
    (hP : A.P.set = four) : ¬ IsStandard A := by
  rintro ⟨h, -, -⟩
  rw [hX, hP] at h
  have h0 : (∅ : ZFSet.{u}) ∈ four.{u} := by simp [four]
  rw [h, ZFSet.mem_prod] at h0
  obtain ⟨a, -, b, -, h0⟩ := h0
  have : ({a} : ZFSet.{u}) ∈ ZFSet.pair a b := by simp [ZFSet.pair]
  rw [← h0] at this
  exact ZFSet.notMem_empty _ this

/-! ### Counting the objects -/

noncomputable def graph {x y : ZFSet.{u}} (f : x → y) : ZFSet.{u} :=
  ZFSet.range (fun a : x => ZFSet.pair a (f a))

theorem graph_inj {x y : ZFSet.{u}} {f g : x → y} (h : graph f = graph g) : f = g := by
  funext a
  have ha : ZFSet.pair a (f a) ∈ graph f := ZFSet.mem_range.2 ⟨a, rfl⟩
  rw [h] at ha
  obtain ⟨b, hb⟩ := ZFSet.mem_range.1 ha
  obtain ⟨h1, h2⟩ := ZFSet.pair_injective hb
  obtain rfl := Subtype.ext h1
  exact (Subtype.ext h2).symm

noncomputable def code (A : InternalGroup ZSet.{u}) : ZFSet.{u} :=
  ZFSet.pair A.X.set (ZFSet.pair A.P.set (ZFSet.pair A.I.set (ZFSet.pair (graph A.fst)
    (ZFSet.pair (graph A.snd) (ZFSet.pair (graph A.mul) (ZFSet.pair (graph A.one)
      (graph A.inv)))))))

theorem code_inj : Function.Injective code.{u} := by
  intro A B h
  obtain ⟨hX, h⟩ := ZFSet.pair_injective h
  obtain ⟨hP, h⟩ := ZFSet.pair_injective h
  obtain ⟨hI, h⟩ := ZFSet.pair_injective h
  obtain ⟨h1, h⟩ := ZFSet.pair_injective h
  obtain ⟨h2, h⟩ := ZFSet.pair_injective h
  obtain ⟨h3, h⟩ := ZFSet.pair_injective h
  obtain ⟨h4, h5⟩ := ZFSet.pair_injective h
  have fn : ∀ {P Q Y Z : ZSet.{u}} (_ : P = Q) (_ : Y = Z) (f : P ⟶ Y) (g : Q ⟶ Z),
      graph f = graph g → f ≍ g := by
    intro P Q Y Z h h' f g hfg
    subst h h'
    exact heq_of_eq (graph_inj hfg)
  have hX' : A.X = B.X := congrArg ZSet.mk hX
  have hP' : A.P = B.P := congrArg ZSet.mk hP
  have hI' : A.I = B.I := congrArg ZSet.mk hI
  exact mk_congr hX' hP' hI' (fn hP' hX' _ _ h1) (fn hP' hX' _ _ h2) (fn hP' hX' _ _ h3)
    (fn hI' hX' _ _ h4) (fn hX' hX' _ _ h5)

noncomputable def copyEquiv (s z : ZFSet.{u}) : s ≃ (({z} : ZFSet.{u}).prod s : ZFSet.{u}) :=
  Equiv.ofBijective (fun a => ⟨ZFSet.pair z a, ZFSet.pair_mem_prod.2 ⟨by simp, a.2⟩⟩)
    ⟨fun _ _ h => Subtype.ext (ZFSet.pair_injective (congrArg Subtype.val h)).2, fun p => by
      obtain ⟨a, ha, b, hb, h⟩ := ZFSet.mem_prod.1 p.2
      obtain rfl := ZFSet.mem_singleton.1 ha
      exact ⟨⟨b, hb⟩, Subtype.ext h.symm⟩⟩

noncomputable def copy (G : ZGroup.{u}) (z : ZFSet.{u}) : ZGroup.{u} :=
  ⟨({z} : ZFSet.{u}).prod G.set, (copyEquiv G.set z).symm.group⟩

theorem copy_inj (G : ZGroup.{u}) : Function.Injective (copy G) := by
  intro z z' h
  have hs : ({z} : ZFSet.{u}).prod G.set = ({z'} : ZFSet.{u}).prod G.set := congrArg ZGroup.set h
  have h1 : ZFSet.pair z (1 : G.set) ∈ ({z} : ZFSet.{u}).prod G.set :=
    ZFSet.pair_mem_prod.2 ⟨by simp, (1 : G.set).2⟩
  rw [hs] at h1
  exact ZFSet.mem_singleton.1 (ZFSet.pair_mem_prod.1 h1).1

noncomputable def copyIso (G : ZGroup.{u}) (z : ZFSet.{u}) : copy G z ≅ G :=
  letI := (copyEquiv G.set z).symm.group
  let m : (copy G z).set ≃* G.set := (copyEquiv G.set z).symm.mulEquiv
  { hom := m.toMonoidHom
    inv := m.symm.toMonoidHom
    hom_inv_id := DFunLike.ext (F := (copy G z).set →* (copy G z).set) _ _
      (fun x => m.symm_apply_apply x)
    inv_hom_id := DFunLike.ext (F := G.set →* G.set) _ _ (fun x => m.apply_symm_apply x) }

theorem exists_equiv : ∃ φ : ZGroup.{u} ≃ InternalGroup ZSet.{u},
    ∀ G, Nonempty (φ G ≅ ofGroup.obj G) := by
  let r := isIsomorphicSetoid (InternalGroup ZSet.{u})
  let f : ZGroup.{u} → Quotient r := fun G => Quotient.mk r (ofGroup.obj G)
  let g : InternalGroup ZSet.{u} → Quotient r := Quotient.mk r
  have key : ∀ c, Nonempty ({a // f a = c} ≃ {b // g b = c}) := by
    intro c
    obtain ⟨A, rfl⟩ := Quotient.exists_rep c
    let i : {a // f a = Quotient.mk r A} → {b // g b = Quotient.mk r A} :=
      fun a => ⟨ofGroup.obj a.1, a.2⟩
    let j : {b // g b = Quotient.mk r A} → {a // f a = Quotient.mk r A} :=
      fun b => ⟨copy (toGroup A) (code b.1),
        Quotient.sound ⟨ofGroup.mapIso (copyIso _ _) ≪≫ counit A⟩⟩
    obtain ⟨h, hh⟩ := Function.Embedding.schroeder_bernstein (f := i) (g := j)
      (fun a b h => Subtype.ext (ofGroup_inj (congrArg Subtype.val h)))
      (fun a b h => Subtype.ext (code_inj (copy_inj _ (congrArg Subtype.val h))))
    exact ⟨Equiv.ofBijective h hh⟩
  let φ := Equiv.ofFiberEquiv (f := f) (g := g) (fun c => (key c).some)
  refine ⟨φ, fun G => ?_⟩
  have h : g (φ G) = f G := Equiv.ofFiberEquiv_map _ G
  exact Quotient.exact h

end OMA.P_mo_409060_c2

open OMA.P_mo_409060_c2 OMA.S_mo_409060_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_409060_c2.main := by
  refine ⟨inferInstance, ⟨ofGroup_inj, fun A => ⟨?_, fun h => ⟨toGroup A, of_standard A h⟩⟩,
    example_exists, ?_⟩, ?_⟩
  · rintro ⟨G, rfl⟩
    exact standard_ofGroup G
  · rintro A hX hP ⟨G, rfl⟩
    exact example_not_standard _ hX hP (standard_ofGroup G)
  · obtain ⟨φ, h⟩ := exists_equiv
    exact strict ofGroup φ (fun G => (h G).some)
