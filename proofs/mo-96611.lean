import OMAStatements.S_mo_96611
import Mathlib.Tactic

namespace OMA.P_mo_96611
open OMA.S_mo_96611

variable {C : StrictTwoCat} {a b c : C.Obj}

def can {f g : C.Hom a b} (p : f = g) : C.Two f g := p ▸ C.id2 f

theorem can_id (f : C.Hom a b) : C.id2 f = can rfl := rfl

theorem can_v {f g h : C.Hom a b} (p : f = g) (q : g = h) :
    C.vcomp (can q) (can p) = can (p.trans q) := by
  subst p q; exact C.vcomp_id_left _

theorem can_h {f f' : C.Hom a b} {g g' : C.Hom b c} (p : g = g') (q : f = f') :
    C.hcomp (can p) (can q) = can (congrArg₂ C.comp1 p q) := by
  subst p q; exact C.hcomp_id _ _

theorem can_cast {f g f' g' : C.Hom a b} (p : f = g) (q : f = f') (r : g = g') :
    castTwo q r (can p) = can (q.symm.trans (p.trans r)) := by
  subst p q r; rfl

def point (D C : StrictTwoCat) (x : C.Obj) : StrictTwoFunctor D C where
  obj _ := x
  map1 _ := C.id1 x
  map2 _ := C.id2 _
  map1_id _ := rfl
  map1_comp _ _ := (C.comp1_id_left _).symm
  map2_id _ := rfl
  map2_vcomp _ _ := (C.vcomp_id_left _).symm
  map2_hcomp _ _ := by simp only [can_id, can_h, can_cast]

def pointNat {D : StrictTwoCat} {x : C.Obj} (h : C.Hom x x) :
    PseudoNatTrans (strictToPseudo (point D C x)) (strictToPseudo (point D C x)) := by
  refine ⟨⟨fun _ => h, fun _ => can ((C.comp1_id_left h).trans (C.comp1_id_right h).symm),
    ?_, ?_, ?_⟩, fun _ => can ((C.comp1_id_right h).trans (C.comp1_id_left h).symm), ?_, ?_⟩ <;>
  intros <;> delta strictToPseudo point <;> simp only [can_id, can_cast, can_h, can_v]

def one (M : Type) [AddCommMonoid M] : StrictTwoCat where
  Obj := PUnit
  Hom _ _ := PUnit
  Two _ _ := M
  id1 _ := ⟨⟩
  comp1 _ _ := ⟨⟩
  comp1_assoc _ _ _ := rfl
  comp1_id_left _ := rfl
  comp1_id_right _ := rfl
  id2 _ := 0
  vcomp := (· + ·)
  vcomp_assoc := add_assoc
  vcomp_id_left := zero_add
  vcomp_id_right := add_zero
  hcomp := (· + ·)
  hcomp_id _ _ := zero_add 0
  interchange := add_add_add_comm
  hcomp_assoc := add_assoc
  hcomp_id_left := zero_add
  hcomp_id_right := add_zero

theorem point_unique (F : StrictTwoFunctor (one PUnit) C) :
    point _ C (F.obj ⟨⟩) = F := by
  obtain ⟨o, m, n, hm, _, hn, _, _⟩ := F
  obtain rfl : @m = fun a _ _ => C.id1 (o a) := by funext a _ _; exact hm a
  obtain rfl : @n = fun a _ _ _ _ => C.id2 (C.id1 (o a)) := by funext _ _ f _ _; exact hn f
  rfl

def disc : StrictTwoCat where
  Obj := PUnit
  Hom _ _ := ℕ
  Two f g := PLift (f = g)
  id1 _ := (0 : ℕ)
  comp1 := Nat.add
  comp1_assoc := Nat.add_assoc
  comp1_id_left := Nat.zero_add
  comp1_id_right := Nat.add_zero
  id2 _ := ⟨rfl⟩
  vcomp q p := ⟨p.down.trans q.down⟩
  vcomp_assoc _ _ _ := rfl
  vcomp_id_left _ := rfl
  vcomp_id_right _ := rfl
  hcomp q p := ⟨congrArg₂ Nat.add q.down p.down⟩
  hcomp_id _ _ := rfl
  interchange _ _ _ _ := rfl
  hcomp_assoc _ _ _ := rfl
  hcomp_id_left _ := Subsingleton.elim _ _
  hcomp_id_right _ := rfl

def L (v : ℕ) : LaxNatTrans (strictToPseudo (point disc (one ℕ) ⟨⟩))
    (strictToPseudo (point disc (one ℕ) ⟨⟩)) where
  app _ := ⟨⟩
  nat f := Nat.mul v f
  nat_two α := by obtain ⟨rfl⟩ := α; exact Nat.add_comm _ _
  nat_id _ := rfl
  nat_comp g f := by simp [strictToPseudo, point, one, disc, castTwo]; exact Nat.mul_add _ _ _

theorem pseudo_unique {F G : Pseudofunctor C (one ℕ)} (η θ : PseudoNatTrans F G) : η = θ := by
  obtain ⟨⟨o, m, _, _, _⟩, i, h, _⟩ := η
  obtain ⟨⟨o', m', _, _, _⟩, i', h', _⟩ := θ
  obtain rfl : o = o' := funext fun _ => rfl
  obtain rfl : @m = @m' := by
    funext a b f
    exact (Nat.add_eq_zero_iff.1 (h f)).2.trans (Nat.add_eq_zero_iff.1 (h' f)).2.symm
  obtain rfl : @i = @i' := by
    funext a b f
    exact (Nat.add_eq_zero_iff.1 (h f)).1.trans (Nat.add_eq_zero_iff.1 (h' f)).1.symm
  rfl

end OMA.P_mo_96611

open OMA.S_mo_96611 OMA.P_mo_96611 in
theorem OMA.solution : type_of% @OMA.S_mo_96611.main := by
  refine ⟨one PUnit, disc, one ℕ, ⟨disc, fun _ _ s => s.objEquiv.symm.trans
    ⟨point _ _, fun F => F.obj ⟨⟩, fun _ => rfl, point_unique⟩,
    fun _ _ _ _ s s' K P hp H => ?_⟩, fun T P₁ P₂ P₃ _ s₁ s₂ s₃ => ⟨fun q => ?_⟩⟩
  · refine (congrArg (point _ _) ?_).trans (point_unique _)
    exact s'.objEquiv.symm_apply_eq.2 ((hp _).trans (congrArg _ (s.objEquiv.apply_symm_apply H))).symm
  have all : ∀ b (f g : P₃.Hom b b), Nonempty (P₃.Two f g) := fun b f g => by
    obtain ⟨a, ⟨w⟩⟩ := q.ess_surj_obj b
    obtain ⟨u, ⟨x⟩⟩ := q.ess_surj_hom (P₃.comp1 (P₃.comp1 w.invFun f) w.toFun)
    obtain ⟨v, ⟨y⟩⟩ := q.ess_surj_hom (P₃.comp1 (P₃.comp1 w.invFun g) w.toFun)
    obtain rfl : u = v := (s₁.homEquiv _ _).injective (pseudo_unique _ _)
    have l := P₃.hcomp (P₃.hcomp w.counit.inv (P₃.id2 f)) w.counit.inv
    have m := P₃.hcomp (P₃.id2 w.toFun) (P₃.hcomp (P₃.vcomp y.hom x.inv) (P₃.id2 w.invFun))
    have r := P₃.hcomp (P₃.hcomp w.counit.hom (P₃.id2 g)) w.counit.hom
    simp only [P₃.comp1_assoc, P₃.comp1_id_left, P₃.comp1_id_right] at l m r
    exact ⟨P₃.vcomp r (P₃.vcomp m l)⟩
  obtain ⟨a, ha⟩ := s₂.objEquiv.surjective (strictToPseudo (point disc (one ℕ) ⟨⟩))
  have two : ∀ f g : P₂.Hom a a, Nonempty (P₂.Two f g) := fun f g => by
    obtain ⟨b, hb⟩ := s₃.objEquiv.surjective (strictToPseudo (point (one PUnit) P₂ a))
    have lift : ∀ η θ : PseudoNatTrans (s₃.objEquiv b) (s₃.objEquiv b),
        Nonempty (P₂.Two (η.app ⟨⟩) (θ.app ⟨⟩)) :=
      (s₃.homEquiv b b).surjective.forall₂.2 fun u v =>
        (all b u v).map fun e => (s₃.twoEquiv u v e).app ⟨⟩
    rw [hb] at lift
    exact lift (pointNat f) (pointNat g)
  have lift : ∀ η θ : LaxNatTrans (s₂.objEquiv a) (s₂.objEquiv a), Nonempty (Modification η θ) :=
    (s₂.homEquiv a a).surjective.forall₂.2 fun f g => (two f g).map (s₂.twoEquiv f g)
  rw [ha] at lift
  obtain ⟨m⟩ := lift (L 1) (L 0)
  have key : ∀ n : ℕ, n + 0 + 1 * 1 ≠ 0 * 1 + (0 + n) := by omega
  exact key _ (m.naturality (a := ⟨⟩) (b := ⟨⟩) (1 : ℕ))
