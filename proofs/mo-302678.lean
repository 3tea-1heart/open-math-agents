import OMAStatements.S_mo_302678
import Mathlib

-- Problem: mo-302678
-- Upstream: https://mathoverflow.net/questions/302678
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

namespace OMA.Aux_mo_302678

open OMA.S_mo_302678

universe u v w

variable {K : Strict2Cat.{u,v,w}} {A B C X : K.Obj}

def T {f g : K.Hom A B} (a : K.TwoCell f g) : Σ f g : K.Hom A B, K.TwoCell f g := ⟨f, g, a⟩

theorem T_get {f g : K.Hom A B} {a b : K.TwoCell f g} (h : T a = T b) : a = b := by
  cases h; rfl

theorem cv {f g h f' g' h' : K.Hom A B} {a : K.TwoCell f g} {b : K.TwoCell g h}
    {a' : K.TwoCell f' g'} {b' : K.TwoCell g' h'} (ha : T a = T a') (hb : T b = T b') :
    T (K.vcomp a b) = T (K.vcomp a' b') := by
  cases ha; cases hb; rfl

theorem cL (f : K.Hom A B) {g h g' h' : K.Hom B C} {a : K.TwoCell g h} {a' : K.TwoCell g' h'}
    (ha : T a = T a') : T (K.whiskerL f a) = T (K.whiskerL f a') := by
  cases ha; rfl

theorem cR (f : K.Hom B C) {g h g' h' : K.Hom A B} {a : K.TwoCell g h} {a' : K.TwoCell g' h'}
    (ha : T a = T a') : T (K.whiskerR a f) = T (K.whiskerR a' f) := by
  cases ha; rfl

theorem T_sq {f g f' g' : K.Hom A B} {a : K.TwoCell f g} {b : K.TwoCell f' g'} (h : f = f')
    (h' : g = g') (e : K.vcomp a (eqToTwoCell K h') = K.vcomp (eqToTwoCell K h) b) :
    T a = T b := by
  subst h h'
  exact congrArg T ((K.vcomp_id2 a).symm.trans (e.trans (K.id2_vcomp b)))

def conj {f g f' g' : K.Hom A B} (h : f = f') (h' : g = g') (a : K.TwoCell f g) :
    K.TwoCell f' g' := h ▸ h' ▸ a

theorem T_conj {f g f' g' : K.Hom A B} (h : f = f') (h' : g = g') (a : K.TwoCell f g) :
    T (conj h h' a) = T a := by
  subst h h'; rfl

theorem T_pre {f g h : K.Hom A B} (e : f = g) (a : K.TwoCell g h) :
    T (K.vcomp (eqToTwoCell K e) a) = T a := by
  subst e; exact congrArg T (K.id2_vcomp a)

theorem T_id {f g : K.Hom A B} (e : f = g) : T (eqToTwoCell K e) = T (K.id2 f) := by
  subst e; rfl

def unitAt (d : Adjunction K A B) (y : K.Hom A X) : K.TwoCell y (K.comp1 d.f (K.comp1 d.u y)) :=
  conj (K.id1_comp1 y) (K.assoc1 d.f d.u y) (K.whiskerR d.unit y)

def counitAt (d : Adjunction K A B) (k : K.Hom B X) : K.TwoCell (K.comp1 d.u (K.comp1 d.f k)) k :=
  conj (K.assoc1 d.u d.f k) (K.id1_comp1 k) (K.whiskerR d.counit k)

theorem unit_nat (d : Adjunction K A B) {y z : K.Hom A X} (a : K.TwoCell y z) :
    K.vcomp a (unitAt d z) = K.vcomp (unitAt d y) (K.whiskerL d.f (K.whiskerL d.u a)) :=
  T_get ((cv (T_sq _ _ (K.whiskerL_id1 a)).symm (T_conj _ _ _)).trans
    ((congrArg T (K.interchange d.unit a).symm).trans
      (cv (T_conj _ _ _).symm (T_sq _ _ (K.whiskerL_comp1 _ _ a)))))

theorem counit_nat (d : Adjunction K A B) {y z : K.Hom B X} (a : K.TwoCell y z) :
    K.vcomp (K.whiskerL d.u (K.whiskerL d.f a)) (counitAt d z) = K.vcomp (counitAt d y) a :=
  T_get ((cv (T_sq _ _ (K.whiskerL_comp1 _ _ a)).symm (T_conj _ _ _)).trans
    ((congrArg T (K.interchange d.counit a).symm).trans
      (cv (T_conj _ _ _).symm (T_sq _ _ (K.whiskerL_id1 a)))))

theorem triF (d : Adjunction K A B) (k : K.Hom B X) :
    K.vcomp (unitAt d (K.comp1 d.f k)) (K.whiskerL d.f (counitAt d k)) = K.id2 (K.comp1 d.f k) := by
  refine T_get ((cv ((T_conj _ _ _).trans (T_sq _ _ (K.whiskerR_comp1 _ _ _)))
    ((cL _ (T_conj _ _ _)).trans ((T_sq _ _ (K.whiskerL_whiskerR _ _ _)).trans
      (cR _ (T_pre (K.assoc1 d.f d.u d.f) _).symm)))).trans ?_)
  rw [← K.whiskerR_vcomp, d.triL]
  exact (cR _ ((T_pre _ _).trans (T_id _))).trans (congrArg T (K.whiskerR_id2 _ _))

theorem triU (d : Adjunction K A B) (k : K.Hom A X) :
    K.vcomp (K.whiskerL d.u (unitAt d k)) (counitAt d (K.comp1 d.u k)) = K.id2 (K.comp1 d.u k) := by
  refine T_get ((cv ((cL _ (T_conj _ _ _)).trans (T_sq _ _ (K.whiskerL_whiskerR _ _ _)))
    ((T_conj _ _ _).trans ((T_sq _ _ (K.whiskerR_comp1 _ _ _)).trans
      (cR _ (T_pre (K.assoc1 d.u d.f d.u).symm _).symm)))).trans ?_)
  rw [← K.whiskerR_vcomp, d.triR]
  exact (cR _ ((T_pre _ _).trans (T_id _))).trans (congrArg T (K.whiskerR_id2 _ _))

def leftExt (d : Adjunction K A B) (y : K.Hom A X) : IsLeftExt K y d.f (K.comp1 d.u y) where
  equiv k := ⟨fun a => K.vcomp (unitAt d y) (K.whiskerL d.f a),
    fun b => K.vcomp (K.whiskerL d.u b) (counitAt d k),
    fun a => by
      dsimp only
      rw [K.whiskerL_vcomp, K.vassoc, counit_nat, ← K.vassoc, triU, K.id2_vcomp],
    fun b => by
      dsimp only
      rw [K.whiskerL_vcomp, ← K.vassoc, ← unit_nat, K.vassoc, triF, K.vcomp_id2]⟩
  natural a b := by simp [K.whiskerL_vcomp, K.vassoc]

def rightExt (d : Adjunction K A B) (y : K.Hom B X) : IsRightExt K y d.u (K.comp1 d.f y) where
  equiv k := ((leftExt d k).equiv y).symm
  natural a b := by simp [leftExt, K.whiskerL_vcomp, K.vassoc]

theorem leftAux {y : K.Hom A X} {f : K.Hom A B} {e e' : K.Hom B X} (L : IsLeftExt K y f e)
    (L' : IsLeftExt K y f e') : K.vcomp ((L.equiv e').symm (L'.equiv e' (K.id2 e')))
      ((L'.equiv e).symm (L.equiv e (K.id2 e))) = K.id2 e := by
  apply (L.equiv e).injective
  simp [L.natural, ← L'.natural, K.id2_vcomp]

theorem rightAux {y : K.Hom B X} {g : K.Hom B A} {e e' : K.Hom A X} (R : IsRightExt K y g e)
    (R' : IsRightExt K y g e') : K.vcomp ((R'.equiv e).symm (R.equiv e (K.id2 e)))
      ((R.equiv e').symm (R'.equiv e' (K.id2 e'))) = K.id2 e := by
  apply (R.equiv e).injective
  simp [R.natural, ← R'.natural, K.vcomp_id2]

def trivialK : Strict2Cat.{1,0,0} := by
  refine' { Obj := ULift Bool, Hom := fun _ _ => Unit, TwoCell := fun _ _ => Unit, .. } <;>
    intros <;> first | rfl | exact ()

def trivialY : AmbidextrousYoneda trivialK := by
  refine' { P := id, Psharp := id, mate := Equiv.refl Unit, mate2 := Equiv.refl Unit, .. } <;>
    intros <;> first | rfl | exact () | exact ⟨fun _ => Equiv.refl _, fun _ _ => rfl⟩

end OMA.Aux_mo_302678

theorem OMA.solution : type_of% @OMA.S_mo_302678.main := by
  open OMA.S_mo_302678 OMA.Aux_mo_302678 in
  refine ⟨fun K A B X d y y' => ⟨⟨leftExt d y⟩, ⟨rightExt d y'⟩⟩, fun K Y A B d eL eR L R => ?_,
    trivialK, trivialY, ⟨false⟩, ⟨true⟩, ⟨(), (), (), (), rfl, rfl⟩, fun h => nomatch h⟩
  have L' := Y.yoneda_leftExt d.f
  have i : TwoIso K eL _ := ⟨_, _, leftAux L L', leftAux L' L⟩
  have j : TwoIso K (Y.mate (K.comp1 (Y.y B) (Y.Pmap d.f))) eR := by
    rw [Y.mate_postcomp, Y.mate_y]
    exact ⟨_, _, rightAux (rightExt d _) R, rightAux R (rightExt d _)⟩
  exact ⟨⟨K.vcomp (Y.mate2 i.inv) j.hom, K.vcomp j.inv (Y.mate2 i.hom),
    by rw [K.vassoc, ← K.vassoc j.hom, j.hom_inv, K.id2_vcomp, ← Y.mate2_vcomp, i.hom_inv,
      Y.mate2_id],
    by rw [K.vassoc, ← K.vassoc (Y.mate2 i.hom), ← Y.mate2_vcomp, i.inv_hom, Y.mate2_id,
      K.id2_vcomp, j.inv_hom]⟩⟩
