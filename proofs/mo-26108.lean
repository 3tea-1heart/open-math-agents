import OMAStatements.S_mo_26108
import Mathlib.Tactic

section
open OMA.S_mo_26108

namespace OMA.P_mo_26108
variable {C : CartCat.{0}} {X Y T Z : C.Obj}

@[simp] lemma ic (f : C.Hom X Y) : C.comp (C.id Y) f = f := C.id_comp f
@[simp] lemma ci (f : C.Hom X Y) : C.comp f (C.id X) = f := C.comp_id f
@[simp] lemma fp (f : C.Hom T X) (g : C.Hom T Y) : C.comp (C.fst X Y) (C.pair f g) = f :=
  C.fst_pair f g
@[simp] lemma sp (f : C.Hom T X) (g : C.Hom T Y) : C.comp (C.snd X Y) (C.pair f g) = g :=
  C.snd_pair f g
@[simp] lemma tc (f : C.Hom T Z) : C.comp (C.toTerm Z) f = C.toTerm T := C.toTerm_unique _
@[simp] lemma ti : C.toTerm C.term = C.id C.term := (C.toTerm_unique _).symm
@[simp] lemma pu (h : C.Hom T (C.prod X Y)) :
    C.pair (C.comp (C.fst X Y) h) (C.comp (C.snd X Y) h) = h := C.pair_unique h
@[simp] lemma pc (f : C.Hom T X) (g : C.Hom T Y) (h : C.Hom Z T) :
    C.comp (C.pair f g) h = C.pair (C.comp f h) (C.comp g h) :=
  (C.pair_unique _).symm.trans (by simp [← C.comp_assoc])
@[simp] lemma pid : C.pair (C.fst X Y) (C.snd X Y) = C.id _ := by
  simpa using C.pair_unique (C.id (C.prod X Y))
lemma cg {f g : C.Hom X Y} (p : f = g) (h : C.Hom T X) : C.comp f h = C.comp g h := by rw [p]

def ringAt (R : CommRingObj C X) (T : C.Obj) : OrdinaryCommRing (C.Hom T X) where
  add f g := C.comp R.add (C.pair f g)
  zero := C.comp R.zero (C.toTerm T)
  neg f := C.comp R.neg f
  mul f g := C.comp R.mul (C.pair f g)
  one := C.comp R.one (C.toTerm T)
  add_assoc a b c := by
    simpa [prodMap, C.comp_assoc] using cg R.add_assoc (C.pair (C.pair a b) c)
  add_comm a b := by simpa [swap, C.comp_assoc] using cg R.add_comm (C.pair b a)
  zero_add a := by simpa [C.comp_assoc] using cg R.zero_add a
  add_neg a := by simpa [C.comp_assoc] using cg R.add_neg a
  mul_assoc a b c := by
    simpa [prodMap, C.comp_assoc] using cg R.mul_assoc (C.pair (C.pair a b) c)
  mul_comm a b := by simpa [swap, C.comp_assoc] using cg R.mul_comm (C.pair b a)
  one_mul a := by simpa [C.comp_assoc] using cg R.one_mul a
  right_distrib a b c := by
    simpa [prodMap, C.comp_assoc] using cg R.right_distrib (C.pair (C.pair a b) c)

def toNat (R : CommRingObj C X) : NatCommRing C X := by
  refine ⟨ringAt R, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> simp [ringAt, C.comp_assoc]

def ofNat (N : NatCommRing C X) : CommRingObj C X := by
  refine ⟨(N.ringAt _).add (C.fst X X) (C.snd X X), (N.ringAt _).zero, (N.ringAt _).neg (C.id X),
    (N.ringAt _).mul (C.fst X X) (C.snd X X), (N.ringAt _).one, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  simp [prodMap, swap, N.precomp_add, N.precomp_zero, N.precomp_mul,
    N.precomp_one, (N.ringAt _).add_assoc, (N.ringAt _).mul_assoc, (N.ringAt _).zero_add,
    (N.ringAt _).add_neg, (N.ringAt _).one_mul, (N.ringAt _).right_distrib]
  · exact (N.ringAt _).add_comm _ _
  · exact (N.ringAt _).mul_comm _ _

lemma mapB {k : C.Hom X Y} {f : C.Hom (C.prod X X) X} {g : C.Hom (C.prod Y Y) Y}
    (p : C.comp k f = C.comp g (prodMap C k k)) (a b : C.Hom T X) :
    C.comp k (C.comp f (C.pair a b)) = C.comp g (C.pair (C.comp k a) (C.comp k b)) := by
  simpa [prodMap, C.comp_assoc] using cg p (C.pair a b)

variable {R : CommRingObj C X} {S : CommRingObj C Y}

def idHom (R : CommRingObj C X) : RingObjHom R R :=
  ⟨C.id X, by simp [prodMap], by simp, by simp [prodMap], by simp⟩

def compHom {Q : CommRingObj C Z} (g : RingObjHom S Q) (f : RingObjHom R S) : RingObjHom R Q := by
  refine ⟨C.comp g.toHom f.toHom, ?_, ?_, ?_, ?_⟩ <;>
    simp [C.comp_assoc, f.map_add, f.map_zero, f.map_mul, f.map_one, g.map_zero, g.map_one,
      mapB g.map_add, mapB g.map_mul, prodMap]

lemma inv {U : ∀ {T}, C.Hom T X → Prop} (L K : Localization R U) :
    C.comp (K.desc _ _ L.inverts).toHom (L.desc _ _ K.inverts).toHom = C.id L.targetObj :=
  (L.desc_uniq _ _ L.inverts (compHom _ _)
      (by simp [compHom, C.comp_assoc, L.desc_comp, K.desc_comp])).trans
    (L.desc_uniq _ _ L.inverts (idHom _) (ic _)).symm

variable {A : Type} (r : OrdinaryCommRing A)
lemma cancel (a b c : A) (h : r.add a b = r.add a c) : b = c := by
  simpa [← r.add_assoc, r.add_comm _ a, r.add_neg, r.zero_add] using congrArg (r.add (r.neg a)) h
lemma zeromul (a : A) : r.mul r.zero a = r.zero :=
  cancel r (r.mul r.zero a) _ _ (by rw [← r.right_distrib, r.zero_add, r.add_comm, r.zero_add])
lemma ld (a b c : A) : r.mul a (r.add b c) = r.add (r.mul a b) (r.mul a c) := by
  rw [r.mul_comm, r.right_distrib, r.mul_comm b, r.mul_comm c]
lemma addNegOne (x : A) : r.add x (r.mul (r.neg r.one) x) = r.zero := by
  simpa only [r.one_mul, r.add_neg, zeromul] using (r.right_distrib r.one (r.neg r.one) x).symm

end OMA.P_mo_26108

open OMA.P_mo_26108

theorem OMA.solution : type_of% @OMA.S_mo_26108.main := by
  refine ⟨fun C X R => ⟨zeromul (ringAt R X) (C.id X),
      cancel (ringAt R X) R.neg _ _ (((ringAt R X).add_neg _).trans
        (((ringAt R X).add_comm _ _).trans R.add_neg).symm), ?_⟩,
    fun C X => ⟨toNat, ofNat, fun R => ?_, fun N => ?_⟩,
    fun C X R => ⟨{ R with
      smul := R.mul, smul_assoc := R.mul_assoc, one_smul := R.one_mul,
      add_smul := R.right_distrib, smul_add := ?_ }, rfl⟩,
    fun C X Y R S φ E => ⟨?_⟩,
    fun C X R U L K => ⟨_, _, inv L K, inv K L⟩,
    ⟨⟨⟨fun p => p.1 + p.2⟩, ⟨fun _ => 0⟩, ⟨Neg.neg⟩, ⟨fun p => p.1 * p.2⟩, ⟨fun _ => 1⟩,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩⟩
  · unfold HopfRingDistrib
    rw [R.right_distrib]
    simp [prodMap, diag, C.comp_assoc]
  · cases R
    simp [ofNat, toNat, ringAt]
  · obtain ⟨r, _, _, _, _, _⟩ := N
    simp only [toNat]
    congr
    funext T
    cases h : r T
    simp [ringAt, ofNat, *]
  · simpa [prodMap, ringAt] using ld (ringAt R _) (C.fst X (C.prod X X))
      (C.comp (C.fst X X) (C.snd _ _)) (C.comp (C.snd X X) (C.snd _ _))
  · have eqz {T : C.Obj} (a : C.Hom T E.obj) :
        C.comp φ.toHom (C.comp E.inc a) = C.comp S.zero (C.toTerm T) := by
      rw [← C.comp_assoc, E.condition]; simp [C.comp_assoc]
    have mono : IsMono C E.inc := fun a b h => by
      refine (E.uniq (C.comp E.inc a) ?_ a rfl).trans (E.uniq _ ?_ b h.symm).symm <;>
        simp [eqz, C.comp_assoc]
    have fc {T T' : C.Obj} (h : C.Hom T X) (hh) (k : C.Hom T' T) :
        C.comp E.inc (C.comp (E.lift h hh) k) = C.comp h k := by rw [← C.comp_assoc, E.fac]
    let a := E.lift (C.comp R.add (prodMap C E.inc E.inc)) (by
      simp [prodMap, mapB φ.map_add, eqz, C.comp_assoc]
      exact (ringAt S _).zero_add _)
    let z := E.lift R.zero (by simp [φ.map_zero, C.comp_assoc])
    let m := E.lift (C.comp R.mul (prodMap C (C.id X) E.inc)) (by
      simp [prodMap, mapB φ.map_mul, eqz, C.comp_assoc]
      exact ((ringAt S _).mul_comm _ _).trans (zeromul _ _))
    refine ⟨⟨a, z, C.comp m (C.pair (C.comp (C.comp R.neg R.one) (C.toTerm _)) (C.id _)), m,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, mono, E.fac _ _, E.fac _ _, E.fac _ _⟩
    all_goals apply mono
    all_goals simp [a, z, m, fc, E.fac, prodMap, swap, C.comp_assoc]
    · exact (ringAt R _).add_assoc _ _ _
    · exact (ringAt R _).add_comm _ _
    · exact (ringAt R _).zero_add _
    · exact addNegOne (ringAt R _) _
    · simpa [prodMap, C.comp_assoc] using cg R.mul_assoc (prodMap C (C.id _) E.inc)
    · exact (ringAt R _).one_mul _
    · exact ld (ringAt R _) _ _ _
    · simpa [prodMap, C.comp_assoc] using cg R.right_distrib (prodMap C (C.id _) E.inc)
  all_goals apply ULift.ext
  all_goals funext p
  all_goals simp [typeCartCat, prodMap, swap] <;> ring

end
