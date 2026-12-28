import OMAStatements.S_mo_466899
import Mathlib
-- Credit: @pankajarm

namespace OMA.X150w5A

open OMA.S_mo_466899

instance (A : PreAddCat) (X Y : A.Obj) : AddCommGroup (A.Hom X Y) :=
  letI : Add (A.Hom X Y) := ⟨A.add⟩
  letI : Zero (A.Hom X Y) := ⟨A.zero X Y⟩
  letI : Neg (A.Hom X Y) := ⟨A.neg⟩
  { AddGroup.ofLeftAxioms A.add_assoc A.zero_add fun a => (A.add_comm _ _).trans (A.add_neg a) with
    add_comm := A.add_comm }

def comp₂ (A : PreAddCat) (X Y Z : A.Obj) : A.Hom Y Z →+ A.Hom X Y →+ A.Hom X Z :=
  AddMonoidHom.mk' (fun g => AddMonoidHom.mk' (A.comp g) (A.comp_add g)) fun g g' =>
    AddMonoidHom.ext (A.add_comp g g')

/-! ## Quotient of a category with abelian hom groups by an ideal -/

section quot

variable {O : Type} (H : O → O → Type) [∀ X Y, AddCommGroup (H X Y)]
  (c : ∀ X Y Z, H Y Z →+ H X Y →+ H X Z) (N : ∀ X Y, AddSubgroup (H X Y))
  (hl : ∀ X Y Z (g : H Y Z), ∀ f ∈ N X Y, c X Y Z g f ∈ N X Z)
  (hr : ∀ X Y Z, ∀ g ∈ N Y Z, ∀ f, c X Y Z g f ∈ N X Z)

def qc (X Y Z : O) : H Y Z ⧸ N Y Z →+ H X Y ⧸ N X Y →+ H X Z ⧸ N X Z :=
  QuotientAddGroup.lift _
    (QuotientAddGroup.lift (N X Y) ((c X Y Z).compr₂ (QuotientAddGroup.mk' (N X Z))).flip
      fun f hf => AddMonoidHom.mem_ker.2 <| AddMonoidHom.ext fun g =>
        (QuotientAddGroup.eq_zero_iff _).2 (hl _ _ _ g f hf)).flip
    fun g hg => AddMonoidHom.mem_ker.2 <| by
      ext f
      exact (QuotientAddGroup.eq_zero_iff _).2 (hr _ _ _ g hg f)

def quotCat (e : ∀ X, H X X) (h1 : ∀ X Y f, c X Y Y (e Y) f = f) (h2 : ∀ X Y f, c X X Y f (e X) = f)
    (h3 : ∀ W X Y Z h g f, c W X Z (c X Y Z h g) f = c W Y Z h (c W X Y g f))
    (z : O) (zl : ∀ X (f : H z X), f = 0) (zr : ∀ X (f : H X z), f = 0) : PreAddCat where
  Obj := O
  Hom X Y := H X Y ⧸ N X Y
  id X := QuotientAddGroup.mk (e X)
  comp g f := qc H c N hl hr _ _ _ g f
  id_comp := by rintro X Y ⟨f⟩; exact congrArg QuotientAddGroup.mk (h1 _ _ f)
  comp_id := by rintro X Y ⟨f⟩; exact congrArg QuotientAddGroup.mk (h2 _ _ f)
  comp_assoc := by rintro W X Y Z ⟨h⟩ ⟨g⟩ ⟨f⟩; exact congrArg QuotientAddGroup.mk (h3 _ _ _ _ h g f)
  zero _ _ := 0
  add f g := f + g
  neg f := -f
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_neg := add_neg_cancel
  comp_zero _ := map_zero _
  zero_comp _ := by simp
  comp_add _ := map_add _
  add_comp _ _ _ := by simp
  zeroObj := z
  zeroObj_hom_left := by rintro X ⟨f⟩; exact congrArg QuotientAddGroup.mk (zl _ f)
  zeroObj_hom_right := by rintro X ⟨f⟩; exact congrArg QuotientAddGroup.mk (zr _ f)

end quot

/-! ## Stable quotient -/

def I (A : PreAddCat) (P : A.Obj → Prop) (X Y : A.Obj) : AddSubgroup (A.Hom X Y) where
  carrier := {f | FactorIdeal A P f}
  add_mem' := FactorIdeal.add
  zero_mem' := FactorIdeal.zero X Y
  neg_mem' := FactorIdeal.neg

theorem FI {A : PreAddCat} {P : A.Obj → Prop} {X Y : A.Obj} {f : A.Hom X Y}
    (hf : FactorIdeal A P f) {W Z : A.Obj} (h : A.Hom Y Z) (k : A.Hom W X) :
    FactorIdeal A P (A.comp h (A.comp f k)) := by
  induction hf with
  | zero => rw [A.zero_comp, A.comp_zero]; exact .zero _ _
  | factor hp g l => rw [A.comp_assoc, ← A.comp_assoc h]; exact .factor hp _ _
  | add _ _ a b => rw [A.add_comp, A.comp_add]; exact .add a b
  | neg _ a =>
    show FactorIdeal A P (((comp₂ A _ _ _ h).comp ((comp₂ A W _ _).flip k)) (-_))
    rw [map_neg]; exact .neg a

def stabCat (A : PreAddCat) (P : A.Obj → Prop) : PreAddCat :=
  quotCat A.Hom (comp₂ A) (I A P)
    (fun _ _ _ g f hf => by have := FI hf g (A.id _); rwa [A.comp_id] at this)
    (fun _ _ _ g hg f => by have := FI hg (A.id _) f; rwa [A.id_comp] at this)
    A.id (fun _ _ => A.id_comp) (fun _ _ => A.comp_id) (fun _ _ _ _ => A.comp_assoc)
    A.zeroObj A.zeroObj_hom_left A.zeroObj_hom_right

def Fhom {A B : PreAddCat} (F : AddFunctor A B) (X Y : A.Obj) :
    A.Hom X Y →+ B.Hom (F.obj X) (F.obj Y) := AddMonoidHom.mk' F.map F.map_add

theorem F_kill {A B : PreAddCat} {P : A.Obj → Prop} (F : AddFunctor A B)
    (hF : ∀ p, P p → F.map (A.id p) = B.zero (F.obj p) (F.obj p))
    {X Y : A.Obj} {f : A.Hom X Y} (hf : FactorIdeal A P f) : Fhom F X Y f = 0 := by
  induction hf with
  | zero => exact map_zero _
  | factor hp g h =>
    show F.map (A.comp g h) = B.zero _ _
    rw [F.map_comp, ← A.id_comp h, F.map_comp, hF _ hp, B.zero_comp, B.comp_zero]
  | add _ _ a b => exact (map_add (Fhom F _ _) _ _).trans (by rw [a, b, add_zero])
  | neg _ a => exact (map_neg (Fhom F _ _) _).trans (by rw [a, neg_zero])

def stabData (A : PreAddCat) (P : A.Obj → Prop) : StableQuotientData A P where
  cat := stabCat A P
  quot := ⟨fun X => X, QuotientAddGroup.mk, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl⟩
  quot_full := QuotientAddGroup.mk_surjective
  quot_ker _ _ := QuotientAddGroup.eq_iff_sub_mem
  kills_P p hp := (QuotientAddGroup.eq_zero_iff _).2 (A.id_comp (A.id p) ▸ .factor hp _ _)
  univ B F hF :=
    ⟨⟨F.obj, fun {X Y : A.Obj} q => QuotientAddGroup.lift _ (Fhom F X Y) (fun _ => F_kill F hF) q, F.map_id,
      by rintro X Y Z ⟨g⟩ ⟨f⟩; exact F.map_comp g f, fun _ _ => map_add _ _ _,
      fun _ _ => map_zero _⟩, fun _ => rfl, fun _ => HEq.rfl⟩

/-! ## Freyd envelope -/

section freyd
variable {T : PreAddCat}

def FH (A B : FreydObj T) : AddSubgroup (T.Hom A.tgt B.tgt) :=
  (comp₂ T A.src B.src B.tgt B.mor).range.comap ((comp₂ T A.src A.tgt B.tgt).flip A.mor)

def FN (A B : FreydObj T) : AddSubgroup (FH A B) :=
  (comp₂ T A.tgt B.src B.tgt B.mor).range.addSubgroupOf _

def fc (A B C : FreydObj T) : FH B C →+ FH A B →+ FH A C :=
  AddMonoidHom.mk' (fun g => AddMonoidHom.mk' (fun f => ⟨T.comp g.1 f.1, by
      obtain ⟨s, hs⟩ := f.2
      obtain ⟨t, ht⟩ := g.2
      change T.comp B.mor s = T.comp f.1 A.mor at hs
      change T.comp C.mor t = T.comp g.1 B.mor at ht
      exact ⟨T.comp t s, show T.comp C.mor (T.comp t s) = T.comp (T.comp g.1 f.1) A.mor by
        rw [← T.comp_assoc, ht, T.comp_assoc, hs, T.comp_assoc]⟩⟩)
    fun _ _ => Subtype.ext (T.comp_add _ _ _))
    fun _ _ => AddMonoidHom.ext fun _ => Subtype.ext (T.add_comp _ _ _)

def freydCat (T : PreAddCat) : PreAddCat :=
  quotCat (fun A B : FreydObj T => FH A B) fc FN
    (fun X Y Z g f ⟨r, hr⟩ => by
      obtain ⟨s, hs⟩ := g.2
      change T.comp Y.mor r = f.1 at hr
      change T.comp Z.mor s = T.comp g.1 Y.mor at hs
      exact ⟨T.comp s r, show T.comp Z.mor (T.comp s r) = T.comp g.1 f.1 by
        rw [← T.comp_assoc, hs, T.comp_assoc, hr]⟩)
    (fun _ _ _ g ⟨r, hr⟩ f => ⟨T.comp r f.1,
      (T.comp_assoc _ _ _).symm.trans (congrArg (T.comp · f.1) hr)⟩)
    (fun A => ⟨T.id A.tgt, T.id A.src, (T.comp_id _).trans (T.id_comp _).symm⟩)
    (fun _ _ _ => Subtype.ext (T.id_comp _)) (fun _ _ _ => Subtype.ext (T.comp_id _))
    (fun _ _ _ _ _ _ _ => Subtype.ext (T.comp_assoc _ _ _))
    ⟨T.zeroObj, T.zeroObj, T.zero _ _⟩
    (fun _ _ => Subtype.ext (T.zeroObj_hom_left _ _)) (fun _ _ => Subtype.ext (T.zeroObj_hom_right _ _))

def embedF (T : PreAddCat) : AddFunctor T (freydCat T) where
  obj X := ⟨T.zeroObj, X, T.zero _ _⟩
  map f := QuotientAddGroup.mk ⟨f, T.zero _ _, (T.zero_comp _).trans (T.comp_zero _).symm⟩
  map_id _ := rfl
  map_comp _ _ := rfl
  map_add _ _ := rfl
  map_zero _ _ := rfl

def freydData (T : PreAddCat) : FreydEnvelopeData T where
  cat := freydCat T
  mkObj A := A
  mkObj_surj M := ⟨M, rfl⟩
  mkHom α := QuotientAddGroup.mk ⟨α.fTgt, α.fSrc, α.comm⟩
  mkHom_ker _ _ := QuotientAddGroup.eq_iff_sub_mem
  embed := embedF T
  embed_full h := QuotientAddGroup.induction_on h fun a => ⟨a.1, rfl⟩
  embed_faithful f g h := by
    obtain ⟨s, hs⟩ := QuotientAddGroup.eq_iff_sub_mem.1 h
    exact sub_eq_zero.1 (hs.symm.trans (T.zero_comp s))
  cokernel_proj A := QuotientAddGroup.mk ⟨T.id A.tgt, T.zero _ _, (T.comp_zero _).trans (T.comp_zero _).symm⟩
  cokernel_zero _ := (QuotientAddGroup.eq_zero_iff _).2 ⟨T.id _, (T.comp_id _).trans (T.id_comp _).symm⟩
  cokernel_univ _ _ ψ := QuotientAddGroup.induction_on ψ fun t h =>
    ⟨QuotientAddGroup.mk ⟨t.1, (QuotientAddGroup.eq_zero_iff (N := FN _ _) _).1 h⟩,
      congrArg QuotientAddGroup.mk (Subtype.ext (T.comp_id _)), fun χ =>
      QuotientAddGroup.induction_on χ fun u hu => by
        obtain ⟨s, hs⟩ := QuotientAddGroup.eq_iff_sub_mem.1 hu
        exact QuotientAddGroup.eq_iff_sub_mem.2 ⟨s, hs.trans (congrArg (· - _) (T.comp_id u.1))⟩⟩

end freyd

theorem split_id_zero (T : PreAddCat) (hT : IsSplitPreAdd T) (A : (freydData T).cat.Obj) :
    (QuotientAddGroup.mk ((freydData T).cat.id A) :
      _ ⧸ I _ (fun A => ∃ X, A = (freydData T).embed.obj X) A A) = 0 := by
  obtain ⟨C, p, i, s, hpf, hpi, hsum⟩ := hT A.mor
  have e : (freydData T).cat.id A = (freydData T).cat.comp
      ((freydData T).mkHom (A := (embedF T).obj C) (B := A)
        ⟨T.zero _ _, i, (T.comp_zero _).trans (T.comp_zero _).symm⟩)
      ((freydData T).mkHom (B := (embedF T).obj C) ⟨T.zero _ _, p, (T.zero_comp _).trans hpf.symm⟩) :=
    (QuotientAddGroup.eq_iff_sub_mem (N := FN A A)).2 ⟨s, eq_sub_of_add_eq hsum⟩
  exact (QuotientAddGroup.eq_zero_iff _).2 (e ▸ .factor ⟨C, rfl⟩ _ _)

/-! ## A concrete split nontrivial category -/

def bcat : PreAddCat :=
  quotCat (fun a b : Bool => Matrix (Fin b.toNat) (Fin a.toNat) (ZMod 2))
    (fun _ _ _ => AddMonoidHom.mk' (fun g => AddMonoidHom.mk' (g * ·) (Matrix.mul_add g))
      fun g g' => AddMonoidHom.ext (Matrix.add_mul g g'))
    (fun _ _ => ⊥) (by simp_all) (by simp_all) (fun _ => 1) (fun _ _ => Matrix.one_mul)
    (fun _ _ => Matrix.mul_one) (fun _ _ _ _ => Matrix.mul_assoc) false
    (fun _ _ => Matrix.ext fun _ j => j.elim0) (fun _ _ => Matrix.ext fun i _ => i.elim0)

theorem bcat_split : IsSplitPreAdd bcat := by
  rintro X Y ⟨f⟩
  by_cases hf : f = 0
  · exact ⟨Y, Quot.mk _ 1, Quot.mk _ 1, Quot.mk _ 0, congrArg (Quot.mk _) (by simp [hf]),
      congrArg (Quot.mk _) (Matrix.one_mul _), congrArg (Quot.mk _) (by simp)⟩
  · cases X
    · exact (hf (Matrix.ext fun _ j => j.elim0)).elim
    cases Y
    · exact (hf (Matrix.ext fun i _ => i.elim0)).elim
    obtain rfl : f = 1 := by revert f; decide
    exact ⟨false, Quot.mk _ 0, Quot.mk _ 0, Quot.mk _ 1, congrArg (Quot.mk _) (Matrix.ext fun i _ => i.elim0),
      congrArg (Quot.mk _) (Matrix.ext fun i _ => i.elim0), congrArg (Quot.mk _) (by simp)⟩

theorem solution' : type_of% @OMA.S_mo_466899.main := by
  refine ⟨fun A P => ⟨stabData A P⟩, fun T => ?_, ⟨bcat, bcat_split, true, fun h => ?_⟩⟩
  · let S := stabData (freydData T).cat (fun A => ∃ X, A = (freydData T).embed.obj X)
    refine ⟨freydData T, S, fun X => S.kills_P _ ⟨X, rfl⟩,
      fun hT A => split_id_zero T hT A,
      fun hT ⟨X, hX⟩ ⟨η, hη⟩ => hX (hη _ _ ?_)⟩
    rw [η.map_id, η.map_zero]
    exact split_id_zero T hT (η.obj X)
  · exact absurd (AddSubgroup.mem_bot.1 ((QuotientAddGroup.eq_zero_iff _).1 h))
      (by decide : (1 : Matrix (Fin 1) (Fin 1) (ZMod 2)) ≠ 0)

end OMA.X150w5A

theorem OMA.solution : type_of% @OMA.S_mo_466899.main := OMA.X150w5A.solution'
