import OMAStatements.S_mo_196354

section

open OMA.S_mo_196354
open CategoryTheory CategoryTheory.Limits Prod

namespace OMA.P_mo_196354

abbrev A := Grpd.of (SingleObj ℤˣ)
abbrev B := Grpd.of (Discrete Unit)
abbrev E := Grpd.of (Discrete PEmpty)
instance : IsEmpty E := ⟨nofun⟩
def f : A ⟶ B := (Functor.const _).obj ⟨()⟩
def j : B ⟶ A := .fromPUnit ()
lemma uq {C D : Grpd} [IsEmpty C] (F G : C ⟶ D) : F = G :=
  Functor.hext isEmptyElim fun x => isEmptyElim x
def emp {T : Grpd} : E ⟶ T := functorOfIsEmpty _ _
lemma free (T : Grpd) : IsFixedGroupoid (freeOrbit T) emp :=
  ⟨fun _ => uq _ _, fun U _ h =>
    have : IsEmpty U := ⟨fun x => nomatch mul_eq_right.1 (congrArg (fun z => (z.obj x).1.as) (h (.ofAdd 1)))⟩
    ⟨functorOfIsEmpty _ _, uq _ _, fun _ _ => uq _ _⟩⟩

end OMA.P_mo_196354

open OMA.P_mo_196354

theorem OMA.solution : type_of% @OMA.S_mo_196354.main := by
  exact ⟨A, B, f, .trivial C₂ A, .trivial C₂ B, ⟨snd _ _, fun _ => rfl⟩,
    ⟨snd _ _, fun _ => rfl⟩, ⟨f, fun _ => rfl⟩, fun _ _ _ => rfl,
    ⟨⟨rfl⟩, ⟨PushoutCocone.IsColimit.mk _
      (fun s => ⟨j ≫ s.inr.hom, fun g => j ≫= s.inr.comm g⟩)
      (fun s => (freeOrbitMap j ≫= s.condition).symm)
      (fun s => by
        have h := congrArg (fun t => sectR ⟨1⟩ _ ⋙ t.hom) s.condition
        exact Action.hom_ext _ _ (((f ≫ j) ≫= h.symm).trans h))
      (fun s m _ h => Action.hom_ext _ _ (h ▸ rfl))⟩⟩,
    E, E, A, B, emp, emp, 𝟙 A, 𝟙 B, 𝟙 E, emp, emp, f, free _, free _,
    ⟨fun _ => rfl, fun _ q _ => ⟨q, rfl, fun _ h => h⟩⟩,
    ⟨fun _ => rfl, fun _ q _ => ⟨q, rfl, fun _ h => h⟩⟩, uq _ _, uq _ _, uq _ _, rfl,
    fun h => nomatch (Functor.Faithful.of_comp_eq (h.inr_desc emp (𝟭 A) (uq _ _))).map_injective
      (show f.map (X := ()) (Y := ()) (-1 : ℤˣ) = f.map (1 : ℤˣ) from rfl)⟩

end
