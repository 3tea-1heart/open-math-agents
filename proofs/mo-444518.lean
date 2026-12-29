import OMAStatements.S_mo_444518
import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod

section
open CategoryTheory Bicategory OMA.S_mo_444518
open scoped CategoryTheory.Lax.LaxTrans.LaxFunctor

namespace OMA.P_mo_444518

instance : Category Prop where
  Hom a b := PLift (a → b)
  id _ := ⟨id⟩
  comp f g := ⟨g.down ∘ f.down⟩

structure D : Type

instance : Bicategory D where
  Hom _ _ := Prop
  id _ := False
  comp := Or
  whiskerLeft _ _ _ η := PLift.up (Or.imp_right (PLift.down η))
  whiskerRight η _ := PLift.up (Or.imp_left (PLift.down η))
  associator _ _ _ := eqToIso (propext or_assoc)
  leftUnitor _ := eqToIso (false_or _)
  rightUnitor _ := eqToIso (or_false _)

instance : Bicategory.Strict D where
  id_comp := false_or
  comp_id := or_false
  assoc _ _ _ := propext or_assoc

abbrev I := LocallyDiscrete Prop

def G : Fun₂ (I × I) D :=
  StrictlyUnitaryLaxFunctor.mk'
    { obj := fun _ => ⟨⟩
      map := fun {p q} _ => ¬(q.1.as → p.1.as) ∧ ¬(q.2.as → p.2.as)
      map_id := fun _ => propext ⟨fun h => h.1 id, False.elim⟩
      map₂ := fun _ => 𝟙 _
      mapComp := fun f g => ⟨fun h => h.elim
        (fun h => ⟨fun k => h.1 (k ∘ g.1.as.down), fun k => h.2 (k ∘ g.2.as.down)⟩)
        (fun h => ⟨fun k => h.1 (f.1.as.down ∘ k), fun k => h.2 (f.2.as.down ∘ k)⟩)⟩ }

lemma key {F : Fun₂ (I × I) D} (e : F ≌ G) {p q : I × I} (m : p ⟶ q) : F.map m ↔ G.map m :=
  have z := (e.unit.inv.hom.as.app q).down
  ⟨fun h => ((e.inv.hom.naturality m).down (Or.inr h)).resolve_right (z ∘ Or.inr),
    fun h => ((e.hom.hom.naturality m).down (Or.inr h)).resolve_right (z ∘ Or.inl)⟩

end OMA.P_mo_444518

open OMA.P_mo_444518

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_444518.main) := by
  intro h
  obtain ⟨Ψ, hΨ, hs, -⟩ := h I I D
  obtain ⟨Φ, ⟨e⟩⟩ := hs G
  have k := @key _ (hΨ Φ ▸ e)
  let x : I := ⟨False⟩
  let y : I := ⟨True⟩
  let f : x ⟶ y := ⟨⟨False.elim⟩⟩
  have l : ¬(True → False) := fun k => k ⟨⟩
  refine ((k (p := (x, x)) (q := (y, y)) (f, f)).2 ⟨l, l⟩).elim (fun h => ?_) (fun h => ?_)
  · exact ((k (p := (x, x)) (q := (x, y)) (𝟙 x, f)).1 (Or.inl h)).1 id
  · exact ((k (p := (x, y)) (q := (y, y)) (f, 𝟙 y)).1 (Or.inr h)).2 id
end
