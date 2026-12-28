import Mathlib.Init

namespace OMA.S_mo_354103

/-- Abstract geometric subgroup property (Mather's `R`/`L`/`K` equivalence groups act
by composition on map germs): any subset of `X → X` containing `id` and closed under
composition yields a reflexive and transitive equivalence relation on germs. -/
def EquivRel {X Y : Type} (H : (X → X) → Prop) (f g : X → Y) : Prop :=
  ∃ φ : X → X, H φ ∧ ∀ x, f (φ x) = g x

theorem main :
    ∀ {X Y : Type} (H : (X → X) → Prop),
      H (fun x => x) →
      (∀ φ ψ, H φ → H ψ → H (fun x => φ (ψ x))) →
      (∀ f : X → Y, EquivRel H f f) ∧
      (∀ f g h : X → Y, EquivRel H f g → EquivRel H g h → EquivRel H f h) := by
  sorry

end OMA.S_mo_354103
