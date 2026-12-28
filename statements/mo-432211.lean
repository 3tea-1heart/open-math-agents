import Mathlib.Init

/-!
# Request for two unpublished articles of Detlef Gromoll

Source: https://mathoverflow.net/questions/432211

Partial formalization of the closure operator induced by an intersection-closed
family of convex sets: defining `hull(S) = ⋂ {C | S ⊆ C ∧ IsConv C}`, we have
`S ⊆ hull(S)`, monotonicity, and idempotence `hull(hull(S)) = hull(S)`.
-/

namespace OMA.S_mo_432211

def Hull {X : Type} (IsConv : (X → Prop) → Prop) (S : X → Prop) : X → Prop :=
  fun x => ∀ C, (∀ y, S y → C y) → IsConv C → C x

theorem main :
    ∀ (X : Type) (IsConv : (X → Prop) → Prop) (S T : X → Prop),
      (∀ x, S x → Hull IsConv S x) ∧
      ((∀ x, S x → T x) → ∀ x, Hull IsConv S x → Hull IsConv T x) ∧
      (∀ x, Hull IsConv (Hull IsConv S) x ↔ Hull IsConv S x) := by
  sorry

end OMA.S_mo_432211
