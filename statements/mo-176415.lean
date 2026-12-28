import Mathlib.Init

/-!
# Relation between Beilinson's conjectures and Standard conjectures

Source: https://mathoverflow.net/questions/176415

Partial formalization of the basic algebraic properties of a symmetric bilinear
intersection pairing on an additive group (modeled as `Int`-valued pairing):
bi-additivity implies vanishing on zero and compatibility with negation in both
arguments.
-/

namespace OMA.S_mo_176415

def IsBilin (B : Int → Int → Int) : Prop :=
  (∀ x₁ x₂ y, B (x₁ + x₂) y = B x₁ y + B x₂ y) ∧
  (∀ x y₁ y₂, B x (y₁ + y₂) = B x y₁ + B x y₂)

theorem main :
    ∀ (B : Int → Int → Int),
      IsBilin B →
      (∀ y, B 0 y = 0) ∧
      (∀ x, B x 0 = 0) ∧
      (∀ x y, B (-x) y = -B x y) ∧
      (∀ x y, B x (-y) = -B x y) := by
  sorry

end OMA.S_mo_176415
