import Mathlib.Init

/-!
# Gitik's work on Shelah's weak hypothesis

Source: https://mathoverflow.net/questions/299053

Partial formalization: transitivity of cofinality in preorders and cofinality of
every strictly increasing sequence `f : Nat → Nat`.
-/

namespace OMA.S_mo_299053

def Cofinal {P : Type} (le : P → P → Prop) (A B : P → Prop) : Prop :=
  ∀ a, A a → ∃ b, B b ∧ le a b

theorem main :
    (∀ (P : Type) (le : P → P → Prop),
      (∀ x y z, le x y → le y z → le x z) →
      ∀ (A B C : P → Prop), Cofinal le A B → Cofinal le B C → Cofinal le A C) ∧
    (∀ f : Nat → Nat, (∀ a b, a < b → f a < f b) →
      Cofinal (fun x y => x ≤ y) (fun _ => True) (fun y => ∃ n, f n = y)) := by
  sorry

end OMA.S_mo_299053
