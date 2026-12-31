import Mathlib.Init

/-!
# Openness on projective morphism when fibers are semi-ample

Source: https://mathoverflow.net/questions/277557

Partial formalization of the semigroup closure of base-point-free tensor powers
underlying semi-ampleness: if a set `BPF ⊆ ℕ` of base-point-free multiples of a
line bundle `L` is closed under addition, then `L` being semi-ample (some `m > 0`
lies in `BPF`) implies all positive multiples `k * m` (`k > 0`) lie in `BPF`,
and any two semi-ample bundles satisfy closure under positive multiples.
-/

namespace OMA.S_mo_277557

/-- A subset of `ℕ` closed under addition (modeling base-point-free tensor powers). -/
def AddClosed (S : Nat → Prop) : Prop :=
  ∀ a b, S a → S b → S (a + b)

/-- Semi-ampleness: some positive multiple lies in `S`. -/
def SemiAmple (S : Nat → Prop) : Prop :=
  ∃ m : Nat, 0 < m ∧ S m

theorem main :
    (∀ (S : Nat → Prop), AddClosed S → ∀ m k : Nat, 0 < k → S m → S (k * m)) ∧
    (∀ (S : Nat → Prop), AddClosed S → SemiAmple S →
      ∀ k : Nat, 0 < k → ∃ m : Nat, 0 < m ∧ S (k * m)) := by
  sorry

end OMA.S_mo_277557
