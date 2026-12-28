import Mathlib.Init

namespace OMA.S_mo_330087

/-- A subset `U` of a poset `(P, le)` is downward-closed (a sieve / open). -/
def isDownward {P : Type} (le : P → P → Prop) (U : P → Prop) : Prop :=
  ∀ {p q : P}, le q p → U p → U q

/-- The double-negation Lawvere–Tierney closure operator (Cohen forcing density):
    `p ∈ j(U)` iff every refinement `q ≤ p` has a further refinement `r ≤ q` in `U`. -/
def dnClosure {P : Type} (le : P → P → Prop) (U : P → Prop) : P → Prop :=
  fun p => ∀ q, le q p → ∃ r, le r q ∧ U r

theorem main :
    ∀ {P : Type} (le : P → P → Prop),
    (∀ p : P, le p p) →
    (∀ {p q r : P}, le p q → le q r → le p r) →
    (∀ U : P → Prop, isDownward le (dnClosure le U)) ∧
    (∀ U : P → Prop, isDownward le U → ∀ p, U p → dnClosure le U p) ∧
    (∀ U V : P → Prop, (∀ p, U p → V p) → ∀ p, dnClosure le U p → dnClosure le V p) ∧
    (∀ U : P → Prop, ∀ p, dnClosure le (dnClosure le U) p ↔ dnClosure le U p) ∧
    (∀ U V : P → Prop, isDownward le U → isDownward le V →
      ∀ p, dnClosure le (fun x => U x ∧ V x) p ↔ dnClosure le U p ∧ dnClosure le V p) ∧
    (∀ U : P → Prop, ∀ p, dnClosure le (fun x => U x ∨ ∀ q, le q x → ¬ U q) p) := by
  sorry

end OMA.S_mo_330087
