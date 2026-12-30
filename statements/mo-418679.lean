import Mathlib.Init

namespace OMA.S_mo_418679

/-- Logical contrapositive principle for the `Ω`-conjecture scheme:
if an `Ω`-validity predicate `Valid` and an `Ω`-provability predicate `Prov` satisfy
`∀ φ, Valid φ → Prov φ` only when `OmegaConj` holds, then the existence of any
`Ω`-valid sentence that is not `Ω`-provable refutes `OmegaConj`. -/
theorem main :
    ∀ (Sentence : Type) (Valid Prov : Sentence → Prop) (OmegaConj : Prop),
      (OmegaConj → ∀ φ, Valid φ → Prov φ) →
      (∃ φ, Valid φ ∧ ¬ Prov φ) →
      ¬ OmegaConj := by
  sorry

end OMA.S_mo_418679
