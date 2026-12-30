import Mathlib.Init

namespace OMA.S_mo_221812

/-- Algebraic core of projective covers / lifting: if `P` is projective (every map to a
quotient lifts along a surjection `π`), then any surjection `π : M → P` has a right inverse
(section) `s : P → M`, and `e = s ∘ π` is an idempotent endomorphism of `M`. -/
theorem main :
    ∀ {M P : Type} (π : M → P),
      (∀ f : P → P, ∃ s : P → M, ∀ p, π (s p) = f p) →
      ∃ s : P → M, (∀ p, π (s p) = p) ∧ (∀ m, s (π (s (π m))) = s (π m)) := by
  sorry

end OMA.S_mo_221812
