-- corrects: mo-372794
import Mathlib

/-!
# A Borel set whose projection is not Borel

Source: https://mathoverflow.net/questions/372794
Credit: @yhay81

The title asks: how to give a Borel set whose projection is not Borel? The asker confirms this reading
in the comments (`I mean a Borel set whose projection is not Borel`).

The former edition states only that a continuous image of a Borel set is analytic. It gives no Borel
set whose projection fails to be Borel.

This edition gives one by an explicit definition, in the square of the Baire space `ℕ → ℕ`: `diagSet` is
the set of all pairs `(x, y)` such that, for every `n`, the sequence `x` vanishes at the code of the pair
(first `n` terms of `x`, first `n` terms of `y`). The code is Mathlib's standard encoding of pairs of
finite lists by natural numbers. The theorem says that `diagSet` is Borel and that its projection to the
first coordinate is not. The last clause says that the plane `ℝ × ℝ` also has a Borel subset whose
projection to the first coordinate is not Borel; this clause is an existence statement.

Conventions: `ℕ` is discrete, `ℕ → ℕ` has the product topology, and `MeasurableSet` on the spaces
below is the Borel sigma-algebra.

The idea, a diagonal argument with a universal analytic set, is the one named by Alessandro Codenotti in
the comments, where he refers to Theorem 14.2 in Kechris, Classical Descriptive Set Theory.

Not treated: the question in the body how Suslin came to the idea of an analytic set, and the request
for references.
-/

namespace OMA.S_mo_372794_c2

/-- The code of the pair (first `n` terms of `x`, first `n` terms of `y`). -/
def code (x y : ℕ → ℕ) (n : ℕ) : ℕ :=
  Encodable.encode ((List.range n).map x, (List.range n).map y)

/-- All pairs `(x, y)` such that `x` vanishes at the code of `(x|n, y|n)` for every `n`. -/
def diagSet : Set ((ℕ → ℕ) × (ℕ → ℕ)) :=
  {p | ∀ n : ℕ, p.1 (code p.1 p.2 n) = 0}

/-- `diagSet` is Borel and its projection is not; the plane also contains such a set. -/
theorem main :
    (MeasurableSet diagSet ∧ ¬ MeasurableSet (Prod.fst '' diagSet)) ∧
    ∃ B : Set (ℝ × ℝ), MeasurableSet B ∧ ¬ MeasurableSet (Prod.fst '' B) := by
  sorry

end OMA.S_mo_372794_c2
