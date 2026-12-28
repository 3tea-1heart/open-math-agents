-- corrects: mo-140854
import Mathlib

/-!
# When does an ultrapower of a ring have infinite Krull dimension?

Source: https://mathoverflow.net/questions/140854
Credit: @yhay81

Let `F` be an ultrafilter on a set `X` which is not countably complete, let `R` be a commutative
ring, and let `R_F` be the ultrapower. The source quotes the result that `1 ≤ dim R < ∞` implies
`dim R_F > dim R`, and asks for more general results, for example whether it is possible to
conclude that `R_F` has infinite Krull dimension when `R` is finite dimensional.

The statement answers this example question for every commutative ring `R`:
1. if `dim R ≥ 1`, then `R_F` has infinite Krull dimension;
2. in general, `R_F` has infinite Krull dimension if and only if there is no `n` such that
   `x ^ (n + 1)` divides `x ^ n` for all `x` in `R`. (If `dim R ≥ 1` there is never such an `n`.)

The former edition states only the lemma and the corollary which the source quotes as known.

Conventions. Rings are commutative (the source quotes a thesis on commutative algebra). The
ultrapower is `Filter.Germ F R`, the functions `X → R` modulo equality on a set of `F`.
Not countably complete means that `F` is not closed under countable intersections; such an
ultrafilter is free. The source also assumes that `R` and `R_F` are not isomorphic; this is not
needed here. Finite dimension of `R` is not needed either, so it is not assumed.

Not treated: the open-ended request for a survey of the results on the prime spectrum of an
ultrapower found in the last 30 years.
-/

namespace OMA.S_mo_140854_c2

/-- For an ultrafilter `F` that is not countably complete and a commutative ring `R`: if
`dim R ≥ 1` then the ultrapower has infinite Krull dimension; and the ultrapower has infinite Krull
dimension exactly when no single `n` satisfies `x ^ (n + 1) ∣ x ^ n` for all `x : R`. -/
theorem main : ∀ {X : Type*} (F : Ultrafilter X), ¬ CountableInterFilter (F : Filter X) →
    ∀ (R : Type*) [CommRing R],
      (1 ≤ ringKrullDim R → ringKrullDim (Filter.Germ (F : Filter X) R) = ⊤) ∧
      (ringKrullDim (Filter.Germ (F : Filter X) R) = ⊤ ↔
        ¬ ∃ n : ℕ, ∀ x : R, x ^ (n + 1) ∣ x ^ n) := by
  sorry

end OMA.S_mo_140854_c2
