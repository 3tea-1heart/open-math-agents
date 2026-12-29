-- corrects: mo-351734
import Mathlib

/-!
# Degrees of minimal polynomials in an algebraic extension of possibly infinite degree

Source: https://mathoverflow.net/questions/351734
Credit: @yhay81

The source recalls that in an extension E/F of finite degree n the degree of the minimal polynomial
of every element of E is at most n and divides n. It asks whether there are interesting bounds,
possibly under more conditions, when the algebraic extension E/F has infinite degree.

The former edition stated only the two recalled facts about finite extensions. This edition states
for every algebraic extension E/F, finite or infinite, exactly when a bound exists and what the best
bound is. Let p be the characteristic exponent of F (`ExpChar F p`: p = 1 in characteristic 0,
otherwise p is the characteristic) and let S be the field of all elements of E that are separable
over F (`separableClosure F E`).

1. The degrees of the minimal polynomials over F of the elements of E are bounded if and only if
   S/F is finite and, for some e, the p^e-th power of every element of E lies in S.
2. If S/F is finite and e is the least such exponent, then every degree divides [S : F] * p^e,
   and some element of E has exactly this degree.
3. The case of infinite degree does occur: for every prime p there is an algebraic extension of
   infinite degree in characteristic p in which every degree divides p.

If E/F is separable, for example in characteristic 0, then S = E, and part 1 says that the degrees
are unbounded as soon as E/F is infinite; this was pointed out by Joe Silverman in a comment for
characteristic 0. The infinite extensions with bounded degrees in part 3 were pointed out by
Noam D. Elkies in a comment, with an example for p = 2.

The source does not say which bounds count as interesting. The reading used here is: a bound that
holds for all elements of E at once, together with the divisibility that the source recalls.
Bounds for single elements under other conditions are not treated.
-/

universe u v

namespace OMA.S_mo_351734_c2

theorem main :
    (∀ (F : Type u) (E : Type v) [Field F] [Field E] [Algebra F E] [Algebra.IsAlgebraic F E]
      (p : ℕ) [ExpChar F p],
      ((∃ N : ℕ, ∀ α : E, (minpoly F α).natDegree ≤ N) ↔
        (FiniteDimensional F (separableClosure F E) ∧
          ∃ e : ℕ, ∀ x : E, x ^ p ^ e ∈ separableClosure F E)) ∧
      (FiniteDimensional F (separableClosure F E) →
        ∀ e : ℕ, IsLeast {k : ℕ | ∀ x : E, x ^ p ^ k ∈ separableClosure F E} e →
          (∀ α : E, (minpoly F α).natDegree ∣
            Module.finrank F (separableClosure F E) * p ^ e) ∧
          ∃ α : E, (minpoly F α).natDegree =
            Module.finrank F (separableClosure F E) * p ^ e)) ∧
    (∀ p : ℕ, p.Prime →
      ∃ (F E : Type) (_ : Field F) (_ : Field E) (_ : Algebra F E),
        CharP F p ∧ Algebra.IsAlgebraic F E ∧ ¬ FiniteDimensional F E ∧
          ∀ α : E, (minpoly F α).natDegree ∣ p) := by
  sorry

end OMA.S_mo_351734_c2
