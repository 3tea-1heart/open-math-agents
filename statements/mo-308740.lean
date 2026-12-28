import Mathlib.Init

/-!
# Locating "Polynomial interpolation in several variables" by Alexander and Hirschowitz

Source: https://mathoverflow.net/questions/308740

Partial formalization of the abstract subadditivity axioms of Waring rank on
an additive monoid of homogeneous polynomials (represented by a `List` of
rank-1 generators): `rank(0) = 0`, `rank(u + v) ≤ rank(u) + rank(v)`.
-/

namespace OMA.S_mo_308740

theorem main :
    ∀ (T : Type) (add : T → T → T) (zero : T) (sum : List T → T),
      sum [] = zero →
      (∀ xs ys : List T, sum (xs ++ ys) = add (sum xs) (sum ys)) →
      ∀ xs ys : List T,
        (xs ++ ys).length = xs.length + ys.length ∧
        sum (xs ++ ys) = add (sum xs) (sum ys) := by
  sorry

end OMA.S_mo_308740
