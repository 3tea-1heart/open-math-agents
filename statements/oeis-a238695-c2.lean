-- corrects: oeis-a238695
import Mathlib

/-!
# OEIS A238695: decimal expansion of Product_{k>=0} (1+1/k!)

Source: https://oeis.org/A238695
Credit: Sudharsan Rajendiran

The question: is the constant `c = Product_{k>=0} (1 + 1/k!) = 7.3643082723...` irrational?

What changed: the original statement joined to this the claims that `c` is transcendental and
normal in base 10. The page calls them separate, stronger results. They are left out.

Formalization conventions: the product is introduced as the limit of its partial products
`prod_{k<N} (1 + 1/k!)` (we quantify over any real `c` that is this limit, avoiding `tprod`
junk values).
-/

namespace OMA.S_oeis_a238695_c2

theorem main :
    ∀ c : ℝ,
      Filter.Tendsto (fun N : ℕ => ∏ k ∈ Finset.range N, (1 + 1 / (k.factorial : ℝ)))
        Filter.atTop (nhds c) →
      Irrational c := by
  sorry

end OMA.S_oeis_a238695_c2
