-- corrects: oeis-a358312
import Mathlib

/-!
# A358312: infinitely many graphs occur as finite components of the graph of symmetric primes

Source: https://oeis.org/A358312
Credit: @retiredrats

The graph of symmetric primes has the primes as vertices, and two distinct primes `p, q` are joined
when `|p - q| = gcd(p - 1, q - 1)`. The question: are there infinitely many pairwise nonisomorphic
graphs that occur as finite connected components? This is what it means for A358312 to be infinite.

What changed: the original statement said that every finite connected graph with at least two
vertices occurs as a component. That is much stronger, and its failure would not answer the
question. The vertices are now all the primes, as in the source, and no longer the odd primes only.

## Conventions

* There are finitely many graphs with at most `N` vertices up to isomorphism. So infinitely many
  graphs occur if and only if there are finite components with arbitrarily many vertices. `main`
  states the latter.
* `Nat.dist p q` is `|p - q|`. Since `p, q ≥ 2`, the subtractions `p - 1` and `q - 1` are the usual
  ones.
-/

namespace OMA.S_oeis_a358312_c2

/-- The vertices: all the primes. -/
abbrev PrimeVertex := {p : ℕ // p.Prime}

/-- Adjacency in the prime symmetry graph is equality of the distance and shifted gcd. -/
def symmetryGraph : SimpleGraph PrimeVertex where
  Adj p q := p ≠ q ∧ Nat.dist p.val q.val = Nat.gcd (p.val - 1) (q.val - 1)
  symm := by
    constructor
    rintro p q ⟨hne, h⟩
    refine ⟨hne.symm, ?_⟩
    calc
      Nat.dist q.val p.val = Nat.dist p.val q.val := Nat.dist_comm _ _
      _ = Nat.gcd (p.val - 1) (q.val - 1) := h
      _ = _ := Nat.gcd_comm _ _
  loopless := by
    constructor
    rintro p ⟨hne, _⟩
    exact hne rfl

/-- For every `N`, some finite connected component has more than `N` vertices. -/
theorem main : ∀ N : ℕ, ∃ c : symmetryGraph.ConnectedComponent,
    c.supp.Finite ∧ N < c.supp.ncard := by
  sorry

end OMA.S_oeis_a358312_c2
