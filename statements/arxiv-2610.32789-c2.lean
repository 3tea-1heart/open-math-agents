-- corrects: arxiv-2610.32789
import Mathlib

/-!
# Triangle-free sets in exact-distance Hamming graphs: the ternary distance-3 density

Source: arXiv:2610.32789, "Triangle-Free Sets in Exact-Distance Hamming Graphs",
§1 (after Theorem 1.5: "Whether this density tends to zero remains open") and the abstract.
Credit: @jagraj28

For `q ≥ 2`, `n ≥ 0` and `r ≥ 1`, the graph `H_q(n, r)` has vertex set `[q]^n` (words of length
`n` over an alphabet of size `q`), and two words are adjacent when their Hamming distance is
exactly `r` (Definition 1.1 and the paragraph before it). `T_q(n, r)` is the largest size of a
set `A ⊆ [q]^n` such that the induced subgraph `H_q(n, r)[A]` is triangle-free.

Correction (second reading): the previous version stated Conjecture 1.7 (fixed even distances,
`T_q(n, 2h) = Θ_{q,h}(q^n / n^h)`). The question asked is different: the source says that
"whether the ternary density tends to zero remains open", read on the site as: does
`T_3(n, 3) / 3^n → 0` as `n → ∞`? This version states that the density tends to `0`; a
disproof answers the question negatively. Only `main` changed (and its docstring); `T` and
`hammingGraph` are the original definitions. Known (source, abstract):
`T_3(n, 3) = Ω((log log n / log n) 3^n)`, which does not decide the question.

Conventions.
* The alphabet `[q]` is `Fin q` and a word of length `n` is a function `Fin n → Fin q`.
* Hamming distance is Mathlib's `hammingDist`, the number of coordinates where two words differ.
* The graph is `SimpleGraph.fromRel` of the relation `hammingDist x y = r`: `x` and `y` are
  adjacent when `x ≠ y` and `hammingDist x y = r` (the symmetric closure adds nothing, because
  Hamming distance is symmetric). For `r ≥ 1` the condition `x ≠ y` is automatic.
* "Triangle-free" is `CliqueFree 3` of the induced subgraph `G.induce A`.
* `T q n r` is the supremum (a maximum, since all sizes are at most `q ^ n`) of the sizes of
  such finite sets `A`; the empty set always qualifies.
* The density is `(T 3 n 3 : ℝ) / 3 ^ n`, and the limit is `Filter.Tendsto` along `atTop`.
-/

namespace OMA.S_arxiv_2610_32789_c2

open Asymptotics Filter

/-- The exact-distance Hamming graph `H_q(n, r)`: words at Hamming distance exactly `r`. -/
def hammingGraph (q n r : ℕ) : SimpleGraph (Fin n → Fin q) :=
  SimpleGraph.fromRel fun x y => hammingDist x y = r

/-- `T_q(n, r)`: the largest size of a vertex set of `H_q(n, r)` inducing a triangle-free
subgraph. -/
noncomputable def T (q n r : ℕ) : ℕ :=
  sSup {k | ∃ A : Finset (Fin n → Fin q), A.card = k ∧
    ((hammingGraph q n r).induce (A : Set (Fin n → Fin q))).CliqueFree 3}

/-- arXiv:2610.32789: the ternary distance-3 density `T_3(n, 3) / 3^n` tends to `0`. -/
theorem main :
    Tendsto (fun n : ℕ => (T 3 n 3 : ℝ) / (3 : ℝ) ^ n) atTop (nhds 0) := by
  sorry

end OMA.S_arxiv_2610_32789_c2
