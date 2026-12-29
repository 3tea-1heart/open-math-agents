-- corrects: arxiv-2208.02726
import Mathlib

/-!
# Input sets with a unique minimal wiring diagram for every output

Source: https://arxiv.org/abs/2208.02726 (Elena S. Dimitrova, Cameron H. Fredrickson, Nicholas A.
Rondoni, Brandilyn Stigler and Alan Veliz-Cuba, Algebraic Experimental Design: Theory and
Computation).

The abstract names guaranteeing uniqueness and perfect recovery of models as open problems and then
studies the uniqueness of wiring diagrams: which input sets `V ⊆ F_pⁿ` are guaranteed to correspond
to a unique minimal wiring diagram regardless of the experimental output?

Setting, as in the paper: an output assignment `T` gives a value in `F_p` to each point of `V`; a
minset is a set of variables such that some polynomial in those variables fits the data and no
polynomial in the variables of a proper subset does. Minsets correspond to minimal wiring diagrams.

`main` is an if-and-only-if criterion, for all primes `p`, all `n` and all finite `V`: every output
assignment has exactly one minset if and only if any two points `u`, `v` of `V` are joined by a path
inside `V` that changes one coordinate at a time, and only coordinates in which `u` and `v` differ.
Theorem 3.1 of the paper characterizes the same sets `V` by the consistency of systems of linear
conditions on the unknown outputs; the criterion here is a graph form of that condition.

The former edition stated Theorem 3.12 of the paper (if `V` contains a diagonal, some output has
several minsets), which gives no guarantee of uniqueness.

Conventions: `F_p` is `ZMod p`, the variables are indexed by `Fin n`, and `T` is a function on the
whole space of which only the values on `V` matter. `V` may be empty and `n` may be `0`.

Not treated: perfect recovery of models; signed minimal wiring diagrams; the characterization of the
sets `V` whose ideal `I(V)` has a unique reduced Groebner basis; the computational experiments.

Credit: @yhay81
-/

namespace OMA.S_arxiv_2208_02726_c2

/-- Some polynomial in the variables of `S` only fits the data `(V, T)`. -/
def Fits {p n : ℕ} (V : Finset (Fin n → ZMod p)) (T : (Fin n → ZMod p) → ZMod p)
    (S : Finset (Fin n)) : Prop :=
  ∃ f : MvPolynomial (Fin n) (ZMod p), f.vars ⊆ S ∧ ∀ v ∈ V, MvPolynomial.eval v f = T v

/-- `S` is a minset of `(V, T)`: an inclusion-minimal set of variables that fits the data. -/
def IsMinset {p n : ℕ} (V : Finset (Fin n → ZMod p)) (T : (Fin n → ZMod p) → ZMod p)
    (S : Finset (Fin n)) : Prop :=
  Fits V T S ∧ ∀ S' : Finset (Fin n), S' ⊂ S → ¬ Fits V T S'

/-- `a` and `b` are points of `V` that differ in exactly one coordinate, and `u` and `v` differ in
that coordinate too. -/
def Step {p n : ℕ} (V : Finset (Fin n → ZMod p)) (u v a b : Fin n → ZMod p) : Prop :=
  a ∈ V ∧ b ∈ V ∧ ∃ i, u i ≠ v i ∧ a i ≠ b i ∧ ∀ j, j ≠ i → a j = b j

theorem main : ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (V : Finset (Fin n → ZMod p)),
    (∀ T : (Fin n → ZMod p) → ZMod p, ∃! S : Finset (Fin n), IsMinset V T S) ↔
      ∀ u ∈ V, ∀ v ∈ V, Relation.ReflTransGen (Step V u v) u v := by
  sorry

end OMA.S_arxiv_2208_02726_c2
