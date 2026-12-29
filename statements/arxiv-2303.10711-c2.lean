-- corrects: arxiv-2303.10711
import Mathlib

/-!
# The 0-1 law for typicality degrees fails for relational languages without unary predicates

Source: https://arxiv.org/abs/2303.10711
(Athanassios Tzouvaras, Asymptotic typicality degrees of properties over finite structures)
Credit: @yhay81

The question. In the section on the 0-1 law for typicality degrees the paper asks: does the 0-1 law about
typicality degrees hold for every property of a relational language without unary predicates? The abstract
calls the positive answer a conjecture. Definitions of the paper, for a finite language `L`:
a property `φ(x)` (a formula in one free variable, without parameters) is typical for a finite structure
if more elements satisfy `φ` than `¬φ`; its `n`-typicality degree is the fraction of the `L`-structures with
universe `{1, ..., n}` for which it is typical; its typicality degree is the limit for `n → ∞`; the 0-1 law holds
for `L` if every property has typicality degree 0 or 1.

The statement. The answer is no, for every language in question that has a relation symbol of arity at least 2:
for every finite relational language without unary symbols and with at least one symbol of arity `≥ 2`,
the 0-1 law for typicality degrees fails. As in the paper, all `L`-structures on `n` points are counted.

What was wrong before. The former edition excluded only arity 1, so that its refutation could use a relation
symbol of arity 0 (a propositional constant). Here a symbol of arity at least 2 is required to be present, and
the law fails for each such language, also when it has no symbol of arity 0.

The argument. For a symbol `R` of arity `r ≥ 2` take the property `R(x, ..., x)`. Replacing every relation by
its complement exchanges the structures for which it is typical and those for which its negation is typical;
for odd `n` there are no ties, so the `n`-typicality degree is exactly 1/2.

Not treated: the two questions of the paper on regularity (whether the fraction of structures with a tie tends
to 0 for every property), and classes of structures restricted by axioms, such as the graphs (symmetric and
irreflexive relations) of its last section.
-/

namespace OMA.S_arxiv_2303_10711_c2

open FirstOrder Filter Topology

/-- `φ(x)` is typical for the structure `M` on `{0, ..., n-1}`: more elements satisfy `φ` than `¬φ`. -/
def IsTypical {L : FirstOrder.Language.{0, 0}} (φ : L.Formula Unit) {n : ℕ} (M : L.Structure (Fin n)) : Prop :=
  letI := M
  Nat.card {x : Fin n // ¬ φ.Realize (fun _ => x)} < Nat.card {x : Fin n // φ.Realize (fun _ => x)}

/-- The `n`-typicality degree: the fraction of the `L`-structures on `n` points for which `φ` is typical. -/
noncomputable def typicalityDegree {L : FirstOrder.Language.{0, 0}} (φ : L.Formula Unit) (n : ℕ) : ℝ :=
  (Nat.card {M : L.Structure (Fin n) // IsTypical φ M} : ℝ) / (Nat.card (L.Structure (Fin n)) : ℝ)

/-- The 0-1 law for typicality degrees of properties of `L`. -/
def ZeroOneLaw (L : FirstOrder.Language.{0, 0}) : Prop :=
  ∀ φ : L.Formula Unit,
    Tendsto (typicalityDegree φ) atTop (𝓝 0) ∨ Tendsto (typicalityDegree φ) atTop (𝓝 1)

theorem main : ∀ L : FirstOrder.Language.{0, 0}, L.IsRelational → Finite (Σ r, L.Relations r) →
    IsEmpty (L.Relations 1) → (∃ r, 2 ≤ r ∧ Nonempty (L.Relations r)) → ¬ ZeroOneLaw L := by
  sorry

end OMA.S_arxiv_2303_10711_c2
