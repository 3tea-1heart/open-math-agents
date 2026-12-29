-- corrects: mo-391509
import Mathlib

/-!
# Embedding CW complexes into topological vector spaces

Source: https://mathoverflow.net/questions/391509
Credit: @yhay81

The source asks whether some simple condition can prevent a CW complex from being embeddable into any
(topological) vector space, with a failure of regularity as a possible example, and whether there are
conditions under which a CW complex embeds into such a space but not into a Euclidean space. It also
mentions a `most dull result possible`: that a complex embeds into a topological vector space if and only
if it embeds into a Euclidean space.

The statement has three parts.
1. Nothing prevents it: every CW complex embeds into a Hausdorff locally convex real topological vector
   space. Nothing is assumed about the number of cells, the dimension or local finiteness. `T2Space` is
   the Hausdorff condition from the definition of a CW complex; Mathlib's `Topology.CWComplex` does not
   contain it, so it is a separate hypothesis.
2. A CW complex that embeds into some `ℝⁿ` has countably many cells and is locally finite. Together with
   part 1, a complex violating one of these conditions embeds into a topological vector space, but not
   into a Euclidean space.
3. The `dull` equivalence is false, even among connected complexes with countably many cells and no cell
   of dimension two or more.

The former edition took complete regularity as a hypothesis, although this is what has to be shown for
CW complexes, and did not use the CW structure.

Part 1 is the comment of Igor Belegradek: every CW complex is Tychonoff, hence embeds into a product of
intervals. Here `X` is the whole CW complex (`Set.univ`), and an embedding is a homeomorphism onto the
image with the subspace topology.

Not treated: the question about known results, the question whether the direct limit approach sketched in
the source fails, and a complete characterisation of the complexes that embed into a Euclidean space
(part 2 gives two necessary conditions and says nothing about the dimension).
-/

namespace OMA.S_mo_391509_c2

open Topology Set

universe u

/-- `X` embeds into some Hausdorff locally convex real topological vector space. -/
def EmbedsInTVS (X : Type u) [TopologicalSpace X] : Prop :=
  ∃ (E : Type u) (_ : AddCommGroup E) (_ : Module ℝ E) (_ : TopologicalSpace E),
    IsTopologicalAddGroup E ∧ ContinuousSMul ℝ E ∧ LocallyConvexSpace ℝ E ∧ T2Space E ∧
      ∃ f : X → E, IsEmbedding f

/-- `X` embeds into some Euclidean space. -/
def EmbedsInEuclidean (X : Type u) [TopologicalSpace X] : Prop :=
  ∃ (n : ℕ) (f : X → EuclideanSpace ℝ (Fin n)), IsEmbedding f

/-- The type of all cells, of all dimensions, of a CW complex `X`. -/
abbrev Cells (X : Type u) [TopologicalSpace X] [CWComplex (univ : Set X)] : Type u :=
  Σ n : ℕ, RelCWComplex.cell (univ : Set X) n

theorem main :
    (∀ (X : Type u) [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)], EmbedsInTVS X) ∧
    (∀ (X : Type u) [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)],
      EmbedsInEuclidean X →
        Countable (Cells X) ∧
        LocallyFinite (fun c : Cells X => RelCWComplex.closedCell c.1 c.2)) ∧
    (∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X) (_ : CWComplex (univ : Set X)),
      ConnectedSpace X ∧ Countable (Cells X) ∧
      (∀ n : ℕ, 2 ≤ n → IsEmpty (RelCWComplex.cell (univ : Set X) n)) ∧
      EmbedsInTVS X ∧ ¬ EmbedsInEuclidean X) := by
  sorry

end OMA.S_mo_391509_c2
