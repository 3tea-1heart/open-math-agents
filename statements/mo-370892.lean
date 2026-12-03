import Mathlib

/-!
# Extending the partial Weyl action on minimal Shi alcoves
Source: https://mathoverflow.net/questions/370892 (corrected question).
We use the irreducible crystallographic setting of the cited parking-space construction.
The finite torus is represented by its cosets as subsets of the ambient space.
-/

namespace OMA.S_mo_370892

noncomputable section

open Set
open scoped InnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {ι : Type} [Fintype ι]

/-- Components of the complement, with the positive normals specified by A. -/
def cells (A : Set V) (levels : Set ℤ) : Set (Set V) :=
  let U : Set V := {x | ∀ a ∈ A, ∀ k ∈ levels, ⟪x, a⟫_ℝ ≠ (k : ℝ)}
  connectedComponentIn U '' U

/-- Number of affine walls strictly separating an alcove point from the origin.
Walls through zero do not distinguish alcoves in a fixed Weyl chamber. -/
def depth (A : Set V) (x : V) : ℕ :=
  Set.ncard {p : V × ℤ | p.1 ∈ A ∧
    ((0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < ⟪x, p.1⟫_ℝ) ∨
     (⟪x, p.1⟫_ℝ < (p.2 : ℝ) ∧ (p.2 : ℝ) < 0))}

/-- Minimum affine-wall depth among the alcoves contained in a Shi region. -/
def minimal (A : Set V) (R D : Set V) : Prop :=
  D ∈ cells A Set.univ ∧ D ⊆ R ∧
    ∀ x ∈ D, ∀ E ∈ cells A Set.univ, E ⊆ R → ∀ y ∈ E, depth A x ≤ depth A y

theorem main : ∀ [FiniteDimensional ℝ V] (P : RootPairing ι ℝ V (Module.Dual ℝ V))
    [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced] [P.IsIrreducible]
    (metricReflection : ∀ i x, P.reflection i x =
      x - ((2 * ⟪x, P.root i⟫_ℝ / ⟪P.root i, P.root i⟫_ℝ) • P.root i))
    (b : P.Base) (simple : List ι) (once : simple.Nodup)
    (covers : ∀ i, i ∈ simple ↔ i ∈ b.support),
    let A := P.root '' {i | b.IsPos i}
    let regions := cells A ({0, 1} : Set ℤ)
    let h := orderOf ((simple.map (RootPairing.weylGroup.ofIdx P)).prod)
    let Q := AddSubgroup.closure (Set.range P.root)
    let torus : Set (Set V) :=
      (fun x : V => (fun y : V => x + (h + 1) • y) '' (Q : Set V)) '' (Q : Set V)
    ∃ label : (↥regions) ≃ (↥torus),
      ∀ (w : P.weylGroup) (R S : ↥regions) (D : Set V),
        minimal A R.val D → minimal A S.val ((fun x : V => w • x) '' D) →
        (label S).val = (fun x : V => w • x) '' (label R).val := by
  sorry

end
end OMA.S_mo_370892
