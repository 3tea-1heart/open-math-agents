-- corrects: mo-168669
import Mathlib

/-!
# Components and cell decompositions of a quadric of signature (p,q)

Source: https://mathoverflow.net/questions/168669
Credit: @yhay81

For a real homogeneous polynomial `f` the source looks at the hypersurface `H = {f = 1}` in `ℝ^n`.
It asks how to compute the number of connected components of `H` (Q1) and a cellular decomposition of
a component (Q2), and then (Q3): what about Q1 and Q2 for a quadric of signature `(p,q)`?
This edition answers Q3, both parts, for all `p` and `q`. Q1 and Q2 for a general `f` are not treated.

The former edition stated only that the two branches of `x^2 - y^2 = 1` in the plane are connected,
disjoint and cover the curve: the single case `p = q = 1`, without a cell decomposition.

Conventions. `Q` is a quadratic form on `ℝ^n`. Signature `(p,q)` means that there are linear
coordinates `(x,y)` in `ℝ^p × ℝ^q` on `ℝ^n` with `Q = ∑ x_i^2 - ∑ y_j^2` (so `n = p + q` and `Q` is
nondegenerate). The theorem holds for every such coordinate system `e`. The source assumes that `H` is
smooth; the theorem needs no such hypothesis.

Number of components: `0` if `p = 0`, `2` if `p = 1`, and `1` if `p ≥ 2`.

Cell decomposition: every component `C` is a CW complex (Mathlib's `Topology.CWComplex`), and its open
cells are listed explicitly. Cut `ℝ^q` into the open faces of the unit cubes with integer corners. Over
an open face of dimension `d` the quadric has one cell of dimension `d`, where `x` lies on the positive
first coordinate axis of `ℝ^p`, and one cell of dimension `d + (p - 1)`, where `x` does not. The open
cells of `C` are exactly those of these sets that are contained in `C`.

Argument: `x = √(1 + |y|^2) s` with `s` in the unit sphere of `ℝ^p`, and the sphere is divided into the
point `(1,0,...,0)` and its complement.
-/

namespace OMA.S_mo_168669_c2

/-- The quadric `Q = 1`. -/
def quadric {n : ℕ} (Q : QuadraticForm ℝ (Fin n → ℝ)) : Set (Fin n → ℝ) := {v | Q v = 1}

/-- The set of connected components of a subset `H` of a topological space. -/
def components {X : Type} [TopologicalSpace X] (H : Set X) : Set (Set X) :=
  {C | ∃ v ∈ H, C = connectedComponentIn H v}

/-- `v ↦ e v = (x,y)` are linear coordinates in which `Q` is `∑ x_i^2 - ∑ y_j^2`, with `p` plus signs
and `q` minus signs. -/
def IsSignatureCoord {n p q : ℕ} (Q : QuadraticForm ℝ (Fin n → ℝ))
    (e : (Fin n → ℝ) ≃ₗ[ℝ] (Fin p → ℝ) × (Fin q → ℝ)) : Prop :=
  ∀ v, Q v = ∑ i, (e v).1 i ^ 2 - ∑ j, (e v).2 j ^ 2

/-- The open face, of dimension `S.card`, of the integer cube grid in `ℝ^q`: the coordinates in `S` vary
in an open unit interval `(m j, m j + 1)`, the others are fixed to the integer `m j`. -/
def openFace {q : ℕ} (S : Finset (Fin q)) (m : Fin q → ℤ) : Set (Fin q → ℝ) :=
  {y | ∀ j, (j ∈ S → (m j : ℝ) < y j ∧ y j < m j + 1) ∧ (j ∉ S → y j = m j)}

/-- `x` lies on the positive first coordinate axis of `ℝ^p`. -/
def OnRay {p : ℕ} (x : Fin p → ℝ) : Prop :=
  ∀ i, (i.val = 0 → 0 < x i) ∧ (i.val ≠ 0 → x i = 0)

/-- The points of the quadric with `y` in a given open face and `x` on the ray. -/
def rayCell {n p q : ℕ} (Q : QuadraticForm ℝ (Fin n → ℝ))
    (e : (Fin n → ℝ) ≃ₗ[ℝ] (Fin p → ℝ) × (Fin q → ℝ)) (S : Finset (Fin q)) (m : Fin q → ℤ) :
    Set (Fin n → ℝ) :=
  {v | v ∈ quadric Q ∧ OnRay (e v).1 ∧ (e v).2 ∈ openFace S m}

/-- The points of the quadric with `y` in a given open face and `x` not on the ray. -/
def offCell {n p q : ℕ} (Q : QuadraticForm ℝ (Fin n → ℝ))
    (e : (Fin n → ℝ) ≃ₗ[ℝ] (Fin p → ℝ) × (Fin q → ℝ)) (S : Finset (Fin q)) (m : Fin q → ℤ) :
    Set (Fin n → ℝ) :=
  {v | v ∈ quadric Q ∧ ¬ OnRay (e v).1 ∧ (e v).2 ∈ openFace S m}

theorem main : ∀ (n p q : ℕ) (Q : QuadraticForm ℝ (Fin n → ℝ))
    (e : (Fin n → ℝ) ≃ₗ[ℝ] (Fin p → ℝ) × (Fin q → ℝ)), IsSignatureCoord Q e →
    (components (quadric Q)).encard = (if p = 0 then 0 else if p = 1 then 2 else 1) ∧
    ∀ C ∈ components (quadric Q), ∃ cw : Topology.CWComplex C,
      ∀ (k : ℕ) (A : Set (Fin n → ℝ)),
        (∃ i : cw.cell k, cw.map k i '' Metric.ball 0 1 = A) ↔
          A ⊆ C ∧ ∃ (S : Finset (Fin q)) (m : Fin q → ℤ),
            (A = rayCell Q e S m ∧ k = S.card) ∨ (A = offCell Q e S m ∧ k = S.card + (p - 1)) := by
  sorry

end OMA.S_mo_168669_c2
