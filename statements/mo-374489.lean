import Mathlib

/-!
# Is there a combinatorial representation of general topological manifolds similar to triangulations?

Source: https://mathoverflow.net/questions/374489 (Andi Bauer)
Credit: @SirMacke

The source asks whether general topological manifolds have a combinatorial representation similar to
"simplicial complexes modulo Pachner moves" for piecewise-linear manifolds: something graph-like, with
pieces representing local parts of the manifold glued together, subject to a finite set of moves.

Reading formalized here (the graph-like form, which the source calls the ideal one; the source is also
interested in other combinatorial representations, which this statement does not cover). In every
dimension `n` there are

* a *kit*: finitely many kinds of pieces (compact topological `n`-manifolds with boundary), finitely
  many ports (closed subsets of the boundary of a piece), and finitely many gluing homeomorphisms
  between ports. For triangulations: one simplex, its `n + 1` facets, the affine facet gluings;
* a finite set of *moves*, each replacing one finite graph of pieces by another inside a larger graph;

such that every closed topological `n`-manifold is glued from a finite graph of pieces, and two graphs
that give closed `n`-manifolds give homeomorphic ones exactly when the moves relate them.
As for triangulations, only graphs whose gluing is a closed manifold count as descriptions.
No piecewise-linear or smooth structure is assumed anywhere.
-/

namespace OMA.S_mo_374489

/-- Closed topological `n`-manifold: compact, Hausdorff, locally homeomorphic to `ℝⁿ`
(second countability follows from compactness). Neither connected nor nonempty is required. -/
def IsClosedManifold (n : ℕ) (M : Type) [TopologicalSpace M] : Prop :=
  T2Space M ∧ CompactSpace M ∧ Nonempty (ChartedSpace (EuclideanSpace ℝ (Fin n)) M)

/-- The closed half-space `{x ∈ ℝⁿ | 0 ≤ x₀}`; for `n = 0` it is the point `ℝ⁰`. -/
abbrev HalfSpace (n : ℕ) : Type :=
  {x : EuclideanSpace ℝ (Fin n) // ∀ i : Fin n, i.val = 0 → 0 ≤ x i}

/-- Compact topological `n`-manifold, possibly with boundary. -/
def IsCompactManifoldWithBoundary (n : ℕ) (X : Type) [TopologicalSpace X] : Prop :=
  T2Space X ∧ CompactSpace X ∧ Nonempty (ChartedSpace (HalfSpace n) X)

/-- The boundary points: those without a neighbourhood homeomorphic to an open subset of `ℝⁿ`. -/
def boundary (n : ℕ) (X : Type) [TopologicalSpace X] : Set X :=
  {x | ¬ ∃ e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n)), x ∈ e.source}

/-- A finite stock of `n`-dimensional pieces, with the ports along which they can be glued and the
gluing homeomorphisms that may be used. -/
structure Kit (n : ℕ) where
  /-- the kinds of pieces -/
  Piece : Type
  finitePiece : Finite Piece
  /-- the space of a piece -/
  Space : Piece → Type
  top : ∀ p, TopologicalSpace (Space p)
  isManifold : ∀ p, IsCompactManifoldWithBoundary n (Space p)
  /-- the ports of all pieces -/
  Port : Type
  finitePort : Finite Port
  /-- the piece that a port belongs to -/
  owner : Port → Piece
  /-- the subset of the piece that a port occupies -/
  carrier : ∀ a, Set (Space (owner a))
  isClosed_carrier : ∀ a, IsClosed (carrier a)
  carrier_subset : ∀ a, carrier a ⊆ boundary n (Space (owner a))
  /-- the names of the allowed gluings -/
  Label : Type
  finiteLabel : Finite Label
  src : Label → Port
  tgt : Label → Port
  /-- the homeomorphism by which a gluing identifies its two ports -/
  glue : ∀ l, carrier (src l) ≃ₜ carrier (tgt l)

variable {n : ℕ}

instance (K : Kit n) (p : K.Piece) : TopologicalSpace (K.Space p) := K.top p

/-- A finite graph of pieces: nodes carry kinds of pieces, and an edge `(v, l, w)` glues the port
`src l` of the piece at `v` to the port `tgt l` of the piece at `w` by the homeomorphism `glue l`.
Every port of every node is used by at most one end of one edge. -/
structure Diagram (K : Kit n) where
  size : ℕ
  kind : Fin size → K.Piece
  edges : Set (Fin size × K.Label × Fin size)
  kind_src : ∀ e ∈ edges, kind e.1 = K.owner (K.src e.2.1)
  kind_tgt : ∀ e ∈ edges, kind e.2.2 = K.owner (K.tgt e.2.1)
  port_once : Function.Injective
    (Sum.elim (fun e : edges => (e.1.1, K.src e.1.2.1)) (fun e : edges => (e.1.2.2, K.tgt e.1.2.1)))

namespace Diagram

variable {K : Kit n}

/-- The disjoint union of the pieces at the nodes of the graph. -/
abbrev Total (D : Diagram K) : Type := Σ v : Fin D.size, K.Space (D.kind v)

/-- The two points are identified by an edge of the graph. The heterogeneous equalities compare points
of the piece at a node with points of the equal piece that owns the port. -/
def Glued (D : Diagram K) (x y : D.Total) : Prop :=
  ∃ e ∈ D.edges, x.1 = e.1 ∧ y.1 = e.2.2 ∧ ∃ z : K.carrier (K.src e.2.1),
    HEq x.2 z.1 ∧ HEq y.2 (K.glue e.2.1 z).1

/-- The space described by the graph: the pieces glued along the edges, with the quotient topology. -/
abbrev Realization (D : Diagram K) : Type := Quot D.Glued

end Diagram

/-- A move: a left and a right graph of pieces that share some nodes (the interface). -/
structure Move (K : Kit n) where
  left : Diagram K
  right : Diagram K
  shared : ℕ
  inLeft : Fin shared ↪ Fin left.size
  inRight : Fin shared ↪ Fin right.size
  kind_eq : ∀ i, left.kind (inLeft i) = right.kind (inRight i)

/-- Rename the nodes of an edge. -/
def mapEdge {A B L : Type} (f : A → B) (e : A × L × A) : B × L × B := (f e.1, e.2.1, f e.2.2)

/-- `D` consists of the graph `P`, placed by `f`, and of `c` further nodes, placed by `g`, together with
the further edges `E`, which run between further nodes and interface nodes `j i` of `P` only. -/
def Decomposes {K : Kit n} (D P : Diagram K) {s c : ℕ} (j : Fin s → Fin P.size)
    (kindC : Fin c → K.Piece) (E : Set ((Fin c ⊕ Fin s) × K.Label × (Fin c ⊕ Fin s))) : Prop :=
  ∃ (f : Fin P.size → Fin D.size) (g : Fin c → Fin D.size),
    Function.Bijective (Sum.elim g f) ∧
    (∀ v, D.kind (f v) = P.kind v) ∧ (∀ v, D.kind (g v) = kindC v) ∧
    D.edges = mapEdge f '' P.edges ∪ mapEdge (Sum.elim g (f ∘ j)) '' E ∧
    Disjoint (mapEdge f '' P.edges) (mapEdge (Sum.elim g (f ∘ j)) '' E)

/-- `D'` arises from `D` by replacing a copy of the left graph of `m` by the right one, leaving the rest
of the graph (further nodes and edges `E`) unchanged. -/
def Move.Applies {K : Kit n} (m : Move K) (D D' : Diagram K) : Prop :=
  ∃ (c : ℕ) (kindC : Fin c → K.Piece)
    (E : Set ((Fin c ⊕ Fin m.shared) × K.Label × (Fin c ⊕ Fin m.shared))),
    Decomposes D m.left m.inLeft kindC E ∧ Decomposes D' m.right m.inRight kindC E

/-- The two graphs differ only by the numbering of their nodes. -/
def Diagram.Iso {K : Kit n} (D D' : Diagram K) : Prop :=
  ∃ f : Fin D.size ≃ Fin D'.size, (∀ v, D'.kind (f v) = D.kind v) ∧ D'.edges = mapEdge f '' D.edges

/-- The graphs of pieces that describe a closed `n`-manifold. -/
abbrev Description (K : Kit n) : Type := {D : Diagram K // IsClosedManifold n D.Realization}

/-- Two descriptions are related by the moves in `S`, used in either direction and finitely often. -/
def Related {K : Kit n} (S : Set (Move K)) : Description K → Description K → Prop :=
  Relation.EqvGen fun D D' => D.1.Iso D'.1 ∨ ∃ m ∈ S, m.Applies D.1 D'.1

theorem main : ∀ n : ℕ, ∃ (K : Kit n) (S : Set (Move K)), S.Finite ∧
    (∀ (M : Type) [TopologicalSpace M], IsClosedManifold n M →
      ∃ D : Description K, Nonempty (M ≃ₜ D.1.Realization)) ∧
    (∀ D D' : Description K,
      Nonempty (D.1.Realization ≃ₜ D'.1.Realization) ↔ Related S D D') := by
  sorry

end OMA.S_mo_374489
