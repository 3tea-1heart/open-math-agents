-- corrects: mo-458401
import Mathlib

/-!
# Fewest arcs that give an acyclic digraph a Hamiltonian circuit

Source: https://mathoverflow.net/questions/458401
Credit: @yhay81

The source notes that every directed graph without cycles gets a Hamiltonian circuit once enough edges
are added, and asks one question: is there a method to minimize the number of added edges?

The method stated here, for an acyclic digraph `G` on a finite vertex set `V` with at least two vertices:
1. choose a maximum matching `M` of `G`, that is, a largest set of arcs of `G` in which no two arcs have
   the same tail and no two have the same head (a maximum matching of the bipartite graph with a tail
   copy and a head copy of each vertex);
2. follow the arcs of `M`; they split `V` into disjoint directed paths, some of them single vertices;
3. list these paths in any order, and add an arc from the end of each path to the start of the next one,
   and from the end of the last path to the start of the first one.
The theorem says that step 2 is always possible, that step 3 always gives a Hamiltonian circuit, that it
adds exactly `|V| - |M|` arcs, and that no set with fewer arcs works. This is the standard reduction of
minimum path covers of acyclic digraphs to bipartite matching; no originality is claimed.

The former edition proved that trying all cyclic orders of the vertices and keeping the best one is
correct. That exhaustive search works for every digraph and does not use that `G` has no cycles.

Conventions: the added arcs are ordered pairs of vertices and need not keep the graph acyclic (the asker
says so in a comment). A Hamiltonian circuit is given by its successor map, a permutation that is one
cycle through all vertices. The one-vertex graph is left out, since its only circuit would be a loop.
How to find a maximum matching in step 1 and the running time are not part of the statement.
-/

namespace OMA.S_mo_458401_c2

/-- `G` has no directed cycle (in particular no loop). -/
def Acyclic {V : Type} (G : Digraph V) : Prop :=
  ∀ v, ¬ Relation.TransGen G.Adj v v

/-- The digraph `G` with the arcs in `H` added. -/
def addArcs {V : Type} (G : Digraph V) (H : Finset (V × V)) : Digraph V where
  Adj u v := G.Adj u v ∨ (u, v) ∈ H

/-- Some permutation `σ` is a single cycle through all vertices, and each `v → σ v` is an arc. -/
def HasHamiltonianCircuit {V : Type} (G : Digraph V) : Prop :=
  ∃ σ : Equiv.Perm V, σ.IsCycleOn Set.univ ∧ ∀ v, G.Adj v (σ v)

/-- A set of arcs of `G`, no two with the same tail and no two with the same head. -/
def IsMatching {V : Type} (G : Digraph V) (M : Finset (V × V)) : Prop :=
  (∀ a ∈ M, G.Adj a.1 a.2) ∧ (∀ a ∈ M, ∀ b ∈ M, a.1 = b.1 → a = b) ∧
    (∀ a ∈ M, ∀ b ∈ M, a.2 = b.2 → a = b)

/-- A matching with the largest possible number of arcs. -/
def IsMaximumMatching {V : Type} (G : Digraph V) (M : Finset (V × V)) : Prop :=
  IsMatching G M ∧ ∀ N, IsMatching G N → N.card ≤ M.card

/-- `L` lists the paths formed by the arcs of `M`: the paths are nonempty, every vertex is on exactly
one path and occurs there once, and `(u, v) ∈ M` exactly when `v` comes right after `u` on a path. -/
def IsPathList {V : Type} (M : Finset (V × V)) (L : List (List V)) : Prop :=
  (∀ P ∈ L, P ≠ []) ∧ L.flatten.Nodup ∧ (∀ v, v ∈ L.flatten) ∧
    ∀ u v, (u, v) ∈ M ↔ ∃ P ∈ L, [u, v] <:+: P

open Classical in
/-- The arcs from the last vertex of each path of `L` to the first vertex of the next path, where the
path after the last one is the first one. -/
noncomputable def links {V : Type} [Fintype V] (L : List (List V)) : Finset (V × V) :=
  Finset.univ.filter fun a => ∃ i < L.length, ∃ P ∈ L[i]?, ∃ Q ∈ L[(i + 1) % L.length]?,
    a.1 ∈ P.getLast? ∧ a.2 ∈ Q.head?

theorem main : ∀ (V : Type) [Fintype V] (G : Digraph V), 2 ≤ Fintype.card V → Acyclic G →
    (∃ M, IsMaximumMatching G M) ∧
    ∀ M, IsMaximumMatching G M →
      (∃ L, IsPathList M L) ∧
      ∀ L, IsPathList M L →
        HasHamiltonianCircuit (addArcs G (links L)) ∧
        (links L).card + M.card = Fintype.card V ∧
        ∀ H, HasHamiltonianCircuit (addArcs G H) → (links L).card ≤ H.card := by
  sorry

end OMA.S_mo_458401_c2
