-- corrects: e-topp54-solid-grid-tsp
import Mathlib

/-!
# TSP (shortest covering tour) in solid grid graphs

Source: https://topp.openproblem.net/p54 (E. M. Arkin, S. P. Fekete, K. Islam, H. Meijer,
J. S. B. Mitchell, Y. Núñez-Rodríguez, V. Polishchuk, D. Rappaport and H. Xiao, Not being (super)
thin or solid is hard: a study of grid Hamiltonicity, Comput. Geom. 42 (2009); C. Umans and
W. Lenhart, Hamiltonian cycles in solid grid graphs, FOCS 1997)
Problem: https://lefttosolve.com/p/e-topp54-solid-grid-tsp
Credit: @nlhoahiep (original statement; corrected version)

Question, as the source states it: "Given a solid grid graph (finite induced subgraph of Z² with
no holes), can a shortest closed walk visiting all vertices be computed in polynomial time?"
The accepted answers are "Polynomial algorithm or NP-hardness".

What changed. The first version stated only that a polynomial-time algorithm exists. A proof of
NP-hardness, the second accepted answer, would not have refuted it (that needs `P ≠ NP`), so it could
not be settled by that answer. `main` is now the disjunction of the two accepted answers, as in
`e-mdt-complexity`: a polynomial-time algorithm for the shortest tour (unchanged), or NP-hardness of
the decision problem "is there a closed walk of length at most `k` visiting all vertices?".

Conventions:
* A grid graph is a finite set `V ⊆ ℤ²` with the edges joining points at distance `1` (the induced
  subgraph of the lattice). It has no holes if every bounded face of its plane embedding is a unit
  square. Equivalently (by the 4/8 duality of digital topology) no point of `ℤ² \ V` lies in a
  finite component of `ℤ² \ V` for 8-adjacency (points differing by at most `1` in each
  coordinate): a non-square bounded face contains a missing lattice point, whose 8-component stays
  inside the face, and a finite 8-component of missing points is enclosed by a 4-connected cycle of
  `V`. That form is used here (`NoHoles`).
* A closed walk visiting all vertices exists only for a connected graph, so only connected `V` are
  asked about (`Connected4`).
* A closed walk is a list `W` of points of `V`, consecutive points adjacent, with first point equal
  to the last; it visits all vertices if every point of `V` occurs in it. Its length (number of
  edges) is `W.length - 1`; for `V` a single point the walk `[v]` has length `0`. A shortest one is
  one whose length is at most that of every closed walk visiting all vertices.
* Polynomial time: a deterministic polynomial-time finite-alphabet TM2 machine (Mathlib's
  `Turing.TM2ComputableInPolyTime`) with input and output alphabet `Bool`, given the points of `V`
  in any order without repetition, and outputting a shortest closed walk.
* Encoding: two-bit symbols `[true, d]` (digit `d`) and `[false, true]` (end of a number). An integer
  is its sign digit (`true` for negative) then the binary digits (`Nat.bits`) of its absolute value,
  then end. A point is its two coordinates; a list of points is their concatenation.
* The decision problem is a language of binary strings: the code of `k` (binary digits, then end)
  followed by the code of the list of points of a connected solid `V`. A string of another form is a
  no-instance (recognising valid codes takes polynomial time). NP is given by polynomial-time
  verifiers with certificates of polynomial length, and NP-hard means that every language in NP
  reduces to the problem by a polynomial-time many-one reduction.
-/

namespace OMA.S_e_topp54_solid_grid_tsp_c2

/-- `g` is computable in deterministic polynomial time by a finite-alphabet TM2 machine. -/
def PolyTimeFun (g : List Bool → List Bool) : Prop :=
  ∃ machine : Turing.TM2ComputableInPolyTime
      (id : List Bool → List Bool) (id : List Bool → List Bool) g,
    ∀ k, Finite (machine.tm.Γ k)

/-- Grid adjacency: the points are at distance `1`. -/
def Adj4 (p q : ℤ × ℤ) : Prop :=
  |p.1 - q.1| + |p.2 - q.2| = 1

/-- 8-adjacency: distinct points differing by at most `1` in each coordinate. -/
def Adj8 (p q : ℤ × ℤ) : Prop :=
  p ≠ q ∧ |p.1 - q.1| ≤ 1 ∧ |p.2 - q.2| ≤ 1

/-- The grid graph on `V` is connected. -/
def Connected4 (V : Finset (ℤ × ℤ)) : Prop :=
  ∀ p ∈ V, ∀ q ∈ V,
    Relation.ReflTransGen (fun a b => a ∈ V ∧ b ∈ V ∧ Adj4 a b) p q

/-- No holes: every point outside `V` lies in an infinite 8-connected component of `ℤ² \ V`. -/
def NoHoles (V : Finset (ℤ × ℤ)) : Prop :=
  ∀ p ∉ V,
    {q | Relation.ReflTransGen (fun a b => a ∉ V ∧ b ∉ V ∧ Adj8 a b) p q}.Infinite

/-- `W` is a closed walk in the grid graph on `V` visiting every vertex. -/
def IsCoveringTour (V : Finset (ℤ × ℤ)) (W : List (ℤ × ℤ)) : Prop :=
  W ≠ [] ∧ W.head? = W.getLast? ∧ (∀ p ∈ W, p ∈ V) ∧ (∀ v ∈ V, v ∈ W) ∧
    List.IsChain Adj4 W

/-- Two-bit symbol for a digit. -/
def digit (d : Bool) : List Bool := [true, d]

/-- An integer: sign digit, binary digits of the absolute value, end of number. -/
def encodeInt (z : ℤ) : List Bool :=
  digit (decide (z < 0)) ++ (Nat.bits z.natAbs).flatMap digit ++ [false, true]

/-- A list of points. -/
def encodePoints (L : List (ℤ × ℤ)) : List Bool :=
  L.flatMap fun p => encodeInt p.1 ++ encodeInt p.2

/-- A shortest closed walk visiting all vertices of a solid grid graph can be computed in
polynomial time. -/
def PolyTour : Prop :=
    ∃ g : List Bool → List Bool, PolyTimeFun g ∧
      ∀ L : List (ℤ × ℤ), L.Nodup → L ≠ [] → Connected4 L.toFinset → NoHoles L.toFinset →
        ∃ W, g (encodePoints L) = encodePoints W ∧ IsCoveringTour L.toFinset W ∧
          ∀ W', IsCoveringTour L.toFinset W' → W.length ≤ W'.length

/-- A language (a decision problem on binary strings) is decided in polynomial time. -/
def InP (A : List Bool → Prop) : Prop :=
  ∃ g : List Bool → List Bool, PolyTimeFun g ∧ ∀ s, A s ↔ g s = [true]

/-- The string coding the pair `(s, c)`: the digits of `s`, end, then `c`. -/
def pairCode (s c : List Bool) : List Bool :=
  s.flatMap digit ++ [false, true] ++ c

/-- `A` is in NP: a polynomial-time verifier accepts some certificate of polynomial length exactly
for the strings of `A`. -/
def InNP (A : List Bool → Prop) : Prop :=
  ∃ V : List Bool → Prop, InP V ∧ ∃ p : Polynomial ℕ,
    ∀ s, A s ↔ ∃ c : List Bool, c.length ≤ p.eval s.length ∧ V (pairCode s c)

/-- `B` is NP-hard: every language in NP reduces to it by a polynomial-time many-one reduction. -/
def NPHard (B : List Bool → Prop) : Prop :=
  ∀ A : List Bool → Prop, InNP A →
    ∃ f : List Bool → List Bool, PolyTimeFun f ∧ ∀ s, A s ↔ B (f s)

/-- The decision version: `s` codes a bound `k` and a connected solid grid graph with a closed walk
of length at most `k` visiting all vertices (a walk of length `l` is a list of `l + 1` points). -/
def TourWithin (s : List Bool) : Prop :=
  ∃ (k : ℕ) (L : List (ℤ × ℤ)),
    s = (Nat.bits k).flatMap digit ++ [false, true] ++ encodePoints L ∧
    L.Nodup ∧ L ≠ [] ∧ Connected4 L.toFinset ∧ NoHoles L.toFinset ∧
    ∃ W, IsCoveringTour L.toFinset W ∧ W.length ≤ k + 1

/-- The shortest covering tour of a solid grid graph can be computed in polynomial time, or its
decision version is NP-hard. -/
theorem main : PolyTour ∨ NPHard TourWithin := by
  sorry

end OMA.S_e_topp54_solid_grid_tsp_c2
