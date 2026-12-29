-- corrects: mo-211522
import Mathlib

/-!
# Cycles covering the edges of the graph corresponding to the Van Kampen diagram of a presentation of a group

Source: https://mathoverflow.net/questions/211522
Credit: @yhay81

The question. Let `G = ⟨x_1, ..., x_n | r_1, ..., r_m⟩` and let `Γ` be a labelled directed graph
corresponding to this presentation. Take any set `C` of cycles of the underlying undirected graph `Γ_1`
such that every edge lies on a cycle of `C`, and let `R_1, ..., R_k` be the labels of the cycles in `C`.
Is `⟨x_1, ..., x_n | R_1, ..., R_k⟩` a presentation for `G`? The theorem `main` states that it is.

The graph `Γ`. In a comment the asker (Alireza Abdollahi) explains that referring to Van Kampen diagrams
may not be necessary: `Γ` is a directed labelled graph with at least one cycle corresponding to each
relation `r_i`, for example `m` disjoint cycles, or a graph obtained by gluing such cycles properly.
Hence we require that every `r_i` is the word read on some cycle, and that every edge lies on a cycle
on which some `r_i` is read.

What is repaired. The former edition had only the first of these two requirements, so `Γ` could have
edges unrelated to the relators; a single loop with no relators at all (`m = 0`) refuted it.

Conventions.
- Relators and labels are words in the letters `(x, true)` for `x` and `(x, false)` for its inverse;
  an edge traversed against its direction contributes the inverse letter.
- `Γ` is finite and may have multiple edges and loops; the graph the asker writes down in the comments
  has two vertices and four parallel edges.
- A cycle repeats no edge and no vertex. It is written as a list of steps from some starting point.
- `is a presentation for G` means that `G` is isomorphic to the presented group. This is the weakest
  reading, so its refutation also refutes the reading in which the generators must correspond.

Answer. The claim is false. The counterexample is from Derek Holt's comments: the relators `ab⁻¹`,
`bc⁻¹`, `cd⁻¹`, and the two cycles labelled `ab⁻¹` and `cd⁻¹`. The asker agrees there that this answers
the question negatively.

Not treated: the asker's further question, in the same comment, whether there are examples without
multiple edges.
-/

namespace OMA.S_mo_211522_c2

/-- A finite directed graph (multiple edges and loops allowed) with edges labelled by `Fin n`,
the index set of the generators `x_1, ..., x_n`. -/
structure LabelledGraph (n : ℕ) where
  V : Type
  E : Type
  finV : Finite V
  finE : Finite E
  src : E → V
  tgt : E → V
  lab : E → Fin n

namespace LabelledGraph

variable {n : ℕ} (Γ : LabelledGraph n)

/-- The vertex where a step begins; `(e, true)` traverses `e` along its direction, `(e, false)`
against it. -/
def start (s : Γ.E × Bool) : Γ.V := if s.2 then Γ.src s.1 else Γ.tgt s.1

/-- The vertex where a step ends. -/
def finish (s : Γ.E × Bool) : Γ.V := if s.2 then Γ.tgt s.1 else Γ.src s.1

/-- `c` is a cycle of the underlying undirected graph: a nonempty list of steps without repeated edge
or vertex, in which each step ends where the next one begins, and the last ends where the first begins. -/
def IsCycle (c : List (Γ.E × Bool)) : Prop :=
  c ≠ [] ∧ (c.map Prod.fst).Nodup ∧ (c.map Γ.start).Nodup ∧
    c.map Γ.finish = (c.map Γ.start).rotate 1

/-- The word read on a list of steps. -/
def label (c : List (Γ.E × Bool)) : List (Fin n × Bool) :=
  c.map fun s => (Γ.lab s.1, s.2)

/-- `Γ` is a graph made of relator cycles: every relator is read on some cycle, and every edge lies on
a cycle on which a relator is read. -/
def IsGraphOf {m : ℕ} (r : Fin m → List (Fin n × Bool)) : Prop :=
  (∀ i, ∃ c, Γ.IsCycle c ∧ Γ.label c = r i) ∧
    ∀ e : Γ.E, ∃ c, Γ.IsCycle c ∧ e ∈ c.map Prod.fst ∧ ∃ i, Γ.label c = r i

end LabelledGraph

/-- `G` has the presentation with generators `x_1, ..., x_n` and the words in `W` as relators. -/
def HasPresentation (G : Type) [Group G] {n : ℕ} (W : Set (List (Fin n × Bool))) : Prop :=
  Nonempty (G ≃* PresentedGroup (FreeGroup.mk '' W))

/-- The labels of any set of cycles covering all edges of `Γ` are the relators of a presentation
of `G`. -/
theorem main : ∀ (G : Type) [Group G] (n m : ℕ) (r : Fin m → List (Fin n × Bool)),
    HasPresentation G (Set.range r) →
    ∀ Γ : LabelledGraph n, Γ.IsGraphOf r →
    ∀ C : Set (List (Γ.E × Bool)), (∀ c ∈ C, Γ.IsCycle c) →
      (∀ e : Γ.E, ∃ c ∈ C, e ∈ c.map Prod.fst) →
      HasPresentation G (Γ.label '' C) := by
  sorry

end OMA.S_mo_211522_c2
