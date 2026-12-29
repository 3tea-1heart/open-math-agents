-- corrects: arxiv-2502.10147
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Logic.Relation

/-!
# A recolouring version of Reed's conjecture (Conjecture 2)

**Correction (second reading).** The previous version was the conjunction of Conjecture 2 (all
graphs) and Conjecture 3 (triangle-free graphs, a different bound). The question asks only
Conjecture 2, and a counterexample to Conjecture 3 would have refuted the old statement without
answering it. This version keeps the first half only. The definitions are unchanged.

Source: Lucas De Meyer, Clément Legrand-Duchesne, Jared León, Tim Planken, Youri Tamitegama,
*A Recolouring Version of a Conjecture of Reed*, https://arxiv.org/abs/2502.10147v1, Conjecture 2:
any graph `G` is `k`-recolourable for all `k ≥ ⌈ω(G)/3 + 2(Δ(G)+1)/3⌉`.
-/

namespace OMA.S_arxiv_2502_10147_c2

/-- Swap two colours on the component of a single vertex in the
subgraph induced by those colours. -/
def IsKempeChange {n k : ℕ} (G : SimpleGraph (Fin n))
    (source target : G.Coloring (Fin k)) : Prop :=
  ∃ a b : Fin k, a ≠ b ∧
    let allowed : Set (Fin n) := {v | source v = a ∨ source v = b}
    ∃ root : allowed, ∀ v : Fin n,
      let onComponent := ∃ hv : v ∈ allowed, (G.induce allowed).Reachable root ⟨v, hv⟩
      (onComponent → target v = Equiv.swap a b (source v)) ∧
      (¬ onComponent → target v = source v)

def IsRecolorable {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : Prop :=
  ∀ source target : G.Coloring (Fin k),
    Relation.ReflTransGen (IsKempeChange G) source target

/-- Conjecture 2, with the ceiling bound cleared by the positive
denominator three. -/
theorem main :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (k : ℕ),
      letI : DecidableRel G.Adj := fun a b => Classical.propDecidable (G.Adj a b)
      G.cliqueNum + 2 * (G.maxDegree + 1) ≤ 3 * k → IsRecolorable G k := by
  sorry

end OMA.S_arxiv_2502_10147_c2
