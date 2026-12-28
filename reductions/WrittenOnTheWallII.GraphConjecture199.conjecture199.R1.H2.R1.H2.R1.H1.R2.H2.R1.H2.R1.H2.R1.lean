import OMAReductions.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1

open SimpleGraph

def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → vertexConnectivity G + 2 ≤ G.indepNum →
    largestInducedTreeSize G - 2 ≤ vertexConnectivity G →
    G.CliqueFree 3 →
    ((∀ x y, G.dist x y ≤ 3) ∧
      (∀ v, (G.neighborFinset v).card ≤ vertexConnectivity G + 1) ∧
      (∃ v, (G.neighborFinset v).card = vertexConnectivity G) ∧
      ∀ (S : Finset V), S.card = vertexConnectivity G →
        ∀ x y : ↥((S : Set V)ᶜ), ¬ (G.induce ((S : Set V)ᶜ)).Reachable x y →
          G.neighborFinset x.val = S ∨ G.neighborFinset y.val = S)

-- Search can start at a vertex of known degree and use distance at most three.
-- Each minimum cut has at most one component containing an edge.
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.Connected → Gᶜ.Connected → 8 ≤ vertexConnectivity G →
    vertexConnectivity G + 2 ≤ G.indepNum →
    largestInducedTreeSize G - 2 ≤ vertexConnectivity G →
    (∀ U : Finset V, Nat.card (G.induce ((U : Set V)ᶜ)).ConnectedComponent ≤ U.card + 1) →
    ¬ G.IsBipartite → G.CliqueFree 3 → G.girth = 4 →
    (∃ a : V, ∃ p : G.Walk a a, p.IsCycle ∧ p.length = 5) →
    (¬ ∃ c : V → Fin 5, ∀ a b, G.Adj a b → c b = c a + 1 ∨ c a = c b + 1) →
    ((∀ x y, G.dist x y ≤ 3) ∧
      (∀ v, (G.neighborFinset v).card ≤ vertexConnectivity G + 1) ∧
      (∃ v, (G.neighborFinset v).card = vertexConnectivity G) ∧
      ∀ (S : Finset V), S.card = vertexConnectivity G →
        ∀ x y : ↥((S : Set V)ᶜ), ¬ (G.induce ((S : Set V)ᶜ)).Reachable x y →
          G.neighborFinset x.val = S ∨ G.neighborFinset y.val = S) →
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian

theorem main : H1 → H2 → OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R1.H2 := by
  classical
  intro h1 h2 V _ _ G hc hcc hk hi ht hsep hb hf hg h5 hn
  exact h2 G hc hcc hk hi ht hsep hb hf hg h5 hn (h1 G hc hi ht hf)

end OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1
