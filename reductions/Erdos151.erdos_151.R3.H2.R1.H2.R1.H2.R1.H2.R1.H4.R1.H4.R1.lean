import OMAReductions.R_Erdos151_erdos_151_R3_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1

-- Reduction Erdos151.erdos_151.R3.H2.R1.H2.R1.H2.R1.H2.R1.H4.R1.H4.R1 of step Erdos151.erdos_151.R3.H2.R1.H2.R1.H2.R1.H2.R1.H4.R1.H4
-- Credit: @ThatServerGuy
/-!
Choose any set U one below the threshold containing no member of the
covering family. Extend any compatible set of disjoint two-vertex
members with one endpoint in U. Every choice of one endpoint from
each pair, together with the unpaired vertices of U, still avoids
the family. In a maximal extension every exterior vertex must see
an unpaired vertex and have two neighbours in the whole support.

For a fixed unpaired vertex j consider exterior vertices seeing only
j among unpaired vertices. Their possible choices of endpoints avoiding
them must be pairwise disjoint. Counting those choices gives a weighted
bound, even when the exterior vertices touch different pairs.
The last case keeps edge criticality and the private witnesses and
does not require hypotheses about the auxiliary graph J.
-/
namespace OMA.R_Erdos151_erdos_151_R3_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1
open Finset SimpleGraph
open scoped Classical

def H1 : Prop := ∀ (n k : ℕ) (G : SimpleGraph (Fin n)) (M : Finset (Finset (Fin n))),
  (∀ S : Finset (Fin n), S.card = k → ∃ t ∈ M, t ⊆ S) →
  (∀ t ∈ M, G.IsBigMaximalClique t) →
  ∀ (U : Finset (Fin n)), U.card + 1 = k → (∀ t ∈ M, ¬ t ⊆ U) →
  let ok := fun (A : Finset (Fin n)) (f : Fin n → Fin n) =>
    A ⊆ U ∧ Set.InjOn f ↑A ∧ Disjoint (A.image f) U ∧
    (∀ i ∈ A, ({i,f i} : Finset (Fin n)) ∈ M) ∧
    ∀ t ∈ M, t ⊆ U ∪ A.image f → ∃ i ∈ A, t = {i,f i}
  ∀ (A₀ : Finset (Fin n)) (f₀ : Fin n → Fin n), ok A₀ f₀ →
  ∃ (A : Finset (Fin n)) (f : Fin n → Fin n), ok A f ∧ A₀ ⊆ A ∧ (∀ i ∈ A₀, f i = f₀ i) ∧
    ∀ v ∉ U ∪ A.image f, ∀ j ∈ U \ A, ∃ z ∈ U ∪ A.image f, G.Adj v z ∧ z ≠ j

def H2 : Prop := ∀ (n k : ℕ) (G : SimpleGraph (Fin n)) (M : Finset (Finset (Fin n))),
  (∀ S : Finset (Fin n), S.card = k → ∃ t ∈ M, t ⊆ S) →
  (∀ t ∈ M, G.IsBigMaximalClique t) →
  ∀ (U : Finset (Fin n)), U.card + 1 = k → (∀ t ∈ M, ¬ t ⊆ U) →
  let ok := fun (A : Finset (Fin n)) (f : Fin n → Fin n) =>
    A ⊆ U ∧ Set.InjOn f ↑A ∧ Disjoint (A.image f) U ∧
    (∀ i ∈ A, ({i,f i} : Finset (Fin n)) ∈ M) ∧
    ∀ t ∈ M, t ⊆ U ∪ A.image f → ∃ i ∈ A, t = {i,f i}
  ∀ (A : Finset (Fin n)) (f : Fin n → Fin n), ok A f →
    (∀ v ∉ U ∪ A.image f, ∀ j ∈ U \ A, ∃ z ∈ U ∪ A.image f, G.Adj v z ∧ z ≠ j) →
    let W := U ∪ A.image f
    let C := U \ A
    (∀ v ∉ W, (∃ j ∈ C, G.Adj v j) ∧ 2 ≤ (W.filter (G.Adj v)).card) ∧
    ∀ j ∈ C,
      let P := Wᶜ.filter fun v => C.filter (G.Adj v) = {j}
      (∀ v ∈ P, ({v,j} : Finset (Fin n)) ∈ M) ∧
      (∑ v ∈ P, 2 ^ (A \ (A.filter (G.Adj v) ∪ A.filter fun i => G.Adj v (f i))).card)
        ≤ 2 ^ A.card

def H3 : Prop := ∀ (n:ℕ) (G:SimpleGraph (Fin n)),
  let V := Fin n
  let b := Erdos151.H n - 1
  let p := fun x => (univ.filter (fun y => G.Adj x y∧∃z,G.Adj x z∧G.Adj y z)).card
  35≤n→11≤b→Erdos151.H (n-1)=b→
  (∀v,(univ.filter (G.Adj v)).card≤b)→
  (∀L:SimpleGraph V,L.edgeFinset.card < G.edgeFinset.card→
    L.cliqueTransversalNumber < G.cliqueTransversalNumber)→
  (∀v,p v=0 ∨ 5≤p v)→
  let k := n-G.cliqueTransversalNumber+1
  ∀ M:Finset (Finset V),
    (∀ S:Finset V, S.card=k→∃ t∈M, t⊆S)→
    (∀ t∈M, G.IsBigMaximalClique t)→
    (∀ x y, G.Adj x y→∃ t∈M, x∈t∧y∈t)→
    (∀ t∈M, ∃ S:Finset V, S.card=k∧t⊆S∧(∀ q∈M, q⊆S→q=t) ∧
      ∀ X Y:Fin 4→V, Function.Injective X→Function.Injective Y→
      (∀ x, X x∈t)→(∀ i, Y i∈S \ t)→
      ∀ a:Fin 4→Fin 4→V,
        (∀ x i, a x i ∉ S∧t.filter (G.Adj (a x i))={X x} ∧
          (S \ t).filter (G.Adj (a x i))={Y i})→False)→
  (∀ (U : Finset (Fin n)), U.card + 1 = k → (∀ t ∈ M, ¬ t ⊆ U) →
  let ok := fun (A : Finset (Fin n)) (f : Fin n → Fin n) =>
    A ⊆ U ∧ Set.InjOn f ↑A ∧ Disjoint (A.image f) U ∧
    (∀ i ∈ A, ({i,f i} : Finset (Fin n)) ∈ M) ∧
    ∀ t ∈ M, t ⊆ U ∪ A.image f → ∃ i ∈ A, t = {i,f i}
  ∀ (A₀ : Finset (Fin n)) (f₀ : Fin n → Fin n), ok A₀ f₀ →
  ∃ (A : Finset (Fin n)) (f : Fin n → Fin n), ok A f ∧ A₀ ⊆ A ∧ (∀ i ∈ A₀, f i = f₀ i) ∧
    let W := U ∪ A.image f
    let C := U \ A
    (∀ v ∉ W, (∃ j ∈ C, G.Adj v j) ∧ 2 ≤ (W.filter (G.Adj v)).card) ∧
    ∀ j ∈ C,
      let P := Wᶜ.filter fun v => C.filter (G.Adj v) = {j}
      (∀ v ∈ P, ({v,j} : Finset (Fin n)) ∈ M) ∧
      (∑ v ∈ P, 2 ^ (A \ (A.filter (G.Adj v) ∪ A.filter fun i => G.Adj v (f i))).card)
        ≤ 2 ^ A.card) →
  G.cliqueTransversalNumber≤n - Erdos151.H n

theorem main : H1 → H2 → H3 → OMA.R_Erdos151_erdos_151_R3_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H4 := by
  intro extend pack last n G J _ _ _ _ _ _ _ _ _ _ _ _ hn hb jump deg crit
    _ _ _ _ _ _ _ _ _ _ _ link _ _ k M trap maximal
    edges each
  apply last n G hn hb jump deg crit link M trap maximal edges each
  intro U sz free ok A₀ f₀ seed
  obtain ⟨D,g,h,inc,same,sat⟩ := extend n k G M trap maximal U sz free A₀ f₀ seed
  exact ⟨D,g,h,inc,same,pack n k G M trap maximal U sz free D g h sat⟩

end OMA.R_Erdos151_erdos_151_R3_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1
