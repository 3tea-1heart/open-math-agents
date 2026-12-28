import OMAReductions.R_Erdos151_erdos_151_R3_H2_R1_H2_R1_H2_R1_H2_R1

-- Reduction Erdos151.erdos_151.R3.H2.R1.H2.R1.H2.R1.H2.R1.H4.R1 of step Erdos151.erdos_151.R3.H2.R1.H2.R1.H2.R1.H2.R1.H4
-- Credit: @ThatServerGuy
/-!
Extract one irredundant family of maximal cliques covering every set
of size one more than the maximum free size. For a private witness,
a rectangle of singleton contacts forces a diagonal in a triangle-free
graph. A four by four array cannot have this property.
-/
namespace OMA.R_Erdos151_erdos_151_R3_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1
open Finset SimpleGraph
open scoped Classical

def H1 : Prop := ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
  (∀ L : SimpleGraph (Fin n), L.edgeFinset.card < G.edgeFinset.card →
      L.cliqueTransversalNumber < G.cliqueTransversalNumber) →
  n - Erdos151.H n < G.cliqueTransversalNumber →
  ∃ M : Finset (Finset (Fin n)),
    (∀ S : Finset (Fin n), S.card = n - G.cliqueTransversalNumber + 1 → ∃ t ∈ M, t ⊆ S) ∧
    (∀ t ∈ M, G.IsBigMaximalClique t) ∧
    (∀ x y, G.Adj x y → ∃ t ∈ M, x ∈ t ∧ y ∈ t) ∧
    ∀ t ∈ M, ∃ S : Finset (Fin n), S.card = n - G.cliqueTransversalNumber + 1 ∧ t ⊆ S ∧
      ∀ q ∈ M, q ⊆ S → q = t

def H2 : Prop := ∀ (n : ℕ) (k : ℕ) (G : SimpleGraph (Fin n)) (M : Finset (Finset (Fin n))),
  (∀ S : Finset (Fin n), S.card = k → ∃ t ∈ M, t ⊆ S) →
  (∀ t ∈ M, G.IsBigMaximalClique t) →
  ∀ t ∈ M, ∀ S : Finset (Fin n), S.card = k → t ⊆ S →
  (∀ q ∈ M, q ⊆ S → q = t) →
  ∀ (r c : ℕ) (X : Fin r → Fin n) (Y : Fin c → Fin n), Function.Injective X → Function.Injective Y →
  (∀ x, X x ∈ t) → (∀ i, Y i ∈ S \ t) →
  ∀ a : Fin r → Fin c → Fin n,
  (∀ x i, a x i ∉ S ∧ t.filter (G.Adj (a x i)) = {X x} ∧
    (S \ t).filter (G.Adj (a x i)) = {Y i}) →
  ∃ F : SimpleGraph (Fin n), F.CliqueFree 3 ∧ ∀ i j, i ≠ j → ∀ x y, x ≠ y →
    F.Adj (a x i) (a y j) ∨ F.Adj (a y i) (a x j)

def H3 : Prop := ∀ (n : ℕ) (F : SimpleGraph (Fin n)), F.CliqueFree 3 →
  ∀ a : Fin 4 → Fin 4 → Fin n,
  (∀ i j, i ≠ j → ∀ x y, x ≠ y →
    F.Adj (a x i) (a y j) ∨ F.Adj (a y i) (a x j)) → False

def H4 : Prop := ∀ (n:ℕ) (G J:SimpleGraph (Fin n)),
  let V := Fin n
  let b := Erdos151.H n - 1
  let T := G.cliqueFinset 3
  let E := fun t:Finset V => t.sym2.filter fun e => ¬e.IsDiag
  let A := T.biUnion E
  let f := fun (X:Finset (Sym2 V)) (t:Finset V) => ∃ e∈X, e∈E t
  let q := fun x => (univ.filter (J.Adj x)).card
  let B := univ.filter fun x => 0 < q x
  let p := fun x => (univ.filter (fun y => G.Adj x y∧∃z,G.Adj x z∧G.Adj y z)).card
  let good := fun L:SimpleGraph V => ∃ F:SimpleGraph V,F≤L∧F.CliqueFree 3 ∧
    ∀t,G.IsBigMaximalClique t→L.IsClique ↑t→∃x∈t,∃y∈t,F.Adj x y
  let m := J.edgeFinset.card
  let r := (J.cliqueFinset 3).card
  35≤n→11≤b→Erdos151.H (n-1)=b→
  (∀v,(univ.filter (G.Adj v)).card≤b)→
  (∀L:SimpleGraph V,L.edgeFinset.card < G.edgeFinset.card→
    L.cliqueTransversalNumber < G.cliqueTransversalNumber)→
  (∀P⊆A,∀N⊆A,Disjoint P N→N.Nonempty→(∀t∈T,f P t ↔ f N t)→False)→
  (∀X⊆A,X.card≤(T.filter (f X)).card)→A.card < T.card→
  (∀X⊆A,∀t∈T,¬G.IsBigMaximalClique t→f X t→X.card < (T.filter (f X)).card)→
  J≤G→¬good J→(∀L,L < J→ good L)→m≤r→
  (∀x∈B,8≤q x)→(∀x y,J.Adj x y→∃z,J.Adj x z∧J.Adj y z)→B.Nonempty→
  (∀v,p v=0 ∨ 5≤p v)→
  (n=73→b=13→B.card≤51∧m≤205∧6*B.card≤10*(B.filter fun x => q x=8).card)→
  (∀(D:Finset V)(c:ℕ),B⊆D→c≤8→(∀x∈D,c≤p x)→
    (4*n+c*b+(84-8*c))*B.card+4*(∑ x∈B,(q x-8))+8*(B.filter fun x=>9≤q x).card+
      6*(∑ x∈B,(b-(univ.filter (G.Adj x)).card))+6*(r-m) ≤
      (2*b*b+4*b)*B.card+c*(∑ x∈B,(Dᶜ.filter (G.Adj x)).card))→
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
  G.cliqueTransversalNumber≤n - Erdos151.H n

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos151_erdos_151_R3_H2_R1_H2_R1_H2_R1_H2_R1.H4 := by
  intro extract rect excludeGrid last n G J V b T E A f q B p good m r hn hb jump deg crit
    rigid hall extra strict sub bad least rank low act non link small cost
  by_contra! fail
  obtain ⟨M,trap,maximal,edges,each⟩ := extract n G crit fail
  apply fail.not_ge
  apply last n G J hn hb jump deg crit rigid hall extra strict sub bad least rank low act
    non link small cost M trap maximal edges
  intro t ht
  obtain ⟨S,sz,ts,only⟩ := each t ht
  refine ⟨S,sz,ts,only,?_⟩
  intro X Y hx hy xt ys a cells
  obtain ⟨F,tf,cross⟩ := rect n _ G M trap maximal t ht S sz ts only 4 4 X Y hx hy xt ys a cells
  exact excludeGrid n F tf a cross

end OMA.R_Erdos151_erdos_151_R3_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1
