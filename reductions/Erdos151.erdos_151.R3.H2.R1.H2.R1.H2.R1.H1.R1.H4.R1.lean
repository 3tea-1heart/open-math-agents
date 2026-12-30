import OMAReductions.R_Erdos151_erdos_151_R3_H2_R1_H2_R1_H2_R1_H1_R1

-- Reduction Erdos151.erdos_151.R3.H2.R1.H2.R1.H2.R1.H1.R1.H4.R1 of step Erdos151.erdos_151.R3.H2.R1.H2.R1.H2.R1.H1.R1.H4
-- Credit: @ThatServerGuy

/-!
Transfer the colouring obstruction to maximum free sets.
For every selected triangle, one can remove edges to raise the
maximum free size by exactly one. Every largest set now contains
that triangle. Switching at any vertex forces additional sets
outside it simultaneously avoiding prescribed neighbours.
-/
namespace OMA.R_Erdos151_erdos_151_R3_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1
open Finset SimpleGraph
open scoped Classical

def H1 : Prop := ∀ (n : ℕ) (U T : Finset (Finset (Fin n))),
  let E := fun t : Finset (Fin n) => t.sym2.filter fun e => ¬ e.IsDiag
  let hit := fun (P : Finset (Sym2 (Fin n))) (t : Finset (Fin n)) => ∃ e ∈ P, e ∈ E t
  let V := U.biUnion E
  let W := T.biUnion E
  T ⊆ U → V.card = U.card → W.card = T.card →
  (∀ X ⊆ V, X.card ≤ (U.filter (hit X)).card) →
  ∀ a ∈ T, ∀ P ⊆ W, E a ⊆ P →
    (∀ t ∈ T.erase a, hit P t ∧ hit (W \ P) t) →
    (∀ e ∈ E a, ∃ t ∈ T.erase a, E t ∩ P = {e}) →
    ∃ A ⊆ V, ∃ B ⊆ V, Disjoint A B ∧ A ∩ W = P ∧ B ∩ W = W \ P ∧
      E a ⊆ A ∧ (∀ t ∈ U.erase a, hit A t ↔ hit B t) ∧
      (∀ e ∈ E a, ∃ t ∈ T.erase a, E t ∩ A = {e} ∧ E t \ {e} ⊆ B) ∧
      let D := (U \ T).filter fun t => ¬ hit A t
      D.biUnion E = V \ (A ∪ B) ∧ (D.biUnion E).card = D.card

def H2 : Prop := ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (a : Finset (Fin n))
    (_ha : a ∈ G.cliqueFinset 3)
    (_allMax : ∀ t ∈ G.cliqueFinset 3, G.IsBigMaximalClique t)
    (_critical : ∀ J : SimpleGraph (Fin n), J.edgeFinset.card < G.edgeFinset.card →
      J.cliqueTransversalNumber < G.cliqueTransversalNumber),
    let E := fun t : Finset (Fin n) => t.sym2.filter fun e => ¬ e.IsDiag
    let hit := fun (P : Finset (Sym2 (Fin n))) (t : Finset (Fin n)) => ∃ e ∈ P, e ∈ E t
    let U := G.cliqueFinset 3
    let V := U.biUnion E
    let free := fun (H : SimpleGraph (Fin n)) (S : Finset (Fin n)) =>
      ∀ t, H.IsBigMaximalClique t → ¬ t ⊆ S
    ∀ A ⊆ V, ∀ B ⊆ V, Disjoint A B → E a ⊆ A →
      (∀ t ∈ U.erase a, hit A t ↔ hit B t) →
      ∃ F : SimpleGraph (Fin n), F ≤ G ∧ F.edgeFinset = G.edgeFinset \ A ∧
        (∀ x y, F.Adj x y ↔ G.Adj x y ∧ s(x,y) ∉ A) ∧
        (∀ x y, s(x,y) ∈ B → F.Adj x y ∧ (¬ ∃ z, F.Adj x z ∧ F.Adj y z) ∧
          F.IsBigMaximalClique {x,y}) ∧
        (∀ t, G.IsBigMaximalClique t → t ≠ a → ∃ q ⊆ t, F.IsBigMaximalClique q) ∧
        n - F.cliqueTransversalNumber = n - G.cliqueTransversalNumber + 1 ∧
        (∀ S, free F S → S.card = n - F.cliqueTransversalNumber → a ⊆ S) ∧
        (∃ S, free F S ∧ S.card = n - F.cliqueTransversalNumber) ∧
        (∀ S, free F S → ∀ x ∈ a, free G (S.erase x))

def H3 : Prop := ∀ (n : ℕ) (G F : SimpleGraph (Fin n)) (a : Finset (Fin n))
    (_ha : a ∈ G.cliqueFinset 3) (_fg : F ≤ G)
    (_ind : F.IsIndepSet (a : Set (Fin n)))
    (_critical : ∀ J : SimpleGraph (Fin n), J.edgeFinset.card < G.edgeFinset.card →
      J.cliqueTransversalNumber < G.cliqueTransversalNumber),
    let free := fun (H : SimpleGraph (Fin n)) (S : Finset (Fin n)) =>
      ∀ t, H.IsBigMaximalClique t → ¬ t ⊆ S
    let b := n - G.cliqueTransversalNumber
    (∀ S, free F S → S.card = b + 1 → a ⊆ S) →
    ∀ x ∈ a, ∀ Y : Finset (Fin n), a.erase x ⊆ Y → (∀ y ∈ Y, G.Adj x y) →
      F.IsIndepSet (Y : Set (Fin n)) →
      ∃ I : Finset (Fin n), I.card = b ∧ Disjoint I a ∧ Disjoint I Y ∧ free F I ∧
        (∀ u ∈ a, ¬ free F (insert u I)) ∧
        ∃ z ∈ I, F.Adj x z ∧ ∃ y ∈ Y, F.Adj z y

def H4 : Prop := ∀(n:ℕ) (G:SimpleGraph (Fin n)),35≤n→12≤Erdos151.H n→
  Erdos151.H n=Erdos151.H (n - 1) + 1→
  (∀v,(univ.filter (G.Adj v)).card < Erdos151.H n)→
  (∀J:SimpleGraph (Fin n),J.edgeFinset.card < G.edgeFinset.card→
  J.cliqueTransversalNumber < G.cliqueTransversalNumber)→
  let E:=fun t:Finset (Fin n) => t.sym2.filter fun e => ¬ e.IsDiag
  let hit:=fun (P:Finset (Sym2 (Fin n))) (t:Finset (Fin n)) => ∃e∈P,e∈E t
  let U:=G.cliqueFinset 3
  let V:=U.biUnion E
  V.card=U.card→(∀t∈U,G.IsBigMaximalClique t)→
  (∀P⊆V,∀N⊆V,Disjoint P N→N.Nonempty→
  (∀t∈U,hit P t↔hit N t)→False)→
  (∀X⊆V,X.card≤(U.filter (hit X)).card)→
  ∀T⊆U,
  let W:=T.biUnion E
  T.Nonempty→W.card=T.card→
  (∀A ⊂ T,A.Nonempty→A.card < (A.biUnion E).card)→
  (∀t∈U,E t⊆W→t∈T)→
  (∀a∈T,∀e∈W,∃f:Finset (Fin n)→Sym2 (Fin n),
    Set.InjOn f (↑(T.erase a))∧∀t∈T.erase a,f t∈(E t).erase e)→
  (∀P⊆W,∀N⊆W,Disjoint P N→N.Nonempty→
    (∀t∈T,hit P t↔hit N t)→False)→
  let free:=fun (H:SimpleGraph (Fin n)) (S:Finset (Fin n)) =>
    ∀t,H.IsBigMaximalClique t→¬ t⊆S
  let b:=n - G.cliqueTransversalNumber
  (∀a∈T,∃F:SimpleGraph (Fin n),F≤G∧F.IsIndepSet (a:Set (Fin n)) ∧
    (∀t,G.IsBigMaximalClique t→t ≠ a→∃q⊆t,F.IsBigMaximalClique q) ∧
    n - F.cliqueTransversalNumber=b + 1 ∧
    (∀S,free F S→S.card=b+1→a⊆S) ∧
    (∃S,free F S∧S.card=b+1) ∧
    (∀S,free F S→∀x∈a,free G (S.erase x)) ∧
    (∀x∈a,∀Y:Finset (Fin n),a.erase x⊆Y→(∀y∈Y,G.Adj x y)→
      F.IsIndepSet (Y:Set (Fin n))→
      ∃I:Finset (Fin n),I.card=b∧Disjoint I a∧Disjoint I Y ∧
        free F I∧free G I∧(∀u∈a,¬ free F (insert u I)) ∧
        ∃z∈I,F.Adj x z∧∃y∈Y,F.Adj z y) ∧
    ∃A⊆V,∃B⊆V,Disjoint A B∧E a⊆A∧F.edgeFinset=G.edgeFinset \ A ∧
      (∀t∈U.erase a,hit A t↔hit B t) ∧
      (∀e∈E a,∃t∈T.erase a,E t∩A={e}∧E t \ {e}⊆B) ∧
      (∀x y,s(x,y)∈B→F.IsBigMaximalClique {x,y}) ∧
      let D:=(U \ T).filter fun t => ¬ hit A t
      D.biUnion E=V \ (A ∪ B)∧(D.biUnion E).card=D.card)→
  G.cliqueTransversalNumber≤n - Erdos151.H n

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos151_erdos_151_R3_H2_R1_H2_R1_H2_R1_H1_R1.H4 := by
  intro liftAll erasePositive swapStar last n G hn hh jump deg crit E hit U V sq maximal
    rigid hall T sub W non tight strict closed matchings unsplit exceptional
  apply last n G hn hh jump deg crit sq maximal rigid hall T sub non tight strict closed
    matchings unsplit
  intro a ha
  obtain ⟨P,p,ap,mixed,flip⟩ := exceptional a ha
  obtain ⟨A,av,B,bv,dis,_,_,aa,balanced,peers,rest⟩ :=
    liftAll n U T sub sq tight hall a ha P p ap mixed flip
  obtain ⟨F,fg,edges,adj,lone,keep,card,must,⟨S,fs,size⟩,off⟩ :=
    erasePositive n G a (sub ha) maximal crit A av B bv dis aa balanced
  have indep : F.IsIndepSet (a : Set (Fin n)) := by
    intro x hx y hy ne xy
    exact ((adj x y).mp xy).2 (aa (mem_filter.mpr ⟨mk_mem_sym2_iff.mpr ⟨hx,hy⟩,
      fun bad => ne (Sym2.mk_isDiag_iff.mp bad)⟩))
  have force (I : Finset (Fin n)) (ok : ∀ t, F.IsBigMaximalClique t → ¬t ⊆ I)
      (ci : I.card = n - G.cliqueTransversalNumber + 1) : a ⊆ I :=
    must I ok (ci.trans card.symm)
  refine ⟨F,fg,indep,keep,card,force,⟨S,fs,size.trans card⟩,off,?_,
    A,av,B,bv,dis,aa,edges,balanced,peers,fun x y h => (lone _ _ h).2.2,rest⟩
  intro x hx Y bound nbrs iy
  obtain ⟨I,ci,ia,gap,fi,block,contact⟩ :=
    swapStar n G F a (sub ha) fg indep crit force x hx Y bound nbrs iy
  have out : x ∉ I := fun xi => disjoint_left.mp ia xi hx
  have gi := off I fi x hx
  rw [erase_eq_of_notMem out] at gi
  exact ⟨I,ci,ia,gap,fi,gi,block,contact⟩

end OMA.R_Erdos151_erdos_151_R3_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1
