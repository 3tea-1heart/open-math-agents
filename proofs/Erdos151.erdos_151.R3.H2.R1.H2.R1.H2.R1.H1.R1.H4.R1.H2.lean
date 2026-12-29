import OMAReductions.R_Erdos151_erdos_151_R3_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1
import Mathlib
-- Credit: @ThatServerGuy

/-!
# Deleting a signed set of edges with one exception

For an edge-minimal graph at a given clique transversal number,
delete one sign class of a triangle signing, balanced off one
maximal triangle. All other maximal cliques of size at least two
still contain a maximal clique of size at least two. Hence the
maximum free size increases by exactly one, and every new optimum
must contain the exceptional triangle.

The signs in the auxiliary lemmas below follow the convention of
the credited source, where N is deleted and P survives. In the
public results A is deleted and B survives.
-/

-- Signings and edge minimization by @ThatServerGuy.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/380985
namespace SquareCrit151
open Finset SimpleGraph
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {P N : Finset (Sym2 (Fin n))}

private lemma on_pair {t : Finset (Fin n)} {x y : Fin n} :
    (s(x,y) ∈ t.sym2 ∧ ¬(s(x,y)).IsDiag) ↔ x ∈ t ∧ y ∈ t ∧ x ≠ y := by
  simp only [mk_mem_sym2_iff, Sym2.mk_isDiag_iff, and_assoc, ne_eq]

private lemma hit_pair {t : Finset (Fin n)} (h : (∃ e ∈ P, (e ∈ t.sym2 ∧ ¬(e).IsDiag))) :
    ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ s(x,y) ∈ P := by
  obtain ⟨e,he,hon⟩ := h
  induction e using Sym2.inductionOn with
  | _ x y =>
    obtain ⟨hx,hy,hne⟩ := on_pair.mp hon
    exact ⟨x,hx,y,hy,hne,he⟩

private lemma active_adj {x y : Fin n} (h : (∃ q ∈ G.cliqueFinset 3, (s(x,y) ∈ q.sym2 ∧ ¬(s(x,y)).IsDiag))) : G.Adj x y := by
  obtain ⟨t,ht,hon⟩ := h
  obtain ⟨hx,hy,hne⟩ := on_pair.mp hon
  exact ((G.isNClique_iff.mp (mem_cliqueFinset_iff.mp ht)).1) hx hy hne

private lemma subtriangle {t : Finset (Fin n)} {x y : Fin n}
    (hc : G.IsClique (t : Set (Fin n))) (hc3 : 3 ≤ t.card)
    (hs : ({x,y} : Finset (Fin n)) ⊆ t) (hne : x ≠ y) :
    ∃ q ∈ G.cliqueFinset 3, q ⊆ t ∧ (s(x,y) ∈ q.sym2 ∧ ¬(s(x,y)).IsDiag) := by
  obtain ⟨q,hp,hq,h3⟩ :=
    exists_subsuperset_card_eq hs (show ({x,y} : Finset (Fin n)).card ≤ 3 by
      rw [card_pair hne]; decide) hc3
  refine ⟨q, mem_cliqueFinset_iff.mpr (G.isNClique_iff.mpr ⟨?_,h3⟩), hq,
    on_pair.mpr ⟨hp (by simp),hp (by simp),hne⟩⟩
  exact fun _ hx _ hy hne' => hc (hq hx) (hq hy) hne'

private lemma untouched {t : Finset (Fin n)}
    (h : (G.deleteEdges N).IsClique (t : Set (Fin n))) : ¬ (∃ e ∈ N, (e ∈ t.sym2 ∧ ¬(e).IsDiag)) := by
  intro hh
  obtain ⟨x,hx,y,hy,hne,hxy⟩ := hit_pair hh
  exact (deleteEdges_adj.mp (h hx hy hne)).2 hxy

private lemma positive_maximal (hd : Disjoint P N)
    (hp : ∀ e ∈ P, (∃ q ∈ G.cliqueFinset 3, (e ∈ q.sym2 ∧ ¬(e).IsDiag)))
    (hb : ∀ t ∈ G.cliqueFinset 3, (∃ e ∈ P, (e ∈ t.sym2 ∧ ¬(e).IsDiag)) → (∃ e ∈ N, (e ∈ t.sym2 ∧ ¬(e).IsDiag)))
    {x y : Fin n} (hxy : s(x,y) ∈ P) (hne : x ≠ y) :
    (G.deleteEdges N).IsBigMaximalClique {x,y} := by
  refine ⟨⟨?_, ?_⟩, (card_pair hne).ge⟩
  · change (G.deleteEdges N).IsClique (({x,y} : Finset (Fin n)) : Set (Fin n))
    rw [coe_insert, coe_singleton, isClique_pair]
    exact fun _ => deleteEdges_adj.mpr ⟨active_adj (hp _ hxy),disjoint_left.mp hd hxy⟩
  intro t hc hs
  by_cases h3 : 3 ≤ t.card
  · obtain ⟨q,hq,hqt,hon⟩ := subtriangle (IsClique.mono (deleteEdges_le _) hc) h3 hs hne
    obtain ⟨a,ha,b,hb',hne',hedge⟩ := hit_pair (hb q hq ⟨_,hxy,hon⟩)
    exact (untouched hc ⟨_,hedge,on_pair.mpr ⟨hqt ha,hqt hb',hne'⟩⟩).elim
  · exact (eq_of_subset_of_card_le hs (by rw [card_pair hne]; omega)).ge

private lemma negative_triangle {t : Finset (Fin n)} (ht : G.IsBigMaximalClique t)
    (hn : ∀ e ∈ N, (∃ q ∈ G.cliqueFinset 3, (e ∈ q.sym2 ∧ ¬(e).IsDiag))) (hit : (∃ e ∈ N, (e ∈ t.sym2 ∧ ¬(e).IsDiag))) :
    ∃ q ∈ G.cliqueFinset 3, q ⊆ t ∧ (∃ e ∈ N, (e ∈ q.sym2 ∧ ¬(e).IsDiag)) := by
  obtain ⟨x,hx,y,hy,hne,hxy⟩ := hit_pair hit
  have hs : ({x,y} : Finset (Fin n)) ⊆ t :=
    insert_subset_iff.mpr ⟨hx, singleton_subset_iff.mpr hy⟩
  have h3 : 3 ≤ t.card := by
    by_contra ho
    have eq := eq_of_subset_of_card_le hs (by rw [card_pair hne]; omega)
    obtain ⟨u,hu,hon⟩ := hn _ hxy
    obtain ⟨hx',hy',_⟩ := on_pair.mp hon
    obtain ⟨huc,h3⟩ := G.isNClique_iff.mp (mem_cliqueFinset_iff.mp hu)
    have hu' : t ⊆ u := eq ▸ insert_subset_iff.mpr ⟨hx', singleton_subset_iff.mpr hy'⟩
    have := card_le_card (ht.1.2 huc hu')
    omega
  obtain ⟨q,hq,hqt,hon⟩ := subtriangle ht.1.1 h3 hs hne
  exact ⟨q,hq,hqt,_,hxy,hon⟩


private lemma freeBounds (G : SimpleGraph (Fin n)) :
    G.cliqueTransversalNumber ≤ n ∧
    (∀ S : Finset (Fin n), (∀ t, G.IsBigMaximalClique t → ¬ t ⊆ S) →
      S.card ≤ n - G.cliqueTransversalNumber) ∧
    (∃ S : Finset (Fin n), (∀ t, G.IsBigMaximalClique t → ¬ t ⊆ S) ∧
      S.card = n - G.cliqueTransversalNumber) := by
  have all : G.IsCliqueTransversal univ := by
    intro t ht
    obtain ⟨x,_,hx,_,_⟩ := one_lt_card_iff.mp ht.2
    exact ⟨x,hx,mem_univ _⟩
  obtain ⟨X,hX,size⟩ := Nat.sInf_mem (s := {k | ∃ X, G.IsCliqueTransversal X ∧ X.card = k})
    ⟨_,univ,all,rfl⟩
  change X.card = G.cliqueTransversalNumber at size
  refine ⟨?_,?_,Xᶜ,?_,?_⟩
  · rw [← size]
    simpa only [Fintype.card_fin] using card_le_univ X
  · intro S free
    have hs : G.IsCliqueTransversal Sᶜ := by
      intro t ht
      by_contra no
      apply free t ht
      intro x hx
      exact by_contra fun nx => no ⟨x,hx,mem_compl.mpr nx⟩
    have cap : G.cliqueTransversalNumber ≤ Sᶜ.card := csInf_le' ⟨Sᶜ,hs,rfl⟩
    have small := card_le_univ S
    rw [card_compl,Fintype.card_fin] at cap
    rw [Fintype.card_fin] at small
    omega
  · intro t ht sub
    obtain ⟨x,hx,hx'⟩ := hX t ht
    exact mem_compl.mp (sub hx) hx'
  rw [card_compl,size,Fintype.card_fin]

/-- If only one demand can be lost, edge criticality forces a unit
increase. Erasing any vertex of that demand restores a free set. -/
private lemma oneException (G F : SimpleGraph (Fin n)) (a : Finset (Fin n))
    (ne : a.Nonempty)
    (strict : F.cliqueTransversalNumber < G.cliqueTransversalNumber)
    (keep : ∀ t, G.IsBigMaximalClique t → t ≠ a → ∃ q ⊆ t, F.IsBigMaximalClique q) :
    let free := fun (H : SimpleGraph (Fin n)) (S : Finset (Fin n)) =>
      ∀ t, H.IsBigMaximalClique t → ¬ t ⊆ S
    n - F.cliqueTransversalNumber = n - G.cliqueTransversalNumber + 1 ∧
    (∀ S, free F S → S.card = n - F.cliqueTransversalNumber → a ⊆ S) ∧
    (∃ S, free F S ∧ S.card = n - F.cliqueTransversalNumber) ∧
    (∀ S, free F S → ∀ x ∈ a, free G (S.erase x)) := by
  intro free
  obtain ⟨bound,cap,_⟩ := freeBounds G
  obtain ⟨_,_,S,fs,size⟩ := freeBounds F
  have force (T) (ht : free F T) (t) (big : G.IsBigMaximalClique t) (sub : t ⊆ T) :
      t = a := by
    by_contra dif
    obtain ⟨q,qt,hq⟩ := keep t big dif
    exact ht q hq (qt.trans sub)
  have all (T) (ht : free F T) (sz : T.card = n - F.cliqueTransversalNumber) : a ⊆ T := by
    by_contra no
    have gt : free G T := by
      intro t big sub
      exact no (force T ht t big sub ▸ sub)
    have := cap T gt
    omega
  have drop (T) (ht : free F T) (x) (hx : x ∈ a) : free G (T.erase x) := by
    intro t big sub
    have eq := force T ht t big (sub.trans (erase_subset _ _))
    subst t
    exact notMem_erase _ _ (sub hx)
  refine ⟨?_,all,⟨S,fs,size⟩,drop⟩
  obtain ⟨x,hx⟩ := ne
  have small := cap _ (drop S fs x hx)
  rw [card_erase_of_mem (all S fs size hx)] at small
  omega

/-- The exceptional triangle only needs to contain one deleted edge.
All other triangles are balanced. The edge counts of competing graphs
are compared on the original vertex type. -/
theorem deleteCore (n : ℕ) (G : SimpleGraph (Fin n)) (a : Finset (Fin n))
    (bigA : G.IsBigMaximalClique a)
    (critical : ∀ J : SimpleGraph (Fin n), J.edgeFinset.card < G.edgeFinset.card →
      J.cliqueTransversalNumber < G.cliqueTransversalNumber) :
    let E := fun t : Finset (Fin n) => t.sym2.filter fun e => ¬ e.IsDiag
    let hit := fun (P : Finset (Sym2 (Fin n))) (t : Finset (Fin n)) => ∃ e ∈ P, e ∈ E t
    let U := G.cliqueFinset 3
    let V := U.biUnion E
    let free := fun (H : SimpleGraph (Fin n)) (S : Finset (Fin n)) =>
      ∀ t, H.IsBigMaximalClique t → ¬ t ⊆ S
    ∀ A ⊆ V, ∀ B ⊆ V, Disjoint A B → hit A a →
      (∀ t ∈ U.erase a, hit A t ↔ hit B t) →
      ∃ F : SimpleGraph (Fin n), F ≤ G ∧ F.edgeFinset = G.edgeFinset \ A ∧
        (∀ x y, F.Adj x y ↔ G.Adj x y ∧ s(x,y) ∉ A) ∧
        (∀ x y, s(x,y) ∈ B → F.Adj x y ∧ (¬ ∃ z, F.Adj x z ∧ F.Adj y z) ∧
          F.IsBigMaximalClique {x,y}) ∧
        (∀ t, G.IsBigMaximalClique t → t ≠ a → ∃ q ⊆ t, F.IsBigMaximalClique q) ∧
        n - F.cliqueTransversalNumber = n - G.cliqueTransversalNumber + 1 ∧
        (∀ S, free F S → S.card = n - F.cliqueTransversalNumber → a ⊆ S) ∧
        (∃ S, free F S ∧ S.card = n - F.cliqueTransversalNumber) ∧
        (∀ S, free F S → ∀ x ∈ a, free G (S.erase x)) := by
  intro E hit U V free A av B bv dis marked bal
  let F := G.deleteEdges A
  have active (P) (sub : P ⊆ V) (e) (he : e ∈ P) :
      ∃ q ∈ G.cliqueFinset 3, e ∈ q.sym2 ∧ ¬ e.IsDiag := by
    obtain ⟨q,hq,eq⟩ := mem_biUnion.mp (sub he)
    exact ⟨q,hq,mem_filter.mp eq⟩
  have convert (P) (t) : hit P t ↔ (∃ e ∈ P, e ∈ t.sym2 ∧ ¬e.IsDiag) := by
    simp only [hit,E,mem_filter]
  have forward (t) (ht : t ∈ G.cliqueFinset 3)
      (hb : ∃ e ∈ B, e ∈ t.sym2 ∧ ¬e.IsDiag) : ∃ e ∈ A, e ∈ t.sym2 ∧ ¬e.IsDiag := by
    apply (convert _ _).mp
    by_cases eq : t = a
    · exact eq.symm ▸ marked
    exact (bal t (mem_erase.mpr ⟨eq,ht⟩)).mpr ((convert _ _).mpr hb)
  have pair (x y) (hxy : s(x,y) ∈ B) : F.Adj x y ∧ F.IsBigMaximalClique {x,y} := by
    have xy := active_adj (active B bv _ hxy)
    exact ⟨deleteEdges_adj.mpr ⟨xy,disjoint_left.mp dis.symm hxy⟩,
      positive_maximal dis.symm (active B bv) forward hxy xy.ne⟩
  have lone (x y) (hxy : s(x,y) ∈ B) :
      F.Adj x y ∧ (¬ ∃ z, F.Adj x z ∧ F.Adj y z) ∧ F.IsBigMaximalClique {x,y} := by
    obtain ⟨xy,big⟩ := pair x y hxy
    refine ⟨xy,?_,big⟩
    rintro ⟨z,xz,yz⟩
    have tri : F.IsNClique 3 {x,y,z} := is3Clique_iff.mpr ⟨x,y,z,xy,xz,yz,rfl⟩
    have eq := card_le_card (big.1.2 tri.1 (by simp))
    rw [tri.card_eq,card_pair xy.ne] at eq
    omega
  have keep (t) (ht : G.IsBigMaximalClique t) (neq : t ≠ a) :
      ∃ q ⊆ t, F.IsBigMaximalClique q := by
    by_cases cut : hit A t
    · obtain ⟨q,hq,qt,hq'⟩ := negative_triangle ht (active A av) ((convert _ _).mp cut)
      have qa : q ≠ a := by
        intro eq
        subst q
        exact neq (Subset.antisymm (bigA.1.2 ht.1.1 qt) qt)
      have hh := (bal q (mem_erase.mpr ⟨qa,hq⟩)).mp ((convert _ _).mpr hq')
      obtain ⟨x,hx,y,hy,_,xy⟩ := hit_pair ((convert _ _).mp hh)
      exact ⟨{x,y},insert_subset_iff.mpr ⟨qt hx,singleton_subset_iff.mpr (qt hy)⟩,
        (pair x y xy).2⟩
    refine ⟨t,Subset.rfl,⟨⟨?_,fun _ hc => ht.1.2 (IsClique.mono (deleteEdges_le _) hc)⟩,ht.2⟩⟩
    intro x hx y hy ne
    exact deleteEdges_adj.mpr ⟨ht.1.1 hx hy ne,
      fun xy => cut ⟨_,xy,mem_filter.mpr (on_pair.mpr ⟨hx,hy,ne⟩)⟩⟩
  let edgesOf := fun K : SimpleGraph (Fin n) => K.edgeFinset
  have edges : edgesOf F = G.edgeFinset \ A := by
    ext e
    simp [edgesOf,F]
  obtain ⟨x,hx,y,hy,ne,xy⟩ := hit_pair ((convert _ _).mp marked)
  have fewer : (edgesOf F).card < G.edgeFinset.card := by
    rw [edges]
    refine card_lt_card ⟨sdiff_subset,?_⟩
    intro inc
    have mem : s(x,y) ∈ G.edgeFinset := by simpa using bigA.1.1 hx hy ne
    exact (mem_sdiff.mp (inc mem)).2 xy
  exact ⟨F,deleteEdges_le _,edges,fun _ _ => deleteEdges_adj,lone,keep,
    oneException G F a ⟨x,hx⟩ (critical F fewer) keep⟩


/-- For the signing supplied by the tight family's certificate, delete
its positive edges. Every largest free set of the resulting graph
contains the distinguished triangle, and removing any of its three
vertices produces a largest free set of the original graph. -/
theorem squareDelete (n : ℕ) (G : SimpleGraph (Fin n)) (a : Finset (Fin n))
    (ha : a ∈ G.cliqueFinset 3)
    (allMax : ∀ t ∈ G.cliqueFinset 3, G.IsBigMaximalClique t)
    (critical : ∀ J : SimpleGraph (Fin n), J.edgeFinset.card < G.edgeFinset.card →
      J.cliqueTransversalNumber < G.cliqueTransversalNumber) :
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
        (∀ S, free F S → ∀ x ∈ a, free G (S.erase x)) := by
  intro E hit U V free A av B bv dis pos bal
  have big := allMax a ha
  obtain ⟨x,y,hx,hy,ne⟩ := one_lt_card_iff.mp big.2
  have e : s(x,y) ∈ E a := mem_filter.mpr (on_pair.mpr ⟨hx,hy,ne⟩)
  exact deleteCore n G a big critical A av B bv dis ⟨_,pos e,e⟩ bal


end SquareCrit151

theorem OMA.solution : OMA.R_Erdos151_erdos_151_R3_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.H2 := by
  exact SquareCrit151.squareDelete
