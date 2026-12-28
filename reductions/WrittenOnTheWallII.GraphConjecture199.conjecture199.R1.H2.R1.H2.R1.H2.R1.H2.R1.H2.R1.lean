import OMAReductions.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- The induced tree witness adapts the root R2 reduction by @erubboli.

namespace OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open SimpleGraph Finset

def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x y : V),
    Fintype.card V ≤ G.degree x + G.degree y + 1 →
    (∃ a b : V, ∃ p : (G ⊔ edge x y).Walk a b, p.IsHamiltonian) →
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian

-- At each missing edge the open step gets either a local obstruction or a spanning
-- path after just that edge is inserted. The path option requires a low degree sum.
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj],
    G.Connected → Gᶜ.Connected → 3 ≤ G.vertexConnectivity →
    G.vertexConnectivity + 2 ≤ G.indepNum →
    G.largestInducedTreeSize - 2 ≤ G.vertexConnectivity →
    (∀ U : Finset V, U.Nonempty →
      Nat.card (G.induce ((U : Set V)ᶜ)).ConnectedComponent ≤ U.card) →
    ¬ G.CliqueFree 3 → 2 * G.indepNum ≤ Fintype.card V →
    (∀ x y, x ≠ y → ¬ G.Adj x y →
      let J := G ⊔ edge x y
      ¬ Jᶜ.Connected ∨ J.indepNum < J.vertexConnectivity + 2 ∨
        (∃ S : Finset V, x ∈ S ∧ y ∈ S ∧ (∀ z ∈ S, z ∉ G.commonNeighbors x y) ∧
          J.vertexConnectivity + 3 ≤ S.card ∧ (J.induce (S : Set V)).IsTree) ∨
        (G.degree x + G.degree y + 1 < Fintype.card V ∧
          ∃ a b : V, ∃ p : J.Walk a b, p.IsHamiltonian)) →
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian

section
variable {V : Type} [Fintype V] [DecidableEq V]

private lemma conn_mono [Nontrivial V] (G H : SimpleGraph V) (h : G ≤ H) : G.vertexConnectivity ≤ H.vertexConnectivity := by
  let cuts (K : SimpleGraph V) := {n | ∃ S : Finset V, S.card = n ∧
    (¬ (K.induce ((S : Set V)ᶜ)).Connected ∨ S.card = Fintype.card V - 1)}
  have ne : (cuts H).Nonempty := by
    obtain ⟨v⟩ := (inferInstance : Nonempty V)
    exact ⟨_, univ.erase v, rfl, .inr (by rw [card_erase_of_mem (mem_univ v), card_univ])⟩
  unfold vertexConnectivity
  rw [if_neg (not_le.mpr Fintype.one_lt_card), if_neg (not_le.mpr Fintype.one_lt_card)]
  change sInf (cuts G) ≤ sInf (cuts H)
  apply Nat.sInf_le
  obtain ⟨S,hs,hc⟩ := Nat.sInf_mem ne
  refine ⟨S,hs,hc.imp_left ?_⟩
  intro fail ok
  exact fail (ok.mono (fun _ _ adj => h adj))

private lemma tree_triangle {W : Type} (H : SimpleGraph W) (tree : H.IsTree) (a b c : W)
    (ab : H.Adj a b) (ac : H.Adj a c) (bc : H.Adj b c) : False := by
  classical
  apply tree.isAcyclic.cliqueFree (le_refl 3) {a,b,c}
  refine ⟨?_, by simp [ab.ne,ac.ne,bc.ne]⟩
  intro x hx y hy ne
  simp only [mem_coe, mem_insert, mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    first | contradiction | assumption | exact ab.symm | exact ac.symm | exact bc.symm

private lemma obstruction_tree [Nontrivial V] (G : SimpleGraph V) (x y : V) (ne : x ≠ y)
    (small : G.largestInducedTreeSize - 2 ≤ G.vertexConnectivity)
    (fail : ¬ (G ⊔ edge x y).largestInducedTreeSize - 2 ≤ (G ⊔ edge x y).vertexConnectivity) :
    ∃ S : Finset V, x ∈ S ∧ y ∈ S ∧ (∀ z ∈ S, z ∉ G.commonNeighbors x y) ∧
      (G ⊔ edge x y).vertexConnectivity + 3 ≤ S.card ∧
      ((G ⊔ edge x y).induce (S : Set V)).IsTree := by
  let H := G ⊔ edge x y
  have growth : ∃ S : Finset V, H.vertexConnectivity + 3 ≤ S.card ∧
      (H.induce (S : Set V)).IsTree := by
    by_contra! bad
    have bound : H.largestInducedTreeSize ≤ H.vertexConnectivity + 2 := by
      apply csSup_le'
      rintro n ⟨S,rfl,tree⟩
      by_contra! hi
      exact bad S (by omega) tree
    change ¬ H.largestInducedTreeSize - 2 ≤ H.vertexConnectivity at fail
    omega
  obtain ⟨S,big,tree⟩ := growth
  have le : G ≤ H := le_sup_left
  have both : x ∈ S ∧ y ∈ S := by
    by_contra misses
    have eq : H.induce (S : Set V) = G.induce (S : Set V) := by
      ext a b
      simp only [induce_adj, H, sup_adj, edge_adj]
      refine or_iff_left ?_
      rintro ⟨(⟨h,k⟩ | ⟨h,k⟩), -⟩
      · exact misses ⟨h ▸ a.prop,k ▸ b.prop⟩
      · exact misses ⟨k ▸ b.prop,h ▸ a.prop⟩
    rw [eq] at tree
    have low := card_le_largestInducedTreeSize tree
    have high := conn_mono G H le
    omega
  refine ⟨S,both.1,both.2,?_,big,tree⟩
  intro z hz hcommon
  obtain ⟨xz,yz⟩ := G.mem_commonNeighbors.mp hcommon
  have xy : H.Adj x y := (sup_adj _ _ _ _).mpr (.inr ((edge_adj _ _ _ _).mpr ⟨.inl ⟨rfl,rfl⟩,ne⟩))
  exact tree_triangle _ tree ⟨x,both.1⟩ ⟨y,both.2⟩ ⟨z,hz⟩ xy (le xz) (le yz)

omit [DecidableEq V] in
private theorem indepNum_anti {G J : SimpleGraph V} (h : G ≤ J) :
    J.indepNum ≤ G.indepNum := by
  obtain ⟨I, hI⟩ := J.exists_isNIndepSet_indepNum
  rw [← hI.card_eq]
  apply IsIndepSet.card_le_indepNum
  intro a ha b hb hab hadj
  exact hI.isIndepSet ha hb hab (h hadj)

omit [Fintype V] [DecidableEq V] in
private theorem edge_adj_sup (G : SimpleGraph V) {x y : V} (hne : x ≠ y) :
    (G ⊔ edge x y).Adj x y :=
  (sup_adj _ _ _ _).mpr (.inr ((edge_adj _ _ _ _).mpr ⟨.inl ⟨rfl, rfl⟩, hne⟩))

theorem main : H1 → H2 → OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  classical
  intro ore core V _ _ G hG hGc hk hi ht hT htri hn
  let : Nontrivial V := by
    rcases subsingleton_or_nontrivial V with hs | hn
    · let := hs
      simp at hk
    · exact hn
  by_contra hGbad
  let traceable (J : SimpleGraph V) := ∃ a b : V, ∃ p : J.Walk a b, p.IsHamiltonian
  let eligible (J : SimpleGraph V) :=
    J.Connected ∧ Jᶜ.Connected ∧ 3 ≤ J.vertexConnectivity ∧
    J.vertexConnectivity + 2 ≤ J.indepNum ∧
    J.largestInducedTreeSize - 2 ≤ J.vertexConnectivity ∧
    (∀ U : Finset V, U.Nonempty →
      Nat.card (J.induce ((U : Set V)ᶜ)).ConnectedComponent ≤ U.card) ∧
    ¬ J.CliqueFree 3 ∧ 2 * J.indepNum ≤ Fintype.card V
  let bad := {J : SimpleGraph V | G ≤ J ∧ eligible J ∧ ¬ traceable J}
  have hGmem : G ∈ bad := ⟨le_rfl, ⟨hG, hGc, hk, hi, ht, hT, htri, hn⟩, hGbad⟩
  obtain ⟨H, ⟨hGH, hH, hHbad⟩, hmax⟩ := (Set.toFinite bad).exists_maximal ⟨G, hGmem⟩
  obtain ⟨hcon, hcompl, hkH, hiH, htH, hTH, htriH, hnH⟩ := hH
  apply hHbad
  apply core H hcon hcompl hkH hiH htH hTH htriH hnH
  intro x y hxy hmiss
  let J := H ⊔ edge x y
  have hHJ : H ≤ J := le_sup_left
  by_cases hc : Jᶜ.Connected
  · by_cases ha : J.vertexConnectivity + 2 ≤ J.indepNum
    · by_cases htJ : J.largestInducedTreeSize - 2 ≤ J.vertexConnectivity
      · have hJpath : traceable J := by
          by_contra hbad
          have hJcore : eligible J :=
            ⟨hcon.mono hHJ, hc, hkH.trans (conn_mono H J hHJ), ha, htJ,
              fun U hU => (ConnectedComponent.card_le_card_of_le
                (show H.induce ((U : Set V)ᶜ) ≤ J.induce ((U : Set V)ᶜ) from
                  fun _ _ h => hHJ h)).trans (hTH U hU),
              fun h => htriH (CliqueFree.anti hHJ h),
              (Nat.mul_le_mul_left 2 (indepNum_anti hHJ)).trans hnH⟩
          have hJmem : J ∈ bad := ⟨hGH.trans hHJ, hJcore, hbad⟩
          exact hmiss (hmax hJmem hHJ (edge_adj_sup H hxy))
        exact Or.inr (Or.inr (Or.inr ⟨by
          by_contra! hlarge
          exact hHbad (ore H x y hlarge hJpath), hJpath⟩))
      · exact Or.inr (Or.inr (Or.inl (obstruction_tree H x y hxy htH htJ)))
    · exact Or.inr (Or.inl (Nat.lt_of_not_ge ha))
  · exact Or.inl hc

end
end OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
