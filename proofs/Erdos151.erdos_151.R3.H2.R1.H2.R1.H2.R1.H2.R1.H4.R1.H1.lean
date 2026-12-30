import OMAReductions.R_Erdos151_erdos_151_R3_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1
import Mathlib
-- Credit: @ThatServerGuy

/-! An irredundant family of maximal cliques trapping all sets larger than
the largest free set. In an edge-critical graph all edges are covered. -/

open Finset SimpleGraph
open scoped Classical

set_option maxHeartbeats 650000 in
theorem OMA.solution : OMA.R_Erdos151_erdos_151_R3_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H1 := by
  intro n G crit bad
  have full (L : SimpleGraph (Fin n)) : L.IsCliqueTransversal univ := by
    intro t ht
    obtain ⟨x,_,hx,_,_⟩ := one_lt_card_iff.mp ht.2
    exact ⟨x,hx,mem_univ _⟩
  have ub : G.cliqueTransversalNumber ≤ n := by
    apply csInf_le'
    exact ⟨univ,full G,by simp⟩
  let traps := fun M : Finset (Finset (Fin n)) =>
    ∀ s : Finset (Fin n), s.card = n - G.cliqueTransversalNumber + 1 → ∃ t ∈ M, t ⊆ s
  let U := univ.filter G.IsBigMaximalClique
  have all : traps U := by
    intro s eq
    by_contra! none
    have hit : G.IsCliqueTransversal sᶜ := by
      intro t ht
      by_contra! no
      have sub : t ⊆ s := by
        intro v hv
        simpa only [mem_compl,not_not] using no v hv
      exact none t (mem_filter.mpr ⟨mem_univ _,ht⟩) sub
    have small : G.cliqueTransversalNumber ≤ sᶜ.card :=
      csInf_le' ⟨sᶜ,hit,rfl⟩
    rw [card_compl,Fintype.card_fin] at small
    omega
  let C := U.powerset.filter traps
  obtain ⟨M,hM,lo⟩ := C.exists_min_image Finset.card
    ⟨U,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,all⟩⟩
  obtain ⟨sub,trap⟩ := mem_filter.mp hM
  have sub' := mem_powerset.mp sub
  have each (t) (ht : t ∈ M) : G.IsBigMaximalClique t := (mem_filter.mp (sub' ht)).2
  refine ⟨M,trap,each,?_,?_⟩
  · intro x y xy
    let J : SimpleGraph (Fin n) := {
      Adj := fun x y => x ≠ y ∧ ∃ t ∈ M, x ∈ t ∧ y ∈ t
      symm := by
        constructor
        rintro _ _ ⟨xy,t,ht,xt,yt⟩
        exact ⟨xy.symm,t,ht,yt,xt⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
    have sub : J ≤ G := by
      rintro _ _ ⟨uv,t,ht,ut,vt⟩
      exact (each t ht).1.1 ut vt uv
    have keep (t) (ht : t ∈ M) : J.IsBigMaximalClique t := by
      have big := each t ht
      exact ⟨⟨fun _ hx _ hy h => ⟨h,t,ht,hx,hy⟩,
        fun _ hc => big.1.2 (IsClique.mono sub hc)⟩,big.2⟩
    by_contra absent
    have lt : J < G := ⟨sub,fun ge => absent (ge x y xy).2⟩
    have shrink (L : SimpleGraph (Fin n)) (r : L < G) :
        L.cliqueTransversalNumber < G.cliqueTransversalNumber :=
      crit L (card_lt_card (edgeFinset_ssubset_edgeFinset.mpr r))
    have small := shrink J lt
    obtain ⟨X,hX,eq⟩ := Nat.sInf_mem (s := {k | ∃ X, J.IsCliqueTransversal X ∧ X.card = k})
      ⟨_,univ,full J,rfl⟩
    change X.card = J.cliqueTransversalNumber at eq
    have large : n - G.cliqueTransversalNumber + 1 ≤ Xᶜ.card := by
      rw [card_compl,Fintype.card_fin]
      omega
    obtain ⟨r,inc,sz⟩ := exists_subset_card_eq large
    obtain ⟨q,hq,qr⟩ := trap r sz
    obtain ⟨v,vq,vX⟩ := hX q (keep q hq)
    exact mem_compl.mp (inc (qr vq)) vX
  intro t ht
  have fail : ¬ traps (M.erase t) := by
    intro h
    have p : M.erase t ∈ C :=
      mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans sub'),h⟩
    exact (card_erase_lt_of_mem ht).not_ge (lo _ p)
  unfold traps at fail
  push Not at fail
  obtain ⟨s,eq,none⟩ := fail
  have unique (q) (hq : q ∈ M) (inc : q ⊆ s) : q = t := by
    by_contra h
    exact none q (mem_erase.mpr ⟨h,hq⟩) inc
  obtain ⟨z,hz,zs⟩ := trap s eq
  have ts : t ⊆ s := unique z hz zs ▸ zs
  exact ⟨s,eq,ts,unique⟩
