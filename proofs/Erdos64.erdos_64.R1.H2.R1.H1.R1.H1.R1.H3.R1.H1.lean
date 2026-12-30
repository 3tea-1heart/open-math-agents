import OMAReductions.R_Erdos64_erdos_64_R1_H2_R1_H1_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @jmillertasirio
/-!
In a cubic graph without triangles or squares, the two neighbours
on either side of an edge give four distinct vertices. Grow a second
layer on one side and take one more vertex on the other. The only
possible collision would put the original edge on a pentagon.
-/

private theorem branches {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (deg : ∀ v, G.degree v = 3) {a b : V} (e : G.Adj a b) :
    ∃ x y, G.Adj a x ∧ G.Adj a y ∧ x ≠ b ∧ y ≠ b ∧ x ≠ y := by
  classical
  have h : ((G.neighborFinset a).erase b).card = 2 := by
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset _ _).mpr e),
      G.card_neighborFinset_eq_degree, deg]
  obtain ⟨x,y,ne,he⟩ := Finset.card_eq_two.mp h
  have hx := Finset.mem_erase.mp (show x ∈ (G.neighborFinset a).erase b by rw [he]; simp)
  have hy := Finset.mem_erase.mp (show y ∈ (G.neighborFinset a).erase b by rw [he]; simp)
  exact ⟨x,y,(G.mem_neighborFinset _ _).mp hx.2,(G.mem_neighborFinset _ _).mp hy.2,hx.1,hy.1,ne⟩

set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_Erdos64_erdos_64_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro V G _ _ small _ deg _ tri square _ bad
  classical
  obtain ⟨a,b,ab,h⟩ := bad
  obtain ⟨c,d,ac,ad,cb,db,cd⟩ := branches G deg ab
  obtain ⟨e,f,be,bf,ea,fa,ef⟩ := branches G deg ab.symm
  obtain ⟨i,j,ci,cj,ia,ja,ij⟩ := branches G deg ac.symm
  obtain ⟨k,l,dk,dl,ka,la,kl⟩ := branches G deg ad.symm
  obtain ⟨m,_,em,_,mb,_,_⟩ := branches G deg be.symm
  have miss (u v : V) (hu : G.Adj a u) (hv : G.Adj u v) : m ≠ v := by
    rintro rfl
    exact h ⟨e,m,u,be,em,hv.symm,hu.symm⟩
  have mi := miss c i ac ci
  have mj := miss c j ac cj
  have mk := miss d k ad dk
  have ml := miss d l ad dl
  have nd : [a,b,c,d,e,f,i,j,k,l,m].Nodup := by
    have irr (v : V) : ¬ G.Adj v v := G.loopless.irrefl v
    simp
    grind (splits := 84) (instances := 5000) [SimpleGraph.adj_comm]
  have size := Finset.card_le_univ [a,b,c,d,e,f,i,j,k,l,m].toFinset
  rw [List.toFinset_card_of_nodup nd] at size
  simp at size
  omega
