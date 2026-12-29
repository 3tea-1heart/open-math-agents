import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! At order 26, use the complement of six independent vertices in the cycle remainder. -/

open Finset
open scoped BigOperators
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2 (two_mul_induce_edgeSet_ncard)

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro V _ G _ u v
  dsimp only
  intro hn ha hb hr htf huv hpair he17 f c fixes sides step
  let N := G.neighborSet
  let A := N u
  let B := N v
  let R := Set.univ \ (A ∪ B)
  change A.ncard=7 at ha
  change B.ncard=7 at hb
  change R.ncard=12 at hr
  let C (i : Fin 7) := R.toFinset.filter (fun x => ∃ hx : x∈R, c ⟨x,hx⟩=i)
  let s (i : Fin 7) := (C i).card
  have hC (i : Fin 7) (x : V) : x∈C i ↔ ∃ hx : x∈R,c ⟨x,hx⟩=i := by
    simp only [C, Finset.mem_filter, Set.mem_toFinset]
    exact ⟨And.right, fun h => ⟨h.choose,h⟩⟩
  have hlabel (x : R) (i : Fin 7) : x.1∈C i ↔ c x=i := by
    rw [hC]
    exact ⟨fun h => h.choose_spec, fun h => ⟨x.2,h⟩⟩
  have hdis (i j : Fin 7) (hij : i≠j) : Disjoint (C i) (C j) := by
    refine Finset.disjoint_left.2 fun x hx hy => ?_
    obtain ⟨hxR,hx'⟩ := (hC _ _).1 hx
    exact hij (hx'.symm.trans ((hlabel ⟨x,hxR⟩ _).1 hy))
  have hR (x : R) : x.1∉A ∧ x.1∉B :=
    ⟨fun h => x.2.2 (Or.inl h),fun h => x.2.2 (Or.inr h)⟩
  have hd : Disjoint A B :=
    Set.disjoint_left.2 fun _ hx hy =>
      (G.isIndepSet_neighborSet_of_triangleFree htf _) hx.symm hy.symm huv.ne huv
  let n := Fintype.card V
  have row (P Q : Set V) (z : V) (x : R)
      (hP : P=N z) (hPQ : Disjoint P Q)
      (hPR : Disjoint P R) (hQR : Disjoint Q R) :
      P.ncard+(N x.1 ∩ Q).ncard+(N x.1 ∩ R).ncard ≤ (n-1)/2 := by
    have hPD : Disjoint P (N x.1 ∩ Q) := hPQ.mono_right Set.inter_subset_right
    have hRD : Disjoint (P ∪ (N x.1 ∩ Q)) (N x.1 ∩ R) :=
      (hPR.union_left (hQR.mono_left Set.inter_subset_right)).mono_right Set.inter_subset_right
    have hsub : (P ∪ (N x.1 ∩ Q)) ∪ (N x.1 ∩ R) ⊆ P ∪ N x.1 := by
      intro y hy
      exact hy.elim (fun hy => hy.elim Or.inl (fun hy => Or.inr hy.1)) (fun hy => Or.inr hy.1)
    have hh := Set.ncard_le_ncard hsub
    rw [Set.ncard_union_eq hRD, Set.ncard_union_eq hPD] at hh
    have hzx : ¬ G.Adj z x.1 := fun h => Set.disjoint_left.1 hPR (hP ▸ h) x.2
    have hp := hpair z x.1 hzx
    change 2*(N z ∪ N x.1).ncard < 26 at hp
    change Fintype.card V = 26 at hn
    rw [← hP] at hp
    omega
  have hAR : Disjoint A R := Set.disjoint_left.2 fun x hx hxr => (hR ⟨x,hxr⟩).1 hx
  have hBR : Disjoint B R := Set.disjoint_left.2 fun x hx hxr => (hR ⟨x,hxr⟩).2 hx
  have crossEdges_eq_sum_ite {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (A B : Finset V) :
      (∑ x ∈ A, #(B.filter (G.Adj x))) = ∑ x ∈ A, ∑ y ∈ B, if G.Adj x y then 1 else 0 := by
    simp only [Finset.card_filter]
  have crossEdges_comm {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (A B : Finset V) : (∑ x ∈ A, #(B.filter (G.Adj x))) = (∑ x ∈ B, #(A.filter (G.Adj x))) := by
    rw [crossEdges_eq_sum_ite, crossEdges_eq_sum_ite, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
    simp [G.adj_comm]
  have crossEdges_self_eq_two_mul_induce {V : Type} [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
      (∑ x ∈ S, #(S.filter (G.Adj x))) = 2 * (G.induce (S : Set V)).edgeSet.ncard :=
    (two_mul_induce_edgeSet_ncard G S).symm
  have crossEdges_union_left {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      {A B C : Finset V} (hAB : Disjoint A B) :
      (∑ x ∈ (A ∪ B), #(C.filter (G.Adj x))) = (∑ x ∈ A, #(C.filter (G.Adj x))) + (∑ x ∈ B, #(C.filter (G.Adj x))) := by
    exact Finset.sum_union hAB
  have crossEdges_union_right {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      {A B C : Finset V} (hBC : Disjoint B C) :
      (∑ x ∈ A, #((B ∪ C).filter (G.Adj x))) = (∑ x ∈ A, #(B.filter (G.Adj x))) + (∑ x ∈ A, #(C.filter (G.Adj x))) := by
    rw [crossEdges_comm, crossEdges_union_left G hBC, crossEdges_comm, crossEdges_comm G C A]
  have crossEdges_indep_self {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      {S : Finset V} (hS : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) :
      (∑ x ∈ S, #(S.filter (G.Adj x))) = 0 := by
    rw [crossEdges_eq_sum_ite]
    refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => ?_
    simp [hS x hx y hy]
  let E (S : Finset V) := (G.induce (S : Set V)).edgeSet.ncard
  have cost_eq (Q : Finset V) (z : V) :
      #(Q.filter (G.Adj z)) = (N z ∩ (Q : Set V)).ncard := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext w
    simp [N, and_comm]
  let F := R.toFinset
  have hF : F.card=12 := by simpa [F] using hr
  have cf : (F : Set V)=R := Set.coe_toFinset _
  have merge {S T : Finset V} (hST : Disjoint S T) :
      E (S∪T)=E S+E T+(∑ x ∈ S,#(T.filter (G.Adj x))) := by
    have ht := crossEdges_self_eq_two_mul_induce G (S∪T)
    rw [crossEdges_union_left G hST, crossEdges_union_right G hST,
      crossEdges_union_right G hST, crossEdges_comm G T S,
      crossEdges_self_eq_two_mul_induce, crossEdges_self_eq_two_mul_induce] at ht
    change 2*E S+_+(_+2*E T)=2*E (S∪T) at ht
    omega
  have noedge {S : Finset V} (hs : ∀ x ∈ S, ∀ y ∈ S, ¬G.Adj x y) : E S=0 := by
    have ht := crossEdges_self_eq_two_mul_induce G S
    rw [crossEdges_indep_self G hs] at ht
    change 0=2*E S at ht
    omega
  have balance {S : Finset V} (hS : S ⊆ F) :
      (∑ x ∈ S,#(F.filter (G.Adj x))) + E (F\S) = E F + E S := by
    have hd : Disjoint S (F\S) := disjoint_sdiff
    have hu : S ∪ (F\S)=F := union_sdiff_of_subset hS
    have he := merge hd
    rw [hu] at he
    have hh := crossEdges_union_right G (A := S) hd
    rw [hu, crossEdges_self_eq_two_mul_induce] at hh
    change _=2*E S+_ at hh
    omega
  have rotate (z : Fin 7 → ℕ) (k : Fin 7) :
      (∑ i : Fin 7,z (i+k))=∑ i,z i := Equiv.sum_comp (Equiv.addRight k) z
  have htotal : ∑ i,s i = 12 := by
    have cover : univ.biUnion C = F := by
      ext x
      rw [Finset.mem_biUnion]
      constructor
      · rintro ⟨i,_,hx⟩
        exact Set.mem_toFinset.2 ((hC _ _).1 hx).choose
      · intro hx
        let hxr : x∈R := Set.mem_toFinset.1 hx
        exact ⟨c ⟨x,hxr⟩,mem_univ _, (hC _ _).2 ⟨hxr,rfl⟩⟩
    rw [← hF, ← cover, Finset.card_biUnion]
    intro i _ j _ hij
    exact hdis i j hij
  let w (i : Fin 7) := s i + s (i+2) + s (i+4)
  have hw : ∑ i,w i = 36 := by
    simp only [w, Finset.sum_add_distrib, rotate, htotal]
  obtain ⟨i, hi⟩ : ∃ i : Fin 7, 6 ≤ w i := by
    by_contra! h
    have hh : (∑ i : Fin 7,w i) ≤ ∑ _i : Fin 7,(5:ℕ) :=
      Finset.sum_le_sum fun i _ => by have := h i; omega
    simp only [hw, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hh
    omega
  let J : Fin 7 → Finset (Fin 7) := fun i => {i,i+2,i+4}
  have hJ : ∀ i : Fin 7, ∀ j ∈ J i, ∀ k ∈ J i, ¬(j+1=k ∨ k+1=j) := by
    decide +revert
  have hsumJ (i : Fin 7) : ∑ j ∈ J i, s j = w i := by
    have h1 : ∀ i : Fin 7, i ≠ i+2 ∧ i ≠ i+4 ∧ i+2 ≠ i+4 := by decide
    obtain ⟨h02,h04,h24⟩ := h1 i
    simp [J, w, h02, h04, h24, Nat.add_assoc]
  let U := (J i).biUnion C
  have hU : U ⊆ F := fun x hx => by
    obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hx
    exact Set.mem_toFinset.2 ((hC _ _).1 hj).choose
  have hUc : U.card = w i := by
    rw [Finset.card_biUnion, ← hsumJ]
    exact fun j _ k _ hjk => hdis j k hjk
  obtain ⟨D,hDU,hDc⟩ := Finset.exists_subset_card_eq (hi.trans_eq hUc.symm)
  have hDF : D ⊆ F := hDU.trans hU
  have hDE : E D = 0 := by
    apply noedge
    intro x hx y hy hxy
    obtain ⟨j,hj,hCj⟩ := Finset.mem_biUnion.mp (hDU hx)
    obtain ⟨k,hk,hCk⟩ := Finset.mem_biUnion.mp (hDU hy)
    obtain ⟨hxR,hxj⟩ := (hC _ _).1 hCj
    obtain ⟨hyR,hyk⟩ := (hC _ _).1 hCk
    have h := step ⟨x,hxR⟩ ⟨y,hyR⟩ hxy
    rw [hxj,hyk] at h
    exact hJ i j hj k hk h
  let T := F \ D
  have hTF : T ⊆ F := Finset.sdiff_subset
  have hTc : T.card = 6 := by
    rw [Finset.card_sdiff_of_subset hDF, hF, hDc]
  have hFT : F \ T = D := by
    exact Finset.sdiff_sdiff_eq_self hDF
  have hbT := balance hTF
  rw [hFT,hDE,add_zero] at hbT
  let Q := A.toFinset
  have hQ : (Q : Set V) = A := Set.coe_toFinset _
  have hQT : Disjoint T Q := Finset.disjoint_left.2 fun x hx hy =>
    Set.disjoint_left.1 hAR (Set.mem_toFinset.mp hy) (Set.mem_toFinset.mp (hTF hx))
  have hQE : E Q = 0 := noedge fun x hx y hy he =>
    (G.isIndepSet_neighborSet_of_triangleFree htf u)
      (Set.mem_toFinset.mp hx) (Set.mem_toFinset.mp hy) he.ne he
  have hsum : (∑ x ∈ T, (#(Q.filter (G.Adj x)) + #(F.filter (G.Adj x)))) ≤ 30 := by
    calc
      _ ≤ ∑ _x ∈ T, (5 : ℕ) := Finset.sum_le_sum fun x hx => by
        have hxR := Set.mem_toFinset.mp (hTF hx)
        have hz := row B A v ⟨x,hxR⟩ rfl hd.symm hBR hAR
        rw [cost_eq,cost_eq,hQ,cf]
        rw [hb] at hz
        change 7 + (N x ∩ A).ncard + (N x ∩ R).ncard ≤ (Fintype.card V - 1)/2 at hz
        rw [hn] at hz
        omega
      _ = 30 := by simp [hTc]
  rw [Finset.sum_add_distrib] at hsum
  have heF : 17 ≤ E F := by
    change 17 ≤ (G.induce (F : Set V)).edgeSet.ncard
    rw [cf]
    exact he17
  refine ⟨↑(T ∪ Q), ?_, ?_⟩
  · rw [Set.ncard_coe_finset,Finset.card_union_of_disjoint hQT,hTc]
    have hQc : Q.card = 7 := by
      rw [← Set.ncard_coe_finset, hQ]
      exact ha
    rw [hQc]
    decide
  · change 50 * E (T ∪ Q) ≤ 26 ^ 2
    rw [merge hQT,hQE,add_zero]
    omega
