import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Use a root neighborhood and the complement of a subset of the cycle remainder. -/

open Finset
open scoped BigOperators
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2 (two_mul_induce_edgeSet_ncard)

set_option maxHeartbeats 6000000 in
theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro V _ G _ u v
  dsimp only
  intro htf huv hpair D hDR hsize hbudget
  let n := Fintype.card V
  let N := G.neighborSet
  let A := N u
  let B := N v
  let R := Set.univ \ (A ∪ B)
  have hR (x : R) : x.1∉A ∧ x.1∉B :=
    ⟨fun h => x.2.2 (Or.inl h),fun h => x.2.2 (Or.inr h)⟩
  have hd : Disjoint A B :=
    Set.disjoint_left.2 fun _ hx hy =>
      (G.isIndepSet_neighborSet_of_triangleFree htf _) hx.symm hy.symm huv.ne huv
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
    change 2*(N z ∪ N x.1).ncard < n at hp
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
  have hF : F.card=R.ncard := by
    change R.toFinset.card=R.ncard
    rw [← Set.ncard_coe_finset, Set.coe_toFinset]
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
  let L := D.toFinset
  have hL : (L : Set V) = D := Set.coe_toFinset _
  have hLc : L.card = D.ncard := by rw [← Set.ncard_coe_finset, hL]
  have hLF : L ⊆ F := fun x hx => Set.mem_toFinset.mpr (hDR (Set.mem_toFinset.mp hx))
  let T := F \ L
  have hTF : T ⊆ F := Finset.sdiff_subset
  have hTc : T.card = R.ncard-D.ncard := by
    rw [Finset.card_sdiff_of_subset hLF, hF, hLc]
  have hFT : F \ T = L := Finset.sdiff_sdiff_eq_self hLF
  have hbT := balance hTF
  rw [hFT] at hbT
  let Q := B.toFinset
  have hQ : (Q : Set V)=B := Set.coe_toFinset _
  have hQT : Disjoint T Q := Finset.disjoint_left.2 fun _ hx hy =>
    Set.disjoint_left.1 hBR (Set.mem_toFinset.mp hy) (Set.mem_toFinset.mp (hTF hx))
  have hQE : E Q=0 := noedge fun x hx y hy he =>
    (G.isIndepSet_neighborSet_of_triangleFree htf v)
      (Set.mem_toFinset.mp hx) (Set.mem_toFinset.mp hy) he.ne he
  have hsum : (∑ x ∈ T, (#(Q.filter (G.Adj x)) + #(F.filter (G.Adj x)))) ≤
      (R.ncard-D.ncard)*((n-1)/2-A.ncard) := by
    calc
      _ ≤ ∑ _x ∈ T, ((n-1)/2-A.ncard) := Finset.sum_le_sum fun x hx => by
        have hz := row A B u ⟨x,Set.mem_toFinset.mp (hTF hx)⟩ rfl hd hAR hBR
        rw [cost_eq,cost_eq,hQ,cf]
        change A.ncard+(N x ∩ B).ncard+(N x ∩ R).ncard ≤ (n-1)/2 at hz
        omega
      _ = _ := by simp [hTc]
  rw [Finset.sum_add_distrib] at hsum
  have hQc : Q.card=B.ncard := by rw [← Set.ncard_coe_finset, hQ]
  have hb : E L+(R.ncard-D.ncard)*((n-1)/2-A.ncard) ≤ E F+n^2/50 := by
    unfold E
    rw [hL,cf]
    exact hbudget
  refine ⟨↑(T∪Q),?_,?_⟩
  · rw [Set.ncard_coe_finset, Finset.card_union_of_disjoint hQT, hTc, hQc]
    change n/2 ≤ B.ncard+(R.ncard-D.ncard) at hsize
    omega
  · change 50*E (T∪Q)≤n^2
    rw [merge hQT,hQE,add_zero]
    omega
