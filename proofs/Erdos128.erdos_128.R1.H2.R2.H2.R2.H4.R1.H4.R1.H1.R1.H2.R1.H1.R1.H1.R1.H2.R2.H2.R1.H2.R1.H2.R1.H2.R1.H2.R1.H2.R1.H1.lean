import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Two cuts of size twelve for root degrees six and seven. -/

open Finset
open scoped BigOperators
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2 (two_mul_induce_edgeSet_ncard)

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro V _ G _ u v
  dsimp only
  intro hn ha hb hr htf huv hpair f c fixes sides step
  let N := G.neighborSet
  let A := N u
  let B := N v
  let R := Set.univ \ (A ∪ B)
  change A.ncard=6 at ha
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
  have hne7 : ∀ i : Fin 7, i-1≠i+1 := by decide
  have repdeg (i : Fin 7) : (N (f i).1 ∩ R).ncard = s (i-1)+s (i+1) := by
    have he : ((C (i-1)∪C (i+1) : Finset V) : Set V) = N (f i).1 ∩ R := by
      ext x
      by_cases hx : x∈R
      · simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, hlabel ⟨x,hx⟩,
          Set.mem_inter_iff, hx, and_true]
        change (_ ∨ _) ↔ G.Adj (f i).1 x
        rw [sides ⟨x,hx⟩ i]
        have heq : ∀ i k : Fin 7, (k=i-1∨k=i+1) ↔ (i=k-1∨i=k+1) := by decide
        exact heq _ _
      · simp [hC, hx]
    rw [← he, Set.ncard_coe_finset, Finset.card_union_of_disjoint (hdis _ _ (hne7 i))]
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
  have make {S : Finset V} (hs : S.card=12) (he : E S≤12) :
      ∃ Z : Set V, 25≤2*Z.ncard+1 ∧ 50*(G.induce Z).edgeSet.ncard≤25^2 := by
    refine ⟨↑S,?_ ,?_⟩
    · rw [Set.ncard_coe_finset, hs]
    · change 50*E S ≤ 25^2
      omega
  -- Count each removed edge once via the degree sum and induced edge counts.
  by_cases he : E F≤17
  -- With at most 17 edges, remove two adjacent representatives and add the roots.
  · let w (i : Fin 7) := s (i-1)+s (i+1)
    have hw : ∑ i,w i = 24 := by
      have ht : (∑ i : Fin 7, s (i-1)) = ∑ i,s i := by
        simpa only [sub_eq_add_neg] using rotate s (-1)
      simp only [w, Finset.sum_add_distrib, ht, rotate, htotal]
    obtain ⟨i,hi⟩ : ∃ i : Fin 7, 7≤w i+w (i+1) := by
      by_contra! h
      have hh : (∑ i : Fin 7, (w i+w (i+1))) ≤ ∑ _i : Fin 7,(6:ℕ) :=
        Finset.sum_le_sum fun i _ => by have := h i; omega
      simp only [Finset.sum_add_distrib, rotate, hw, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul] at hh
      omega
    let x := (f i).1
    let y := (f (i+1)).1
    have hnxt : ∀ j : Fin 7, j ≠ j+1 := by decide
    have hxy : x ≠ y := by
      intro h
      have hf : f i=f (i+1) := Subtype.ext h
      exact hnxt i ((fixes i).symm.trans ((congrArg c hf).trans (fixes _)))
    have xyadj : G.Adj x y := by
      apply (sides (f (i+1)) i).2
      rw [fixes]
      left
      exact (add_sub_cancel_right i 1).symm
    let D : Finset V := {x,y}
    have hD : D ⊆ F := by
      intro z hz
      simp only [D, mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Set.mem_toFinset.2 (f i).2
      · exact Set.mem_toFinset.2 (f (i+1)).2
    have hDc : D.card=2 := by simp [D,hxy]
    have pairCost {p q : V} (hpq : p≠q) (ha' : G.Adj p q) : E {p,q}=1 := by
      have ht := two_mul_induce_edgeSet_ncard G ({p,q}:Finset V)
      rw [crossEdges_eq_sum_ite] at ht
      change 2*E {p,q} = _ at ht
      have hpq' := Finset.notMem_singleton.2 hpq
      simp only [Finset.sum_insert hpq', Finset.sum_singleton, G.irrefl, ite_false,
        ha', ha'.symm, if_pos] at ht
      omega
    have hDE : E D=1 := pairCost hxy xyadj
    have rwdegree (j : Fin 7) : #(F.filter (G.Adj (f j).1))=w j := by
      rw [cost_eq, cf, repdeg]
    have hdeg : (∑ z ∈ D,#(F.filter (G.Adj z))) = w i+w (i+1) := by
      simp only [D, Finset.sum_insert (Finset.notMem_singleton.2 hxy), Finset.sum_singleton,
        x, y, rwdegree]
    have hbal := balance hD
    rw [hDE, hdeg] at hbal
    let T := F\D
    change _ + E T = _ at hbal
    let U : Finset V := {u,v}
    have huR : u∉R := fun h => h.2 (Or.inr huv.symm)
    have hvR : v∉R := fun h => h.2 (Or.inl huv)
    have hTU : Disjoint T U := Finset.disjoint_left.2 fun z hz hz' => by
      have hzR : z∈R := Set.mem_toFinset.1 (Finset.mem_sdiff.1 hz).1
      simp only [U,mem_insert,mem_singleton] at hz'
      exact hz'.elim (fun h => huR (h ▸ hzR)) (fun h => hvR (h ▸ hzR))
    have hcost : (∑ z ∈ T,#(U.filter (G.Adj z)))=0 := by
      rw [crossEdges_eq_sum_ite]
      refine Finset.sum_eq_zero fun z hz => Finset.sum_eq_zero fun j hj => ?_
      have hzr : z∈R := Set.mem_toFinset.1 (Finset.mem_sdiff.1 hz).1
      simp only [U,mem_insert,mem_singleton] at hj
      obtain rfl | rfl := hj
      · exact if_neg (fun h => (hR ⟨z,hzr⟩).1 h.symm)
      · exact if_neg (fun h => (hR ⟨z,hzr⟩).2 h.symm)
    refine make (S:=T∪U) ?_ ?_
    · rw [Finset.card_union_of_disjoint hTU, Finset.card_sdiff_of_subset hD, hF,hDc]
      simp [U,huv.ne]
    · rw [merge hTU, hcost, show E U=1 from pairCost huv.ne huv]
      omega
  -- With at least 18 edges, omit six independent vertices and add the smaller neighborhood.
  · obtain ⟨i,hi⟩ : ∃ i : Fin 7, 6 ≤ s i+s (i+2)+s (i+4) := by
      by_contra! h
      have hh : (∑ i : Fin 7,(s i+s (i+2)+s (i+4))) ≤ ∑ _i : Fin 7,(5:ℕ) :=
        Finset.sum_le_sum fun i _ => by have := h i; omega
      simp only [Finset.sum_add_distrib, rotate, htotal, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul] at hh
      omega
    let D := (C i∪C (i+2))∪C (i+4)
    have hin : ∀ z ∈ D, ∃ hz : z∈R, c ⟨z,hz⟩=i ∨ c ⟨z,hz⟩=i+2 ∨ c ⟨z,hz⟩=i+4 := by
      intro z hz
      simp only [D,Finset.mem_union,hC] at hz
      rcases hz with (⟨hz,h⟩ | ⟨hz,h⟩) | ⟨hz,h⟩
      · exact ⟨hz,Or.inl h⟩
      · exact ⟨hz,Or.inr (Or.inl h)⟩
      · exact ⟨hz,Or.inr (Or.inr h)⟩
    have hDS : D ⊆ F := fun z hz => Set.mem_toFinset.2 (hin z hz).choose
    have hDi : ∀ z ∈ D, ∀ y ∈ D, ¬G.Adj z y := by
      have hc : ∀ i x y : Fin 7, (x=i∨x=i+2∨x=i+4) → (y=i∨y=i+2∨y=i+4) →
          ¬(x+1=y∨y+1=x) := by decide
      intro z hz y hy hadj
      obtain ⟨hzR,hz⟩ := hin z hz
      obtain ⟨hyR,hy⟩ := hin y hy
      exact hc i _ _ hz hy (step ⟨z,hzR⟩ ⟨y,hyR⟩ hadj)
    have hDc : 6≤D.card := by
      have hne : ∀ j : Fin 7, j≠j+2 ∧ j≠j+4 ∧ j+2≠j+4 := by decide
      obtain ⟨h1,h2,h3⟩ := hne i
      change 6 ≤ ((C i ∪ C (i+2)) ∪ C (i+4)).card
      rwa [Finset.card_union_of_disjoint (Finset.disjoint_union_left.2 ⟨hdis _ _ h2,hdis _ _ h3⟩),
        Finset.card_union_of_disjoint (hdis _ _ h1)]
    obtain ⟨I,hID,hI⟩ := Finset.exists_subset_card_eq hDc
    have hIF : I ⊆ F := hID.trans hDS
    let T := F\I
    have hT : T ⊆ F := sdiff_subset
    have hTc : T.card=6 := by rw [Finset.card_sdiff_of_subset hIF,hF,hI]
    have hIT : F\T=I := by
      ext z
      simp only [T,Finset.mem_sdiff,not_and,not_not]
      exact ⟨fun h => h.2 h.1,fun h => ⟨hIF h,fun _ => h⟩⟩
    have hIE : E I=0 := noedge fun z hz y hy => hDi z (hID hz) y (hID hy)
    have hbal := balance hT
    rw [hIT,hIE,add_zero] at hbal
    let U := A.toFinset
    have hU : (U : Set V)=A := Set.coe_toFinset _
    have hUc : U.card=6 := by rwa [← Set.ncard_coe_finset, hU]
    have hTU : Disjoint T U := Finset.disjoint_left.2 fun z hz hzu =>
      (hR ⟨z,Set.mem_toFinset.1 (hT hz)⟩).1 (Set.mem_toFinset.1 hzu)
    have hUi := G.isIndepSet_neighborSet_of_triangleFree htf u
    have hUE : E U=0 := noedge fun z hz y hy h =>
      hUi (Set.mem_toFinset.1 hz) (Set.mem_toFinset.1 hy) h.ne h
    have hrow (z : V) (hz : z∈T) :
        #(U.filter (G.Adj z))+#(F.filter (G.Adj z))≤5 := by
      have hzR : z∈R := Set.mem_toFinset.1 (hT hz)
      have h1 : Disjoint B (N z∩A) :=
        Set.disjoint_left.2 fun x hx hy =>
          (G.isIndepSet_neighborSet_of_triangleFree htf x) hy.2.symm hx.symm huv.ne huv
      have h2 : Disjoint (B∪(N z∩A)) (N z∩R) :=
        Set.disjoint_left.2 fun x hx hy => hx.elim
          (hR ⟨x,hy.2⟩).2 (fun hx' => (hR ⟨x,hy.2⟩).1 hx'.2)
      have hsub : (B∪(N z∩A))∪(N z∩R) ⊆ B∪N z :=
        fun _ h => h.elim (fun h => h.elim Or.inl (fun h => Or.inr h.1)) (fun h => Or.inr h.1)
      have hle := Set.ncard_le_ncard hsub
      rw [Set.ncard_union_eq h2,Set.ncard_union_eq h1,hb] at hle
      have hz' := hpair v z (hR ⟨z,hzR⟩).2
      change 2*(B∪N z).ncard <25 at hz'
      rw [cost_eq,cost_eq,hU,cf]
      omega
    have hsum : (∑ z ∈ T,#(U.filter (G.Adj z)))+(∑ z ∈ T,#(F.filter (G.Adj z)))≤30 := by
      rw [← Finset.sum_add_distrib]
      calc
        _ ≤ ∑ _z ∈ T,(5:ℕ) := Finset.sum_le_sum hrow
        _ = _ := by simp [hTc]
    refine make (S:=T∪U) ?_ ?_
    · rw [Finset.card_union_of_disjoint hTU,hTc,hUc]
    · rw [merge hTU,hUE]
      omega
