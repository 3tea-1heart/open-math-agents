import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1

/-! Rotating a selection of cycle representatives bounds the edges needed to fill a root neighborhood. -/

open Finset
open scoped BigOperators
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2 (two_mul_induce_edgeSet_ncard)

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (w : Fin 7 → ℕ) (k : Fin 8), ∃ I : Finset (Fin 7), I.card=k.val ∧
  (∑ i ∈ I, ∑ j ∈ I, if i+1=j∨j+1=i then (1:ℕ) else 0)=
    2*(if k.val=7 then 7 else 2*k.val-7) ∧ k.val*(∑ i,w i)≤7*(∑ i ∈ I,w i)

def H2 : Prop :=
  ∀ (V:Type) [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (u v:V),
  let n:=Fintype.card V
  let e:=G.edgeSet.ncard
  let N:=G.neighborSet
  let d x:=(N x).ncard
  let t:=∑ x,d x^2
  let E (S:Set V):=(G.induce S).edgeSet.ncard
  let R:=Set.univ \ (N u∪N v)
  G.CliqueFree 3→25≤n→d u+d v+R.ncard=n→11≤R.ncard→2*R.ncard≤E R+7→197*n^2<2000*e→9*e≤n^2→¬G.Colorable 4→
  11240*t+931*n^3<14163*n*e→
  (∀ I,G.IsIndepSet I→8*I.ncard<3*n)→
  (¬∃ c:V→Fin 5,∀ x y,G.Adj x y→c x+1=c y∨c y+1=c x)→
  (∀ x y,¬G.Adj x y→2*(N x∪N y).ncard<n)→
  10*n*e<6*t+n^3→3*n*t+8*e^2<2*n^2*e+6*(∑ x,d x^3)→
  (∀ x,4*E (Set.univ \ N x)<(n-1-d x)*(n-2*d x))→
  (∀ x,200*d x<69*n)→(∃ x,4*d x<n)→
  G.Adj u v→d u≤d v→n<2*(d u+d v)→93*n<500*d u→
  (∀ x y,G.Adj x y→d x+d y≤d u+d v)→8*(d u+d v)<5*n→
  3*n^2<500*E R→250*E R<11*n^2→
  (∃ x y,G.Adj x y∧2*(d x+d y)<n)→
  (∃ x y z,¬G.Adj x y∧¬G.Adj x z∧¬G.Adj y z∧n≤2*(N x∪N y∪N z).ncard)→
  (26≤n→∃ a b c s,a≠c∧b≠s∧G.Adj a b∧G.Adj b c∧G.Adj c s∧G.Adj s a)→
  ∀ f:Fin 7→R, let a i (x:R):=G.Adj (f i).1 x.1
  Function.Injective f→
  ∀ c:R→Fin 7, (∀ i,c (f i)=i)→
  (∀ x i,a i x ↔ i=c x-1∨i=c x+1)→
  (∀ x y,G.Adj x.1 y.1→c x+1=c y∨c y+1=c x)→
  (∀ i,¬(G.induce {x | ∀ hx:x∈R,c ⟨x,hx⟩=i}).Colorable 2)→
  (∃ x y,c x+1=c y∧¬G.Adj x.1 y.1)→
  let s i:=({x:V | ∃ hx:x∈R,c ⟨x,hx⟩=i}:Set V).ncard
  (∀ i,0<s i)→(∑ i,s i)=R.ncard→
  (∀ i,d v+s (i-1)+s (i+1)+(if s i=1 then 1 else 0)≤(n-1)/2)→
  (∀ r p, (r=d v∧p=d u)∨(r=d u∧p=d v)→∀ i:Fin 7,
    let h:=n/2-r
    let k (j:Fin 7):=(n-1)/2-p-s (j-1)-s (j+1)
    3≤h→h ≤ s i+s (i+2)+s (i+4)→
    n^2<50*(k i+k (i+2)+k (i+4)+(h-3)*((n-1)/2-p-2)))→
  (∀ w:V→ℚ,(∀ x,0≤w x∧w x≤1)→(↑(n/2):ℚ)≤∑ x,w x→
    (n:ℚ)^2<25*∑ x,∑ y,if G.Adj x y then w x*w y else 0)→
  (∀ p q,(p=d u∧q=d v)∨(p=d v∧q=d u)→∀ k≤7,n/2≤q+k→
    7*(n^2/50+1)+2*k*R.ncard≤7*((if k=7 then 7 else 2*k-7)+k*((n-1)/2-p)))→
  ∃ S:Set V,n≤2*S.ncard+1∧50*E S≤n^2

set_option maxHeartbeats 5000000 in
theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro hselect hresidual
  classical
  intro V _ G _ u v
  dsimp only
  intro htf hn hpart hr hEdges helo hehi hcol hm2 hind hc5 hpair hml hm3 hcomp hdeg hlow
    huv hord hheavy hdu hmax hsum hrlo hrhi hedge htriple hc4 f finj cycle c fixes sides step
    obstruct missing hpos0 htot hcap0 previous cut
  let n := Fintype.card V
  let N := G.neighborSet
  let A := N u
  let B := N v
  let R := Set.univ \ (A ∪ B)
  let a := A.ncard
  let b := B.ncard
  change 25 ≤ n at hn
  change 11 ≤ R.ncard at hr
  change a ≤ b at hord
  change n < 2*(a+b) at hheavy
  change 93*n < 500*a at hdu
  change 8*(a+b) < 5*n at hsum
  have hb : 200*b < 69*n := hdeg v
  have hd : Disjoint A B :=
    Set.disjoint_left.2 fun _ hx hy =>
      (G.isIndepSet_neighborSet_of_triangleFree htf _) hx.symm hy.symm huv.ne huv
  change a+b+R.ncard=n at hpart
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
  let s' (i : Fin 7) := ({x : V | ∃ hx : x∈R,c ⟨x,hx⟩=i} : Set V).ncard
  have hs' (i : Fin 7) : s' i = s i := by
    have he : ({x : V | ∃ hx : x∈R,c ⟨x,hx⟩=i} : Set V) = ↑(C i) := by
      ext x
      exact (hC _ _).symm
    exact congrArg Set.ncard he |>.trans (Set.ncard_coe_finset (C i))
  change (∑ i,s' i) = R.ncard at htot
  have htotal : ∑ i,s i = R.ncard := by
    simpa only [hs'] using htot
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
  have makeCut (Q : Set V) (T : Finset V) (hTQ : (T : Set V)=Q)
      (hQR : Disjoint Q R) (hiQ : G.IsIndepSet Q)
      (S : Finset V) (hSR : (S : Set V) ⊆ R) (hsz : n/2 ≤ Q.ncard+S.card)
      (hcst : E S+(∑ z ∈ S,#(T.filter (G.Adj z)))≤n^2/50) :
      ∃ Z : Set V,n≤2*Z.ncard+1∧50*(G.induce Z).edgeSet.ncard≤n^2 := by
    have hT : Disjoint S T := Finset.disjoint_left.2 fun z hz ht =>
      Set.disjoint_left.1 hQR (hTQ ▸ (show z ∈ (T : Set V) from ht)) (hSR hz)
    have hInd : ∀ z ∈ T, ∀ w ∈ T, ¬G.Adj z w := fun z hz w hw he =>
      hiQ (hTQ ▸ (show z ∈ (T : Set V) from hz))
        (hTQ ▸ (show w ∈ (T : Set V) from hw)) he.ne he
    have ht := crossEdges_self_eq_two_mul_induce G (S∪T)
    rw [crossEdges_union_left G hT, crossEdges_union_right G hT,
      crossEdges_union_right G hT, crossEdges_comm G T S,
      crossEdges_indep_self G hInd, crossEdges_self_eq_two_mul_induce] at ht
    change 2 * E S + (∑ z ∈ S,#(T.filter (G.Adj z))) +
      ((∑ z ∈ S,#(T.filter (G.Adj z)))+0) = 2 * E (S∪T) at ht
    change E S+(∑ z ∈ S,#(T.filter (G.Adj z)))≤n^2/50 at hcst
    refine ⟨↑(S∪T),?_,?_⟩
    · rw [Set.ncard_coe_finset, Finset.card_union_of_disjoint hT]
      have htcard : T.card = Q.ncard := (Set.ncard_coe_finset T).symm.trans (congrArg Set.ncard hTQ)
      omega
    · change 50*E (S∪T)≤n^2
      omega
  by_contra noCut
  let g : Fin 7 ↪ V := ⟨fun i => (f i).1, fun _ _ h => finj (Subtype.ext h)⟩
  have hadj (i j : Fin 7) : G.Adj (g i) (g j) ↔ i+1=j∨j+1=i := by
    change G.Adj (f i).1 (f j).1 ↔ _
    rw [sides, fixes]
    have hstep : ∀ i j : Fin 7, (i=j-1∨i=j+1) ↔ i+1=j∨j+1=i := by decide
    exact hstep i j
  let w (i : Fin 7) := s (i-1)+s (i+1)
  have hweight : ∑ i,w i = 2*R.ncard := by
    have hl : (∑ i : Fin 7,s (i-1)) = ∑ i,s i :=
      Equiv.sum_comp (Equiv.subRight (1 : Fin 7)) s
    have hr' : (∑ i : Fin 7,s (i+1)) = ∑ i,s i :=
      Equiv.sum_comp (Equiv.addRight (1 : Fin 7)) s
    simp only [w, Finset.sum_add_distrib, hl, hr', htotal, two_mul]
  have bound (P Q : Set V) (z : V) (hP : P=N z)
      (hPQ : Disjoint P Q) (hPR : Disjoint P R) (hQR : Disjoint Q R)
      (hi : G.IsIndepSet Q) (k : ℕ) (hk : k≤7) (hsize : n/2≤Q.ncard+k) :
      7*(n^2/50+1)+2*k*R.ncard≤
        7*((if k=7 then 7 else 2*k-7)+k*((n-1)/2-P.ncard)) := by
    let kk : Fin 8 := ⟨k, by omega⟩
    obtain ⟨I,hI,hedges,havg⟩ := hselect w kk
    change I.card=k at hI
    let S := I.map g
    have hSR : (S : Set V) ⊆ R := by
      intro x hx
      obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx
      exact (f i).2
    have hsCard : S.card=k := (Finset.card_map _).trans hI
    let vcost (i : Fin 7) := #(Q.toFinset.filter (G.Adj (g i)))
    have hrow (i : Fin 7) : vcost i+w i≤(n-1)/2-P.ncard := by
      have hz := row P Q z (f i) hP hPQ hPR hQR
      rw [repdeg i] at hz
      unfold vcost
      rw [cost_eq, Set.coe_toFinset]
      change P.ncard+(N (g i) ∩ Q).ncard+w i≤(n-1)/2 at hz
      omega
    have hcost : (∑ i ∈ I,vcost i)+(∑ i ∈ I,w i)≤k*((n-1)/2-P.ncard) := by
      rw [← Finset.sum_add_distrib]
      calc
        _ ≤ ∑ _i ∈ I,((n-1)/2-P.ncard) := Finset.sum_le_sum fun i _ => hrow i
        _ = _ := by simp [hI]
    have hE : E S=(if k=7 then 7 else 2*k-7) := by
      have he := two_mul_induce_edgeSet_ncard G S
      rw [crossEdges_eq_sum_ite] at he
      change 2*E S = _ at he
      simp only [S, Finset.sum_map, hadj] at he
      change _ = 2*(if k=7 then 7 else 2*k-7) at hedges
      have heq : 2*E S = 2*(if k=7 then 7 else 2*k-7) := he.trans hedges
      omega
    have hlo : n^2/50+1≤E S+(∑ i ∈ I,vcost i) := by
      by_contra! h
      apply noCut
      refine makeCut Q Q.toFinset (Set.coe_toFinset _) hQR hi S hSR ?_ ?_
      · simpa only [hsCard] using hsize
      · simp only [S, Finset.sum_map]
        change E S+(∑ i ∈ I,vcost i)≤n^2/50
        omega
    change k*(∑ i,w i)≤_ at havg
    rw [hweight, ← Nat.mul_assoc, Nat.mul_comm k 2] at havg
    omega
  have needed : ∀ p q,(p=a∧q=b)∨(p=b∧q=a) → ∀ k≤7,n/2≤q+k →
      7*(n^2/50+1)+2*k*R.ncard≤7*((if k=7 then 7 else 2*k-7)+k*((n-1)/2-p)) := by
    intro p q h k hk hq
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact bound A B u rfl hd hAR hBR (G.isIndepSet_neighborSet_of_triangleFree htf v) k hk hq
    · exact bound B A v rfl hd.symm hBR hAR (G.isIndepSet_neighborSet_of_triangleFree htf u) k hk hq
  exact noCut (hresidual V G u v htf hn hpart hr hEdges helo hehi hcol hm2 hind hc5 hpair
    hml hm3 hcomp hdeg hlow huv hord hheavy hdu hmax hsum hrlo hrhi hedge htriple hc4
    f finj c fixes sides step obstruct missing hpos0 htot hcap0 previous cut needed)

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
