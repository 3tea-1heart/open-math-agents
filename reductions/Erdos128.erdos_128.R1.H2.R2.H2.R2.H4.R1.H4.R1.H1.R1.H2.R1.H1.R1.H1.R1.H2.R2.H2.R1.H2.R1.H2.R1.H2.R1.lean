import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1

/-! At order 23, the cycle degrees bound the cost of adding vertices to a root neighborhood. -/

open Finset
open scoped BigOperators
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2 (two_mul_induce_edgeSet_ncard)

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (a b : ℕ) (s : Fin 7 → ℕ), a+b=12 → a≤b → 5≤a → b≤7 →
  (∀ i,0<s i) → (∑ i,s i)=11 → 2≤ s 0 → 2≤ s 1 →
  (∀ i,b+s (i-1)+s (i+1)+(if s i=1 then 1 else 0)≤11) →
  let d (i : Fin 7) := s (i-1)+s (i+1)
  (a=5 ∧ 16≤d 0+d 1+d 2+d 4+d 5) ∨
  (a=6 ∧ (12≤d 0+d 2+d 3+d 5 ∨ 14≤d 1+d 2+d 4+d 6))

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V),
  let n := Fintype.card V
  let e := G.edgeSet.ncard
  let N := G.neighborSet
  let d x := (N x).ncard
  let t := ∑ x,d x^2
  let E (S : Set V) := (G.induce S).edgeSet.ncard
  let R := Set.univ \ (N u∪N v)
  G.CliqueFree 3 → 25≤n → d u+d v+R.ncard=n → 11≤R.ncard → 2*R.ncard≤E R+7 → 197*n^2<2000*e → 9*e≤n^2 → ¬G.Colorable 4 →
  11240*t+931*n^3<14163*n*e →
  (∀ I,G.IsIndepSet I → 8*I.ncard<3*n) →
  (¬∃ c : V→Fin 5,∀ x y,G.Adj x y → c x+1=c y∨c y+1=c x) →
  (∀ x y,¬G.Adj x y → 2*(N x∪N y).ncard<n) →
  10*n*e<6*t+n^3 → 3*n*t+8*e^2<2*n^2*e+6*(∑ x,d x^3) →
  (∀ x,4*E (Set.univ \ N x)<(n-1-d x)*(n-2*d x)) →
  (∀ x,200*d x<69*n) → (∃ x,4*d x<n) →
  G.Adj u v → d u≤d v → n<2*(d u+d v) → 93*n<500*d u →
  (∀ x y,G.Adj x y → d x+d y≤d u+d v) → 8*(d u+d v)<5*n →
  3*n^2<500*E R → 250*E R<11*n^2 →
  (∃ x y,G.Adj x y∧2*(d x+d y)<n) →
  (∃ x y z,¬G.Adj x y∧¬G.Adj x z∧¬G.Adj y z∧n≤2*(N x∪N y∪N z).ncard) →
  (26≤n → ∃ a b c s,a≠c∧b≠s∧G.Adj a b∧G.Adj b c∧G.Adj c s∧G.Adj s a) →
  ∀ f : Fin 7 → R, let a i (x : R) := G.Adj (f i).1 x.1
  Function.Injective f → (∀ i,a i (f (i+1))) →
  ∀ c : R→Fin 7, (∀ i,c (f i)=i) →
  (∀ x i,a i x ↔ i=c x-1∨i=c x+1) →
  (∀ x y,G.Adj x.1 y.1 → c x+1=c y∨c y+1=c x) →
  (∀ i,¬(G.induce {x | ∀ hx : x∈R,c ⟨x,hx⟩=i}).Colorable 2) →
  (∃ x y,c x+1=c y∧¬G.Adj x.1 y.1) →
  let s i := ({x : V | ∃ hx : x∈R,c ⟨x,hx⟩=i} : Set V).ncard
  (∀ i,0<s i) → (∑ i,s i)=R.ncard →
  (∀ i,d v+s (i-1)+s (i+1)+(if s i=1 then 1 else 0)≤(n-1)/2) →
  (∀ r p, (r=d v∧p=d u)∨(r=d u∧p=d v) → ∀ i : Fin 7,
    let h := n/2-r
    let k (j : Fin 7) := (n-1)/2-p-s (j-1)-s (j+1)
    3≤h → h ≤ s i+s (i+2)+s (i+4) →
    n^2<50*(k i+k (i+2)+k (i+4)+(h-3)*((n-1)/2-p-2))) →
  (∀ w : V→ℚ,(∀ x,0≤w x∧w x≤1) → (↑(n/2) : ℚ)≤∑ x,w x →
    (n : ℚ)^2<25*∑ x,∑ y,if G.Adj x y then w x*w y else 0) →
  ∃ S : Set V,n≤2*S.ncard+1∧50*E S≤n^2

set_option maxHeartbeats 3000000 in
theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.H2 := by
  intro hsmall hlarge
  classical
  intro V _ G _ u v
  dsimp only
  intro htf hn hn24 hpart hr hEdges helo hehi hcol hm2 hind hc5 hpair hml hm3 hcomp hdeg hlow
    huv hord hheavy hdu hmax hsum hrlo hrhi hedge htriple hc4 f finj cycle c fixes sides step
    obstruct missing hpos0 htot hcap0 previous cut
  by_cases hn23 : Fintype.card V = 23
  swap
  · exact hlarge V G u v htf (by omega) hpart hr hEdges helo hehi hcol hm2 hind hc5 hpair
      hml hm3 hcomp hdeg hlow huv hord hheavy hdu hmax hsum hrlo hrhi hedge htriple hc4
      f finj cycle c fixes sides step obstruct missing hpos0 htot hcap0 previous cut
  let n := Fintype.card V
  let N := G.neighborSet
  let A := N u
  let B := N v
  let R := Set.univ \ (A ∪ B)
  let a := A.ncard
  let b := B.ncard
  change 23 ≤ n at hn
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
  change n=23 at hn23
  let C (i : Fin 7) := R.toFinset.filter (fun x => ∃ hx : x∈R, c ⟨x,hx⟩=i)
  let s (i : Fin 7) := (C i).card
  have hC (i : Fin 7) (x : V) : x∈C i ↔ ∃ hx : x∈R,c ⟨x,hx⟩=i := by
    simp only [C, Finset.mem_filter, Set.mem_toFinset]
    exact ⟨And.right, fun h => ⟨h.choose,h⟩⟩
  have hlabel (x : R) (i : Fin 7) : x.1∈C i ↔ c x=i := by
    rw [hC]
    exact ⟨fun h => h.choose_spec, fun h => ⟨x.2,h⟩⟩
  have hmem (i : Fin 7) : (f i).1∈C i := (hlabel _ _).2 (fixes _)
  have hpos (i : Fin 7) : 0<s i := Finset.card_pos.mpr ⟨_, hmem i⟩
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
  have hcap (i : Fin 7) : b+s (i-1)+s (i+1)+(if s i=1 then 1 else 0)≤(n-1)/2 := by
    have hh : b+s' (i-1)+s' (i+1)+(if s' i=1 then 1 else 0)≤(n-1)/2 := hcap0 i
    simpa only [hs'] using hh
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
  have mindeg (x : R) : 2 ≤ (N x.1 ∩ R).ncard := by
    let j := c x
    have hne : (f (j-1)).1 ≠ (f (j+1)).1 :=
      fun he => hne7 j (finj (Subtype.ext he))
    have hsub : ({(f (j-1)).1,(f (j+1)).1} : Set V) ⊆ N x.1 ∩ R := by
      intro y hy
      rcases Set.mem_insert_iff.1 hy with rfl | hy
      · exact ⟨((sides x (j-1)).2 (Or.inl rfl)).symm,(f (j-1)).2⟩
      · obtain rfl := Set.mem_singleton_iff.1 hy
        exact ⟨((sides x (j+1)).2 (Or.inr rfl)).symm,(f (j+1)).2⟩
    simpa [Set.ncard_pair hne] using Set.ncard_le_ncard hsub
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
  have rowA (x : R) := row B A v x rfl hd.symm hBR hAR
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
  obtain ⟨x,y,hxy,hmiss⟩ := missing
  let j := c x
  have hyj : c y = j+1 := hxy.symm
  have hxne : x.1 ≠ (f j).1 := by
    intro h
    apply hmiss
    rw [h]
    exact (sides y j).2 (Or.inl (by rw [hyj,add_sub_cancel_right]))
  have hyne : y.1 ≠ (f (j+1)).1 := by
    intro h
    apply hmiss
    rw [h]
    exact ((sides x (j+1)).2 (Or.inr rfl)).symm
  have two (z : R) (i : Fin 7) (hzi : c z=i) (hne : z.1≠(f i).1) : 2≤ s i := by
    have hsub : ({z.1,(f i).1} : Finset V) ⊆ C i := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact (hlabel _ _).2 hzi
      · obtain rfl := Finset.mem_singleton.mp hw
        exact hmem i
    simpa [Finset.card_insert_of_notMem, hne, s] using Finset.card_le_card hsub
  let sr (l : Fin 7) := s (j+l)
  have hsum' : ∑ l,sr l = R.ncard := (Equiv.sum_comp (Equiv.addLeft j) s).trans htotal
  have cap' (l : Fin 7) : b+sr (l-1)+sr (l+1)+(if sr l=1 then 1 else 0)≤(n-1)/2 := by
    simpa only [sr, ← add_sub_assoc, ← add_assoc] using hcap (j+l)
  have hzero : 2 ≤ sr 0 := by simpa only [sr, add_zero] using two x j rfl hxne
  have hz1 : 2≤ sr 1 := two y (j+1) hyj hyne
  have hab : a+b=12 := by omega
  have hprofiles := hsmall a b sr hab hord (by omega) (by omega)
    (fun l => hpos (j+l)) (hsum'.trans (show R.ncard=11 by omega))
    hzero hz1 (fun l => by simpa [hn23] using cap' l)
  let F := A.toFinset
  let K := B.toFinset
  let ca (z : V) := #(F.filter (G.Adj z))
  let cb (z : V) := #(K.filter (G.Adj z))
  let dr (z : V) := (N z ∩ R).ncard
  let E (S : Finset V) := (G.induce (S : Set V)).edgeSet.ncard
  have cost_eq (Q : Finset V) (z : V) :
      #(Q.filter (G.Adj z)) = (N z ∩ (Q : Set V)).ncard := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext w
    simp [N, and_comm]
  have haCost (z : R) : b+ca z.1+dr z.1≤11 := by
    simpa only [ca, cost_eq, F, Set.coe_toFinset, dr, hn23] using rowA z
  have bothCost (z : R) : ca z.1+cb z.1+dr z.1≤(N z.1).ncard := by
    simp only [ca, cb, cost_eq, F, K, Set.coe_toFinset, dr]
    have h : Disjoint (N z.1 ∩ A ∪ N z.1 ∩ B) (N z.1 ∩ R) :=
      ((hAR.union_left hBR).mono_left (Set.union_subset_union Set.inter_subset_right
        Set.inter_subset_right)).mono_right Set.inter_subset_right
    have h' : Disjoint (N z.1 ∩ A) (N z.1 ∩ B) :=
      hd.mono Set.inter_subset_right Set.inter_subset_right
    have hu : (N z.1 ∩ A ∪ N z.1 ∩ B) ∪ N z.1 ∩ R ⊆ N z.1 :=
      Set.union_subset (Set.union_subset Set.inter_subset_left Set.inter_subset_left)
        Set.inter_subset_left
    have hle := Set.ncard_le_ncard hu
    rw [Set.ncard_union_eq h, Set.ncard_union_eq h'] at hle
    exact hle
  have makeCut (Q : Set V) (T : Finset V) (hTQ : (T : Set V)=Q)
      (hQR : Disjoint Q R) (hiQ : G.IsIndepSet Q)
      (S : Finset V) (hSR : (S : Set V) ⊆ R) (hsz : 11 ≤ Q.ncard+S.card)
      (hcst : E S+(∑ z ∈ S,#(T.filter (G.Adj z)))≤10) :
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
    change E S+(∑ z ∈ S,#(T.filter (G.Adj z)))≤10 at hcst
    refine ⟨↑(S∪T),?_,?_⟩
    · rw [Set.ncard_coe_finset, Finset.card_union_of_disjoint hT]
      have htcard : T.card = Q.ncard := (Set.ncard_coe_finset T).symm.trans (congrArg Set.ncard hTQ)
      omega
    · change 50*E (S∪T)≤n^2
      rw [hn23]
      omega
  let fr (l : Fin 7) := f (j+l)
  let d (l : Fin 7) := sr (l-1)+sr (l+1)
  have hrep (l : Fin 7) : dr (fr l).1=d l := by
    simpa [fr, d, sr, dr, add_assoc, add_sub_assoc] using repdeg (j+l)
  have hsmallCut (k : Fin 7) (z : R) (hz : c z=j+k)
      (hne : z.1≠(fr k).1) (I : Finset (Option (Fin 7))) (hsize : a+I.card=11)
      (hadj : ∃ t ∈ I, ∃ w ∈ I, t≠w ∧
        (t.getD k+1=w.getD k∨w.getD k+1=t.getD k))
      (hval : let label (t : Option (Fin 7)) := t.getD k
        let wt (t : Option (Fin 7)) := t.elim 2 d
        let edges := ∑ t ∈ I, ∑ w ∈ I, if label t+1=label w∨label w+1=label t then 1 else 0
        if a=5 then 28+edges≤2*(∑ t ∈ I, wt t) else 12+edges≤∑ t ∈ I, wt t) :
      ∃ Z : Set V,n≤2*Z.ncard+1∧50*(G.induce Z).edgeSet.ncard≤n^2 := by
    let label (t : Option (Fin 7)) := t.getD k
    let wt (t : Option (Fin 7)) := t.elim 2 d
    let g₀ (t : Option (Fin 7)) : R := t.elim z fr
    have hlabelg (t) : c (g₀ t)=j+label t := by
      cases t <;> simp [g₀,label,fr,hz,fixes]
    have gne (l : Fin 7) : z.1≠(fr l).1 := by
      intro he
      have hp : c z=c (fr l) := congrArg c (Subtype.ext he)
      rw [hz, show c (fr l)=j+l from fixes _] at hp
      exact hne (by simpa [add_left_cancel hp] using he)
    let g : Option (Fin 7) ↪ V := ⟨fun t => (g₀ t).1, by
      intro t w he
      cases t <;> cases w
      · rfl
      · exact (gne _ he).elim
      · exact (gne _ he.symm).elim
      · exact congrArg some (add_left_cancel (finj (Subtype.ext he)))⟩
    have hcycle (t w : Option (Fin 7)) :
        G.Adj (g t) (g w) ↔ label t+1=label w∨label w+1=label t := by
      have hstep (u v : Fin 7) : (u=v-1∨u=v+1) ↔ u+1=v∨v+1=u := by
        decide +revert
      have hside (l : Fin 7) (w : Option (Fin 7)) :
          G.Adj (fr l).1 (g w) ↔ l+1=label w∨label w+1=l := by
        change G.Adj (f (j+l)).1 (g₀ w).1 ↔ _
        rw [sides, hlabelg, hstep]
        simp only [add_assoc, add_right_inj]
      cases t with
      | some t => exact hside t w
      | none =>
        cases w with
        | some w =>
          exact (G.adj_comm _ _).trans ((hside w none).trans or_comm)
        | none =>
          have hne' : ∀ l : Fin 7, ¬(l+1=l∨l+1=l) := by decide
          exact iff_of_false (G.loopless.irrefl _) (hne' k)
    let S := I.map g
    have hSR : (S : Set V) ⊆ R := by
      intro w hw
      obtain ⟨t,_,rfl⟩ := Finset.mem_map.1 hw
      exact (g₀ t).2
    have hE : 2*E S = ∑ t ∈ I, ∑ w ∈ I,
        if label t+1=label w∨label w+1=label t then 1 else 0 := by
      rw [two_mul_induce_edgeSet_ncard G S, crossEdges_eq_sum_ite]
      simp only [S, Finset.sum_map, hcycle]
    have hwts (t) : wt t≤dr (g t) := by
      cases t with
      | none => exact mindeg z
      | some l => exact (hrep l).ge
    have hhcard : S.card = I.card := Finset.card_map _
    change (if a=5 then 28+(∑ t ∈ I, ∑ w ∈ I,
        if label t+1=label w∨label w+1=label t then 1 else 0)≤2*(∑ t ∈ I, wt t)
      else 12+(∑ t ∈ I, ∑ w ∈ I,
        if label t+1=label w∨label w+1=label t then 1 else 0)≤∑ t ∈ I, wt t) at hval
    rw [← hE] at hval
    have hIA := G.isIndepSet_neighborSet_of_triangleFree htf u
    have hIB := G.isIndepSet_neighborSet_of_triangleFree htf v
    rcases (show (a=5∧b=7)∨(a=6∧b=6) by omega) with ⟨ha,hb'⟩ | ⟨ha,hb'⟩
    · rw [if_pos ha] at hval
      have hrow : (∑ t ∈ I, (ca (g t)+wt t))≤I.card*4 := by
        calc
          _ ≤ ∑ _t ∈ I, (4 : ℕ) := Finset.sum_le_sum fun t _ => by
            have hh := haCost (g₀ t)
            change b+ca (g t)+dr (g t)≤11 at hh
            have hw := hwts t
            omega
          _ = _ := by simp
      rw [Finset.sum_add_distrib] at hrow
      have hcost : E S+(∑ z ∈ S, ca z)≤10 := by
        simp only [S, Finset.sum_map] at hval ⊢
        omega
      exact makeCut A F (Set.coe_toFinset A) hAR hIA S hSR
        (by change 11≤a+S.card; omega) hcost
    · rw [if_neg (show a≠5 by omega)] at hval
      let val (t : Option (Fin 7)) := ca (g t)+cb (g t)+wt t
      have hvalDeg (t) : val t≤(N (g t)).ncard :=
        (Nat.add_le_add_left (hwts t) _).trans (bothCost (g₀ t))
      have hval7 (t) : val t≤7 := by
        have hh : 200*(N (g t)).ncard<69*n := hdeg (g t)
        have hv := hvalDeg t
        omega
      obtain ⟨t,ht,w,hw,htw,hwc⟩ := hadj
      have htw' : w∈I.erase t := Finset.mem_erase.2 ⟨htw.symm,hw⟩
      have htw12 : val t+val w≤12 := by
        have hh := hmax (g t) (g w) ((hcycle t w).2 hwc)
        change (N (g t)).ncard+(N (g w)).ncard≤a+b at hh
        exact (Nat.add_le_add (hvalDeg t) (hvalDeg w)).trans (hh.trans_eq hab)
      have hrest : (I.erase t |>.erase w).card=3 := by
        rw [Finset.card_erase_of_mem htw',Finset.card_erase_of_mem ht]
        omega
      have hcst : (∑ x ∈ (I.erase t |>.erase w),val x)≤21 := by
        calc
          _ ≤ ∑ _x ∈ (I.erase t |>.erase w), (7:ℕ) :=
            Finset.sum_le_sum fun x _ => hval7 x
          _ = _ := by simp [hrest]
      have hew := Finset.sum_erase_add (I.erase t) val htw'
      have het := Finset.sum_erase_add I val ht
      have hrow : (∑ x ∈ I, val x)≤33 := by omega
      simp only [val, Finset.sum_add_distrib] at hrow
      have hc : (E S+(∑ z ∈ S, ca z)≤10)∨(E S+(∑ z ∈ S, cb z)≤10) := by
        simp only [S, Finset.sum_map] at hval ⊢
        omega
      exact hc.elim
        (makeCut A F (Set.coe_toFinset A) hAR hIA S hSR (by change 11≤a+S.card; omega))
        (makeCut B K (Set.coe_toFinset B) hBR hIB S hSR (by change 11≤b+S.card; omega))
  have hx : c x=j+0 := by simp [j]
  have hx' : x.1≠(fr 0).1 := by simpa [fr] using hxne
  have hy : c y=j+1 := hyj
  have hy' : y.1≠(fr 1).1 := hyne
  change (a=5 ∧ 16≤d 0+d 1+d 2+d 4+d 5) ∨
    (a=6 ∧ (12≤d 0+d 2+d 3+d 5 ∨ 14≤d 1+d 2+d 4+d 6)) at hprofiles
  rcases hprofiles with ⟨ha,h⟩ | ⟨ha,h|h⟩
  · let I : Finset (Option (Fin 7)) := {some 0, some 1, some 2, some 4, some 5, none}
    have hcard : I.card=6 := by decide
    refine hsmallCut 0 x hx hx' I (by omega) (by decide) ?_
    have he : (∑ t ∈ I, ∑ w ∈ I,
        if t.getD 0+1=w.getD 0∨w.getD 0+1=t.getD 0 then 1 else 0)=(8:ℕ) := by
      decide
    dsimp only
    rw [he]
    have hw : (∑ t ∈ I, t.elim 2 d) = 2+d 0+d 1+d 2+d 4+d 5 := by
      unfold I
      simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton, Option.elim]
      omega
    rw [hw]
    simp [ha]
    omega
  · let I : Finset (Option (Fin 7)) := {some 0, some 2, some 3, some 5, none}
    have hcard : I.card=5 := by decide
    refine hsmallCut 0 x hx hx' I (by omega) (by decide) ?_
    have he : (∑ t ∈ I, ∑ w ∈ I,
        if t.getD 0+1=w.getD 0∨w.getD 0+1=t.getD 0 then 1 else 0)=(2:ℕ) := by
      decide
    dsimp only
    rw [he]
    have hw : (∑ t ∈ I, t.elim 2 d) = 2+d 0+d 2+d 3+d 5 := by
      unfold I
      simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton, Option.elim]
      omega
    rw [hw]
    simp [ha]
    omega
  · let I : Finset (Option (Fin 7)) := {some 1, some 2, some 4, some 6, none}
    have hcard : I.card=5 := by decide
    refine hsmallCut 1 y hy hy' I (by omega) (by decide) ?_
    have he : (∑ t ∈ I, ∑ w ∈ I,
        if t.getD 1+1=w.getD 1∨w.getD 1+1=t.getD 1 then 1 else 0)=(4:ℕ) := by
      decide
    dsimp only
    rw [he]
    have hw : (∑ t ∈ I, t.elim 2 d) = 2+d 1+d 2+d 4+d 6 := by
      unfold I
      simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton, Option.elim]
      omega
    rw [hw]
    simp [ha]
    omega

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1
