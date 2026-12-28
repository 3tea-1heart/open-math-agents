import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1

/-!
The two endpoint nonedge bounds cap each residual degree in terms of its cycle class.
A vertex of degree below one quarter of the graph lies either in the residual cycle
or in the endpoint neighborhoods. In the residual case it has at least two neighbors
outside the cycle.
-/

open Finset
open scoped BigOperators

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1


private theorem residualNcard {V : Type} [Fintype V] (G : SimpleGraph V)
    (R : Set V) (x : R) :
    ((G.induce R).neighborSet x).ncard = (G.neighborSet x.1 ∩ R).ncard := by
  classical
  apply Set.ncard_congr (fun y _ => y.1)
  · intro y hy
    exact ⟨hy, y.2⟩
  · intro y hy z hz h
    exact Subtype.ext h
  · intro y hy
    exact ⟨⟨y,hy.2⟩,hy.1,rfl⟩

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V),
  let n := Fintype.card V
  let e := G.edgeSet.ncard
  let N := G.neighborSet
  let d x := (N x).ncard
  let t := ∑ x,d x^2
  let E (S : Set V) := (G.induce S).edgeSet.ncard
  let R := Set.univ \ (N u∪N v)
  G.CliqueFree 3 → 12≤n → 197*n^2<2000*e → 9*e≤n^2 → ¬G.Colorable 4 →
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
  ∀ c : R→Fin 7, let s i := Nat.card {x : R // c x=i}
  Function.Surjective c →
  (∀ x y,G.Adj x.1 y.1 ↔ c x+1=c y∨c y+1=c x) →
  (∀ i,¬(G.induce {x | ∀ hx : x∈R,c ⟨x,hx⟩=i}).Colorable 2) →
  E R=(∑ i,s i*s (i+1)) →
  (∀ x : R,((G.induce R).neighborSet x).ncard=s (c x+1)+s (c x-1)) →
  (∑ i,s i)=R.ncard →
  (∀ x : V,∃ i,∀ y : R,G.Adj x y.1 → c y=i∨c y=i+2∨c y=i+4) →
  (∀ i,2*(d v+s i+s (i+2)+s (i+4))+1<n) →
  let m (x : R) := (∃ a,G.Adj u a∧G.Adj x.1 a) ∧ (∃ b,G.Adj v b∧G.Adj x.1 b)
  (∀ i,∃ x,c x=i∧m x) →
  (∀ x,m x) →
  (∀ x : R,(N x.1∩N u).ncard+s (c x+1)+s (c x-1)+d v≤(n-1)/2 ∧
    (N x.1∩N v).ncard+s (c x+1)+s (c x-1)+d u≤(n-1)/2) →
  (∀ x : R,d x.1+s (c x+1)+s (c x-1)+d u+d v≤2*((n-1)/2)) →
  (∃ x : R,4*d x.1<n ∧ s (c x+1)+s (c x-1)+2≤d x.1) →
  (∀ w : V→ℚ,(∀ x,0≤w x∧w x≤1) → (↑(n/2) : ℚ)≤∑ x,w x →
    (n : ℚ)^2<25*∑ x,∑ y,if G.Adj x y then w x*w y else 0) →
  ∃ S : Set V,n≤2*S.ncard+1∧50*E S≤n^2

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V),
  let n := Fintype.card V
  let e := G.edgeSet.ncard
  let N := G.neighborSet
  let d x := (N x).ncard
  let t := ∑ x,d x^2
  let E (S : Set V) := (G.induce S).edgeSet.ncard
  let R := Set.univ \ (N u∪N v)
  G.CliqueFree 3 → 12≤n → 197*n^2<2000*e → 9*e≤n^2 → ¬G.Colorable 4 →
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
  ∀ c : R→Fin 7, let s i := Nat.card {x : R // c x=i}
  Function.Surjective c →
  (∀ x y,G.Adj x.1 y.1 ↔ c x+1=c y∨c y+1=c x) →
  (∀ i,¬(G.induce {x | ∀ hx : x∈R,c ⟨x,hx⟩=i}).Colorable 2) →
  E R=(∑ i,s i*s (i+1)) →
  (∀ x : R,((G.induce R).neighborSet x).ncard=s (c x+1)+s (c x-1)) →
  (∑ i,s i)=R.ncard →
  (∀ x : V,∃ i,∀ y : R,G.Adj x y.1 → c y=i∨c y=i+2∨c y=i+4) →
  (∀ i,2*(d v+s i+s (i+2)+s (i+4))+1<n) →
  let m (x : R) := (∃ a,G.Adj u a∧G.Adj x.1 a) ∧ (∃ b,G.Adj v b∧G.Adj x.1 b)
  (∀ i,∃ x,c x=i∧m x) →
  (∀ x,m x) →
  (∀ x : R,(N x.1∩N u).ncard+s (c x+1)+s (c x-1)+d v≤(n-1)/2 ∧
    (N x.1∩N v).ncard+s (c x+1)+s (c x-1)+d u≤(n-1)/2) →
  (∀ x : R,d x.1+s (c x+1)+s (c x-1)+d u+d v≤2*((n-1)/2)) →
  (∀ x : R,n≤4*d x.1) → (∃ x∈N u∪N v,4*d x<n) →
  (∀ w : V→ℚ,(∀ x,0≤w x∧w x≤1) → (↑(n/2) : ℚ)≤∑ x,w x →
    (n : ℚ)^2<25*∑ x,∑ y,if G.Adj x y then w x*w y else 0) →
  ∃ S : Set V,n≤2*S.ncard+1∧50*E S≤n^2

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro low high V _ G _ u v
  dsimp only
  intro htf hn helo hehi hcol hm2 hind hc5 hpair hml hm3 hcomp hdeg hlow
    huv hord hheavy hdu hmax hsum hrlo hrhi hedge htriple hc4 c hsurj hc hobs hs hd hz
    hprofile hshort hm hall hcut
  classical
  let n := Fintype.card V
  let N := G.neighborSet
  let d (x : V) := (N x).ncard
  let R := Set.univ \ (N u ∪ N v)
  let s (i : Fin 7) := Nat.card {x : R // c x=i}
  have hdis : Disjoint (N u) (N v) := by
    rw [Set.disjoint_left]
    intro a hau hav
    exact (G.isIndepSet_neighborSet_of_triangleFree htf u) huv hau
      hav.ne hav
  have hsplit (x : V) : (N x ∩ N u).ncard + (N x ∩ N v).ncard +
      (N x ∩ R).ncard = d x := by
    have h := Set.ncard_inter_add_ncard_sdiff_eq_ncard (N x) (N u ∪ N v)
    rw [Set.inter_union_distrib_left, Set.ncard_union_eq
      (hdis.mono Set.inter_subset_right Set.inter_subset_right)] at h
    have hset : N x ∩ R = N x \ (N u ∪ N v) := by ext y; simp [R]
    rwa [hset]
  have hcounts (x : R) :
      (N x.1 ∩ N u).ncard + s (c x+1) + s (c x-1) + (N v).ncard ≤ (n-1)/2 ∧
      (N x.1 ∩ N v).ncard + s (c x+1) + s (c x-1) + (N u).ncard ≤ (n-1)/2 := by
    have hu : 2*(N x.1 ∪ N u).ncard<n := hpair x.1 u (fun h => x.2.2 (Or.inl h.symm))
    have hv : 2*(N x.1 ∪ N v).ncard<n := hpair x.1 v (fun h => x.2.2 (Or.inr h.symm))
    have hu' : (N x.1 ∪ N u).ncard ≤ (n-1)/2 := by omega
    have hv' : (N x.1 ∪ N v).ncard ≤ (n-1)/2 := by omega
    have hcu := Set.ncard_union_add_ncard_inter (N x.1) (N u)
    have hcv := Set.ncard_union_add_ncard_inter (N x.1) (N v)
    have hcr : (N x.1 ∩ R).ncard = s (c x+1)+s (c x-1) :=
      (residualNcard G R x).symm.trans (hd x)
    have hsum' : (N x.1 ∩ N u).ncard + (N x.1 ∩ N v).ncard + (N x.1 ∩ R).ncard =
      (N x.1).ncard := hsplit x.1
    constructor <;> omega
  have hcap (x : R) : d x.1+s (c x+1)+s (c x-1)+d u+d v≤2*((n-1)/2) := by
    obtain ⟨hu,hv⟩ := hcounts x
    have hcr : (N x.1 ∩ R).ncard = s (c x+1)+s (c x-1) :=
      (residualNcard G R x).symm.trans (hd x)
    have hsum' : (N x.1 ∩ N u).ncard + (N x.1 ∩ N v).ncard + (N x.1 ∩ R).ncard =
      (N x.1).ncard := hsplit x.1
    change (N x.1).ncard + s (c x+1) + s (c x-1) +
      (N u).ncard + (N v).ncard ≤ 2*((n-1)/2)
    omega
  by_cases h : ∃ x : R,4*d x.1<n
  · obtain ⟨x,hx⟩ := h
    obtain ⟨⟨a,hua,hxa⟩,⟨b,hvb,hxb⟩⟩ := hall x
    have ha : 1 ≤ (N x.1 ∩ N u).ncard := by
      simpa using Set.ncard_le_ncard (show {a} ⊆ N x.1 ∩ N u from
        Set.singleton_subset_iff.mpr ⟨hxa,hua⟩)
    have hb : 1 ≤ (N x.1 ∩ N v).ncard := by
      simpa using Set.ncard_le_ncard (show {b} ⊆ N x.1 ∩ N v from
        Set.singleton_subset_iff.mpr ⟨hxb,hvb⟩)
    have hcr : (N x.1 ∩ R).ncard = s (c x+1)+s (c x-1) :=
      (residualNcard G R x).symm.trans (hd x)
    have hsum' := hsplit x.1
    have hx' : s (c x+1)+s (c x-1)+2≤d x.1 := by omega
    exact low V G u v htf hn helo hehi hcol hm2 hind hc5 hpair hml hm3 hcomp hdeg hlow
      huv hord hheavy hdu hmax hsum hrlo hrhi hedge htriple hc4 c hsurj hc hobs hs hd hz
      hprofile hshort hm hall hcounts hcap ⟨x,hx,hx'⟩ hcut
  · have hr (x : R) : n ≤ 4*d x.1 := Nat.le_of_not_gt fun hx => h ⟨x,hx⟩
    obtain ⟨x,hx⟩ := hlow
    have hxn : x ∈ N u ∪ N v := by
      by_contra hnx
      exact h ⟨⟨x,Set.mem_univ x,hnx⟩,hx⟩
    exact high V G u v htf hn helo hehi hcol hm2 hind hc5 hpair hml hm3 hcomp hdeg ⟨x,hx⟩
      huv hord hheavy hdu hmax hsum hrlo hrhi hedge htriple hc4 c hsurj hc hobs hs hd hz
      hprofile hshort hm hall hcounts hcap hr ⟨x,hxn,hx⟩ hcut

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
