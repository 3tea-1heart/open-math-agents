import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1

/-!
For two residual vertices two classes apart, the union of their residual
neighborhoods consists of three full classes. Subtract those classes from the
nonedge union bound. Split on whether the smaller root neighborhood can also
fill a half with three independent classes.
-/

open Finset
open scoped BigOperators

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1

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
  (∃ i,n≤2*(d v+s i+s (i+2)+s (i+4))+1) →
  (∃ i,n≤2*(d u+s i+s (i+2)+s (i+4))+1) →
  (∀ i (x y : R),c x=i+1 → c y=i+3 →
    2*(((N x.1∪N y.1)\R).ncard+s i+s (i+2)+s (i+4))<n) →
  (∀ (x : R) a,a=u∨a=v →
    2*(d a+((N x.1\R)\N a).ncard+s (c x+1)+s (c x-1))<n) →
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
  (∃ i,n≤2*(d v+s i+s (i+2)+s (i+4))+1) →
  (∀ i,2*(d u+s i+s (i+2)+s (i+4))+1<n) →
  (∀ i (x y : R),c x=i+1 → c y=i+3 →
    2*(((N x.1∪N y.1)\R).ncard+s i+s (i+2)+s (i+4))<n) →
  (∀ (x : R) a,a=u∨a=v →
    2*(d a+((N x.1\R)\N a).ncard+s (c x+1)+s (c x-1))<n) →
  (∀ w : V→ℚ,(∀ x,0≤w x∧w x≤1) → (↑(n/2) : ℚ)≤∑ x,w x →
    (n : ℚ)^2<25*∑ x,∑ y,if G.Adj x y then w x*w y else 0) →
  ∃ S : Set V,n≤2*S.ncard+1∧50*E S≤n^2

section ResidualCounts

private lemma residual_pair_count {V : Type} [Fintype V] (G : SimpleGraph V)
    (R : Set V) (c : R → Fin 7)
    (hc : ∀ x y, G.Adj x.1 y.1 ↔ c x+1=c y ∨ c y+1=c x)
    (i : Fin 7) (x y : R) (hx : c x=i+1) (hy : c y=i+3) :
    ((G.neighborSet x.1 ∪ G.neighborSet y.1) ∩ R).ncard =
      Nat.card {z : R // c z=i} + Nat.card {z : R // c z=i+2} +
      Nat.card {z : R // c z=i+4} := by
  let C (j : Fin 7) : Set R := {z | c z=j}
  have h₁ : Disjoint (C i) (C (i+2)) := by
    apply Set.disjoint_left.mpr
    intro z hz ht
    exact (by decide : ∀ j : Fin 7, j ≠ j+2) i (hz.symm.trans ht)
  have h₂ : Disjoint (C i ∪ C (i+2)) (C (i+4)) := by
    apply Set.disjoint_left.mpr
    intro z hz ht
    rcases hz with hz | hz
    · exact (by decide : ∀ j : Fin 7, j ≠ j+4) i (hz.symm.trans ht)
    · exact (by decide : ∀ j : Fin 7, j+2 ≠ j+4) i (hz.symm.trans ht)
  have hcolors (j k : Fin 7) :
      ((j+1)+1=k ∨ k+1=j+1) ∨ ((j+3)+1=k ∨ k+1=j+3) ↔
        (k=j ∨ k=j+2) ∨ k=j+4 := by decide +revert
  have he :
      Subtype.val '' (C i ∪ C (i+2) ∪ C (i+4)) =
        (G.neighborSet x.1 ∪ G.neighborSet y.1) ∩ R := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨?_, w.property⟩
      simpa only [Set.mem_union, C, Set.mem_ofPred_eq, SimpleGraph.mem_neighborSet, hc, hx, hy, hcolors] using hw
    · rintro ⟨hz, hr⟩
      refine ⟨⟨z,hr⟩, ?_, rfl⟩
      change G.Adj x.1 (⟨z,hr⟩ : R).1 ∨ G.Adj y.1 (⟨z,hr⟩ : R).1 at hz
      rw [hc x ⟨z,hr⟩, hc y ⟨z,hr⟩, hx, hy, hcolors] at hz
      exact hz
  rw [← he, Set.ncard_image_of_injective _ Subtype.val_injective,
    Set.ncard_union_eq h₂, Set.ncard_union_eq h₁]
  rfl

end ResidualCounts

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro hboth hvonly V _ G _ u v
  dsimp only
  intro htf hn helo hehi hcol hm2 hind hc5 hpair hml hm3 hcomp hdeg hlow
    huv hord hheavy hdu hmax hsum hrlo hrhi hedge htriple hc4
    c surj hc obs he hrdeg hsize hprofile hv cut
  classical
  let N := G.neighborSet
  let R := Set.univ \ (N u ∪ N v)
  let s (i : Fin 7) := Nat.card {x : R // c x=i}
  have pair_cap (i : Fin 7) (x y : R) (hx : c x=i+1) (hy : c y=i+3) :
      2*(((N x.1∪N y.1)\R).ncard+s i+s (i+2)+s (i+4)) < Fintype.card V := by
    have hbad : ¬((i+1)+1=i+3 ∨ (i+3)+1=i+1) :=
      (by decide : ∀ j : Fin 7, ¬((j+1)+1=j+3 ∨ (j+3)+1=j+1)) i
    have hnon : ¬G.Adj x.1 y.1 := by
      rw [hc, hx, hy]
      exact hbad
    have h := hpair x.1 y.1 hnon
    have hsplit := Set.ncard_inter_add_ncard_sdiff_eq_ncard (N x.1 ∪ N y.1) R
    have hcount := residual_pair_count G R c hc i x y hx hy
    change ((N x.1 ∪ N y.1) ∩ R).ncard = s i + s (i+2) + s (i+4) at hcount
    rw [hcount] at hsplit
    change 2*(N x.1∪N y.1).ncard < Fintype.card V at h
    omega
  have root_cap (x : R) (a : V) (ha : a=u∨a=v) :
      2*((N a).ncard+((N x.1\R)\N a).ncard+s (c x+1)+s (c x-1)) <
        Fintype.card V := by
    have hx : x.1 ∉ N u ∪ N v := x.property.2
    have hdis : Disjoint (N a) R := by
      apply Set.disjoint_left.mpr
      intro z hz hzR
      rcases ha with rfl | rfl
      · exact hzR.2 (Or.inl hz)
      · exact hzR.2 (Or.inr hz)
    have hnon : ¬G.Adj a x.1 := by
      intro h
      rcases ha with rfl | rfl
      · exact hx (Or.inl h)
      · exact hx (Or.inr h)
    have h := hpair a x.1 hnon
    have hh : (N a ∪ N x.1) ∩ R = N x.1 ∩ R := by
      ext z
      constructor
      · rintro ⟨hz|hz, hzR⟩
        · exact (Set.disjoint_left.mp hdis hz hzR).elim
        · exact ⟨hz,hzR⟩
      · rintro ⟨hz,hzR⟩
        exact ⟨Or.inr hz,hzR⟩
    have hsplit := Set.ncard_inter_add_ncard_sdiff_eq_ncard (N a ∪ N x.1) R
    have himage :
        Subtype.val '' (G.induce R).neighborSet x = N x.1 ∩ R := by
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨hw,w.property⟩
      · rintro ⟨hz,hzR⟩
        exact ⟨⟨z,hzR⟩,hz,rfl⟩
    have hcount := hrdeg x
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himage] at hcount
    have hout : (N a ∪ N x.1) \ R = N a ∪ ((N x.1 \ R) \ N a) := by
      ext z
      have hd (hz : z∈N a) : z∉R := fun hr => Set.disjoint_left.mp hdis hz hr
      by_cases hz : z∈N a <;> simp [hz, hd]
    have hd' : Disjoint (N a) ((N x.1 \ R) \ N a) := by
      exact Set.disjoint_left.mpr fun _ hz ht => ht.2 hz
    rw [hh, hout, Set.ncard_union_eq hd'] at hsplit
    change 2*(N a∪N x.1).ncard < Fintype.card V at h
    change _ = s (c x+1) + s (c x-1) at hcount
    omega
  by_cases hu : ∃ i, Fintype.card V ≤ 2*((N u).ncard+s i+s (i+2)+s (i+4))+1
  · exact hboth V G u v htf hn helo hehi hcol hm2 hind hc5 hpair hml hm3 hcomp hdeg hlow
      huv hord hheavy hdu hmax hsum hrlo hrhi hedge htriple hc4
      c surj hc obs he hrdeg hsize hprofile hv hu pair_cap root_cap cut
  · push Not at hu
    exact hvonly V G u v htf hn helo hehi hcol hm2 hind hc5 hpair hml hm3 hcomp hdeg hlow
      huv hord hheavy hdu hmax hsum hrlo hrhi hedge htriple hc4
      c surj hc obs he hrdeg hsize hprofile hv hu pair_cap root_cap cut

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
