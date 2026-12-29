import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1

/-!
An adjacent pair that meets the same residual triple has no contacts
in the other four classes. Fix such a pair and split at the degree
sum needed for its two disjoint neighborhoods to cover half the graph.
-/

open Finset
open scoped BigOperators

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1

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
  ∀ f : Fin 7 → R, let a i (x : R) := G.Adj (f i).1 x.1
  Function.Injective f → (∀ i,a i (f (i+1))) →
  ∀ c : R→Fin 7, (∀ i,c (f i)=i) →
  (∀ x i,a i x ↔ i=c x-1∨i=c x+1) →
  (∀ x y,G.Adj x.1 y.1 → c x+1=c y∨c y+1=c x) →
  (∀ i,¬(G.induce {x | ∀ hx : x∈R,c ⟨x,hx⟩=i}).Colorable 2) →
  let P z i := ∃ x : R,c x=i ∧ G.Adj x.1 z
  let T z i := P z i ∧ P z (i+3) ∧ P z (i+5)
  (∃ (x y : R), c x+1=c y ∧ ¬G.Adj x.1 y.1 ∧ 2*(d x.1+d y.1)<n) →
  (∀ (x y : R), c x+1=c y → Disjoint (N x.1) (N y.1)) →
  (∀ i,(∃ z,G.Adj u z ∧ T z i) ∧ (∃ z,G.Adj v z ∧ T z i)) →
  ∀ (i : Fin 7) (z w : V), G.Adj u z → G.Adj v w → G.Adj z w →
  (∀ j,P z j ↔ j=i∨j=i+3∨j=i+5) → (∀ j,P w j ↔ P z j) →
  n≤2*(d z+d w) →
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
  ∀ f : Fin 7 → R, let a i (x : R) := G.Adj (f i).1 x.1
  Function.Injective f → (∀ i,a i (f (i+1))) →
  ∀ c : R→Fin 7, (∀ i,c (f i)=i) →
  (∀ x i,a i x ↔ i=c x-1∨i=c x+1) →
  (∀ x y,G.Adj x.1 y.1 → c x+1=c y∨c y+1=c x) →
  (∀ i,¬(G.induce {x | ∀ hx : x∈R,c ⟨x,hx⟩=i}).Colorable 2) →
  let P z i := ∃ x : R,c x=i ∧ G.Adj x.1 z
  let T z i := P z i ∧ P z (i+3) ∧ P z (i+5)
  (∃ (x y : R), c x+1=c y ∧ ¬G.Adj x.1 y.1 ∧ 2*(d x.1+d y.1)<n) →
  (∀ (x y : R), c x+1=c y → Disjoint (N x.1) (N y.1)) →
  (∀ i,(∃ z,G.Adj u z ∧ T z i) ∧ (∃ z,G.Adj v z ∧ T z i)) →
  ∀ (i : Fin 7) (z w : V), G.Adj u z → G.Adj v w → G.Adj z w →
  (∀ j,P z j ↔ j=i∨j=i+3∨j=i+5) → (∀ j,P w j ↔ P z j) →
  2*(d z+d w)<n →
  (∀ w : V→ℚ,(∀ x,0≤w x∧w x≤1) → (↑(n/2) : ℚ)≤∑ x,w x →
    (n : ℚ)^2<25*∑ x,∑ y,if G.Adj x y then w x*w y else 0) →
  ∃ S : Set V,n≤2*S.ncard+1∧50*E S≤n^2

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro large small V _ G _ u v
  dsimp only
  intro htf hn helo hehi hcol hm2 hind hc5 hpair hml hm3 hcomp hdeg hlow
    huv hord hheavy hdu hmax hsum hrlo hrhi hedge htriple hc4 f finj cycle c fixes sides step
    obstruct missing disjoint both joined cut
  obtain ⟨i,z,w,huz,hvw,hz,hw,hzw⟩ := joined
  have incompatible : ∀ (i j : Fin 7), (j+1≠i ∧ i+1≠j) →
      (j+1≠i+3 ∧ i+3+1≠j) → (j+1≠i+5 ∧ i+5+1≠j) →
      j=i ∨ j=i+3 ∨ j=i+5 := by decide
  have contacts (s : V) : ((∃ x,c x=i ∧ G.Adj x.1 s) ∧
      (∃ x,c x=i+3 ∧ G.Adj x.1 s) ∧ (∃ x,c x=i+5 ∧ G.Adj x.1 s)) →
      ∀ j,(∃ x,c x=j ∧ G.Adj x.1 s) ↔ j=i ∨ j=i+3 ∨ j=i+5 := by
    rintro ⟨h₀,h₃,h₅⟩ j
    constructor
    · rintro ⟨x,hx,hxs⟩
      have separated (k : Fin 7) (hit : ∃ y,c y=k ∧ G.Adj y.1 s) :
          j+1≠k ∧ k+1≠j := by
        obtain ⟨y,hy,hys⟩ := hit
        constructor
        · intro e
          exact Set.disjoint_left.1 (disjoint x y (by rw [hx,hy,e])) hxs hys
        · intro e
          exact Set.disjoint_left.1 (disjoint y x (by rw [hx,hy,e])) hys hxs
      exact incompatible i j (separated i h₀) (separated (i+3) h₃) (separated (i+5) h₅)
    · rintro (rfl | rfl | rfl)
      · exact h₀
      · exact h₃
      · exact h₅
  have same j := (contacts w hw j).trans (contacts z hz j).symm
  by_cases hl : Fintype.card V ≤ 2*((G.neighborSet z).ncard+(G.neighborSet w).ncard)
  · exact large V G u v htf hn helo hehi hcol hm2 hind hc5 hpair hml hm3 hcomp hdeg hlow
      huv hord hheavy hdu hmax hsum hrlo hrhi hedge htriple hc4 f finj cycle c fixes sides step
      obstruct missing disjoint both i z w huz hvw hzw (contacts z hz) same hl cut
  · exact small V G u v htf hn helo hehi hcol hm2 hind hc5 hpair hml hm3 hcomp hdeg hlow
      huv hord hheavy hdu hmax hsum hrlo hrhi hedge htriple hc4 f finj cycle c fixes sides step
      obstruct missing disjoint both i z w huz hvw hzw (contacts z hz) same (Nat.lt_of_not_ge hl) cut

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
