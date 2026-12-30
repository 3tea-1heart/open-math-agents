import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! A cycle class whose union with the root neighborhoods is not bipartite contains a vertex touching both neighborhoods. -/

open Finset
open scoped BigOperators

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) (A B T U : Set V),
    G.IsIndepSet A → G.IsIndepSet B → G.IsIndepSet T → U ⊆ A ∪ B ∪ T →
    ¬(G.induce U).Colorable 2 →
    ∃ x ∈ T, (G.neighborSet x ∩ A).Nonempty ∧ (G.neighborSet x ∩ B).Nonempty

def H2 : Prop :=
  ∀ (V:Type) [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (u v:V),
  let n:=Fintype.card V
  let m:=(n-1)/2
  let h:=n/2
  let e:=G.edgeSet.ncard
  let N:=G.neighborSet
  let d x:=(N x).ncard
  let t:=∑ x,d x^2
  let E (S:Set V):=(G.induce S).edgeSet.ncard
  let R:=Set.univ \ (N u∪N v)
  let r:=R.ncard
  G.CliqueFree 3→27≤n→d u+d v+r=n→11≤r→2*r≤E R+7→197*n^2<2000*e→9*e≤n^2→¬G.Colorable 4→
  11240*t+931*n^3<14163*n*e→
  (∀ I,G.IsIndepSet I→8*I.ncard<3*n)→
  (¬∃ c:V→Fin 5,∀ x y,G.Adj x y→c x+1=c y∨c y+1=c x)→
  (∀ x y,¬G.Adj x y→2*(N x∪N y).ncard<n)→
  10*n*e<6*t+n^3→3*n*t+8*e^2<2*n^2*e+6*(∑ x,d x^3)→
  (∀ x,4*E (Set.univ \ N x)<(n-1-d x)*(n-2*d x))→(∀ x,200*d x<69*n)→(∃ x,4*d x<n)→
  G.Adj u v→d u≤d v→n<2*(d u+d v)→93*n<500*d u→
  (∀ x y,G.Adj x y→d x+d y≤d u+d v)→8*(d u+d v)<5*n→
  3*n^2<500*E R→250*E R<11*n^2→
  (∃ x y,G.Adj x y∧2*(d x+d y)<n)→
  (∃ x y z,¬G.Adj x y∧¬G.Adj x z∧¬G.Adj y z∧n≤2*(N x∪N y∪N z).ncard)→
  (26≤n→∃ a b c s,a≠c∧b≠s∧G.Adj a b∧G.Adj b c∧G.Adj c s∧G.Adj s a)→
  ∀ f:Fin 7→R, Function.Injective f→
  ∀ c:R→Fin 7, (∀ i,c (f i)=i)→
  (∀ x i,G.Adj (f i).1 x.1 ↔ i=c x-1∨i=c x+1)→
  (∀ x y,G.Adj x.1 y.1→c x+1=c y∨c y+1=c x)→
  (∀ i,∃ x:R,c x=i∧(N x.1∩N u).Nonempty∧(N x.1∩N v).Nonempty)→
  (∃ x y,c x+1=c y∧¬G.Adj x.1 y.1)→
  let s i:=({x:V | ∃ hx:x∈R,c ⟨x,hx⟩=i}:Set V).ncard
  (∀ i,0<s i)→(∑ i,s i)=r→
  (∀ i,d v+s (i-1)+s (i+1)+(if s i=1 then 1 else 0)≤ m)→
  (∀ r p,r=d v∧p=d u∨r=d u∧p=d v→∀ i:Fin 7,
  let j:=h-r
  let k (j:Fin 7):=m-p-s (j-1)-s (j+1)
  3≤j→j ≤ s i+s (i+2)+s (i+4)→
  n^2<50*(k i+k (i+2)+k (i+4)+(j-3)*(m-p-2)))→
  (∀ w:V→ℚ,(∀ x,0≤w x∧w x≤1)→(h:ℚ)≤∑ x,w x→
  (n:ℚ)^2<25*∑ x,∑ y,if G.Adj x y then w x*w y else 0)→
  (∀ p q,p=d u∧q=d v∨p=d v∧q=d u→∀ k≤7,h≤q+k→
  7*(n^2/50+1)+2*k*r≤7*((if k=7 then 7 else 2*k-7)+k*(m-p)))→
  (∀ p q,p=d u∧q=d v∨p=d v∧q=d u→
  (∀ I⊆R,G.IsIndepSet I→E R+n^2/50 < max (h-q) (r-I.ncard)*(m-p)) ∧
  (∀ i:Fin 7,E R+n^2/50 < max (h-q) (r-(s i+s (i+2)+s (i+4)))*(m-p)))→
  ∃ S:Set V,n≤2*S.ncard+1∧50*E S≤n^2

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro mixed residual
  intro V _ G _ u v
  dsimp only
  intro htf hn hpart hr hEdges helo hehi hcol hm2 hind hc5 hpair hml hm3 hcomp hdeg hlow
    huv hord hheavy hdu hmax hsum hrlo hrhi hedge htriple hc4 f finj c fixes sides step
    obstruct missing hpos htot hcap previous cut needed bounds
  refine residual V G u v htf hn hpart hr hEdges helo hehi hcol hm2 hind hc5 hpair hml hm3
    hcomp hdeg hlow huv hord hheavy hdu hmax hsum hrlo hrhi hedge htriple hc4 f finj c
    fixes sides step ?_ missing hpos htot hcap previous cut needed bounds
  intro i
  let A := G.neighborSet u
  let B := G.neighborSet v
  let R := Set.univ \ (A ∪ B)
  let T : Set V := {x | ∃ hx : x ∈ R, c ⟨x,hx⟩ = i}
  let U : Set V := {x | ∀ hx : x ∈ R, c ⟨x,hx⟩ = i}
  have hT : G.IsIndepSet T := by
    rintro x ⟨hx, hxi⟩ y ⟨hy, hyi⟩ _ hadj
    have h := step ⟨x,hx⟩ ⟨y,hy⟩ hadj
    rw [hxi, hyi] at h
    exact (by decide : ∀ j : Fin 7, ¬(j+1=j ∨ j+1=j)) i h
  have hcover : U ⊆ A ∪ B ∪ T := by
    intro x hx
    by_cases h : x ∈ A ∪ B
    · exact Or.inl h
    · have hrx : x ∈ R := ⟨Set.mem_univ _,h⟩
      exact Or.inr ⟨hrx,hx hrx⟩
  obtain ⟨x, ⟨hx, hxi⟩, ha, hb⟩ :=
    mixed V G A B T U (G.isIndepSet_neighborSet_of_triangleFree htf u)
      (G.isIndepSet_neighborSet_of_triangleFree htf v) hT hcover (obstruct i)
  exact ⟨⟨x,hx⟩, hxi, ha, hb⟩

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
