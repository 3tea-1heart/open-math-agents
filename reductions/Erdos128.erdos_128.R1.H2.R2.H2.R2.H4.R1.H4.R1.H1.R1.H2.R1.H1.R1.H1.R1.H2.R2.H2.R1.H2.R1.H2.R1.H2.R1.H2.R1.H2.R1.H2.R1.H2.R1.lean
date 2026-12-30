import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Bound the edges left in a half-size cut by accounting for the deleted part of the cycle remainder. -/

open Finset
open scoped BigOperators
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2 (two_mul_induce_edgeSet_ncard)

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V),
  let n := Fintype.card V
  let N := G.neighborSet
  let R := Set.univ \ (N u ∪ N v)
  let E (S : Set V) := (G.induce S).edgeSet.ncard
  G.CliqueFree 3 → G.Adj u v →
  (∀ x y, ¬G.Adj x y → 2*(N x ∪ N y).ncard<n) →
  ∀ (D : Set V), D ⊆ R →
  n/2 ≤ (N v).ncard+(R.ncard-D.ncard) →
  E D+(R.ncard-D.ncard)*((n-1)/2-(N u).ncard) ≤ E R+n^2/50 →
  ∃ S : Set V, n≤2*S.ncard+1 ∧ 50*E S≤n^2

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
  (∀ x,4*E (Set.univ \ N x)<(n-1-d x)*(n-2*d x))→
  (∀ x,200*d x<69*n)→(∃ x,4*d x<n)→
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
  (∀ i,¬(G.induce {x | ∀ hx:x∈R,c ⟨x,hx⟩=i}).Colorable 2)→
  (∃ x y,c x+1=c y∧¬G.Adj x.1 y.1)→
  let s i:=({x:V | ∃ hx:x∈R,c ⟨x,hx⟩=i}:Set V).ncard
  (∀ i,0<s i)→(∑ i,s i)=r→
  (∀ i,d v+s (i-1)+s (i+1)+(if s i=1 then 1 else 0)≤ m)→
  (∀ r p, (r=d v∧p=d u)∨(r=d u∧p=d v)→∀ i:Fin 7,
  let j:=h-r
  let k (j:Fin 7):=m-p-s (j-1)-s (j+1)
  3≤j→j ≤ s i+s (i+2)+s (i+4)→
  n^2<50*(k i+k (i+2)+k (i+4)+(j-3)*(m-p-2)))→
  (∀ w:V→ℚ,(∀ x,0≤w x∧w x≤1)→(↑(h):ℚ)≤∑ x,w x→
  (n:ℚ)^2<25*∑ x,∑ y,if G.Adj x y then w x*w y else 0)→
  (∀ p q,(p=d u∧q=d v)∨(p=d v∧q=d u)→∀ k≤7,h≤q+k→
  7*(n^2/50+1)+2*k*r≤7*((if k=7 then 7 else 2*k-7)+k*(m-p)))→
  (∀ p q,(p=d u∧q=d v)∨(p=d v∧q=d u)→∀ D⊆R,h≤q+(r-D.ncard)→
  E R+n^2/50<E D+(r-D.ncard)*(m-p))→
  ∃ S:Set V,n≤2*S.ncard+1∧50*E S≤n^2

set_option maxHeartbeats 6000000 in
theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro complementCut residual
  classical
  intro V _ G _ u v
  dsimp only
  intro htf hn hpart hr hEdges helo hehi hcol hm2 hind hc5 hpair hml hm3 hcomp hdeg hlow
    huv hord hheavy hdu hmax hsum hrlo hrhi hedge htriple hc4 f finj c fixes sides step
    obstruct missing hpos0 htot hcap0 previous cut needed
  by_contra noCut
  let n := Fintype.card V
  let N := G.neighborSet
  let R := Set.univ \ (N u ∪ N v)
  let E (S : Set V) := (G.induce S).edgeSet.ncard
  have bounds : ∀ p q,(p=(N u).ncard∧q=(N v).ncard)∨(p=(N v).ncard∧q=(N u).ncard) →
      ∀ D⊆R,n/2≤q+(R.ncard-D.ncard) →
      E R+n^2/50 < E D+(R.ncard-D.ncard)*((n-1)/2-p) := by
    intro p q h D hDR hsize
    by_contra! hbudget
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact noCut (complementCut V G u v htf huv hpair D hDR hsize hbudget)
    · have hRswap : Set.univ \ (N v ∪ N u) = R := by rw [Set.union_comm]
      have h := complementCut V G v u htf huv.symm hpair D
      dsimp only at h
      rw [hRswap] at h
      exact noCut (h hDR hsize hbudget)
  exact noCut (residual V G u v htf hn hpart hr hEdges helo hehi hcol hm2 hind hc5
    hpair hml hm3 hcomp hdeg hlow huv hord hheavy hdu hmax hsum hrlo hrhi hedge htriple
    hc4 f finj c fixes sides step obstruct missing hpos0 htot hcap0 previous cut needed bounds)

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
