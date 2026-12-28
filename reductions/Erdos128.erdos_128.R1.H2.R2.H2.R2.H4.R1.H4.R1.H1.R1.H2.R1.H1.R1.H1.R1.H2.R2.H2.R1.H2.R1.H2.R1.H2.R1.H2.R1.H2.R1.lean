import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! At order 25, use two cuts according to the number of edges in the cycle remainder. -/

open Finset
open scoped BigOperators
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2 (two_mul_induce_edgeSet_ncard)

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V),
  let N := G.neighborSet
  let R := Set.univ \ (N u ∪ N v)
  Fintype.card V = 25 → (N u).ncard = 6 → (N v).ncard = 7 → R.ncard = 12 →
  G.CliqueFree 3 → G.Adj u v →
  (∀ x y, ¬ G.Adj x y → 2*(N x ∪ N y).ncard < 25) →
  ∀ (f : Fin 7 → R) (c : R → Fin 7),
  (∀ i, c (f i) = i) →
  (∀ x i, G.Adj (f i).1 x.1 ↔ i=c x-1 ∨ i=c x+1) →
  (∀ x y, G.Adj x.1 y.1 → c x+1=c y ∨ c y+1=c x) →
  ∃ S : Set V, 25 ≤ 2*S.ncard+1 ∧ 50*(G.induce S).edgeSet.ncard ≤ 25^2

def H2 : Prop :=
  ∀ (V:Type) [Fintype V] (G:SimpleGraph V) [DecidableRel G.Adj] (u v:V),
  let n:=Fintype.card V
  let e:=G.edgeSet.ncard
  let N:=G.neighborSet
  let d x:=(N x).ncard
  let t:=∑ x,d x^2
  let E (S:Set V):=(G.induce S).edgeSet.ncard
  let R:=Set.univ \ (N u∪N v)
  G.CliqueFree 3→26≤n→d u+d v+R.ncard=n→11≤R.ncard→2*R.ncard≤E R+7→197*n^2<2000*e→9*e≤n^2→¬G.Colorable 4→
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

set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro small large V _ G _ u v
  dsimp only
  intro htf hn hpart hr hEdges helo hehi hcol hm2 hind hc5 hpair hml hm3 hcomp hdeg hlow
    huv hord hheavy hdu hmax hsum hrlo hrhi hedge htriple hc4 f finj c fixes sides step
    obstruct missing hpos0 htot hcap0 previous cut needed
  by_cases hn' : 26 ≤ Fintype.card V
  · exact large V G u v htf hn' hpart hr hEdges helo hehi hcol hm2 hind hc5 hpair hml hm3
      hcomp hdeg hlow huv hord hheavy hdu hmax hsum hrlo hrhi hedge htriple hc4 f finj c fixes
      sides step obstruct missing hpos0 htot hcap0 previous cut needed
  have hn25 : Fintype.card V = 25 := by omega
  let a := (G.neighborSet u).ncard
  let b := (G.neighborSet v).ncard
  let r := (Set.univ \ (G.neighborSet u ∪ G.neighborSet v)).ncard
  change a+b+r=Fintype.card V at hpart
  change 11≤r at hr
  change a≤b at hord
  change 93*Fintype.card V<500*a at hdu
  change Fintype.card V<2*(a+b) at hheavy
  have hb := hdeg v
  change 200*b<69*Fintype.card V at hb
  have ha5 : 5≤a := by omega
  have hb8 : b≤8 := by omega
  have hpairs : (a=5 ∧ b=8) ∨ (a=6 ∧ b=7) ∨ (a=6 ∧ b=8) ∨ (a=7 ∧ b=7) := by omega
  have num (p q : ℕ) (hpq : (p=a ∧ q=b) ∨ (p=b ∧ q=a))
      (k : ℕ) (hk : k≤7) (hq : 12≤q+k) :
      91+2*k*r≤7*((if k=7 then 7 else 2*k-7)+k*(12-p)) := by
    have hz := needed p q hpq k hk (by rwa [hn25])
    change 7*((Fintype.card V)^2/50+1)+2*k*r≤
      7*((if k=7 then 7 else 2*k-7)+k*((Fintype.card V-1)/2-p)) at hz
    norm_num [hn25] at hz
    exact hz
  rcases hpairs with ⟨ha,hb'⟩ | ⟨ha,hb'⟩ | ⟨ha,hb'⟩ | ⟨ha,hb'⟩
  · have hz := num 8 5 (Or.inr ⟨hb'.symm,ha.symm⟩) 7 (by decide) (by decide)
    norm_num at hz
    omega
  · have hr12 : r=12 := by omega
    simpa only [hn25] using small V G u v hn25 ha hb' hr12 htf huv
      (fun x y h => by simpa only [hn25] using hpair x y h) f c fixes sides step
  · have hz := num 6 8 (Or.inl ⟨ha.symm,hb'.symm⟩) 4 (by decide) (by decide)
    norm_num at hz
    omega
  · have hz := num 7 7 (Or.inl ⟨ha.symm,hb'.symm⟩) 5 (by decide) (by decide)
    norm_num at hz
    omega

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
