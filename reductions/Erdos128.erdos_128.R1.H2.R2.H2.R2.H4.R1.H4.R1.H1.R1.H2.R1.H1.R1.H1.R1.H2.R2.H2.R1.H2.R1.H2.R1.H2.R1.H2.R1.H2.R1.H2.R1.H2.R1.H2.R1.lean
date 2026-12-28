import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Project the strict complement budget onto independent subsets of the cycle remainder. -/

open Finset
open scoped BigOperators

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (R : Set V) (h q k b : ℕ),
  let E (S : Set V) := (G.induce S).edgeSet.ncard
  let r := R.ncard
  h ≤ q+r →
  (∀ D ⊆ R, h ≤ q+(r-D.ncard) → E R+b < E D+(r-D.ncard)*k) →
  ∀ I ⊆ R, G.IsIndepSet I → E R+b < max (h-q) (r-I.ncard)*k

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
  (∀ x,4*E (Set.univ \ N x)<(n-1-d x)*(n-2*d x))→ (∀ x,200*d x<69*n)→(∃ x,4*d x<n)→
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
  (∀ w:V→ℚ,(∀ x,0≤w x∧w x≤1)→(h:ℚ)≤∑ x,w x→
  (n:ℚ)^2<25*∑ x,∑ y,if G.Adj x y then w x*w y else 0)→
  (∀ p q,(p=d u∧q=d v)∨(p=d v∧q=d u)→∀ k≤7,h≤q+k→
  7*(n^2/50+1)+2*k*r≤7*((if k=7 then 7 else 2*k-7)+k*(m-p)))→
  (∀ p q,(p=d u∧q=d v)∨(p=d v∧q=d u)→
  (∀ I⊆R,G.IsIndepSet I→E R+n^2/50 < max (h-q) (r-I.ncard)*(m-p)) ∧
  (∀ i:Fin 7,E R+n^2/50 < max (h-q) (r-(s i+s (i+2)+s (i+4)))*(m-p)))→
  ∃ S:Set V,n≤2*S.ncard+1∧50*E S≤n^2

open Set (ncard_union_eq)

set_option maxHeartbeats 6000000 in
theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro trim residual
  classical
  intro V _ G _ u v
  dsimp only
  intro htf hn hpart hr hEdges helo hehi hcol hm2 hind hc5 hpair hml hm3 hcomp hdeg hlow
    huv hord hheavy hdu hmax hsum hrlo hrhi hedge htriple hc4 f finj c fixes sides step
    obstruct missing hpos htot hcap previous cut needed bounds
  refine residual V G u v htf hn hpart hr hEdges helo hehi hcol hm2 hind hc5 hpair hml hm3
    hcomp hdeg hlow huv hord hheavy hdu hmax hsum hrlo hrhi hedge htriple hc4 f finj c
    fixes sides step obstruct missing hpos htot hcap previous cut needed ?_
  intro p q orientation
  let n := Fintype.card V
  let R := Set.univ \ (G.neighborSet u ∪ G.neighborSet v)
  have hpq : p + q + R.ncard = n := by
    rcases orientation with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · rw [hp, hq]
      exact hpart
    · rw [hp, hq, Nat.add_comm ((G.neighborSet v).ncard) ((G.neighborSet u).ncard)]
      exact hpart
  have hp : 200*p < 69*n := by
    rcases orientation with ⟨hp, _⟩ | ⟨hp, _⟩
    · rw [hp]
      exact hdeg u
    · rw [hp]
      exact hdeg v
  have hf : n / 2 ≤ q + R.ncard := by omega
  have htrim := trim V G R (n/2) q ((n-1)/2-p) (n^2/50) hf (bounds p q orientation)
  refine ⟨htrim, ?_⟩
  intro i
  let F (a : Fin 7) : Set V := {x | ∃ hx : x ∈ R, c ⟨x,hx⟩ = a}
  let I := F i ∪ F (i+2) ∪ F (i+4)
  have hFR (a : Fin 7) : F a ⊆ R := fun _ hx => hx.choose
  have hIR : I ⊆ R :=
    Set.union_subset (Set.union_subset (hFR _) (hFR _)) (hFR _)
  have hdis (a b : Fin 7) (hab : a ≠ b) : Disjoint (F a) (F b) := by
    rw [Set.disjoint_left]
    rintro x ⟨hx, ha⟩ ⟨_, hb⟩
    exact hab (ha.symm.trans hb)
  have h02 : i ≠ i+2 := (by decide : ∀ j : Fin 7, j ≠ j+2) i
  have h04 : i ≠ i+4 := (by decide : ∀ j : Fin 7, j ≠ j+4) i
  have h24 : i+2 ≠ i+4 := (by decide : ∀ j : Fin 7, j+2 ≠ j+4) i
  have hcard : I.ncard = (F i).ncard+(F (i+2)).ncard+(F (i+4)).ncard := by
    dsimp only [I]
    rw [ncard_union_eq (Set.disjoint_union_left.mpr ⟨hdis _ _ h04, hdis _ _ h24⟩),
      ncard_union_eq (hdis _ _ h02)]
  have hlabels (x : V) (hx : x ∈ I) :
      c ⟨x,hIR hx⟩ = i ∨ c ⟨x,hIR hx⟩ = i+2 ∨ c ⟨x,hIR hx⟩ = i+4 := by
    rcases hx with (⟨_, hxi⟩ | ⟨_, hxi⟩) | ⟨_, hxi⟩
    · exact Or.inl hxi
    · exact Or.inr (Or.inl hxi)
    · exact Or.inr (Or.inr hxi)
  have hnonadjacent : ∀ j a b : Fin 7, (a = j ∨ a = j+2 ∨ a = j+4) →
      (b = j ∨ b = j+2 ∨ b = j+4) → ¬(a+1 = b ∨ b+1 = a) := by decide
  have hi : G.IsIndepSet I := by
    intro x hx y hy _ hadj
    exact hnonadjacent i _ _ (hlabels x hx) (hlabels y hy) (step ⟨x,hIR hx⟩ ⟨y,hIR hy⟩ hadj)
  simpa only [hcard] using htrim I hIR hi

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
