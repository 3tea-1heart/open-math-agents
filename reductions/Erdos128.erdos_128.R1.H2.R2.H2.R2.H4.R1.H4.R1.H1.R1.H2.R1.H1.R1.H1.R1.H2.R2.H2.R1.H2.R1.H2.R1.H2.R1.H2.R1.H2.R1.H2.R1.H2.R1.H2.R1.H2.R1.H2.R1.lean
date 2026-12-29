import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Use a uniform fractional fill of the cycle remainder to bound the budget at either root. -/

open Finset
open scoped BigOperators

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1


def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (P Q : Finset V) (n h k : ℕ),
    let r := #Q
    let j := h-#P
    let e := (G.induce (Q : Set V)).edgeSet.ncard
    Disjoint P Q → G.IsIndepSet (P : Set V) → 0<r → h≤#P+r →
    (∀ x ∈ Q, #((P∪Q).filter (G.Adj x))≤k) →
    (∀ w:V→ℚ,(∀ x,0≤w x∧w x≤1)→(h:ℚ)≤∑ x,w x→
      (n:ℚ)^2<25*∑ x,∑ y,if G.Adj x y then w x*w y else 0) →
    n^2*r^2+50*j*(2*r-j)*e<50*j*r^2*k

def H2 : Prop :=
∀(V:Type)[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](u v:V),
let n:=Fintype.card V
let m:=(n-1)/2
let h:=n/2
let e:=G.edgeSet.ncard
let N:=G.neighborSet
let d x:=(N x).ncard
let t:=∑ x,d x^2
let E(S:Set V):=(G.induce S).edgeSet.ncard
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
let s i:=({x|∃ hx:x∈R,c ⟨x,hx⟩=i}:Set V).ncard
(∀ i,0<s i)→(∑ i,s i)=r→
(∀ i,d v+s (i-1)+s (i+1)+(if s i=1 then 1 else 0)≤ m)→
(∀ r p,r=d v∧p=d u∨r=d u∧p=d v→∀ i:Fin 7,
let j:=h-r
let k j:=m-p-s (j-1)-s (j+1)
3≤j→j ≤ s i+s (i+2)+s (i+4)→
n^2<50*(k i+k (i+2)+k (i+4)+(j-3)*(m-p-2)))→
(∀ w:V→ℚ,(∀ x,0≤w x∧w x≤1)→(h:ℚ)≤∑ x,w x→
(n:ℚ)^2<25*∑ x,∑ y,if G.Adj x y then w x*w y else 0)→
(∀ p q,p=d u∧q=d v∨p=d v∧q=d u→∀ k≤7,h≤q+k→
7*(n^2/50+1)+2*k*r≤7*((if k=7 then 7 else 2*k-7)+k*(m-p)))→
(∀ p q,p=d u∧q=d v∨p=d v∧q=d u→let j:=h-q
n^2*r^2+50*j*(2*r-j)*E R<50*j*r^2*(m-p))→
(∀ p q,p=d u∧q=d v∨p=d v∧q=d u→
(∀ I⊆R,G.IsIndepSet I→E R+n^2/50 < max (h-q) (r-I.ncard)*(m-p)) ∧
(∀ i,E R+n^2/50 < max (h-q) (r-(s i+s (i+2)+s (i+4)))*(m-p)))→
∃ S:Set V,n≤2*S.ncard+1∧50*E S≤n^2

set_option maxHeartbeats 6000000 in
theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro uniform residual
  classical
  intro V _ G _ u v
  dsimp only
  intro htf hn hpart hr hEdges helo hehi hcol hm2 hind hc5 hpair hml hm3 hcomp hdeg hlow
    huv hord hheavy hdu hmax hsum hrlo hrhi hedge htriple hc4 f finj c fixes sides step
    mixed missing hpos htot hcap previous cut needed bounds
  refine residual V G u v htf hn hpart hr hEdges helo hehi hcol hm2 hind hc5 hpair hml hm3
    hcomp hdeg hlow huv hord hheavy hdu hmax hsum hrlo hrhi hedge htriple hc4 f finj c
    fixes sides step mixed missing hpos htot hcap previous cut needed ?_ bounds
  let n := Fintype.card V
  let N := G.neighborSet
  let R := Set.univ \ (N u∪N v)
  have oriented (a b : V) (ha : G.Adj a b) (hR : Set.univ \ (N a∪N b) = R)
      (hpart' : (N a).ncard+(N b).ncard+R.ncard=n) :
      let j := n/2-(N b).ncard
      n^2*R.ncard^2+50*j*(2*R.ncard-j)*(G.induce R).edgeSet.ncard <
        50*j*R.ncard^2*((n-1)/2-(N a).ncard) := by
    let P := (N b).toFinset
    let Q := R.toFinset
    have hP : (↑P : Set V) = N b := Set.coe_toFinset _
    have hQ : (↑Q : Set V) = R := Set.coe_toFinset _
    have hcP : #P = (N b).ncard := Set.ncard_eq_toFinset_card' _ |>.symm
    have hcQ : #Q = R.ncard := Set.ncard_eq_toFinset_card' _ |>.symm
    have hp : 200*(N a).ncard < 69*n := hdeg a
    have hd : Disjoint P Q := by
      rw [← Finset.disjoint_coe, hP, hQ, ← hR]
      exact Set.disjoint_left.mpr fun _ hb hx => hx.2 (Or.inr hb)
    have hi : G.IsIndepSet (P : Set V) := hP ▸ G.isIndepSet_neighborSet_of_triangleFree htf b
    have hQr : 0 < #Q := by rw [hcQ]; change 11 ≤ R.ncard at hr; omega
    have hm : n/2 ≤ #P+#Q := by rw [hcP, hcQ]; omega
    have hdis : Disjoint (N a) (N b) := by
      apply Set.disjoint_left.mpr
      intro z hza hzb
      exact (G.isIndepSet_neighborSet_of_triangleFree htf z)
        (show G.Adj z a from (show G.Adj a z from hza).symm)
        (show G.Adj z b from (show G.Adj b z from hzb).symm) ha.ne ha
    have cap (x : V) (hx : x ∈ Q) : #((P∪Q).filter (G.Adj x)) ≤ (n-1)/2-(N a).ncard := by
      let D := (P∪Q).filter (G.Adj x)
      have hxR : x ∈ R := by rw [← hQ]; exact hx
      rw [← hR] at hxR
      have hxa : ¬G.Adj a x := fun h => hxR.2 (Or.inl h)
      have hDa : Disjoint (↑D : Set V) (N a) := by
        apply Set.disjoint_left.mpr
        intro z hz hza
        have hz' := (Finset.mem_filter.mp hz).1
        rw [← Finset.mem_coe, Finset.coe_union, hP, hQ] at hz'
        rcases hz' with hb | hRz
        · exact Set.disjoint_left.mp hdis hza hb
        · have hzR : z ∈ Set.univ \ (N a∪N b) := hR ▸ hRz
          exact hzR.2 (Or.inl hza)
      have hsub : (↑D : Set V) ∪ N a ⊆ N x ∪ N a := by
        intro y hy
        rcases hy with hy | hy
        · exact Or.inl (Finset.mem_filter.mp hy).2
        · exact Or.inr hy
      have hsum := (Set.ncard_le_ncard hsub)
      rw [Set.ncard_union_eq hDa, Set.ncard_coe_finset] at hsum
      have hcap := hpair x a (fun h => hxa h.symm)
      change 2*(N x∪N a).ncard<n at hcap
      change #D ≤ _
      omega
    have hout := uniform V G P Q n (n/2) ((n-1)/2-(N a).ncard) hd hi hQr hm cap cut
    rw [hQ] at hout
    simpa only [hcP, hcQ] using hout
  intro p q orient
  rcases orient with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact oriented u v huv rfl hpart
  · exact oriented v u huv.symm (by rw [Set.union_comm]) (by simpa [Nat.add_comm] using hpart)


end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
