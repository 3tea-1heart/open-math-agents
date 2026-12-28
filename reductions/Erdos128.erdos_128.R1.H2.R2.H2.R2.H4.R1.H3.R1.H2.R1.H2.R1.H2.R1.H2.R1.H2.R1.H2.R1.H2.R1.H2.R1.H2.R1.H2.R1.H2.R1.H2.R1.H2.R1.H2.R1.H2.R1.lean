import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Convert the six ordered cuts to integer edge bounds and count each edge once. -/

open scoped BigOperators Finset
open Finset

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : G.Coloring (Fin 3)) (tag : V → Fin 3),
    let n := Fintype.card V
    let C i := ({x | c x = i} : Set V).ncard
    let S (i : Fin 3 × Fin 3) := univ.filter fun x => c x = i.1 ∧ tag x = i.2
    let p i j := ∑ z ∈ S j, #((S i).filter fun x => G.Adj x z)
    let b j := univ.filter fun i : Fin 3 × Fin 3 => i.1 = j
    let w i j := ∑ l ∈ b j, ∑ k ∈ b i, (p k l + p l k)
    (∀ i j, i ≠ j → C j * n^2 < 25 * ((n/2 - C i) * w i j)) →
    w 0 1/2 + w 0 2/2 + w 1 2/2 = G.edgeSet.ncard ∧
    (∀ i j, i ≠ j → C j * n^2 / (50 * (n/2 - C i)) < w i j/2)

def H2 : Prop :=
  ∀ (V:Type)[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj]
  (c:G.Coloring (Fin 3)) (u v:V),
  let n:=Fintype.card V;let e:=G.edgeSet.ncard;let N:=G.neighborSet;let d x:=(N x).ncard
  let E (S:Set V):=(G.induce S).edgeSet.ncard;let C i:=({x | c x=i}:Set V).ncard
  let k:=n/2
  let S (i:Fin 3×Fin 3):=
    univ.filter fun x=>c x=i.1∧(if G.Adj u x then 0 else if G.Adj v x then 1 else 2)=i.2
  let A i:=#(S i);let a T:=∑ i∈T,A i
  let p i j:=∑ z∈S j,#((S i).filter fun x=>G.Adj x z)
  let w T R:=∑ j∈R,∑ i∈T,(p i j+p j i)
  let b j:=univ.filter fun i:Fin 3×Fin 3=>i.1=j
  let q i j:=w (b i) (b j)/2
  let t T:=∑ x∈T,d x;let L:=23*n/200+1
  let M:=d u+d v
  let U (i:Fin 3×Fin 3):=
    if i.2=0 then d v else if i.2=1 then d u else min ((2*n-1)/5) (M-L)
  let D:=∑ x,d x^2
  G.CliqueFree 3→12≤n→n^2<8*e→25*e<4*n^2→
  C 2≤C 1→C 1≤C 0→n<5*C 2→3*n<10*C 1→
  (∀ I:Set V,G.IsIndepSet I→5*I.ncard<2*n)→
  (¬ ∃ f:V→Fin 5,∀ x y,G.Adj x y→f x+1=f y∨f y+1=f x)→
  (∀ x y,¬G.Adj x y→2*(N x∪N y).ncard<n)→
  (∀ x,23*n<200*d x)→(∃ x,1000*d x<313*n)→
  (∀ x y,G.Adj x y→n≤2*(d x+d y))→
  n*e≤2*D→10*n*e<6*D+n^3→
  3*n*D+8*e^2<2*n^2*e+6*(∑ x,d x^3)→
  11240*D+931*n^3<14163*n*e→
  (∀ x,4*E (Set.univ\N x)<(n-1-d x)*(n-2*d x))→
  G.Adj u v→c u=0→c v=2→500*M<361*n→
  (∀ x y,G.Adj x y→ d x+d y ≤ M)→
  1000*E (Set.univ\(N u∪N v))<43*n^2→
  (∃ a b z,¬G.Adj a b∧¬G.Adj a z∧¬G.Adj b z∧n≤2*(N a∪N b∪N z).ncard)→
  (16≤n→∃ a b c d,a≠c∧b≠d∧G.Adj a b∧G.Adj b c∧G.Adj c d∧G.Adj d a)→
  (∀ i j,
    let a:=A i;let b:=A j;let p₀:=p j i;let r:=#(S i∩S j)+p₀;
    let W i j:=min (U i*p j i) (A j*t (S i)-L*(A i*A j-p j i))
    a*b*(k+1)+n*r+b*t (S i)+a*t (S j)≤n*(a*b)+r*(k+1)+t (S i∩S j)+W i j+W j i+
      (∑ l,min (A l*(a*b-p₀)) (min (b*p i l) (a*p j l))))→
  (∀ i j l,A l*p i j+A i*p j l+A j*p l i≤2*(A i*A j*A l))→
  (∀ T R r,Disjoint T R→(∀ i∈R,∀ j∈R,p i j=0)→0<a R → r≤a R → a T+r=k→
  a R*n^2<25*(a R*(∑ i∈T,∑ j∈T,p i j)+r*w T R))→
  q 0 1+q 0 2+q 1 2=e→(∀ i j,i≠j→C j*n^2/(50*(k-C i))<q i j)→False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 V _ _ G _ c u v
  dsimp only
  intro htf hn hLo hHi h21 h10 h2small h1mid hα hC5 hpair hdeg hmin hsum
    hD hquad hcub hmom hcomp huv hu hv huvSum hmax hR htriple hC4 hbound htriangle hcut hcolor
  obtain ⟨hTotal, hLower⟩ := h1 V G c
    (fun x => if G.Adj u x then 0 else if G.Adj v x then 1 else 2) hcolor
  exact h2 V G c u v htf hn hLo hHi h21 h10 h2small h1mid hα hC5 hpair hdeg hmin hsum
    hD hquad hcub hmom hcomp huv hu hv huvSum hmax hR htriple hC4 hbound htriangle hcut hTotal hLower

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
