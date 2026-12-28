import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1

/-! Sum color-pair bounds at a color class that is an entire neighborhood. -/

open Finset

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : G.Coloring (Fin 4)) (u : V) (i : Fin 4) (m : ℕ),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let l := (n-1)/2
    let s j := (c.colorClass j).ncard
    let F j := univ.filter fun x : V => c x = j
    let p j k := ∑ x ∈ F j, ∑ y ∈ F k, if G.Adj x y then (1 : ℕ) else 0
    let q j := ∑ k, p j k
    let b x j := #((F j).filter (G.Adj x))
    c.colorClass i = G.neighborSet u →
    (∀ x y, ¬G.Adj x y → 2*(G.neighborSet x ∪ G.neighborSet y).ncard < n) →
    (∀ j,s j*q i+s i*q j≤l*(s i*s j-p i j)+m*p i j+∑ x,b x i*b x j) →
    (n-s i)*q i+s i*(2*e)≤l*((n-s i)*s i)+m*q i

def H2 : Prop :=
 ∀(V:Type)[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](u v:V)(c:G.Coloring (Fin 4)),
 let n:=Fintype.card V
 let e:=G.edgeSet.ncard
 let A:=G.Adj
 let N:=G.neighborSet
 let d x:=(N x).ncard
 let E S:=(G.induce S).edgeSet.ncard
 let R:=Set.univ\(N u∪N v)
 let B:=c.colorClass
 let s i:=(B i).ncard
 let F i:=univ.filter fun x:V=>c x=i
 let p i j:=∑ x∈F i,∑ y∈F j,if A x y then (1:ℕ) else 0
 let q i:=∑ j,p i j
 let b x i:=#((F i).filter (A x))
 let M i:=∑ x∈F i,d x^2
 let z:=p 2 3
 let D:=∑ x,d x^2
 let T:=∑ x,d x^3
 let r:=s 2+s 3
 let m:=s 0+s 1
 let l:=(n-1)/2
 let K (i:Fin 4):=if i=0 then s 1 else if i=1 then s 0 else r-1
 G.CliqueFree 3→12≤n→n^2<8*e→25*e<4*n^2→n*e≤2*D→11240*D+931*n^3<14163*n*e→
 (∀ I,G.IsIndepSet I→5*I.ncard<2*n)→¬G.Colorable 3→
 (¬∃ f:V→Fin 5,∀ x y,A x y→f x+1=f y∨f y+1=f x)→
 (∀ x y,¬A x y→2*(N x∪N y).ncard<n)→10*n*e<6*D+n^3→
 3*n*D+8*e^2<2*n^2*e+6*T→(∀ x,4*E (Set.univ\N x)<(n-1-d x)*(n-2*d x))→
 (∀ x,23*n<200*d x)→(∃ x,1000*d x<313*n)→
 (∀ x y,A x y→n≤2*(d x+d y)∧500*(d x+d y)<361*n)→
 A u v→(∀ x y,A x y→d x+d y≤d u+d v)→1000*z<43*n^2→
 (∃ a b c,¬A a b∧¬A a c∧¬A b c∧n≤2*(N a∪N b∪N c).ncard)→
 (16≤n→∃ a b c d,a≠c∧b≠d∧A a b∧A b c∧A c d∧A d a)→
 (∀ x∈R,d x+(N x∩R).ncard<R.ncard)→
 (∀ x y,¬A x y→let U:=N x∪N y;2*(n-U.ncard)^2<25*E (Set.univ\U))→
 B 0=N u→B 1=N v→B 2∪B 3=R→(∀ S,n≤2*S.ncard+1→n^2<50*E S)→
 (∀ i,(23*n/200+1)*s i≤q i∧q i≤ s i*K i)→D≤(∑ i,K i*q i)→T≤(∑ i,K i^2*q i)→
 (∀ i:Fin 4,2 ≤ i→q i+p i 2+p i 3≤ s i*(r-1))→
 (∀ i j,i<2→2≤j→p i j+z≤ s j*(l-s (1-i)))→
 (∀ i,i<2→let a:=s i;let j:=1-i;let P:=p j 2+p j 3+z;4*P<(n-1-a)*(n-2*a)∧2*(n-a)^2<25*P)→
 (∀ i j,i<2→2≤j→n≤2*(s i+s j)+1→n^2+50*z<50*(s j*(l-s (1-i))))→
 (∀ w:Fin 4→ℚ,(∀ j,0≤w j∧w j≤1)→((n/2:ℕ):ℚ)≤∑ i,(s i:ℚ)*w i→
 (n:ℚ)^2<25*∑ i,∑ j,(p i j:ℚ)*w i*w j)→
 D≤ m*e→D=(∑ i,M i)→(∀ i,q i^2≤ s i*M i)→
 (∀ x i j,p i j+b x i*b x j≤ s i*s j)→
 (∀ i j,s j*q i+s i*q j≤l*(s i*s j-p i j)+m*p i j+∑ x,b x i*b x j)→
 (∀ i,i<2→(n-s i)*q i+s i*(2*e)≤l*((n-s i)*s i)+m*q i)→False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro bounds finish V _ _ G _ u v c
  dsimp only
  intro hTF hn hlo hhi hD hm hAlpha hnot3 hnot5 hpair hquad hcub hcomp hmin hlow
    hheavy huv hmax hcap htri hcycle hrem hgap hB0 hB1 hB23 hhalf hrows hDupper
    hTupper hremrow hb hc0 hc1 gap0 gap1 hstrict hcut cap parts moment rectangle overlap
  have anchor0 := bounds V G c u 0 _ hB0 hpair (overlap 0)
  have anchor1 := bounds V G c v 1 _ hB1 hpair (overlap 1)
  refine finish V G u v c hTF hn hlo hhi hD hm hAlpha hnot3 hnot5 hpair hquad
    hcub hcomp hmin hlow hheavy huv hmax hcap htri hcycle hrem hgap hB0 hB1 hB23
    hhalf hrows hDupper hTupper hremrow hb ?_ hstrict hcut cap parts moment rectangle overlap ?_
  · intro i hi
    have h01 : i = 0 ∨ i = 1 := by omega
    rcases h01 with rfl | rfl
    · exact ⟨hc0, gap0⟩
    · exact ⟨hc1, gap1⟩
  · intro i hi
    have h01 : i = 0 ∨ i = 1 := by omega
    rcases h01 with rfl | rfl
    · exact anchor0
    · exact anchor1

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
