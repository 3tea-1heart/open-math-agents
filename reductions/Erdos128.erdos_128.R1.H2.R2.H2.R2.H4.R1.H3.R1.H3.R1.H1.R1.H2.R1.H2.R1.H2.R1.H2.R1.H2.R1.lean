import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Bound each color row by the maximum degree sum of an edge and its squared incidences. -/

open Finset

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : G.Coloring (Fin 4)) (i : Fin 4) (m : ℕ),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let l := (n-1)/2
    let d x := (G.neighborSet x).ncard
    let s j := (c.colorClass j).ncard
    let F j := univ.filter fun x : V => c x = j
    let p j k := ∑ x ∈ F j, ∑ y ∈ F k, if G.Adj x y then (1 : ℕ) else 0
    let q j := ∑ k, p j k
    let b x j := #((F j).filter (G.Adj x))
    (∀ x y, G.Adj x y → d x + d y ≤ m) →
    (∀ j,s j*q i+s i*q j≤l*(s i*s j-p i j)+m*p i j+∑ x,b x i*b x j) →
    let t := n - s i
    t*(t*q i+s i*(2*e)+l*q i+(∑ x∈F i,d x^2))+q i^2 ≤
      t*(l*(t*s i)+(2*m+s i)*q i)

def H2 : Prop :=
 ∀(V:Type)[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](u v:V)(c:G.Coloring (Fin 4)),
 let n:=Fintype.card V
 let e:=G.edgeSet.ncard
 let A:=G.Adj
 let N:=G.neighborSet
 let d x:=(N x).ncard
 let E S:=(G.induce S).edgeSet.ncard
 let U:=Set.univ
 let R:=U\(N u∪N v)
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
 let K i:=if i<2 then s (1-i) else r-1
 G.CliqueFree 3→12≤n→n^2<8*e→25*e<4*n^2→n*e≤2*D→11240*D+931*n^3<14163*n*e→
 (∀ I,G.IsIndepSet I→5*I.ncard<2*n)→¬G.Colorable 3→
 (¬∃ f:V→Fin 5,∀ x y,A x y→f x+1=f y∨f y+1=f x)→
 (∀ x y,¬A x y→let W:=N x∪N y;2*W.ncard<n∧2*(n-W.ncard)^2<25*E (U\W))→10*n*e<6*D+n^3→
 3*n*D+8*e^2<2*n^2*e+6*T→(∀ x,4*E (U\N x)<(n-1-d x)*(n-2*d x))→
 (∀ x,23*n<200*d x)→(∃ x,1000*d x<313*n)→
 (∀ x y,A x y→let k:=d x+d y;n≤2*k∧500*k<361*n∧k≤d u+d v)→A u v→1000*z<43*n^2→
 (∃ a b c,¬A a b∧¬A a c∧¬A b c∧n≤2*(N a∪N b∪N c).ncard)→
 (16≤n→∃ a b c d,a≠c∧b≠d∧A a b∧A b c∧A c d∧A d a)→
 (∀ x∈R,d x+(N x∩R).ncard<R.ncard)→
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
 (∀ i,let a:=s i;let t:=n-a;let Q:=q i;let X:=t*Q+a*(2*e);let Y:=l*(t*a);(i<2→X≤Y+m*Q)∧t*(X+l*Q+M i)+Q^2≤t*(Y+(2*m+a)*Q))→False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro bounds finish V _ _ G _ u v c
  dsimp only
  intro hTF hn hlo hhi hD hm hAlpha hnot3 hnot5 hpair hquad hcub hcomp hmin hlow
    hheavy huv hmax hcap htri hcycle hrem hgap hB0 hB1 hB23 hhalf hrows hDupper
    hTupper hremrow hb hc hstrict hcut cap parts moment rectangle overlap anchor
  have hmax' : ∀ x y, G.Adj x y →
      (G.neighborSet x).ncard + (G.neighborSet y).ncard ≤
        (c.colorClass 0).ncard + (c.colorClass 1).ncard := by
    rw [hB0, hB1]
    exact hmax
  have heavy : ∀ x y, G.Adj x y →
      let k := (G.neighborSet x).ncard + (G.neighborSet y).ncard
      Fintype.card V ≤ 2*k ∧ 500*k < 361*Fintype.card V ∧
        k ≤ (G.neighborSet u).ncard + (G.neighborSet v).ncard := by
    intro x y h
    exact ⟨(hheavy x y h).1, (hheavy x y h).2, hmax x y h⟩
  let s (i : Fin 4) := (c.colorClass i).ncard
  let r := s 2+s 3
  have hk (i : Fin 4) : (if i<2 then s (1-i) else r-1) =
      (if i=0 then s 1 else if i=1 then s 0 else r-1) := by
    fin_cases i <;> rfl
  dsimp only [s, r] at hk
  refine finish V G u v c hTF hn hlo hhi hD hm hAlpha hnot3 hnot5
    (fun x y h => ⟨hpair x y h, hgap x y h⟩) hquad
    hcub hcomp hmin hlow heavy huv hcap htri hcycle hrem hB0 hB1 hB23
    hhalf ?_ ?_ ?_ hremrow hb hc hstrict hcut cap parts moment rectangle overlap ?_
  · intro i
    dsimp only
    rw [hk i]
    exact hrows i
  · dsimp only
    simp_rw [hk]
    exact hDupper
  · dsimp only
    simp_rw [hk]
    exact hTupper
  · intro i
    dsimp only
    exact ⟨anchor i, bounds V G c i _ hmax' (overlap i)⟩

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
