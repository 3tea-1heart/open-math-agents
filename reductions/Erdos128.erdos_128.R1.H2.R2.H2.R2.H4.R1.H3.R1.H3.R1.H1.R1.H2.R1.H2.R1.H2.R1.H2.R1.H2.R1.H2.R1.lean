import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Use the degree limits of both color classes to bound the degree sum on each edge. -/

open Finset

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : G.Coloring (Fin 4)) (K : Fin 4 → ℕ) (m : ℕ),
    let n := Fintype.card V
    let e := G.edgeSet.ncard
    let l := (n-1)/2
    let d x := (G.neighborSet x).ncard
    let s j := (c.colorClass j).ncard
    let F j := univ.filter fun x : V => c x = j
    let p j k := ∑ x ∈ F j, ∑ y ∈ F k, if G.Adj x y then (1 : ℕ) else 0
    let q j := ∑ k, p j k
    let b x j := #((F j).filter (G.Adj x))
    let C i j := min m (K i + K j)
    (∀ x, d x ≤ K (c x)) →
    (∀ x y, G.Adj x y → d x + d y ≤ m) →
    (∀ x y, ¬G.Adj x y → 2*((G.neighborSet x ∪ G.neighborSet y).ncard) < n) →
    ∀ i,
      (∀ j,s j*q i+s i*q j≤l*(s i*s j-p i j)+C i j*p i j+∑ x,b x i*b x j) ∧
      let t := n - s i
      t*(t*q i+s i*(2*e)+l*q i+(∑ x∈F i,d x^2))+q i^2 ≤
        t*(l*(t*s i)+2*(∑ j,C i j*p i j)+s i*q i)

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
 let F i:=univ.filter fun x=>c x=i
 let p i j:=∑ x∈F i,∑ y∈F j,if A x y then 1 else 0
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
 let C i j:=min m (K i+K j)
 G.CliqueFree 3→12≤n→n^2<8*e→25*e<4*n^2→n*e≤2*D→11240*D+931*n^3<14163*n*e→(∀ I,G.IsIndepSet I→5*I.ncard<2*n)→¬G.Colorable 3→
 (¬∃ f:V→Fin 5,∀ x y,A x y→f x+1=f y∨f y+1=f x)→(∀ x y,¬A x y→let W:=N x∪N y;2*W.ncard<n∧2*(n-W.ncard)^2<25*E (U\W))→10*n*e<6*D+n^3→
 3*n*D+8*e^2<2*n^2*e+6*T→(∀ x,4*E (U\N x)<(n-1-d x)*(n-2*d x))→(∀ x,23*n<200*d x)→(∃ x,1000*d x<313*n)→(∀ x y,A x y→let k:=d x+d y;n≤2*k∧500*k<361*n∧k≤d u+d v)→A u v→1000*z<43*n^2→
 (∃ a b c,¬A a b∧¬A a c∧¬A b c∧n≤2*(N a∪N b∪N c).ncard)→
 (16≤n→∃ a b c d,a≠c∧b≠d∧A a b∧A b c∧A c d∧A d a)→(∀ x∈R,d x+(N x∩R).ncard<R.ncard)→
 B 0=N u→B 1=N v→B 2∪B 3=R→(∀ S,n≤2*S.ncard+1→n^2<50*E S)→(∀ i,(23*n/200+1)*s i≤q i∧q i≤ s i*K i)→D≤(∑ i,K i*q i)→T≤(∑ i,K i^2*q i)→
 (∀ i:Fin 4,2 ≤ i→q i+p i 2+p i 3≤ s i*(r-1))→
 (∀ i j,i<2→2≤j→p i j+z≤ s j*(l-K i))→
 (∀ i,i<2→let a:=s i;let j:=1-i;let P:=p j 2+p j 3+z;4*P<(n-1-a)*(n-2*a)∧2*(n-a)^2<25*P)→
 (∀ i j,i<2→2≤j→n≤2*(s i+s j)+1→n^2+50*z<50*(s j*(l-K i)))→
 (∀ w:Fin 4→ℚ,(∀ j,0≤w j∧w j≤1)→((n/2:ℕ):ℚ)≤∑ i,(s i:ℚ)*w i→
 (n:ℚ)^2<25*∑ i,∑ j,(p i j:ℚ)*w i*w j)→
 D≤ m*e→D=(∑ i,M i)→(∀ i,q i^2≤ s i*M i)→
 (∀ x i j,p i j+b x i*b x j≤ s i*s j)→
 (∀ i j,s j*q i+s i*q j≤l*(s i*s j-p i j)+C i j*p i j+∑ x,b x i*b x j)→
 (∀ i,let a:=s i;let t:=n-a;let Q:=q i;let X:=t*Q+a*(2*e);let Y:=l*(t*a);(i<2→X≤Y+m*Q)∧t*(X+l*Q+M i)+Q^2≤t*(Y+2*(∑ j,C i j*p i j)+a*Q))→False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro bounds finish V _ _ G _ u v c
  dsimp only
  intro hTF hn hlo hhi hD hm hAlpha hnot3 hnot5 hpair hquad hcub hcomp hmin hlow
    heavy huv hcap htri hcycle hrem hB0 hB1 hB23 hhalf hrows hDupper
    hTupper hremrow hb hc hstrict hcut cap parts moment rectangle overlap anchor
  let N := G.neighborSet
  let d (x : V) := (N x).ncard
  let s (i : Fin 4) := (c.colorClass i).ncard
  let r := s 2+s 3
  let m := s 0+s 1
  let K (i : Fin 4) := if i<2 then s (1-i) else r-1
  have rr : (Set.univ \ (N u ∪ N v)).ncard = r := by
    have disj : Disjoint (c.colorClass 2) (c.colorClass 3) := by
      refine Set.disjoint_left.mpr fun x hx hy => ?_
      change c x = 2 at hx
      change c x = 3 at hy
      exact (by decide : (2 : Fin 4) ≠ 3) (hx.symm.trans hy)
    rw [← hB23, Set.ncard_union_eq disj]
  have hs0 : s 0=d u := congrArg Set.ncard hB0
  have hs1 : s 1=d v := congrArg Set.ncard hB1
  have degreeCap (x : V) : d x ≤ K (c x) := by
    have hx := c.mem_colorClass x
    generalize h : c x = i at hx ⊢
    fin_cases i
    · have edge : G.Adj u x := by
        change x ∈ c.colorClass 0 at hx
        rw [hB0] at hx
        exact hx
      have le := (heavy u x edge).2.2
      change d u+d x ≤ d u+d v at le
      change d x ≤ s 1
      omega
    · have edge : G.Adj v x := by
        change x ∈ c.colorClass 1 at hx
        rw [hB1] at hx
        exact hx
      have le := (heavy v x edge).2.2
      change d v+d x ≤ d u+d v at le
      change d x ≤ s 0
      omega
    · have le := hrem x (hB23 ▸ Set.mem_union_left _ hx)
      change d x+_ < (Set.univ \ (N u ∪ N v)).ncard at le
      rw [rr] at le
      change d x ≤ r-1
      omega
    · have le := hrem x (hB23 ▸ Set.mem_union_right _ hx)
      change d x+_ < (Set.univ \ (N u ∪ N v)).ncard at le
      rw [rr] at le
      change d x ≤ r-1
      omega
  have maxEdge (x y : V) (h : G.Adj x y) : d x+d y ≤ m := by
    simpa only [m, hs0, hs1] using (heavy x y h).2.2
  have stronger := bounds V G c K m degreeCap maxEdge (fun x y h => (hpair x y h).1)
  refine finish V G u v c hTF hn hlo hhi hD hm hAlpha hnot3 hnot5 hpair hquad hcub hcomp
    hmin hlow heavy huv hcap htri hcycle hrem hB0 hB1 hB23 hhalf hrows hDupper
    hTupper hremrow ?_ hc ?_ hcut cap parts moment rectangle (fun i => (stronger i).1) ?_
  · intro i j hi hj
    dsimp only
    simpa only [if_pos hi] using hb i j hi hj
  · intro i j hi hj hn'
    dsimp only
    simpa only [if_pos hi] using hstrict i j hi hj hn'
  · intro i
    exact ⟨(anchor i).1, (stronger i).2⟩

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
