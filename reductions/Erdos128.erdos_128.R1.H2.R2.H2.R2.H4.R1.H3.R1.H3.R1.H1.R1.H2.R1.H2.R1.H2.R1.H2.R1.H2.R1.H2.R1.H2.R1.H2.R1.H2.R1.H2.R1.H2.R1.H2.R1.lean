import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Bound the full degree-square sum by summing the degree caps on each color pair. -/

open Finset

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
    (f : V → Fin 4) (C : Fin 4 → Fin 4 → ℕ),
    let a x y := if A x y then 1 else 0
    let F i := univ.filter (f · = i)
    let d x := ∑ y, a x y
    let p i j := ∑ x ∈ F i, ∑ y ∈ F j, a x y
    (∀ x y, A x y ↔ A y x) →
    (∀ x y, A x y → d x + d y ≤ C (f x) (f y)) →
    2 * (∑ x, d x ^ 2) ≤ ∑ i, ∑ j, C i j * p i j

def H2 : Prop :=
 ∀(V:Type)[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](u v)(c:G.Coloring (Fin 4)),
 let n:=Fintype.card V;let w:=n^2;let e:=G.edgeSet.ncard
 let A:=G.Adj;let N:=G.neighborSet;let d x:=(N x).ncard
 let E S:=(G.induce S).edgeSet.ncard;let U:=Set.univ
 let B:=c.colorClass;let R:=B 2∪B 3;let s i:=(B i).ncard
 let F i:=univ.filter (c ·=i)
 let p i j:=∑ x∈F i,∑ y∈F j,if A x y then 1 else 0;let q i:=∑j,p i j;let b x i:=#(filter (A x) (F i));let M i:=∑ x∈F i,d x^2
 let z:=p 2 3;let T:=∑x,d x^3;let D:=∑i,M i
 let r:=s 2+s 3;let m:=s 0+s 1;let l:=(n-1)/2
 let K i:=if i<2 then s (1-i) else r-1;let L:=23*n/200+1;let C i j:=min m (K i+K j)
 G.CliqueFree 3→12≤n→w<8*e→25*e<4*w→n*e≤2*D→11240*D+931*n^3<14163*n*e→(∀I,G.IsIndepSet I→5*I.ncard<2*n)→¬G.Colorable 3→
 (∀x y,¬A x y→let W:=N x∪N y;2*W.ncard<n∧2*(n-W.ncard)^2<25*E (U\W))→10*n*e<6*D+n^3→
 3*n*D+8*e^2<2*w*e+6*T→(∀x,4*E (U\N x)<(n-1-d x)*(n-2*d x))→(∀x,L≤d x)→(∃x,1000*d x<313*n)→(∀x y,A x y→let k:=d x+d y;n≤2*k∧500*k<361*n∧k≤d u+d v)→A u v→1000*z<43*w→(let k:=2*r-3-l;r*z≤k*s 2*s 3∧(l+1)^2*z≤k*(M 2+M 3)∧(l+1)*z+M 2+M 3≤(r-1)*(q 2+q 3))→(∃a b c,¬A a b∧¬A a c∧¬A b c∧n≤2*(N a∪N b∪N c).ncard)→(16≤n→∃ a b c d,a≠c∧b≠d∧A a b∧A b c∧A c d∧A d a)→(∀x∈R,d x+(N x∩R).ncard<R.ncard)→
 B 0=N u→B 1=N v→(∀S,n≤2*S.ncard+1→w<50*E S)→(∀i,L*s i≤q i∧q i≤ s i*K i∧M i+L*K i*s i≤(L+K i)*q i)→(∀a:_→ℕ,T+(∑i,(2*K i+a i)*a i*q i)≤∑i,((K i+2*a i)*M i+K i*a i^2*s i))→
 (∀i,i≥2→q i+p i 2+p i 3≤ s i*(r-1))→(∀i j,i<2→2≤j→let k:=s j*(l-K i);p i j+z≤k∧(n≤2*(s i+s j)+1→w+50*z<50*k))→(∀i,i<2→let a:=s i;let j:=1-i;let P:=p j 2+p j 3+z;4*P<(n-1-a)*(n-2*a)∧2*(n-a)^2<25*P)→(∀w:Fin 4→ℚ,(∀j,0≤w j∧w j≤1)→((n/2:ℕ):ℚ)≤∑i,(s i:ℚ)*w i→
 (n:ℚ)^2<25*∑i,∑j,(p i j:ℚ)*w i*w j)→
 2*D≤∑i,∑j,C i j*p i j→(∀i,q i^2≤ s i*M i)→(∀x i j,p i j+b x i*b x j≤ s i*s j)→(∀i j,s j*q i+s i*q j≤l*(s i*s j-p i j)+C i j*p i j+∑x,b x i*b x j)→(∀i,let a:=s i;let t:=n-a;let Q:=q i;let X:=t*Q+a*(2*e);let Y:=l*(t*a);(i<2→X≤Y+m*Q)∧t*(X+l*Q+M i)+Q^2≤t*(Y+2*(∑j,C i j*p i j)+a*Q))→False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro budget finish V _ _ G _ u v c
  dsimp only
  intro hTF hn hlo hhi hD hm hAlpha hnot3 hpair hquad hcub hcomp hmin hlow
    heavy huv hcap hweighted htri hcycle hrem hB0 hB1 hhalf hrows hTupper
    hremrow hb hc hcut _oldCap moment rectangle overlap anchor
  let n := Fintype.card V
  let N := G.neighborSet
  let d (x : V) := (N x).ncard
  let B := c.colorClass
  let s (i : Fin 4) := (B i).ncard
  let r := s 2 + s 3
  let m := s 0 + s 1
  let K (i : Fin 4) := if i < 2 then s (1-i) else r-1
  let R := B 2 ∪ B 3
  let F (i : Fin 4) := univ.filter (fun x : V => c x = i)
  let C (i j : Fin 4) := min m (K i + K j)
  have resCard : R.ncard = r := by
    have hd : Disjoint (B 2) (B 3) := by
      refine Set.disjoint_left.mpr (fun x hx hy => ?_)
      change c x = 2 at hx
      change c x = 3 at hy
      exact (by decide : (2 : Fin 4) ≠ 3) (hx.symm.trans hy)
    exact Set.ncard_union_eq hd
  have resBound (x : V) (hx : x ∈ R) : d x + (N x ∩ R).ncard < r := by
    rw [← resCard]
    exact hrem x hx
  have du : d u = s 0 := congrArg Set.ncard hB0.symm
  have dv : d v = s 1 := congrArg Set.ncard hB1.symm
  have degreeCap (x : V) (i : Fin 4) (hx : c x = i) : d x ≤ K i := by
    fin_cases i
    · have hux : G.Adj u x := by
        change x ∈ G.neighborSet u
        rw [← hB0]
        exact hx
      have h := (heavy u x hux).2.2
      change d u + d x ≤ d u + d v at h
      change d x ≤ if (0 : Fin 4) < 2 then s (1-0) else r-1
      rw [if_pos (by decide)]
      change d x ≤ s 1
      omega
    · have hvx : G.Adj v x := by
        change x ∈ G.neighborSet v
        rw [← hB1]
        exact hx
      have h := (heavy v x hvx).2.2
      change d v + d x ≤ d u + d v at h
      change d x ≤ if (1 : Fin 4) < 2 then s (1-1) else r-1
      rw [if_pos (by decide)]
      change d x ≤ s 0
      omega
    · have h := resBound x (Set.mem_union_left (B 3) hx)
      change d x ≤ if (2 : Fin 4) < 2 then s (1-2) else r-1
      rw [if_neg (by decide)]
      omega
    · have h := resBound x (Set.mem_union_right (B 2) hx)
      change d x ≤ if (3 : Fin 4) < 2 then s (1-3) else r-1
      rw [if_neg (by decide)]
      omega
  have edgeCap (x y : V) (hx : G.Adj x y) : d x + d y ≤ C (c x) (c y) := by
    obtain ⟨_, _, hmax⟩ := heavy x y hx
    change d x+d y ≤ d u+d v at hmax
    rw [du, dv] at hmax
    exact le_min hmax (Nat.add_le_add (degreeCap x _ rfl) (degreeCap y _ rfl))
  have degreeSum (x : V) : (∑ y, if G.Adj x y then 1 else 0) = d x := by
    unfold d N
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_card, G.card_neighborSet_eq_degree,
      SimpleGraph.degree, G.neighborFinset_eq_filter, card_filter]
  have parts : (∑ x, d x^2) = ∑ i, ∑ x ∈ F i, d x^2 :=
    (sum_fiberwise_of_maps_to (g := c) (s := univ) (t := univ) (by simp) _).symm
  have hbudget := budget V G.Adj c C G.adj_comm (by simpa only [degreeSum] using edgeCap)
  dsimp only at hbudget
  simp only [degreeSum, parts] at hbudget
  exact finish V G u v c hTF hn hlo hhi hD hm hAlpha hnot3 hpair hquad hcub hcomp
    hmin hlow heavy huv hcap hweighted htri hcycle hrem hB0 hB1 hhalf hrows
    hTupper hremrow hb hc hcut hbudget moment rectangle overlap anchor

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
