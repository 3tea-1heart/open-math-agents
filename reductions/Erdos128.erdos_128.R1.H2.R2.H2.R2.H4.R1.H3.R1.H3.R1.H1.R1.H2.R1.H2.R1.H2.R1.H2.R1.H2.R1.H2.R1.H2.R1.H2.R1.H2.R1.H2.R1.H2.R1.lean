import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Weight the residual vertex degree bound by the full degree. -/

open Finset

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (V : Type) [DecidableEq V] (S T : Finset V) (A : V → V → Prop) [DecidableRel A]
    (d : V → ℕ) (L K : ℕ),
    let f x := # (T.filter (A x))
    let g y := # (S.filter fun x => A x y)
    let z := ∑ x ∈ S, f x
    (∀ x ∈ S, ∀ y ∈ T, A x y → L ≤ d x+d y) →
    (∀ x ∈ S, d x+f x≤K) → (∀ y ∈ T, d y+g y≤K) →
    L*z+(∑ x∈S,d x^2)+(∑ y∈T,d y^2)≤K*((∑ x∈S,d x)+(∑ y∈T,d y))

def H2 : Prop :=
 ∀(V:Type)[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](u v)(c:G.Coloring (Fin 4)),
 let n:=Fintype.card V;let w:=n^2;let e:=G.edgeSet.ncard
 let A:=G.Adj;let N:=G.neighborSet;let d x:=(N x).ncard
 let E S:=(G.induce S).edgeSet.ncard;let U:=Set.univ
 let B:=c.colorClass;let R:=B 2∪B 3;let s i:=(B i).ncard
 let F i:=univ.filter (c ·=i)
 let p i j:=∑ x∈F i,∑ y∈F j,if A x y then 1 else 0;let q i:=∑ j,p i j;let b x i:=#(filter (A x) (F i));let M i:=∑ x∈F i,d x^2
 let z:=p 2 3;let T:=∑ x,d x^3;let D:=∑ i,M i
 let r:=s 2+s 3;let m:=s 0+s 1;let l:=(n-1)/2
 let K i:=if i<2 then s (1-i) else r-1;let L:=23*n/200+1;let C i j:=min m (K i+K j)
 G.CliqueFree 3→12≤n→w<8*e→25*e<4*w→n*e≤2*D→11240*D+931*n^3<14163*n*e→(∀I,G.IsIndepSet I→5*I.ncard<2*n)→¬G.Colorable 3→
 (∀x y,¬A x y→let W:=N x∪N y;2*W.ncard<n∧2*(n-W.ncard)^2<25*E (U\W))→10*n*e<6*D+n^3→
 3*n*D+8*e^2<2*w*e+6*T→(∀x,4*E (U\N x)<(n-1-d x)*(n-2*d x))→(∀x,L≤d x)→(∃x,1000*d x<313*n)→(∀x y,A x y→let k:=d x+d y;n≤2*k∧500*k<361*n∧k≤d u+d v)→A u v→1000*z<43*w→(let k:=2*r-3-l;r*z≤k*s 2*s 3∧(l+1)^2*z≤k*(M 2+M 3)∧(l+1)*z+M 2+M 3≤(r-1)*(q 2+q 3))→(∃a b c,¬A a b∧¬A a c∧¬A b c∧n≤2*(N a∪N b∪N c).ncard)→(16≤n→∃ a b c d,a≠c∧b≠d∧A a b∧A b c∧A c d∧A d a)→(∀x∈R,d x+(N x∩R).ncard<R.ncard)→
 B 0=N u→B 1=N v→(∀S,n≤2*S.ncard+1→w<50*E S)→(∀i,L*s i≤q i∧q i≤ s i*K i∧M i+L*K i*s i≤(L+K i)*q i)→(∀a:_→ℕ,T+(∑ i,(2*K i+a i)*a i*q i)≤∑ i,((K i+2*a i)*M i+K i*a i^2*s i))→
 (∀i,i≥2→q i+p i 2+p i 3≤ s i*(r-1))→(∀i j,i<2→2≤j→let k:=s j*(l-K i);p i j+z≤k∧(n≤2*(s i+s j)+1→w+50*z<50*k))→(∀i,i<2→let a:=s i;let j:=1-i;let P:=p j 2+p j 3+z;4*P<(n-1-a)*(n-2*a)∧2*(n-a)^2<25*P)→(∀w:Fin 4→ℚ,(∀j,0≤w j∧w j≤1)→((n/2:ℕ):ℚ)≤∑ i,(s i:ℚ)*w i→
 (n:ℚ)^2<25*∑ i,∑ j,(p i j:ℚ)*w i*w j)→
 D≤ m*e→(∀i,q i^2≤ s i*M i)→(∀x i j,p i j+b x i*b x j≤ s i*s j)→(∀i j,s j*q i+s i*q j≤l*(s i*s j-p i j)+C i j*p i j+∑ x,b x i*b x j)→(∀i,let a:=s i;let t:=n-a;let Q:=q i;let X:=t*Q+a*(2*e);let Y:=l*(t*a);(i<2→X≤Y+m*Q)∧t*(X+l*Q+M i)+Q^2≤t*(Y+2*(∑ j,C i j*p i j)+a*Q))→False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro budget finish V _ _ G _ u v c
  dsimp only
  intro hTF hn hlo hhi hD hm hAlpha hnot3 hpair hquad hcub hcomp hmin hlow
    heavy huv hcap old htri hcycle hrem hB0 hB1 hB23 hhalf hrows hTupper
    hremrow hb hc hcut cap parts moment rectangle overlap anchor
  let F (i : Fin 4) := univ.filter (fun x : V => c x = i)
  let s (i : Fin 4) := (c.colorClass i).ncard
  let N := G.neighborSet
  let R := Set.univ \ (N u ∪ N v)
  let r := s 2+s 3
  let n := Fintype.card V
  change c.colorClass 2 ∪ c.colorClass 3 = R at hB23
  have resCard : R.ncard = r := by
    have hd : Disjoint (c.colorClass 2) (c.colorClass 3) := by
      refine Set.disjoint_left.mpr (fun x hx hy => ?_)
      change c x = 2 at hx
      change c x = 3 at hy
      exact (by decide : (2 : Fin 4) ≠ 3) (hx.symm.trans hy)
    rw [← hB23, Set.ncard_union_eq hd]
  have subsetResidual (x : V) (i : Fin 4) (hi : i = 2 ∨ i = 3) (hx : x ∈ F i) :
      x ∈ R := by
    have hc' : x ∈ c.colorClass i := (mem_filter.mp hx).2
    rw [← hB23]
    rcases hi with rfl | rfl
    · exact Set.mem_union_left _ hc'
    · exact Set.mem_union_right _ hc'
  have countCap (x : V) (i : Fin 4) (hi : i = 2 ∨ i = 3) :
      #((F i).filter (G.Adj x)) ≤ (N x ∩ R).ncard := by
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard ?_ (Set.toFinite _)
    intro y hy
    obtain ⟨hyi, hxy⟩ := mem_filter.mp (mem_coe.mp hy)
    exact ⟨hxy, subsetResidual y i hi hyi⟩
  let d (x : V) := (N x).ncard
  let a (x y : V) : ℕ := if G.Adj x y then 1 else 0
  let p (i j : Fin 4) := ∑ x ∈ F i, ∑ y ∈ F j, a x y
  let q (i : Fin 4) := ∑ j, p i j
  let M (i : Fin 4) := ∑ x ∈ F i, d x^2
  let z := p 2 3
  let l := (n-1)/2
  let k := 2*r-3-l
  have splitColors (f : V → ℕ) : (∑ x, f x) = ∑ i, ∑ x ∈ F i, f x :=
    (sum_fiberwise_of_maps_to (g := c) (s := univ) (t := univ) (by simp) f).symm
  have degreeSum (x : V) : (∑ y, a x y) = d x := by
    unfold d N
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_card, G.card_neighborSet_eq_degree,
      SimpleGraph.degree, G.neighborFinset_eq_filter, card_filter]
  have row (i : Fin 4) : q i = ∑ x ∈ F i, d x := by
    unfold q p
    rw [sum_comm]
    exact sum_congr rfl fun x _ => (splitColors (a x)).symm.trans (degreeSum x)
  have vertexCap (i j : Fin 4) (hi : i = 2 ∨ i = 3) (hj : j = 2 ∨ j = 3)
      (x : V) (hx : x ∈ F i) : d x+#((F j).filter (G.Adj x))≤r-1 := by
    have hr := hrem x (subsetResidual x i hi hx)
    change d x+(N x∩R).ncard<R.ncard at hr
    rw [resCard] at hr
    have hc := countCap x j hj
    omega
  have lb (x : V) (_ : x ∈ F 2) (y : V) (_ : y ∈ F 3) (hxy : G.Adj x y) :
      l+1 ≤ d x+d y := by
    have h := (heavy x y hxy).1
    change n ≤ 2*(d x+d y) at h
    dsimp only [l]
    change 12 ≤ n at hn
    omega
  have capT (y : V) (hy : y ∈ F 3) :
      d y+#((F 2).filter (fun x => G.Adj x y))≤r-1 := by
    have hf : (F 2).filter (fun x => G.Adj x y) = (F 2).filter (G.Adj y) := by
      ext x
      simp only [mem_filter]
      exact and_congr_right (fun _ => G.adj_comm x y)
    rw [hf]
    exact vertexCap 3 2 (Or.inr rfl) (Or.inl rfl) y hy
  have weighted : (l+1)*z+M 2+M 3≤(r-1)*(q 2+q 3) := by
    rw [row 2, row 3]
    simpa only [card_filter, z, p, a, M] using
      (budget V (F 2) (F 3) G.Adj d (l+1) (r-1) lb
        (vertexCap 2 3 (Or.inl rfl) (Or.inr rfl)) capT)
  have combined : r*z≤k*s 2*s 3 ∧ (l+1)^2*z≤k*(M 2+M 3) ∧
      (l+1)*z+M 2+M 3≤(r-1)*(q 2+q 3) :=
    ⟨old.1, old.2, weighted⟩
  change (∑ x, d x^2) = ∑ i, M i at parts
  change n*G.edgeSet.ncard≤2*(∑ x,d x^2) at hD
  change 11240*(∑ x,d x^2)+931*n^3<14163*n*G.edgeSet.ncard at hm
  change 10*n*G.edgeSet.ncard<6*(∑ x,d x^2)+n^3 at hquad
  change 3*n*(∑ x,d x^2)+8*G.edgeSet.ncard^2<
    2*n^2*G.edgeSet.ncard+6*(∑ x,d x^3) at hcub
  change (∑ x,d x^2)≤(s 0+s 1)*G.edgeSet.ncard at cap
  rw [parts] at hD hm hquad hcub cap
  change (∀ x ∈ R, d x+(N x∩R).ncard<R.ncard) at hrem
  rw [← hB23] at hrem
  exact finish V G u v c hTF hn hlo hhi hD hm hAlpha hnot3 hpair hquad hcub hcomp
    hmin hlow heavy huv hcap combined htri hcycle hrem hB0 hB1 hhalf hrows hTupper
    hremrow hb hc hcut cap moment rectangle overlap anchor

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
