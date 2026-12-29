import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Bound the residual edge count using both residual degrees and full degree squares. -/

open Finset

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (V : Type) [DecidableEq V] (S T : Finset V) (A : V → V → Prop) [DecidableRel A]
    (d : V → ℕ) (L K : ℕ),
    let f x := # (T.filter (A x))
    let g y := # (S.filter fun x => A x y)
    let z := ∑ x ∈ S, f x
    (∀ x ∈ S, ∀ y ∈ T, A x y → L ≤ d x+d y) →
    (∀ x ∈ S, ∀ y ∈ T, A x y → L+f x+g y≤K) →
    0<z → L^2*z≤((∑ x∈S,d x^2)+(∑ y∈T,d y^2))*(K-L)

def H2 : Prop :=
 ∀(V:Type)[Fintype V][DecidableEq V](G:SimpleGraph V)[DecidableRel G.Adj](u v)(c:G.Coloring (Fin 4)),
 let n:=Fintype.card V;let w:=n^2;let e:=G.edgeSet.ncard
 let A:=G.Adj;let N:=G.neighborSet;let d x:=(N x).ncard
 let E S:=(G.induce S).edgeSet.ncard;let U:=Set.univ;let R:=U\(N u∪N v)
 let B:=c.colorClass;let s i:=(B i).ncard
 let F i:=univ.filter (c ·=i)
 let p i j:=∑ x∈F i,∑ y∈F j,if A x y then 1 else 0;let q i:=∑ j,p i j;let b x i:=#(filter (A x) (F i));let M i:=∑ x∈F i,d x^2
 let z:=p 2 3;let D:=∑ x,d x^2;let T:=∑ x,d x^3
 let r:=s 2+s 3;let m:=s 0+s 1;let l:=(n-1)/2
 let K i:=if i<2 then s (1-i) else r-1;let L:=23*n/200+1;let C i j:=min m (K i+K j)
 G.CliqueFree 3→12≤n→w<8*e→25*e<4*w→n*e≤2*D→11240*D+931*n^3<14163*n*e→(∀I,G.IsIndepSet I→5*I.ncard<2*n)→¬G.Colorable 3→
 (∀x y,¬A x y→let W:=N x∪N y;2*W.ncard<n∧2*(n-W.ncard)^2<25*E (U\W))→10*n*e<6*D+n^3→
 3*n*D+8*e^2<2*w*e+6*T→(∀x,4*E (U\N x)<(n-1-d x)*(n-2*d x))→(∀x,L≤d x)→(∃x,1000*d x<313*n)→(∀x y,A x y→let k:=d x+d y;n≤2*k∧500*k<361*n∧k≤d u+d v)→A u v→1000*z<43*w→(let k:=2*r-3-l;r*z≤k*s 2*s 3∧(l+1)^2*z≤k*(M 2+M 3))→(∃ a b c,¬A a b∧¬A a c∧¬A b c∧n≤2*(N a∪N b∪N c).ncard)→(16≤n→∃ a b c d,a≠c∧b≠d∧A a b∧A b c∧A c d∧A d a)→(∀ x∈R,d x+(N x∩R).ncard<R.ncard)→
 B 0=N u→B 1=N v→B 2∪B 3=R→(∀ S,n≤2*S.ncard+1→w<50*E S)→(∀ i,L*s i≤q i∧q i≤ s i*K i∧M i+L*K i*s i≤(L+K i)*q i)→(∀ a:_→ℕ,T+(∑ i,(2*K i+a i)*a i*q i)≤∑ i,((K i+2*a i)*M i+K i*a i^2*s i))→
 (∀ i,i≥2→q i+p i 2+p i 3≤ s i*(r-1))→(∀ i j,i<2→2≤j→let k:=s j*(l-K i);p i j+z≤k∧(n≤2*(s i+s j)+1→w+50*z<50*k))→(∀ i,i<2→let a:=s i;let j:=1-i;let P:=p j 2+p j 3+z;4*P<(n-1-a)*(n-2*a)∧2*(n-a)^2<25*P)→(∀ w:Fin 4→ℚ,(∀ j,0≤w j∧w j≤1)→((n/2:ℕ):ℚ)≤∑ i,(s i:ℚ)*w i→
 (n:ℚ)^2<25*∑ i,∑ j,(p i j:ℚ)*w i*w j)→
 D≤ m*e→D=(∑ i,M i)→(∀ i,q i^2≤ s i*M i)→(∀ x i j,p i j+b x i*b x j≤ s i*s j)→(∀ i j,s j*q i+s i*q j≤l*(s i*s j-p i j)+C i j*p i j+∑ x,b x i*b x j)→(∀ i,let a:=s i;let t:=n-a;let Q:=q i;let X:=t*Q+a*(2*e);let Y:=l*(t*a);(i<2→X≤Y+m*Q)∧t*(X+l*Q+M i)+Q^2≤t*(Y+2*(∑ j,C i j*p i j)+a*Q))→False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have cardClass (i : Fin 4) : #(F i) = s i := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext x
    simp [F, SimpleGraph.Coloring.colorClass]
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
  have bound :
      ∀ x ∈ F 2, ∀ y ∈ F 3, G.Adj x y →
        (n+1)/2 + #((F 3).filter (G.Adj x)) +
          #((F 2).filter fun a => G.Adj a y) ≤ 2*(r-1) := by
    intro x hx y hy hxy
    have hxR := hrem x (subsetResidual x 2 (Or.inl rfl) hx)
    have hyR := hrem y (subsetResidual y 3 (Or.inr rfl) hy)
    change (N x).ncard + (N x ∩ R).ncard < R.ncard at hxR
    change (N y).ncard + (N y ∩ R).ncard < R.ncard at hyR
    rw [resCard] at hxR hyR
    have hxyD : n ≤ 2*((N x).ncard + (N y).ncard) := (heavy x y hxy).1
    have h₁ := countCap x 3 (Or.inr rfl)
    have h₂ := countCap y 2 (Or.inl rfl)
    have hf : (F 2).filter (fun a => G.Adj a y) = (F 2).filter (G.Adj y) := by
      ext a
      simp only [mem_filter]
      exact and_congr_right (fun _ => G.adj_comm a y)
    rw [hf]
    omega
  have lb (x : V) (_ : x ∈ F 2) (y : V) (_ : y ∈ F 3) (hxy : G.Adj x y) :
      (n+1)/2 ≤ (N x).ncard+(N y).ncard := by
    have h := (heavy x y hxy).1
    change n ≤ 2*((N x).ncard+(N y).ncard) at h
    omega
  have mixed := budget V (F 2) (F 3) G.Adj (fun x => (N x).ncard)
    ((n+1)/2) (2*(r-1)) lb bound
  simp only [card_filter] at mixed
  let z := ∑ x ∈ F 2, ∑ y ∈ F 3, if G.Adj x y then (1 : ℕ) else 0
  let M (i : Fin 4) := ∑ x ∈ F i, (N x).ncard^2
  let l := (n-1)/2
  let k := 2*r-3-l
  have thresh : (n+1)/2=l+1 := by
    dsimp only [l]
    change 12 ≤ n at hn
    omega
  have boundEq : 2*(r-1)-(n+1)/2=k := by
    rw [thresh]
    dsimp only [k]
    omega
  have combined : r*z≤k*s 2*s 3 ∧ (l+1)^2*z≤k*(M 2+M 3) := by
    by_cases hz : z=0
    · simp [hz]
    · have hz' := Nat.pos_of_ne_zero hz
      have hOld : r*z≤(2*(r-1)-(n+1)/2)*(s 2*s 3) := old hz'
      have hNew : ((n+1)/2)^2*z≤(M 2+M 3)*(2*(r-1)-(n+1)/2) := mixed hz'
      exact ⟨by simpa only [boundEq, ← Nat.mul_assoc] using hOld,
        by
          rw [← thresh, ← boundEq, Nat.mul_comm (2*(r-1)-(n+1)/2)]
          exact hNew⟩
  exact finish V G u v c hTF hn hlo hhi hD hm hAlpha hnot3 hpair hquad hcub hcomp
    hmin hlow heavy huv hcap combined
    htri hcycle hrem hB0 hB1 hB23 hhalf hrows hTupper hremrow hb hc hcut
    cap parts moment rectangle overlap anchor

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
