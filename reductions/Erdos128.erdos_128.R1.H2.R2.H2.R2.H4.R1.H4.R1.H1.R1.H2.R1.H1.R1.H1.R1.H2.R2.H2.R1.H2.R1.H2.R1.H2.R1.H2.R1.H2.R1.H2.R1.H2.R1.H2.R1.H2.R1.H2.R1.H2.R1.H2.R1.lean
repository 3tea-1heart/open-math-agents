import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Allow a subset of the remainder to enter at full weight before the uniform fill. -/

open Finset
open scoped BigOperators

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (P Q : Finset V) (n h : ℕ),
    let r := #Q
    let j := h - #P
    let E (S : Finset V) := (G.induce (S : Set V)).edgeSet.ncard
    Disjoint P Q → 0 < r → h ≤ #P + r →
    (∀ w : V → ℚ, (∀ x, 0 ≤ w x ∧ w x ≤ 1) → (h : ℚ) ≤ ∑ x, w x →
      (n : ℚ)^2 < 25 * ∑ x, ∑ y, if G.Adj x y then w x * w y else 0) →
    n^2 * r^2 + 50 * j * (r - j) * E Q <
      50 * j * r * E (P ∪ Q) + 50 * r * (r - j) * E P

def H2 : Prop :=
∀(V:Type)[Fintype V](G:SimpleGraph V)[DecidableRel G.Adj](u v:V),
let A:=G.Adj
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
let z:=E R
G.CliqueFree 3→27≤n→d u+d v+r=n→11≤r→2*r≤z+7→197*n^2<2000*e→9*e≤n^2→¬G.Colorable 4→
11240*t+931*n^3<14163*n*e→
(∀ I,G.IsIndepSet I→8*I.ncard<3*n)→
(¬∃ c:V→Fin 5,∀ x y,A x y→c x+1=c y∨c y+1=c x)→
(∀ x y,¬A x y→2*(N x∪N y).ncard<n)→
10*n*e<6*t+n^3→3*n*t+8*e^2<2*n^2*e+6*(∑ x,d x^3)→
(∀ x,4*E (Set.univ \ N x)<(n-1-d x)*(n-2*d x))→(∀ x,200*d x<69*n)→(∃ x,4*d x<n)→
A u v→d u≤d v→n<2*(d u+d v)→93*n<500*d u→
(∀ x y,A x y→d x+d y≤d u+d v)→8*(d u+d v)<5*n→
3*n^2<500*z→250*z<11*n^2→
(∃ x y,A x y∧2*(d x+d y)<n)→
(∃ x y z,¬A x y∧¬A x z∧¬A y z∧n≤2*(N x∪N y∪N z).ncard)→
(26≤n→∃ a b c s,a≠c∧b≠s∧A a b∧A b c∧A c s∧A s a)→
∀ f:Fin 7→R, Function.Injective f→
∀ c:R→Fin 7, (∀ i,c (f i)=i)→
(∀ x i,A (f i).1 x.1 ↔ i=c x-1∨i=c x+1)→
(∀ x y,A x.1 y.1→c x+1=c y∨c y+1=c x)→
(∀ i,∃ x:R,c x=i∧(N x.1∩N u).Nonempty∧(N x.1∩N v).Nonempty)→
(∃ x y,c x+1=c y∧¬A x.1 y.1)→
let s i:=({x|∃ hx:x∈R,c ⟨x,hx⟩=i}:Set V).ncard
(∀ i,0<s i)→(∑ i,s i)=r→
(∀ i,d v+s (i-1)+s (i+1)+(if s i=1 then 1 else 0)≤ m)→
(∀ r p,r=d v∧p=d u∨r=d u∧p=d v→∀ i,
let j:=h-r
let k j:=m-p-s (j-1)-s (j+1)
3≤j→j ≤ s i+s (i+2)+s (i+4)→
n^2<50*(k i+k (i+2)+k (i+4)+(j-3)*(m-p-2)))→
(∀ w:V→ℚ,(∀ x,0≤w x∧w x≤1)→(h:ℚ)≤∑ x,w x→
(n:ℚ)^2<25*∑ x,∑ y,if A x y then w x*w y else 0)→
(∀ a b,a=u∧b=v∨a=v∧b=u→let p:=m-d a
let j:=h-d b
(∀ k≤7,h≤d b+k→
7*(n^2/50+1)+2*k*r≤7*((if k=7 then 7 else 2*k-7)+k*p))∧
n^2*r^2+50*j*(2*r-j)*z<50*j*r^2*p∧
(∀ I⊆R,G.IsIndepSet I→z+n^2/50 < max j (r-I.ncard)*p)∧
(∀ i,z+n^2/50 < max j (r-(s i+s (i+2)+s (i+4)))*p)∧
(∀ I⊆R,let B:=N b∪I
let l:=(R\I).ncard
let k:=h-B.ncard
0<l→n^2*l^2+50*k*(l-k)*E (R\I)<50*k*l*E (Set.univ\N a)+50*l*(l-k)*E B))→
∃ S:Set V,n≤2*S.ncard+1∧50*E S≤n^2

set_option maxHeartbeats 6000000 in
theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro fill residual
  classical
  intro V _ G _ u v
  dsimp only
  intro htf hn hpart hr hEdges helo hehi hcol hm2 hind hc5 hpair hml hm3 hcomp hdeg hlow
    huv hord hheavy hdu hmax hsum hrlo hrhi hedge htriple hc4 f finj c fixes sides step
    mixed missing hpos htot hcap previous cut bounds
  refine residual V G u v htf hn hpart hr hEdges helo hehi hcol hm2 hind hc5 hpair hml hm3
    hcomp hdeg hlow huv hord hheavy hdu hmax hsum hrlo hrhi hedge htriple hc4 f finj c
    fixes sides step mixed missing hpos htot hcap previous cut ?_
  let n := Fintype.card V
  let N := G.neighborSet
  let R := Set.univ \ (N u ∪ N v)
  have oriented (a b : V) (ha : G.Adj a b) (hR : Set.univ \ (N a ∪ N b) = R)
      (hpart' : (N a).ncard + (N b).ncard + R.ncard = n)
      (I : Set V) (hI : I ⊆ R) :
      let B := N b ∪ I
      let Q := R \ I
      let k := n/2 - B.ncard
      let l := Q.ncard
      let E (S : Set V) := (G.induce S).edgeSet.ncard
      0 < l → n^2*l^2 + 50*k*(l-k)*E Q <
        50*k*l*E (Set.univ \ N a) + 50*l*(l-k)*E B := by
    dsimp only
    intro hl
    let B := N b ∪ I
    let T := R \ I
    let P := B.toFinset
    let Q := T.toFinset
    have hP : (↑P : Set V) = B := Set.coe_toFinset _
    have hQ : (↑Q : Set V) = T := Set.coe_toFinset _
    have hcP : #P = B.ncard := (Set.ncard_eq_toFinset_card' _).symm
    have hcQ : #Q = T.ncard := (Set.ncard_eq_toFinset_card' _).symm
    have hmiss : ∀ ⦃x⦄, x ∈ R → x ∉ N b := by
      intro x hx
      rw [← hR] at hx
      exact fun hb => hx.2 (Or.inr hb)
    have hd : Disjoint P Q := by
      rw [← Finset.disjoint_coe, hP, hQ]
      refine Set.disjoint_left.mpr ?_
      intro x hx hxT
      rcases hx with hb | hi
      · exact hmiss hxT.1 hb
      · exact hxT.2 hi
    have hsplit : B ∪ T = N b ∪ R := by
      ext x
      change (x ∈ N b ∨ x ∈ I) ∨ (x ∈ R ∧ x ∉ I) ↔ x ∈ N b ∨ x ∈ R
      constructor
      · rintro ((hb | hi) | ⟨hr', _⟩)
        · exact Or.inl hb
        · exact Or.inr (hI hi)
        · exact Or.inr hr'
      · rintro (hb | hr')
        · exact Or.inl (Or.inl hb)
        · by_cases hi : x ∈ I
          · exact Or.inl (Or.inr hi)
          · exact Or.inr ⟨hr', hi⟩
    have hcard : #P + #Q = (N b).ncard + R.ncard := by
      rw [← Finset.card_union_of_disjoint hd, ← Set.ncard_coe_finset, Finset.coe_union,
        hP, hQ, hsplit, Set.ncard_union_eq (Set.disjoint_left.mpr fun _ hb hr' => hmiss hr' hb)]
    have hp : 200 * (N a).ncard < 69 * n := hdeg a
    have hm : n/2 ≤ #P + #Q := by omega
    have hUnion : (↑(P ∪ Q) : Set V) = Set.univ \ N a := by
      rw [Finset.coe_union, hP, hQ, hsplit, ← hR]
      ext x
      have hDisjoint : x ∈ N b → x ∉ N a := by
        intro hxb hxa
        exact (G.isIndepSet_neighborSet_of_triangleFree htf x)
          (show G.Adj x a from (show G.Adj a x from hxa).symm)
          (show G.Adj x b from (show G.Adj b x from hxb).symm) ha.ne ha
      simp only [Set.mem_union, Set.mem_sdiff, Set.mem_univ, true_and]
      constructor
      · rintro (hb | hr')
        · exact hDisjoint hb
        · exact fun hx => hr' (Or.inl hx)
      · intro hx
        by_cases hb : x ∈ N b
        · exact Or.inl hb
        · exact Or.inr (fun h => h.elim hx hb)
    have hQpos : 0 < #Q := by
      rw [hcQ]
      exact hl
    have hout := fill V G P Q n (n/2) hd hQpos hm cut
    dsimp only at hout
    rw [hQ, hP, hUnion, hcP, hcQ] at hout
    exact hout
  intro a b orient
  rcases orient with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · subst a
    subst b
    obtain ⟨small, uniform, _, indep, three⟩ := bounds _ _ (Or.inl ⟨rfl,rfl⟩)
    exact ⟨small, uniform, indep, three, oriented u v huv rfl hpart⟩
  · subst a
    subst b
    obtain ⟨small, uniform, _, indep, three⟩ := bounds _ _ (Or.inr ⟨rfl,rfl⟩)
    exact ⟨small, uniform, indep, three,
      oriented v u huv.symm (by rw [Set.union_comm]) (by simpa [Nat.add_comm] using hpart)⟩

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
