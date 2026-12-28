import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R2

/-!
When the residual has nine vertices, add an independent set of three or
four residual vertices to the larger root neighborhood. The nonadjacent
neighborhood bound controls the cross edges. A larger residual has at
least ten vertices and forces order at least twenty-one.
-/

open Finset
open scoped BigOperators

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V),
  let n := Fintype.card V
  let N := G.neighborSet
  let R := Set.univ \ (N u ∪ N v)
  G.CliqueFree 3 → 19 ≤ n → R.ncard = 9 →
  (∀ x y, ¬G.Adj x y → 2*(N x∪N y).ncard < n) →
  (∀ x, 200*(N x).ncard < 69*n) → G.Adj u v → (N u).ncard ≤ (N v).ncard →
  n < 2*((N u).ncard + (N v).ncard) → 8*((N u).ncard + (N v).ncard) < 5*n →
  ∀ (f : Fin 7 → R) (c : R → Fin 7), Function.Injective f → (∀ i, c (f i)=i) →
  (∀ x i, G.Adj (f i).1 x.1 ↔ i=c x-1∨i=c x+1) →
  (∀ x y, G.Adj x.1 y.1 → c x+1=c y∨c y+1=c x) →
  (∃ x y, c x+1=c y ∧ ¬G.Adj x.1 y.1) →
  ∃ S : Set V, n ≤ 2*S.ncard+1 ∧ 50*(G.induce S).edgeSet.ncard ≤ n^2

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V),
  let n := Fintype.card V
  let e := G.edgeSet.ncard
  let N := G.neighborSet
  let d x := (N x).ncard
  let t := ∑ x,d x^2
  let E (S : Set V) := (G.induce S).edgeSet.ncard
  let R := Set.univ \ (N u∪N v)
  G.CliqueFree 3 → 21≤n → 10≤R.ncard → 2*R.ncard≤E R+7 → 197*n^2<2000*e → 9*e≤n^2 → ¬G.Colorable 4 →
  11240*t+931*n^3<14163*n*e →
  (∀ I,G.IsIndepSet I → 8*I.ncard<3*n) →
  (¬∃ c : V→Fin 5,∀ x y,G.Adj x y → c x+1=c y∨c y+1=c x) →
  (∀ x y,¬G.Adj x y → 2*(N x∪N y).ncard<n) →
  10*n*e<6*t+n^3 → 3*n*t+8*e^2<2*n^2*e+6*(∑ x,d x^3) →
  (∀ x,4*E (Set.univ \ N x)<(n-1-d x)*(n-2*d x)) →
  (∀ x,200*d x<69*n) → (∃ x,4*d x<n) →
  G.Adj u v → d u≤d v → n<2*(d u+d v) → 93*n<500*d u →
  (∀ x y,G.Adj x y → d x+d y≤d u+d v) → 8*(d u+d v)<5*n →
  3*n^2<500*E R → 250*E R<11*n^2 →
  (∃ x y,G.Adj x y∧2*(d x+d y)<n) →
  (∃ x y z,¬G.Adj x y∧¬G.Adj x z∧¬G.Adj y z∧n≤2*(N x∪N y∪N z).ncard) →
  (26≤n → ∃ a b c s,a≠c∧b≠s∧G.Adj a b∧G.Adj b c∧G.Adj c s∧G.Adj s a) →
  ∀ f : Fin 7 → R, let a i (x : R) := G.Adj (f i).1 x.1
  Function.Injective f → (∀ i,a i (f (i+1))) →
  ∀ c : R→Fin 7, (∀ i,c (f i)=i) →
  (∀ x i,a i x ↔ i=c x-1∨i=c x+1) →
  (∀ x y,G.Adj x.1 y.1 → c x+1=c y∨c y+1=c x) →
  (∀ i,¬(G.induce {x | ∀ hx : x∈R,c ⟨x,hx⟩=i}).Colorable 2) →
  (∃ x y,c x+1=c y∧¬G.Adj x.1 y.1) →
  (∀ w : V→ℚ,(∀ x,0≤w x∧w x≤1) → (↑(n/2) : ℚ)≤∑ x,w x →
    (n : ℚ)^2<25*∑ x,∑ y,if G.Adj x y then w x*w y else 0) →
  ∃ S : Set V,n≤2*S.ncard+1∧50*E S≤n^2

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R2.H2 := by
  classical
  intro hsmall hlarge V _ G _ u v
  dsimp only
  intro htf hn hr hEdges helo hehi hcol hm2 hind hc5 hpair hml hm3 hcomp hdeg hlow
    huv hord hheavy hdu hmax hsum hrlo hrhi hedge htriple hc4 f finj cycle c fixes sides step
    obstruct missing cut
  let A := G.neighborSet u
  let B := G.neighborSet v
  let R := Set.univ \ (A ∪ B)
  by_cases h : R.ncard = 9
  · exact hsmall V G u v htf hn h hpair hdeg huv hord hheavy hsum f c finj fixes sides step missing
  · have hAB : Disjoint A B := Set.disjoint_left.2 fun z ha hb =>
      (G.isIndepSet_neighborSet_of_triangleFree htf z) ha.symm hb.symm huv.ne huv
    have hcard : A.ncard + B.ncard + R.ncard = Fintype.card V := by
      simpa [R, A, B, ← Set.compl_eq_univ_sdiff, Set.ncard_union_eq hAB, Nat.card_eq_fintype_card]
        using Set.ncard_add_ncard_compl (A ∪ B)
    change 9 ≤ R.ncard at hr
    change Fintype.card V < 2*(A.ncard+B.ncard) at hheavy
    exact hlarge V G u v htf (by omega) (by change 10 ≤ R.ncard; omega)
      hEdges helo hehi hcol hm2 hind hc5 hpair hml hm3
      hcomp hdeg hlow huv hord hheavy hdu hmax hsum hrlo hrhi hedge htriple hc4 f finj cycle c
      fixes sides step obstruct missing cut

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R2_H2_R1
