import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1

/-!
Each residual class contains a vertex that meets both endpoint neighborhoods.
Otherwise that class and the two neighborhoods admit a two-coloring.
Split on whether every residual vertex meets both neighborhoods.
-/

open Finset
open scoped BigOperators

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1

private lemma mixedClass {V : Type} (G : SimpleGraph V) (u v : V)
    (htf : G.CliqueFree 3)
    (c : (Set.univ \ (G.neighborSet u ∪ G.neighborSet v) : Set V) → Fin 7)
    (hc : ∀ x y, G.Adj x.1 y.1 → c x+1=c y ∨ c y+1=c x)
    (i : Fin 7)
    (hobs : ¬(G.induce {x | ∀ hx : x ∈ Set.univ \ (G.neighborSet u ∪ G.neighborSet v),
      c ⟨x,hx⟩=i}).Colorable 2) :
    ∃ x, c x=i ∧ (∃ a,G.Adj u a ∧ G.Adj x.1 a) ∧ (∃ b,G.Adj v b ∧ G.Adj x.1 b) := by
  classical
  by_contra h
  apply hobs
  let R := Set.univ \ (G.neighborSet u ∪ G.neighborSet v)
  let P : Set V := {x | ∀ hx : x ∈ R, c ⟨x,hx⟩=i}
  let A (x : V) := ∃ a, G.Adj u a ∧ G.Adj x a
  let B (x : V) := ∃ b, G.Adj v b ∧ G.Adj x b
  have inR (x : V) (hu : ¬G.Adj u x) (hv : ¬G.Adj v x) : x ∈ R :=
    ⟨Set.mem_univ x, fun hx => hx.elim hu hv⟩
  have hf (x : P) (hx : x.1 ∈ R) (ha : A x.1) : ¬B x.1 :=
    fun hb => h ⟨⟨x.1,hx⟩,x.2 hx,ha,hb⟩
  have hind (x y : P) (hx : x.1 ∈ R) (hy : y.1 ∈ R) (hxy : G.Adj x.1 y.1) : False := by
    have hh := hc ⟨x.1,hx⟩ ⟨y.1,hy⟩ hxy
    have hne : i+1 ≠ i := (by decide : ∀ j : Fin 7, j+1 ≠ j) i
    rw [x.2 hx, y.2 hy] at hh
    exact hh.elim hne hne
  let paint (x : P) : Fin 2 :=
    if G.Adj u x.1 then 0 else if G.Adj v x.1 then 1 else if A x.1 then 1 else 0
  refine ⟨SimpleGraph.Coloring.mk paint ?_⟩
  intro x y hxy
  change G.Adj x.1 y.1 at hxy
  by_cases hxu : G.Adj u x.1 <;> by_cases hyu : G.Adj u y.1 <;>
    by_cases hxv : G.Adj v x.1 <;> by_cases hyv : G.Adj v y.1
  all_goals try exact ((G.isIndepSet_neighborSet_of_triangleFree htf u)
    hxu hyu hxy.ne hxy).elim
  all_goals try exact ((G.isIndepSet_neighborSet_of_triangleFree htf v)
    hxv hyv hxy.ne hxy).elim
  all_goals try exact (hind x y (inR _ hxu hxv) (inR _ hyu hyv) hxy).elim
  all_goals simp only [paint, hxu, hyu, hxv, hyv, if_true, if_false]
  all_goals first
    | decide
    | simp [show A y.1 from ⟨x.1,hxu,hxy.symm⟩]
    | simp [show A x.1 from ⟨y.1,hyu,hxy⟩]
    | simp [show ¬A y.1 from fun ha =>
        hf y (inR _ hyu hyv) ha ⟨x.1,hxv,hxy.symm⟩]
    | simp [show ¬A x.1 from fun ha =>
        hf x (inR _ hxu hxv) ha ⟨y.1,hyv,hxy⟩]

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V),
  let n := Fintype.card V
  let e := G.edgeSet.ncard
  let N := G.neighborSet
  let d x := (N x).ncard
  let t := ∑ x,d x^2
  let E (S : Set V) := (G.induce S).edgeSet.ncard
  let R := Set.univ \ (N u∪N v)
  G.CliqueFree 3 → 12≤n → 197*n^2<2000*e → 9*e≤n^2 → ¬G.Colorable 4 →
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
  ∀ c : R→Fin 7, let s i := Nat.card {x : R // c x=i}
  Function.Surjective c →
  (∀ x y,G.Adj x.1 y.1 ↔ c x+1=c y∨c y+1=c x) →
  (∀ i,¬(G.induce {x | ∀ hx : x∈R,c ⟨x,hx⟩=i}).Colorable 2) →
  E R=(∑ i,s i*s (i+1)) →
  (∀ x : R,((G.induce R).neighborSet x).ncard=s (c x+1)+s (c x-1)) →
  (∑ i,s i)=R.ncard →
  (∀ x : V,∃ i,∀ y : R,G.Adj x y.1 → c y=i∨c y=i+2∨c y=i+4) →
  (∀ i,2*(d v+s i+s (i+2)+s (i+4))+1<n) →
  let m (x : R) := (∃ a,G.Adj u a∧G.Adj x.1 a) ∧ (∃ b,G.Adj v b∧G.Adj x.1 b)
  (∀ i,∃ x,c x=i∧m x) →
  (∀ x,m x) →
  (∀ w : V→ℚ,(∀ x,0≤w x∧w x≤1) → (↑(n/2) : ℚ)≤∑ x,w x →
    (n : ℚ)^2<25*∑ x,∑ y,if G.Adj x y then w x*w y else 0) →
  ∃ S : Set V,n≤2*S.ncard+1∧50*E S≤n^2

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V),
  let n := Fintype.card V
  let e := G.edgeSet.ncard
  let N := G.neighborSet
  let d x := (N x).ncard
  let t := ∑ x,d x^2
  let E (S : Set V) := (G.induce S).edgeSet.ncard
  let R := Set.univ \ (N u∪N v)
  G.CliqueFree 3 → 12≤n → 197*n^2<2000*e → 9*e≤n^2 → ¬G.Colorable 4 →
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
  ∀ c : R→Fin 7, let s i := Nat.card {x : R // c x=i}
  Function.Surjective c →
  (∀ x y,G.Adj x.1 y.1 ↔ c x+1=c y∨c y+1=c x) →
  (∀ i,¬(G.induce {x | ∀ hx : x∈R,c ⟨x,hx⟩=i}).Colorable 2) →
  E R=(∑ i,s i*s (i+1)) →
  (∀ x : R,((G.induce R).neighborSet x).ncard=s (c x+1)+s (c x-1)) →
  (∑ i,s i)=R.ncard →
  (∀ x : V,∃ i,∀ y : R,G.Adj x y.1 → c y=i∨c y=i+2∨c y=i+4) →
  (∀ i,2*(d v+s i+s (i+2)+s (i+4))+1<n) →
  let m (x : R) := (∃ a,G.Adj u a∧G.Adj x.1 a) ∧ (∃ b,G.Adj v b∧G.Adj x.1 b)
  (∀ i,∃ x,c x=i∧m x) →
  (∃ x y,c y=c x∧¬m x∧m y) →
  (∀ w : V→ℚ,(∀ x,0≤w x∧w x≤1) → (↑(n/2) : ℚ)≤∑ x,w x →
    (n : ℚ)^2<25*∑ x,∑ y,if G.Adj x y then w x*w y else 0) →
  ∃ S : Set V,n≤2*S.ncard+1∧50*E S≤n^2

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro hboth hmissing V _ G _ u v
  dsimp only
  intro htf hn helo hehi hcol hm2 hind hc5 hpair hml hm3 hcomp hdeg hlow
    huv hord hheavy hdu hmax hsum hrlo hrhi hedge htriple hc4 c surj hc obs hs hdegree hsize
    hprofile hshort cut
  classical
  let R := Set.univ \ (G.neighborSet u ∪ G.neighborSet v)
  let m (x : R) := (∃ a,G.Adj u a ∧ G.Adj x.1 a) ∧ (∃ b,G.Adj v b ∧ G.Adj x.1 b)
  have hm : ∀ i,∃ x,c x=i ∧ m x :=
    fun i => mixedClass G u v htf c (fun x y => (hc x y).mp) i (obs i)
  by_cases hall : ∀ x,m x
  · exact hboth V G u v htf hn helo hehi hcol hm2 hind hc5 hpair hml hm3 hcomp hdeg hlow
      huv hord hheavy hdu hmax hsum hrlo hrhi hedge htriple hc4 c surj hc obs hs hdegree hsize
      hprofile hshort hm hall cut
  · obtain ⟨x,hx⟩ := not_forall.mp hall
    obtain ⟨y,hy,hmixed⟩ := hm (c x)
    exact hmissing V G u v htf hn helo hehi hcol hm2 hind hc5 hpair hml hm3 hcomp hdeg hlow
      huv hord hheavy hdu hmax hsum hrlo hrhi hedge htriple hc4 c surj hc obs hs hdegree hsize
      hprofile hshort hm ⟨x,y,hy,hx,hmixed⟩ cut

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
