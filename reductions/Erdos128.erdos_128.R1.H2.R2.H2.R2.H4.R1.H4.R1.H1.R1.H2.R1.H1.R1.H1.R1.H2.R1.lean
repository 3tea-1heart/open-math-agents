import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1

/-!
If a missing consecutive pair has a common neighbor, it gives a five-cycle
with four residual vertices and one outside vertex. Otherwise all consecutive
pairs have disjoint neighborhoods. A missing pair then has degree sum
less than half the number of vertices.
-/

open Finset
open scoped BigOperators

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1

private lemma no_shared_class (i j k : Fin 7) (h : i + 1 = j)
    (hik : i + 1 = k ∨ k + 1 = i) (hjk : j + 1 = k ∨ k + 1 = j) : False :=
  (by decide : ∀ i j k : Fin 7, i + 1 = j →
    (i + 1 = k ∨ k + 1 = i) → (j + 1 = k ∨ k + 1 = j) → False) i j k h hik hjk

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
  ∀ f : Fin 7 → R, let a i (x : R) := G.Adj (f i).1 x.1
  Function.Injective f → (∀ i,a i (f (i+1))) →
  ∀ c : R→Fin 7, (∀ i,c (f i)=i) →
  (∀ x i,a i x ↔ i=c x-1∨i=c x+1) →
  (∀ x y,G.Adj x.1 y.1 → c x+1=c y∨c y+1=c x) →
  (∀ i,¬(G.induce {x | ∀ hx : x∈R,c ⟨x,hx⟩=i}).Colorable 2) →
  (∃ (x y : R) (z : V), c x+1=c y ∧ ¬G.Adj x.1 y.1 ∧
    z∉R ∧ y≠f (c y) ∧ G.Adj x.1 z ∧ G.Adj z y.1 ∧
    a (c y+1) y ∧ a (c y) (f (c y+1)) ∧ a (c y) x) →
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
  ∀ f : Fin 7 → R, let a i (x : R) := G.Adj (f i).1 x.1
  Function.Injective f → (∀ i,a i (f (i+1))) →
  ∀ c : R→Fin 7, (∀ i,c (f i)=i) →
  (∀ x i,a i x ↔ i=c x-1∨i=c x+1) →
  (∀ x y,G.Adj x.1 y.1 → c x+1=c y∨c y+1=c x) →
  (∀ i,¬(G.induce {x | ∀ hx : x∈R,c ⟨x,hx⟩=i}).Colorable 2) →
  (∃ (x y : R), c x+1=c y ∧ ¬G.Adj x.1 y.1 ∧ 2*(d x.1+d y.1)<n) →
  (∀ (x y : R), c x+1=c y → Disjoint (N x.1) (N y.1)) →
  (∀ w : V→ℚ,(∀ x,0≤w x∧w x≤1) → (↑(n/2) : ℚ)≤∑ x,w x →
    (n : ℚ)^2<25*∑ x,∑ y,if G.Adj x y then w x*w y else 0) →
  ∃ S : Set V,n≤2*S.ncard+1∧50*E S≤n^2

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro hcycle hdisjoint V _ G _ u v
  dsimp only
  intro htf hn helo hehi hcol hm2 hind hc5 hpair hml hm3 hcomp hdeg hlow
    huv hord hheavy hdu hmax hsum hrlo hrhi hedge htriple hc4 f finj cycle c fixes sides step
    obstruct missing cut
  let R := Set.univ \ (G.neighborSet u ∪ G.neighborSet v)
  by_cases h : ∃ (x y : R) (z : V), c x + 1 = c y ∧ ¬G.Adj x.1 y.1 ∧
      G.Adj x.1 z ∧ G.Adj y.1 z
  · obtain ⟨x, y, z, hxy, hmiss, hxz, hyz⟩ := h
    have outside : z ∉ R := by
      intro hz
      exact no_shared_class (c x) (c y) (c ⟨z, hz⟩) hxy (step x ⟨z, hz⟩ hxz)
        (step y ⟨z, hz⟩ hyz)
    have ax : G.Adj (f (c y)).1 x.1 :=
      (sides x (c y)).2 (Or.inr hxy.symm)
    have hy : y ≠ f (c y) := by
      intro hy
      exact hmiss ((congrArg (fun w : R => G.Adj x.1 w.1) hy).mpr ax.symm)
    have witness : ∃ (x y : R) (z : V), c x + 1 = c y ∧ ¬G.Adj x.1 y.1 ∧
        z ∉ R ∧ y ≠ f (c y) ∧ G.Adj x.1 z ∧ G.Adj z y.1 ∧
        G.Adj (f (c y + 1)).1 y.1 ∧ G.Adj (f (c y)).1 (f (c y + 1)).1 ∧
        G.Adj (f (c y)).1 x.1 :=
      ⟨x, y, z, hxy, hmiss, outside, hy, hxz, hyz.symm,
        (sides y (c y + 1)).2 (Or.inr rfl), cycle (c y), ax⟩
    exact hcycle V G u v htf hn helo hehi hcol hm2 hind hc5 hpair hml hm3 hcomp hdeg hlow
      huv hord hheavy hdu hmax hsum hrlo hrhi hedge htriple hc4 f finj cycle c fixes sides step
      obstruct witness cut
  · have disjoint (x y : R) (hxy : c x + 1 = c y) :
        Disjoint (G.neighborSet x.1) (G.neighborSet y.1) := by
      refine Set.disjoint_left.2 fun z hxz hyz => ?_
      by_cases hadj : G.Adj x.1 y.1
      · exact (G.isIndepSet_neighborSet_of_triangleFree htf z) hxz.symm hyz.symm hadj.ne hadj
      · exact h ⟨x, y, z, hxy, hadj, hxz, hyz⟩
    obtain ⟨x, y, hxy, hmiss⟩ := missing
    have hlight := hpair x.1 y.1 hmiss
    rw [Set.ncard_union_eq (disjoint x y hxy)] at hlight
    exact hdisjoint V G u v htf hn helo hehi hcol hm2 hind hc5 hpair hml hm3 hcomp hdeg hlow
      huv hord hheavy hdu hmax hsum hrlo hrhi hedge htriple hc4 f finj cycle c fixes sides step
      obstruct ⟨x, y, hxy, hmiss, hlight⟩ disjoint cut

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
