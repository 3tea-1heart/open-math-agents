import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1

/-!
The outside vertex of the five-cycle can see only three consecutive
vertices of the residual seven-cycle. Its neighbors there are empty,
a singleton, or the two ends of this three-vertex path.
-/

open Finset
open scoped BigOperators

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1

private lemma allowed_contact (i j k : Fin 7) (h : i+1=j)
    (h₁ : k ≠ i-1) (h₂ : k ≠ i+1) (h₃ : k ≠ j-1) (h₄ : k ≠ j+1) :
    k=j+2 ∨ k=j+3 ∨ k=j+4 :=
  (by decide : ∀ i j k : Fin 7, i+1=j → k ≠ i-1 → k ≠ i+1 →
    k ≠ j-1 → k ≠ j+1 → k=j+2 ∨ k=j+3 ∨ k=j+4) i j k h h₁ h₂ h₃ h₄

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
    a (c y+1) y ∧ a (c y) (f (c y+1)) ∧ a (c y) x ∧
    (∀ i,¬G.Adj (f i).1 z)) →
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
  (∃ (x y : R) (z : V), c x+1=c y ∧ ¬G.Adj x.1 y.1 ∧
    z∉R ∧ y≠f (c y) ∧ G.Adj x.1 z ∧ G.Adj z y.1 ∧
    a (c y+1) y ∧ a (c y) (f (c y+1)) ∧ a (c y) x ∧
    (∃ j,(j=c y+2∨j=c y+3∨j=c y+4) ∧ (∀ i,G.Adj (f i).1 z ↔ i=j))) →
  (∀ w : V→ℚ,(∀ x,0≤w x∧w x≤1) → (↑(n/2) : ℚ)≤∑ x,w x →
    (n : ℚ)^2<25*∑ x,∑ y,if G.Adj x y then w x*w y else 0) →
  ∃ S : Set V,n≤2*S.ncard+1∧50*E S≤n^2

def H3 : Prop :=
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
    a (c y+1) y ∧ a (c y) (f (c y+1)) ∧ a (c y) x ∧
    (∀ i,G.Adj (f i).1 z ↔ i=c y+2∨i=c y+4)) →
  (∀ w : V→ℚ,(∀ x,0≤w x∧w x≤1) → (↑(n/2) : ℚ)≤∑ x,w x →
    (n : ℚ)^2<25*∑ x,∑ y,if G.Adj x y then w x*w y else 0) →
  ∃ S : Set V,n≤2*S.ncard+1∧50*E S≤n^2

theorem main : H1 → H2 → H3 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro hnone hone htwo V _ G _ u v
  dsimp only
  intro htf hn helo hehi hcol hm2 hind hc5 hpair hml hm3 hcomp hdeg hlow
    huv hord hheavy hdu hmax hsum hrlo hrhi hedge htriple hc4 f finj cycle c fixes sides step
    obstruct witness cut
  obtain ⟨x,y,z,hxy,hmiss,hz,hy,hxz,hzy,h1,h2,h3⟩ := witness
  let R := Set.univ \ (G.neighborSet u ∪ G.neighborSet v)
  let b (i : Fin 7) := G.Adj (f i).1 z
  have avoids (w : R) (hw : G.Adj w.1 z) (i : Fin 7) (hi : b i)
      (hc : i=c w-1 ∨ i=c w+1) : False := by
    have hfw := (sides w i).2 hc
    exact (G.isIndepSet_neighborSet_of_triangleFree htf z) hi.symm hw.symm hfw.ne hfw
  have possible (i : Fin 7) (hi : b i) : i=c y+2 ∨ i=c y+3 ∨ i=c y+4 :=
    allowed_contact (c x) (c y) i hxy
      (fun h => avoids x hxz i hi (Or.inl h))
      (fun h => avoids x hxz i hi (Or.inr h))
      (fun h => avoids y hzy.symm i hi (Or.inl h))
      (fun h => avoids y hzy.symm i hi (Or.inr h))
  have adjacent (i : Fin 7) (hi : b i) (hj : b (i+1)) : False :=
    (G.isIndepSet_neighborSet_of_triangleFree htf z) hi.symm hj.symm
      (cycle i).ne (cycle i)
  have next23 : c y+2+1=c y+3 :=
    (by decide : ∀ k : Fin 7, k+2+1=k+3) (c y)
  have next34 : c y+3+1=c y+4 :=
    (by decide : ∀ k : Fin 7, k+3+1=k+4) (c y)
  have single (j : Fin 7) (hj : j=c y+2 ∨ j=c y+3 ∨ j=c y+4) (h : b j)
      (unique : ∀ i, b i → i=j) :
      ∃ S : Set V, Fintype.card V ≤ 2*S.ncard+1 ∧
        50*(G.induce S).edgeSet.ncard ≤ Fintype.card V^2 := by
    exact hone V G u v htf hn helo hehi hcol hm2 hind hc5 hpair hml hm3 hcomp hdeg hlow
      huv hord hheavy hdu hmax hsum hrlo hrhi hedge htriple hc4 f finj cycle c fixes sides step
      obstruct ⟨x,y,z,hxy,hmiss,hz,hy,hxz,hzy,h1,h2,h3,
        j,hj,fun i => ⟨unique i,fun e => e.symm ▸ h⟩⟩ cut
  by_cases hm : b (c y+3)
  · have hl : ¬b (c y+2) := fun h => adjacent _ h (next23.symm ▸ hm)
    have hr : ¬b (c y+4) := fun h => adjacent _ hm (next34.symm ▸ h)
    refine single _ (Or.inr (Or.inl rfl)) hm fun i hi => ?_
    rcases possible i hi with e | e | e
    · exact (hl (e ▸ hi)).elim
    · exact e
    · exact (hr (e ▸ hi)).elim
  · by_cases hl : b (c y+2)
    · by_cases hr : b (c y+4)
      · have both (i : Fin 7) : b i ↔ i=c y+2 ∨ i=c y+4 := by
          constructor
          · intro hi
            rcases possible i hi with e | e | e
            · exact Or.inl e
            · exact (hm (e ▸ hi)).elim
            · exact Or.inr e
          · rintro (rfl | rfl)
            · exact hl
            · exact hr
        exact htwo V G u v htf hn helo hehi hcol hm2 hind hc5 hpair hml hm3 hcomp hdeg hlow
          huv hord hheavy hdu hmax hsum hrlo hrhi hedge htriple hc4 f finj cycle c fixes sides step
          obstruct ⟨x,y,z,hxy,hmiss,hz,hy,hxz,hzy,h1,h2,h3,both⟩ cut
      · refine single _ (Or.inl rfl) hl fun i hi => ?_
        rcases possible i hi with e | e | e
        · exact e
        · exact (hm (e ▸ hi)).elim
        · exact (hr (e ▸ hi)).elim
    · by_cases hr : b (c y+4)
      · refine single _ (Or.inr (Or.inr rfl)) hr fun i hi => ?_
        rcases possible i hi with e | e | e
        · exact (hl (e ▸ hi)).elim
        · exact (hm (e ▸ hi)).elim
        · exact e
      · have none (i : Fin 7) (hi : b i) : False := by
          rcases possible i hi with e | e | e
          · exact hl (e ▸ hi)
          · exact hm (e ▸ hi)
          · exact hr (e ▸ hi)
        exact hnone V G u v htf hn helo hehi hcol hm2 hind hc5 hpair hml hm3 hcomp hdeg hlow
          huv hord hheavy hdu hmax hsum hrlo hrhi hedge htriple hc4 f finj cycle c fixes sides step
          obstruct ⟨x,y,z,hxy,hmiss,hz,hy,hxz,hzy,h1,h2,h3,none⟩ cut

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
