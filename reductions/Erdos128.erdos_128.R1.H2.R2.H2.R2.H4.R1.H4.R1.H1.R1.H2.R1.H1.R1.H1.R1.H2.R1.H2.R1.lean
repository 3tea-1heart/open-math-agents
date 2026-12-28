import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1

/-!
For each rotation, color the residual seven-cycle with three colors.
Failure to extend this coloring to four colors forces a vertex in each
root neighborhood to meet all three colors. Disjoint neighborhoods for
consecutive classes force these contacts into a specific triple. Split on
whether witnesses for the same triple can be adjacent across the two sides.
-/

open Finset
open scoped BigOperators

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1

private lemma sees_triple {V : Type} (G : SimpleGraph V)
    (R A B : Set V) (hA : G.IsIndepSet A) (hB : G.IsIndepSet B)
    (outside : ∀ x, x∉R → x∉B → x∈A)
    (hcol : ¬G.Colorable 4)
    (c : R → Fin 7)
    (step : ∀ x y, G.Adj x.1 y.1 → c x+1=c y ∨ c y+1=c x)
    (disjoint : ∀ x y, c x+1=c y → Disjoint (G.neighborSet x.1) (G.neighborSet y.1))
    (r : Fin 7) :
    ∃ z ∈ B, (∃ x, c x=r ∧ G.Adj x.1 z) ∧
      (∃ x, c x=r+3 ∧ G.Adj x.1 z) ∧ (∃ x, c x=r+5 ∧ G.Adj x.1 z) := by
  classical
  let paint (r i : Fin 7) : Fin 3 :=
    if i-r+1=6 then 2 else if (i-r+1).val%2=0 then 0 else 1
  have paint_adj : ∀ r i : Fin 7, paint r i ≠ paint r (i+1) := by decide
  have paint_triple : ∀ r i j k : Fin 7,
      paint r i=0 → paint r j=1 → paint r k=2 →
      (i+1≠j ∧ j+1≠i) → (i+1≠k ∧ k+1≠i) → (j+1≠k ∧ k+1≠j) →
      i=r+3 ∧ j=r ∧ k=r+5 := by decide
  by_contra h
  have unused (z : V) (hz : z∈B) : ∃ k : Fin 3, ∀ x : R, G.Adj x.1 z → paint r (c x) ≠ k := by
    by_contra! all
    obtain ⟨x,hxz,hx⟩ := all 0
    obtain ⟨y,hyz,hy⟩ := all 1
    obtain ⟨w,hwz,hw⟩ := all 2
    have apart (a b : R) (ha : G.Adj a.1 z) (hb : G.Adj b.1 z) :
        c a+1≠c b ∧ c b+1≠c a :=
      ⟨fun e => Set.disjoint_left.1 (disjoint a b e) ha hb,
       fun e => Set.disjoint_left.1 (disjoint b a e) hb ha⟩
    obtain ⟨e₁,e₂,e₃⟩ := paint_triple r (c x) (c y) (c w) hx hy hw
      (apart x y hxz hyz) (apart x w hxz hwz) (apart y w hyz hwz)
    exact h ⟨z,hz,⟨y,e₂,hyz⟩,⟨x,e₁,hxz⟩,⟨w,e₃,hwz⟩⟩
  choose k hk using unused
  let color (x : V) : Fin 4 :=
    if hx : x∈R then (paint r (c ⟨x,hx⟩)).castSucc
    else if hb : x∈B then (k x hb).castSucc else Fin.last 3
  apply hcol
  refine ⟨SimpleGraph.Coloring.mk color ?_⟩
  intro x y he
  by_cases hx : x∈R
  · by_cases hy : y∈R
    · have hp : paint r (c ⟨x,hx⟩) ≠ paint r (c ⟨y,hy⟩) := by
        rcases step ⟨x,hx⟩ ⟨y,hy⟩ he with e | e
        · rw [← e]
          exact paint_adj r _
        · rw [← e]
          exact (paint_adj r _).symm
      simpa only [color, dif_pos hx, dif_pos hy] using (Fin.castSucc_injective 3).ne hp
    · by_cases hb : y∈B
      · simpa only [color, dif_pos hx, dif_neg hy, dif_pos hb]
          using (Fin.castSucc_injective 3).ne (hk y hb ⟨x,hx⟩ he)
      · simpa only [color, dif_pos hx, dif_neg hy, dif_neg hb] using
          Fin.castSucc_ne_last (paint r (c ⟨x,hx⟩))
  · by_cases hy : y∈R
    · by_cases hb : x∈B
      · simpa only [color, dif_neg hx, dif_pos hy, dif_pos hb]
          using (Fin.castSucc_injective 3).ne (hk x hb ⟨y,hy⟩ he.symm).symm
      · simpa only [color, dif_neg hx, dif_pos hy, dif_neg hb] using
          (Fin.castSucc_ne_last (paint r (c ⟨y,hy⟩))).symm
    · by_cases hbx : x∈B <;> by_cases hby : y∈B
      · exact (hB hbx hby he.ne he).elim
      · simpa only [color, dif_neg hx, dif_neg hy, dif_pos hbx, dif_neg hby] using
          Fin.castSucc_ne_last (k x hbx)
      · simpa only [color, dif_neg hx, dif_neg hy, dif_neg hbx, dif_pos hby] using
          (Fin.castSucc_ne_last (k y hby)).symm
      · exact (hA (outside x hx hbx) (outside y hy hby) he.ne he).elim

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
  let P z i := ∃ x : R,c x=i ∧ G.Adj x.1 z
  let T z i := P z i ∧ P z (i+3) ∧ P z (i+5)
  (∃ (x y : R), c x+1=c y ∧ ¬G.Adj x.1 y.1 ∧ 2*(d x.1+d y.1)<n) →
  (∀ (x y : R), c x+1=c y → Disjoint (N x.1) (N y.1)) →
  (∀ i,(∃ z,G.Adj u z ∧ T z i) ∧ (∃ z,G.Adj v z ∧ T z i)) →
  (∃ (i : Fin 7) (z w : V),G.Adj u z ∧ G.Adj v w ∧ T z i ∧ T w i ∧ G.Adj z w) →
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
  let P z i := ∃ x : R,c x=i ∧ G.Adj x.1 z
  let T z i := P z i ∧ P z (i+3) ∧ P z (i+5)
  (∃ (x y : R), c x+1=c y ∧ ¬G.Adj x.1 y.1 ∧ 2*(d x.1+d y.1)<n) →
  (∀ (x y : R), c x+1=c y → Disjoint (N x.1) (N y.1)) →
  (∀ i,(∃ z,G.Adj u z ∧ T z i) ∧ (∃ z,G.Adj v z ∧ T z i)) →
  (¬(∃ (i : Fin 7) (z w : V),G.Adj u z ∧ G.Adj v w ∧ T z i ∧ T w i ∧ G.Adj z w)) →
  (∀ w : V→ℚ,(∀ x,0≤w x∧w x≤1) → (↑(n/2) : ℚ)≤∑ x,w x →
    (n : ℚ)^2<25*∑ x,∑ y,if G.Adj x y then w x*w y else 0) →
  ∃ S : Set V,n≤2*S.ncard+1∧50*E S≤n^2

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro hjoin havoid V _ G _ u v
  dsimp only
  intro htf hn helo hehi hcol hm2 hind hc5 hpair hml hm3 hcomp hdeg hlow
    huv hord hheavy hdu hmax hsum hrlo hrhi hedge htriple hc4 f finj cycle c fixes sides step
    obstruct missing disjoint cut
  let A := G.neighborSet u
  let B := G.neighborSet v
  let R := Set.univ \ (A ∪ B)
  let P (z : V) (i : Fin 7) := ∃ x : R, c x=i ∧ G.Adj x.1 z
  let T (z : V) (i : Fin 7) := P z i ∧ P z (i+3) ∧ P z (i+5)
  have hA := G.isIndepSet_neighborSet_of_triangleFree htf u
  have hB := G.isIndepSet_neighborSet_of_triangleFree htf v
  have both (i : Fin 7) : (∃ z,G.Adj u z ∧ T z i) ∧ (∃ z,G.Adj v z ∧ T z i) := by
    constructor
    · refine sees_triple G R B A hB hA (fun z hr ha => ?_) hcol c step disjoint i
      by_contra hb
      exact hr ⟨Set.mem_univ z, fun hab => hab.elim ha hb⟩
    · refine sees_triple G R A B hA hB (fun z hr hb => ?_) hcol c step disjoint i
      by_contra ha
      exact hr ⟨Set.mem_univ z, fun hab => hab.elim ha hb⟩
  by_cases h : ∃ (i : Fin 7) (z w : V), G.Adj u z ∧ G.Adj v w ∧
      T z i ∧ T w i ∧ G.Adj z w
  · exact hjoin V G u v htf hn helo hehi hcol hm2 hind hc5 hpair hml hm3 hcomp hdeg hlow
      huv hord hheavy hdu hmax hsum hrlo hrhi hedge htriple hc4 f finj cycle c fixes sides step
      obstruct missing disjoint both h cut
  · exact havoid V G u v htf hn helo hehi hcol hm2 hind hc5 hpair hml hm3 hcomp hdeg hlow
      huv hord hheavy hdu hmax hsum hrlo hrhi hedge htriple hc4 f finj cycle c fixes sides step
      obstruct missing disjoint both h cut

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
