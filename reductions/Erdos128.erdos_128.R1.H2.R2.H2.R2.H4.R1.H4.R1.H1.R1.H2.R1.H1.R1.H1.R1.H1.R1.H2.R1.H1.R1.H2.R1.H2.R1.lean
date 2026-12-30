import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1

/-!
Each vertex of the chosen triple has a neighbor in each of its two adjacent
cycle classes. This gives a uniform lower bound for the residual degree sum.
The root bounds then exclude orders up to 24 and orders 26, 27, and 30.
Split the remaining orders at one quarter for the smaller root degree.
-/

open Finset
open scoped BigOperators Classical

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V),
  let n := Fintype.card V
  let e := G.edgeSet.ncard
  let N := G.neighborSet
  let d x := (N x).ncard
  let t := ∑ x,d x^2
  let E (S : Set V) := (G.induce S).edgeSet.ncard
  let R := Set.univ \ (N u∪N v)
  G.CliqueFree 3 → (n=25∨n=28∨n=29∨31≤n) → 197*n^2<2000*e → 9*e≤n^2 → ¬G.Colorable 4 →
  11240*t+931*n^3<14163*n*e →
  (∀ I,G.IsIndepSet I → 8*I.ncard<3*n) →
  (¬∃ c : V→Fin 5,∀ x y,G.Adj x y → c x+1=c y∨c y+1=c x) →
  (∀ x y,¬G.Adj x y → 2*(N x∪N y).ncard<n) →
  10*n*e<6*t+n^3 → 3*n*t+8*e^2<2*n^2*e+6*(∑ x,d x^3) →
  (∀ x,4*E (Set.univ \ N x)<(n-1-d x)*(n-2*d x)) →
  (∀ x,200*d x<69*n) → (∃ x,4*d x<n) →
  G.Adj u v → n<2*(d u+d v) → 93*n<500*d u →
  (∀ x y,G.Adj x y → d x+d y≤d u+d v) → 8*(d u+d v)<5*n →
  3*n^2<500*E R → 250*E R<11*n^2 →
  (∃ x y,G.Adj x y∧2*(d x+d y)<n) →
  (∃ x y z,¬G.Adj x y∧¬G.Adj x z∧¬G.Adj y z∧n≤2*(N x∪N y∪N z).ncard) →
  ∀ c : R→Fin 7, let s i := Nat.card {x : R // c x=i}
  Function.Surjective c →
  (∀ x y,G.Adj x.1 y.1 ↔ c x+1=c y∨c y+1=c x) →
  (∀ i,¬(G.induce {x | ∀ hx : x∈R,c ⟨x,hx⟩=i}).Colorable 2) →
  E R=(∑ i,s i*s (i+1)) →
  (∀ x : R,((G.induce R).neighborSet x).ncard=s (c x+1)+s (c x-1)) →
  (∑ i,s i)=R.ncard →
  (∀ x,∃ i,∀ y : R,G.Adj x y.1 → c y=i∨c y=i+2∨c y=i+4) →
  (∀ i (x y : R),c x=i+1 → c y=i+3 →
    2*(((N x.1∪N y.1)\R).ncard+s i+s (i+2)+s (i+4))<n) →
  (∀ (x : R) a,a=u∨a=v →
    2*(d a+((N x.1\R)\N a).ncard+s (c x+1)+s (c x-1))<n) →
  (∀ w : V→ℚ,(∀ x,0≤w x∧w x≤1) → (↑(n/2) : ℚ)≤∑ x,w x →
    (n : ℚ)^2<25*∑ x,∑ y,if G.Adj x y then w x*w y else 0) →
  ∀ i, let T : Set V := {x | ∃ h : x∈R, c ⟨x,h⟩=i∨c ⟨x,h⟩=i+2∨c ⟨x,h⟩=i+4}
  let k := T.ncard
  let P a := E (N a∪T)
  let J := ∑ x∈T.toFinset,(N x∩R).ncard
  (∀ j,k≥s j+s (j+2)+s (j+4)) → n/2≤d u+k →
  d u<k∧k≤d v → 4*d u≤n →
  n^2*k<50*P u*(n/2-d v) →
  n^2*k<50*P v*(n/2-d v) →
  P u+J≤k*((n-1)/2-d v) → P v+J≤k*((n-1)/2-d u) →
  P v<P u → 2*k≤J →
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
  G.CliqueFree 3 → (n=25∨n=28∨n=29∨31≤n) → 197*n^2<2000*e → 9*e≤n^2 → ¬G.Colorable 4 →
  11240*t+931*n^3<14163*n*e →
  (∀ I,G.IsIndepSet I → 8*I.ncard<3*n) →
  (¬∃ c : V→Fin 5,∀ x y,G.Adj x y → c x+1=c y∨c y+1=c x) →
  (∀ x y,¬G.Adj x y → 2*(N x∪N y).ncard<n) →
  10*n*e<6*t+n^3 → 3*n*t+8*e^2<2*n^2*e+6*(∑ x,d x^3) →
  (∀ x,4*E (Set.univ \ N x)<(n-1-d x)*(n-2*d x)) →
  (∀ x,200*d x<69*n) → (∃ x,4*d x<n) →
  G.Adj u v → n<2*(d u+d v) → 93*n<500*d u →
  (∀ x y,G.Adj x y → d x+d y≤d u+d v) → 8*(d u+d v)<5*n →
  3*n^2<500*E R → 250*E R<11*n^2 →
  (∃ x y,G.Adj x y∧2*(d x+d y)<n) →
  (∃ x y z,¬G.Adj x y∧¬G.Adj x z∧¬G.Adj y z∧n≤2*(N x∪N y∪N z).ncard) →
  ∀ c : R→Fin 7, let s i := Nat.card {x : R // c x=i}
  Function.Surjective c →
  (∀ x y,G.Adj x.1 y.1 ↔ c x+1=c y∨c y+1=c x) →
  (∀ i,¬(G.induce {x | ∀ hx : x∈R,c ⟨x,hx⟩=i}).Colorable 2) →
  E R=(∑ i,s i*s (i+1)) →
  (∀ x : R,((G.induce R).neighborSet x).ncard=s (c x+1)+s (c x-1)) →
  (∑ i,s i)=R.ncard →
  (∀ x,∃ i,∀ y : R,G.Adj x y.1 → c y=i∨c y=i+2∨c y=i+4) →
  (∀ i (x y : R),c x=i+1 → c y=i+3 →
    2*(((N x.1∪N y.1)\R).ncard+s i+s (i+2)+s (i+4))<n) →
  (∀ (x : R) a,a=u∨a=v →
    2*(d a+((N x.1\R)\N a).ncard+s (c x+1)+s (c x-1))<n) →
  (∀ w : V→ℚ,(∀ x,0≤w x∧w x≤1) → (↑(n/2) : ℚ)≤∑ x,w x →
    (n : ℚ)^2<25*∑ x,∑ y,if G.Adj x y then w x*w y else 0) →
  ∀ i, let T : Set V := {x | ∃ h : x∈R, c ⟨x,h⟩=i∨c ⟨x,h⟩=i+2∨c ⟨x,h⟩=i+4}
  let k := T.ncard
  let P a := E (N a∪T)
  let J := ∑ x∈T.toFinset,(N x∩R).ncard
  (∀ j,k≥s j+s (j+2)+s (j+4)) → n/2≤d u+k →
  d u<k∧k≤d v → n<4*d u →
  n^2*k<50*P u*(n/2-d v) →
  n^2*k<50*P v*(n/2-d v) →
  P u+J≤k*((n-1)/2-d v) → P v+J≤k*((n-1)/2-d u) →
  P v<P u → 2*k≤J →
  ∃ S : Set V,n≤2*S.ncard+1∧50*E S≤n^2

section

private lemma possible_order (n a b k p q J : ℕ)
    (hn : 12 ≤ n) (hheavy : n < 2*(a+b)) (hb : 200*b < 69*n)
    (hcover : n/2 ≤ a+k) (horder : a<k ∧ k≤b)
    (hfloor : n^2*k < 50*q*(n/2-b))
    (hcap : p+J ≤ k*((n-1)/2-b)) (hstrict : q<p) (hJ : 2*k≤J) :
    n=25 ∨ n=28 ∨ n=29 ∨ 31≤n := by
  by_contra! h
  obtain ⟨h25, h28, h29, hn31⟩ := h
  have blo : n/4 < b := by omega
  have bhi : b ≤ (69*n-1)/200 := by omega
  interval_cases n <;> norm_num at * <;> try omega
  all_goals
    interval_cases b <;> norm_num at * <;> omega

end

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro low high V _ G _ u v
  dsimp only
  intro htf hn helo hehi hcol hm2 hind hc5 hpair hml hm3 hcomp hdeg hlow
    huv hord hheavy hdu hmax hsum hrlo hrhi hedge htriple
    c surj hc obs he hrdeg hsize hprofile pair_cap root_cap cut
    i hmaxT hcov horder fu fv cu cv hstrict
  classical
  let n := Fintype.card V
  let N := G.neighborSet
  let d (a : V) := (N a).ncard
  let R := Set.univ \ (N u ∪ N v)
  let T : Set V := {x | ∃ hx : x∈R, c ⟨x,hx⟩=i∨c ⟨x,hx⟩=i+2∨c ⟨x,hx⟩=i+4}
  let k := T.ncard
  let P (a : V) := (G.induce (N a ∪ T)).edgeSet.ncard
  let J := ∑ x ∈ T.toFinset, (N x ∩ R).ncard
  have hs (j : Fin 7) : 0 < Nat.card {y : R // c y = j} := by
    obtain ⟨y, hy⟩ := surj j
    have : Nonempty {y : R // c y = j} := ⟨⟨y, hy⟩⟩
    exact Nat.card_pos
  have hres (x : R) : (N x.1 ∩ R).ncard = ((G.induce R).neighborSet x).ncard := by
    have hi : Subtype.val '' (G.induce R).neighborSet x = N x.1 ∩ R := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨hz, z.property⟩
      · rintro ⟨hy, hz⟩
        exact ⟨⟨y, hz⟩, hy, rfl⟩
    rw [← hi, Set.ncard_image_of_injective _ Subtype.val_injective]
  have hJ : 2*k ≤ J := by
    change 2*T.ncard ≤ ∑ x ∈ T.toFinset, (N x ∩ R).ncard
    rw [Set.ncard_eq_toFinset_card', Nat.mul_comm 2, ← Nat.nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun x hx => ?_
    have hxT : x ∈ T := Set.mem_toFinset.mp hx
    obtain ⟨hxR, _⟩ := hxT
    let z : R := ⟨x, hxR⟩
    change 2 ≤ (N z.1 ∩ R).ncard
    rw [hres z, hrdeg z]
    exact Nat.add_le_add (hs (c z+1)) (hs (c z-1))
  have hn' := possible_order n (d u) (d v) k (P u) (P v) J
    hn hheavy (hdeg v) hcov horder fv cu hstrict hJ
  by_cases h : 4*d u ≤ n
  · exact low V G u v htf hn' helo hehi hcol hm2 hind hc5 hpair hml hm3 hcomp hdeg hlow
      huv hheavy hdu hmax hsum hrlo hrhi hedge htriple c surj hc obs he hrdeg hsize hprofile
      pair_cap root_cap cut i hmaxT hcov horder h fu fv cu cv hstrict hJ
  · exact high V G u v htf hn' helo hehi hcol hm2 hind hc5 hpair hml hm3 hcomp hdeg hlow
      huv hheavy hdu hmax hsum hrlo hrhi hedge htriple c surj hc obs he hrdeg hsize hprofile
      pair_cap root_cap cut i hmaxT hcov horder (lt_of_not_ge h) fu fv cu cv hstrict hJ

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
