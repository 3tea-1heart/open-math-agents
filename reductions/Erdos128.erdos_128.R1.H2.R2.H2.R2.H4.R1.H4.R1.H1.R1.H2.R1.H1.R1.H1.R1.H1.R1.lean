import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1

/-!
Count each residual cycle edge using the product of its endpoint class sizes.
Triangle-freeness confines each residual neighborhood to three nonconsecutive classes.
Split on whether such a triple with the larger endpoint neighborhood can fill a half.
-/

open Finset
open scoped BigOperators
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1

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
  (∃ i,n≤2*(d v+s i+s (i+2)+s (i+4))+1) →
  (∀ w : V→ℚ,(∀ x,0≤w x∧w x≤1) → (↑(n/2) : ℚ)≤∑ x,w x →
    (n : ℚ)^2<25*∑ x,∑ y,if G.Adj x y then w x*w y else 0) →
  ∃ S : Set V,n≤2*S.ncard+1∧50*E S≤n^2

section CycleCounts

private lemma cycle_degree_count {A : Type} [Fintype A] (G : SimpleGraph A)
    (c : A → Fin 7) (h : ∀ x y, G.Adj x y ↔ c x+1=c y ∨ c y+1=c x) (x : A) :
    (G.neighborSet x).ncard = #{y | c y=c x+1} + #{y | c y=c x-1} := by
  classical
  let P : Finset A := univ.filter fun y => c y = c x+1
  let Q : Finset A := univ.filter fun y => c y = c x-1
  have he : (G.neighborSet x).toFinset = P ∪ Q := by
    ext y
    simp only [Set.mem_toFinset, SimpleGraph.mem_neighborSet, mem_union, P, Q,
      mem_filter, mem_univ, true_and, h, eq_sub_iff_add_eq]
    rw [eq_comm (a := c x+1)]
  have hd : Disjoint P Q := by
    refine Finset.disjoint_left.mpr ?_
    intro y hp hq
    have hp' := (mem_filter.mp hp).2
    have hq' := (mem_filter.mp hq).2
    exact (by decide : ∀ i : Fin 7, i+1 ≠ i-1) (c x) (hp'.symm.trans hq')
  rw [Set.ncard_eq_toFinset_card', he, card_union_of_disjoint hd]

private lemma cycle_edge_count {A : Type} [Fintype A] (G : SimpleGraph A)
    (c : A → Fin 7) (h : ∀ x y, G.Adj x y ↔ c x+1=c y ∨ c y+1=c x) :
    G.edgeSet.ncard = ∑ i, #{x | c x=i} * #{x | c x=i+1} := by
  classical
  let s (i : Fin 7) := #{x | c x = i}
  have hs (b : Fin 7 → ℕ) : (∑ x, b (c x)) = ∑ i, s i * b i := by
    rw [← sum_fiberwise univ c (fun x => b (c x))]
    apply sum_congr rfl
    intro i _
    calc
      _ = ∑ x ∈ univ.filter (fun x => c x=i), b i :=
        sum_congr rfl fun x hx => congrArg b (mem_filter.mp hx).2
      _ = _ := by simp [s]
  have hshift : (∑ i, s i * s (i-1)) = ∑ i, s i * s (i+1) := by
    calc
      _ = ∑ i : Fin 7, s (i+1) * s ((i+1)-1) :=
        (Equiv.sum_comp (Equiv.addRight (1 : Fin 7)) (fun i => s i * s (i-1))).symm
      _ = _ := sum_congr rfl fun i _ => by rw [add_sub_cancel_right, mul_comm]
  change G.edgeSet.ncard = ∑ i, s i * s (i+1)
  have hc := two_mul_edgeSet_ncard G
  simp_rw [cycle_degree_count G c h] at hc
  change 2 * G.edgeSet.ncard = ∑ x, (s (c x+1) + s (c x-1)) at hc
  rw [sum_add_distrib, hs (fun i => s (i+1)), hs (fun i => s (i-1)), hshift] at hc
  omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
private lemma support_in_triple (s : Finset (Fin 7))
    (h : ∀ i, i ∈ s → i+1 ∉ s) :
    ∃ i, ∀ j ∈ s, j=i ∨ j=i+2 ∨ j=i+4 := by
  have fact : ∀ mask : Fin 7 → Bool,
      (∀ i, mask i=true → mask (i+1)=false) →
      ∃ i, ∀ j, mask j=true → j=i ∨ j=i+2 ∨ j=i+4 := by decide
  obtain ⟨i, hi⟩ := fact (fun j => decide (j∈s)) (by simpa using h)
  exact ⟨i, by simpa using hi⟩

end CycleCounts

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro hsmall hlarge V _ G _ u v
  dsimp only
  intro htf hn helo hehi hcol hm2 hind hc5 hpair hml hm3 hcomp hdeg hlow
    huv hord hheavy hdu hmax hsum hrlo hrhi hedge htriple hc4 f finj cycle c fixes sides step obs back cut
  classical
  let R := Set.univ \ (G.neighborSet u ∪ G.neighborSet v)
  let : Fintype R := Fintype.ofFinite R
  let s (i : Fin 7) := Nat.card {x : R // c x=i}
  have hc (x y : R) : G.Adj x.1 y.1 ↔ c x+1=c y ∨ c y+1=c x :=
    ⟨step x y, back x y⟩
  have hs : (G.induce R).edgeSet.ncard = ∑ i, s i * s (i+1) :=
    by simpa only [s, Nat.card_eq_fintype_card, Fintype.card_subtype] using
      cycle_edge_count (G.induce R) c hc
  have hdegree (x : R) : ((G.induce R).neighborSet x).ncard = s (c x+1) + s (c x-1) := by
    simpa only [s, Nat.card_eq_fintype_card, Fintype.card_subtype] using
      cycle_degree_count (G.induce R) c hc x
  have hsize : (∑ i, s i) = R.ncard := by
    calc
      _ = (univ : Finset R).card := by
        simpa only [s, Nat.card_eq_fintype_card, Fintype.card_subtype] using
          (card_eq_sum_card_fiberwise (f := c) (s := univ) (t := univ) (by simp)).symm
      _ = R.ncard := Set.fintypeCard_eq_ncard R
  have hprofile (x : V) : ∃ i, ∀ y : R, G.Adj x y.1 → c y=i ∨ c y=i+2 ∨ c y=i+4 := by
    let T : Finset (Fin 7) := univ.filter fun i => ∃ y : R, G.Adj x y.1 ∧ c y=i
    have hT (i : Fin 7) (hi : i∈T) (hj : i+1∈T) : False := by
      obtain ⟨a,hxa,ha⟩ := (mem_filter.mp hi).2
      obtain ⟨b,hxb,hb⟩ := (mem_filter.mp hj).2
      exact not_adj_of_cliqueFree_three htf hxa ((hc a b).mpr (Or.inl (by rw [ha,hb]))) hxb
    obtain ⟨i,hi⟩ := support_in_triple T hT
    exact ⟨i,fun y hxy => hi (c y) (mem_filter.mpr ⟨mem_univ _,y,hxy,rfl⟩)⟩
  have surj : Function.Surjective c := fun i => ⟨f i, fixes i⟩
  by_cases large : ∃ i, Fintype.card V ≤ 2*((G.neighborSet v).ncard+s i+s (i+2)+s (i+4))+1
  · exact hlarge V G u v htf hn helo hehi hcol hm2 hind hc5 hpair hml hm3 hcomp hdeg hlow
      huv hord hheavy hdu hmax hsum hrlo hrhi hedge htriple hc4 c surj hc obs hs hdegree hsize hprofile large cut
  · push Not at large
    exact hsmall V G u v htf hn helo hehi hcol hm2 hind hc5 hpair hml hm3 hcomp hdeg hlow
      huv hord hheavy hdu hmax hsum hrlo hrhi hedge htriple hc4 c surj hc obs hs hdegree hsize hprofile large cut

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
