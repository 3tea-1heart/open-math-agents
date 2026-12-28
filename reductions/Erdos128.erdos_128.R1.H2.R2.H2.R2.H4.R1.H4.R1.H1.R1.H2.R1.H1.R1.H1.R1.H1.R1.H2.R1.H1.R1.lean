import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1

/-!
Choose a largest independent triple of cycle classes. It can reach a half
with either root neighborhood. Use the whole larger independent set in
each pair, and fill to the integer half with a constant weight on the
smaller one. The three orders of their sizes give two explicit cut floors.
-/

open Finset
open scoped BigOperators
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1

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
  (∀ x,∃ i,∀ y : R,G.Adj x y.1 → c y=i∨c y=i+2∨c y=i+4) →
  (∀ i (x y : R),c x=i+1 → c y=i+3 →
    2*(((N x.1∪N y.1)\R).ncard+s i+s (i+2)+s (i+4))<n) →
  (∀ (x : R) a,a=u∨a=v →
    2*(d a+((N x.1\R)\N a).ncard+s (c x+1)+s (c x-1))<n) →
  (∀ w : V→ℚ,(∀ x,0≤w x∧w x≤1) → (↑(n/2) : ℚ)≤∑ x,w x →
    (n : ℚ)^2<25*∑ x,∑ y,if G.Adj x y then w x*w y else 0) →
  ∀ i, let T : Set V := {x | ∃ h : x∈R, c ⟨x,h⟩=i∨c ⟨x,h⟩=i+2∨c ⟨x,h⟩=i+4}
  let k := T.ncard
  (∀ j,k≥s j+s (j+2)+s (j+4)) → n/2≤d u+k →
  k≤d u →
  n^2*k<50*E (N u∪T)*(n/2-d u) →
  n^2*k<50*E (N v∪T)*(n/2-d v) →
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
  (∀ x,∃ i,∀ y : R,G.Adj x y.1 → c y=i∨c y=i+2∨c y=i+4) →
  (∀ i (x y : R),c x=i+1 → c y=i+3 →
    2*(((N x.1∪N y.1)\R).ncard+s i+s (i+2)+s (i+4))<n) →
  (∀ (x : R) a,a=u∨a=v →
    2*(d a+((N x.1\R)\N a).ncard+s (c x+1)+s (c x-1))<n) →
  (∀ w : V→ℚ,(∀ x,0≤w x∧w x≤1) → (↑(n/2) : ℚ)≤∑ x,w x →
    (n : ℚ)^2<25*∑ x,∑ y,if G.Adj x y then w x*w y else 0) →
  ∀ i, let T : Set V := {x | ∃ h : x∈R, c ⟨x,h⟩=i∨c ⟨x,h⟩=i+2∨c ⟨x,h⟩=i+4}
  let k := T.ncard
  (∀ j,k≥s j+s (j+2)+s (j+4)) → n/2≤d u+k →
  d u<k∧k≤d v →
  n^2*d u<50*E (N u∪T)*(n/2-k) →
  n^2*k<50*E (N v∪T)*(n/2-d v) →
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
  (∀ j,k≥s j+s (j+2)+s (j+4)) → n/2≤d u+k →
  d v<k →
  n^2*d u<50*E (N u∪T)*(n/2-k) →
  n^2*d v<50*E (N v∪T)*(n/2-k) →
  ∃ S : Set V,n≤2*S.ncard+1∧50*E S≤n^2

section CutLemmas

private lemma crossEdges_eq_sum_ite {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) :
    (∑ x ∈ A, #(B.filter (G.Adj x))) = ∑ x ∈ A, ∑ y ∈ B, if G.Adj x y then 1 else 0 := by
  simp only [Finset.card_filter]

private lemma crossEdges_comm {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) : (∑ x ∈ A, #(B.filter (G.Adj x))) = (∑ x ∈ B, #(A.filter (G.Adj x))) := by
  rw [crossEdges_eq_sum_ite, crossEdges_eq_sum_ite, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  simp [G.adj_comm]

private lemma crossEdges_self_eq_two_mul_induce {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    (∑ x ∈ S, #(S.filter (G.Adj x))) = 2 * (G.induce (S : Set V)).edgeSet.ncard :=
  (two_mul_induce_edgeSet_ncard G S).symm

private lemma crossEdges_union_left {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B C : Finset V} (hAB : Disjoint A B) :
    (∑ x ∈ (A ∪ B), #(C.filter (G.Adj x))) = (∑ x ∈ A, #(C.filter (G.Adj x))) + (∑ x ∈ B, #(C.filter (G.Adj x))) := by
  exact Finset.sum_union hAB

private lemma crossEdges_union_right {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B C : Finset V} (hBC : Disjoint B C) :
    (∑ x ∈ A, #((B ∪ C).filter (G.Adj x))) = (∑ x ∈ A, #(B.filter (G.Adj x))) + (∑ x ∈ A, #(C.filter (G.Adj x))) := by
  rw [crossEdges_comm, crossEdges_union_left G hBC, crossEdges_comm, crossEdges_comm G C A]

private lemma crossEdges_indep_self {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} (hS : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) :
    (∑ x ∈ S, #(S.filter (G.Adj x))) = 0 := by
  rw [crossEdges_eq_sum_ite]
  refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => ?_
  simp [hS x hx y hy]

private lemma crossEdges_bipartite_eq_induce {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B : Finset V} (hAB : Disjoint A B)
    (hA : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y)
    (hB : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y) :
    (∑ x ∈ A, #(B.filter (G.Adj x))) = (G.induce ((A ∪ B : Finset V) : Set V)).edgeSet.ncard := by
  have h1 := crossEdges_self_eq_two_mul_induce G (A ∪ B)
  rw [crossEdges_union_left G hAB, crossEdges_union_right G hAB, crossEdges_union_right G hAB,
      crossEdges_indep_self G hA, crossEdges_indep_self G hB, crossEdges_comm G B A] at h1
  omega

set_option maxHeartbeats 1000000 in
private lemma independent_pair_cut {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj]
    (cut : ∀ w : V → ℚ, (∀ x, 0 ≤ w x ∧ w x ≤ 1) →
      ((Fintype.card V / 2 : ℕ) : ℚ) ≤ ∑ x, w x →
      (Fintype.card V : ℚ)^2 < 25 * ∑ x, ∑ y, if G.Adj x y then w x * w y else 0)
    (Nu Nv : Finset V) (hdisj : Disjoint Nu Nv)
    (hNu_ind : ∀ a ∈ Nu, ∀ b ∈ Nu, ¬ G.Adj a b)
    (hNv_ind : ∀ a ∈ Nv, ∀ b ∈ Nv, ¬ G.Adj a b)
    (hdu_lt : #Nu < Fintype.card V / 2) (hcov : Fintype.card V / 2 ≤ #Nu + #Nv) :
    Fintype.card V ^ 2 * #Nv < 50 * (G.induce ((Nu ∪ Nv : Finset V) : Set V)).edgeSet.ncard *
      (Fintype.card V / 2 - #Nu) := by
  set n := Fintype.card V
  have hdv_pos : 0 < #Nv := by omega
  let c : ℚ := (((n / 2 : ℕ) : ℚ) - (#Nu : ℚ)) / (#Nv : ℚ)
  have hNv_qpos : (0 : ℚ) < (#Nv : ℚ) := by exact_mod_cast hdv_pos
  have hc_pos : 0 < c := by
    dsimp only [c]
    exact div_pos (sub_pos.mpr (by exact_mod_cast hdu_lt)) hNv_qpos
  have hc_le1 : c ≤ 1 := by
    dsimp only [c]
    apply (div_le_one hNv_qpos).mpr
    have h : ((n / 2 : ℕ) : ℚ) ≤ (#Nu : ℚ) + (#Nv : ℚ) := by exact_mod_cast hcov
    linarith
  let x : V → ℚ := fun z => if z ∈ Nu then 1 else if z ∈ Nv then c else 0
  have hbox : ∀ z, 0 ≤ x z ∧ x z ≤ 1 := by
    intro z; dsimp only [x]; split_ifs <;> constructor <;> linarith
  have hsum : ((n / 2 : ℕ) : ℚ) ≤ ∑ z : V, x z := by
    have hzero : ∀ z ∈ (Finset.univ : Finset V), z ∉ Nu ∪ Nv → x z = 0 := by
      intro z _ hz; simp only [Finset.mem_union, not_or] at hz; simp [x, hz.1, hz.2]
    rw [← Finset.sum_subset (Finset.subset_univ _) hzero, Finset.sum_union hdisj]
    have h1 : ∑ z ∈ Nu, x z = (#Nu : ℚ) := by
      trans ∑ _z ∈ Nu, (1 : ℚ)
      · exact Finset.sum_congr rfl fun z hz => by simp [x, hz]
      · simp
    have h2 : ∑ z ∈ Nv, x z = (#Nv : ℚ) * c := by
      trans ∑ _z ∈ Nv, c
      · exact Finset.sum_congr rfl fun z hz => by
          have hzu : z ∉ Nu := Finset.disjoint_right.mp hdisj hz
          simp [x, hz, hzu]
      · simp
    rw [h1, h2]; dsimp only [c]; field_simp [ne_of_gt hNv_qpos]; linarith
  have hedge_gt : (n : ℚ) ^ 2 < 25 * (∑ a : V, ∑ b : V, if G.Adj a b then x a * x b else 0) := cut x hbox hsum
  have hquad : (∑ a : V, ∑ b : V, if G.Adj a b then x a * x b else 0) =
      2 * c * ((∑ x ∈ Nu, #(Nv.filter (G.Adj x)) : ℕ) : ℚ) := by
    have houter : (∑ a : V, ∑ b : V, if G.Adj a b then x a * x b else 0) =
        ∑ a ∈ Nu ∪ Nv, ∑ b ∈ Nu ∪ Nv, if G.Adj a b then x a * x b else 0 := by
      rw [← Finset.sum_subset (Finset.subset_univ _)]
      · refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_subset (Finset.subset_univ _)]
        intro b _ hb; simp only [Finset.mem_union, not_or] at hb; simp [x, hb.1, hb.2]
      · intro a _ ha; simp only [Finset.mem_union, not_or] at ha
        exact Finset.sum_eq_zero fun b _ => by simp [x, ha.1, ha.2]
    rw [houter, Finset.sum_union hdisj]
    have hAB : (∑ a ∈ Nu, ∑ b ∈ Nu ∪ Nv, if G.Adj a b then x a * x b else 0) =
        c * ((∑ x ∈ Nu, #(Nv.filter (G.Adj x)) : ℕ) : ℚ) := by
      trans ∑ a ∈ Nu, ∑ b ∈ Nv, if G.Adj a b then c else 0
      · refine Finset.sum_congr rfl fun a ha => ?_
        rw [Finset.sum_union hdisj]
        have hz : (∑ b ∈ Nu, if G.Adj a b then x a * x b else 0) = 0 :=
          Finset.sum_eq_zero fun b hb => by simp [hNu_ind a ha b hb]
        rw [hz, zero_add]
        refine Finset.sum_congr rfl fun b hb => ?_
        have hbu : b ∉ Nu := Finset.disjoint_right.mp hdisj hb
        simp [x, ha, hb, hbu]
      · rw [crossEdges_eq_sum_ite]; push_cast
        simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        split_ifs <;> ring
    have hBA : (∑ a ∈ Nv, ∑ b ∈ Nu ∪ Nv, if G.Adj a b then x a * x b else 0) =
        c * ((∑ x ∈ Nv, #(Nu.filter (G.Adj x)) : ℕ) : ℚ) := by
      trans ∑ a ∈ Nv, ∑ b ∈ Nu, if G.Adj a b then c else 0
      · refine Finset.sum_congr rfl fun a ha => ?_
        rw [Finset.sum_union hdisj]
        have hz : (∑ b ∈ Nv, if G.Adj a b then x a * x b else 0) = 0 :=
          Finset.sum_eq_zero fun b hb => by simp [hNv_ind a ha b hb]
        rw [hz, add_zero]
        refine Finset.sum_congr rfl fun b hb => ?_
        have hau : a ∉ Nu := Finset.disjoint_right.mp hdisj ha
        simp [x, ha, hb, hau]
      · rw [crossEdges_eq_sum_ite]; push_cast
        simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        split_ifs <;> ring
    rw [hAB, hBA, crossEdges_comm G Nv Nu]; ring
  rw [hquad] at hedge_gt
  have hmul : (n : ℚ) ^ 2 * (#Nv : ℚ) <
      50 * ((∑ x ∈ Nu, #(Nv.filter (G.Adj x)) : ℕ) : ℚ) * (((n / 2 : ℕ) : ℚ) - (#Nu : ℚ)) := by
    have h1 := mul_lt_mul_of_pos_right hedge_gt hNv_qpos
    have hcN : c * (#Nv : ℚ) = ((n / 2 : ℕ) : ℚ) - (#Nu : ℚ) :=
      div_mul_cancel₀ _ hNv_qpos.ne'
    have h2 : 25 * (2 * c * ((∑ x ∈ Nu, #(Nv.filter (G.Adj x)) : ℕ) : ℚ)) * (#Nv : ℚ) =
        50 * ((∑ x ∈ Nu, #(Nv.filter (G.Adj x)) : ℕ) : ℚ) *
          (((n / 2 : ℕ) : ℚ) - (#Nu : ℚ)) := by
      rw [← hcN]
      ring
    rwa [h2] at h1
  have hcast : ((n ^ 2 * #Nv : ℕ) : ℚ) < ((50 * (∑ x ∈ Nu, #(Nv.filter (G.Adj x))) * (n / 2 - #Nu) : ℕ) : ℚ) := by
    have hsub : ((n / 2 - #Nu : ℕ) : ℚ) = ((n / 2 : ℕ) : ℚ) - (#Nu : ℚ) := by
      exact Nat.cast_sub hdu_lt.le
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hsub]
    exact hmul
  rw [crossEdges_bipartite_eq_induce G hdisj hNu_ind hNv_ind] at hcast
  exact_mod_cast hcast

end CutLemmas

private lemma triple_count {V : Type} [Fintype V] (R : Set V) (c : R → Fin 7) (i : Fin 7) :
    {x : V | ∃ h : x∈R, c ⟨x,h⟩=i∨c ⟨x,h⟩=i+2∨c ⟨x,h⟩=i+4}.ncard =
      Nat.card {z : R // c z=i} + Nat.card {z : R // c z=i+2} +
        Nat.card {z : R // c z=i+4} := by
  let C (j : Fin 7) : Set R := {x | c x=j}
  have himage : Subtype.val '' (C i ∪ C (i+2) ∪ C (i+4)) =
      {x : V | ∃ h : x∈R, c ⟨x,h⟩=i∨c ⟨x,h⟩=i+2∨c ⟨x,h⟩=i+4} := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      rcases hz with (ha|hb)|hc
      · exact ⟨z.property, Or.inl ha⟩
      · exact ⟨z.property, Or.inr (Or.inl hb)⟩
      · exact ⟨z.property, Or.inr (Or.inr hc)⟩
    · rintro ⟨hx, ha|hb|hc⟩
      · exact ⟨⟨x,hx⟩, Or.inl (Or.inl ha), rfl⟩
      · exact ⟨⟨x,hx⟩, Or.inl (Or.inr hb), rfl⟩
      · exact ⟨⟨x,hx⟩, Or.inr hc, rfl⟩
  have h₁ : Disjoint (C i) (C (i+2)) := by
    refine Set.disjoint_left.mpr fun _ hx hy => ?_
    exact (by decide : ∀ j : Fin 7, j ≠ j+2) i (hx.symm.trans hy)
  have h₂ : Disjoint (C i ∪ C (i+2)) (C (i+4)) := by
    refine Set.disjoint_left.mpr fun _ hx hy => ?_
    rcases hx with hx | hx
    · exact (by decide : ∀ j : Fin 7, j ≠ j+4) i (hx.symm.trans hy)
    · exact (by decide : ∀ j : Fin 7, j+2 ≠ j+4) i (hx.symm.trans hy)
  rw [← himage, Set.ncard_image_of_injective _ Subtype.val_injective,
    Set.ncard_union_eq h₂, Set.ncard_union_eq h₁]
  rfl

theorem main : H1 → H2 → H3 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro hsmall hmiddle hlarge V _ G _ u v
  dsimp only
  intro htf hn helo hehi hcol hm2 hind hc5 hpair hml hm3 hcomp hdeg hlow
    huv hord hheavy hdu hmax hsum hrlo hrhi hedge htriple hc4
    c surj hc obs he hrdeg hsize hprofile hv hu pair_cap root_cap cut
  classical
  let N := G.neighborSet
  let R := Set.univ \ (N u ∪ N v)
  let s (j : Fin 7) := Nat.card {x : R // c x=j}
  let f (j : Fin 7) := s j + s (j+2) + s (j+4)
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  let T : Set V := {x | ∃ h : x∈R, c ⟨x,h⟩=i∨c ⟨x,h⟩=i+2∨c ⟨x,h⟩=i+4}
  have hcount : T.ncard = f i := triple_count R c i
  have hmaxT (j : Fin 7) : s j + s (j+2) + s (j+4) ≤ T.ncard := by
    rw [hcount]
    exact hi j (Finset.mem_univ j)
  have hcovU : Fintype.card V / 2 ≤ (N u).ncard + T.ncard := by
    obtain ⟨j, hj⟩ := hu
    change Fintype.card V ≤ 2*((N u).ncard+s j+s (j+2)+s (j+4))+1 at hj
    have hj' := hmaxT j
    omega
  change (N u).ncard ≤ (N v).ncard at hord
  have hcovV : Fintype.card V / 2 ≤ (N v).ncard + T.ncard := by omega
  have hT : G.IsIndepSet T := by
    rintro x ⟨hx, hxC⟩ y ⟨hy, hyC⟩ _ hxy
    have noAdj : ∀ i a b : Fin 7, (a=i∨a=i+2∨a=i+4) →
        (b=i∨b=i+2∨b=i+4) → ¬(a+1=b∨b+1=a) := by decide
    exact noAdj i _ _ hxC hyC ((hc ⟨x,hx⟩ ⟨y,hy⟩).mp hxy)
  have hnbr (a : V) : G.IsIndepSet (N a) := by
    exact G.isIndepSet_neighborSet_of_triangleFree htf a
  have hd (a : V) (ha : a=u∨a=v) : Disjoint (N a) T := by
    apply Set.disjoint_left.mpr
    rintro x hxa ⟨hx, _⟩
    rcases ha with rfl | rfl
    · exact hx.2 (Or.inl hxa)
    · exact hx.2 (Or.inr hxa)
  have floor (A B : Set V) (hA : G.IsIndepSet A) (hB : G.IsIndepSet B)
      (hAB : Disjoint A B) (hs : A.ncard < Fintype.card V / 2)
      (hc : Fintype.card V / 2 ≤ A.ncard+B.ncard) :
      Fintype.card V^2*B.ncard <
        50*(G.induce (A ∪ B)).edgeSet.ncard*(Fintype.card V/2-A.ncard) := by
    have hdis : Disjoint A.toFinset B.toFinset := by
      simpa only [← Finset.disjoint_coe, Set.coe_toFinset] using hAB
    have h := independent_pair_cut G cut A.toFinset B.toFinset hdis
      (fun x hx y hy h => hA (by simpa using hx) (by simpa using hy) h.ne h)
      (fun x hx y hy h => hB (by simpa using hx) (by simpa using hy) h.ne h)
      (by simpa only [← Set.ncard_eq_toFinset_card'] using hs)
      (by simpa only [← Set.ncard_eq_toFinset_card'] using hc)
    have hunion : (↑(A.toFinset ∪ B.toFinset) : Set V) = A ∪ B := by
      ext x
      simp
    rw [hunion] at h
    simpa only [← Set.ncard_eq_toFinset_card'] using h
  have hNu : (N u).ncard < Fintype.card V/2 := by
    have := hdeg u
    change 200*(N u).ncard < 69*Fintype.card V at this
    omega
  have hNv : (N v).ncard < Fintype.card V/2 := by
    have := hdeg v
    change 200*(N v).ncard < 69*Fintype.card V at this
    omega
  have hTs : T.ncard < Fintype.card V/2 := by
    have := hind T hT
    omega
  have fu := floor (N u) T (hnbr u) hT (hd u (Or.inl rfl)) hNu hcovU
  have fv := floor (N v) T (hnbr v) hT (hd v (Or.inr rfl)) hNv hcovV
  have gu := floor T (N u) hT (hnbr u) (hd u (Or.inl rfl)).symm hTs (by omega)
  have gv := floor T (N v) hT (hnbr v) (hd v (Or.inr rfl)).symm hTs (by omega)
  rw [Set.union_comm T] at gu gv
  by_cases huT : T.ncard ≤ (N u).ncard
  · exact hsmall V G u v htf hn helo hehi hcol hm2 hind hc5 hpair hml hm3 hcomp hdeg hlow
      huv hord hheavy hdu hmax hsum hrlo hrhi hedge htriple hc4
      c surj hc obs he hrdeg hsize hprofile pair_cap root_cap cut i hmaxT hcovU huT fu fv
  · by_cases hvT : T.ncard ≤ (N v).ncard
    · exact hmiddle V G u v htf hn helo hehi hcol hm2 hind hc5 hpair hml hm3 hcomp hdeg hlow
        huv hord hheavy hdu hmax hsum hrlo hrhi hedge htriple hc4
        c surj hc obs he hrdeg hsize hprofile pair_cap root_cap cut i hmaxT hcovU
        ⟨lt_of_not_ge huT, hvT⟩ gu fv
    · exact hlarge V G u v htf hn helo hehi hcol hm2 hind hc5 hpair hml hm3 hcomp hdeg hlow
        huv hord hheavy hdu hmax hsum hrlo hrhi hedge htriple hc4
        c surj hc obs he hrdeg hsize hprofile pair_cap root_cap cut i hmaxT hcovU
        (lt_of_not_ge hvT) gu gv

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
