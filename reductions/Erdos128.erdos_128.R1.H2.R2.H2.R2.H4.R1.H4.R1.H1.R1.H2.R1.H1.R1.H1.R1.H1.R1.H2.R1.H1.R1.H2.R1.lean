import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1

/-!
Sum the pointwise root bounds over the largest independent triple.
Both root cuts have an upper bound that subtracts the edges from the
triple into the residual cycle classes. When the u-side cut has more
edges, it also meets the stronger v-side floor.
-/

open Finset
open scoped BigOperators Classical
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1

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
  d u<k∧k≤d v →
  n^2*d u<50*P u*(n/2-k) →
  n^2*k<50*P v*(n/2-d v) →
  P u+J≤k*((n-1)/2-d v) → P v+J≤k*((n-1)/2-d u) →
  P u≤P v →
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
  d u<k∧k≤d v →
  n^2*k<50*P u*(n/2-d v) →
  n^2*k<50*P v*(n/2-d v) →
  P u+J≤k*((n-1)/2-d v) → P v+J≤k*((n-1)/2-d u) →
  P v<P u →
  ∃ S : Set V,n≤2*S.ncard+1∧50*E S≤n^2

section Counting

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


end Counting
private lemma rootTripleCap {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A T R : Set V} [Fintype T]
    (hA : G.IsIndepSet A) (hT : G.IsIndepSet T) (hAT : Disjoint A T)
    (b : ℕ)
    (hlocal : ∀ x ∈ T, (G.neighborSet x ∩ A).ncard + (G.neighborSet x ∩ R).ncard ≤ b) :
    (G.induce (A ∪ T)).edgeSet.ncard +
      (∑ x ∈ T.toFinset, (G.neighborSet x ∩ R).ncard) ≤ T.ncard * b := by
  have hd : Disjoint A.toFinset T.toFinset := by
    simpa only [← Finset.disjoint_coe, Set.coe_toFinset] using hAT
  have hE := crossEdges_bipartite_eq_induce G hd
    (fun x hx y hy h => hA (by simpa using hx) (by simpa using hy) h.ne h)
    (fun x hx y hy h => hT (by simpa using hx) (by simpa using hy) h.ne h)
  have hu : (↑(A.toFinset ∪ T.toFinset) : Set V) = A ∪ T := by
    ext x
    simp
  rw [hu, crossEdges_comm] at hE
  have hcnt (x : V) : #(A.toFinset.filter (G.Adj x)) = (G.neighborSet x ∩ A).ncard := by
    have hf : A.toFinset.filter (G.Adj x) = (G.neighborSet x ∩ A).toFinset := by
      ext y
      simp [and_comm]
    rw [hf, Set.ncard_eq_toFinset_card']
  simp_rw [hcnt] at hE
  rw [← hE, ← Finset.sum_add_distrib, Set.ncard_eq_toFinset_card', ← Nat.nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun x hx => hlocal x (by simpa using hx)

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro hle hgt V _ G _ u v
  dsimp only
  intro htf hn helo hehi hcol hm2 hind hc5 hpair hml hm3 hcomp hdeg hlow
    huv hord hheavy hdu hmax hsum hrlo hrhi hedge htriple hc4
    c surj hc obs he hrdeg hsize hprofile pair_cap root_cap cut
    i hmaxT hcovU horder fu fv
  classical
  let N := G.neighborSet
  let R := Set.univ \ (N u ∪ N v)
  let T : Set V := {x | ∃ hx : x∈R, c ⟨x,hx⟩=i∨c ⟨x,hx⟩=i+2∨c ⟨x,hx⟩=i+4}
  let P (a : V) := (G.induce (N a ∪ T)).edgeSet.ncard
  have hTu : T ⊆ R := fun _ hx => hx.choose
  have hT : G.IsIndepSet T := by
    rintro x ⟨hx, hxC⟩ y ⟨hy, hyC⟩ _ hxy
    have noAdj : ∀ i a b : Fin 7, (a=i∨a=i+2∨a=i+4) →
        (b=i∨b=i+2∨b=i+4) → ¬(a+1=b∨b+1=a) := by decide
    exact noAdj i _ _ hxC hyC ((hc ⟨x,hx⟩ ⟨y,hy⟩).mp hxy)
  have hnbr (a : V) : G.IsIndepSet (N a) :=
    G.isIndepSet_neighborSet_of_triangleFree htf a
  have huvDisj : Disjoint (N u) (N v) := by
    refine Set.disjoint_left.mpr fun x hxu hxv => ?_
    exact hnbr x hxu.symm hxv.symm huv.ne huv
  have hA (a : V) (ha : a=u∨a=v) : Disjoint (N a) T := by
    refine Set.disjoint_left.mpr fun x hxa hx => (hTu hx).2 ?_
    rcases ha with rfl | rfl
    · exact Or.inl hxa
    · exact Or.inr hxa
  have hres (x : R) : (N x.1 ∩ R).ncard = ((G.induce R).neighborSet x).ncard := by
    have hi : Subtype.val '' (G.induce R).neighborSet x = N x.1 ∩ R := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨hz, z.property⟩
      · rintro ⟨hy, hz⟩
        exact ⟨⟨y,hz⟩, hy, rfl⟩
    rw [← hi, Set.ncard_image_of_injective _ Subtype.val_injective]
  have cap (a b : V) (ha : a=u∨a=v) (hb : b=u∨b=v)
      (hR : R = Set.univ \ (N a ∪ N b)) (hD : Disjoint (N a) (N b)) :
      P a + (∑ x ∈ T.toFinset, (N x ∩ R).ncard) ≤
        T.ncard * ((Fintype.card V-1)/2 - (N b).ncard) := by
    refine rootTripleCap (R := R) G (hnbr a) hT (hA a ha) _ ?_
    intro x hx
    let z : R := ⟨x, hTu hx⟩
    have hdif : (N x \ R) \ N b = N x ∩ N a := by
      rw [hR]
      ext y
      change ((y ∈ N x ∧ ¬ (_ ∧ ¬ (y ∈ N a ∨ y ∈ N b))) ∧ ¬ y ∈ N b) ↔
        y ∈ N x ∧ y ∈ N a
      have hy : y ∈ N a → y ∉ N b := fun hy => Set.disjoint_left.mp hD hy
      simp only [Set.mem_univ, true_and, not_not]
      tauto
    have h := root_cap z b hb
    change 2*((N b).ncard + ((N x \ R) \ N b).ncard +
      Nat.card {y : R // c y = c z + 1} + Nat.card {y : R // c y = c z - 1}) <
        Fintype.card V at h
    have hz := hrdeg z
    rw [← hres z] at hz
    rw [hdif] at h
    change (N x ∩ R).ncard = Nat.card {y : R // c y = c z + 1} +
      Nat.card {y : R // c y = c z - 1} at hz
    change (N x ∩ N a).ncard + (N x ∩ R).ncard ≤
      (Fintype.card V-1)/2 - (N b).ncard
    rw [hz]
    omega
  have cu := cap u v (Or.inl rfl) (Or.inr rfl) rfl huvDisj
  have cv := cap v u (Or.inr rfl) (Or.inl rfl) (by simp only [R, Set.union_comm]) huvDisj.symm
  by_cases h : P u ≤ P v
  · exact hle V G u v htf hn helo hehi hcol hm2 hind hc5 hpair hml hm3 hcomp hdeg hlow
      huv hord hheavy hdu hmax hsum hrlo hrhi hedge htriple c surj hc obs he hrdeg hsize hprofile
      pair_cap root_cap cut i hmaxT hcovU horder fu fv cu cv h
  · have h' := lt_of_not_ge h
    change Fintype.card V^2*T.ncard < 50*P v*(Fintype.card V/2-(N v).ncard) at fv
    have ff := fv.trans_le (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 50 h'.le))
    exact hgt V G u v htf hn helo hehi hcol hm2 hind hc5 hpair hml hm3 hcomp hdeg hlow
      huv hord hheavy hdu hmax hsum hrlo hrhi hedge htriple c surj hc obs he hrdeg hsize hprofile
      pair_cap root_cap cut i hmaxT hcovU horder ff fv cu cv h'

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
