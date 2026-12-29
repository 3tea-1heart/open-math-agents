import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1

/-!
In the triple-only case, the noncovering pairs and the smaller root
neighborhood bound the total residual mass. The root union bound caps
the edges from the covering triple to the larger root neighborhood.
These inequalities exclude orders at most twenty-one.
-/

open Finset
open scoped BigOperators
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ (n a b r : ℕ), 12 ≤ n → n ≤ 21 → a ≤ b → 200*b < 69*n → 93*n < 500*a →
    n < 2*(a+b) → 8*(a+b) < 5*n → a+b+r=n →
    2*r ≤ 7*(n/2-b-1) → 3*r ≤ 7*(n/2-a-1) →
    n^2 < 50*((n-1)/2-a-2)*(n/2-b) → False

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V),
  let n := Fintype.card V
  let e := G.edgeSet.ncard
  let N := G.neighborSet
  let d x := (N x).ncard
  let t := ∑ x,d x^2
  let E (S : Set V) := (G.induce S).edgeSet.ncard
  let R := Set.univ \ (N u∪N v)
  G.CliqueFree 3 → 12≤n → 21<n → 197*n^2<2000*e → 9*e≤n^2 → ¬G.Colorable 4 →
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
  (∀ i,d u+s i+s (i+2)+s (i+4)<n/2) →
  (∀ i (x y : R),c x=i+1 → c y=i+3 →
    2*(((N x.1∪N y.1)\R).ncard+s i+s (i+2)+s (i+4))<n) →
  (∀ (x : R) a,a=u∨a=v →
    2*(d a+((N x.1\R)\N a).ncard+s (c x+1)+s (c x-1))<n) →
  (∀ w : V→ℚ,(∀ x,0≤w x∧w x≤1) → (↑(n/2) : ℚ)≤∑ x,w x →
    (n : ℚ)^2<25*∑ x,∑ y,if G.Adj x y then w x*w y else 0) →
  (∀ i j : Fin 7,i≠j → i+1≠j → j+1≠i → d v+s i+s j<n/2) →
  ∀ i,let T : Set V := {x | ∃ h : x∈R,c ⟨x,h⟩=i∨c ⟨x,h⟩=i+2∨c ⟨x,h⟩=i+4}
  (∀ j,s j+s (j+2)+s (j+4)≤T.ncard) → n/2≤d v+T.ncard →
  n^2*T.ncard<50*E (N v∪T)*(n/2-d v) →
  ∃ S : Set V,n≤2*S.ncard+1∧50*E S≤n^2

section EdgeBound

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


private lemma bipartite_bound {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A T : Set V) (k : ℕ)
    (hd : Disjoint T A) (hT : G.IsIndepSet T) (hA : G.IsIndepSet A)
    (hrow : ∀ x ∈ T, (G.neighborSet x ∩ A).ncard ≤ k) :
    (G.induce (A ∪ T)).edgeSet.ncard ≤ T.ncard*k := by
  classical
  have hd' : Disjoint T.toFinset A.toFinset := by
    simpa only [← Finset.disjoint_coe, Set.coe_toFinset] using hd
  have ht' : ∀ x ∈ T.toFinset, ∀ y ∈ T.toFinset, ¬ G.Adj x y := by
    intro x hx y hy h
    exact hT (by simpa using hx) (by simpa using hy) h.ne h
  have ha' : ∀ x ∈ A.toFinset, ∀ y ∈ A.toFinset, ¬ G.Adj x y := by
    intro x hx y hy h
    exact hA (by simpa using hx) (by simpa using hy) h.ne h
  have he := crossEdges_bipartite_eq_induce G hd' ht' ha'
  rw [Finset.coe_union, Set.coe_toFinset, Set.coe_toFinset, Set.union_comm] at he
  rw [← he]
  calc
    _ ≤ ∑ _x ∈ T.toFinset, k := by
      refine Finset.sum_le_sum fun x hx => ?_
      have hf : (A.toFinset.filter (G.Adj x) : Set V) = G.neighborSet x ∩ A := by
        ext y
        simp [and_comm]
      simpa only [← hf, Set.ncard_coe_finset] using hrow x (by simpa using hx)
    _ = T.ncard*k := by simp [Set.ncard_eq_toFinset_card']

end EdgeBound

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro hsmall hlarge V _ G _ u v
  dsimp only
  intro htf hn helo hehi hcol hm2 hind hc5 hpair hml hm3 hcomp hdeg hlow
    huv hord hheavy hdu hmax hsum hrlo hrhi hedge htriple hc4
    c surj hc obs he hrdeg hsize hprofile hu pair_cap root_cap cut hp i hmaxT hcover hcut
  let n := Fintype.card V
  by_cases hn21 : 21<n
  · exact hlarge V G u v htf hn hn21 helo hehi hcol hm2 hind hc5 hpair hml hm3 hcomp hdeg hlow
      huv hord hheavy hdu hmax hsum hrlo hrhi hedge htriple hc4
      c surj hc obs he hrdeg hsize hprofile hu pair_cap root_cap cut hp i hmaxT hcover hcut
  exfalso
  classical
  let N := G.neighborSet
  let R := Set.univ \ (N u ∪ N v)
  let a := (N u).ncard
  let b := (N v).ncard
  let s (j : Fin 7) := Nat.card {x : R // c x=j}
  let r := ∑ j,s j
  let T : Set V := {x | ∃ hx : x∈R,c ⟨x,hx⟩=i∨c ⟨x,hx⟩=i+2∨c ⟨x,hx⟩=i+4}
  have hd : Disjoint (N u) (N v) :=
    Set.disjoint_left.mpr fun x hx hy =>
      G.isIndepSet_neighborSet_of_triangleFree htf x hx.symm hy.symm huv.ne huv
  have htotal : a+b+r=n := by
    have ht := Set.ncard_add_ncard_compl (N u ∪ N v)
    rw [Set.ncard_union_eq hd] at ht
    change r=R.ncard at hsize
    rw [hsize]
    rw [show R = (N u ∪ N v)ᶜ from (Set.compl_eq_univ_sdiff _).symm]
    exact ht.trans Nat.card_eq_fintype_card
  have hspos (j : Fin 7) : 0 < s j := by
    obtain ⟨x,hx⟩ := surj j
    exact Nat.card_pos_iff.mpr ⟨⟨⟨x,hx⟩⟩, inferInstance⟩
  have hb2 (j : Fin 7) : s j+s (j+2) ≤ n/2-b-1 := by
    have hne : ∀ k : Fin 7,k≠k+2 ∧ k+1≠k+2 ∧ (k+2)+1≠k := by decide
    obtain ⟨h0,h1,h2⟩ := hne j
    have h := hp j (j+2) h0 h1 h2
    change b+s j+s (j+2)<n/2 at h
    omega
  have ha3 (j : Fin 7) : s j+s (j+2)+s (j+4) ≤ n/2-a-1 := by
    have h := hu j
    change a+s j+s (j+2)+s (j+4)<n/2 at h
    omega
  have hs_shift (k : Fin 7) : (∑ j,s (j+k))=r := Equiv.sum_comp (Equiv.addRight k) s
  have hb_sum : 2*r ≤ 7*(n/2-b-1) := by
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 7))) fun j _ => hb2 j
    rw [Finset.sum_add_distrib, hs_shift 2] at h
    simpa [r, two_mul, mul_comm] using h
  have ha_sum : 3*r ≤ 7*(n/2-a-1) := by
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 7))) fun j _ => ha3 j
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hs_shift 2, hs_shift 4] at h
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    change r+r+r ≤ 7*(n/2-a-1) at h
    omega
  have hsub : T ⊆ R := fun _ hx => hx.choose
  have hdisT : Disjoint T (N v) := Set.disjoint_left.mpr fun _ hx hy => (hsub hx).2 (Or.inr hy)
  have hT : G.IsIndepSet T := by
    rintro x ⟨hx,hcx⟩ y ⟨hy,hcy⟩ _ hadj
    have noAdj : ∀ j l m : Fin 7, (l=j∨l=j+2∨l=j+4) → (m=j∨m=j+2∨m=j+4) →
        ¬(l+1=m∨m+1=l) := by decide
    exact noAdj i _ _ hcx hcy ((hc ⟨x,hx⟩ ⟨y,hy⟩).mp hadj)
  have hrow (x : V) (hx : x∈T) : (N x ∩ N v).ncard ≤ (n-1)/2-a-2 := by
    let y : R := ⟨x,hsub hx⟩
    have hset : (N x\R)\N u = N x ∩ N v := by
      ext z
      simp only [Set.mem_sdiff, Set.mem_inter_iff, R, Set.mem_univ, true_and, Set.mem_union,
        not_not]
      constructor
      · rintro ⟨⟨hz, hzu | hzv⟩, hnu⟩
        · exact (hnu hzu).elim
        · exact ⟨hz, hzv⟩
      · rintro ⟨hz, hzv⟩
        exact ⟨⟨hz, Or.inr hzv⟩, fun hzu => Set.disjoint_left.mp hd hzu hzv⟩
    have h := root_cap y u (Or.inl rfl)
    change 2*(a+((N x\R)\N u).ncard+s (c y+1)+s (c y-1))<n at h
    rw [hset] at h
    have h1 := hspos (c y+1)
    have h2 := hspos (c y-1)
    omega
  have hbound := bipartite_bound G (N v) T ((n-1)/2-a-2) hdisT hT
    (G.isIndepSet_neighborSet_of_triangleFree htf v) hrow
  change n^2*T.ncard<50*(G.induce (N v∪T)).edgeSet.ncard*(n/2-b) at hcut
  have hprod := Nat.mul_le_mul_right (n/2-b) (Nat.mul_le_mul_left 50 hbound)
  have hlt := hcut.trans_le hprod
  have hlt' : n^2*T.ncard < (50*((n-1)/2-a-2)*(n/2-b))*T.ncard := by
    simpa only [mul_assoc, mul_left_comm, mul_comm] using hlt
  have hineq := Nat.lt_of_mul_lt_mul_right hlt'
  exact hsmall n a b r hn (Nat.le_of_not_gt hn21) hord (hdeg v) hdu hheavy hsum
    htotal hb_sum ha_sum hineq

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
