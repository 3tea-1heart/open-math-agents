import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1

/-!
The two witness neighborhoods are disjoint and cover at least half the
graph. Keep one neighborhood and the opposite witness's residual contacts.
The resulting set has at most half the vertices on the side selected by
the degree comparison. Weight the remaining vertices uniformly to obtain
an exact bound on the edges of the two nested sets.
-/

open Finset
open scoped BigOperators

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V),
  let n := Fintype.card V
  let e := G.edgeSet.ncard
  let N := G.neighborSet
  let A := G.Adj
  let d x := (N x).ncard
  let t := ∑ x,d x^2
  let E (S : Set V) := (G.induce S).edgeSet.ncard
  let R := Set.univ \ (N u∪N v)
  G.CliqueFree 3 → 12≤n → 197*n^2<2000*e → 9*e≤n^2 → ¬G.Colorable 4 →
  11240*t+931*n^3<14163*n*e →
  (∀ I,G.IsIndepSet I → 8*I.ncard<3*n) →
  (¬∃ c : V→Fin 5,∀ x y,A x y → c x+1=c y∨c y+1=c x) →
  (∀ x y,¬A x y → 2*(N x∪N y).ncard<n) →
  10*n*e<6*t+n^3 → 3*n*t+8*e^2<2*n^2*e+6*(∑ x,d x^3) →
  (∀ x,4*E (Set.univ \ N x)<(n-1-d x)*(n-2*d x)) →
  (∀ x,200*d x<69*n) → (∃ x,4*d x<n) →
  A u v → d u≤d v → n<2*(d u+d v) → 93*n<500*d u →
  (∀ x y,A x y → d x+d y≤d u+d v) → 8*(d u+d v)<5*n →
  3*n^2<500*E R → 250*E R<11*n^2 →
  (∃ x y,A x y∧2*(d x+d y)<n) →
  (∃ x y z,¬A x y∧¬A x z∧¬A y z∧n≤2*(N x∪N y∪N z).ncard) →
  (26≤n → ∃ a b c s,a≠c∧b≠s∧A a b∧A b c∧A c s∧A s a) →
  ∀ f : Fin 7 → R, let a i (x : R) := A (f i).1 x.1
  Function.Injective f → (∀ i,a i (f (i+1))) →
  ∀ c : R→Fin 7, (∀ i,c (f i)=i) →
  (∀ x i,a i x ↔ i=c x-1∨i=c x+1) →
  (∀ x y,A x.1 y.1 → c x+1=c y∨c y+1=c x) →
  (∀ i,¬(G.induce {x | ∀ hx : x∈R,c ⟨x,hx⟩=i}).Colorable 2) →
  let P z i := ∃ x : R,c x=i ∧ A x.1 z
  let T z i := P z i ∧ P z (i+3) ∧ P z (i+5)
  (∃ (x y : R), c x+1=c y ∧ ¬A x.1 y.1 ∧ 2*(d x.1+d y.1)<n) →
  (∀ (x y : R), c x+1=c y → Disjoint (N x.1) (N y.1)) →
  (∀ i,(∃ z,A u z ∧ T z i) ∧ (∃ z,A v z ∧ T z i)) →
  ∀ (i : Fin 7) (z w : V), A u z → A v w → A z w →
  (∀ j,P z j ↔ j=i∨j=i+3∨j=i+5) → (∀ j,P w j ↔ P z j) →
  n≤2*(d z+d w) → d z≤d u →
  let U := N z∪N w
  let B := N z∪(N w∩R)
  let a := U.ncard
  let b := B.ncard
  let k := n/2
  G.IsIndepSet (U∩R) → b<a → b≤k → k≤a → n^2*(a-b)<50*((a-k)*E B+(k-b)*E U) →
  (∀ q : V→ℚ,(∀ x,0≤q x∧q x≤1) → (↑k : ℚ)≤∑ x,q x →
    (n : ℚ)^2<25*∑ x,∑ y,if A x y then q x*q y else 0) →
  ∃ S : Set V,n≤2*S.ncard+1∧50*E S≤n^2

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V),
  let n := Fintype.card V
  let e := G.edgeSet.ncard
  let N := G.neighborSet
  let A := G.Adj
  let d x := (N x).ncard
  let t := ∑ x,d x^2
  let E (S : Set V) := (G.induce S).edgeSet.ncard
  let R := Set.univ \ (N u∪N v)
  G.CliqueFree 3 → 12≤n → 197*n^2<2000*e → 9*e≤n^2 → ¬G.Colorable 4 →
  11240*t+931*n^3<14163*n*e →
  (∀ I,G.IsIndepSet I → 8*I.ncard<3*n) →
  (¬∃ c : V→Fin 5,∀ x y,A x y → c x+1=c y∨c y+1=c x) →
  (∀ x y,¬A x y → 2*(N x∪N y).ncard<n) →
  10*n*e<6*t+n^3 → 3*n*t+8*e^2<2*n^2*e+6*(∑ x,d x^3) →
  (∀ x,4*E (Set.univ \ N x)<(n-1-d x)*(n-2*d x)) →
  (∀ x,200*d x<69*n) → (∃ x,4*d x<n) →
  A u v → d u≤d v → n<2*(d u+d v) → 93*n<500*d u →
  (∀ x y,A x y → d x+d y≤d u+d v) → 8*(d u+d v)<5*n →
  3*n^2<500*E R → 250*E R<11*n^2 →
  (∃ x y,A x y∧2*(d x+d y)<n) →
  (∃ x y z,¬A x y∧¬A x z∧¬A y z∧n≤2*(N x∪N y∪N z).ncard) →
  (26≤n → ∃ a b c s,a≠c∧b≠s∧A a b∧A b c∧A c s∧A s a) →
  ∀ f : Fin 7 → R, let a i (x : R) := A (f i).1 x.1
  Function.Injective f → (∀ i,a i (f (i+1))) →
  ∀ c : R→Fin 7, (∀ i,c (f i)=i) →
  (∀ x i,a i x ↔ i=c x-1∨i=c x+1) →
  (∀ x y,A x.1 y.1 → c x+1=c y∨c y+1=c x) →
  (∀ i,¬(G.induce {x | ∀ hx : x∈R,c ⟨x,hx⟩=i}).Colorable 2) →
  let P z i := ∃ x : R,c x=i ∧ A x.1 z
  let T z i := P z i ∧ P z (i+3) ∧ P z (i+5)
  (∃ (x y : R), c x+1=c y ∧ ¬A x.1 y.1 ∧ 2*(d x.1+d y.1)<n) →
  (∀ (x y : R), c x+1=c y → Disjoint (N x.1) (N y.1)) →
  (∀ i,(∃ z,A u z ∧ T z i) ∧ (∃ z,A v z ∧ T z i)) →
  ∀ (i : Fin 7) (z w : V), A u z → A v w → A z w →
  (∀ j,P z j ↔ j=i∨j=i+3∨j=i+5) → (∀ j,P w j ↔ P z j) →
  n≤2*(d z+d w) → d u<d z →
  let U := N z∪N w
  let B := N w∪(N z∩R)
  let a := U.ncard
  let b := B.ncard
  let k := n/2
  G.IsIndepSet (U∩R) → b<a → b≤k → k≤a → n^2*(a-b)<50*((a-k)*E B+(k-b)*E U) →
  (∀ q : V→ℚ,(∀ x,0≤q x∧q x≤1) → (↑k : ℚ)≤∑ x,q x →
    (n : ℚ)^2<25*∑ x,∑ y,if A x y then q x*q y else 0) →
  ∃ S : Set V,n≤2*S.ncard+1∧50*E S≤n^2

open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2 (two_mul_induce_edgeSet_ncard)

private lemma sum_indicator {V : Type} [Fintype V] (T : Set V) (q : ℚ)
    [DecidablePred (· ∈ T)] :
    (∑ y : V, if y ∈ T then q else 0) = (T.ncard : ℚ) * q := by
  classical
  have hc : (Finset.univ.filter (· ∈ T)).card = T.ncard := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext y
    simp
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hc]

private lemma sum_edges {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : Set V) [DecidablePred (· ∈ T)] (q : ℚ) :
    (∑ y : V, ∑ z : V, if G.Adj y z then if y ∈ T ∧ z ∈ T then q else 0 else 0) =
      2 * ((G.induce T).edgeSet.ncard : ℚ) * q := by
  classical
  let F := Finset.univ.filter (· ∈ T)
  have hF : (F : Set V) = T := by ext y; simp [F]
  have hsum (y : V) :
      (∑ z : V, if G.Adj y z then if y ∈ T ∧ z ∈ T then q else 0 else 0) =
        if y ∈ T then ((F.filter (G.Adj y)).card : ℚ) * q else 0 := by
    by_cases hy : y ∈ T
    · simp only [hy, true_and, if_true]
      rw [show (∑ z : V, if G.Adj y z then if z ∈ T then q else 0 else 0) =
          ∑ z : V, if z ∈ T ∧ G.Adj y z then q else 0 by
        apply Finset.sum_congr rfl
        intro z _
        by_cases hz : z ∈ T <;> by_cases hz' : G.Adj y z <;> simp [hz, hz']]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      simp [F, Finset.filter_filter]
    · simp [hy]
  simp_rw [hsum]
  rw [← Finset.sum_filter, ← Finset.sum_mul, ← Nat.cast_sum]
  change (↑(∑ y ∈ F, (F.filter (G.Adj y)).card) : ℚ) * q = _
  rw [← two_mul_induce_edgeSet_ncard G F, hF, Nat.cast_mul]
  norm_num

private lemma cut_bound {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (n : ℕ) (B U : Set V) (hBU : B ⊆ U) (hind : G.IsIndepSet (U \ B))
    (hb : B.ncard ≤ n/2) (ha : n/2 ≤ U.ncard) (hne : B.ncard < U.ncard)
    (cut : ∀ q : V → ℚ, (∀ x, 0 ≤ q x ∧ q x ≤ 1) →
      (↑(n/2) : ℚ) ≤ ∑ x, q x →
      (n : ℚ)^2 < 25*∑ x, ∑ y, if G.Adj x y then q x*q y else 0) :
    n^2*(U.ncard-B.ncard) <
      50*((U.ncard-n/2)*(G.induce B).edgeSet.ncard +
          (n/2-B.ncard)*(G.induce U).edgeSet.ncard) := by
  classical
  have hcard : (U \ B).ncard + B.ncard = U.ncard := by
    rw [← Set.ncard_union_eq (Set.disjoint_sdiff_left : Disjoint (U \ B) B),
      Set.sdiff_union_of_subset hBU]
  let r : ℚ := ((↑(n/2) : ℚ) - B.ncard) / ((U.ncard : ℚ) - B.ncard)
  have hpos : (0 : ℚ) < (U.ncard : ℚ) - B.ncard := sub_pos.mpr (by exact_mod_cast hne)
  have hbq : (B.ncard : ℚ) ≤ (↑(n/2) : ℚ) := by exact_mod_cast hb
  have haq : (↑(n/2) : ℚ) ≤ (U.ncard : ℚ) := by exact_mod_cast ha
  have hr0 : 0 ≤ r := div_nonneg (sub_nonneg.mpr hbq) hpos.le
  have hr1 : r ≤ 1 := (div_le_one hpos).2 (sub_le_sub_right haq _)
  have hr : r * ((U.ncard : ℚ) - B.ncard) = (↑(n/2) : ℚ) - B.ncard :=
    div_mul_cancel₀ _ hpos.ne'
  let q (x : V) : ℚ := (if x∈B then 1 else 0) + (if x∈U\B then r else 0)
  have hq (x : V) : 0 ≤ q x ∧ q x ≤ 1 := by
    by_cases h : x∈B <;> by_cases h' : x∈U <;> simp [q, h, h', hr0, hr1]
  have hmass : (∑ x, q x) = (↑(n/2) : ℚ) := by
    simp only [q, Finset.sum_add_distrib, sum_indicator, mul_one]
    have hcardq : ((U\B).ncard : ℚ) + B.ncard = U.ncard := by exact_mod_cast hcard
    have hdq : ((U\B).ncard : ℚ) = (U.ncard : ℚ) - B.ncard := by linarith
    rw [hdq, mul_comm _ r, hr]
    ring
  have hprod (x y : V) (h : G.Adj x y) : q x*q y =
      (if x∈B ∧ y∈B then 1-r else 0) + (if x∈U ∧ y∈U then r else 0) := by
    by_cases hx : x∈B
    · have hx' := hBU hx
      by_cases hy : y∈B
      · simp [q, hx, hx', hy, hBU hy]
      · by_cases hy' : y∈U <;> simp [q, hx, hx', hy, hy']
    · by_cases hy : y∈B
      · by_cases hx' : x∈U <;> simp [q, hx, hx', hy, hBU hy]
      · by_cases hx' : x∈U <;> by_cases hy' : y∈U <;> simp [q, hx, hx', hy, hy']
        exact (hind ⟨hx',hx⟩ ⟨hy',hy⟩ h.ne h).elim
  have hterm (x y : V) : (if G.Adj x y then q x*q y else 0) =
      (if G.Adj x y then if x∈B ∧ y∈B then 1-r else 0 else 0) +
      (if G.Adj x y then if x∈U ∧ y∈U then r else 0 else 0) := by
    by_cases h : G.Adj x y
    · simpa only [if_pos h] using hprod x y h
    · simp [h]
  have hc := cut q hq hmass.ge
  simp_rw [hterm, Finset.sum_add_distrib, sum_edges] at hc
  have hc' := mul_lt_mul_of_pos_right hc hpos
  have hrat : (n : ℚ)^2*((U.ncard : ℚ)-B.ncard) <
      50*(((U.ncard : ℚ)-(↑(n/2) : ℚ))*((G.induce B).edgeSet.ncard : ℚ)+
      ((↑(n/2) : ℚ)-B.ncard)*((G.induce U).edgeSet.ncard : ℚ)) := by
    linear_combination hc' + 50*(((G.induce U).edgeSet.ncard : ℚ) -
       (G.induce B).edgeSet.ncard)*hr
  have hle : B.ncard ≤ U.ncard := hne.le
  rw [← Nat.cast_lt (α := ℚ)]
  push_cast [Nat.cast_sub hle, Nat.cast_sub hb, Nat.cast_sub ha]
  exact hrat

private lemma subhalf {V : Type} [Fintype V] (G : SimpleGraph V) {u v z w : V}
    (htf : G.CliqueFree 3) (huv : G.Adj u v) (hvw : G.Adj v w)
    (hpair : ∀ x y, ¬ G.Adj x y → 2*(G.neighborSet x∪G.neighborSet y).ncard < Fintype.card V)
    (hz : (G.neighborSet z).ncard ≤ (G.neighborSet u).ncard) :
    2*(G.neighborSet z ∪ (G.neighborSet w ∩
        (Set.univ \ (G.neighborSet u∪G.neighborSet v)))).ncard < Fintype.card V := by
  have hnuw : ¬ G.Adj u w := fun h =>
    G.isIndepSet_neighborSet_of_triangleFree htf v huv.symm hvw h.ne h
  let Q := G.neighborSet w ∩ (Set.univ \ (G.neighborSet u∪G.neighborSet v))
  have hdis : Disjoint (G.neighborSet u) Q :=
    Set.disjoint_left.2 fun _ hx hy => hy.2.2 (Or.inl hx)
  have hsub : G.neighborSet u ∪ Q ⊆ G.neighborSet u ∪ G.neighborSet w := by
    intro x hx
    exact hx.elim Or.inl (fun h => Or.inr h.1)
  have hcount := Set.ncard_le_ncard hsub
  rw [Set.ncard_union_eq hdis] at hcount
  have hsmall := Set.ncard_union_le (G.neighborSet z) Q
  have hp := hpair u w hnuw
  change 2*(G.neighborSet z ∪ Q).ncard < Fintype.card V
  omega

set_option maxHeartbeats 500000 in
theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro left right V _ G _ u v
  dsimp only
  intro htf hn helo hehi hcol hm2 hind hc5 hpair hml hm3 hcomp hdeg hlow
    huv hord hheavy hdu hmax hsum hrlo hrhi hedge htriple hc4 f finj cycle c fixes sides step
    obstruct missing disjoint both i z w huz hvw hzw hp hs hlarge cut
  let N := G.neighborSet
  let R := Set.univ \ (N u∪N v)
  let U := N z∪N w
  have hdis : Disjoint (N z) (N w) := by
    refine Set.disjoint_left.2 ?_
    intro x hx hy
    exact G.isIndepSet_neighborSet_of_triangleFree htf x (SimpleGraph.Adj.symm hx) (SimpleGraph.Adj.symm hy) hzw.ne hzw
  have hcard : U.ncard = (N z).ncard + (N w).ncard := Set.ncard_union_eq hdis
  have hcover : Fintype.card V ≤ 2*U.ncard := by
    rw [hcard]
    exact hlarge
  have ha : Fintype.card V/2 ≤ U.ncard := by omega
  have hpalette (x : R) (hx : x.1∈U) : c x=i ∨ c x=i+3 ∨ c x=i+5 := by
    rcases hx with h | h
    · exact (hp (c x)).mp ⟨x,rfl,SimpleGraph.Adj.symm h⟩
    · exact (hp (c x)).mp ((hs (c x)).mp ⟨x,rfl,SimpleGraph.Adj.symm h⟩)
  have hsep : ∀ i j k : Fin 7, (j=i ∨ j=i+3 ∨ j=i+5) →
      (k=i ∨ k=i+3 ∨ k=i+5) → ¬(j+1=k ∨ k+1=j) := by decide
  have hres : G.IsIndepSet (U∩R) := by
    intro x hx y hy _ hxy
    exact hsep i _ _ (hpalette ⟨x,hx.2⟩ hx.1) (hpalette ⟨y,hy.2⟩ hy.1)
      (step ⟨x,hx.2⟩ ⟨y,hy.2⟩ hxy)
  by_cases hzu : (N z).ncard ≤ (N u).ncard
  · let B := N z∪(N w∩R)
    have hb' : 2*B.ncard < Fintype.card V := subhalf G htf huv hvw hpair hzu
    have hb : B.ncard ≤ Fintype.card V/2 := by omega
    have hbU : B.ncard < U.ncard := by omega
    have hBU : B ⊆ U := by
      intro x hx
      exact hx.elim Or.inl (fun hy => Or.inr hy.1)
    have hi : G.IsIndepSet (U\B) := (G.isIndepSet_neighborSet_of_triangleFree htf w).mono (by
      intro x hx
      exact hx.1.elim (fun l => (hx.2 (Or.inl l)).elim) id)
    exact left V G u v htf hn helo hehi hcol hm2 hind hc5 hpair hml hm3 hcomp hdeg hlow
      huv hord hheavy hdu hmax hsum hrlo hrhi hedge htriple hc4 f finj cycle c fixes sides step
      obstruct missing disjoint both i z w huz hvw hzw hp hs hlarge hzu hres hbU hb ha
      (cut_bound G _ B U hBU hi hb ha hbU cut) cut
  · have hmax' := hmax z w hzw
    have hwv : (N w).ncard ≤ (N v).ncard := by
      change (N z).ncard+(N w).ncard ≤ (N u).ncard+(N v).ncard at hmax'
      omega
    let B := N w∪(N z∩R)
    have hb' : 2*B.ncard < Fintype.card V := by
      simpa only [B,R,N,Set.union_comm (G.neighborSet v) (G.neighborSet u)] using subhalf G htf huv.symm huz hpair hwv
    have hb : B.ncard ≤ Fintype.card V/2 := by omega
    have hbU : B.ncard < U.ncard := by omega
    have hBU : B ⊆ U := by
      intro x hx
      exact hx.elim Or.inr (fun hy => Or.inl hy.1)
    have hi : G.IsIndepSet (U\B) := (G.isIndepSet_neighborSet_of_triangleFree htf z).mono (by
      intro x hx
      exact hx.1.elim id (fun r => (hx.2 (Or.inl r)).elim))
    exact right V G u v htf hn helo hehi hcol hm2 hind hc5 hpair hml hm3 hcomp hdeg hlow
      huv hord hheavy hdu hmax hsum hrlo hrhi hedge htriple hc4 f finj cycle c fixes sides step
      obstruct missing disjoint both i z w huz hvw hzw hp hs hlarge (Nat.lt_of_not_ge hzu) hres hbU hb ha
      (cut_bound G _ B U hBU hi hb ha hbU cut) cut

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
