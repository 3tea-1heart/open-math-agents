import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1

/-!
The disjoint witness neighborhoods cover less than half of the graph.
Their complement supplies a uniform integer-half cut. Every vertex
in that complement is nonadjacent to both witnesses, so the larger
witness neighborhood bounds its degree there. A two-coloring of the
complement would extend to a four-coloring of the whole graph.
-/

open Finset
open scoped BigOperators

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1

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
  2*(d z+d w)<n →
  d z≤d w →
  let C := Set.univ \ (N z∪N w)
  ¬(G.induce C).Colorable 2 → C.ncard+d z+d w=n → n^2*C.ncard^2<50*(n/2)^2*E C →
  (∀ x∈C,2*((N x∩C).ncard+d w)<n) →
  (∀ w : V→ℚ,(∀ x,0≤w x∧w x≤1) → (↑(n/2) : ℚ)≤∑ x,w x →
    (n : ℚ)^2<25*∑ x,∑ y,if A x y then w x*w y else 0) →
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
  2*(d z+d w)<n →
  d w<d z →
  let C := Set.univ \ (N z∪N w)
  ¬(G.induce C).Colorable 2 → C.ncard+d z+d w=n → n^2*C.ncard^2<50*(n/2)^2*E C →
  (∀ x∈C,2*((N x∩C).ncard+d z)<n) →
  (∀ w : V→ℚ,(∀ x,0≤w x∧w x≤1) → (↑(n/2) : ℚ)≤∑ x,w x →
    (n : ℚ)^2<25*∑ x,∑ y,if A x y then w x*w y else 0) →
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

private lemma uniform_cut {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (n : ℕ) (T : Set V) (hh : n/2 ≤ T.ncard) (hn : 12 ≤ n)
    (hd : ∀ w : V → ℚ, (∀ y, w y ∈ Set.Icc 0 1) → (↑(n/2) : ℚ) ≤ ∑ y, w y →
      (n : ℚ)^2 < 25*∑ y, ∑ z, if G.Adj y z then w y*w z else 0) :
    n^2*T.ncard^2 < 50*(n/2)^2*(G.induce T).edgeSet.ncard := by
  classical
  have hp : (0 : ℚ) < T.ncard := by
    exact_mod_cast (show 0 < T.ncard by omega)
  let b : ℚ := (↑(n/2) : ℚ) / T.ncard
  have hb : b ∈ Set.Icc (0 : ℚ) 1 :=
    ⟨div_nonneg (by positivity) hp.le, (div_le_iff₀ hp).2 (by simpa only [one_mul] using (show (↑(n/2) : ℚ) ≤ T.ncard by exact_mod_cast hh))⟩
  let w (y : V) : ℚ := if y ∈ T then b else 0
  have hw (y : V) : w y ∈ Set.Icc 0 1 := by
    by_cases hy : y ∈ T <;> simp [w, hy, hb]
  have hm : (∑ y, w y) = (↑(n/2) : ℚ) := by
    rw [sum_indicator]
    exact mul_div_cancel₀ _ hp.ne'
  have he (y z : V) : w y * w z = if y ∈ T ∧ z ∈ T then b^2 else 0 := by
    by_cases hy : y ∈ T <;> by_cases hz : z ∈ T <;> simp [w, hy, hz, pow_two]
  have hd' := hd w hw hm.ge
  simp_rw [he] at hd'
  rw [sum_edges] at hd'
  have hmul := mul_lt_mul_of_pos_right hd' (pow_pos hp 2)
  have hratio : b^2 * (T.ncard : ℚ)^2 = (↑(n/2) : ℚ)^2 := by
    rw [← mul_pow, div_mul_cancel₀ _ hp.ne']
  have hbound : (n : ℚ)^2*(T.ncard : ℚ)^2 <
      50*(↑(n/2) : ℚ)^2*((G.induce T).edgeSet.ncard : ℚ) := by
    calc
      _ < _ := hmul
      _ = _ := by linear_combination 50 * ((G.induce T).edgeSet.ncard : ℚ) * hratio
  exact_mod_cast hbound

set_option maxHeartbeats 500000 in
theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  classical
  intro ordered reversed V _ G _ u v
  dsimp only
  intro htf hn helo hehi hcol hm2 hind hc5 hpair hml hm3 hcomp hdeg hlow
    huv hord hheavy hdu hmax hsum hrlo hrhi hedge htriple hc4 f finj cycle c fixes sides step
    obstruct missing disjoint both i z w huz hvw hzw hz hw light cut
  let N := G.neighborSet
  let C := Set.univ \ (N z ∪ N w)
  have disj : Disjoint (N z) (N w) :=
    Set.disjoint_left.mpr fun x hx hy ↦
      (G.isIndepSet_neighborSet_of_triangleFree htf x) hx.symm hy.symm hzw.ne hzw
  have size : C.ncard + (N z).ncard + (N w).ncard = Fintype.card V := by
    have hcard := Set.ncard_sdiff_add_ncard_of_subset
      (Set.subset_univ (N z ∪ N w))
    rw [Set.ncard_union_eq disj, Set.ncard_univ, Nat.card_eq_fintype_card] at hcard
    simpa only [C, Nat.add_assoc] using hcard
  have light' : 2 * ((N z).ncard + (N w).ncard) < Fintype.card V := light
  have floor := uniform_cut G (Fintype.card V) C
    (by omega) hn (fun a ha hmass ↦ cut a ha hmass)
  have nonbip : ¬(G.induce C).Colorable 2 := by
    rintro ⟨g⟩
    apply hcol
    have inside (x : V) (hz : x ∉ N z) (hw : x ∉ N w) : x ∈ C :=
      ⟨Set.mem_univ x, fun h ↦ h.elim hz hw⟩
    let color (x : V) : Fin 4 :=
      if hz : x ∈ N z then 2 else if hw : x ∈ N w then 3 else
        ⟨(g ⟨x, inside x hz hw⟩).val, by have := (g ⟨x, inside x hz hw⟩).isLt; omega⟩
    refine ⟨SimpleGraph.Coloring.mk color ?_⟩
    intro x y hxy he
    have hv := congrArg Fin.val he
    by_cases hx : x ∈ N z <;> by_cases hy : y ∈ N z
    · exact (G.isIndepSet_neighborSet_of_triangleFree htf z) hx hy hxy.ne hxy
    · by_cases hyw : y ∈ N w
      · simp [color, hx, hy, hyw] at hv
      · have := (g ⟨y, inside y hy hyw⟩).isLt
        simp [color, hx, hy, hyw] at hv
        omega
    · by_cases hxw : x ∈ N w
      · simp [color, hx, hy, hxw] at hv
      · have := (g ⟨x, inside x hx hxw⟩).isLt
        simp [color, hx, hy, hxw] at hv
        omega
    · by_cases hxw : x ∈ N w <;> by_cases hyw : y ∈ N w
      · exact (G.isIndepSet_neighborSet_of_triangleFree htf w) hxw hyw hxy.ne hxy
      · have := (g ⟨y, inside y hy hyw⟩).isLt
        simp [color, hx, hy, hxw, hyw] at hv
        omega
      · have := (g ⟨x, inside x hx hxw⟩).isLt
        simp [color, hx, hy, hxw, hyw] at hv
        omega
      · simp only [color, dif_neg hx, dif_neg hy, dif_neg hxw, dif_neg hyw] at hv
        exact g.valid (show (G.induce C).Adj ⟨x, inside x hx hxw⟩ ⟨y, inside y hy hyw⟩ from
          hxy) (Fin.ext hv)
  have cap (x s : V) (hx : x ∈ C) (hs : N s ⊆ N z ∪ N w) :
      2 * ((N x ∩ C).ncard + (N s).ncard) < Fintype.card V := by
    have hnxs : ¬G.Adj x s := fun h ↦ hx.2 (hs h.symm)
    have hdis : Disjoint (N x ∩ C) (N s) :=
      Set.disjoint_left.mpr fun _ hy hz ↦ hy.2.2 (hs hz)
    have hsub : (N x ∩ C) ∪ N s ⊆ N x ∪ N s :=
      Set.union_subset_union Set.inter_subset_left (fun _ h ↦ h)
    have hb := Set.ncard_le_ncard hsub
    rw [Set.ncard_union_eq hdis] at hb
    exact (Nat.mul_le_mul_left 2 hb).trans_lt (hpair x s hnxs)
  by_cases h : (G.neighborSet z).ncard ≤ (G.neighborSet w).ncard
  · exact ordered V G u v htf hn helo hehi hcol hm2 hind hc5 hpair hml hm3 hcomp hdeg hlow
      huv hord hheavy hdu hmax hsum hrlo hrhi hedge htriple hc4 f finj cycle c fixes sides step
      obstruct missing disjoint both i z w huz hvw hzw hz hw light h nonbip size floor (fun x hx ↦ cap x w hx Set.subset_union_right) cut
  · exact reversed V G u v htf hn helo hehi hcol hm2 hind hc5 hpair hml hm3 hcomp hdeg hlow
      huv hord hheavy hdu hmax hsum hrlo hrhi hedge htriple hc4 f finj cycle c fixes sides step
      obstruct missing disjoint both i z w huz hvw hzw hz hw light (Nat.lt_of_not_ge h) nonbip size floor (fun x hx ↦ cap x z hx Set.subset_union_left) cut

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
