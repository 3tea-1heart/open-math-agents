import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1

/-!
Split the complement of the neighborhoods of the light cycle edge at the
neighborhood of the opposite cycle vertex. That neighborhood is independent.
If the remaining set has at least floor(n/2) vertices, thin it uniformly.
Otherwise keep it and fill to floor(n/2) with a uniform weight on the
independent part. The two nonedges from the opposite vertex to the light
edge endpoints also bound the size of the independent part.
-/

open scoped BigOperators

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1

def H1 : Prop :=
 ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v x : V)
 (c : G.Coloring (Fin 4)) (i j k : Fin 4) (g : Fin 5 → V) (a : Fin 5),
 let n := Fintype.card V
 let e := G.edgeSet.ncard
 let A := G.Adj
 let N := G.neighborSet
 let d y := (N y).ncard
 let E T := (G.induce T).edgeSet.ncard
 let R := Set.univ \ (N (g a) ∪ N (g (a+1)))
 let S := R \ N (g (a+3))
 let h := n/2
 G.CliqueFree 3 → 12≤n → n^2<9*e → 8*e≤n^2 → ¬G.Colorable 3 →
 11240*(∑ y,d y^2)+931*n^3<14163*n*e →
 (∀ I,G.IsIndepSet I → 8*I.ncard<3*n) →
 (¬∃ f : V→Fin 5,∀ y z,A y z → f y+1=f z ∨ f z+1=f y) →
 (∀ y z,¬A y z → 2*(N y∪N z).ncard<n) →
 10*n*e<6*(∑ y,d y^2)+n^3 → 3*n*(∑ y,d y^2)+8*e^2<2*n^2*e+6*(∑ y,d y^3) →
 (∀ y,4*E (Set.univ \ N y)<(n-1-d y)*(n-2*d y)) →
 (∀ y z,A y z → 125*(d y+d z)<89*n) →
 A u v → d u≤d v → n<2*(d u+d v) → 93*n<500*d u →
 (∀ y z,A y z → d y+d z≤d u+d v) →
 let U := N u∪N v
 250*E (Set.univ \ U)<11*n^2 → ¬(G.induce (Set.univ \ U)).Colorable 1 →
 n^2*d v<25*E U*(n-2*d u) → n^2*d u<25*E U*(n-2*d v) →
 (∃ y,4*d y<n) →
 (∀ y z,A y z → 2*(d y+d z)<n → n^2<50*E (Set.univ \ (N y∪N z))) →
 (∃ y z t,¬A y z ∧ ¬A y t ∧ ¬A z t ∧ n≤2*(N y∪N z∪N t).ncard) →
 (21≤n → ∃ b t p q,b≠p ∧ t≠q ∧ A b t ∧ A t p ∧ A p q ∧ A q b) →
 (∀ (b : G.Coloring (Fin 4)) t,(c.colorClass i).ncard≤(b.colorClass t).ncard) →
 (∀ y,c y=i → ∀ t≠i,∃ z,A y z ∧ c z=t) →
 (∀ T : Set V,n≤2*T.ncard+1 → n^2/50<E T) →
 8*(c.colorClass i).ncard≤n → c x=i → j≠i → k≠i → j≠k → (∃ b,g b=x) →
 (∀ b,g b=x ∨ c (g b)=j ∨ c (g b)=k) → Function.Injective g →
 (∀ b t,A (g b) (g t) ↔ b+1=t ∨ t+1=b) →
 (∀ y,(Finset.univ.filter fun b => A y (g b)).card≤2) →
 (∃ y,(Finset.univ.filter fun b => A y (g b)).card<2) → (∑ b,d (g b))<2*n →
 2*(d (g a)+d (g (a+1)))<n → n^2<50*E R →
 R.ncard+d (g a)+d (g (a+1))=n →
 2*((R\S).ncard+max (d (g a)) (d (g (a+1))))<n →
 n^2*R.ncard^2<50*h^2*E R →
 h≤S.ncard → n^2*S.ncard^2<50*h^2*E S → False

def H2 : Prop :=
 ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (u v x : V)
 (c : G.Coloring (Fin 4)) (i j k : Fin 4) (g : Fin 5 → V) (a : Fin 5),
 let n := Fintype.card V
 let e := G.edgeSet.ncard
 let A := G.Adj
 let N := G.neighborSet
 let d y := (N y).ncard
 let E T := (G.induce T).edgeSet.ncard
 let R := Set.univ \ (N (g a) ∪ N (g (a+1)))
 let S := R \ N (g (a+3))
 let h := n/2
 G.CliqueFree 3 → 12≤n → n^2<9*e → 8*e≤n^2 → ¬G.Colorable 3 →
 11240*(∑ y,d y^2)+931*n^3<14163*n*e →
 (∀ I,G.IsIndepSet I → 8*I.ncard<3*n) →
 (¬∃ f : V→Fin 5,∀ y z,A y z → f y+1=f z ∨ f z+1=f y) →
 (∀ y z,¬A y z → 2*(N y∪N z).ncard<n) →
 10*n*e<6*(∑ y,d y^2)+n^3 → 3*n*(∑ y,d y^2)+8*e^2<2*n^2*e+6*(∑ y,d y^3) →
 (∀ y,4*E (Set.univ \ N y)<(n-1-d y)*(n-2*d y)) →
 (∀ y z,A y z → 125*(d y+d z)<89*n) →
 A u v → d u≤d v → n<2*(d u+d v) → 93*n<500*d u →
 (∀ y z,A y z → d y+d z≤d u+d v) →
 let U := N u∪N v
 250*E (Set.univ \ U)<11*n^2 → ¬(G.induce (Set.univ \ U)).Colorable 1 →
 n^2*d v<25*E U*(n-2*d u) → n^2*d u<25*E U*(n-2*d v) →
 (∃ y,4*d y<n) →
 (∀ y z,A y z → 2*(d y+d z)<n → n^2<50*E (Set.univ \ (N y∪N z))) →
 (∃ y z t,¬A y z ∧ ¬A y t ∧ ¬A z t ∧ n≤2*(N y∪N z∪N t).ncard) →
 (21≤n → ∃ b t p q,b≠p ∧ t≠q ∧ A b t ∧ A t p ∧ A p q ∧ A q b) →
 (∀ (b : G.Coloring (Fin 4)) t,(c.colorClass i).ncard≤(b.colorClass t).ncard) →
 (∀ y,c y=i → ∀ t≠i,∃ z,A y z ∧ c z=t) →
 (∀ T : Set V,n≤2*T.ncard+1 → n^2/50<E T) →
 8*(c.colorClass i).ncard≤n → c x=i → j≠i → k≠i → j≠k → (∃ b,g b=x) →
 (∀ b,g b=x ∨ c (g b)=j ∨ c (g b)=k) → Function.Injective g →
 (∀ b t,A (g b) (g t) ↔ b+1=t ∨ t+1=b) →
 (∀ y,(Finset.univ.filter fun b => A y (g b)).card≤2) →
 (∃ y,(Finset.univ.filter fun b => A y (g b)).card<2) → (∑ b,d (g b))<2*n →
 2*(d (g a)+d (g (a+1)))<n → n^2<50*E R →
 R.ncard+d (g a)+d (g (a+1))=n →
 2*((R\S).ncard+max (d (g a)) (d (g (a+1))))<n →
 n^2*R.ncard^2<50*h^2*E R →
 S.ncard<h →
 n^2*(R.ncard-S.ncard)<50*((R.ncard-h)*E S+(h-S.ncard)*E R) → False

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

private lemma mixed_cut {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (n : ℕ) (R S : Set V) (hSR : S ⊆ R) (hind : G.IsIndepSet (R \ S))
    (hr : n/2 ≤ R.ncard) (hs : S.ncard < n/2)
    (hd : ∀ w : V → ℚ, (∀ y, w y ∈ Set.Icc 0 1) → (↑(n/2) : ℚ) ≤ ∑ y, w y →
      (n : ℚ)^2 < 25*∑ y, ∑ z, if G.Adj y z then w y*w z else 0) :
    n^2*(R.ncard-S.ncard) <
      50*((R.ncard-n/2)*(G.induce S).edgeSet.ncard+(n/2-S.ncard)*(G.induce R).edgeSet.ncard) := by
  classical
  let r : ℚ := R.ncard
  let s : ℚ := S.ncard
  let h : ℚ := ↑(n/2 : ℕ)
  have hrs : S.ncard ≤ R.ncard := (hs.le.trans hr)
  have hsr : s < r := by
    dsimp [s, r]
    exact_mod_cast hs.trans_le hr
  have hsh : s ≤ h := by
    dsimp [s, h]
    exact_mod_cast hs.le
  have hhr : h ≤ r := by
    dsimp [h, r]
    exact_mod_cast hr
  have hp : 0 < r-s := sub_pos.mpr hsr
  let b := (h-s)/(r-s)
  have hb : b ∈ Set.Icc (0 : ℚ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hsh) hp.le, (div_le_iff₀ hp).2 (by linarith)⟩
  let w (y : V) : ℚ := if y ∈ S then 1 else if y ∈ R then b else 0
  have hw (y : V) : w y ∈ Set.Icc 0 1 := by
    by_cases hy : y ∈ S <;> by_cases hz : y ∈ R <;> simp [w, hy, hz, hb]
  have hsum (y : V) : w y = (if y ∈ S then 1-b else 0) + (if y ∈ R then b else 0) := by
    by_cases hy : y ∈ S
    · simp [w, hy, hSR hy]
    · simp [w, hy]
  have hratio : b*(r-s) = h-s := div_mul_cancel₀ _ hp.ne'
  have hm : (∑ y, w y) = h := by
    simp_rw [hsum, Finset.sum_add_distrib, sum_indicator]
    change s*(1-b)+r*b=h
    linear_combination hratio
  have he (y z : V) (hyz : G.Adj y z) :
      w y*w z = (if y∈S ∧ z∈S then 1-b else 0) + (if y∈R ∧ z∈R then b else 0) := by
    by_cases hy : y∈S
    · have hyR := hSR hy
      by_cases hz : z∈S
      · simp [w, hy, hz, hyR, hSR hz]
      · simp [w, hy, hz, hyR]
    · by_cases hz : z∈S
      · simp [w, hy, hz, hSR hz]
      · by_cases hyR : y∈R <;> by_cases hzR : z∈R
        · exact (hind ⟨hyR, hy⟩ ⟨hzR, hz⟩ hyz.ne hyz).elim
        all_goals simp [w, hy, hz, hyR, hzR]
  have he' (y z : V) :
      (if G.Adj y z then w y*w z else 0) =
        (if G.Adj y z then if y∈S ∧ z∈S then 1-b else 0 else 0) +
        (if G.Adj y z then if y∈R ∧ z∈R then b else 0 else 0) := by
    by_cases hyz : G.Adj y z
    · simp [hyz, he y z hyz]
    · simp [hyz]
  have hd' := hd w hw hm.ge
  simp_rw [he', Finset.sum_add_distrib, sum_edges] at hd'
  have hmul := mul_lt_mul_of_pos_right hd' hp
  let eS : ℚ := (G.induce S).edgeSet.ncard
  let eR : ℚ := (G.induce R).edgeSet.ncard
  have hbound : (n : ℚ)^2*(r-s) < 50*((r-h)*eS+(h-s)*eR) := by
    calc
      _ < _ := hmul
      _ = _ := by linear_combination 50 * (eR-eS) * hratio
  have hcast (a b : ℕ) (hab : b ≤ a) : (↑(a-b) : ℚ) = (a : ℚ)-b := Nat.cast_sub hab
  exact (Nat.cast_lt (α := ℚ)).mp (by
    push_cast [hcast _ _ hrs, hcast _ _ hr, hcast _ _ hs.le]
    exact hbound)

set_option maxHeartbeats 600000 in
theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  classical
  intro h1 h2 V _ G _ u v s t c i j k x g
  dsimp only
  intro hTF hn helo hehi h3 hm ha h5 hpair hq hc hcomp hlo hcap
    huv huvle hmass hdu hmax hR hR1 hcuts _ _ hlightR htri hcycle
    hmin hsat hsmall hset hw hx hj hk hjk hroot hsupp hinj hadj hB hdef hsum hlight
  obtain ⟨a, ha', hE⟩ := hlight
  let n := Fintype.card V
  let N := G.neighborSet
  let R := Set.univ \ (N (g a) ∪ N (g (a+1)))
  let S := R \ N (g (a+3))
  have hSR : S ⊆ R := Set.sdiff_subset
  have hD : R \ S ⊆ N (g (a+3)) := by
    intro y hy
    exact Classical.byContradiction fun h => hy.2 ⟨hy.1, h⟩
  have hdis : Disjoint (N (g a)) (N (g (a+1))) := by
    rw [Set.disjoint_left]
    intro y hy hy'
    exact hTF {g a,g (a+1),y} (SimpleGraph.is3Clique_triple_iff.mpr
      ⟨(hadj a (a+1)).2 (Or.inl rfl), hy, hy'⟩)
  have hcard : R.ncard+(N (g a)).ncard+(N (g (a+1))).ncard=n := by
    have hh := Set.ncard_sdiff_add_ncard_of_subset
      (Set.subset_univ (N (g a) ∪ N (g (a+1))))
    rw [Set.ncard_union_eq hdis,
      Set.ncard_univ, Nat.card_eq_fintype_card] at hh
    change R.ncard+((N (g a)).ncard+(N (g (a+1))).ncard)=n at hh
    omega
  have hnR : n/2 ≤ R.ncard := by
    change 2*((N (g a)).ncard+(N (g (a+1))).ncard)<n at ha'
    omega
  have hgap : ∀ b : Fin 5, ¬(b+1=b+3 ∨ (b+3)+1=b) ∧
    ¬((b+1)+1=b+3 ∨ (b+3)+1=b+1) := by decide
  have hC (p : V) (hp : p=g a ∨ p=g (a+1)) :
      2*((R\S).ncard+(N p).ncard)<n := by
    have hna : ¬G.Adj p (g (a+3)) := by
      rcases hp with rfl | rfl
      · exact fun h => (hgap a).1 ((hadj a (a+3)).1 h)
      · exact fun h => (hgap a).2 ((hadj (a+1) (a+3)).1 h)
    have hdis' : Disjoint (R\S) (N p) := by
      rw [Set.disjoint_left]
      intro y hy hy'
      apply hy.1.2
      exact hp.elim (fun h => Or.inl (h ▸ hy')) (fun h => Or.inr (h ▸ hy'))
    have hsub : (R\S) ∪ N p ⊆ N p ∪ N (g (a+3)) :=
      Set.union_subset (fun _ hy => Or.inr (hD hy)) Set.subset_union_left
    have hc' := Set.ncard_le_ncard hsub
    rw [Set.ncard_union_eq hdis'] at hc'
    have hbound : 2*(N p ∪ N (g (a+3))).ncard<n := hpair p (g (a+3)) hna
    omega
  have hCD : 2*((R\S).ncard+max (N (g a)).ncard (N (g (a+1))).ncard)<n := by
    rcases le_total (N (g a)).ncard (N (g (a+1))).ncard with h | h
    · rw [max_eq_right h]
      exact hC _ (Or.inr rfl)
    · rw [max_eq_left h]
      exact hC _ (Or.inl rfl)
  have hUniform := uniform_cut G n R hnR hn hw
  by_cases hh : n/2 ≤ S.ncard
  · exact h1 V G u v x c i j k g a hTF hn helo hehi h3 hm ha h5 hpair hq hc hcomp hcap
      huv huvle hmass hdu hmax hR hR1 hcuts.1 hcuts.2 hlo hlightR htri hcycle hmin hsat hset
      hsmall hx hj hk hjk hroot hsupp hinj hadj hB hdef hsum ha' hE hcard hCD hUniform hh
      (uniform_cut G n S hh hn hw)
  · have hind : G.IsIndepSet (R\S) := by
      intro y hy z hz hyz hyzAdj
      exact hTF {y,z,g (a+3)} (SimpleGraph.is3Clique_triple_iff.mpr
        ⟨hyzAdj, (hD hy).symm, (hD hz).symm⟩)
    exact h2 V G u v x c i j k g a hTF hn helo hehi h3 hm ha h5 hpair hq hc hcomp hcap
      huv huvle hmass hdu hmax hR hR1 hcuts.1 hcuts.2 hlo hlightR htri hcycle hmin hsat hset
      hsmall hx hj hk hjk hroot hsupp hinj hadj hB hdef hsum ha' hE hcard hCD hUniform (lt_of_not_ge hh)
      (mixed_cut G n R S hSR hind hnR (lt_of_not_ge hh) hw)

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
