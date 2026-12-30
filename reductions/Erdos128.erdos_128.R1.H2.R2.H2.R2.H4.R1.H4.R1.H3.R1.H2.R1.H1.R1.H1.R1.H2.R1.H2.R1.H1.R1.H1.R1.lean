import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1

/-!
In the branch where the largest color class and the residual neighborhood
reach half the graph, fill from the color-one neighbors first. If they
suffice, use their weighted cut alone. Otherwise use all of them and add
the required fraction of the remaining neighbors.
-/

open scoped BigOperators Classical
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

namespace OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1

private lemma ordered_count {V : Type} [Fintype V] (G : SimpleGraph V) (S : Set V) :
    (∑ x : V, ∑ y : V, if x ∈ S ∧ (y ∈ S ∧ G.Adj x y) then (1 : ℚ) else 0) =
      2 * ((G.induce S).edgeSet.ncard : ℚ) := by
  classical
  let F := S.toFinset
  have hF : (F : Set V) = S := Set.coe_toFinset S
  rw [← hF]
  have hrow (x : V) : (∑ y : V, if x ∈ F ∧ (y ∈ F ∧ G.Adj x y) then (1 : ℚ) else 0) =
      if x ∈ F then ((F.filter (G.Adj x)).card : ℚ) else 0 := by
    by_cases hx : x ∈ F
    · simp only [hx, true_and, if_true]
      rw [← Finset.sum_filter]
      have hf : Finset.univ.filter (fun y => y ∈ F ∧ G.Adj x y) = F.filter (G.Adj x) := by
        ext y
        simp
      rw [hf]
      simp
    · simp [hx]
  simp_rw [Finset.mem_coe, hrow]
  rw [← Finset.sum_filter]
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
  exact_mod_cast (two_mul_induce_edgeSet_ncard G F).symm

private lemma extend_half {V : Type} [Fintype V] (G : SimpleGraph V) (S T : Set V)
    (hd : Disjoint S T) (hT : G.IsIndepSet T)
    (hS : S.ncard ≤ Fintype.card V / 2)
    (hST : Fintype.card V / 2 ≤ S.ncard + T.ncard)
    (hpos : 0 < T.ncard)
    (hwcut : let n := Fintype.card V
      ∀ w : V → ℚ, (∀ x, 0 ≤ w x ∧ w x ≤ 1) →
      (↑(n/2) : ℚ) ≤ ∑ x, w x →
      (n : ℚ)^2 < 25*(∑ x, ∑ y, if G.Adj x y then w x*w y else 0)) :
    let n := Fintype.card V
    let k := n / 2
    let E U := (G.induce U).edgeSet.ncard
    n^2*T.ncard < 50*((S.ncard+T.ncard-k)*E S + (k-S.ncard)*E (S∪T)) := by
  classical
  dsimp only
  let n := Fintype.card V
  let k := n / 2
  let a := S.ncard
  let b := T.ncard
  let E U := (G.induce U).edgeSet.ncard
  let t : ℚ := ((k-a : ℕ) : ℚ)/b
  have hb : (0 : ℚ) < b := by exact_mod_cast hpos
  have ht₀ : 0 ≤ t := div_nonneg (Nat.cast_nonneg _) hb.le
  have ht₁ : t ≤ 1 := (div_le_one hb).mpr (by exact_mod_cast (show k-a ≤ b by omega))
  have htb : t * (b : ℚ) = ((k-a : ℕ) : ℚ) := div_mul_cancel₀ _ hb.ne'
  let w (x : V) : ℚ := if x ∈ S then 1 else if x ∈ T then t else 0
  have hbox (x : V) : 0 ≤ w x ∧ w x ≤ 1 := by
    dsimp [w]
    split_ifs <;> constructor <;> linarith
  have hmass : (k : ℚ) ≤ ∑ x, w x := by
    have hsplit (x : V) : w x = (if x ∈ S then 1 else 0) + (if x ∈ T then t else 0) := by
      by_cases hx : x ∈ S
      · have hxt := (Set.disjoint_left.mp hd hx : x ∉ T)
        simp [w, hx, hxt]
      · simp [w, hx]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
    simp only [← Set.toFinset_ofPred, Set.ofPred_mem_eq, Finset.sum_const,
      nsmul_eq_mul, mul_one]
    rw [← Set.ncard_eq_toFinset_card' S, ← Set.ncard_eq_toFinset_card' T]
    change (k : ℚ) ≤ a + b*t
    rw [mul_comm (b : ℚ), htb]
    exact_mod_cast (show k ≤ a+(k-a) by omega)
  have hterm (x y : V) :
      (if G.Adj x y then w x*w y else 0) =
        (1-t)*(if x ∈ S ∧ (y ∈ S ∧ G.Adj x y) then 1 else 0) +
        t*(if x ∈ S∪T ∧ (y ∈ S∪T ∧ G.Adj x y) then 1 else 0) := by
    by_cases hxy : G.Adj x y
    · have hnot : ¬ (x ∈ T ∧ y ∈ T) := fun h => hT h.1 h.2 hxy.ne hxy
      by_cases hxs : x ∈ S <;> by_cases hys : y ∈ S <;>
        by_cases hxt : x ∈ T <;> by_cases hyt : y ∈ T <;>
        simp_all [w]
    · simp [hxy]
  have hcost : (n : ℚ)^2 < 25*(∑ x, ∑ y, if G.Adj x y then w x*w y else 0) :=
    hwcut w hbox hmass
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum] at hcost
  rw [ordered_count G S] at hcost
  have hUnion := ordered_count G (S ∪ T)
  simp only [Set.mem_union] at hUnion hcost
  rw [hUnion] at hcost
  have hdiff : (1-t)*(b : ℚ) = ((a+b-k : ℕ) : ℚ) := by
    have hcalc : (a+b-k : ℕ) + (k-a) = b := by omega
    have hcast : ((a+b-k : ℕ) : ℚ) + ((k-a : ℕ) : ℚ) = b := by exact_mod_cast hcalc
    linarith
  have hh := mul_lt_mul_of_pos_right hcost hb
  have heq : 25*((1-t)*(2*(E S : ℚ)) + t*(2*(E (S∪T) : ℚ)))*(b : ℚ) =
      50*(((a+b-k : ℕ) : ℚ)*E S + ((k-a : ℕ) : ℚ)*E (S∪T)) := by
    rw [← hdiff, ← htb]
    ring
  change (n : ℚ)^2*b < 25*((1-t)*(2*(E S : ℚ)) + t*(2*(E (S∪T) : ℚ)))*(b : ℚ) at hh
  rw [heq] at hh
  exact_mod_cast hh

def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (c : V → Fin 3) (u v x : V),
    let n := Fintype.card V
    let k := n/2
    let N := G.neighborSet
    let d := fun x ↦ (N x).ncard
    let E := fun S ↦ (G.induce S).edgeSet.ncard
    let e := G.edgeSet.ncard
    let C := fun i ↦ {x | c x = i}
    let a := fun i ↦ (C i).ncard
    let R := Set.univ \ (N u ∪ N v)
    G.CliqueFree 3 → 12 ≤ n → n^2 < 8*e → 500*e < 79*n^2 →
    11240*(∑ x, d x^2)+931*n^3 < 14163*n*e →
    (∀ I, G.IsIndepSet I → 5*I.ncard < 2*n) →
    (∀ x y, G.Adj x y → c x ≠ c y) →
    a 2 ≤ a 1 → a 1 ≤ a 0 → n < 5*a 2 →
    c u = 0 → c v = 1 →
    (¬∃ f : V → Fin 5, ∀ x y, G.Adj x y → f x+1 = f y ∨ f y+1 = f x) →
    (∀ x y, ¬G.Adj x y → 2*(N x ∪ N y).ncard < n) →
    10*n*e < 6*(∑ x, d x^2)+n^3 →
    3*n*(∑ x, d x^2)+8*e^2 < 2*n^2*e+6*(∑ x, d x^3) →
    (∀ x, 4*E (Set.univ \ N x) < (n-1-d x)*(n-2*d x)) →
    (∀ x y, G.Adj x y → 500*(d x+d y) < 361*n) →
    G.Adj u v → d u ≤ d v → 3*n < 5*(d u+d v) → 26*n < 125*d u →
    (∀ x y, G.Adj x y → d x+d y ≤ d u+d v) →
    (∃ x y, G.Adj x y ∧ 2*(d x+d y) < n) →
    (∃ x y z, ¬G.Adj x y ∧ ¬G.Adj x z ∧ ¬G.Adj y z ∧
      n ≤ 2*(N x ∪ N y ∪ N z).ncard) →
    (16 ≤ n → ∃ x y z t, x ≠ z ∧ y ≠ t ∧
      G.Adj x y ∧ G.Adj y z ∧ G.Adj z t ∧ G.Adj t x) →
    (∀ x y, ¬G.Adj x y → let U := N x ∪ N y
      2*(n-U.ncard)^2 < 25*E (Set.univ \ U)) →
    (∀ x ∈ R, d x+d u+d v ≤ 2*((n-1)/2)) →
    (∀ x ∈ ({u,v} : Set V), n^2*d x < 50*(n/2-a (c x))*E (C (c x) ∪ N x)) →
    G.IsIndepSet R →
    (∀ z ∈ ({u,v} : Set V), ∀ T ⊆ R,
      5*((N z \ ⋃ x ∈ T, N x) ∪ T).ncard < 2*n) →
    x ∈ R → N x ⊆ N u → 2*(d v+d x) < n →
    2*(n-d v-d x)^2 < 25*E ((N u \ N x) ∪ R) →
    n < 5*({y ∈ R | ¬Disjoint (N y) (N u) ∧ ¬Disjoint (N y) (N v)}).ncard →
    c x = 0 →
    (∀ S, k ≤ S.ncard → n^2 < 50*E S) →
    k ≤ a 0+d x → n^2*d x < 50*(k-a 0)*E (C 0∪N x) →
    let T := N x ∩ C 1
    k ≤ a 0+T.ncard → n^2*T.ncard < 50*(k-a 0)*E (C 0∪T) → False

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (c : V → Fin 3) (u v x : V),
    let n := Fintype.card V
    let k := n/2
    let N := G.neighborSet
    let d := fun x ↦ (N x).ncard
    let E := fun S ↦ (G.induce S).edgeSet.ncard
    let e := G.edgeSet.ncard
    let C := fun i ↦ {x | c x = i}
    let a := fun i ↦ (C i).ncard
    let R := Set.univ \ (N u ∪ N v)
    G.CliqueFree 3 → 12 ≤ n → n^2 < 8*e → 500*e < 79*n^2 →
    11240*(∑ x, d x^2)+931*n^3 < 14163*n*e →
    (∀ I, G.IsIndepSet I → 5*I.ncard < 2*n) →
    (∀ x y, G.Adj x y → c x ≠ c y) →
    a 2 ≤ a 1 → a 1 ≤ a 0 → n < 5*a 2 →
    c u = 0 → c v = 1 →
    (¬∃ f : V → Fin 5, ∀ x y, G.Adj x y → f x+1 = f y ∨ f y+1 = f x) →
    (∀ x y, ¬G.Adj x y → 2*(N x ∪ N y).ncard < n) →
    10*n*e < 6*(∑ x, d x^2)+n^3 →
    3*n*(∑ x, d x^2)+8*e^2 < 2*n^2*e+6*(∑ x, d x^3) →
    (∀ x, 4*E (Set.univ \ N x) < (n-1-d x)*(n-2*d x)) →
    (∀ x y, G.Adj x y → 500*(d x+d y) < 361*n) →
    G.Adj u v → d u ≤ d v → 3*n < 5*(d u+d v) → 26*n < 125*d u →
    (∀ x y, G.Adj x y → d x+d y ≤ d u+d v) →
    (∃ x y, G.Adj x y ∧ 2*(d x+d y) < n) →
    (∃ x y z, ¬G.Adj x y ∧ ¬G.Adj x z ∧ ¬G.Adj y z ∧
      n ≤ 2*(N x ∪ N y ∪ N z).ncard) →
    (16 ≤ n → ∃ x y z t, x ≠ z ∧ y ≠ t ∧
      G.Adj x y ∧ G.Adj y z ∧ G.Adj z t ∧ G.Adj t x) →
    (∀ x y, ¬G.Adj x y → let U := N x ∪ N y
      2*(n-U.ncard)^2 < 25*E (Set.univ \ U)) →
    (∀ x ∈ R, d x+d u+d v ≤ 2*((n-1)/2)) →
    (∀ x ∈ ({u,v} : Set V), n^2*d x < 50*(n/2-a (c x))*E (C (c x) ∪ N x)) →
    G.IsIndepSet R →
    (∀ z ∈ ({u,v} : Set V), ∀ T ⊆ R,
      5*((N z \ ⋃ x ∈ T, N x) ∪ T).ncard < 2*n) →
    x ∈ R → N x ⊆ N u → 2*(d v+d x) < n →
    2*(n-d v-d x)^2 < 25*E ((N u \ N x) ∪ R) →
    n < 5*({y ∈ R | ¬Disjoint (N y) (N u) ∧ ¬Disjoint (N y) (N v)}).ncard →
    c x = 0 →
    (∀ S, k ≤ S.ncard → n^2 < 50*E S) →
    k ≤ a 0+d x → n^2*d x < 50*(k-a 0)*E (C 0∪N x) →
    let T := N x ∩ C 1
    a 0+T.ncard < k →
    n^2*(d x-T.ncard) < 50*((a 0+d x-k)*E (C 0∪T)+(k-a 0-T.ncard)*E (C 0∪N x)) → False

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  classical
  intro h1 h2 V _ G c u v x n k N d E e C a R hTF hn hlo hhi hm hind hc h21 h10
    h0 h2min hu hv hcycle hpair hm2 hm3 hcompl hmin hsum huv hord hlarge hdu
    hmax hlight htriple hC4 hrem hdeg hb hR hexpand hx hsub hsmall hcut hmass hcx
    hdense hk hbound
  have hwcut (w : V → ℚ) (hw : ∀ y, 0 ≤ w y ∧ w y ≤ 1)
      (hmass : (k : ℚ) ≤ ∑ y, w y) :
      (n : ℚ)^2 < 25*(∑ y, ∑ z, if G.Adj y z then w y*w z else 0) := by
    by_contra! hcost
    obtain ⟨S, hS, hE⟩ := fractional_sparse_half G w hw hmass hcost
    have hkS : k ≤ S.ncard := by
      change Fintype.card V / 2 ≤ S.ncard
      omega
    exact (not_lt_of_ge hE) (hdense S hkS)
  let T := N x ∩ C 1
  let U := N x \ T
  have hT : T ⊆ N x := Set.inter_subset_left
  have hU : U ⊆ N x := Set.sdiff_subset
  have hN : G.IsIndepSet (N x) := by
    intro y hy z hz _ hyz
    exact not_adj_of_cliqueFree_three hTF (show G.Adj x y from hy).symm
      (show G.Adj x z from hz) hyz
  have hdisj : Disjoint (C 0) (N x) := Set.disjoint_left.mpr fun y hC hy =>
    hc x y hy (hcx.trans hC.symm)
  have h0k : a 0 < k := by
    change a 0 < n/2
    omega
  have hzero : E (C 0) = 0 := by
    have hG : G.induce (C 0) = ⊥ := by
      ext y z
      simp only [SimpleGraph.induce_adj, SimpleGraph.bot_adj, iff_false]
      exact fun h => hc y z h (y.property.trans z.property.symm)
    change (G.induce (C 0)).edgeSet.ncard = 0
    simp [hG]
  by_cases h : k ≤ a 0+T.ncard
  · have hbT : 0 < T.ncard := by omega
    have hnew := extend_half G (C 0) T (hdisj.mono_right hT) (hN.mono hT) h0k.le h hbT hwcut
    change n^2*T.ncard < 50*((a 0+T.ncard-k)*E (C 0)+(k-a 0)*E (C 0∪T)) at hnew
    rw [hzero, mul_zero, zero_add] at hnew
    exact h1 V G c u v x hTF hn hlo hhi hm hind hc h21 h10 h2min hu hv hcycle
      hpair hm2 hm3 hcompl hsum huv hord hlarge hdu hmax hlight htriple hC4
      hrem hdeg hb hR hexpand hx hsub hsmall hcut hmass hcx hdense hk hbound h
      (by simpa only [Nat.mul_assoc] using hnew)
  · have ht : T.ncard ≤ d x := Set.ncard_le_ncard hT
    have hcardU : U.ncard = d x-T.ncard := Set.ncard_sdiff hT
    have hcardS : (C 0∪T).ncard = a 0+T.ncard :=
      Set.ncard_union_eq (hdisj.mono_right hT)
    have hunion : (C 0∪T)∪U = C 0∪N x := by
      rw [Set.union_assoc]
      congr 1
      exact Set.union_sdiff_cancel hT
    have hd : Disjoint (C 0∪T) U := Set.disjoint_left.mpr fun y hy hyU =>
      hy.elim (fun hyC => Set.disjoint_left.mp hdisj hyC hyU.1) hyU.2
    have hnew := extend_half G (C 0∪T) U hd (hN.mono hU)
      (by rw [hcardS]; omega) (by rw [hcardS, hcardU]; omega)
      (by rw [hcardU]; omega) hwcut
    change n^2*U.ncard <
      50*(((C 0∪T).ncard+U.ncard-k)*E (C 0∪T)+(k-(C 0∪T).ncard)*E ((C 0∪T)∪U)) at hnew
    rw [hunion, hcardS, hcardU, show a 0+T.ncard+(d x-T.ncard)-k = a 0+d x-k by omega,
      show k-(a 0+T.ncard) = k-a 0-T.ncard by omega] at hnew
    exact h2 V G c u v x hTF hn hlo hhi hm hind hc h21 h10 h2min hu hv hcycle
      hpair hm2 hm3 hcompl hsum huv hord hlarge hdu hmax hlight htriple hC4
      hrem hdeg hb hR hexpand hx hsub hsmall hcut hmass hcx hdense hk hbound
      (lt_of_not_ge h) hnew

end OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
