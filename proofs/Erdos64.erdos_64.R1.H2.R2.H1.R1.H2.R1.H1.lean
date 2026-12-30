import OMAReductions.R_Erdos64_erdos_64_R1_H2_R2_H1_R1_H2_R1

-- Step Erdos64.erdos_64.R1.H2.R2.H1.R1.H2.R1.H1: hypothesis H1 of reduction Erdos64.erdos_64.R1.H2.R2.H1.R1.H2.R1
-- Credit: @benfavre

open SimpleGraph Finset

private lemma card_inter_N_even {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (N : Finset V) :
    Even (∑ w ∈ N, (G.neighborFinset w ∩ N).card) := by
  let H : SimpleGraph N := G.induce (N : Set V)
  have hdeg : ∀ w : N, H.degree w = (G.neighborFinset w.1 ∩ N).card := by
    intro w
    rw [SimpleGraph.degree, ← Finset.card_image_of_injective _ Subtype.val_injective]
    congr 1
    ext x
    simp [H, SimpleGraph.mem_neighborFinset]
  have hsum : (∑ w : N, H.degree w) = ∑ w ∈ N, (G.neighborFinset w ∩ N).card := by
    simp_rw [hdeg]
    exact Finset.sum_coe_sort N (fun w => (G.neighborFinset w ∩ N).card)
  rw [← hsum, H.sum_degrees_eq_twice_card_edges]
  exact even_two_mul _

private lemma copy_eight {V : Type} (G : SimpleGraph V)
    (a0 a1 a2 a3 a4 a5 a6 a7 : V)
    (h01 : G.Adj a0 a1) (h12 : G.Adj a1 a2) (h23 : G.Adj a2 a3) (h34 : G.Adj a3 a4)
    (h45 : G.Adj a4 a5) (h56 : G.Adj a5 a6) (h67 : G.Adj a6 a7) (h70 : G.Adj a7 a0)
    (hnd : ([a0, a1, a2, a3, a4, a5, a6, a7] : List V).Nodup) :
    cycleGraph 8 ⊑ G := by
  let f : ℕ → V := fun n =>
    match n % 8 with
    | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3
    | 4 => a4 | 5 => a5 | 6 => a6 | _ => a7
  apply OMA.R_Erdos64_erdos_64_R1_H2_R2.copy_of_periodic G 8 (by norm_num) f
  · intro n
    simp only [f, Nat.add_mod_right]
  · intro n
    have e : (n + 1) % 8 = (n % 8 + 1) % 8 := by omega
    have hlt : n % 8 < 8 := Nat.mod_lt _ (by norm_num)
    interval_cases h : n % 8 <;> simp [f, e, h, h01, h12, h23, h34, h45, h56, h67, h70]
  · intro i j hi hj hij
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true] at hnd
    rcases hnd with ⟨⟨n01, n02, n03, n04, n05, n06, n07⟩,
      ⟨n12, n13, n14, n15, n16, n17⟩, ⟨n23, n24, n25, n26, n27⟩,
      ⟨n34, n35, n36, n37⟩, ⟨n45, n46, n47⟩, ⟨n56, n57⟩, n67⟩
    interval_cases i <;> interval_cases j <;> simp [f] at hij ⊢ <;>
      first | exact absurd hij n01 | exact absurd hij n02 | exact absurd hij n03
            | exact absurd hij n04 | exact absurd hij n05 | exact absurd hij n06
            | exact absurd hij n07 | exact absurd hij n12 | exact absurd hij n13
            | exact absurd hij n14 | exact absurd hij n15 | exact absurd hij n16
            | exact absurd hij n17 | exact absurd hij n23 | exact absurd hij n24
            | exact absurd hij n25 | exact absurd hij n26 | exact absurd hij n27
            | exact absurd hij n34 | exact absurd hij n35 | exact absurd hij n36
            | exact absurd hij n37 | exact absurd hij n45 | exact absurd hij n46
            | exact absurd hij n47 | exact absurd hij n56 | exact absurd hij n57
            | exact absurd hij n67
            | exact absurd hij.symm n01 | exact absurd hij.symm n02 | exact absurd hij.symm n03
            | exact absurd hij.symm n04 | exact absurd hij.symm n05 | exact absurd hij.symm n06
            | exact absurd hij.symm n07 | exact absurd hij.symm n12 | exact absurd hij.symm n13
            | exact absurd hij.symm n14 | exact absurd hij.symm n15 | exact absurd hij.symm n16
            | exact absurd hij.symm n17 | exact absurd hij.symm n23 | exact absurd hij.symm n24
            | exact absurd hij.symm n25 | exact absurd hij.symm n26 | exact absurd hij.symm n27
            | exact absurd hij.symm n34 | exact absurd hij.symm n35 | exact absurd hij.symm n36
            | exact absurd hij.symm n37 | exact absurd hij.symm n45 | exact absurd hij.symm n46
            | exact absurd hij.symm n47 | exact absurd hij.symm n56 | exact absurd hij.symm n57
            | exact absurd hij.symm n67

private lemma has_c8 {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj]
    (hcard : Fintype.card V ≤ 10)
    (hmin : ∀ x, 3 ≤ G.degree x)
    (v : V) (hv : 3 < G.degree v)
    (hedge : ∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3)
    (h4 : ¬ cycleGraph 4 ⊑ G) :
    cycleGraph 8 ⊑ G := by
  have no_c4 : ∀ a x b y : V, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a →
      a ≠ b → x ≠ y → False := fun a x b y h1 h2 h3 h4' hab hxy =>
    h4 (OMA.R_Erdos64_erdos_64_R1_H2_R2.copy_four G a x b y h1 h2 h3 h4' hab hxy)
  let N : Finset V := G.neighborFinset v
  let R : Finset V := Finset.univ \ insert v N
  have hvN : v ∉ N := G.notMem_neighborFinset_self v
  have hN_card : N.card = G.degree v := G.card_neighborFinset_eq_degree (v := v)
  have hR_card_add : R.card + (1 + N.card) = Fintype.card V := by
    have hsub : insert v N ⊆ Finset.univ := Finset.subset_univ _
    have hc : R.card = (Finset.univ : Finset V).card - (insert v N).card :=
      Finset.card_sdiff_of_subset hsub
    have hins : (insert v N).card = N.card + 1 := Finset.card_insert_of_notMem hvN
    have hle : (insert v N).card ≤ (Finset.univ : Finset V).card := Finset.card_le_card hsub
    simp only [Finset.card_univ] at hc hle
    omega
  have hw_deg : ∀ w ∈ N, G.degree w = 3 := by
    intro w hw
    have hadj : G.Adj v w := (G.mem_neighborFinset v w).mp hw
    rcases hedge hadj with h | h
    · omega
    · exact h
  have hN_inter_le1 : ∀ w ∈ N, (G.neighborFinset w ∩ N).card ≤ 1 := by
    intro w hw
    by_contra hgt
    push Not at hgt
    obtain ⟨w1, hw1, w2, hw2, h12⟩ := Finset.one_lt_card.mp hgt
    simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hw1 hw2
    have hv_ne_w : v ≠ w := G.ne_of_adj ((G.mem_neighborFinset v w).mp hw)
    exact no_c4 v w1 w w2
      ((G.mem_neighborFinset v w1).mp hw1.2) hw1.1.symm hw2.1
      ((G.mem_neighborFinset v w2).mp hw2.2).symm hv_ne_w h12
  have hR_disj : ∀ w1 ∈ N, ∀ w2 ∈ N, w1 ≠ w2 →
      Disjoint (G.neighborFinset w1 ∩ R) (G.neighborFinset w2 ∩ R) := by
    intro w1 hw1 w2 hw2 h12
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hx1 hx2
    have hxv : v ≠ x := by
      intro heq
      subst heq
      exact (Finset.mem_sdiff.mp hx1.2).2 (Finset.mem_insert_self _ _)
    exact no_c4 v w1 x w2
      ((G.mem_neighborFinset v w1).mp hw1) hx1.1 hx2.1.symm
      ((G.mem_neighborFinset v w2).mp hw2).symm hxv h12
  have hsplit : ∀ w ∈ N,
      (G.neighborFinset w ∩ N).card + (G.neighborFinset w ∩ R).card = 2 := by
    intro w hw
    have hv_in : v ∈ G.neighborFinset w :=
      (G.mem_neighborFinset w v).mpr ((G.mem_neighborFinset v w).mp hw).symm
    have h_eq : G.neighborFinset w =
        insert v ((G.neighborFinset w ∩ N) ∪ (G.neighborFinset w ∩ R)) := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_inter, R, Finset.mem_sdiff,
        Finset.mem_univ, true_and]
      constructor
      · intro hx
        by_cases hxv : x = v
        · left; exact hxv
        · by_cases hxN : x ∈ N
          · right; left; exact ⟨hx, hxN⟩
          · right; right; exact ⟨hx, fun h => by
              rcases h with rfl | h' <;> contradiction⟩
      · rintro (rfl | ⟨hx, _⟩ | ⟨hx, _⟩)
        · exact hv_in
        · exact hx
        · exact hx
    have hdisj_NR : Disjoint (G.neighborFinset w ∩ N) (G.neighborFinset w ∩ R) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx2).2).2
        (Finset.mem_insert_of_mem (Finset.mem_inter.mp hx1).2)
    have hv_not : v ∉ (G.neighborFinset w ∩ N) ∪ (G.neighborFinset w ∩ R) := by
      simp only [Finset.mem_union, Finset.mem_inter, R, Finset.mem_sdiff, Finset.mem_insert,
        true_or, not_true_eq_false, and_false, or_false]
      exact fun h => hvN h.2
    have hdeg3 : (G.neighborFinset w).card = 3 := by
      rw [G.card_neighborFinset_eq_degree]; exact hw_deg w hw
    rw [h_eq, Finset.card_insert_of_notMem hv_not, Finset.card_union_of_disjoint hdisj_NR] at hdeg3
    omega
  have hsum_R_le : (∑ w ∈ N, (G.neighborFinset w ∩ R).card) ≤ R.card := by
    rw [← Finset.card_biUnion (fun w1 hw1 w2 hw2 h12 => hR_disj w1 hw1 w2 hw2 h12)]
    apply Finset.card_le_card
    intro x hx
    rw [Finset.mem_biUnion] at hx
    rcases hx with ⟨w, _, hxw⟩
    exact (Finset.mem_inter.mp hxw).2
  have hR_ge1 : ∀ w ∈ N, 1 ≤ (G.neighborFinset w ∩ R).card := by
    intro w hw
    have h1 := hN_inter_le1 w hw
    have h2 := hsplit w hw
    omega
  have hN_le_sumR : N.card ≤ ∑ w ∈ N, (G.neighborFinset w ∩ R).card := by
    calc N.card = ∑ _w ∈ N, 1 := by simp
      _ ≤ ∑ w ∈ N, (G.neighborFinset w ∩ R).card := Finset.sum_le_sum hR_ge1
  have hN4 : N.card = 4 := by omega
  have hR_le5 : R.card ≤ 5 := by omega
  have hsum_add :
      (∑ w ∈ N, (G.neighborFinset w ∩ N).card) + (∑ w ∈ N, (G.neighborFinset w ∩ R).card) = 8 := by
    rw [← Finset.sum_add_distrib]
    calc ∑ w ∈ N, ((G.neighborFinset w ∩ N).card + (G.neighborFinset w ∩ R).card)
        = ∑ _w ∈ N, 2 := Finset.sum_congr rfl (fun w hw => hsplit w hw)
      _ = 8 := by simp [hN4]
  have hsum_N_le4 : (∑ w ∈ N, (G.neighborFinset w ∩ N).card) ≤ 4 := by
    calc ∑ w ∈ N, (G.neighborFinset w ∩ N).card ≤ ∑ _w ∈ N, 1 := Finset.sum_le_sum hN_inter_le1
      _ = 4 := by simp [hN4]
  have hsum_N_even := card_inter_N_even G N
  have hsum_N_eq4 : (∑ w ∈ N, (G.neighborFinset w ∩ N).card) = 4 := by
    rcases hsum_N_even with ⟨m, hm⟩
    omega
  have hN_inter_eq1 : ∀ w ∈ N, (G.neighborFinset w ∩ N).card = 1 := by
    intro w hw
    by_contra hne
    have hlt : (G.neighborFinset w ∩ N).card < 1 := lt_of_le_of_ne (hN_inter_le1 w hw) hne
    have hlt_sum : (∑ u ∈ N, (G.neighborFinset u ∩ N).card) < ∑ _u ∈ N, 1 :=
      Finset.sum_lt_sum hN_inter_le1 ⟨w, hw, hlt⟩
    simp [hN4] at hlt_sum
    omega
  have hR_inter_eq1 : ∀ w ∈ N, (G.neighborFinset w ∩ R).card = 1 := by
    intro w hw
    have h1 := hN_inter_eq1 w hw
    have h2 := hsplit w hw
    omega
  -- Extract the two pairs w0~w1 and w2~w3 in N
  have hN_ne : N.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨w0, hw0⟩ := hN_ne
  obtain ⟨w1, hw1_eq⟩ := Finset.card_eq_one.mp (hN_inter_eq1 w0 hw0)
  have hw1_mem : w1 ∈ G.neighborFinset w0 ∩ N := by rw [hw1_eq]; exact Finset.mem_singleton_self _
  have hw01 : G.Adj w0 w1 := (G.mem_neighborFinset w0 w1).mp (Finset.mem_inter.mp hw1_mem).1
  have hw1 : w1 ∈ N := (Finset.mem_inter.mp hw1_mem).2
  have hw0_ne_w1 : w0 ≠ w1 := G.ne_of_adj hw01
  have hN_rem_pos : 0 < (N \ {w0, w1}).card := by
    have hsub : ({w0, w1} : Finset V) ⊆ N := by
      intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hw0
      · rw [Finset.mem_singleton.mp hx']; exact hw1
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_pair hw0_ne_w1, hN4]
    omega
  obtain ⟨w2, hw2_rem⟩ := Finset.card_pos.mp hN_rem_pos
  have hw2 : w2 ∈ N := (Finset.mem_sdiff.mp hw2_rem).1
  have hw2_ne_01 : w2 ≠ w0 ∧ w2 ≠ w1 := by
    have h := (Finset.mem_sdiff.mp hw2_rem).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
    exact h
  obtain ⟨w3, hw3_eq⟩ := Finset.card_eq_one.mp (hN_inter_eq1 w2 hw2)
  have hw3_mem : w3 ∈ G.neighborFinset w2 ∩ N := by rw [hw3_eq]; exact Finset.mem_singleton_self _
  have hw23 : G.Adj w2 w3 := (G.mem_neighborFinset w2 w3).mp (Finset.mem_inter.mp hw3_mem).1
  have hw3 : w3 ∈ N := (Finset.mem_inter.mp hw3_mem).2
  have hw2_ne_w3 : w2 ≠ w3 := G.ne_of_adj hw23
  have hw3_ne_w0 : w3 ≠ w0 := by
    intro heq; subst heq
    have : w2 ∈ G.neighborFinset w3 ∩ N := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hw23.symm, hw2⟩
    rw [hw1_eq, Finset.mem_singleton] at this
    exact hw2_ne_01.2 this
  have hw3_ne_w1 : w3 ≠ w1 := by
    intro heq; subst heq
    have h1_eq : G.neighborFinset w3 ∩ N = {w0} := by
      obtain ⟨z, hz⟩ := Finset.card_eq_one.mp (hN_inter_eq1 w3 hw1)
      have h0in : w0 ∈ G.neighborFinset w3 ∩ N :=
        Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hw01.symm, hw0⟩
      rw [hz, Finset.mem_singleton] at h0in
      rw [hz, h0in]
    have h2in : w2 ∈ G.neighborFinset w3 ∩ N :=
      Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hw23.symm, hw2⟩
    rw [h1_eq, Finset.mem_singleton] at h2in
    exact hw2_ne_01.1 h2in
  have hN_eq : N = {w0, w1, w2, w3} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    · rw [hN4]
      rw [Finset.card_insert_of_notMem (by simp [hw0_ne_w1, hw2_ne_01.1.symm, hw3_ne_w0.symm])]
      rw [Finset.card_insert_of_notMem (by simp [hw2_ne_01.2.symm, hw3_ne_w1.symm])]
      rw [Finset.card_pair hw2_ne_w3]
  -- Extract unique neighbor x_i in R for each w_i
  obtain ⟨x0, hx0_eq⟩ := Finset.card_eq_one.mp (hR_inter_eq1 w0 hw0)
  obtain ⟨x1, hx1_eq⟩ := Finset.card_eq_one.mp (hR_inter_eq1 w1 hw1)
  obtain ⟨x2, hx2_eq⟩ := Finset.card_eq_one.mp (hR_inter_eq1 w2 hw2)
  obtain ⟨x3, hx3_eq⟩ := Finset.card_eq_one.mp (hR_inter_eq1 w3 hw3)
  have hx0_mem : x0 ∈ G.neighborFinset w0 ∩ R := by rw [hx0_eq]; exact Finset.mem_singleton_self _
  have hx1_mem : x1 ∈ G.neighborFinset w1 ∩ R := by rw [hx1_eq]; exact Finset.mem_singleton_self _
  have hx2_mem : x2 ∈ G.neighborFinset w2 ∩ R := by rw [hx2_eq]; exact Finset.mem_singleton_self _
  have hx3_mem : x3 ∈ G.neighborFinset w3 ∩ R := by rw [hx3_eq]; exact Finset.mem_singleton_self _
  have hwx0 : G.Adj w0 x0 := (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hx0_mem).1
  have hwx1 : G.Adj w1 x1 := (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hx1_mem).1
  have hwx2 : G.Adj w2 x2 := (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hx2_mem).1
  have hwx3 : G.Adj w3 x3 := (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hx3_mem).1
  have hx0R : x0 ∈ R := (Finset.mem_inter.mp hx0_mem).2
  have hx1R : x1 ∈ R := (Finset.mem_inter.mp hx1_mem).2
  have hx2R : x2 ∈ R := (Finset.mem_inter.mp hx2_mem).2
  have hx3R : x3 ∈ R := (Finset.mem_inter.mp hx3_mem).2
  have hx01 : x0 ≠ x1 := fun h => by
    rw [h] at hx0_mem
    exact Finset.disjoint_left.mp (hR_disj w0 hw0 w1 hw1 hw0_ne_w1) hx0_mem hx1_mem
  have hx02 : x0 ≠ x2 := fun h => by
    rw [h] at hx0_mem
    exact Finset.disjoint_left.mp (hR_disj w0 hw0 w2 hw2 hw2_ne_01.1.symm) hx0_mem hx2_mem
  have hx03 : x0 ≠ x3 := fun h => by
    rw [h] at hx0_mem
    exact Finset.disjoint_left.mp (hR_disj w0 hw0 w3 hw3 hw3_ne_w0.symm) hx0_mem hx3_mem
  have hx12 : x1 ≠ x2 := fun h => by
    rw [h] at hx1_mem
    exact Finset.disjoint_left.mp (hR_disj w1 hw1 w2 hw2 hw2_ne_01.2.symm) hx1_mem hx2_mem
  have hx13 : x1 ≠ x3 := fun h => by
    rw [h] at hx1_mem
    exact Finset.disjoint_left.mp (hR_disj w1 hw1 w3 hw3 hw3_ne_w1.symm) hx1_mem hx3_mem
  have hx23 : x2 ≠ x3 := fun h => by
    rw [h] at hx2_mem
    exact Finset.disjoint_left.mp (hR_disj w2 hw2 w3 hw3 hw2_ne_w3) hx2_mem hx3_mem
  -- Non-adjacencies x0 ≁ x1, x2 ≁ x3
  have hna01 : ¬ G.Adj x0 x1 := fun h =>
    no_c4 x0 w0 w1 x1 hwx0.symm hw01 hwx1 h.symm (by
      intro heq; rw [heq] at hx0R
      exact (Finset.mem_sdiff.mp hx0R).2 (Finset.mem_insert_of_mem hw1))
      (by
      intro heq; rw [← heq] at hx1R
      exact (Finset.mem_sdiff.mp hx1R).2 (Finset.mem_insert_of_mem hw0))
  have hna23 : ¬ G.Adj x2 x3 := fun h =>
    no_c4 x2 w2 w3 x3 hwx2.symm hw23 hwx3 h.symm (by
      intro heq; rw [heq] at hx2R
      exact (Finset.mem_sdiff.mp hx2R).2 (Finset.mem_insert_of_mem hw3))
      (by
      intro heq; rw [← heq] at hx3R
      exact (Finset.mem_sdiff.mp hx3R).2 (Finset.mem_insert_of_mem hw2))
  -- Neighbors of any z ∈ R outside R are at most its unique w_i
  have hR_not_v : ∀ z ∈ R, ¬ G.Adj z v := fun z hz hadj =>
    (Finset.mem_sdiff.mp hz).2 (Finset.mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hadj.symm))
  have hR_adj_w0 : ∀ z ∈ R, G.Adj z w0 → z = x0 := fun z hz hadj => by
    have : z ∈ G.neighborFinset w0 ∩ R := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hadj.symm, hz⟩
    rw [hx0_eq, Finset.mem_singleton] at this; exact this
  have hR_adj_w1 : ∀ z ∈ R, G.Adj z w1 → z = x1 := fun z hz hadj => by
    have : z ∈ G.neighborFinset w1 ∩ R := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hadj.symm, hz⟩
    rw [hx1_eq, Finset.mem_singleton] at this; exact this
  have hR_adj_w2 : ∀ z ∈ R, G.Adj z w2 → z = x2 := fun z hz hadj => by
    have : z ∈ G.neighborFinset w2 ∩ R := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hadj.symm, hz⟩
    rw [hx2_eq, Finset.mem_singleton] at this; exact this
  have hR_adj_w3 : ∀ z ∈ R, G.Adj z w3 → z = x3 := fun z hz hadj => by
    have : z ∈ G.neighborFinset w3 ∩ R := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hadj.symm, hz⟩
    rw [hx3_eq, Finset.mem_singleton] at this; exact this
  -- Subset of R
  let X : Finset V := {x0, x1, x2, x3}
  have hX_sub : X ⊆ R := by
    intro z hz
    simp only [X, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> assumption
  have hX_card : X.card = 4 := by
    simp only [X]
    rw [Finset.card_insert_of_notMem (by simp [hx01, hx02, hx03])]
    rw [Finset.card_insert_of_notMem (by simp [hx12, hx13])]
    rw [Finset.card_pair hx23]
  -- Helper: if z ∈ V is not v and not in N, then z ∈ R
  have mem_R_of_not : ∀ z : V, z ≠ v → z ∉ N → z ∈ R := fun z hzv hzN =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, fun h => by
      rcases Finset.mem_insert.mp h with rfl | h' <;> contradiction⟩
  -- Rule out R.card = 4
  have hR_ne4 : R.card ≠ 4 := by
    intro hR4
    have hRX : R = X := (Finset.eq_of_subset_of_card_le hX_sub (by omega)).symm
    have hsub0 : G.neighborFinset x0 ⊆ {w0, x2, x3} := by
      intro z hz
      have hadj : G.Adj x0 z := (G.mem_neighborFinset _ _).mp hz
      by_cases hzv : z = v
      · subst hzv; exact absurd hadj (hR_not_v x0 hx0R)
      · by_cases hzN : z ∈ N
        · rw [hN_eq] at hzN
          simp only [Finset.mem_insert, Finset.mem_singleton] at hzN
          rcases hzN with rfl | rfl | rfl | rfl
          · simp
          · exact absurd (hR_adj_w1 x0 hx0R hadj) hx01
          · exact absurd (hR_adj_w2 x0 hx0R hadj) hx02
          · exact absurd (hR_adj_w3 x0 hx0R hadj) hx03
        · have hzR : z ∈ X := hRX ▸ mem_R_of_not z hzv hzN
          simp only [X, Finset.mem_insert, Finset.mem_singleton] at hzR
          rcases hzR with rfl | rfl | rfl | rfl
          · exact absurd hadj (G.loopless.irrefl _)
          · exact absurd hadj hna01
          · simp
          · simp
    have hsub1 : G.neighborFinset x1 ⊆ {w1, x2, x3} := by
      intro z hz
      have hadj : G.Adj x1 z := (G.mem_neighborFinset _ _).mp hz
      by_cases hzv : z = v
      · subst hzv; exact absurd hadj (hR_not_v x1 hx1R)
      · by_cases hzN : z ∈ N
        · rw [hN_eq] at hzN
          simp only [Finset.mem_insert, Finset.mem_singleton] at hzN
          rcases hzN with rfl | rfl | rfl | rfl
          · exact absurd (hR_adj_w0 x1 hx1R hadj) hx01.symm
          · simp
          · exact absurd (hR_adj_w2 x1 hx1R hadj) hx12
          · exact absurd (hR_adj_w3 x1 hx1R hadj) hx13
        · have hzR : z ∈ X := hRX ▸ mem_R_of_not z hzv hzN
          simp only [X, Finset.mem_insert, Finset.mem_singleton] at hzR
          rcases hzR with rfl | rfl | rfl | rfl
          · exact absurd hadj.symm hna01
          · exact absurd hadj (G.loopless.irrefl _)
          · simp
          · simp
    have hc0 : ({w0, x2, x3} : Finset V).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_le_two))
    have hc1 : ({w1, x2, x3} : Finset V).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_le_two))
    have heq0 : G.neighborFinset x0 = {w0, x2, x3} :=
      Finset.eq_of_subset_of_card_le hsub0 (by rw [G.card_neighborFinset_eq_degree]; have := hmin x0; omega)
    have heq1 : G.neighborFinset x1 = {w1, x2, x3} :=
      Finset.eq_of_subset_of_card_le hsub1 (by rw [G.card_neighborFinset_eq_degree]; have := hmin x1; omega)
    have h02 : G.Adj x0 x2 := (G.mem_neighborFinset _ _).mp (by rw [heq0]; simp)
    have h03 : G.Adj x0 x3 := (G.mem_neighborFinset _ _).mp (by rw [heq0]; simp)
    have h12 : G.Adj x1 x2 := (G.mem_neighborFinset _ _).mp (by rw [heq1]; simp)
    have h13 : G.Adj x1 x3 := (G.mem_neighborFinset _ _).mp (by rw [heq1]; simp)
    exact no_c4 x0 x2 x1 x3 h02 h12.symm h13 h03.symm hx01 hx23
  -- So R.card = 5, extract y ∈ R \ X
  have hR5 : R.card = 5 := by
    have := Finset.card_le_card hX_sub
    omega
  have hRX_card : (R \ X).card = 1 := by
    rw [Finset.card_sdiff_of_subset hX_sub, hR5, hX_card]
  obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp hRX_card
  have hy_mem : y ∈ R \ X := by rw [hy_eq]; exact Finset.mem_singleton_self _
  have hyR : y ∈ R := (Finset.mem_sdiff.mp hy_mem).1
  have hy_notX : y ∉ X := (Finset.mem_sdiff.mp hy_mem).2
  have hy0 : y ≠ x0 := fun h => hy_notX (by simp [X, h])
  have hy1 : y ≠ x1 := fun h => hy_notX (by simp [X, h])
  have hy2 : y ≠ x2 := fun h => hy_notX (by simp [X, h])
  have hy3 : y ≠ x3 := fun h => hy_notX (by simp [X, h])
  have hR_eq : R = {x0, x1, x2, x3, y} := by
    ext z
    constructor
    · intro hz
      by_cases hzX : z ∈ X
      · simp only [X, Finset.mem_insert, Finset.mem_singleton] at hzX
        rcases hzX with rfl | rfl | rfl | rfl <;> simp
      · have : z ∈ R \ X := Finset.mem_sdiff.mpr ⟨hz, hzX⟩
        rw [hy_eq, Finset.mem_singleton] at this
        simp [this]
    · intro hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl <;> assumption
  -- All neighbors of y lie in X
  have hy_sub : G.neighborFinset y ⊆ X := by
    intro z hz
    have hadj : G.Adj y z := (G.mem_neighborFinset _ _).mp hz
    by_cases hzv : z = v
    · subst hzv; exact absurd hadj (hR_not_v y hyR)
    · by_cases hzN : z ∈ N
      · rw [hN_eq] at hzN
        simp only [Finset.mem_insert, Finset.mem_singleton] at hzN
        rcases hzN with rfl | rfl | rfl | rfl
        · exact absurd (hR_adj_w0 y hyR hadj) hy0
        · exact absurd (hR_adj_w1 y hyR hadj) hy1
        · exact absurd (hR_adj_w2 y hyR hadj) hy2
        · exact absurd (hR_adj_w3 y hyR hadj) hy3
      · have hzR : z ∈ R := mem_R_of_not z hzv hzN
        rw [hR_eq] at hzR
        simp only [Finset.mem_insert, Finset.mem_singleton] at hzR
        rcases hzR with rfl | rfl | rfl | rfl | rfl
        · simp [X]
        · simp [X]
        · simp [X]
        · simp [X]
        · exact absurd hadj (G.loopless.irrefl _)
  -- Show y is adjacent to both x2 and x3!
  have hy_adj_x2 : G.Adj y x2 := by
    by_contra hna
    have hsub_y : G.neighborFinset y ⊆ {x0, x1, x3} := by
      intro z hz
      have hzX := hy_sub hz
      simp only [X, Finset.mem_insert, Finset.mem_singleton] at hzX
      rcases hzX with rfl | rfl | rfl | rfl
      · simp
      · simp
      · exact absurd ((G.mem_neighborFinset _ _).mp hz) hna
      · simp
    have hcy : ({x0, x1, x3} : Finset V).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)
    have heq_y : G.neighborFinset y = {x0, x1, x3} :=
      Finset.eq_of_subset_of_card_le hsub_y (by rw [G.card_neighborFinset_eq_degree]; have := hmin y; omega)
    have hyx0 : G.Adj y x0 := (G.mem_neighborFinset _ _).mp (by rw [heq_y]; simp)
    have hyx1 : G.Adj y x1 := (G.mem_neighborFinset _ _).mp (by rw [heq_y]; simp)
    have hsub2 : G.neighborFinset x2 ⊆ {w2, x0, x1} := by
      intro z hz
      have hadj : G.Adj x2 z := (G.mem_neighborFinset _ _).mp hz
      by_cases hzv : z = v
      · subst hzv; exact absurd hadj (hR_not_v x2 hx2R)
      · by_cases hzN : z ∈ N
        · rw [hN_eq] at hzN
          simp only [Finset.mem_insert, Finset.mem_singleton] at hzN
          rcases hzN with rfl | rfl | rfl | rfl
          · exact absurd (hR_adj_w0 x2 hx2R hadj) hx02.symm
          · exact absurd (hR_adj_w1 x2 hx2R hadj) hx12.symm
          · simp
          · exact absurd (hR_adj_w3 x2 hx2R hadj) hx23
        · have hzR : z ∈ R := mem_R_of_not z hzv hzN
          rw [hR_eq] at hzR
          simp only [Finset.mem_insert, Finset.mem_singleton] at hzR
          rcases hzR with rfl | rfl | rfl | rfl | rfl
          · simp
          · simp
          · exact absurd hadj (G.loopless.irrefl _)
          · exact absurd hadj hna23
          · exact absurd hadj.symm hna
    have hc2 : ({w2, x0, x1} : Finset V).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)
    have heq2 : G.neighborFinset x2 = {w2, x0, x1} :=
      Finset.eq_of_subset_of_card_le hsub2 (by rw [G.card_neighborFinset_eq_degree]; have := hmin x2; omega)
    have h20 : G.Adj x2 x0 := (G.mem_neighborFinset _ _).mp (by rw [heq2]; simp)
    have h21 : G.Adj x2 x1 := (G.mem_neighborFinset _ _).mp (by rw [heq2]; simp)
    exact no_c4 x0 y x1 x2 hyx0.symm hyx1 h21.symm h20 hx01 hy2
  have hy_adj_x3 : G.Adj y x3 := by
    by_contra hna
    have hsub_y : G.neighborFinset y ⊆ {x0, x1, x2} := by
      intro z hz
      have hzX := hy_sub hz
      simp only [X, Finset.mem_insert, Finset.mem_singleton] at hzX
      rcases hzX with rfl | rfl | rfl | rfl
      · simp
      · simp
      · simp
      · exact absurd ((G.mem_neighborFinset _ _).mp hz) hna
    have hcy : ({x0, x1, x2} : Finset V).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)
    have heq_y : G.neighborFinset y = {x0, x1, x2} :=
      Finset.eq_of_subset_of_card_le hsub_y (by rw [G.card_neighborFinset_eq_degree]; have := hmin y; omega)
    have hyx0 : G.Adj y x0 := (G.mem_neighborFinset _ _).mp (by rw [heq_y]; simp)
    have hyx1 : G.Adj y x1 := (G.mem_neighborFinset _ _).mp (by rw [heq_y]; simp)
    have hsub3 : G.neighborFinset x3 ⊆ {w3, x0, x1} := by
      intro z hz
      have hadj : G.Adj x3 z := (G.mem_neighborFinset _ _).mp hz
      by_cases hzv : z = v
      · subst hzv; exact absurd hadj (hR_not_v x3 hx3R)
      · by_cases hzN : z ∈ N
        · rw [hN_eq] at hzN
          simp only [Finset.mem_insert, Finset.mem_singleton] at hzN
          rcases hzN with rfl | rfl | rfl | rfl
          · exact absurd (hR_adj_w0 x3 hx3R hadj) hx03.symm
          · exact absurd (hR_adj_w1 x3 hx3R hadj) hx13.symm
          · exact absurd (hR_adj_w2 x3 hx3R hadj) hx23.symm
          · simp
        · have hzR : z ∈ R := mem_R_of_not z hzv hzN
          rw [hR_eq] at hzR
          simp only [Finset.mem_insert, Finset.mem_singleton] at hzR
          rcases hzR with rfl | rfl | rfl | rfl | rfl
          · simp
          · simp
          · exact absurd hadj.symm hna23
          · exact absurd hadj (G.loopless.irrefl _)
          · exact absurd hadj.symm hna
    have hc3 : ({w3, x0, x1} : Finset V).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)
    have heq3 : G.neighborFinset x3 = {w3, x0, x1} :=
      Finset.eq_of_subset_of_card_le hsub3 (by rw [G.card_neighborFinset_eq_degree]; have := hmin x3; omega)
    have h30 : G.Adj x3 x0 := (G.mem_neighborFinset _ _).mp (by rw [heq3]; simp)
    have h31 : G.Adj x3 x1 := (G.mem_neighborFinset _ _).mp (by rw [heq3]; simp)
    exact no_c4 x0 y x1 x3 hyx0.symm hyx1 h31.symm h30 hx01 hy3
  -- Show x0 is adjacent to x2 or x3
  have hx0_adj_23 : G.Adj x0 x2 ∨ G.Adj x0 x3 := by
    by_contra hna
    push Not at hna
    have hsub0 : G.neighborFinset x0 ⊆ {w0, y} := by
      intro z hz
      have hadj : G.Adj x0 z := (G.mem_neighborFinset _ _).mp hz
      by_cases hzv : z = v
      · subst hzv; exact absurd hadj (hR_not_v x0 hx0R)
      · by_cases hzN : z ∈ N
        · rw [hN_eq] at hzN
          simp only [Finset.mem_insert, Finset.mem_singleton] at hzN
          rcases hzN with rfl | rfl | rfl | rfl
          · simp
          · exact absurd (hR_adj_w1 x0 hx0R hadj) hx01
          · exact absurd (hR_adj_w2 x0 hx0R hadj) hx02
          · exact absurd (hR_adj_w3 x0 hx0R hadj) hx03
        · have hzR : z ∈ R := mem_R_of_not z hzv hzN
          rw [hR_eq] at hzR
          simp only [Finset.mem_insert, Finset.mem_singleton] at hzR
          rcases hzR with rfl | rfl | rfl | rfl | rfl
          · exact absurd hadj (G.loopless.irrefl _)
          · exact absurd hadj hna01
          · exact absurd hadj hna.1
          · exact absurd hadj hna.2
          · simp
    have hle : G.degree x0 ≤ 2 := by
      rw [← G.card_neighborFinset_eq_degree]
      exact (Finset.card_le_card hsub0).trans Finset.card_le_two
    have := hmin x0
    omega
  -- Distinctness helpers between {v}, N, R
  have hv_ne_N : ∀ w ∈ N, v ≠ w := fun w hw => G.ne_of_adj ((G.mem_neighborFinset v w).mp hw)
  have hv_ne_R : ∀ z ∈ R, v ≠ z := fun z hz heq =>
    (Finset.mem_sdiff.mp hz).2 (heq ▸ Finset.mem_insert_self v N)
  have hN_ne_R : ∀ w ∈ N, ∀ z ∈ R, w ≠ z := fun w hw z hz heq =>
    (Finset.mem_sdiff.mp hz).2 (heq ▸ Finset.mem_insert_of_mem hw)
  have hvw0 : G.Adj v w0 := (G.mem_neighborFinset v w0).mp hw0
  have hvw2 : G.Adj v w2 := (G.mem_neighborFinset v w2).mp hw2
  have hvw3 : G.Adj v w3 := (G.mem_neighborFinset v w3).mp hw3
  rcases hx0_adj_23 with h02 | h03
  · -- 8-cycle: v - w0 - x0 - x2 - y - x3 - w3 - w2 - v
    apply copy_eight G v w0 x0 x2 y x3 w3 w2
      hvw0 hwx0 h02 hy_adj_x2.symm hy_adj_x3 hwx3.symm hw23.symm hvw2.symm
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    refine ⟨⟨hv_ne_N w0 hw0, hv_ne_R x0 hx0R, hv_ne_R x2 hx2R, hv_ne_R y hyR,
             hv_ne_R x3 hx3R, hv_ne_N w3 hw3, hv_ne_N w2 hw2⟩,
      ⟨hN_ne_R w0 hw0 x0 hx0R, hN_ne_R w0 hw0 x2 hx2R, hN_ne_R w0 hw0 y hyR,
       hN_ne_R w0 hw0 x3 hx3R, hw3_ne_w0.symm, hw2_ne_01.1.symm⟩,
      ⟨hx02, hy0.symm, hx03, (hN_ne_R w3 hw3 x0 hx0R).symm, (hN_ne_R w2 hw2 x0 hx0R).symm⟩,
      ⟨hy2.symm, hx23, (hN_ne_R w3 hw3 x2 hx2R).symm, (hN_ne_R w2 hw2 x2 hx2R).symm⟩,
      ⟨hy3, (hN_ne_R w3 hw3 y hyR).symm, (hN_ne_R w2 hw2 y hyR).symm⟩,
      ⟨(hN_ne_R w3 hw3 x3 hx3R).symm, (hN_ne_R w2 hw2 x3 hx3R).symm⟩,
      hw2_ne_w3.symm⟩
  · -- 8-cycle: v - w0 - x0 - x3 - y - x2 - w2 - w3 - v
    apply copy_eight G v w0 x0 x3 y x2 w2 w3
      hvw0 hwx0 h03 hy_adj_x3.symm hy_adj_x2 hwx2.symm hw23 hvw3.symm
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    refine ⟨⟨hv_ne_N w0 hw0, hv_ne_R x0 hx0R, hv_ne_R x3 hx3R, hv_ne_R y hyR,
             hv_ne_R x2 hx2R, hv_ne_N w2 hw2, hv_ne_N w3 hw3⟩,
      ⟨hN_ne_R w0 hw0 x0 hx0R, hN_ne_R w0 hw0 x3 hx3R, hN_ne_R w0 hw0 y hyR,
       hN_ne_R w0 hw0 x2 hx2R, hw2_ne_01.1.symm, hw3_ne_w0.symm⟩,
      ⟨hx03, hy0.symm, hx02, (hN_ne_R w2 hw2 x0 hx0R).symm, (hN_ne_R w3 hw3 x0 hx0R).symm⟩,
      ⟨hy3.symm, hx23.symm, (hN_ne_R w2 hw2 x3 hx3R).symm, (hN_ne_R w3 hw3 x3 hx3R).symm⟩,
      ⟨hy2, (hN_ne_R w2 hw2 y hyR).symm, (hN_ne_R w3 hw3 y hyR).symm⟩,
      ⟨(hN_ne_R w2 hw2 x2 hx2R).symm, (hN_ne_R w3 hw3 x2 hx2R).symm⟩,
      hw2_ne_w3⟩

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R1_H2_R2_H1_R1_H2_R1.H1 := by
  intro V _ G _ hcard hmin hv hedge _ h4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  classical
  rcases hv with ⟨v, hv⟩
  exact ⟨3, by norm_num, has_c8 G hcard hmin v hv hedge h4⟩
