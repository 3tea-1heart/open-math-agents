import OMAReductions.R_Erdos64_erdos_64_R1_H2_R3_H1_R1_H2_R1

-- Step Erdos64.erdos_64.R1.H2.R3.H1.R1.H2.R1.H1
-- Credit: @PythonProgrammer77

open SimpleGraph

namespace OMA.P_Erdos64_H1

private lemma has_neighbors_in_other_layers
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : ∀ v, G.degree v = 3)
    (hno4 : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    (hno3 : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    {v0 a a' a'' b b' p1 p2 q1 q2 : V}
    (hv_a : G.Adj v0 a) (hv_a' : G.Adj v0 a') (hv_a'' : G.Adj v0 a'')
    (ha_b : G.Adj a b) (ha_b' : G.Adj a b')
    (ha'_p1 : G.Adj a' p1) (ha'_p2 : G.Adj a' p2)
    (ha''_q1 : G.Adj a'' q1) (ha''_q2 : G.Adj a'' q2)
    (h_ne_aa' : a ≠ a') (h_ne_aa'' : a ≠ a'')
    (h_ne_bv0 : b ≠ v0) (h_ne_ba' : b ≠ a') (h_ne_ba'' : b ≠ a'')
    (h_ne_p1p2 : p1 ≠ p2) (h_ne_q1q2 : q1 ≠ q2)
    (hcov : ∀ w : V, w ∈ ({v0, a, a', a'', b, b', p1, p2, q1, q2} : Finset V)) :
    (G.Adj b p1 ∨ G.Adj b p2) ∧ (G.Adj b q1 ∨ G.Adj b q2) := by
  have ha_mem : a ∈ G.neighborFinset b := (G.mem_neighborFinset b a).mpr ha_b.symm
  have hcard : ((G.neighborFinset b).erase a).card = 2 := by
    rw [Finset.card_erase_of_mem ha_mem, card_neighborFinset_eq_degree, hreg b]
  obtain ⟨u, w, huw, heq⟩ := Finset.card_eq_two.mp hcard
  have hsub : ∀ z ∈ (G.neighborFinset b).erase a, z = p1 ∨ z = p2 ∨ z = q1 ∨ z = q2 := by
    intro z hz
    have hza : z ≠ a := (Finset.mem_erase.mp hz).1
    have hbz : G.Adj b z := (G.mem_neighborFinset b z).mp (Finset.mem_erase.mp hz).2
    have hmem := hcov z
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h | h | h | h | h | h | h | h
    · rw [h] at hbz; exact False.elim (hno3 v0 a b hv_a ha_b hbz)
    · exact False.elim (hza h)
    · rw [h] at hbz
      rcases hno4 v0 a b a' hv_a ha_b hbz hv_a'.symm with h' | h'
      · exact False.elim (h_ne_bv0 h'.symm)
      · exact False.elim (h_ne_aa' h')
    · rw [h] at hbz
      rcases hno4 v0 a b a'' hv_a ha_b hbz hv_a''.symm with h' | h'
      · exact False.elim (h_ne_bv0 h'.symm)
      · exact False.elim (h_ne_aa'' h')
    · rw [h] at hbz; exact False.elim (G.ne_of_adj hbz rfl)
    · rw [h] at hbz; exact False.elim (hno3 a b b' ha_b hbz ha_b'.symm)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  have hu_mem : u ∈ (G.neighborFinset b).erase a := by rw [heq]; simp
  have hw_mem : w ∈ (G.neighborFinset b).erase a := by rw [heq]; simp
  have hbu : G.Adj b u := (G.mem_neighborFinset b u).mp (Finset.mem_erase.mp hu_mem).2
  have hbw : G.Adj b w := (G.mem_neighborFinset b w).mp (Finset.mem_erase.mp hw_mem).2
  have hnot_both_p : ¬ (G.Adj b p1 ∧ G.Adj b p2) := by
    rintro ⟨h1, h2⟩
    rcases hno4 a' p1 b p2 ha'_p1 h1.symm h2 ha'_p2.symm with h | h
    · exact h_ne_ba' h.symm
    · exact h_ne_p1p2 h
  have hnot_both_q : ¬ (G.Adj b q1 ∧ G.Adj b q2) := by
    rintro ⟨h1, h2⟩
    rcases hno4 a'' q1 b q2 ha''_q1 h1.symm h2 ha''_q2.symm with h | h
    · exact h_ne_ba'' h.symm
    · exact h_ne_q1q2 h
  rcases hsub u hu_mem with hu | hu | hu | hu <;>
    rcases hsub w hw_mem with hw | hw | hw | hw
  · exact False.elim (huw (hu.trans hw.symm))
  · rw [hu] at hbu; rw [hw] at hbw; exact False.elim (hnot_both_p ⟨hbu, hbw⟩)
  · rw [hu] at hbu; rw [hw] at hbw; exact ⟨Or.inl hbu, Or.inl hbw⟩
  · rw [hu] at hbu; rw [hw] at hbw; exact ⟨Or.inl hbu, Or.inr hbw⟩
  · rw [hu] at hbu; rw [hw] at hbw; exact False.elim (hnot_both_p ⟨hbw, hbu⟩)
  · exact False.elim (huw (hu.trans hw.symm))
  · rw [hu] at hbu; rw [hw] at hbw; exact ⟨Or.inr hbu, Or.inl hbw⟩
  · rw [hu] at hbu; rw [hw] at hbw; exact ⟨Or.inr hbu, Or.inr hbw⟩
  · rw [hu] at hbu; rw [hw] at hbw; exact ⟨Or.inl hbw, Or.inl hbu⟩
  · rw [hu] at hbu; rw [hw] at hbw; exact ⟨Or.inr hbw, Or.inl hbu⟩
  · exact False.elim (huw (hu.trans hw.symm))
  · rw [hu] at hbu; rw [hw] at hbw; exact False.elim (hnot_both_q ⟨hbu, hbw⟩)
  · rw [hu] at hbu; rw [hw] at hbw; exact ⟨Or.inl hbw, Or.inr hbu⟩
  · rw [hu] at hbu; rw [hw] at hbw; exact ⟨Or.inr hbw, Or.inr hbu⟩
  · rw [hu] at hbu; rw [hw] at hbw; exact False.elim (hnot_both_q ⟨hbw, hbu⟩)
  · exact False.elim (huw (hu.trans hw.symm))

private lemma eight_cycle_isCycle
    {V : Type} (G : SimpleGraph V)
    {v0 v1 v2 v3 v4 v5 v6 v7 : V}
    (h01 : G.Adj v0 v1) (h12 : G.Adj v1 v2) (h23 : G.Adj v2 v3) (h34 : G.Adj v3 v4)
    (h45 : G.Adj v4 v5) (h56 : G.Adj v5 v6) (h67 : G.Adj v6 v7) (h70 : G.Adj v7 v0)
    (hnd : [v0, v1, v2, v3, v4, v5, v6, v7].Nodup) :
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  let c : G.Walk v0 v0 :=
    .cons h01 (.cons h12 (.cons h23 (.cons h34 (.cons h45 (.cons h56 (.cons h67 (.cons h70 .nil)))))))
  refine ⟨3, v0, c, by decide, ?_, rfl⟩
  rw [SimpleGraph.Walk.isCycle_def]
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true] at hnd
  rcases hnd with ⟨⟨h01n, h02n, h03n, h04n, h05n, h06n, h07n⟩,
    ⟨h12n, h13n, h14n, h15n, h16n, h17n⟩,
    ⟨h23n, h24n, h25n, h26n, h27n⟩,
    ⟨h34n, h35n, h36n, h37n⟩,
    ⟨h45n, h46n, h47n⟩,
    ⟨h56n, h57n⟩,
    h67n⟩
  refine ⟨⟨?_⟩, by simp [c], ?_⟩
  · simp only [c, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
      List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      Sym2.eq_iff, not_false_eq_true, List.nodup_nil, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact ⟨by tauto, by tauto, by tauto, by tauto, by tauto, by tauto, by tauto⟩
    · exact ⟨by tauto, by tauto, by tauto, by tauto, by tauto, by tauto⟩
    · exact ⟨by tauto, by tauto, by tauto, by tauto, by tauto⟩
    · exact ⟨by tauto, by tauto, by tauto, by tauto⟩
    · exact ⟨by tauto, by tauto, by tauto⟩
    · exact ⟨by tauto, by tauto⟩
    · tauto
  · simp only [c, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
      List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨h12n, h13n, h14n, h15n, h16n, h17n, Ne.symm h01n⟩,
      ⟨h23n, h24n, h25n, h26n, h27n, Ne.symm h02n⟩,
      ⟨h34n, h35n, h36n, h37n, Ne.symm h03n⟩,
      ⟨h45n, h46n, h47n, Ne.symm h04n⟩,
      ⟨h56n, h57n, Ne.symm h05n⟩,
      ⟨h67n, Ne.symm h06n⟩,
      Ne.symm h07n⟩

end OMA.P_Erdos64_H1

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R1_H2_R3_H1_R1_H2_R1.H1 := by
  intro V G _ _ hcard hconn hreg hno4 _hih hno3
  classical
  obtain ⟨v0⟩ := hconn.nonempty
  have hcard0 : (G.neighborFinset v0).card = 3 := by
    rw [card_neighborFinset_eq_degree, hreg v0]
  obtain ⟨a1, a2, a3, ha12, ha13, ha23, heq0⟩ := Finset.card_eq_three.mp hcard0
  have hv_a1 : G.Adj v0 a1 := (G.mem_neighborFinset v0 a1).mp (by rw [heq0]; simp)
  have hv_a2 : G.Adj v0 a2 := (G.mem_neighborFinset v0 a2).mp (by rw [heq0]; simp)
  have hv_a3 : G.Adj v0 a3 := (G.mem_neighborFinset v0 a3).mp (by rw [heq0]; simp)
  have hcard1 : ((G.neighborFinset a1).erase v0).card = 2 := by
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset a1 v0).mpr hv_a1.symm),
      card_neighborFinset_eq_degree, hreg a1]
  have hcard2 : ((G.neighborFinset a2).erase v0).card = 2 := by
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset a2 v0).mpr hv_a2.symm),
      card_neighborFinset_eq_degree, hreg a2]
  have hcard3 : ((G.neighborFinset a3).erase v0).card = 2 := by
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset a3 v0).mpr hv_a3.symm),
      card_neighborFinset_eq_degree, hreg a3]
  obtain ⟨b11, b12, hb1, heq1⟩ := Finset.card_eq_two.mp hcard1
  obtain ⟨b21, b22, hb2, heq2⟩ := Finset.card_eq_two.mp hcard2
  obtain ⟨b31, b32, hb3, heq3⟩ := Finset.card_eq_two.mp hcard3
  have get_b : ∀ {a x y : V}, ((G.neighborFinset a).erase v0) = {x, y} →
      x ≠ v0 ∧ y ≠ v0 ∧ G.Adj a x ∧ G.Adj a y := by
    intro a x y h
    have hx : x ∈ (G.neighborFinset a).erase v0 := by rw [h]; simp
    have hy : y ∈ (G.neighborFinset a).erase v0 := by rw [h]; simp
    exact ⟨(Finset.mem_erase.mp hx).1, (Finset.mem_erase.mp hy).1,
      (G.mem_neighborFinset a x).mp (Finset.mem_erase.mp hx).2,
      (G.mem_neighborFinset a y).mp (Finset.mem_erase.mp hy).2⟩
  obtain ⟨hb11_v0, hb12_v0, ha1_b11, ha1_b12⟩ := get_b heq1
  obtain ⟨hb21_v0, hb22_v0, ha2_b21, ha2_b22⟩ := get_b heq2
  obtain ⟨hb31_v0, hb32_v0, ha3_b31, ha3_b32⟩ := get_b heq3
  have ne_va : ∀ {a : V}, G.Adj v0 a → v0 ≠ a := fun h => h.ne
  have ne_ab_same : ∀ {a b : V}, G.Adj a b → a ≠ b := fun h => h.ne
  have ne_ab_diff : ∀ {a a' b : V}, G.Adj v0 a → G.Adj v0 a' → G.Adj a b → a' ≠ b := by
    intro a a' b h1 h2 h3 h
    subst h
    exact hno3 v0 a a' h1 h3 h2.symm
  have ne_bb_diff : ∀ {a a' b b' : V}, G.Adj v0 a → G.Adj v0 a' → a ≠ a' →
      G.Adj a b → G.Adj a' b' → b ≠ v0 → b ≠ b' := by
    intro a a' b b' h1 h2 haa' h3 h4 hbv0 h
    subst h
    rcases hno4 v0 a b a' h1 h3 h4.symm h2.symm with h' | h'
    · exact hbv0 h'.symm
    · exact haa' h'
  have h10_nodup : [v0, a1, a2, a3, b11, b12, b21, b22, b31, b32].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    refine ⟨⟨ne_va hv_a1, ne_va hv_a2, ne_va hv_a3, hb11_v0.symm, hb12_v0.symm,
        hb21_v0.symm, hb22_v0.symm, hb31_v0.symm, hb32_v0.symm⟩,
      ⟨ha12, ha13, ne_ab_same ha1_b11, ne_ab_same ha1_b12,
        ne_ab_diff hv_a2 hv_a1 ha2_b21, ne_ab_diff hv_a2 hv_a1 ha2_b22,
        ne_ab_diff hv_a3 hv_a1 ha3_b31, ne_ab_diff hv_a3 hv_a1 ha3_b32⟩,
      ⟨ha23, ne_ab_diff hv_a1 hv_a2 ha1_b11, ne_ab_diff hv_a1 hv_a2 ha1_b12,
        ne_ab_same ha2_b21, ne_ab_same ha2_b22,
        ne_ab_diff hv_a3 hv_a2 ha3_b31, ne_ab_diff hv_a3 hv_a2 ha3_b32⟩,
      ⟨ne_ab_diff hv_a1 hv_a3 ha1_b11, ne_ab_diff hv_a1 hv_a3 ha1_b12,
        ne_ab_diff hv_a2 hv_a3 ha2_b21, ne_ab_diff hv_a2 hv_a3 ha2_b22,
        ne_ab_same ha3_b31, ne_ab_same ha3_b32⟩,
      ⟨hb1, ne_bb_diff hv_a1 hv_a2 ha12 ha1_b11 ha2_b21 hb11_v0,
        ne_bb_diff hv_a1 hv_a2 ha12 ha1_b11 ha2_b22 hb11_v0,
        ne_bb_diff hv_a1 hv_a3 ha13 ha1_b11 ha3_b31 hb11_v0,
        ne_bb_diff hv_a1 hv_a3 ha13 ha1_b11 ha3_b32 hb11_v0⟩,
      ⟨ne_bb_diff hv_a1 hv_a2 ha12 ha1_b12 ha2_b21 hb12_v0,
        ne_bb_diff hv_a1 hv_a2 ha12 ha1_b12 ha2_b22 hb12_v0,
        ne_bb_diff hv_a1 hv_a3 ha13 ha1_b12 ha3_b31 hb12_v0,
        ne_bb_diff hv_a1 hv_a3 ha13 ha1_b12 ha3_b32 hb12_v0⟩,
      ⟨hb2, ne_bb_diff hv_a2 hv_a3 ha23 ha2_b21 ha3_b31 hb21_v0,
        ne_bb_diff hv_a2 hv_a3 ha23 ha2_b21 ha3_b32 hb21_v0⟩,
      ⟨ne_bb_diff hv_a2 hv_a3 ha23 ha2_b22 ha3_b31 hb22_v0,
        ne_bb_diff hv_a2 hv_a3 ha23 ha2_b22 ha3_b32 hb22_v0⟩,
      hb3⟩
  let L : List V := [v0, a1, a2, a3, b11, b12, b21, b22, b31, b32]
  have hU_card : L.toFinset.card = 10 := by
    rw [List.toFinset_card_of_nodup h10_nodup]
    rfl
  have hU_univ : L.toFinset = Finset.univ :=
    Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) (by omega))
  have hcov1 : ∀ w : V, w ∈ ({v0, a1, a2, a3, b11, b12, b21, b22, b31, b32} : Finset V) := by
    intro w
    have hw : w ∈ L.toFinset := by rw [hU_univ]; exact Finset.mem_univ w
    simpa [L] using List.mem_toFinset.mp hw
  have hb11_nbr := OMA.P_Erdos64_H1.has_neighbors_in_other_layers G hreg hno4 hno3
    hv_a1 hv_a2 hv_a3 ha1_b11 ha1_b12 ha2_b21 ha2_b22 ha3_b31 ha3_b32
    ha12 ha13 hb11_v0 (ne_ab_diff hv_a1 hv_a2 ha1_b11).symm (ne_ab_diff hv_a1 hv_a3 ha1_b11).symm
    hb2 hb3 hcov1
  have hex_x : ∃ x x' : V, x ≠ x' ∧ ({x, x'} : Finset V) = {b21, b22} ∧ G.Adj a2 x ∧ G.Adj a2 x' ∧ G.Adj b11 x := by
    rcases hb11_nbr.1 with h | h
    · exact ⟨b21, b22, hb2, rfl, ha2_b21, ha2_b22, h⟩
    · exact ⟨b22, b21, hb2.symm, Finset.pair_comm _ _, ha2_b22, ha2_b21, h⟩
  have hex_y : ∃ y y' : V, y ≠ y' ∧ ({y, y'} : Finset V) = {b31, b32} ∧ G.Adj a3 y ∧ G.Adj a3 y' ∧ G.Adj b11 y := by
    rcases hb11_nbr.2 with h | h
    · exact ⟨b31, b32, hb3, rfl, ha3_b31, ha3_b32, h⟩
    · exact ⟨b32, b31, hb3.symm, Finset.pair_comm _ _, ha3_b32, ha3_b31, h⟩
  obtain ⟨x, x', hxx', hpair_x, ha2_x, ha2_x', hb11_x⟩ := hex_x
  obtain ⟨y, y', hyy', hpair_y, ha3_y, ha3_y', hb11_y⟩ := hex_y
  have hx_v0 : x ≠ v0 := by
    have : x ∈ ({b21, b22} : Finset V) := by rw [← hpair_x]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl <;> assumption
  have hx'_v0 : x' ≠ v0 := by
    have : x' ∈ ({b21, b22} : Finset V) := by rw [← hpair_x]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl <;> assumption
  have hy_v0 : y ≠ v0 := by
    have : y ∈ ({b31, b32} : Finset V) := by rw [← hpair_y]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl <;> assumption
  have hy'_v0 : y' ≠ v0 := by
    have : y' ∈ ({b31, b32} : Finset V) := by rw [← hpair_y]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl <;> assumption
  have hcov_xy : ∀ w : V, w ∈ ({v0, a1, a2, a3, b11, b12, x, x', y, y'} : Finset V) := by
    intro w
    have hw := hcov1 w
    have hx_mem : ∀ z : V, z = b21 ∨ z = b22 → z = x ∨ z = x' := by
      intro z hz
      have h1 : z ∈ ({b21, b22} : Finset V) := by simpa using hz
      rw [← hpair_x] at h1
      simpa using h1
    have hy_mem : ∀ z : V, z = b31 ∨ z = b32 → z = y ∨ z = y' := by
      intro z hz
      have h1 : z ∈ ({b31, b32} : Finset V) := by simpa using hz
      rw [← hpair_y] at h1
      simpa using h1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp
    · simp
    · simp
    · simp
    · simp
    · simp
    · rcases hx_mem w (Or.inl rfl) with h | h <;> simp [h]
    · rcases hx_mem w (Or.inr rfl) with h | h <;> simp [h]
    · rcases hy_mem w (Or.inl rfl) with h | h <;> simp [h]
    · rcases hy_mem w (Or.inr rfl) with h | h <;> simp [h]
  have hcov_b12 : ∀ w : V, w ∈ ({v0, a1, a2, a3, b12, b11, x, x', y, y'} : Finset V) := by
    intro w
    have hw := hcov_xy w
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have hb12_nbr := OMA.P_Erdos64_H1.has_neighbors_in_other_layers G hreg hno4 hno3
    hv_a1 hv_a2 hv_a3 ha1_b12 ha1_b11 ha2_x ha2_x' ha3_y ha3_y'
    ha12 ha13 hb12_v0 (ne_ab_diff hv_a1 hv_a2 ha1_b12).symm (ne_ab_diff hv_a1 hv_a3 ha1_b12).symm
    hxx' hyy' hcov_b12
  have hb12_x' : G.Adj b12 x' := by
    rcases hb12_nbr.1 with h | h
    · exfalso
      rcases hno4 a1 b11 x b12 ha1_b11 hb11_x h.symm ha1_b12.symm with h' | h'
      · exact ne_ab_diff hv_a2 hv_a1 ha2_x h'
      · exact hb1 h'
    · exact h
  have hb12_y' : G.Adj b12 y' := by
    rcases hb12_nbr.2 with h | h
    · exfalso
      rcases hno4 a1 b11 y b12 ha1_b11 hb11_y h.symm ha1_b12.symm with h' | h'
      · exact ne_ab_diff hv_a3 hv_a1 ha3_y h'
      · exact hb1 h'
    · exact h
  have hcov_x : ∀ w : V, w ∈ ({v0, a2, a1, a3, x, x', b11, b12, y, y'} : Finset V) := by
    intro w
    have hw := hcov_xy w
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have hx_nbr := OMA.P_Erdos64_H1.has_neighbors_in_other_layers G hreg hno4 hno3
    hv_a2 hv_a1 hv_a3 ha2_x ha2_x' ha1_b11 ha1_b12 ha3_y ha3_y'
    ha12.symm ha23 hx_v0 (ne_ab_diff hv_a2 hv_a1 ha2_x).symm (ne_ab_diff hv_a2 hv_a3 ha2_x).symm
    hb1 hyy' hcov_x
  have hx_y' : G.Adj x y' := by
    rcases hx_nbr.2 with h | h
    · exact False.elim (hno3 b11 x y hb11_x h hb11_y.symm)
    · exact h
  have h8_nd : [v0, a1, b11, x, y', b12, x', a2].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    refine ⟨⟨ne_va hv_a1, hb11_v0.symm, hx_v0.symm, hy'_v0.symm, hb12_v0.symm, hx'_v0.symm, ne_va hv_a2⟩,
      ⟨ne_ab_same ha1_b11, ne_ab_diff hv_a2 hv_a1 ha2_x, ne_ab_diff hv_a3 hv_a1 ha3_y',
        ne_ab_same ha1_b12, ne_ab_diff hv_a2 hv_a1 ha2_x', ha12⟩,
      ⟨ne_bb_diff hv_a1 hv_a2 ha12 ha1_b11 ha2_x hb11_v0,
        ne_bb_diff hv_a1 hv_a3 ha13 ha1_b11 ha3_y' hb11_v0,
        hb1,
        ne_bb_diff hv_a1 hv_a2 ha12 ha1_b11 ha2_x' hb11_v0,
        (ne_ab_diff hv_a1 hv_a2 ha1_b11).symm⟩,
      ⟨ne_bb_diff hv_a2 hv_a3 ha23 ha2_x ha3_y' hx_v0,
        (ne_bb_diff hv_a1 hv_a2 ha12 ha1_b12 ha2_x hb12_v0).symm,
        hxx',
        (ne_ab_same ha2_x).symm⟩,
      ⟨(ne_bb_diff hv_a1 hv_a3 ha13 ha1_b12 ha3_y' hb12_v0).symm,
        (ne_bb_diff hv_a2 hv_a3 ha23 ha2_x' ha3_y' hx'_v0).symm,
        (ne_ab_diff hv_a3 hv_a2 ha3_y').symm⟩,
      ⟨ne_bb_diff hv_a1 hv_a2 ha12 ha1_b12 ha2_x' hb12_v0,
        (ne_ab_diff hv_a1 hv_a2 ha1_b12).symm⟩,
      (ne_ab_same ha2_x').symm⟩
  exact OMA.P_Erdos64_H1.eight_cycle_isCycle G
    hv_a1 ha1_b11 hb11_x hx_y' hb12_y'.symm hb12_x' ha2_x'.symm hv_a2.symm h8_nd
