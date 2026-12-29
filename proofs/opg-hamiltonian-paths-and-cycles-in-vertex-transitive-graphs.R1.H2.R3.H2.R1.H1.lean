import OMAReductions.R_opg_hamiltonian_paths_and_cycles_in_vertex_transitive_graphs_R1_H2_R3_H2_R1

-- Step opg-hamiltonian-paths-and-cycles-in-vertex-transitive-graphs.R1.H2.R3.H2.R1.H1
-- Credit: @PythonProgrammer77

open SimpleGraph

namespace OMA.P_VT_R3_H2_H1

private def IsAdjChain {V : Type} (G : SimpleGraph V) (L : List V) : Prop :=
  ∀ (i : ℕ) (h : i + 1 < L.length), G.Adj L[i] L[i + 1]

private lemma nodup_getElem_eq {α : Type*} {L : List α} (hnd : L.Nodup)
    {i j : ℕ} (hi : i < L.length) (hj : j < L.length) (h : L[i] = L[j]) : i = j := by
  have := (List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) h
  exact Fin.mk.inj this

private lemma isAdjChain_singleton {V : Type} (G : SimpleGraph V) (x : V) :
    IsAdjChain G [x] := by
  intro i hi; simp at hi

private lemma isAdjChain_cons_of_ne_nil {V : Type} (G : SimpleGraph V) {x : V} {L : List V}
    (hne : L ≠ []) (hadj : G.Adj x (L.head hne)) (hc : IsAdjChain G L) :
    IsAdjChain G (x :: L) := by
  intro i hi
  cases i with
  | zero =>
    simpa [List.head_eq_getElem_zero hne] using hadj
  | succ j =>
    exact hc j (by simpa using hi)

private lemma isAdjChain_append {V : Type} (G : SimpleGraph V) {L1 L2 : List V}
    (h1 : L1 ≠ []) (h2 : L2 ≠ []) (hc1 : IsAdjChain G L1) (hc2 : IsAdjChain G L2)
    (hadj : G.Adj (L1.getLast h1) (L2.head h2)) :
    IsAdjChain G (L1 ++ L2) := by
  intro i hi
  simp only [List.length_append] at hi
  by_cases hlt : i + 1 < L1.length
  · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
    exact hc1 i hlt
  · by_cases heq : i + 1 = L1.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
      have hL1 : L1[i]'(by omega) = L1.getLast h1 := by
        rw [List.getLast_eq_getElem]; congr 1; omega
      have hL2 : L2[i + 1 - L1.length]'(by omega) = L2.head h2 := by
        rw [List.head_eq_getElem_zero]; congr 1; omega
      rw [hL1, hL2]; exact hadj
    · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      have := hc2 (i - L1.length) (by omega)
      simpa [show i - L1.length + 1 = i + 1 - L1.length by omega] using this

private lemma isAdjChain_reverse {V : Type} (G : SimpleGraph V) {L : List V}
    (hc : IsAdjChain G L) : IsAdjChain G L.reverse := by
  intro i hi
  simp only [List.length_reverse] at hi
  rw [List.getElem_reverse, List.getElem_reverse]
  have h := hc (L.length - 1 - (i + 1)) (by omega)
  have heq : L[L.length - 1 - (i + 1) + 1]'(by omega) = L[L.length - 1 - i]'(by omega) := by
    congr 1; omega
  rw [heq] at h
  exact h.symm

private lemma walk_of_chain {V : Type} (G : SimpleGraph V) :
    ∀ (x : V) (t : List V), IsAdjChain G (x :: t) →
      ∃ (v : V) (p : G.Walk x v), p.support = x :: t
  | x, [], _ => ⟨x, .nil, rfl⟩
  | x, y :: rest, hc => by
    have hxy : G.Adj x y := hc 0 (by simp)
    have hrest : IsAdjChain G (y :: rest) := fun i hi => hc (i + 1) (by simpa using hi)
    obtain ⟨v, p, hp⟩ := walk_of_chain G y rest hrest
    exact ⟨v, .cons hxy p, by rw [SimpleGraph.Walk.support_cons, hp]⟩

private lemma edge_leaving {V : Type} (G : SimpleGraph V) (S : List V) :
    ∀ {u v : V}, G.Walk u v → u ∈ S → v ∉ S → ∃ x ∈ S, ∃ y, y ∉ S ∧ G.Adj x y
  | _, _, .nil, hu, hv => absurd hu hv
  | u, _, @SimpleGraph.Walk.cons _ _ _ v' _ h p, hu, hv => by
    by_cases hnext : v' ∈ S
    · exact edge_leaving G S p hnext hv
    · exact ⟨u, hu, v', hnext, h⟩

private lemma extend_from_cycle {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hconn : G.Connected) {C : List V}
    (hnd : C.Nodup) (hne : C ≠ []) (hc : IsAdjChain G C)
    (hclose : G.Adj (C.getLast hne) (C.head hne))
    (hlt : C.length < Fintype.card V) :
    ∃ L : List V, L.Nodup ∧ L ≠ [] ∧ IsAdjChain G L ∧ C.length < L.length := by
  have hcard : C.toFinset.card < Fintype.card V := by
    rw [List.toFinset_card_of_nodup hnd]; exact hlt
  have hne_univ : C.toFinset ≠ Finset.univ := by
    intro h; rw [h, Finset.card_univ] at hcard; exact lt_irrefl _ hcard
  obtain ⟨z, hz⟩ : ∃ z : V, z ∉ C := by
    by_contra hall
    apply hne_univ
    ext v
    simp only [List.mem_toFinset, Finset.mem_univ, iff_true]
    by_contra hnv
    exact hall ⟨v, hnv⟩
  obtain ⟨w⟩ := hconn (C.head hne) z
  obtain ⟨x, hxC, y, hyC, hxy⟩ := edge_leaving G C w (List.head_mem hne) hz
  obtain ⟨idx, hidx, hCidx⟩ := List.mem_iff_getElem.mp hxC
  let C' : List V := C.drop idx ++ C.take idx
  have hperm : C'.Perm C := List.perm_append_comm.trans (by rw [List.take_append_drop])
  have hC'_nd : C'.Nodup := hperm.nodup_iff.mpr hnd
  have hC'_len : C'.length = C.length := hperm.length_eq
  have hC'_ne : C' ≠ [] := by
    intro h; rw [h] at hC'_len; exact hne (List.eq_nil_of_length_eq_zero hC'_len.symm)
  have hC'_head : C'.head hC'_ne = x := by
    have hd_ne : C.drop idx ≠ [] := by simp [List.drop_eq_nil_iff]; omega
    rw [List.head_append_of_ne_nil hd_ne, List.head_eq_getElem_zero]
    simpa [List.getElem_drop] using hCidx
  have hC'_chain : IsAdjChain G C' := by
    by_cases h0 : idx = 0
    · subst h0; simpa [C'] using hc
    · have hd_ne : C.drop idx ≠ [] := by simp [List.drop_eq_nil_iff]; omega
      have ht_ne : C.take idx ≠ [] := by simp [List.take_eq_nil_iff]; exact ⟨h0, hne⟩
      have hcd : IsAdjChain G (C.drop idx) := by
        intro i hi; simp only [List.length_drop] at hi
        simpa [List.getElem_drop, Nat.add_assoc] using hc (idx + i) (by omega)
      have hct : IsAdjChain G (C.take idx) := by
        intro i hi; simp only [List.length_take] at hi
        simpa [List.getElem_take] using hc i (by omega)
      have hlast_d : (C.drop idx).getLast hd_ne = C.getLast hne := by
        rw [List.getLast_eq_getElem, List.getLast_eq_getElem]
        simp only [List.getElem_drop, List.length_drop]
        congr 1; omega
      have hhead_t : (C.take idx).head ht_ne = C.head hne := by
        rw [List.head_eq_getElem_zero, List.head_eq_getElem_zero, List.getElem_take]
      exact isAdjChain_append G hd_ne ht_ne hcd hct (by rw [hlast_d, hhead_t]; exact hclose)
  have hyC' : y ∉ C' := fun h => hyC (hperm.subset h)
  refine ⟨y :: C', List.nodup_cons.mpr ⟨hyC', hC'_nd⟩, List.cons_ne_nil _ _, ?_, by simp [hC'_len]⟩
  exact isAdjChain_cons_of_ne_nil G hC'_ne (by rw [hC'_head]; exact hxy.symm) hC'_chain

private lemma extend_path_regular {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) {d : ℕ} (hreg : ∀ v, G.degree v = d) (hd_ge2 : 2 ≤ d)
    (hd : d = 2 ∨ Fintype.card V - 1 ≤ 2 * d)
    {L : List V} (hnd : L.Nodup) (hne : L ≠ []) (hc : IsAdjChain G L)
    (hlt : L.length < Fintype.card V) :
    ∃ L' : List V, L'.Nodup ∧ L' ≠ [] ∧ IsAdjChain G L' ∧ L.length < L'.length := by
  by_cases hleft : ∃ x : V, x ∉ L ∧ G.Adj x (L.head hne)
  · obtain ⟨x, hxL, hxu⟩ := hleft
    exact ⟨x :: L, List.nodup_cons.mpr ⟨hxL, hnd⟩, List.cons_ne_nil _ _,
      isAdjChain_cons_of_ne_nil G hne hxu hc, by simp⟩
  by_cases hright : ∃ y : V, y ∉ L ∧ G.Adj (L.getLast hne) y
  · obtain ⟨y, hyL, hwy⟩ := hright
    refine ⟨L ++ [y], ?_, by simp, ?_, by simp⟩
    · rw [List.nodup_append]
      exact ⟨hnd, List.nodup_singleton y, fun a ha b hb => by
        simp only [List.mem_singleton] at hb; subst hb; exact fun h => hyL (h ▸ ha)⟩
    · exact isAdjChain_append G hne (List.cons_ne_nil _ _) hc (isAdjChain_singleton G y) hwy
  have hu_in : ∀ x : V, G.Adj (L.head hne) x → x ∈ L := by
    intro x hx; by_contra hnx; exact hleft ⟨x, hnx, hx.symm⟩
  have hw_in : ∀ y : V, G.Adj (L.getLast hne) y → y ∈ L := by
    intro y hy; by_contra hny; exact hright ⟨y, hny, hy⟩
  by_cases hclose : G.Adj (L.getLast hne) (L.head hne)
  · exact extend_from_cycle G hconn hnd hne hc hclose hlt
  have hsub_u : G.neighborFinset (L.head hne) ⊆ L.toFinset := by
    intro x hx; exact List.mem_toFinset.mpr (hu_in x ((G.mem_neighborFinset _ _).mp hx))
  have hlen_ge : d + 1 ≤ L.length := by
    have hnot : L.head hne ∉ G.neighborFinset (L.head hne) := by
      simp [SimpleGraph.mem_neighborFinset]
    have hss : G.neighborFinset (L.head hne) ⊂ L.toFinset := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨hsub_u, fun heq => hnot ?_⟩
      rw [heq]; exact List.mem_toFinset.mpr (List.head_mem hne)
    have hltc := Finset.card_lt_card hss
    rw [card_neighborFinset_eq_degree, hreg, List.toFinset_card_of_nodup hnd] at hltc
    omega
  rcases hd with rfl | h2d
  · -- d = 2 case
    have hL1_adj : G.Adj (L.head hne) (L[1]'(by omega)) := by
      have h0 := hc 0 (by omega)
      simpa [List.head_eq_getElem_zero] using h0
    have h1_mem : L[1]'(by omega) ∈ G.neighborFinset (L.head hne) :=
      (G.mem_neighborFinset _ _).mpr hL1_adj
    have her : ((G.neighborFinset (L.head hne)).erase (L[1]'(by omega))).card = 1 := by
      rw [Finset.card_erase_of_mem h1_mem, card_neighborFinset_eq_degree, hreg]
    obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp her
    have hx_mem : x ∈ (G.neighborFinset (L.head hne)).erase (L[1]'(by omega)) := by rw [hx_eq]; simp
    have hx_ne1 : x ≠ L[1]'(by omega) := (Finset.mem_erase.mp hx_mem).1
    have hux : G.Adj (L.head hne) x := (G.mem_neighborFinset _ _).mp (Finset.mem_erase.mp hx_mem).2
    obtain ⟨i, hi, hLi⟩ := List.mem_iff_getElem.mp (hu_in x hux)
    have hi0 : i ≠ 0 := by
      intro h; subst h; rw [← List.head_eq_getElem_zero hne] at hLi
      exact G.ne_of_adj hux hLi
    have hi1 : i ≠ 1 := by intro h; subst h; exact hx_ne1 hLi.symm
    have hi_last : i ≠ L.length - 1 := by
      intro h
      have : L[i] = L.getLast hne := by rw [List.getLast_eq_getElem]; congr 1
      rw [this] at hLi; rw [← hLi] at hux; exact hclose hux.symm
    have h2i : 2 ≤ i ∧ i + 1 < L.length := by omega
    have hprev := hc (i - 1) (by omega)
    have hadj_prev : G.Adj x (L[i - 1]'(by omega)) := by
      rw [← hLi]
      have : L[i - 1 + 1]'(by omega) = L[i] := by congr 1; omega
      rw [this] at hprev
      exact hprev.symm
    have hadj_next : G.Adj x (L[i + 1]'(by omega)) := by
      rw [← hLi]; exact hc i h2i.2
    have hadj_head : G.Adj x (L[0]'(by omega)) := by
      rw [← List.head_eq_getElem_zero hne]; exact hux.symm
    have h3 : ({L[0]'(by omega), L[i - 1]'(by omega), L[i + 1]'(by omega)} : Finset V) ⊆
        G.neighborFinset x := by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;> exact (G.mem_neighborFinset _ _).mpr (by assumption)
    have hcard3 : ({L[0]'(by omega), L[i - 1]'(by omega), L[i + 1]'(by omega)} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp only [Finset.mem_singleton]
        intro h; have := nodup_getElem_eq hnd (by omega) (by omega) h; omega
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => by have := nodup_getElem_eq hnd (by omega) (by omega) h; omega,
               fun h => by have := nodup_getElem_eq hnd (by omega) (by omega) h; omega⟩
    have hle3 := Finset.card_le_card h3
    rw [hcard3, card_neighborFinset_eq_degree, hreg x] at hle3
    omega
  · -- 2 * d >= n - 1 case: Dirac crossover
    let k := L.length - 1
    have hk_pos : 2 ≤ k := by omega
    have hk_lt : k < 2 * d := by omega
    let A : Finset (Fin k) := Finset.univ.filter fun i => G.Adj (L.head hne) (L[i.val + 1]'(by omega))
    let B : Finset (Fin k) := Finset.univ.filter fun i => G.Adj (L[i.val]'(by omega)) (L.getLast hne)
    have hA_card : A.card = d := by
      rw [← hreg (L.head hne), ← card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun (i : Fin k) _ => L[i.val + 1]'(by omega)) ?_ ?_ ?_
      · intro i hi; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact (G.mem_neighborFinset _ _).mpr hi
      · intro i1 _ i2 _ heq
        have := nodup_getElem_eq hnd (by omega) (by omega) heq
        exact Fin.ext (by omega)
      · intro x hx
        have hadj := (G.mem_neighborFinset _ _).mp hx
        obtain ⟨idx, hidx, hLidx⟩ := List.mem_iff_getElem.mp (hu_in x hadj)
        have hidx0 : idx ≠ 0 := by
          intro h; subst h; rw [← List.head_eq_getElem_zero hne] at hLidx
          exact G.ne_of_adj hadj hLidx
        refine ⟨⟨idx - 1, by omega⟩, ?_, by simpa [show idx - 1 + 1 = idx by omega] using hLidx⟩
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
        simpa [show idx - 1 + 1 = idx by omega, hLidx] using hadj
    have hB_card : B.card = d := by
      rw [← hreg (L.getLast hne), ← card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun (i : Fin k) _ => L[i.val]'(by omega)) ?_ ?_ ?_
      · intro i hi; simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact (G.mem_neighborFinset _ _).mpr hi.symm
      · intro i1 _ i2 _ heq
        have := nodup_getElem_eq hnd (by omega) (by omega) heq
        exact Fin.ext (by omega)
      · intro x hx
        have hadj := (G.mem_neighborFinset _ _).mp hx
        obtain ⟨idx, hidx, hLidx⟩ := List.mem_iff_getElem.mp (hw_in x hadj)
        have hidx_last : idx ≠ L.length - 1 := by
          intro h
          have : L[idx] = L.getLast hne := by rw [List.getLast_eq_getElem]; congr 1
          rw [this] at hLidx; exact G.ne_of_adj hadj hLidx
        refine ⟨⟨idx, by omega⟩, ?_, hLidx⟩
        simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
        simpa [hLidx] using hadj.symm
    have hinter : (A ∩ B).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      have hun := Finset.card_inter_add_card_union A B
      rw [hempty, Finset.card_empty, zero_add, hA_card, hB_card] at hun
      have hle_u : (A ∪ B).card ≤ Fintype.card (Fin k) := Finset.card_le_univ _
      rw [Fintype.card_fin] at hle_u
      omega
    obtain ⟨i, hiAB⟩ := hinter
    simp only [Finset.mem_inter, A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hiAB
    obtain ⟨h_head_next, h_i_last⟩ := hiAB
    let L1 := L.take (i.val + 1)
    let L2 := (L.drop (i.val + 1)).reverse
    let C := L1 ++ L2
    have hperm : C.Perm L := by
      have h1 : L2.Perm (L.drop (i.val + 1)) := List.reverse_perm _
      exact (List.Perm.append_left L1 h1).trans (by rw [List.take_append_drop])
    have hC_nd : C.Nodup := hperm.nodup_iff.mpr hnd
    have hC_len : C.length = L.length := hperm.length_eq
    have hL1_ne : L1 ≠ [] := by simp [L1, List.take_eq_nil_iff, hne]
    have hL2_ne : L2 ≠ [] := by simp [L2, List.drop_eq_nil_iff]; omega
    have hC_ne : C ≠ [] := List.append_ne_nil_of_left_ne_nil hL1_ne _
    have hL1_ch : IsAdjChain G L1 := by
      intro j hj; simp only [L1, List.length_take] at hj
      simpa [L1, List.getElem_take] using hc j (by omega)
    have hL2_ch : IsAdjChain G L2 := by
      apply isAdjChain_reverse
      intro j hj; simp only [List.length_drop] at hj
      simpa [List.getElem_drop, Nat.add_assoc] using hc (i.val + 1 + j) (by omega)
    have hL1_last : L1.getLast hL1_ne = L[i.val]'(by omega) := by
      rw [List.getLast_eq_getElem]
      simp only [L1, List.getElem_take, List.length_take]
      congr 1; omega
    have hL2_head : L2.head hL2_ne = L.getLast hne := by
      dsimp only [L2]
      rw [List.head_reverse]
      rw [List.getLast_eq_getElem, List.getLast_eq_getElem]
      simp only [List.getElem_drop, List.length_drop]
      congr 1; omega
    have hC_ch : IsAdjChain G C :=
      isAdjChain_append G hL1_ne hL2_ne hL1_ch hL2_ch (by rw [hL1_last, hL2_head]; exact h_i_last)
    have hC_head : C.head hC_ne = L.head hne := by
      rw [List.head_append_of_ne_nil hL1_ne, List.head_eq_getElem_zero, List.head_eq_getElem_zero]
      simp [L1, List.getElem_take]
    have hC_last : C.getLast hC_ne = L[i.val + 1]'(by omega) := by
      rw [List.getLast_append_of_ne_nil _ hL2_ne]
      dsimp only [L2]
      rw [List.getLast_reverse]
      rw [List.head_eq_getElem_zero]
      simp [List.getElem_drop]
    have hC_close : G.Adj (C.getLast hC_ne) (C.head hC_ne) := by
      rw [hC_last, hC_head]; exact h_head_next.symm
    have ⟨L', h1, h2, h3, h4⟩ := extend_from_cycle G hconn hC_nd hC_ne hC_ch hC_close (by omega)
    exact ⟨L', h1, h2, h3, by omega⟩

private lemma exists_ham_path_of_regular {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) {d : ℕ} (hreg : ∀ v, G.degree v = d) (hd_ge2 : 2 ≤ d)
    (hd : d = 2 ∨ Fintype.card V - 1 ≤ 2 * d) :
    ∃ (u v : V) (p : G.Walk u v), p.IsHamiltonian := by
  have hbuild : ∀ m : ℕ, ∀ L : List V, L.Nodup → L ≠ [] → IsAdjChain G L →
      Fintype.card V - L.length ≤ m →
      ∃ L' : List V, L'.Nodup ∧ L' ≠ [] ∧ IsAdjChain G L' ∧ L'.length = Fintype.card V := by
    intro m
    induction m with
    | zero =>
      intro L hnd hne hc hle
      have hle_card : L.length ≤ Fintype.card V := by
        rw [← List.toFinset_card_of_nodup hnd]; exact Finset.card_le_univ _
      exact ⟨L, hnd, hne, hc, by omega⟩
    | succ m ih =>
      intro L hnd hne hc hle
      have hle_card : L.length ≤ Fintype.card V := by
        rw [← List.toFinset_card_of_nodup hnd]; exact Finset.card_le_univ _
      by_cases heq : L.length = Fintype.card V
      · exact ⟨L, hnd, hne, hc, heq⟩
      · obtain ⟨L', hnd', hne', hc', hgt⟩ :=
          extend_path_regular G hconn hreg hd_ge2 hd hnd hne hc (by omega)
        exact ih L' hnd' hne' hc' (by omega)
  obtain ⟨v0⟩ := hconn.nonempty
  obtain ⟨L, hnd, hne, hc, hlen⟩ :=
    hbuild (Fintype.card V) [v0] (List.nodup_singleton v0) (List.cons_ne_nil _ _)
      (isAdjChain_singleton G v0) (by simp)
  cases L with
  | nil => exact absurd rfl hne
  | cons x t =>
    obtain ⟨v, p, hp⟩ := walk_of_chain G x t hc
    refine ⟨x, v, p, ?_⟩
    intro v
    rw [hp]
    have huniv : (x :: t).toFinset = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [List.toFinset_card_of_nodup hnd, hlen])
    have hvL : v ∈ x :: t := List.mem_toFinset.mp (by rw [huniv]; exact Finset.mem_univ v)
    exact List.count_eq_one_of_mem hnd hvL

end OMA.P_VT_R3_H2_H1

theorem OMA.solution :
    OMA.R_opg_hamiltonian_paths_and_cycles_in_vertex_transitive_graphs_R1_H2_R3_H2_R1.H1 := by
  intro V _ _ G hle hge hnp hconn hvt hodd _hnogrid
  classical
  have h9 : Fintype.card V = 9 := by
    have hcases : Fintype.card V = 3 ∨ Fintype.card V = 4 ∨ Fintype.card V = 5 ∨
        Fintype.card V = 6 ∨ Fintype.card V = 7 ∨ Fintype.card V = 8 ∨
        Fintype.card V = 9 ∨ Fintype.card V = 10 := by omega
    rcases hcases with h | h | h | h | h | h | h | h
    · exfalso; rw [h] at hnp; exact hnp (by decide)
    · exfalso; rw [h] at hodd; exact hodd ⟨2, by omega⟩
    · exfalso; rw [h] at hnp; exact hnp (by decide)
    · exfalso; rw [h] at hodd; exact hodd ⟨3, by omega⟩
    · exfalso; rw [h] at hnp; exact hnp (by decide)
    · exfalso; rw [h] at hodd; exact hodd ⟨4, by omega⟩
    · exact h
    · exfalso; rw [h] at hodd; exact hodd ⟨5, by omega⟩
  obtain ⟨v0⟩ := hconn.nonempty
  let d := G.degree v0
  have hreg : ∀ v : V, G.degree v = d := by
    intro v
    obtain ⟨f, hf⟩ := hvt v0 v
    rw [← hf, f.degree_eq v0]
  have hd_pos : 0 < d := by
    have hgt1 : 1 < Fintype.card V := by omega
    obtain ⟨v1, hv1⟩ := Fintype.exists_ne_of_one_lt_card hgt1 v0
    obtain ⟨w⟩ := hconn v0 v1
    cases w with
    | nil => exact absurd rfl hv1
    | @cons _ u _ hadj _ =>
      have : u ∈ G.neighborFinset v0 := (G.mem_neighborFinset v0 u).mpr hadj
      have hpos : 0 < (G.neighborFinset v0).card := Finset.card_pos.mpr ⟨u, this⟩
      simpa [d, card_neighborFinset_eq_degree] using hpos
  have hd_even : Even d := by
    have hsum := G.sum_degrees_eq_twice_card_edges
    have hconst : ∑ v : V, G.degree v = Fintype.card V * d := by
      simp [hreg]
    rw [hconst, h9] at hsum
    exact ⟨G.edgeFinset.card - 4 * d, by omega⟩
  have hd_ge2 : 2 ≤ d := by
    obtain ⟨k, hk⟩ := hd_even; omega
  have hd_cond : d = 2 ∨ Fintype.card V - 1 ≤ 2 * d := by
    obtain ⟨k, hk⟩ := hd_even
    rw [h9]
    omega
  exact OMA.P_VT_R3_H2_H1.exists_ham_path_of_regular G hconn hreg hd_ge2 hd_cond
