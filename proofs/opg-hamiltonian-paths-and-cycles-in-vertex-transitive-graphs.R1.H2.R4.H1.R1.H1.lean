import OMAReductions.R_opg_hamiltonian_paths_and_cycles_in_vertex_transitive_graphs_R1_H2_R4_H1_R1

-- Step opg-hamiltonian-paths-and-cycles-in-vertex-transitive-graphs.R1.H2.R4.H1.R1.H1
-- Credit: @PythonProgrammer77

open SimpleGraph

namespace OMA.P_VT_R4_H1_H1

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
  | zero => simpa [List.head_eq_getElem_zero hne] using hadj
  | succ j => exact hc j (by simpa using hi)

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

private lemma isAdjChain_take {V : Type} (G : SimpleGraph V) {L : List V}
    (hc : IsAdjChain G L) (m : ℕ) : IsAdjChain G (L.take m) := by
  intro i hi; simp only [List.length_take] at hi
  simpa [List.getElem_take] using hc i (by omega)

private lemma isAdjChain_drop {V : Type} (G : SimpleGraph V) {L : List V}
    (hc : IsAdjChain G L) (m : ℕ) : IsAdjChain G (L.drop m) := by
  intro i hi; simp only [List.length_drop] at hi
  simpa [List.getElem_drop, Nat.add_assoc] using hc (m + i) (by omega)

private lemma walk_of_chain {V : Type} (G : SimpleGraph V) :
    ∀ (x : V) (t : List V), IsAdjChain G (x :: t) →
      ∃ (v : V) (p : G.Walk x v), p.support = x :: t
  | x, [], _ => ⟨x, .nil, rfl⟩
  | x, y :: rest, hc => by
    have hxy : G.Adj x y := hc 0 (by simp)
    have hrest : IsAdjChain G (y :: rest) := fun i hi => hc (i + 1) (by simpa using hi)
    obtain ⟨v, p, hp⟩ := walk_of_chain G y rest hrest
    exact ⟨v, .cons hxy p, by rw [SimpleGraph.Walk.support_cons, hp]⟩

private lemma ham_of_list {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {L : List V} (hnd : L.Nodup) (hne : L ≠ []) (hc : IsAdjChain G L)
    (hlen : L.length = Fintype.card V) :
    ∃ (a b : V) (p : G.Walk a b), p.IsHamiltonian := by
  cases L with
  | nil => exact absurd rfl hne
  | cons x t =>
    obtain ⟨v, p, hp⟩ := walk_of_chain G x t hc
    refine ⟨x, v, p, ?_⟩
    intro w
    rw [hp]
    have huniv : (x :: t).toFinset = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [List.toFinset_card_of_nodup hnd, hlen])
    have hw : w ∈ x :: t := List.mem_toFinset.mp (by rw [huniv]; exact Finset.mem_univ w)
    exact List.count_eq_one_of_mem hnd hw

private lemma edge_leaving {V : Type} (G : SimpleGraph V) (S : List V) :
    ∀ {u v : V}, G.Walk u v → u ∈ S → v ∉ S → ∃ x ∈ S, ∃ y, y ∉ S ∧ G.Adj x y
  | _, _, .nil, hu, hv => absurd hu hv
  | u, _, @SimpleGraph.Walk.cons _ _ _ v' _ h p, hu, hv => by
    by_cases hnext : v' ∈ S
    · exact edge_leaving G S p hnext hv
    · exact ⟨u, hu, v', hnext, h⟩

private lemma not_closed_component {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hconn : G.Connected) {S : Finset V} (hne : S.Nonempty) (hlt : S.card < Fintype.card V)
    (hcl : ∀ x ∈ S, ∀ y, G.Adj x y → y ∈ S) : False := by
  have hne_univ : S ≠ Finset.univ := by
    intro h; rw [h, Finset.card_univ] at hlt; exact lt_irrefl _ hlt
  obtain ⟨z, hz⟩ : ∃ z : V, z ∉ S := by
    by_contra hall
    apply hne_univ
    ext v
    simp only [Finset.mem_univ, iff_true]
    by_contra hnv
    exact hall ⟨v, hnv⟩
  obtain ⟨a, ha⟩ := hne
  obtain ⟨w⟩ := hconn a z
  obtain ⟨x, hx, y, hy, hxy⟩ := edge_leaving G S.toList w (Finset.mem_toList.mpr ha)
    (fun h => hz (Finset.mem_toList.mp h))
  exact hy (Finset.mem_toList.mpr (hcl x (Finset.mem_toList.mp hx) y hxy))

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
      have hlast_d : (C.drop idx).getLast hd_ne = C.getLast hne := by
        rw [List.getLast_eq_getElem, List.getLast_eq_getElem]
        simp only [List.getElem_drop, List.length_drop]
        congr 1; omega
      have hhead_t : (C.take idx).head ht_ne = C.head hne := by
        rw [List.head_eq_getElem_zero, List.head_eq_getElem_zero, List.getElem_take]
      exact isAdjChain_append G hd_ne ht_ne (isAdjChain_drop G hc idx) (isAdjChain_take G hc idx)
        (by rw [hlast_d, hhead_t]; exact hclose)
  have hyC' : y ∉ C' := fun h => hyC (hperm.subset h)
  refine ⟨y :: C', List.nodup_cons.mpr ⟨hyC', hC'_nd⟩, List.cons_ne_nil _ _, ?_, by simp [hC'_len]⟩
  exact isAdjChain_cons_of_ne_nil G hC'_ne (by rw [hC'_head]; exact hxy.symm) hC'_chain

private lemma extend_path_step {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) {d : ℕ} (hreg : ∀ v, G.degree v = d) (hd_ge2 : 2 ≤ d)
    {L : List V} (hnd : L.Nodup) (hne : L ≠ []) (hc : IsAdjChain G L)
    (hlt : L.length < Fintype.card V)
    (hcond : d = 2 ∨ L.length - 1 < 2 * d) :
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
  rcases hcond with rfl | hk_lt
  · have hL1_adj : G.Adj (L.head hne) (L[1]'(by omega)) := by
      simpa [List.head_eq_getElem_zero] using hc 0 (by omega)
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
  · let k := L.length - 1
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
    have hperm : C.Perm L :=
      (List.Perm.append_left L1 (List.reverse_perm _)).trans (by rw [List.take_append_drop])
    have hC_nd : C.Nodup := hperm.nodup_iff.mpr hnd
    have hC_len : C.length = L.length := hperm.length_eq
    have hL1_ne : L1 ≠ [] := by simp [L1, List.take_eq_nil_iff, hne]
    have hL2_ne : L2 ≠ [] := by simp [L2, List.drop_eq_nil_iff]; omega
    have hC_ne : C ≠ [] := List.append_ne_nil_of_left_ne_nil hL1_ne _
    have hL1_last : L1.getLast hL1_ne = L[i.val]'(by omega) := by
      rw [List.getLast_eq_getElem]; simp only [L1, List.getElem_take, List.length_take]; congr 1; omega
    have hL2_head : L2.head hL2_ne = L.getLast hne := by
      dsimp only [L2]; rw [List.head_reverse, List.getLast_eq_getElem, List.getLast_eq_getElem]
      simp only [List.getElem_drop, List.length_drop]; congr 1; omega
    have hC_ch : IsAdjChain G C :=
      isAdjChain_append G hL1_ne hL2_ne (isAdjChain_take G hc _)
        (isAdjChain_reverse G (isAdjChain_drop G hc _)) (by rw [hL1_last, hL2_head]; exact h_i_last)
    have hC_head : C.head hC_ne = L.head hne := by
      rw [List.head_append_of_ne_nil hL1_ne, List.head_eq_getElem_zero, List.head_eq_getElem_zero]
      simp [L1, List.getElem_take]
    have hC_last : C.getLast hC_ne = L[i.val + 1]'(by omega) := by
      rw [List.getLast_append_of_ne_nil _ hL2_ne]
      dsimp only [L2]; rw [List.getLast_reverse, List.head_eq_getElem_zero]; simp [List.getElem_drop]
    have hC_close : G.Adj (C.getLast hC_ne) (C.head hC_ne) := by
      rw [hC_last, hC_head]; exact h_head_next.symm
    have ⟨L', h1, h2, h3, h4⟩ := extend_from_cycle G hconn hC_nd hC_ne hC_ch hC_close (by omega)
    exact ⟨L', h1, h2, h3, by omega⟩

private lemma exists_path_of_len {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) {d target : ℕ} (hreg : ∀ v, G.degree v = d) (hd_ge2 : 2 ≤ d)
    (htle : target ≤ Fintype.card V) (htcond : d = 2 ∨ target - 1 ≤ 2 * d) :
    ∃ L : List V, L.Nodup ∧ L ≠ [] ∧ IsAdjChain G L ∧ target ≤ L.length := by
  have hbuild : ∀ m : ℕ, ∀ L : List V, L.Nodup → L ≠ [] → IsAdjChain G L →
      target - L.length ≤ m →
      ∃ L' : List V, L'.Nodup ∧ L' ≠ [] ∧ IsAdjChain G L' ∧ target ≤ L'.length := by
    intro m
    induction m with
    | zero => intro L hnd hne hc hle; exact ⟨L, hnd, hne, hc, by omega⟩
    | succ m ih =>
      intro L hnd hne hc hle
      by_cases hge : target ≤ L.length
      · exact ⟨L, hnd, hne, hc, hge⟩
      · have hcond : d = 2 ∨ L.length - 1 < 2 * d := by rcases htcond with rfl | h <;> [left; right] <;> omega
        obtain ⟨L', hnd', hne', hc', hgt⟩ :=
          extend_path_step G hconn hreg hd_ge2 hnd hne hc (by omega) hcond
        exact ih L' hnd' hne' hc' (by omega)
  obtain ⟨v0⟩ := hconn.nonempty
  exact hbuild target [v0] (List.nodup_singleton v0) (List.cons_ne_nil _ _)
    (isAdjChain_singleton G v0) (by simp)

private lemma exists_ham_path_of_regular {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) {d : ℕ} (hreg : ∀ v, G.degree v = d) (hd_ge2 : 2 ≤ d)
    (hd : d = 2 ∨ Fintype.card V - 1 ≤ 2 * d) :
    ∃ (a b : V) (p : G.Walk a b), p.IsHamiltonian := by
  obtain ⟨L, hnd, hne, hc, hge⟩ := exists_path_of_len G hconn hreg hd_ge2 le_rfl hd
  have hle : L.length ≤ Fintype.card V := by
    rw [← List.toFinset_card_of_nodup hnd]; exact Finset.card_le_univ _
  exact ham_of_list G hnd hne hc (by omega)

private lemma nonconsec_evens : ∀ (m : ℕ) (S : Finset ℕ),
    1 ≤ m → (∀ x ∈ S, x < 2 * m - 1) →
    (∀ x ∈ S, x + 1 ∉ S) → S.card = m →
    ∀ j : ℕ, j < m → 2 * j ∈ S := by
  intro m
  induction m with
  | zero => intro _ h1; omega
  | succ m ih =>
    cases m with
    | zero =>
      intro S _ hlt _ hcard j hj
      have hj0 : j = 0 := by omega
      subst hj0
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard
      have hx_mem : x ∈ S := by rw [hx]; simp
      have hx0 : x = 0 := by have := hlt x hx_mem; omega
      rw [show 2 * 0 = x by omega]; exact hx_mem
    | succ k =>
      intro S _ hlt hnc hcard j hj
      let S' := S.filter (fun x => x < 2 * (k + 1) - 1)
      let T := S.filter (fun x => ¬ x < 2 * (k + 1) - 1)
      have hdisj : S'.card + T.card = S.card := by
        rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1))]
        congr 1; ext x; simp only [S', T, Finset.mem_union, Finset.mem_filter]
        by_cases h : x < 2 * (k + 1) - 1 <;> simp [h]
      have hT_sub : T ⊆ {2 * k + 1, 2 * k + 2} := by
        intro x hx
        simp only [T, Finset.mem_filter] at hx
        have := hlt x hx.1
        simp only [Finset.mem_insert, Finset.mem_singleton]; omega
      have hT_le1 : T.card ≤ 1 := by
        by_contra hgt
        have hT2 : T.card = 2 := by
          have := Finset.card_le_card hT_sub
          have h2 : ({2 * k + 1, 2 * k + 2} : Finset ℕ).card = 2 := by
            rw [Finset.card_pair]; omega
          omega
        have hTeq : T = {2 * k + 1, 2 * k + 2} :=
          Finset.eq_of_subset_of_card_le hT_sub (by rw [hT2, Finset.card_pair (by omega)])
        have h1m : 2 * k + 1 ∈ T := by rw [hTeq]; simp
        have h2m : 2 * k + 2 ∈ T := by rw [hTeq]; simp
        exact hnc (2 * k + 1) (Finset.mem_filter.mp h1m).1 (Finset.mem_filter.mp h2m).1
      have hS'_le : S'.card ≤ k + 1 := by
        have himg : (S'.image (fun x => x / 2)).card = S'.card := by
          apply Finset.card_image_of_injOn
          intro a ha b hb hab
          have ha' := Finset.mem_filter.mp (Finset.mem_coe.mp ha)
          have hb' := Finset.mem_filter.mp (Finset.mem_coe.mp hb)
          dsimp only at hab
          by_contra hne
          rcases lt_or_gt_of_ne hne with hltab | hgtab
          · have : b = a + 1 := by omega
            subst this; exact hnc a ha'.1 hb'.1
          · have : a = b + 1 := by omega
            subst this; exact hnc b hb'.1 ha'.1
        rw [← himg]
        have hsub : S'.image (fun x => x / 2) ⊆ Finset.range (k + 1) := by
          intro y hy
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
          simp only [S', Finset.mem_filter] at hx
          simp only [Finset.mem_range]; omega
        exact (Finset.card_le_card hsub).trans (by simp)
      have hS'_eq : S'.card = k + 1 := by omega
      have hT_eq : T.card = 1 := by omega
      have hIH := ih S' (by omega) (fun x hx => (Finset.mem_filter.mp hx).2)
        (fun x hx hx1 => hnc x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx1).1) hS'_eq
      by_cases hjlt : j < k + 1
      · exact (Finset.mem_filter.mp (hIH j hjlt)).1
      · have hj_eq : j = k + 1 := by omega
        subst hj_eq
        have h2k_in : 2 * k ∈ S := (Finset.mem_filter.mp (hIH k (by omega))).1
        have h2k1_not : 2 * k + 1 ∉ S := hnc (2 * k) h2k_in
        obtain ⟨x, hxT⟩ := Finset.card_eq_one.mp hT_eq
        have hx_mem : x ∈ T := by rw [hxT]; simp
        have hx_in : x ∈ S := (Finset.mem_filter.mp hx_mem).1
        have hx_pair := hT_sub hx_mem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx_pair
        rcases hx_pair with rfl | rfl
        · exact absurd hx_in h2k1_not
        · simpa [Nat.mul_add] using hx_in

private lemma exists_ham_path_of_two_d_plus_two {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) {d : ℕ} (hreg : ∀ v, G.degree v = d)
    (hd34 : d = 3 ∨ d = 4) (hcard : Fintype.card V = 2 * d + 2) :
    ∃ (a b : V) (p : G.Walk a b), p.IsHamiltonian := by
  obtain ⟨L, hnd, hne, hc, hge⟩ :=
    exists_path_of_len G hconn hreg (target := 2 * d + 1) (by omega) (by omega) (Or.inr (by omega))
  have hle : L.length ≤ 2 * d + 2 := by
    rw [← hcard, ← List.toFinset_card_of_nodup hnd]; exact Finset.card_le_univ _
  by_cases hfull : L.length = 2 * d + 2
  · exact ham_of_list G hnd hne hc (by omega)
  have hlen : L.length = 2 * d + 1 := by omega
  have hne_univ : L.toFinset ≠ Finset.univ := by
    intro h
    have := congrArg Finset.card h
    rw [List.toFinset_card_of_nodup hnd, Finset.card_univ] at this
    omega
  obtain ⟨z, hz⟩ : ∃ z : V, z ∉ L := by
    by_contra hall
    apply hne_univ
    ext v; simp only [List.mem_toFinset, Finset.mem_univ, iff_true]
    by_contra hnv; exact hall ⟨v, hnv⟩
  have hz_only : ∀ x : V, x ∉ L → x = z := by
    intro x hxL
    by_contra hxz
    have hsub : L.toFinset ⊆ (Finset.univ.erase z).erase x := by
      intro v hv
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨fun h => hxL (h ▸ List.mem_toFinset.mp hv), fun h => hz (h ▸ List.mem_toFinset.mp hv)⟩
    have hc1 := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hnd, Finset.card_erase_of_mem (by simp [hxz]),
      Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ] at hc1
    omega
  have hz_in : ∀ x : V, G.Adj z x → x ∈ L := by
    intro x hzx; by_contra hxL; exact G.ne_of_adj hzx (hz_only x hxL).symm
  by_cases hz0 : G.Adj z (L[0]'(by omega))
  · exact ham_of_list G (List.nodup_cons.mpr ⟨hz, hnd⟩) (List.cons_ne_nil _ _)
      (isAdjChain_cons_of_ne_nil G hne (by simpa [List.head_eq_getElem_zero] using hz0) hc) (by simp; omega)
  by_cases hzl : G.Adj (L[2 * d]'(by omega)) z
  · have hnd' : (L ++ [z]).Nodup := by
      rw [List.nodup_append]
      exact ⟨hnd, List.nodup_singleton z, fun a ha b hb => by
        simp only [List.mem_singleton] at hb; subst hb; exact fun h => hz (h ▸ ha)⟩
    have hlast : L.getLast hne = L[2 * d]'(by omega) := by rw [List.getLast_eq_getElem]; congr 1; omega
    exact ham_of_list G hnd' (by simp)
      (isAdjChain_append G hne (List.cons_ne_nil _ _) hc (isAdjChain_singleton G z) (by rw [hlast]; exact hzl))
      (by simp; omega)
  by_cases hconsec : ∃ (i : ℕ) (hi : i + 1 < 2 * d + 1), G.Adj (L[i]'(by omega)) z ∧ G.Adj z (L[i + 1]'(by omega))
  · obtain ⟨i, hi, hiz, hzi1⟩ := hconsec
    let P := L.take (i + 1) ++ z :: L.drop (i + 1)
    have hperm : P.Perm (z :: L) := by
      have h1 : (L.take (i + 1) ++ z :: L.drop (i + 1)).Perm (z :: (L.take (i + 1) ++ L.drop (i + 1))) :=
        List.perm_middle
      simpa [List.take_append_drop] using h1
    have hP_nd : P.Nodup := hperm.nodup_iff.mpr (List.nodup_cons.mpr ⟨hz, hnd⟩)
    have hP_len : P.length = Fintype.card V := by rw [hperm.length_eq]; simp; omega
    have h1_ne : L.take (i + 1) ≠ [] := by simp [List.take_eq_nil_iff, hne]
    have h2_ne : L.drop (i + 1) ≠ [] := by simp [List.drop_eq_nil_iff]; omega
    have h1_last : (L.take (i + 1)).getLast h1_ne = L[i]'(by omega) := by
      rw [List.getLast_eq_getElem]; simp only [List.getElem_take, List.length_take]; congr 1; omega
    have h2_head : (L.drop (i + 1)).head h2_ne = L[i + 1]'(by omega) := by
      rw [List.head_eq_getElem_zero]; simp [List.getElem_drop]
    have hP_ch : IsAdjChain G P :=
      isAdjChain_append G h1_ne (List.cons_ne_nil _ _) (isAdjChain_take G hc _)
        (isAdjChain_cons_of_ne_nil G h2_ne (by rw [h2_head]; exact hzi1) (isAdjChain_drop G hc _))
        (by rw [h1_last]; exact hiz)
    exact ham_of_list G hP_nd (List.append_ne_nil_of_left_ne_nil h1_ne _) hP_ch hP_len
  let S : Finset ℕ := (Finset.range (2 * d - 1)).filter fun r =>
    if hr : r < 2 * d - 1 then G.Adj z (L[r + 1]'(by omega)) else False
  have hS_adj : ∀ r ∈ S, ∃ hr : r < 2 * d - 1, G.Adj z (L[r + 1]'(by omega)) := by
    intro r hr
    simp only [S, Finset.mem_filter, Finset.mem_range] at hr
    exact ⟨hr.1, by simpa [dif_pos hr.1] using hr.2⟩
  have hS_card : S.card = d := by
    rw [← hreg z, ← card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun r hr => L[r + 1]'(by
      have := (hS_adj r hr).1; omega)) ?_ ?_ ?_
    · intro r hr
      exact (G.mem_neighborFinset _ _).mpr (hS_adj r hr).2
    · intro r1 hr1 r2 hr2 heq
      have h1 := (hS_adj r1 hr1).1
      have h2 := (hS_adj r2 hr2).1
      have := nodup_getElem_eq hnd (by omega) (by omega) heq
      omega
    · intro x hx
      have hzx := (G.mem_neighborFinset _ _).mp hx
      obtain ⟨idx, hidx, hLidx⟩ := List.mem_iff_getElem.mp (hz_in x hzx)
      have hidx0 : idx ≠ 0 := by intro h; subst h; rw [hLidx] at hz0; exact hz0 hzx
      have hidx2d : idx ≠ 2 * d := by intro h; subst h; rw [hLidx] at hzl; exact hzl hzx.symm
      refine ⟨idx - 1, ?_, by simpa [show idx - 1 + 1 = idx by omega] using hLidx⟩
      simp only [S, Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      rw [dif_pos (by omega)]
      simpa [show idx - 1 + 1 = idx by omega, hLidx] using hzx
  have hS_nc : ∀ r ∈ S, r + 1 ∉ S := by
    intro r hr hr1
    obtain ⟨h1, ha1⟩ := hS_adj r hr
    obtain ⟨h2, ha2⟩ := hS_adj (r + 1) hr1
    exact hconsec ⟨r + 1, by omega, ha1.symm, ha2⟩
  have hz_odd : ∀ (j : ℕ) (hj : j < d), G.Adj z (L[2 * j + 1]'(by omega)) := by
    intro j hj
    have hmem := nonconsec_evens d S (by omega)
      (fun r hr => (hS_adj r hr).1) hS_nc hS_card j hj
    exact (hS_adj (2 * j) hmem).2
  by_cases h0_close : G.Adj (L[2 * d]'(by omega)) (L[0]'(by omega))
  · have hcl : G.Adj (L.getLast hne) (L.head hne) := by
      rw [List.getLast_eq_getElem, List.head_eq_getElem_zero]
      have : L[L.length - 1]'(by omega) = L[2 * d]'(by omega) := by congr 1; omega
      rw [this]; exact h0_close
    obtain ⟨L', hnd', hne', hc', hgt'⟩ := extend_from_cycle G hconn hnd hne hc hcl (by omega)
    have hle' : L'.length ≤ 2 * d + 2 := by
      rw [← hcard, ← List.toFinset_card_of_nodup hnd']; exact Finset.card_le_univ _
    exact ham_of_list G hnd' hne' hc' (by omega)
  by_cases h0_even : ∃ (j : ℕ) (hj : 1 ≤ j ∧ j < d), G.Adj (L[0]'(by omega)) (L[2 * j]'(by omega))
  · obtain ⟨j, ⟨hj1, hjd⟩, hadj0⟩ := h0_even
    let P := z :: ((L.take (2 * j)).reverse ++ L.drop (2 * j))
    have hperm : P.Perm (z :: L) := by
      apply List.Perm.cons z
      exact (List.Perm.append_right (L.drop (2 * j)) (List.reverse_perm _)).trans
        (by rw [List.take_append_drop])
    have hP_nd : P.Nodup := hperm.nodup_iff.mpr (List.nodup_cons.mpr ⟨hz, hnd⟩)
    have hP_len : P.length = Fintype.card V := by rw [hperm.length_eq]; simp; omega
    have h1_ne : (L.take (2 * j)).reverse ≠ [] := by simp [List.take_eq_nil_iff, hne]; omega
    have h2_ne : L.drop (2 * j) ≠ [] := by simp [List.drop_eq_nil_iff]; omega
    have h12_ne : (L.take (2 * j)).reverse ++ L.drop (2 * j) ≠ [] :=
      List.append_ne_nil_of_left_ne_nil h1_ne _
    have h1_head : (L.take (2 * j)).reverse.head h1_ne = L[2 * (j - 1) + 1]'(by omega) := by
      rw [List.head_reverse, List.getLast_eq_getElem]
      simp only [List.getElem_take, List.length_take]; congr 1; omega
    have h1_last : (L.take (2 * j)).reverse.getLast h1_ne = L[0]'(by omega) := by
      rw [List.getLast_reverse, List.head_eq_getElem_zero]; simp [List.getElem_take]
    have h2_head : (L.drop (2 * j)).head h2_ne = L[2 * j]'(by omega) := by
      rw [List.head_eq_getElem_zero]; simp [List.getElem_drop]
    have h12_ch : IsAdjChain G ((L.take (2 * j)).reverse ++ L.drop (2 * j)) :=
      isAdjChain_append G h1_ne h2_ne (isAdjChain_reverse G (isAdjChain_take G hc _))
        (isAdjChain_drop G hc _) (by rw [h1_last, h2_head]; exact hadj0)
    have hP_ch : IsAdjChain G P :=
      isAdjChain_cons_of_ne_nil G h12_ne
        (by rw [List.head_append_of_ne_nil h1_ne, h1_head]; exact hz_odd (j - 1) (by omega)) h12_ch
    exact ham_of_list G hP_nd (List.cons_ne_nil _ _) hP_ch hP_len
  by_cases hl_even : ∃ (j : ℕ) (hj : 1 ≤ j ∧ j < d), G.Adj (L[2 * d]'(by omega)) (L[2 * j]'(by omega))
  · obtain ⟨j, ⟨hj1, hjd⟩, hadjl⟩ := hl_even
    let P := (L.take (2 * j + 1) ++ (L.drop (2 * j + 1)).reverse) ++ [z]
    have hperm : P.Perm (L ++ [z]) := by
      apply List.Perm.append_right [z]
      exact (List.Perm.append_left (L.take (2 * j + 1)) (List.reverse_perm _)).trans
        (by rw [List.take_append_drop])
    have hL_z_nd : (L ++ [z]).Nodup := by
      rw [List.nodup_append]
      exact ⟨hnd, List.nodup_singleton z, fun a ha b hb => by
        simp only [List.mem_singleton] at hb; subst hb; exact fun h => hz (h ▸ ha)⟩
    have hP_nd : P.Nodup := hperm.nodup_iff.mpr hL_z_nd
    have hP_len : P.length = Fintype.card V := by rw [hperm.length_eq]; simp; omega
    have h1_ne : L.take (2 * j + 1) ≠ [] := by simp [List.take_eq_nil_iff, hne]
    have h2_ne : (L.drop (2 * j + 1)).reverse ≠ [] := by simp [List.drop_eq_nil_iff]; omega
    have h12_ne : L.take (2 * j + 1) ++ (L.drop (2 * j + 1)).reverse ≠ [] :=
      List.append_ne_nil_of_left_ne_nil h1_ne _
    have h1_last : (L.take (2 * j + 1)).getLast h1_ne = L[2 * j]'(by omega) := by
      rw [List.getLast_eq_getElem]; simp only [List.getElem_take, List.length_take]; congr 1; omega
    have h2_head : (L.drop (2 * j + 1)).reverse.head h2_ne = L[2 * d]'(by omega) := by
      rw [List.head_reverse, List.getLast_eq_getElem]
      simp only [List.getElem_drop, List.length_drop]; congr 1; omega
    have h2_last : (L.drop (2 * j + 1)).reverse.getLast h2_ne = L[2 * j + 1]'(by omega) := by
      rw [List.getLast_reverse, List.head_eq_getElem_zero]; simp [List.getElem_drop]
    have h12_ch : IsAdjChain G (L.take (2 * j + 1) ++ (L.drop (2 * j + 1)).reverse) :=
      isAdjChain_append G h1_ne h2_ne (isAdjChain_take G hc _)
        (isAdjChain_reverse G (isAdjChain_drop G hc _)) (by rw [h1_last, h2_head]; exact hadjl.symm)
    have hP_ch : IsAdjChain G P :=
      isAdjChain_append G h12_ne (List.cons_ne_nil _ _) h12_ch (isAdjChain_singleton G z)
        (by rw [List.getLast_append_of_ne_nil _ h2_ne, h2_last]; exact (hz_odd j hjd).symm)
    exact ham_of_list G hP_nd (by simp [P]) hP_ch hP_len
  -- Both L[0] and L[2d] have all d neighbors inside OddSet, hence equal OddSet, so both adj L[3]!
  exfalso
  let OddSet : Finset V := (Finset.univ : Finset (Fin d)).image fun j => L[2 * j.val + 1]'(by omega)
  have hOdd_card : OddSet.card = d := by
    rw [Finset.card_image_of_injective _ (fun j1 j2 heq => by
      have := nodup_getElem_eq hnd (by omega) (by omega) heq; exact Fin.ext (by omega)),
      Finset.card_univ, Fintype.card_fin]
  have h0_sub : G.neighborFinset (L[0]'(by omega)) ⊆ OddSet := by
    intro v hv
    have hadj := (G.mem_neighborFinset _ _).mp hv
    have hvL : v ∈ L := by
      by_contra hnv; have := hz_only v hnv; subst this; exact hz0 hadj.symm
    obtain ⟨idx, hidx, hLidx⟩ := List.mem_iff_getElem.mp hvL
    have hidx0 : idx ≠ 0 := by intro h; subst h; exact G.ne_of_adj hadj hLidx
    have hidx2d : idx ≠ 2 * d := by intro h; subst h; rw [← hLidx] at hadj; exact h0_close hadj.symm
    have hodd_idx : idx % 2 = 1 := by
      by_contra hne1
      have hev : idx = 2 * (idx / 2) := by omega
      apply h0_even
      refine ⟨idx / 2, ⟨by omega, by omega⟩, ?_⟩
      simpa [← hev, hLidx] using hadj
    exact Finset.mem_image.mpr ⟨⟨idx / 2, by omega⟩, Finset.mem_univ _, by
      have : 2 * (idx / 2) + 1 = idx := by omega
      simpa [this] using hLidx⟩
  have hl_sub : G.neighborFinset (L[2 * d]'(by omega)) ⊆ OddSet := by
    intro v hv
    have hadj := (G.mem_neighborFinset _ _).mp hv
    have hvL : v ∈ L := by
      by_contra hnv; have := hz_only v hnv; subst this; exact hzl hadj
    obtain ⟨idx, hidx, hLidx⟩ := List.mem_iff_getElem.mp hvL
    have hidx0 : idx ≠ 0 := by intro h; subst h; rw [← hLidx] at hadj; exact h0_close hadj
    have hidx2d : idx ≠ 2 * d := by intro h; subst h; exact G.ne_of_adj hadj hLidx
    have hodd_idx : idx % 2 = 1 := by
      by_contra hne1
      have hev : idx = 2 * (idx / 2) := by omega
      apply hl_even
      refine ⟨idx / 2, ⟨by omega, by omega⟩, ?_⟩
      simpa [← hev, hLidx] using hadj
    exact Finset.mem_image.mpr ⟨⟨idx / 2, by omega⟩, Finset.mem_univ _, by
      have : 2 * (idx / 2) + 1 = idx := by omega
      simpa [this] using hLidx⟩
  have h0_eq : G.neighborFinset (L[0]'(by omega)) = OddSet :=
    Finset.eq_of_subset_of_card_le h0_sub (by rw [card_neighborFinset_eq_degree, hreg, hOdd_card])
  have hl_eq : G.neighborFinset (L[2 * d]'(by omega)) = OddSet :=
    Finset.eq_of_subset_of_card_le hl_sub (by rw [card_neighborFinset_eq_degree, hreg, hOdd_card])
  have hL3_in : L[3]'(by omega) ∈ OddSet :=
    Finset.mem_image.mpr ⟨⟨1, by omega⟩, Finset.mem_univ _, rfl⟩
  have h3_0 : G.Adj (L[3]'(by omega)) (L[0]'(by omega)) :=
    ((G.mem_neighborFinset _ _).mp (h0_eq ▸ hL3_in)).symm
  have h3_l : G.Adj (L[3]'(by omega)) (L[2 * d]'(by omega)) :=
    ((G.mem_neighborFinset _ _).mp (hl_eq ▸ hL3_in)).symm
  have h3_z : G.Adj (L[3]'(by omega)) z := (hz_odd 1 (by omega)).symm
  have h3_2 : G.Adj (L[3]'(by omega)) (L[2]'(by omega)) := (hc 2 (by omega)).symm
  have h3_4 : G.Adj (L[3]'(by omega)) (L[4]'(by omega)) := hc 3 (by omega)
  let N5 : Finset V := {z, L[0]'(by omega), L[2]'(by omega), L[4]'(by omega), L[2 * d]'(by omega)}
  have hN5_sub : N5 ⊆ G.neighborFinset (L[3]'(by omega)) := by
    intro v hv
    simp only [N5, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl <;> exact (G.mem_neighborFinset _ _).mpr (by assumption)
  have hne_zL : ∀ (i : ℕ) (hi : i < L.length), z ≠ L[i] := fun i hi h => hz (h ▸ List.getElem_mem hi)
  have hN5_card : N5.card = 5 := by
    simp only [N5]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton]
      intro h; have := nodup_getElem_eq hnd (by omega) (by omega) h; omega
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => by have := nodup_getElem_eq hnd (by omega) (by omega) h; omega,
             fun h => by have := nodup_getElem_eq hnd (by omega) (by omega) h; omega⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => by have := nodup_getElem_eq hnd (by omega) (by omega) h; omega,
             fun h => by have := nodup_getElem_eq hnd (by omega) (by omega) h; omega,
             fun h => by have := nodup_getElem_eq hnd (by omega) (by omega) h; omega⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne_zL 0 (by omega), hne_zL 2 (by omega), hne_zL 4 (by omega), hne_zL (2 * d) (by omega)⟩
  have h5le := Finset.card_le_card hN5_sub
  rw [hN5_card, card_neighborFinset_eq_degree, hreg] at h5le
  omega

-- Cubic edge-transitive connected graph on 10 vertices is triangle-free.
private lemma no_triangle_of_et_cubic_10 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard : Fintype.card V = 10) (hconn : G.Connected) (hreg : ∀ v, G.degree v = 3)
    (het : ∀ x y u v, G.Adj x y → G.Adj u v →
      ∃ f : G ≃g G, (f x = u ∧ f y = v) ∨ (f x = v ∧ f y = u)) :
    ∀ a b c : V, G.Adj a b → G.Adj b c → ¬ G.Adj c a := by
  intro a b c hab hbc hca
  have hevery : ∀ u v : V, G.Adj u v → ∃ w : V, G.Adj u w ∧ G.Adj v w := by
    intro u v huv
    obtain ⟨f, hf⟩ := het a b u v hab huv
    refine ⟨f c, ?_⟩
    rcases hf with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨by rw [← h1]; exact f.map_rel_iff.mpr hca.symm,
             by rw [← h2]; exact f.map_rel_iff.mpr hbc⟩
    · exact ⟨by rw [← h2]; exact f.map_rel_iff.mpr hbc,
             by rw [← h1]; exact f.map_rel_iff.mpr hca.symm⟩
  -- Pick 3rd neighbor d of a
  have hbc_ne : b ≠ c := G.ne_of_adj hbc
  have hb_mem : b ∈ G.neighborFinset a := (G.mem_neighborFinset _ _).mpr hab
  have hc_mem : c ∈ (G.neighborFinset a).erase b :=
    Finset.mem_erase.mpr ⟨hbc_ne.symm, (G.mem_neighborFinset _ _).mpr hca.symm⟩
  have hcard_a : (((G.neighborFinset a).erase b).erase c).card = 1 := by
    rw [Finset.card_erase_of_mem hc_mem, Finset.card_erase_of_mem hb_mem,
      card_neighborFinset_eq_degree, hreg a]
  obtain ⟨d, hd_eq⟩ := Finset.card_eq_one.mp hcard_a
  have hd_mem : d ∈ ((G.neighborFinset a).erase b).erase c := by rw [hd_eq]; simp
  have hdc : d ≠ c := (Finset.mem_erase.mp hd_mem).1
  have hdb : d ≠ b := (Finset.mem_erase.mp (Finset.mem_erase.mp hd_mem).2).1
  have had : G.Adj a d := (G.mem_neighborFinset _ _).mp (Finset.mem_erase.mp (Finset.mem_erase.mp hd_mem).2).2
  have ha_nbrs : G.neighborFinset a = {b, c, d} := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      by_cases hxb : x = b
      · simp [hxb]
      by_cases hxc : x = c
      · simp [hxc]
      have : x ∈ ((G.neighborFinset a).erase b).erase c :=
        Finset.mem_erase.mpr ⟨hxc, Finset.mem_erase.mpr ⟨hxb, hx⟩⟩
      rw [hd_eq, Finset.mem_singleton] at this
      simp [this]
    · rw [card_neighborFinset_eq_degree, hreg a, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hdc.symm]
      · simp [hbc_ne, hdb.symm]
  -- Edge a-d lies in a triangle, so d is adj to b or c
  obtain ⟨u, hau, hdu⟩ := hevery a d had
  have hu_in : u ∈ ({b, c, d} : Finset V) := by rw [← ha_nbrs]; exact (G.mem_neighborFinset _ _).mpr hau
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu_in
  have hd_bc : G.Adj d b ∨ G.Adj d c := by
    rcases hu_in with rfl | rfl | rfl
    · exact Or.inl hdu
    · exact Or.inr hdu
    · exact False.elim (G.ne_of_adj hdu rfl)
  -- Helper: given triangle x-y-z with d adjacent to x and y (and d ≠ z), get contradiction!
  have kill : ∀ (x y z : V), G.Adj x y → G.Adj y z → G.Adj z x →
      G.Adj x d → G.Adj y d → d ≠ z → False := by
    intro x y z hxy hyz hzx hxd hyd hdz
    have hne_yz : y ≠ z := G.ne_of_adj hyz
    have hne_yd : y ≠ d := G.ne_of_adj hyd
    have hne_xz : x ≠ z := (G.ne_of_adj hzx).symm
    have hne_xd : x ≠ d := G.ne_of_adj hxd
    have hx_nbrs : G.neighborFinset x = {y, z, d} := by
      apply (Finset.eq_of_subset_of_card_le _ _).symm
      · intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl
        · exact (G.mem_neighborFinset _ _).mpr hxy
        · exact (G.mem_neighborFinset _ _).mpr hzx.symm
        · exact (G.mem_neighborFinset _ _).mpr hxd
      · rw [card_neighborFinset_eq_degree, hreg x, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hdz.symm]
        · simp [hne_yz, hne_yd]
    have hy_nbrs : G.neighborFinset y = {x, z, d} := by
      apply (Finset.eq_of_subset_of_card_le _ _).symm
      · intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl
        · exact (G.mem_neighborFinset _ _).mpr hxy.symm
        · exact (G.mem_neighborFinset _ _).mpr hyz
        · exact (G.mem_neighborFinset _ _).mpr hyd
      · rw [card_neighborFinset_eq_degree, hreg y, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hdz.symm]
        · simp [hne_xz, hne_xd]
    -- Find 3rd neighbor e of z
    have hxy_ne : x ≠ y := G.ne_of_adj hxy
    have hcard_z : (((G.neighborFinset z).erase x).erase y).card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy_ne.symm, (G.mem_neighborFinset _ _).mpr hyz.symm⟩),
        Finset.card_erase_of_mem ((G.mem_neighborFinset _ _).mpr hzx),
        card_neighborFinset_eq_degree, hreg z]
    obtain ⟨e, he_eq⟩ := Finset.card_eq_one.mp hcard_z
    have he_mem : e ∈ ((G.neighborFinset z).erase x).erase y := by rw [he_eq]; simp
    have hey : e ≠ y := (Finset.mem_erase.mp he_mem).1
    have hex : e ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp he_mem).2).1
    have hze : G.Adj z e := (G.mem_neighborFinset _ _).mp (Finset.mem_erase.mp (Finset.mem_erase.mp he_mem).2).2
    have hz_nbrs : G.neighborFinset z = {x, y, e} := by
      apply (Finset.eq_of_subset_of_card_le _ _).symm
      · intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl
        · exact (G.mem_neighborFinset _ _).mpr hzx
        · exact (G.mem_neighborFinset _ _).mpr hyz.symm
        · exact (G.mem_neighborFinset _ _).mpr hze
      · rw [card_neighborFinset_eq_degree, hreg z, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hey.symm]
        · simp [hxy_ne, hex.symm]
    by_cases hed : e = d
    · subst hed
      have hd_nbrs : G.neighborFinset e = {x, y, z} := by
        apply (Finset.eq_of_subset_of_card_le _ _).symm
        · intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl
          · exact (G.mem_neighborFinset _ _).mpr hxd.symm
          · exact (G.mem_neighborFinset _ _).mpr hyd.symm
          · exact (G.mem_neighborFinset _ _).mpr hze.symm
        · rw [card_neighborFinset_eq_degree, hreg e, Finset.card_insert_of_notMem,
            Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [hne_yz]
          · simp [hxy_ne, hne_xz]
      apply not_closed_component G hconn (S := {x, y, z, e}) (by simp)
      · have : ({x, y, z, e} : Finset V).card ≤ 4 := by
          exact (Finset.card_insert_le _ _).trans (by
            have := Finset.card_insert_le y ({z, e} : Finset V)
            have := Finset.card_insert_le z ({e} : Finset V)
            simp at *; omega)
        omega
      · intro v hv w hvw
        have hw_mem : w ∈ G.neighborFinset v := (G.mem_neighborFinset _ _).mpr hvw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
        rcases hv with hv | hv | hv | hv
        · rw [hv, hx_nbrs] at hw_mem; simp only [Finset.mem_insert, Finset.mem_singleton] at hw_mem
          rcases hw_mem with rfl | rfl | rfl <;> simp
        · rw [hv, hy_nbrs] at hw_mem; simp only [Finset.mem_insert, Finset.mem_singleton] at hw_mem
          rcases hw_mem with rfl | rfl | rfl <;> simp
        · rw [hv, hz_nbrs] at hw_mem; simp only [Finset.mem_insert, Finset.mem_singleton] at hw_mem
          rcases hw_mem with rfl | rfl | rfl <;> simp
        · rw [hv, hd_nbrs] at hw_mem; simp only [Finset.mem_insert, Finset.mem_singleton] at hw_mem
          rcases hw_mem with rfl | rfl | rfl <;> simp
    · obtain ⟨w, hzw, hew⟩ := hevery z e hze
      have hw_in : w ∈ ({x, y, e} : Finset V) := by rw [← hz_nbrs]; exact (G.mem_neighborFinset _ _).mpr hzw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in
      rcases hw_in with rfl | rfl | rfl
      · have : e ∈ ({y, z, d} : Finset V) := by rw [← hx_nbrs]; exact (G.mem_neighborFinset _ _).mpr hew.symm
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl | rfl
        · exact hey rfl
        · exact G.ne_of_adj hze rfl
        · exact hed rfl
      · have : e ∈ ({x, z, d} : Finset V) := by rw [← hy_nbrs]; exact (G.mem_neighborFinset _ _).mpr hew.symm
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl | rfl
        · exact hex rfl
        · exact G.ne_of_adj hze rfl
        · exact hed rfl
      · exact G.ne_of_adj hew rfl
  rcases hd_bc with hdb_adj | hdc_adj
  · exact kill a b c hab hbc hca had hdb_adj.symm hdc
  · exact kill a c b hca.symm hbc.symm hab.symm had hdc_adj.symm hdb

-- Cubic triangle-free edge-transitive connected graph on 10 vertices has no 4-cycles.
private lemma no_four_cycle_of_et_cubic_10 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard : Fintype.card V = 10) (hconn : G.Connected) (hreg : ∀ v, G.degree v = 3)
    (het : ∀ x y u v, G.Adj x y → G.Adj u v →
      ∃ f : G ≃g G, (f x = u ∧ f y = v) ∨ (f x = v ∧ f y = u))
    (hno3 : ∀ a b c : V, G.Adj a b → G.Adj b c → ¬ G.Adj c a) :
    ∀ a x b y : V, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y := by
  by_contra hcex
  push_neg at hcex
  obtain ⟨a0, x0, b0, y0, hax0, hxb0, hby0, hya0, hab0, hxy0⟩ := hcex
  -- Count 4-cycles through an edge (u, v)
  let cnt4 (u v : V) : ℕ :=
    (((G.neighborFinset u).erase v ×ˢ (G.neighborFinset v).erase u).filter fun pq => G.Adj pq.1 pq.2).card
  have hcnt_const : ∀ u v u' v' : V, G.Adj u v → G.Adj u' v' → cnt4 u v = cnt4 u' v' := by
    intro u v u' v' huv huv'
    obtain ⟨f, hf⟩ := het u v u' v' huv huv'
    rcases hf with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine Finset.card_bij (fun pq _ => (f pq.1, f pq.2)) ?_ ?_ ?_
      · intro pq hpq
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_erase, G.mem_neighborFinset] at hpq ⊢
        refine ⟨⟨⟨fun h => hpq.1.1.1 (f.injective (h.trans h2.symm)),
                  by rw [← h1]; exact f.map_rel_iff.mpr hpq.1.1.2⟩,
                 ⟨fun h => hpq.1.2.1 (f.injective (h.trans h1.symm)),
                  by rw [← h2]; exact f.map_rel_iff.mpr hpq.1.2.2⟩⟩,
                f.map_rel_iff.mpr hpq.2⟩
      · intro pq1 _ pq2 _ heq
        exact Prod.ext (f.injective (Prod.mk.inj heq).1) (f.injective (Prod.mk.inj heq).2)
      · intro pq hpq
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_erase, G.mem_neighborFinset] at hpq
        refine ⟨(f.symm pq.1, f.symm pq.2), ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_erase, G.mem_neighborFinset]
        refine ⟨⟨⟨fun h => hpq.1.1.1 (by rw [← h2, ← h, f.apply_symm_apply]),
                  by rw [← f.map_rel_iff, f.apply_symm_apply, h1]; exact hpq.1.1.2⟩,
                 ⟨fun h => hpq.1.2.1 (by rw [← h1, ← h, f.apply_symm_apply]),
                  by rw [← f.map_rel_iff, f.apply_symm_apply, h2]; exact hpq.1.2.2⟩⟩,
                by rw [← f.map_rel_iff, f.apply_symm_apply, f.apply_symm_apply]; exact hpq.2⟩
    · refine Finset.card_bij (fun pq _ => (f pq.2, f pq.1)) ?_ ?_ ?_
      · intro pq hpq
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_erase, G.mem_neighborFinset] at hpq ⊢
        refine ⟨⟨⟨fun h => hpq.1.2.1 (f.injective (h.trans h1.symm)),
                  by rw [← h2]; exact f.map_rel_iff.mpr hpq.1.2.2⟩,
                 ⟨fun h => hpq.1.1.1 (f.injective (h.trans h2.symm)),
                  by rw [← h1]; exact f.map_rel_iff.mpr hpq.1.1.2⟩⟩,
                (f.map_rel_iff.mpr hpq.2).symm⟩
      · intro pq1 _ pq2 _ heq
        exact Prod.ext (f.injective (Prod.mk.inj heq).2) (f.injective (Prod.mk.inj heq).1)
      · intro pq hpq
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_erase, G.mem_neighborFinset] at hpq
        refine ⟨(f.symm pq.2, f.symm pq.1), ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_erase, G.mem_neighborFinset]
        have hadj_rev : G.Adj (f.symm pq.1) (f.symm pq.2) := by
          rw [← f.map_rel_iff, f.apply_symm_apply, f.apply_symm_apply]; exact hpq.2
        refine ⟨⟨⟨fun h => hpq.1.2.1 (by rw [← h2, ← h, f.apply_symm_apply]),
                  by rw [← f.map_rel_iff, f.apply_symm_apply, h1]; exact hpq.1.2.2⟩,
                 ⟨fun h => hpq.1.1.1 (by rw [← h1, ← h, f.apply_symm_apply]),
                  by rw [← f.map_rel_iff, f.apply_symm_apply, h2]; exact hpq.1.1.2⟩⟩,
                hadj_rev.symm⟩
  let m := cnt4 a0 x0
  have hm_pos : 0 < m := by
    apply Finset.card_pos.mpr
    refine ⟨(y0, b0), ?_⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_erase, G.mem_neighborFinset]
    exact ⟨⟨⟨hxy0.symm, hya0.symm⟩, ⟨hab0.symm, hxb0⟩⟩, hby0.symm⟩
  -- For any vertex v and distinct neighbors b1, b2, b3, common neighbors c_ij satisfy c_12 = c_13 = c_23 and 2*c_12 = m
  let com (v b1 b2 : V) : Finset V := ((G.neighborFinset b1).erase v) ∩ ((G.neighborFinset b2).erase v)
  have hcom_eq : ∀ (v b1 b2 b3 : V), b1 ≠ b2 → b1 ≠ b3 → b2 ≠ b3 →
      G.neighborFinset v = {b1, b2, b3} →
      (com v b1 b2).card + (com v b1 b3).card = m := by
    intro v b1 b2 b3 h12 h13 h23 hvn
    have hvb1 : G.Adj v b1 := (G.mem_neighborFinset _ _).mp (by rw [hvn]; simp)
    dsimp only [m]
    rw [hcnt_const a0 x0 v b1 hax0 hvb1]
    have her : (G.neighborFinset v).erase b1 = {b2, b3} := by
      ext w; rw [Finset.mem_erase, hvn]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hwb1, rfl | rfl | rfl⟩
        · exact absurd rfl hwb1
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨h12.symm, Or.inr (Or.inl rfl)⟩
        · exact ⟨h13.symm, Or.inr (Or.inr rfl)⟩
    have hsplit : cnt4 v b1 =
        (((G.neighborFinset b1).erase v).filter fun q => G.Adj b2 q).card +
        (((G.neighborFinset b1).erase v).filter fun q => G.Adj b3 q).card := by
      dsimp only [cnt4]
      rw [her]
      let P1 := (({b2, b3} : Finset V) ×ˢ (G.neighborFinset b1).erase v).filter fun pq => G.Adj pq.1 pq.2
      have hdisj : Disjoint
          (P1.filter fun pq => pq.1 = b2) (P1.filter fun pq => pq.1 = b3) := by
        rw [Finset.disjoint_left]
        intro pq h1 h2
        simp only [Finset.mem_filter] at h1 h2
        exact h23 (h1.2.symm.trans h2.2)
      have hun : P1 = (P1.filter fun pq => pq.1 = b2) ∪ (P1.filter fun pq => pq.1 = b3) := by
        ext pq; simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hp
          have hmem := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h | h <;> [left; right] <;> exact ⟨hp, h⟩
        · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
      have hcard_un : P1.card = (P1.filter fun pq => pq.1 = b2).card + (P1.filter fun pq => pq.1 = b3).card := by
        calc P1.card = ((P1.filter fun pq => pq.1 = b2) ∪ (P1.filter fun pq => pq.1 = b3)).card := congrArg Finset.card hun
          _ = (P1.filter fun pq => pq.1 = b2).card + (P1.filter fun pq => pq.1 = b3).card := Finset.card_union_of_disjoint hdisj
      rw [show (((({b2, b3} : Finset V) ×ˢ (G.neighborFinset b1).erase v).filter fun pq => G.Adj pq.1 pq.2).card) =
          P1.card from rfl, hcard_un]
      congr 1
      · refine Finset.card_bij (fun pq _ => pq.2) ?_ ?_ ?_
        · intro pq hpq
          simp only [P1, Finset.mem_filter, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton] at hpq
          exact Finset.mem_filter.mpr ⟨hpq.1.1.2, hpq.2 ▸ hpq.1.2⟩
        · intro pq1 h1 pq2 h2 heq
          simp only [Finset.mem_filter] at h1 h2
          exact Prod.ext (h1.2.trans h2.2.symm) heq
        · intro q hq
          simp only [Finset.mem_filter] at hq
          exact ⟨(b2, q), by simp [P1, hq.1, hq.2], rfl⟩
      · refine Finset.card_bij (fun pq _ => pq.2) ?_ ?_ ?_
        · intro pq hpq
          simp only [P1, Finset.mem_filter, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton] at hpq
          exact Finset.mem_filter.mpr ⟨hpq.1.1.2, hpq.2 ▸ hpq.1.2⟩
        · intro pq1 h1 pq2 h2 heq
          simp only [Finset.mem_filter] at h1 h2
          exact Prod.ext (h1.2.trans h2.2.symm) heq
        · intro q hq
          simp only [Finset.mem_filter] at hq
          exact ⟨(b3, q), by simp [P1, hq.1, hq.2], rfl⟩
    rw [hsplit]
    have hfilt : ∀ b : V, ((G.neighborFinset b1).erase v).filter (fun q => G.Adj b q) = com v b1 b := by
      intro b; ext q
      simp only [com, Finset.mem_filter, Finset.mem_inter, Finset.mem_erase, G.mem_neighborFinset]
      tauto
    rw [hfilt b2, hfilt b3]
  have hcom_val : ∀ (v b1 b2 b3 : V), b1 ≠ b2 → b1 ≠ b3 → b2 ≠ b3 →
      G.neighborFinset v = {b1, b2, b3} →
      2 * (com v b1 b2).card = m := by
    intro v b1 b2 b3 h12 h13 h23 hvn
    have e1 := hcom_eq v b1 b2 b3 h12 h13 h23 hvn
    have hvn2 : G.neighborFinset v = {b2, b1, b3} := by rw [hvn]; ext w; simp; tauto
    have e2 := hcom_eq v b2 b1 b3 h12.symm h23 h13 hvn2
    have hvn3 : G.neighborFinset v = {b3, b1, b2} := by rw [hvn]; ext w; simp; tauto
    have e3 := hcom_eq v b3 b1 b2 h13.symm h23.symm h12 hvn3
    have hcomm : ∀ x y : V, (com v x y).card = (com v y x).card := by
      intro x y; congr 1; exact Finset.inter_comm _ _
    rw [hcomm b2 b1] at e2
    rw [hcomm b3 b1, hcomm b3 b2] at e3
    omega
  have hpair_com : ∀ (v x y : V), G.Adj v x → G.Adj v y → x ≠ y → 2 * (com v x y).card = m := by
    intro v x y hvx hvy hxy
    have hcard_v : (((G.neighborFinset v).erase x).erase y).card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.symm, (G.mem_neighborFinset _ _).mpr hvy⟩),
        Finset.card_erase_of_mem ((G.mem_neighborFinset _ _).mpr hvx),
        card_neighborFinset_eq_degree, hreg v]
    obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hcard_v
    have hz_mem : z ∈ ((G.neighborFinset v).erase x).erase y := by rw [hz_eq]; simp
    have hzy : z ≠ y := (Finset.mem_erase.mp hz_mem).1
    have hzx : z ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hz_mem).2).1
    have hvz : G.Adj v z := (G.mem_neighborFinset _ _).mp (Finset.mem_erase.mp (Finset.mem_erase.mp hz_mem).2).2
    have hvn : G.neighborFinset v = {x, y, z} := by
      apply (Finset.eq_of_subset_of_card_le _ _).symm
      · intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl <;> exact (G.mem_neighborFinset _ _).mpr (by assumption)
      · rw [card_neighborFinset_eq_degree, hreg v, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hzy.symm]
        · simp [hxy, hzx.symm]
    exact hcom_val v x y z hxy hzx.symm hzy.symm hvn
  -- Pick a vertex a and its 3 neighbors b1, b2, b3
  obtain ⟨b1, b2, b3, h12, h13, h23, han⟩ :=
    Finset.card_eq_three.mp (show (G.neighborFinset a0).card = 3 by rw [card_neighborFinset_eq_degree, hreg a0])
  have ha_b1 : G.Adj a0 b1 := (G.mem_neighborFinset _ _).mp (by rw [han]; simp)
  have ha_b2 : G.Adj a0 b2 := (G.mem_neighborFinset _ _).mp (by rw [han]; simp)
  have ha_b3 : G.Adj a0 b3 := (G.mem_neighborFinset _ _).mp (by rw [han]; simp)
  have hc12_2 := hcom_val a0 b1 b2 b3 h12 h13 h23 han
  have hc13_2 := hpair_com a0 b1 b3 ha_b1 ha_b3 h13
  have hc23_2 := hpair_com a0 b2 b3 ha_b2 ha_b3 h23
  have hc_le2 : (com a0 b1 b2).card ≤ 2 := by
    have hsub : com a0 b1 b2 ⊆ (G.neighborFinset b1).erase a0 := Finset.inter_subset_left
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset _ _).mpr ha_b1.symm),
      card_neighborFinset_eq_degree, hreg b1] at this
    exact this
  have hc_ge1 : 1 ≤ (com a0 b1 b2).card := by omega
  by_cases hc2 : (com a0 b1 b2).card = 2
  · -- K_{3,3} closed 6-vertex component!
    have hcard_er : ∀ b : V, G.Adj a0 b → ((G.neighborFinset b).erase a0).card = 2 := by
      intro b hab
      rw [Finset.card_erase_of_mem ((G.mem_neighborFinset _ _).mpr hab.symm),
        card_neighborFinset_eq_degree, hreg b]
    have heq12 : (G.neighborFinset b1).erase a0 = (G.neighborFinset b2).erase a0 := by
      have h1 : com a0 b1 b2 = (G.neighborFinset b1).erase a0 :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hc2, hcard_er b1 ha_b1])
      have h2 : com a0 b1 b2 = (G.neighborFinset b2).erase a0 :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hc2, hcard_er b2 ha_b2])
      exact h1.symm.trans h2
    have heq13 : (G.neighborFinset b1).erase a0 = (G.neighborFinset b3).erase a0 := by
      have h1 : com a0 b1 b3 = (G.neighborFinset b1).erase a0 :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [show (com a0 b1 b3).card = 2 by omega, hcard_er b1 ha_b1])
      have h2 : com a0 b1 b3 = (G.neighborFinset b3).erase a0 :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [show (com a0 b1 b3).card = 2 by omega, hcard_er b3 ha_b3])
      exact h1.symm.trans h2
    obtain ⟨u, w, huw, hb1_er⟩ := Finset.card_eq_two.mp (hcard_er b1 ha_b1)
    have h_adj_u : G.Adj b1 u ∧ G.Adj b2 u ∧ G.Adj b3 u := by
      have h1 : u ∈ (G.neighborFinset b1).erase a0 := by rw [hb1_er]; simp
      have h2 : u ∈ (G.neighborFinset b2).erase a0 := by rw [← heq12]; exact h1
      have h3 : u ∈ (G.neighborFinset b3).erase a0 := by rw [← heq13]; exact h1
      exact ⟨(G.mem_neighborFinset _ _).mp (Finset.mem_erase.mp h1).2,
             (G.mem_neighborFinset _ _).mp (Finset.mem_erase.mp h2).2,
             (G.mem_neighborFinset _ _).mp (Finset.mem_erase.mp h3).2⟩
    have h_adj_w : G.Adj b1 w ∧ G.Adj b2 w ∧ G.Adj b3 w := by
      have h1 : w ∈ (G.neighborFinset b1).erase a0 := by rw [hb1_er]; simp
      have h2 : w ∈ (G.neighborFinset b2).erase a0 := by rw [← heq12]; exact h1
      have h3 : w ∈ (G.neighborFinset b3).erase a0 := by rw [← heq13]; exact h1
      exact ⟨(G.mem_neighborFinset _ _).mp (Finset.mem_erase.mp h1).2,
             (G.mem_neighborFinset _ _).mp (Finset.mem_erase.mp h2).2,
             (G.mem_neighborFinset _ _).mp (Finset.mem_erase.mp h3).2⟩
    have hu_nbrs : G.neighborFinset u = {b1, b2, b3} := by
      apply (Finset.eq_of_subset_of_card_le _ _).symm
      · intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl
        · exact (G.mem_neighborFinset _ _).mpr h_adj_u.1.symm
        · exact (G.mem_neighborFinset _ _).mpr h_adj_u.2.1.symm
        · exact (G.mem_neighborFinset _ _).mpr h_adj_u.2.2.symm
      · rw [card_neighborFinset_eq_degree, hreg u, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [h23]
        · simp [h12, h13]
    have hw_nbrs : G.neighborFinset w = {b1, b2, b3} := by
      apply (Finset.eq_of_subset_of_card_le _ _).symm
      · intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl
        · exact (G.mem_neighborFinset _ _).mpr h_adj_w.1.symm
        · exact (G.mem_neighborFinset _ _).mpr h_adj_w.2.1.symm
        · exact (G.mem_neighborFinset _ _).mpr h_adj_w.2.2.symm
      · rw [card_neighborFinset_eq_degree, hreg w, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [h23]
        · simp [h12, h13]
    apply not_closed_component G hconn (S := {a0, b1, b2, b3, u, w}) (by simp)
    · have hle6 : ({a0, b1, b2, b3, u, w} : Finset V).card ≤ 6 := by
        calc ({a0, b1, b2, b3, u, w} : Finset V).card
          _ ≤ ({b1, b2, b3, u, w} : Finset V).card + 1 := Finset.card_insert_le _ _
          _ ≤ ({b2, b3, u, w} : Finset V).card + 2 := by have := Finset.card_insert_le b1 ({b2, b3, u, w} : Finset V); omega
          _ ≤ ({b3, u, w} : Finset V).card + 3 := by have := Finset.card_insert_le b2 ({b3, u, w} : Finset V); omega
          _ ≤ ({u, w} : Finset V).card + 4 := by have := Finset.card_insert_le b3 ({u, w} : Finset V); omega
          _ ≤ ({w} : Finset V).card + 5 := by have := Finset.card_insert_le u ({w} : Finset V); omega
          _ = 6 := by simp
      omega
    · intro v hv y hvy
      have hy_mem : y ∈ G.neighborFinset v := (G.mem_neighborFinset _ _).mpr hvy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
      rcases hv with hv | hv | hv | hv | hv | hv
      · rw [hv, han] at hy_mem; simp only [Finset.mem_insert, Finset.mem_singleton] at hy_mem
        rcases hy_mem with rfl | rfl | rfl <;> simp
      · by_cases hya : y = a0
        · exact Or.inl hya
        · rw [hv] at hy_mem
          have : y ∈ (G.neighborFinset b1).erase a0 := Finset.mem_erase.mpr ⟨hya, hy_mem⟩
          rw [hb1_er] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl <;> simp
      · by_cases hya : y = a0
        · exact Or.inl hya
        · rw [hv] at hy_mem
          have : y ∈ (G.neighborFinset b2).erase a0 := Finset.mem_erase.mpr ⟨hya, hy_mem⟩
          rw [← heq12, hb1_er] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl <;> simp
      · by_cases hya : y = a0
        · exact Or.inl hya
        · rw [hv] at hy_mem
          have : y ∈ (G.neighborFinset b3).erase a0 := Finset.mem_erase.mpr ⟨hya, hy_mem⟩
          rw [← heq13, hb1_er] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with rfl | rfl <;> simp
      · rw [hv, hu_nbrs] at hy_mem; simp only [Finset.mem_insert, Finset.mem_singleton] at hy_mem
        rcases hy_mem with rfl | rfl | rfl <;> simp
      · rw [hv, hw_nbrs] at hy_mem; simp only [Finset.mem_insert, Finset.mem_singleton] at hy_mem
        rcases hy_mem with rfl | rfl | rfl <;> simp
  · -- c = 1 (m = 2) case!
    have hm2 : m = 2 := by omega
    have hcom1 : ∀ v x y : V, G.Adj v x → G.Adj v y → x ≠ y → (com v x y).card = 1 := by
      intro v x y hvx hvy hxy; have := hpair_com v x y hvx hvy hxy; omega
    obtain ⟨u12, hu12_eq⟩ := Finset.card_eq_one.mp (hcom1 a0 b1 b2 ha_b1 ha_b2 h12)
    obtain ⟨u13, hu13_eq⟩ := Finset.card_eq_one.mp (hcom1 a0 b1 b3 ha_b1 ha_b3 h13)
    obtain ⟨u23, hu23_eq⟩ := Finset.card_eq_one.mp (hcom1 a0 b2 b3 ha_b2 ha_b3 h23)
    have unpack_com : ∀ {v x y u : V}, com v x y = {u} → u ≠ v ∧ G.Adj x u ∧ G.Adj y u := by
      intro v x y u h
      have hu : u ∈ com v x y := by rw [h]; simp
      simp only [com, Finset.mem_inter, Finset.mem_erase, G.mem_neighborFinset] at hu
      exact ⟨hu.1.1, hu.1.2, hu.2.2⟩
    obtain ⟨hu12_a, hb1_u12, hb2_u12⟩ := unpack_com hu12_eq
    obtain ⟨hu13_a, hb1_u13, hb3_u13⟩ := unpack_com hu13_eq
    obtain ⟨hu23_a, hb2_u23, hb3_u23⟩ := unpack_com hu23_eq
    -- Helper: if u12 = u13, then b1's 3rd neighbor w1 shares a neighbor with a0 other than b1, contradicting com=1!
    have no_eq_u : ∀ (x y z u : V), G.Adj a0 x → G.Adj a0 y → G.Adj a0 z →
        x ≠ y → x ≠ z → y ≠ z → G.neighborFinset a0 = {x, y, z} →
        u ≠ a0 → G.Adj x u → G.Adj y u → G.Adj z u → False := by
      intro x y z u hax hay haz hxy hxz hyz ha_xyz hua hxu hyu hzu
      have hcard_x : (((G.neighborFinset x).erase a0).erase u).card = 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hua, (G.mem_neighborFinset _ _).mpr hxu⟩),
          Finset.card_erase_of_mem ((G.mem_neighborFinset _ _).mpr hax.symm),
          card_neighborFinset_eq_degree, hreg x]
      obtain ⟨w1, hw1_eq⟩ := Finset.card_eq_one.mp hcard_x
      have hw1_mem : w1 ∈ ((G.neighborFinset x).erase a0).erase u := by rw [hw1_eq]; simp
      have hw1_u : w1 ≠ u := (Finset.mem_erase.mp hw1_mem).1
      have hw1_a : w1 ≠ a0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hw1_mem).2).1
      have hxw1 : G.Adj x w1 := (G.mem_neighborFinset _ _).mp (Finset.mem_erase.mp (Finset.mem_erase.mp hw1_mem).2).2
      obtain ⟨b', hb'_eq⟩ := Finset.card_eq_one.mp (hcom1 x a0 w1 hax.symm hxw1 hw1_a.symm)
      obtain ⟨hb'_x, ha_b', hw1_b'⟩ := unpack_com hb'_eq
      have hb'_in : b' ∈ ({x, y, z} : Finset V) := by rw [← ha_xyz]; exact (G.mem_neighborFinset _ _).mpr ha_b'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb'_in
      rcases hb'_in with hb' | hb' | hb'
      · exact hb'_x hb'
      · rw [hb'] at hw1_b'
        have h2 : ({u, w1} : Finset V) ⊆ com a0 x y := by
          intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl
          · simp only [com, Finset.mem_inter, Finset.mem_erase, G.mem_neighborFinset]; exact ⟨⟨hua, hxu⟩, ⟨hua, hyu⟩⟩
          · simp only [com, Finset.mem_inter, Finset.mem_erase, G.mem_neighborFinset]; exact ⟨⟨hw1_a, hxw1⟩, ⟨hw1_a, hw1_b'.symm⟩⟩
        have hc2 := Finset.card_le_card h2
        rw [Finset.card_pair hw1_u.symm, hcom1 a0 x y hax hay hxy] at hc2
        omega
      · rw [hb'] at hw1_b'
        have h2 : ({u, w1} : Finset V) ⊆ com a0 x z := by
          intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl
          · simp only [com, Finset.mem_inter, Finset.mem_erase, G.mem_neighborFinset]; exact ⟨⟨hua, hxu⟩, ⟨hua, hzu⟩⟩
          · simp only [com, Finset.mem_inter, Finset.mem_erase, G.mem_neighborFinset]; exact ⟨⟨hw1_a, hxw1⟩, ⟨hw1_a, hw1_b'.symm⟩⟩
        have hc2 := Finset.card_le_card h2
        rw [Finset.card_pair hw1_u.symm, hcom1 a0 x z hax haz hxz] at hc2
        omega
    have hu12_13 : u12 ≠ u13 := by
      intro h; subst h; exact no_eq_u b1 b2 b3 u12 ha_b1 ha_b2 ha_b3 h12 h13 h23 han hu12_a hb1_u12 hb2_u12 hb3_u13
    have hu12_23 : u12 ≠ u23 := by
      intro h; subst h
      have han2 : G.neighborFinset a0 = {b2, b1, b3} := by
        rw [han]; ext w; simp only [Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl <;> simp⟩
      exact no_eq_u b2 b1 b3 u12 ha_b2 ha_b1 ha_b3 h12.symm h23 h13 han2 hu12_a hb2_u12 hb1_u12 hb3_u23
    have hu13_23 : u13 ≠ u23 := by
      intro h; subst h
      have han3 : G.neighborFinset a0 = {b3, b1, b2} := by
        rw [han]; ext w; simp only [Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl <;> simp⟩
      exact no_eq_u b3 b1 b2 u13 ha_b3 ha_b1 ha_b2 h13.symm h23.symm h12 han3 hu13_a hb3_u13 hb1_u13 hb2_u23
    -- Exact neighbor sets of b1, b2, b3
    have hb1_n : G.neighborFinset b1 = {a0, u12, u13} := by
      apply (Finset.eq_of_subset_of_card_le _ _).symm
      · intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl
        · exact (G.mem_neighborFinset _ _).mpr ha_b1.symm
        · exact (G.mem_neighborFinset _ _).mpr hb1_u12
        · exact (G.mem_neighborFinset _ _).mpr hb1_u13
      · rw [card_neighborFinset_eq_degree, hreg b1, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hu12_13]
        · simp [hu12_a.symm, hu13_a.symm]
    have hb2_n : G.neighborFinset b2 = {a0, u12, u23} := by
      apply (Finset.eq_of_subset_of_card_le _ _).symm
      · intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl
        · exact (G.mem_neighborFinset _ _).mpr ha_b2.symm
        · exact (G.mem_neighborFinset _ _).mpr hb2_u12
        · exact (G.mem_neighborFinset _ _).mpr hb2_u23
      · rw [card_neighborFinset_eq_degree, hreg b2, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hu12_23]
        · simp [hu12_a.symm, hu23_a.symm]
    have hb3_n : G.neighborFinset b3 = {a0, u13, u23} := by
      apply (Finset.eq_of_subset_of_card_le _ _).symm
      · intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl
        · exact (G.mem_neighborFinset _ _).mpr ha_b3.symm
        · exact (G.mem_neighborFinset _ _).mpr hb3_u13
        · exact (G.mem_neighborFinset _ _).mpr hb3_u23
      · rw [card_neighborFinset_eq_degree, hreg b3, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hu13_23]
        · simp [hu13_a.symm, hu23_a.symm]
    -- Apply com = 1 to (b1, u12, u13) to get w; then (b2, u12, u23) gives w' = w!
    obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp (hcom1 b1 u12 u13 hb1_u12 hb1_u13 hu12_13)
    obtain ⟨hw_b1, hu12_w, hu13_w⟩ := unpack_com hw_eq
    have hw_b2 : w ≠ b2 := by
      intro h; subst h
      have : u13 ∈ ({a0, u12, u23} : Finset V) := by rw [← hb2_n]; exact (G.mem_neighborFinset _ _).mpr hu13_w.symm
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl | rfl
      · exact hu13_a rfl
      · exact hu12_13.symm rfl
      · exact hu13_23 rfl
    have hu12_n : G.neighborFinset u12 = {b1, b2, w} := by
      apply (Finset.eq_of_subset_of_card_le _ _).symm
      · intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl
        · exact (G.mem_neighborFinset _ _).mpr hb1_u12.symm
        · exact (G.mem_neighborFinset _ _).mpr hb2_u12.symm
        · exact (G.mem_neighborFinset _ _).mpr hu12_w
      · rw [card_neighborFinset_eq_degree, hreg u12, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hw_b2.symm]
        · simp [h12, hw_b1.symm]
    obtain ⟨w', hw'_eq⟩ := Finset.card_eq_one.mp (hcom1 b2 u12 u23 hb2_u12 hb2_u23 hu12_23)
    obtain ⟨hw'_b2, hu12_w', hu23_w'⟩ := unpack_com hw'_eq
    have hw'_in : w' ∈ ({b1, b2, w} : Finset V) := by rw [← hu12_n]; exact (G.mem_neighborFinset _ _).mpr hu12_w'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw'_in
    have hu23_w : G.Adj u23 w := by
      rcases hw'_in with rfl | rfl | rfl
      · exfalso
        have : u23 ∈ ({a0, u12, u13} : Finset V) := by rw [← hb1_n]; exact (G.mem_neighborFinset _ _).mpr hu23_w'.symm
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl | rfl
        · exact hu23_a rfl
        · exact hu12_23.symm rfl
        · exact hu13_23.symm rfl
      · exact False.elim (hw'_b2 rfl)
      · exact hu23_w'
    have hw_b3 : w ≠ b3 := by
      intro h; subst h
      have : u12 ∈ ({a0, u13, u23} : Finset V) := by rw [← hb3_n]; exact (G.mem_neighborFinset _ _).mpr hu12_w.symm
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl | rfl
      · exact hu12_a rfl
      · exact hu12_13 rfl
      · exact hu12_23 rfl
    have hu13_n : G.neighborFinset u13 = {b1, b3, w} := by
      apply (Finset.eq_of_subset_of_card_le _ _).symm
      · intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl
        · exact (G.mem_neighborFinset _ _).mpr hb1_u13.symm
        · exact (G.mem_neighborFinset _ _).mpr hb3_u13.symm
        · exact (G.mem_neighborFinset _ _).mpr hu13_w
      · rw [card_neighborFinset_eq_degree, hreg u13, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hw_b3.symm]
        · simp [h13, hw_b1.symm]
    have hu23_n : G.neighborFinset u23 = {b2, b3, w} := by
      apply (Finset.eq_of_subset_of_card_le _ _).symm
      · intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl
        · exact (G.mem_neighborFinset _ _).mpr hb2_u23.symm
        · exact (G.mem_neighborFinset _ _).mpr hb3_u23.symm
        · exact (G.mem_neighborFinset _ _).mpr hu23_w
      · rw [card_neighborFinset_eq_degree, hreg u23, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hw_b3.symm]
        · simp [h23, hw_b2.symm]
    have hw_n : G.neighborFinset w = {u12, u13, u23} := by
      apply (Finset.eq_of_subset_of_card_le _ _).symm
      · intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl
        · exact (G.mem_neighborFinset _ _).mpr hu12_w.symm
        · exact (G.mem_neighborFinset _ _).mpr hu13_w.symm
        · exact (G.mem_neighborFinset _ _).mpr hu23_w.symm
      · rw [card_neighborFinset_eq_degree, hreg w, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hu13_23]
        · simp [hu12_13, hu12_23]
    -- Q_3 closed 8-vertex component!
    apply not_closed_component G hconn (S := {a0, b1, b2, b3, u12, u13, u23, w}) (by simp)
    · have hle8 : ({a0, b1, b2, b3, u12, u13, u23, w} : Finset V).card ≤ 8 := by
        have h1 := Finset.card_insert_le a0 ({b1, b2, b3, u12, u13, u23, w} : Finset V)
        have h2 := Finset.card_insert_le b1 ({b2, b3, u12, u13, u23, w} : Finset V)
        have h3 := Finset.card_insert_le b2 ({b3, u12, u13, u23, w} : Finset V)
        have h4 := Finset.card_insert_le b3 ({u12, u13, u23, w} : Finset V)
        have h5 := Finset.card_insert_le u12 ({u13, u23, w} : Finset V)
        have h6 := Finset.card_insert_le u13 ({u23, w} : Finset V)
        have h7 := Finset.card_insert_le u23 ({w} : Finset V)
        have h8 : ({w} : Finset V).card = 1 := Finset.card_singleton w
        omega
      omega
    · intro v hv y hvy
      have hy_mem : y ∈ G.neighborFinset v := (G.mem_neighborFinset _ _).mpr hvy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
      rcases hv with hv | hv | hv | hv | hv | hv | hv | hv
      · rw [hv, han] at hy_mem; simp only [Finset.mem_insert, Finset.mem_singleton] at hy_mem; rcases hy_mem with rfl | rfl | rfl <;> simp
      · rw [hv, hb1_n] at hy_mem; simp only [Finset.mem_insert, Finset.mem_singleton] at hy_mem; rcases hy_mem with rfl | rfl | rfl <;> simp
      · rw [hv, hb2_n] at hy_mem; simp only [Finset.mem_insert, Finset.mem_singleton] at hy_mem; rcases hy_mem with rfl | rfl | rfl <;> simp
      · rw [hv, hb3_n] at hy_mem; simp only [Finset.mem_insert, Finset.mem_singleton] at hy_mem; rcases hy_mem with rfl | rfl | rfl <;> simp
      · rw [hv, hu12_n] at hy_mem; simp only [Finset.mem_insert, Finset.mem_singleton] at hy_mem; rcases hy_mem with rfl | rfl | rfl <;> simp
      · rw [hv, hu13_n] at hy_mem; simp only [Finset.mem_insert, Finset.mem_singleton] at hy_mem; rcases hy_mem with rfl | rfl | rfl <;> simp
      · rw [hv, hu23_n] at hy_mem; simp only [Finset.mem_insert, Finset.mem_singleton] at hy_mem; rcases hy_mem with rfl | rfl | rfl <;> simp
      · rw [hv, hw_n] at hy_mem; simp only [Finset.mem_insert, Finset.mem_singleton] at hy_mem; rcases hy_mem with rfl | rfl | rfl <;> simp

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

private lemma petersen_ham_path {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard : Fintype.card V = 10) (hconn : G.Connected) (hreg : ∀ v, G.degree v = 3)
    (hno4 : ∀ a x b y, G.Adj a x → G.Adj x b → G.Adj b y → G.Adj y a → a = b ∨ x = y)
    (hno3 : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) :
    ∃ (a b : V) (p : G.Walk a b), p.IsHamiltonian := by
  obtain ⟨v0⟩ := hconn.nonempty
  obtain ⟨a1, a2, a3, ha12, ha13, ha23, heq0⟩ :=
    Finset.card_eq_three.mp (show (G.neighborFinset v0).card = 3 by rw [card_neighborFinset_eq_degree, hreg v0])
  have hv_a1 : G.Adj v0 a1 := (G.mem_neighborFinset v0 a1).mp (by rw [heq0]; simp)
  have hv_a2 : G.Adj v0 a2 := (G.mem_neighborFinset v0 a2).mp (by rw [heq0]; simp)
  have hv_a3 : G.Adj v0 a3 := (G.mem_neighborFinset v0 a3).mp (by rw [heq0]; simp)
  have hcard1 : ((G.neighborFinset a1).erase v0).card = 2 := by
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset a1 v0).mpr hv_a1.symm), card_neighborFinset_eq_degree, hreg a1]
  have hcard2 : ((G.neighborFinset a2).erase v0).card = 2 := by
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset a2 v0).mpr hv_a2.symm), card_neighborFinset_eq_degree, hreg a2]
  have hcard3 : ((G.neighborFinset a3).erase v0).card = 2 := by
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset a3 v0).mpr hv_a3.symm), card_neighborFinset_eq_degree, hreg a3]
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
    intro a a' b h1 h2 h3 h; subst h; exact hno3 v0 a a' h1 h3 h2.symm
  have ne_bb_diff : ∀ {a a' b b' : V}, G.Adj v0 a → G.Adj v0 a' → a ≠ a' →
      G.Adj a b → G.Adj a' b' → b ≠ v0 → b ≠ b' := by
    intro a a' b b' h1 h2 haa' h3 h4 hbv0 h; subst h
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
  let L0 : List V := [v0, a1, a2, a3, b11, b12, b21, b22, b31, b32]
  have hU_univ : L0.toFinset = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [List.toFinset_card_of_nodup h10_nodup, hcard]; rfl)
  have hcov1 : ∀ w : V, w ∈ ({v0, a1, a2, a3, b11, b12, b21, b22, b31, b32} : Finset V) := by
    intro w; have hw : w ∈ L0.toFinset := by rw [hU_univ]; exact Finset.mem_univ w
    simpa [L0] using List.mem_toFinset.mp hw
  have hb11_nbr := has_neighbors_in_other_layers G hreg hno4 hno3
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
    simp only [Finset.mem_insert, Finset.mem_singleton] at this; rcases this with rfl | rfl <;> assumption
  have hx'_v0 : x' ≠ v0 := by
    have : x' ∈ ({b21, b22} : Finset V) := by rw [← hpair_x]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at this; rcases this with rfl | rfl <;> assumption
  have hy_v0 : y ≠ v0 := by
    have : y ∈ ({b31, b32} : Finset V) := by rw [← hpair_y]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at this; rcases this with rfl | rfl <;> assumption
  have hy'_v0 : y' ≠ v0 := by
    have : y' ∈ ({b31, b32} : Finset V) := by rw [← hpair_y]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at this; rcases this with rfl | rfl <;> assumption
  have hcov_xy : ∀ w : V, w ∈ ({v0, a1, a2, a3, b11, b12, x, x', y, y'} : Finset V) := by
    intro w; have hw := hcov1 w
    have hx_mem : ∀ z : V, z = b21 ∨ z = b22 → z = x ∨ z = x' := by
      intro z hz; have h1 : z ∈ ({b21, b22} : Finset V) := by simpa using hz
      rw [← hpair_x] at h1; simpa using h1
    have hy_mem : ∀ z : V, z = b31 ∨ z = b32 → z = y ∨ z = y' := by
      intro z hz; have h1 : z ∈ ({b31, b32} : Finset V) := by simpa using hz
      rw [← hpair_y] at h1; simpa using h1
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
    intro w; have hw := hcov_xy w
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have hb12_nbr := has_neighbors_in_other_layers G hreg hno4 hno3
    hv_a1 hv_a2 hv_a3 ha1_b12 ha1_b11 ha2_x ha2_x' ha3_y ha3_y'
    ha12 ha13 hb12_v0 (ne_ab_diff hv_a1 hv_a2 ha1_b12).symm (ne_ab_diff hv_a1 hv_a3 ha1_b12).symm
    hxx' hyy' hcov_b12
  have hb12_x' : G.Adj b12 x' := by
    rcases hb12_nbr.1 with h | h
    · exfalso; rcases hno4 a1 b11 x b12 ha1_b11 hb11_x h.symm ha1_b12.symm with h' | h'
      · exact ne_ab_diff hv_a2 hv_a1 ha2_x h'
      · exact hb1 h'
    · exact h
  have hb12_y' : G.Adj b12 y' := by
    rcases hb12_nbr.2 with h | h
    · exfalso; rcases hno4 a1 b11 y b12 ha1_b11 hb11_y h.symm ha1_b12.symm with h' | h'
      · exact ne_ab_diff hv_a3 hv_a1 ha3_y h'
      · exact hb1 h'
    · exact h
  have hcov_x : ∀ w : V, w ∈ ({v0, a2, a1, a3, x, x', b11, b12, y, y'} : Finset V) := by
    intro w; have hw := hcov_xy w
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have hx_nbr := has_neighbors_in_other_layers G hreg hno4 hno3
    hv_a2 hv_a1 hv_a3 ha2_x ha2_x' ha1_b11 ha1_b12 ha3_y ha3_y'
    ha12.symm ha23 hx_v0 (ne_ab_diff hv_a2 hv_a1 ha2_x).symm (ne_ab_diff hv_a2 hv_a3 ha2_x).symm
    hb1 hyy' hcov_x
  have hx_y' : G.Adj x y' := by
    rcases hx_nbr.2 with h | h
    · exact False.elim (hno3 b11 x y hb11_x h hb11_y.symm)
    · exact h
  -- Hamiltonian path of length 10: [a3, y, b11, a1, v0, a2, x', b12, y', x]
  let P : List V := [a3, y, b11, a1, v0, a2, x', b12, y', x]
  have hP_nd : P.Nodup := by
    simp only [P, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    refine ⟨⟨ne_ab_same ha3_y, ne_ab_diff hv_a1 hv_a3 ha1_b11, ha13.symm, (ne_va hv_a3).symm, ha23.symm,
        ne_ab_diff hv_a2 hv_a3 ha2_x', ne_ab_diff hv_a1 hv_a3 ha1_b12, ne_ab_same ha3_y', ne_ab_diff hv_a2 hv_a3 ha2_x⟩,
      ⟨(ne_bb_diff hv_a1 hv_a3 ha13 ha1_b11 ha3_y hb11_v0).symm, (ne_ab_diff hv_a3 hv_a1 ha3_y).symm, hy_v0,
        (ne_ab_diff hv_a3 hv_a2 ha3_y).symm, (ne_bb_diff hv_a2 hv_a3 ha23 ha2_x' ha3_y hx'_v0).symm,
        (ne_bb_diff hv_a1 hv_a3 ha13 ha1_b12 ha3_y hb12_v0).symm, hyy',
        (ne_bb_diff hv_a2 hv_a3 ha23 ha2_x ha3_y hx_v0).symm⟩,
      ⟨(ne_ab_same ha1_b11).symm, hb11_v0, (ne_ab_diff hv_a1 hv_a2 ha1_b11).symm,
        ne_bb_diff hv_a1 hv_a2 ha12 ha1_b11 ha2_x' hb11_v0, hb1,
        ne_bb_diff hv_a1 hv_a3 ha13 ha1_b11 ha3_y' hb11_v0,
        ne_bb_diff hv_a1 hv_a2 ha12 ha1_b11 ha2_x hb11_v0⟩,
      ⟨(ne_va hv_a1).symm, ha12, ne_ab_diff hv_a2 hv_a1 ha2_x', ne_ab_same ha1_b12,
        ne_ab_diff hv_a3 hv_a1 ha3_y', ne_ab_diff hv_a2 hv_a1 ha2_x⟩,
      ⟨ne_va hv_a2, hx'_v0.symm, hb12_v0.symm, hy'_v0.symm, hx_v0.symm⟩,
      ⟨ne_ab_same ha2_x', ne_ab_diff hv_a1 hv_a2 ha1_b12, ne_ab_diff hv_a3 hv_a2 ha3_y', ne_ab_same ha2_x⟩,
      ⟨(ne_bb_diff hv_a1 hv_a2 ha12 ha1_b12 ha2_x' hb12_v0).symm,
        ne_bb_diff hv_a2 hv_a3 ha23 ha2_x' ha3_y' hx'_v0, hxx'.symm⟩,
      ⟨ne_bb_diff hv_a1 hv_a3 ha13 ha1_b12 ha3_y' hb12_v0,
        ne_bb_diff hv_a1 hv_a2 ha12 ha1_b12 ha2_x hb12_v0⟩,
      (ne_bb_diff hv_a2 hv_a3 ha23 ha2_x ha3_y' hx_v0).symm⟩
  have hP_ch : IsAdjChain G P := by
    intro i hi
    have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by
      simp [P] at hi; omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ha3_y
    · exact hb11_y.symm
    · exact ha1_b11.symm
    · exact hv_a1.symm
    · exact hv_a2
    · exact ha2_x'
    · exact hb12_x'.symm
    · exact hb12_y'
    · exact hx_y'.symm
  exact ham_of_list G hP_nd (by simp [P]) hP_ch (by simp [P, hcard])

end OMA.P_VT_R4_H1_H1

theorem OMA.solution :
    OMA.R_opg_hamiltonian_paths_and_cycles_in_vertex_transitive_graphs_R1_H2_R4_H1_R1.H1 := by
  intro V _ _ G hle hge hnp hconn hvt _hmin het
  classical
  have hcard_cases : Fintype.card V = 4 ∨ Fintype.card V = 6 ∨ Fintype.card V = 8 ∨
      Fintype.card V = 9 ∨ Fintype.card V = 10 := by
    have h0 : Fintype.card V = 3 ∨ Fintype.card V = 4 ∨ Fintype.card V = 5 ∨
        Fintype.card V = 6 ∨ Fintype.card V = 7 ∨ Fintype.card V = 8 ∨
        Fintype.card V = 9 ∨ Fintype.card V = 10 := by omega
    rcases h0 with h | h | h | h | h | h | h | h
    · exfalso; rw [h] at hnp; exact hnp (by decide)
    · exact Or.inl h
    · exfalso; rw [h] at hnp; exact hnp (by decide)
    · exact Or.inr (Or.inl h)
    · exfalso; rw [h] at hnp; exact hnp (by decide)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  obtain ⟨v0⟩ := hconn.nonempty
  let d := G.degree v0
  have hreg : ∀ v : V, G.degree v = d := by
    intro v
    obtain ⟨f, hf⟩ := hvt v0 v
    rw [← hf, f.degree_eq v0]
  have hcard4 : 4 ≤ Fintype.card V := by rcases hcard_cases with h | h | h | h | h <;> omega
  have hd_ge2 : 2 ≤ d := by
    by_contra hlt2
    have h01 : d = 0 ∨ d = 1 := by omega
    rcases h01 with hd0 | hd1
    · exact OMA.P_VT_R4_H1_H1.not_closed_component G hconn (S := {v0}) (by simp) (by simp; omega)
        (fun x hx y hxy => by
          have : 0 < (G.neighborFinset x).card := Finset.card_pos.mpr ⟨y, (G.mem_neighborFinset _ _).mpr hxy⟩
          rw [card_neighborFinset_eq_degree, hreg x, hd0] at this; omega)
    · obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp (show (G.neighborFinset v0).card = 1 by
        rw [card_neighborFinset_eq_degree, hreg v0, hd1])
      have hv_u : G.Adj v0 u := (G.mem_neighborFinset _ _).mp (by rw [hu_eq]; simp)
      have hu_nbr : G.neighborFinset u = {v0} := by
        apply (Finset.eq_of_subset_of_card_le _ _).symm
        · intro w hw; simp only [Finset.mem_singleton] at hw; subst hw; exact (G.mem_neighborFinset _ _).mpr hv_u.symm
        · rw [card_neighborFinset_eq_degree, hreg u, hd1, Finset.card_singleton]
      exact OMA.P_VT_R4_H1_H1.not_closed_component G hconn (S := {v0, u}) (by simp)
        (by have := Finset.card_insert_le v0 ({u} : Finset V); simp at *; omega)
        (fun x hx y hxy => by
          have hym : y ∈ G.neighborFinset x := (G.mem_neighborFinset _ _).mpr hxy
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl
          · rw [hu_eq, Finset.mem_singleton] at hym; exact Or.inr hym
          · rw [hu_nbr, Finset.mem_singleton] at hym; exact Or.inl hym)
  by_cases hdirac : d = 2 ∨ Fintype.card V - 1 ≤ 2 * d
  · exact OMA.P_VT_R4_H1_H1.exists_ham_path_of_regular G hconn hreg hd_ge2 hdirac
  · -- Remaining cases: (n=8, d=3), (n=10, d=4), (n=10, d=3)!
    have heven_prod : Even (Fintype.card V * d) := by
      have hsum := G.sum_degrees_eq_twice_card_edges
      have hconst : ∑ v : V, G.degree v = Fintype.card V * d := by simp [hreg]
      rw [hconst] at hsum
      exact ⟨G.edgeFinset.card, by omega⟩
    rcases hcard_cases with h4 | h6 | h8 | h9 | h10
    · omega
    · omega
    · have hd3 : d = 3 := by omega
      exact OMA.P_VT_R4_H1_H1.exists_ham_path_of_two_d_plus_two G hconn hreg (Or.inl hd3) (by omega)
    · obtain ⟨k, hk⟩ := heven_prod; rw [h9] at hk; omega
    · have hd34 : d = 3 ∨ d = 4 := by omega
      rcases hd34 with hd3 | hd4
      · have hreg3 : ∀ v : V, G.degree v = 3 := fun v => (hreg v).trans hd3
        have hno3 := OMA.P_VT_R4_H1_H1.no_triangle_of_et_cubic_10 G h10 hconn hreg3 het
        have hno4 := OMA.P_VT_R4_H1_H1.no_four_cycle_of_et_cubic_10 G h10 hconn hreg3 het hno3
        exact OMA.P_VT_R4_H1_H1.petersen_ham_path G h10 hconn hreg3 hno4 hno3
      · exact OMA.P_VT_R4_H1_H1.exists_ham_path_of_two_d_plus_two G hconn hreg (Or.inr hd4) (by omega)
