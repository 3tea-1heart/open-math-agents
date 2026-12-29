import OMAReductions.R_opg_uniquely_hamiltonian_graphs_R1_H3_R1_H1_R1_H2_R1

-- Step opg-uniquely-hamiltonian-graphs.R1.H3.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction opg-uniquely-hamiltonian-graphs.R1.H3.R1.H1.R1.H2.R1
-- Credit: @benfavre

open SimpleGraph OMA.S_opg_uniquely_hamiltonian_graphs
open scoped Classical

section HelperLemmas

private lemma mem_edges_iff_exists_getVert {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (e : Sym2 V) :
    e ∈ p.edges ↔ ∃ i : Fin p.length, e = s(p.getVert i.val, p.getVert (i.val + 1)) := by
  induction p with
  | nil =>
    simp
  | @cons a b c h q ih =>
    simp only [Walk.edges_cons, List.mem_cons, ih, Walk.length_cons]
    constructor
    · rintro (rfl | ⟨i, rfl⟩)
      · exact ⟨⟨0, Nat.succ_pos _⟩, by simp⟩
      · exact ⟨i.succ, by simp⟩
    · rintro ⟨i, rfl⟩
      refine Fin.cases ?_ ?_ i
      · left; simp
      · intro j; right; exact ⟨j, by simp⟩

private lemma getVert_succ_eq_support_tail {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (i : ℕ) (hi : i < p.length) :
    p.getVert (i + 1) = p.support.tail[i]'(by simp [hi]) := by
  have h1 : p.getVert (i + 1) = p.support[i + 1]'(by simp; omega) :=
    Walk.getVert_eq_support_getElem p (by omega)
  rw [h1]
  cases p with
  | nil => simp at hi
  | cons h q => simp

private def walkGraph {V : Type*} {G : SimpleGraph V} {v : V} (c : G.Walk v v) :
    SimpleGraph V where
  Adj x y := s(x, y) ∈ c.edges
  symm := ⟨fun _ _ h => by simpa [Sym2.eq_swap] using h⟩
  loopless := ⟨fun x h => by
    have he : s(x, x) ∈ G.edgeSet := c.edges_subset_edgeSet h
    exact G.loopless.irrefl x he⟩

private lemma walkGraph_le {V : Type*} {G : SimpleGraph V} {v : V} (c : G.Walk v v) :
    walkGraph c ≤ G := by
  intro x y h
  exact c.edges_subset_edgeSet h

private lemma walkGraph_connected {V : Type*} [Fintype V] {G : SimpleGraph V} {v : V}
    (c : G.Walk v v) (hham : ∀ w, w ∈ c.support) :
    (walkGraph c).Connected := by
  have hreach : ∀ {a b : V} (p : G.Walk a b),
      (∀ e ∈ p.edges, e ∈ c.edges) → (walkGraph c).Reachable a b := by
    intro a b p hp
    induction p with
    | nil => exact Reachable.refl _
    | @cons x y z h q ih =>
      have hadj : (walkGraph c).Adj x y := hp s(x, y) (by simp)
      exact hadj.reachable.trans (ih (fun e he => hp e (by simp [he])))
  have hv : ∀ w : V, (walkGraph c).Reachable v w := by
    intro w
    have hw : w ∈ c.support := hham w
    let p := c.takeUntil w hw
    have hp : ∀ e ∈ p.edges, e ∈ c.edges := by
      intro e he
      have hspec := Walk.take_spec c hw
      rw [← hspec, Walk.edges_append]
      exact List.mem_append_left _ he
    exact hreach p hp
  have : Nonempty V := ⟨v⟩
  refine ⟨?_⟩
  intro x y
  exact (hv x).symm.trans (hv y)

private lemma walkGraph_degree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v : V}
    (c : G.Walk v v) (hc : IsHamiltonCycle G c) (h3 : 3 ≤ Fintype.card V) :
    ∀ u : V, (walkGraph c).degree u = 2 := by
  have hne : c ≠ Walk.nil := hc.1.ne_nil
  have hlen_pos : 0 < c.length := by
    cases c with
    | nil => exact (hne rfl).elim
    | cons _ _ => simp
  have hv_tail : v ∈ c.support.tail := by
    have hlast : c.getVert c.length = v := Walk.getVert_length c
    have hget := getVert_succ_eq_support_tail c (c.length - 1) (by omega)
    rw [Nat.sub_add_cancel hlen_pos, hlast] at hget
    exact Eq.mp (congrArg (· ∈ c.support.tail) hget.symm) (List.getElem_mem _)
  have hall_tail : ∀ w : V, w ∈ c.support.tail := by
    intro w
    have hw := hc.2 w
    cases c with
    | nil => exact (hne rfl).elim
    | cons h q =>
      simp only [Walk.support_cons, List.mem_cons] at hw
      rcases hw with rfl | hw
      · exact hv_tail
      · exact hw
  have hnodup : c.support.tail.Nodup := hc.1.support_nodup
  have htail_len : c.support.tail.length = c.length := by simp
  have hcard_eq : c.length = Fintype.card V := by
    have h1 : c.support.tail.toFinset = Finset.univ := by
      ext w; simp [hall_tail w]
    have h2 := List.toFinset_card_of_nodup hnodup
    rw [h1, Finset.card_univ] at h2
    simpa using h2.symm
  set n := c.length with hn_def
  have hn3 : 3 ≤ n := by omega
  let f : Fin n → V := fun i => c.getVert i.val
  have hf_inj : Function.Injective f := by
    intro i j hij
    have hget : ∀ k : Fin n, f k = c.support.tail[(k.val + n - 1) % n]'(by rw [htail_len]; exact Nat.mod_lt _ (by omega)) := by
      intro k
      by_cases hk0 : k.val = 0
      · have hmod : (k.val + n - 1) % n = n - 1 := by
          rw [hk0, zero_add, Nat.mod_eq_of_lt (by omega)]
        simp only [f, hk0, Walk.getVert_zero]
        have hlast := getVert_succ_eq_support_tail c (n - 1) (by omega)
        rw [Nat.sub_add_cancel (by omega), Walk.getVert_length] at hlast
        have hmod' : (0 + n - 1) % n = n - 1 := by
          rw [zero_add, Nat.mod_eq_of_lt (by omega)]
        simpa [hmod'] using hlast
      · have hmod : (k.val + n - 1) % n = k.val - 1 := by
          have : k.val + n - 1 = (k.val - 1) + n := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        simp only [f, hmod]
        have hstep := getVert_succ_eq_support_tail c (k.val - 1) (by omega)
        rw [Nat.sub_add_cancel (by omega)] at hstep
        exact hstep
    rw [hget i, hget j] at hij
    have heq_idx : (i.val + n - 1) % n = (j.val + n - 1) % n :=
      (List.Nodup.getElem_inj_iff hnodup).mp hij
    have hi_lt : i.val < n := i.isLt
    have hj_lt : j.val < n := j.isLt
    apply Fin.ext
    by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
    · omega
    · have h1 : (i.val + n - 1) % n = n - 1 := by
        rw [hi0, zero_add, Nat.mod_eq_of_lt (by omega)]
      have h2 : (j.val + n - 1) % n = j.val - 1 := by
        have : j.val + n - 1 = (j.val - 1) + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
    · have h1 : (i.val + n - 1) % n = i.val - 1 := by
        have : i.val + n - 1 = (i.val - 1) + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have h2 : (j.val + n - 1) % n = n - 1 := by
        rw [hj0, zero_add, Nat.mod_eq_of_lt (by omega)]
      omega
    · have h1 : (i.val + n - 1) % n = i.val - 1 := by
        have : i.val + n - 1 = (i.val - 1) + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have h2 : (j.val + n - 1) % n = j.val - 1 := by
        have : j.val + n - 1 = (j.val - 1) + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
  have hf_surj : Function.Surjective f := by
    have hbij := Finite.injective_iff_bijective.mp
      (show Function.Injective (f ∘ (Fintype.equivFinOfCardEq hcard_eq.symm)) from
        hf_inj.comp (Equiv.injective _))
    intro u
    obtain ⟨x, hx⟩ := hbij.2 u
    exact ⟨Fintype.equivFinOfCardEq hcard_eq.symm x, hx⟩
  let nextIdx : Fin n → Fin n := fun i => ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩
  let prevIdx : Fin n → Fin n := fun i => ⟨(i.val + n - 1) % n, Nat.mod_lt _ (by omega)⟩
  have hnext_prev : ∀ i : Fin n, nextIdx (prevIdx i) = i := by
    intro i
    apply Fin.ext
    simp only [nextIdx, prevIdx]
    have hi : i.val < n := i.isLt
    by_cases hi0 : i.val = 0
    · have h1 : (i.val + n - 1) % n = n - 1 := by
        rw [hi0, zero_add, Nat.mod_eq_of_lt (by omega : n - 1 < n)]
      rw [h1, Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.mod_self, hi0]
    · have h1 : (i.val + n - 1) % n = i.val - 1 := by
        have h2 : i.val + n - 1 = (i.val - 1) + n := by omega
        rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i.val - 1 < n)]
      rw [h1, Nat.sub_add_cancel (by omega : 1 ≤ i.val), Nat.mod_eq_of_lt hi]
  have hprev_next : ∀ i : Fin n, prevIdx (nextIdx i) = i := by
    intro i
    apply Fin.ext
    simp only [nextIdx, prevIdx]
    have hi : i.val < n := i.isLt
    by_cases hlast : i.val + 1 = n
    · rw [hlast, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega : n - 1 < n)]; omega
    · have h1 : (i.val + 1) % n = i.val + 1 := Nat.mod_eq_of_lt (by omega : i.val + 1 < n)
      rw [h1]
      have h2 : i.val + 1 + n - 1 = i.val + n := by omega
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  have hrot : ∀ i : Fin n, c.getVert (i.val + 1) = f (nextIdx i) := by
    intro i
    have hi : i.val < n := i.isLt
    by_cases hlast : i.val + 1 = n
    · have hmod : (nextIdx i).val = 0 := by simp [nextIdx, hlast]
      change c.getVert (i.val + 1) = c.getVert (nextIdx i).val
      rw [hlast, hmod, Walk.getVert_length, Walk.getVert_zero]
    · have hmod : (nextIdx i).val = i.val + 1 := by
        simp [nextIdx, Nat.mod_eq_of_lt (show i.val + 1 < n by omega)]
      change c.getVert (i.val + 1) = c.getVert (nextIdx i).val
      rw [hmod]
  intro u
  obtain ⟨i, rfl⟩ := hf_surj u
  let i1 := nextIdx i
  let i2 := prevIdx i
  have hne12 : i1 ≠ i2 := by
    intro heq
    have hval := congrArg Fin.val heq
    simp only [i1, i2, nextIdx, prevIdx] at hval
    have hi : i.val < n := i.isLt
    by_cases hi0 : i.val = 0
    · rw [hi0] at hval
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval
      omega
    · have h2 : (i.val + n - 1) % n = i.val - 1 := by
        have : i.val + n - 1 = (i.val - 1) + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h2] at hval
      by_cases hlast : i.val + 1 = n
      · rw [hlast, Nat.mod_self] at hval; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hval; omega
  have hnb : (walkGraph c).neighborFinset (f i) = {f i1, f i2} := by
    ext w
    simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    change s(f i, w) ∈ c.edges ↔ w = f i1 ∨ w = f i2
    rw [mem_edges_iff_exists_getVert]
    constructor
    · rintro ⟨j, hj⟩
      rw [hrot j] at hj
      have hj' := Sym2.eq_iff.mp hj
      rcases hj' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hij : i = j := hf_inj h1
        subst hij
        left; exact h2
      · have hji : nextIdx j = i := hf_inj h1.symm
        have hij : j = i2 := by
          calc j = prevIdx (nextIdx j) := (hprev_next j).symm
            _ = prevIdx i := by rw [hji]
        subst hij
        right; exact h2
    · rintro (rfl | rfl)
      · exact ⟨i, by rw [hrot i]⟩
      · refine ⟨i2, ?_⟩
        rw [hrot i2, show nextIdx i2 = i from hnext_prev i, Sym2.eq_swap]
  rw [SimpleGraph.degree, hnb, Finset.card_pair (fun h => hne12 (hf_inj h))]

private def toggleEdge {V : Type*} [DecidableEq V] (M : SimpleGraph V) [DecidableRel M.Adj]
    (u v : V) (huv : u ≠ v) : SimpleGraph V where
  Adj x y := M.Adj x y ≠ (s(x, y) = s(u, v))
  symm := ⟨fun x y h heq => by
    apply h
    rw [M.adj_comm, Sym2.eq_swap] at heq
    exact heq⟩
  loopless := ⟨fun x h => by
    apply h
    have h1 : ¬ M.Adj x x := M.loopless.irrefl x
    have h2 : s(x, x) ≠ s(u, v) := by
      intro hs
      rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact huv rfl
    exact propext ⟨fun a => (h1 a).elim, fun b => (h2 b).elim⟩⟩

private instance toggleEdgeDec {V : Type*} [DecidableEq V] (M : SimpleGraph V) [DecidableRel M.Adj]
    (u v : V) (huv : u ≠ v) : DecidableRel (toggleEdge M u v huv).Adj :=
  fun x y => inferInstanceAs (Decidable (M.Adj x y ≠ (s(x, y) = s(u, v))))

private lemma toggleEdge_le {V : Type*} [DecidableEq V] {H M : SimpleGraph V} [DecidableRel M.Adj]
    (hMH : M ≤ H) {u v : V} (huv : H.Adj u v) :
    toggleEdge M u v huv.ne ≤ H := by
  intro x y hxy
  by_cases hs : s(x, y) = s(u, v)
  · rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact huv
    · exact huv.symm
  · apply hMH
    by_contra hnot
    exact hxy (propext ⟨fun a => (hnot a).elim, fun b => (hs b).elim⟩)

private lemma toggleEdge_degree_parity {V : Type*} [Fintype V] [DecidableEq V]
    (M : SimpleGraph V) [DecidableRel M.Adj] (u v : V) (huv : u ≠ v) (w : V) :
    (toggleEdge M u v huv).degree w % 2 =
      if w = u ∨ w = v then 1 - M.degree w % 2 else M.degree w % 2 := by
  have hnb_other : w ≠ u → w ≠ v → (toggleEdge M u v huv).neighborFinset w = M.neighborFinset w := by
    intro hwu hwv
    ext y
    rw [mem_neighborFinset, mem_neighborFinset]
    change (M.Adj w y ≠ (s(w, y) = s(u, v))) ↔ M.Adj w y
    have hs : s(w, y) ≠ s(u, v) := by
      intro h
      rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hwu rfl
      · exact hwv rfl
    simp [hs]
  have hnb_u : (toggleEdge M u v huv).neighborFinset u =
      if M.Adj u v then (M.neighborFinset u).erase v else insert v (M.neighborFinset u) := by
    by_cases hadj : M.Adj u v
    · rw [if_pos hadj]
      ext y
      rw [mem_neighborFinset, Finset.mem_erase, mem_neighborFinset]
      change (M.Adj u y ≠ (s(u, y) = s(u, v))) ↔ y ≠ v ∧ M.Adj u y
      by_cases hy : y = v
      · subst hy; simp [hadj]
      · have hs : s(u, y) ≠ s(u, v) := by
          intro h
          rcases Sym2.eq_iff.mp h with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
          · exact hy rfl
          · exact huv rfl
        simp [hs, hy]
    · rw [if_neg hadj]
      ext y
      rw [mem_neighborFinset, Finset.mem_insert, mem_neighborFinset]
      change (M.Adj u y ≠ (s(u, y) = s(u, v))) ↔ y = v ∨ M.Adj u y
      by_cases hy : y = v
      · subst hy; simp [hadj]
      · have hs : s(u, y) ≠ s(u, v) := by
          intro h
          rcases Sym2.eq_iff.mp h with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
          · exact hy rfl
          · exact huv rfl
        simp [hs, hy]
  have hnb_v : (toggleEdge M u v huv).neighborFinset v =
      if M.Adj v u then (M.neighborFinset v).erase u else insert u (M.neighborFinset v) := by
    by_cases hadj : M.Adj v u
    · rw [if_pos hadj]
      ext y
      rw [mem_neighborFinset, Finset.mem_erase, mem_neighborFinset]
      change (M.Adj v y ≠ (s(v, y) = s(u, v))) ↔ y ≠ u ∧ M.Adj v y
      by_cases hy : y = u
      · subst hy; simp [hadj, Sym2.eq_swap]
      · have hs : s(v, y) ≠ s(u, v) := by
          intro h
          rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨_, rfl⟩
          · exact huv rfl
          · exact hy rfl
        simp [hs, hy]
    · rw [if_neg hadj]
      ext y
      rw [mem_neighborFinset, Finset.mem_insert, mem_neighborFinset]
      change (M.Adj v y ≠ (s(v, y) = s(u, v))) ↔ y = u ∨ M.Adj v y
      by_cases hy : y = u
      · subst hy; simp [hadj, Sym2.eq_swap]
      · have hs : s(v, y) ≠ s(u, v) := by
          intro h
          rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨_, rfl⟩
          · exact huv rfl
          · exact hy rfl
        simp [hs, hy]
  by_cases hwu : w = u
  · subst hwu
    simp only [true_or, ↓reduceIte, SimpleGraph.degree, hnb_u]
    by_cases hadj : M.Adj w v
    · have hmem : v ∈ M.neighborFinset w := (mem_neighborFinset M w v).mpr hadj
      rw [if_pos hadj, Finset.card_erase_of_mem hmem]
      have hpos : 0 < (M.neighborFinset w).card := Finset.card_pos.mpr ⟨v, hmem⟩
      omega
    · have hnot : v ∉ M.neighborFinset w := by simpa [mem_neighborFinset] using hadj
      rw [if_neg hadj, Finset.card_insert_of_notMem hnot]
      omega
  · by_cases hwv : w = v
    · subst hwv
      simp only [or_true, ↓reduceIte, SimpleGraph.degree, hnb_v]
      by_cases hadj : M.Adj w u
      · have hmem : u ∈ M.neighborFinset w := (mem_neighborFinset M w u).mpr hadj
        rw [if_pos hadj, Finset.card_erase_of_mem hmem]
        have hpos : 0 < (M.neighborFinset w).card := Finset.card_pos.mpr ⟨u, hmem⟩
        omega
      · have hnot : u ∉ M.neighborFinset w := by simpa [mem_neighborFinset] using hadj
        rw [if_neg hadj, Finset.card_insert_of_notMem hnot]
        omega
    · simp only [hwu, hwv, or_self, ↓reduceIte, SimpleGraph.degree, hnb_other hwu hwv]

private lemma parity_xor_step (a b c : Prop) [Decidable a] [Decidable b] [Decidable c]
    (hab : ¬ (a ∧ b)) (p : ℕ) (hp : p < 2) :
    (if a ∨ b then 1 - (if b ≠ c then 1 - p else p) else (if b ≠ c then 1 - p else p)) =
      if a ≠ c then 1 - p else p := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> simp_all <;> omega

private lemma exists_toggle_walk {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} {a b : V} (p : H.Walk a b)
    (M : SimpleGraph V) [DecidableRel M.Adj] (hMH : M ≤ H) :
    ∃ (M' : SimpleGraph V) (decM' : DecidableRel M'.Adj),
      let _ := decM'
      M' ≤ H ∧ ∀ w : V,
        M'.degree w % 2 = if (w = a) ≠ (w = b) then 1 - M.degree w % 2 else M.degree w % 2 := by
  induction p with
  | nil =>
    refine ⟨M, inferInstance, hMH, ?_⟩
    intro w; simp
  | @cons x y z hxy q ih =>
    obtain ⟨M1, dec1, hM1H, hdeg1⟩ := ih
    let _ := dec1
    refine ⟨toggleEdge M1 x y hxy.ne, inferInstance, toggleEdge_le hM1H hxy, ?_⟩
    intro w
    rw [toggleEdge_degree_parity M1 x y hxy.ne w, hdeg1 w]
    exact parity_xor_step (w = x) (w = y) (w = z)
      (fun ⟨h1, h2⟩ => hxy.ne (h1.symm.trans h2)) (M.degree w % 2) (Nat.mod_lt _ (by omega))

private lemma exists_parity_subgraph {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (T : Finset V)
    (hT : ∀ A : H.ConnectedComponent, Even (T.filter (fun u => H.connectedComponentMk u = A)).card) :
    ∃ (M : SimpleGraph V) (decM : DecidableRel M.Adj),
      let _ := decM
      M ≤ H ∧ ∀ w : V, M.degree w % 2 = if w ∈ T then 1 else 0 := by
  induction hcard : T.card using Nat.strong_induction_on generalizing T with
  | h k ih =>
    by_cases hTe : T = ∅
    · subst hTe
      refine ⟨⊥, inferInstance, bot_le, ?_⟩
      intro w; simp
    · obtain ⟨x, hxT⟩ := Finset.nonempty_iff_ne_empty.mpr hTe
      let A := H.connectedComponentMk x
      have hxA : x ∈ T.filter (fun u => H.connectedComponentMk u = A) := by
        simp [hxT, A]
      have heven := hT A
      have hpos : 0 < (T.filter (fun u => H.connectedComponentMk u = A)).card :=
        Finset.card_pos.mpr ⟨x, hxA⟩
      have hge2 : 2 ≤ (T.filter (fun u => H.connectedComponentMk u = A)).card := by
        rcases heven with ⟨r, hr⟩; omega
      have hne_s : ((T.filter (fun u => H.connectedComponentMk u = A)).erase x).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem hxA]; omega
      obtain ⟨y, hy⟩ := hne_s
      rw [Finset.mem_erase, Finset.mem_filter] at hy
      rcases hy with ⟨hyx, hyT, hyA⟩
      have hreach : H.Reachable x y := ConnectedComponent.exact hyA.symm
      obtain ⟨p⟩ := hreach
      let T' := (T.erase x).erase y
      have hy_in_erase : y ∈ T.erase x := Finset.mem_erase.mpr ⟨hyx, hyT⟩
      have hcard' : T'.card = k - 2 := by
        rw [Finset.card_erase_of_mem hy_in_erase, Finset.card_erase_of_mem hxT, hcard]
        omega
      have hT' : ∀ B : H.ConnectedComponent, Even (T'.filter (fun u => H.connectedComponentMk u = B)).card := by
        intro B
        by_cases hBA : B = A
        · subst hBA
          have hfilt : T'.filter (fun u => H.connectedComponentMk u = A) =
              ((T.filter (fun u => H.connectedComponentMk u = A)).erase x).erase y := by
            ext u; simp [T']; tauto
          rw [hfilt]
          have hy_f : y ∈ (T.filter (fun u => H.connectedComponentMk u = A)).erase x := by
            simp [hyx, hyT, hyA]
          rw [Finset.card_erase_of_mem hy_f, Finset.card_erase_of_mem hxA]
          rcases hT A with ⟨r, hr⟩
          exact ⟨r - 1, by omega⟩
        · have hfilt : T'.filter (fun u => H.connectedComponentMk u = B) =
              T.filter (fun u => H.connectedComponentMk u = B) := by
            ext u
            simp only [T', Finset.mem_filter, Finset.mem_erase]
            constructor
            · rintro ⟨⟨_, _, hu⟩, hB⟩; exact ⟨hu, hB⟩
            · rintro ⟨hu, hB⟩
              refine ⟨⟨?_, ?_, hu⟩, hB⟩
              · intro rfl; exact hBA (hB.symm.trans hyA)
              · intro rfl; exact hBA hB.symm
          rw [hfilt]
          exact hT B
      have hlt : T'.card < k := by
        have hk2 : 2 ≤ k := by
          have := Finset.card_le_card (Finset.filter_subset (fun u => H.connectedComponentMk u = A) T)
          omega
        omega
      obtain ⟨M0, dec0, hM0H, hdeg0⟩ := ih T'.card hlt T' hT' rfl
      let _ := dec0
      obtain ⟨M1, dec1, hM1H, hdeg1⟩ := exists_toggle_walk p M0 hM0H
      let _ := dec1
      refine ⟨M1, dec1, hM1H, ?_⟩
      intro w
      rw [hdeg1 w, hdeg0 w]
      by_cases hwx : w = x
      · subst hwx
        have hx' : w ∉ T' := by simp [T']
        simp [hxT, hx', hyx.symm]
      · by_cases hwy : w = y
        · subst hwy
          have hy' : w ∉ T' := by simp [T']
          simp [hyT, hy', hyx]
        · have hmem : w ∈ T' ↔ w ∈ T := by simp [T', hwx, hwy]
          simp [hwx, hwy, hmem]

private lemma degree_sup_disjoint {V : Type*} [Fintype V] [DecidableEq V]
    (C M : SimpleGraph V) [DecidableRel C.Adj] [DecidableRel M.Adj]
    (hdisj : ∀ x y, C.Adj x y → ¬ M.Adj x y) (u : V) :
    (C ⊔ M).degree u = C.degree u + M.degree u := by
  have hunion : (C ⊔ M).neighborFinset u = C.neighborFinset u ∪ M.neighborFinset u := by
    ext w; simp [mem_neighborFinset]
  have hd : Disjoint (C.neighborFinset u) (M.neighborFinset u) := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    exact hdisj u w ((mem_neighborFinset C u w).mp hw1) ((mem_neighborFinset M u w).mp hw2)
  rw [SimpleGraph.degree, SimpleGraph.degree, SimpleGraph.degree, hunion, Finset.card_union_of_disjoint hd]

private lemma three_triangles_second_cycle {V : Type*} [Fintype V] [DecidableEq V]
    {G C H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel C.Adj] [DecidableRel H.Adj]
    {v : V} (c : G.Walk v v)
    (hCleG : C ≤ G) (hHleG : H ≤ G)
    (hC_eq : ∀ x y, C.Adj x y ↔ s(x, y) ∈ c.edges)
    (hCdeg : ∀ u : V, C.degree u = 2)
    (hCHdisj : ∀ x y, C.Adj x y → ¬ H.Adj x y)
    (S1 S2 S3 : Finset V)
    (hS1 : S1.card = 3) (hS2 : S2.card = 3) (hS3 : S3.card = 3)
    (hd12 : Disjoint S1 S2) (hd13 : Disjoint S1 S3) (hd23 : Disjoint S2 S3)
    (hall3 : ∀ u : V, u ∈ S1 ∨ u ∈ S2 ∨ u ∈ S3)
    (hK1 : ∀ x ∈ S1, ∀ y ∈ S1, x ≠ y → H.Adj x y)
    (hK2 : ∀ x ∈ S2, ∀ y ∈ S2, x ≠ y → H.Adj x y)
    (hK3 : ∀ x ∈ S3, ∀ y ∈ S3, x ≠ y → H.Adj x y) :
    ∃ (w : V) (d : G.Walk w w), IsHamiltonCycle G d ∧ d.edges.toFinset ≠ c.edges.toFinset := by
  have hcard9 : Fintype.card V = 9 := by
    have huniv : Finset.univ = S1 ∪ (S2 ∪ S3) := by ext u; simp [hall3 u]
    rw [← Finset.card_univ, huniv,
        Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hd12, hd13⟩),
        Finset.card_union_of_disjoint hd23, hS1, hS2, hS3]
  have hnoC1 : ∀ x ∈ S1, ∀ y ∈ S1, ¬ C.Adj x y := fun x hx y hy hxy =>
    hCHdisj x y hxy (hK1 x hx y hy hxy.ne)
  have hnoC2 : ∀ x ∈ S2, ∀ y ∈ S2, ¬ C.Adj x y := fun x hx y hy hxy =>
    hCHdisj x y hxy (hK2 x hx y hy hxy.ne)
  have hnoC3 : ∀ x ∈ S3, ∀ y ∈ S3, ¬ C.Adj x y := fun x hx y hy hxy =>
    hCHdisj x y hxy (hK3 x hx y hy hxy.ne)
  have hne_12 : ∀ x ∈ S1, ∀ y ∈ S2, x ≠ y := fun x hx y hy h =>
    Finset.disjoint_left.mp hd12 hx (h ▸ hy)
  have hne_13 : ∀ x ∈ S1, ∀ y ∈ S3, x ≠ y := fun x hx y hy h =>
    Finset.disjoint_left.mp hd13 hx (h ▸ hy)
  have hne_23 : ∀ x ∈ S2, ∀ y ∈ S3, x ≠ y := fun x hx y hy h =>
    Finset.disjoint_left.mp hd23 hx (h ▸ hy)
  let eAB := (S1 ×ˢ S2).filter (fun p => C.Adj p.1 p.2)
  let eBC := (S2 ×ˢ S3).filter (fun p => C.Adj p.1 p.2)
  let eCA := (S3 ×ˢ S1).filter (fun p => C.Adj p.1 p.2)
  have hsumA1 : eAB.card + eCA.card = 6 := by
    have hAB : eAB.card = ∑ u ∈ S1, (S2.filter (fun w => C.Adj u w)).card := by
      rw [Finset.card_filter, Finset.sum_product]; congr 1; ext u; rw [Finset.card_filter]
    have hCA : eCA.card = ∑ u ∈ S1, (S3.filter (fun w => C.Adj u w)).card := by
      rw [Finset.card_filter, Finset.sum_product_right]
      congr 1; ext u; rw [Finset.card_filter]; congr 1; ext w; simp [C.adj_comm]
    rw [hAB, hCA, ← Finset.sum_add_distrib]
    have hpt : ∀ u ∈ S1,
        (S2.filter (fun w => C.Adj u w)).card + (S3.filter (fun w => C.Adj u w)).card = 2 := by
      intro u hu
      have hd : Disjoint (S2.filter (fun w => C.Adj u w)) (S3.filter (fun w => C.Adj u w)) :=
        hd23.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      rw [← Finset.card_union_of_disjoint hd]
      have heq : S2.filter (fun w => C.Adj u w) ∪ S3.filter (fun w => C.Adj u w) = C.neighborFinset u := by
        ext w; simp only [Finset.mem_union, Finset.mem_filter, mem_neighborFinset]
        constructor
        · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
        · intro h
          rcases hall3 w with hw1 | hw2 | hw3
          · exact (hnoC1 u hu w hw1 h).elim
          · exact Or.inl ⟨hw2, h⟩
          · exact Or.inr ⟨hw3, h⟩
      rw [heq]; exact hCdeg u
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, smul_eq_mul, hS1]
  have hsumA2 : eAB.card + eBC.card = 6 := by
    have hAB : eAB.card = ∑ u ∈ S2, (S1.filter (fun w => C.Adj u w)).card := by
      rw [Finset.card_filter, Finset.sum_product_right]
      congr 1; ext u; rw [Finset.card_filter]; congr 1; ext w; simp [C.adj_comm]
    have hBC : eBC.card = ∑ u ∈ S2, (S3.filter (fun w => C.Adj u w)).card := by
      rw [Finset.card_filter, Finset.sum_product]; congr 1; ext u; rw [Finset.card_filter]
    rw [hAB, hBC, ← Finset.sum_add_distrib]
    have hpt : ∀ u ∈ S2,
        (S1.filter (fun w => C.Adj u w)).card + (S3.filter (fun w => C.Adj u w)).card = 2 := by
      intro u hu
      have hd : Disjoint (S1.filter (fun w => C.Adj u w)) (S3.filter (fun w => C.Adj u w)) :=
        hd13.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      rw [← Finset.card_union_of_disjoint hd]
      have heq : S1.filter (fun w => C.Adj u w) ∪ S3.filter (fun w => C.Adj u w) = C.neighborFinset u := by
        ext w; simp only [Finset.mem_union, Finset.mem_filter, mem_neighborFinset]
        constructor
        · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
        · intro h
          rcases hall3 w with hw1 | hw2 | hw3
          · exact Or.inl ⟨hw1, h⟩
          · exact (hnoC2 u hu w hw2 h).elim
          · exact Or.inr ⟨hw3, h⟩
      rw [heq]; exact hCdeg u
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, smul_eq_mul, hS2]
  have hsumA3 : eBC.card + eCA.card = 6 := by
    have hBC : eBC.card = ∑ u ∈ S3, (S2.filter (fun w => C.Adj u w)).card := by
      rw [Finset.card_filter, Finset.sum_product_right]
      congr 1; ext u; rw [Finset.card_filter]; congr 1; ext w; simp [C.adj_comm]
    have hCA : eCA.card = ∑ u ∈ S3, (S1.filter (fun w => C.Adj u w)).card := by
      rw [Finset.card_filter, Finset.sum_product]; congr 1; ext u; rw [Finset.card_filter]
    rw [hBC, hCA, ← Finset.sum_add_distrib]
    have hpt : ∀ u ∈ S3,
        (S2.filter (fun w => C.Adj u w)).card + (S1.filter (fun w => C.Adj u w)).card = 2 := by
      intro u hu
      have hd : Disjoint (S2.filter (fun w => C.Adj u w)) (S1.filter (fun w => C.Adj u w)) :=
        hd12.symm.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      rw [← Finset.card_union_of_disjoint hd]
      have heq : S2.filter (fun w => C.Adj u w) ∪ S1.filter (fun w => C.Adj u w) = C.neighborFinset u := by
        ext w; simp only [Finset.mem_union, Finset.mem_filter, mem_neighborFinset]
        constructor
        · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
        · intro h
          rcases hall3 w with hw1 | hw2 | hw3
          · exact Or.inr ⟨hw1, h⟩
          · exact Or.inl ⟨hw2, h⟩
          · exact (hnoC3 u hu w hw3 h).elim
      rw [heq]; exact hCdeg u
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, smul_eq_mul, hS3]
  have heAB3 : eAB.card = 3 := by omega
  have heBC3 : eBC.card = 3 := by omega
  have heCA3 : eCA.card = 3 := by omega
  obtain ⟨⟨a1, b1⟩, hab1⟩ := Finset.card_pos.mp (by omega : 0 < eAB.card)
  simp only [eAB, Finset.mem_filter, Finset.mem_product] at hab1
  rcases hab1 with ⟨⟨ha1, hb1⟩, hCab1⟩
  have hBC_b1 : (eBC.filter (fun p => p.1 = b1)).card ≤ 1 := by
    let S := (eBC.filter (fun p => p.1 = b1)).image Prod.snd
    have hinj : (eBC.filter (fun p => p.1 = b1)).card = S.card := by
      symm
      apply Finset.card_image_of_injOn
      intro p hp q hq hpq
      exact Prod.ext ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm) hpq
    rw [hinj]
    have hsub : insert a1 S ⊆ C.neighborFinset b1 := by
      intro w hw
      simp only [Finset.mem_insert, S, Finset.mem_image, Finset.mem_filter, eBC,
        Finset.mem_product] at hw
      rw [mem_neighborFinset]
      rcases hw with rfl | ⟨⟨u, w'⟩, ⟨⟨⟨_, _⟩, hadj⟩, rfl⟩, rfl⟩
      · exact hCab1.symm
      · exact hadj
    have ha1_not : a1 ∉ S := by
      intro hmem
      simp only [S, Finset.mem_image, Finset.mem_filter, eBC, Finset.mem_product] at hmem
      obtain ⟨⟨_, _⟩, ⟨⟨⟨_, hw3⟩, _⟩, _⟩, rfl⟩ := hmem
      exact hne_13 _ ha1 _ hw3 rfl
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem ha1_not, ← SimpleGraph.degree, hCdeg b1] at hle
    omega
  have hBC_rem : 0 < (eBC.filter (fun p => p.1 ≠ b1)).card := by
    have hpart : (eBC.filter (fun p => p.1 = b1)).card + (eBC.filter (fun p => p.1 ≠ b1)).card = eBC.card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1))]
      congr 1; ext p; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    omega
  obtain ⟨⟨b2, c2⟩, hbc2⟩ := Finset.card_pos.mp hBC_rem
  simp only [eBC, Finset.mem_filter, Finset.mem_product] at hbc2
  rcases hbc2 with ⟨⟨⟨hb2, hc2⟩, hCbc2⟩, hb21⟩
  have hCA_c2 : (eCA.filter (fun p => p.1 = c2)).card ≤ 1 := by
    let S := (eCA.filter (fun p => p.1 = c2)).image Prod.snd
    have hinj : (eCA.filter (fun p => p.1 = c2)).card = S.card := by
      symm
      apply Finset.card_image_of_injOn
      intro p hp q hq hpq
      exact Prod.ext ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm) hpq
    rw [hinj]
    have hsub : insert b2 S ⊆ C.neighborFinset c2 := by
      intro w hw
      simp only [Finset.mem_insert, S, Finset.mem_image, Finset.mem_filter, eCA,
        Finset.mem_product] at hw
      rw [mem_neighborFinset]
      rcases hw with rfl | ⟨⟨u, w'⟩, ⟨⟨⟨_, _⟩, hadj⟩, rfl⟩, rfl⟩
      · exact hCbc2.symm
      · exact hadj
    have hb2_not : b2 ∉ S := by
      intro hmem
      simp only [S, Finset.mem_image, Finset.mem_filter, eCA, Finset.mem_product] at hmem
      obtain ⟨⟨_, _⟩, ⟨⟨⟨_, hw1⟩, _⟩, _⟩, rfl⟩ := hmem
      exact hne_12 _ hw1 _ hb2 rfl
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hb2_not, ← SimpleGraph.degree, hCdeg c2] at hle
    omega
  have hCA_a1 : (eCA.filter (fun p => p.2 = a1)).card ≤ 1 := by
    let S := (eCA.filter (fun p => p.2 = a1)).image Prod.fst
    have hinj : (eCA.filter (fun p => p.2 = a1)).card = S.card := by
      symm
      apply Finset.card_image_of_injOn
      intro p hp q hq hpq
      exact Prod.ext hpq ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm)
    rw [hinj]
    have hsub : insert b1 S ⊆ C.neighborFinset a1 := by
      intro w hw
      simp only [Finset.mem_insert, S, Finset.mem_image, Finset.mem_filter, eCA,
        Finset.mem_product] at hw
      rw [mem_neighborFinset]
      rcases hw with rfl | ⟨⟨u, w'⟩, ⟨⟨⟨_, _⟩, hadj⟩, rfl⟩, rfl⟩
      · exact hCab1
      · exact hadj.symm
    have hb1_not : b1 ∉ S := by
      intro hmem
      simp only [S, Finset.mem_image, Finset.mem_filter, eCA, Finset.mem_product] at hmem
      obtain ⟨⟨_, _⟩, ⟨⟨⟨hw3, _⟩, _⟩, _⟩, rfl⟩ := hmem
      exact hne_23 _ hb1 _ hw3 rfl
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hb1_not, ← SimpleGraph.degree, hCdeg a1] at hle
    omega
  have hCA_rem : 0 < (eCA.filter (fun p => p.1 ≠ c2 ∧ p.2 ≠ a1)).card := by
    have hbad : (eCA.filter (fun p => p.1 = c2 ∨ p.2 = a1)).card ≤ 2 := by
      have hsub : eCA.filter (fun p => p.1 = c2 ∨ p.2 = a1) ⊆
          eCA.filter (fun p => p.1 = c2) ∪ eCA.filter (fun p => p.2 = a1) := by
        intro p hp
        simp only [Finset.mem_filter, Finset.mem_union] at hp ⊢
        rcases hp.2 with h | h
        · exact Or.inl ⟨hp.1, h⟩
        · exact Or.inr ⟨hp.1, h⟩
      calc (eCA.filter (fun p => p.1 = c2 ∨ p.2 = a1)).card
          ≤ (eCA.filter (fun p => p.1 = c2) ∪ eCA.filter (fun p => p.2 = a1)).card :=
            Finset.card_le_card hsub
        _ ≤ (eCA.filter (fun p => p.1 = c2)).card + (eCA.filter (fun p => p.2 = a1)).card :=
            Finset.card_union_le _ _
        _ ≤ 2 := by omega
    have hpart : (eCA.filter (fun p => p.1 = c2 ∨ p.2 = a1)).card +
        (eCA.filter (fun p => p.1 ≠ c2 ∧ p.2 ≠ a1)).card = eCA.card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by tauto))]
      congr 1; ext p; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    omega
  obtain ⟨⟨c3, a3⟩, hca3⟩ := Finset.card_pos.mp hCA_rem
  simp only [eCA, Finset.mem_filter, Finset.mem_product] at hca3
  rcases hca3 with ⟨⟨⟨hc3, ha3⟩, hCca3⟩, hc32, ha31⟩
  have ha2_ex : ((S1.erase a1).erase a3).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ha31, ha3⟩),
        Finset.card_erase_of_mem ha1, hS1]; omega
  obtain ⟨a2, ha2m⟩ := ha2_ex
  have ha23 : a2 ≠ a3 := (Finset.mem_erase.mp ha2m).1
  have ha21 : a2 ≠ a1 := (Finset.mem_erase.mp (Finset.mem_erase.mp ha2m).2).1
  have ha2 : a2 ∈ S1 := (Finset.mem_erase.mp (Finset.mem_erase.mp ha2m).2).2
  have hb3_ex : ((S2.erase b1).erase b2).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hb21, hb2⟩),
        Finset.card_erase_of_mem hb1, hS2]; omega
  obtain ⟨b3, hb3m⟩ := hb3_ex
  have hb32 : b3 ≠ b2 := (Finset.mem_erase.mp hb3m).1
  have hb31 : b3 ≠ b1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hb3m).2).1
  have hb3 : b3 ∈ S2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hb3m).2).2
  have hc1_ex : ((S3.erase c2).erase c3).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hc32, hc3⟩),
        Finset.card_erase_of_mem hc2, hS3]; omega
  obtain ⟨c1, hc1m⟩ := hc1_ex
  have hc13 : c1 ≠ c3 := (Finset.mem_erase.mp hc1m).1
  have hc12 : c1 ≠ c2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hc1m).2).1
  have hc1 : c1 ∈ S3 := (Finset.mem_erase.mp (Finset.mem_erase.mp hc1m).2).2
  have hG_a3a2 : G.Adj a3 a2 := hHleG (hK1 a3 ha3 a2 ha2 ha23.symm)
  have hG_a2a1 : G.Adj a2 a1 := hHleG (hK1 a2 ha2 a1 ha1 ha21)
  have hG_a1b1 : G.Adj a1 b1 := hCleG hCab1
  have hG_b1b3 : G.Adj b1 b3 := hHleG (hK2 b1 hb1 b3 hb3 hb31.symm)
  have hG_b3b2 : G.Adj b3 b2 := hHleG (hK2 b3 hb3 b2 hb2 hb32)
  have hG_b2c2 : G.Adj b2 c2 := hCleG hCbc2
  have hG_c2c1 : G.Adj c2 c1 := hHleG (hK3 c2 hc2 c1 hc1 hc12.symm)
  have hG_c1c3 : G.Adj c1 c3 := hHleG (hK3 c1 hc1 c3 hc3 hc13)
  have hG_c3a3 : G.Adj c3 a3 := hCleG hCca3
  let q : G.Walk a2 a3 :=
    Walk.cons hG_a2a1 (Walk.cons hG_a1b1
      (Walk.cons hG_b1b3 (Walk.cons hG_b3b2 (Walk.cons hG_b2c2
        (Walk.cons hG_c2c1 (Walk.cons hG_c1c3 (Walk.cons hG_c3a3 Walk.nil)))))))
  let d : G.Walk a3 a3 := Walk.cons hG_a3a2 q
  have hnodup_d : d.support.tail.Nodup := by
    simp only [d, q, Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons,
      List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
    refine ⟨⟨ha21, hne_12 _ ha2 _ hb1, hne_12 _ ha2 _ hb3, hne_12 _ ha2 _ hb2,
             hne_13 _ ha2 _ hc2, hne_13 _ ha2 _ hc1, hne_13 _ ha2 _ hc3, ha23⟩,
            ⟨hne_12 _ ha1 _ hb1, hne_12 _ ha1 _ hb3, hne_12 _ ha1 _ hb2,
             hne_13 _ ha1 _ hc2, hne_13 _ ha1 _ hc1, hne_13 _ ha1 _ hc3, ha31.symm⟩,
            ⟨hb31.symm, hb21.symm, hne_23 _ hb1 _ hc2, hne_23 _ hb1 _ hc1,
             hne_23 _ hb1 _ hc3, (hne_12 _ ha3 _ hb1).symm⟩,
            ⟨hb32, hne_23 _ hb3 _ hc2, hne_23 _ hb3 _ hc1, hne_23 _ hb3 _ hc3,
             (hne_12 _ ha3 _ hb3).symm⟩,
            ⟨hne_23 _ hb2 _ hc2, hne_23 _ hb2 _ hc1, hne_23 _ hb2 _ hc3,
             (hne_12 _ ha3 _ hb2).symm⟩,
            ⟨hc12.symm, hc32.symm, (hne_13 _ ha3 _ hc2).symm⟩,
            ⟨hc13, (hne_13 _ ha3 _ hc1).symm⟩,
            ⟨(hne_13 _ ha3 _ hc3).symm, by simp⟩⟩
  have htrail_d : d.IsTrail := by
    rw [Walk.isTrail_def]
    have hq_nodup : q.edges.Nodup := Walk.edges_nodup_of_support_nodup hnodup_d
    change (s(a3, a2) :: q.edges).Nodup
    rw [List.nodup_cons]
    refine ⟨?_, hq_nodup⟩
    simp only [q, Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil,
      or_false, Sym2.eq_iff]
    rintro (h | h | h | h | h | h | h | h) <;> rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ha23 h1.symm
    · exact ha31 h1
    · exact ha31 h1
    · exact hne_12 _ ha3 _ hb1 h1
    · exact hne_12 _ ha3 _ hb1 h1
    · exact hne_12 _ ha3 _ hb3 h1
    · exact hne_12 _ ha3 _ hb3 h1
    · exact hne_12 _ ha3 _ hb2 h1
    · exact hne_12 _ ha3 _ hb2 h1
    · exact hne_13 _ ha3 _ hc2 h1
    · exact hne_13 _ ha3 _ hc2 h1
    · exact hne_13 _ ha3 _ hc1 h1
    · exact hne_13 _ ha3 _ hc1 h1
    · exact hne_13 _ ha3 _ hc3 h1
    · exact hne_13 _ ha3 _ hc3 h1
    · exact hne_13 _ ha2 _ hc3 h2
  have hcyc_d : d.IsCycle := ⟨⟨htrail_d, by simp [d]⟩, hnodup_d⟩
  have hham_d : ∀ w : V, w ∈ d.support := by
    have hcard_supp : d.support.tail.toFinset.card = Fintype.card V := by
      rw [List.toFinset_card_of_nodup hnodup_d, hcard9]
      simp [d, q]
    have heq_univ : d.support.tail.toFinset = Finset.univ :=
      Finset.eq_univ_of_card _ hcard_supp
    intro w
    have hw : w ∈ d.support.tail := by
      have := Finset.mem_univ w
      rw [← heq_univ, List.mem_toFinset] at this
      exact this
    exact List.mem_of_mem_tail hw
  have hne_edges : d.edges.toFinset ≠ c.edges.toFinset := by
    intro heq
    have hmem : s(a3, a2) ∈ d.edges.toFinset := by simp [d]
    rw [heq, List.mem_toFinset] at hmem
    exact hnoC1 a3 ha3 a2 ha2 ((hC_eq a3 a2).mpr hmem)
  exact ⟨a3, d, ⟨hcyc_d, hham_d⟩, hne_edges⟩

end HelperLemmas

theorem OMA.solution : OMA.R_opg_uniquely_hamiltonian_graphs_R1_H3_R1_H1_R1_H2_R1.H1 := by
  classical
  intro V _ _ G _ hcard _ hreg v c hc hnoK
  have hcard5 : 5 ≤ Fintype.card V := by
    have hdeg := hreg v
    have hsub : insert v (G.neighborFinset v) ⊆ Finset.univ := Finset.subset_univ _
    have hvnot : v ∉ G.neighborFinset v := by simp
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hvnot, Finset.card_univ] at h1
    change G.degree v = 4 at hdeg
    rw [SimpleGraph.degree] at hdeg
    omega
  let C : SimpleGraph V := walkGraph c
  have hCleG : C ≤ G := walkGraph_le c
  have hCdeg : ∀ u : V, C.degree u = 2 := walkGraph_degree c hc (by omega)
  have hCconn : C.Connected := walkGraph_connected c hc.2
  let H : SimpleGraph V := {
    Adj := fun x y => G.Adj x y ∧ ¬ C.Adj x y
    symm := ⟨fun _ _ h => ⟨h.1.symm, fun hc' => h.2 hc'.symm⟩⟩
    loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩
  }
  have hHleG : H ≤ G := fun _ _ h => h.1
  have hCHdisj : ∀ x y, C.Adj x y → ¬ H.Adj x y := fun _ _ hc' hh => hh.2 hc'
  have hHdeg : ∀ u : V, H.degree u = 2 := by
    have hsup : C ⊔ H = G := by
      ext x y
      simp only [SimpleGraph.sup_adj, H]
      constructor
      · rintro (h1 | ⟨h1, _⟩)
        · exact hCleG h1
        · exact h1
      · intro h1
        by_cases h2 : C.Adj x y
        · exact Or.inl h2
        · exact Or.inr ⟨h1, h2⟩
    intro u
    have h1 := degree_sup_disjoint C H hCHdisj u
    have hdeg_eq : (C ⊔ H).degree u = G.degree u := by
      simp only [SimpleGraph.degree]
      congr 1
      ext w
      rw [mem_neighborFinset, mem_neighborFinset]
      exact iff_of_eq (congrArg (fun M : SimpleGraph V => M.Adj u w) hsup)
    rw [hdeg_eq] at h1
    have hG4 : G.degree u = 4 := hreg u
    have hC2 : C.degree u = 2 := hCdeg u
    omega
  have hcontra_of_T : ∀ (e : Sym2 V), e ∈ c.edges → ∀ (T : Finset V),
      (∀ u, u ∉ T → u ∈ e) →
      (∀ A : H.ConnectedComponent, Even (T.filter (fun u => H.connectedComponentMk u = A)).card) →
      False := by
    intro e he T hTe hTeven
    obtain ⟨M, decM, hMH, hMdeg⟩ := exists_parity_subgraph H T hTeven
    let _ := decM
    let K : SimpleGraph V := C ⊔ M
    apply hnoK
    refine ⟨K, inferInstance, sup_le hCleG (hMH.trans hHleG), ?_, e, he, ?_⟩
    · intro e' he'
      induction e' using Sym2.ind with
      | _ x y => exact Or.inl he'
    · intro u hu
      have hdisjCM : ∀ x y, C.Adj x y → ¬ M.Adj x y := fun x y hc' hm => hCHdisj x y hc' (hMH hm)
      have hKdeg := degree_sup_disjoint C M hdisjCM u
      have hC2 := hCdeg u
      have hMp := hMdeg u
      apply hTe u
      intro huT
      rw [if_pos huT] at hMp
      apply hu
      change (C ⊔ M).degree u % 2 = 1
      omega
  let compV : H.ConnectedComponent → Finset V :=
    fun A => Finset.univ.filter (fun u => H.connectedComponentMk u = A)
  have hcomp_ge3 : ∀ A : H.ConnectedComponent, 3 ≤ (compV A).card := by
    intro A
    obtain ⟨x, hx⟩ := A.nonempty_supp
    have hxA : H.connectedComponentMk x = A := hx
    have hxdeg : (H.neighborFinset x).card = 2 := hHdeg x
    obtain ⟨y, z, hyz, hnb⟩ := Finset.card_eq_two.mp hxdeg
    have hxy : H.Adj x y := (mem_neighborFinset H x y).mp (by rw [hnb]; simp)
    have hxz : H.Adj x z := (mem_neighborFinset H x z).mp (by rw [hnb]; simp)
    have hx_mem : x ∈ compV A := by simp [compV, hxA]
    have hy_mem : y ∈ compV A := by
      simp only [compV, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (ConnectedComponent.sound hxy.reachable.symm).trans hxA
    have hz_mem : z ∈ compV A := by
      simp only [compV, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (ConnectedComponent.sound hxz.reachable.symm).trans hxA
    have hsub : ({x, y, z} : Finset V) ⊆ compV A := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> assumption
    have hcard3 : ({x, y, z} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hyz]
      simp [hxy.ne, hxz.ne]
    exact hcard3 ▸ Finset.card_le_card hsub
  have hsum_comp : ∑ A : H.ConnectedComponent, (compV A).card = Fintype.card V := by
    have h1 := Finset.card_eq_sum_card_fiberwise
      (f := fun u : V => H.connectedComponentMk u)
      (s := (Finset.univ : Finset V))
      (t := (Finset.univ : Finset H.ConnectedComponent))
      (fun u _ => Finset.mem_univ _)
    simpa [compV, Finset.card_univ] using h1.symm
  have hcomp_K3 : ∀ A : H.ConnectedComponent, (compV A).card = 3 →
      ∀ x ∈ compV A, ∀ y ∈ compV A, x ≠ y → H.Adj x y := by
    intro A hA3 x hx y hy hxy
    have hsub : H.neighborFinset x ⊆ (compV A).erase x := by
      intro w hw
      have hxw : H.Adj x w := (mem_neighborFinset H x w).mp hw
      rw [Finset.mem_erase]
      refine ⟨hxw.ne.symm, ?_⟩
      simp only [compV, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact (ConnectedComponent.sound hxw.reachable.symm).trans hx
    have hcard_eq : (H.neighborFinset x).card = ((compV A).erase x).card := by
      rw [Finset.card_erase_of_mem hx, hA3]
      exact hHdeg x
    have heq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)
    exact (mem_neighborFinset H x y).mp (heq ▸ Finset.mem_erase.mpr ⟨hxy.symm, hy⟩)
  let oddComps : Finset H.ConnectedComponent :=
    Finset.univ.filter (fun A => Odd (compV A).card)
  have hc_edges_ne : c.edges ≠ [] := by
    cases c with
    | nil => exact (hc.1.ne_nil rfl).elim
    | cons _ _ => simp
  by_cases h0 : oddComps.card = 0
  · exfalso
    obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil c.edges hc_edges_ne
    apply hcontra_of_T e he Finset.univ (fun _ hu => (hu (Finset.mem_univ _)).elim)
    intro A
    have hnot : A ∉ oddComps := by
      rw [Finset.card_eq_zero.mp h0]; simp
    simp only [oddComps, Finset.mem_filter, Finset.mem_univ, true_and, Nat.not_odd_iff_even] at hnot
    exact hnot
  · by_cases h1 : oddComps.card = 1
    · exfalso
      obtain ⟨A1, hA1⟩ := Finset.card_eq_one.mp h1
      obtain ⟨a, ha⟩ := A1.nonempty_supp
      have haA1 : H.connectedComponentMk a = A1 := ha
      have hCpos : 0 < (C.neighborFinset a).card := by rw [← SimpleGraph.degree, hCdeg a]; omega
      obtain ⟨b, hb⟩ := Finset.card_pos.mp hCpos
      have hab : C.Adj a b := (mem_neighborFinset C a b).mp hb
      apply hcontra_of_T s(a, b) hab (Finset.univ.erase a)
      · intro u hu
        have hua : u = a := by
          by_contra hne
          exact hu (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)
        subst hua; simp
      · intro A
        by_cases hAA1 : A = A1
        · subst hAA1
          have hfilt : (Finset.univ.erase a).filter (fun u => H.connectedComponentMk u = A) =
              (compV A).erase a := by ext u; simp [compV]
          rw [hfilt, Finset.card_erase_of_mem (by simp [compV, haA1])]
          have hodd : Odd (compV A).card := by
            have : A ∈ oddComps := by rw [hA1]; simp
            exact (Finset.mem_filter.mp this).2
          rcases hodd with ⟨r, hr⟩
          exact ⟨r, by omega⟩
        · have hfilt : (Finset.univ.erase a).filter (fun u => H.connectedComponentMk u = A) =
              compV A := by
            ext u
            simp only [compV, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true]
            exact ⟨fun h => h.2, fun h => ⟨fun hua => hAA1 (h.symm.trans (hua ▸ haA1)), h⟩⟩
          rw [hfilt]
          have hnot : A ∉ oddComps := by rw [hA1]; simp [hAA1]
          simp only [oddComps, Finset.mem_filter, Finset.mem_univ, true_and, Nat.not_odd_iff_even] at hnot
          exact hnot
    · by_cases h2 : oddComps.card = 2
      · exfalso
        obtain ⟨A1, A2, hA12, hodd2⟩ := Finset.card_eq_two.mp h2
        by_cases hedge : ∃ a b : V, H.connectedComponentMk a = A1 ∧ H.connectedComponentMk b = A2 ∧ C.Adj a b
        · obtain ⟨a, b, haA1, hbA2, hab⟩ := hedge
          apply hcontra_of_T s(a, b) hab ((Finset.univ.erase a).erase b)
          · intro u hu
            by_cases hua : u = a
            · subst hua; simp
            · by_cases hub : u = b
              · subst hub; simp
              · exfalso; exact hu (Finset.mem_erase.mpr ⟨hub, Finset.mem_erase.mpr ⟨hua, Finset.mem_univ _⟩⟩)
          · intro A
            by_cases hAA1 : A = A1
            · subst hAA1
              have hfilt : ((Finset.univ.erase a).erase b).filter (fun u => H.connectedComponentMk u = A) =
                  (compV A).erase a := by
                ext u
                simp only [compV, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true]
                constructor
                · rintro ⟨⟨_, hua⟩, hA⟩; exact ⟨hua, hA⟩
                · rintro ⟨hua, hA⟩
                  refine ⟨⟨?_, hua⟩, hA⟩
                  intro rfl; exact hA12 (hA.symm.trans hbA2)
              rw [hfilt, Finset.card_erase_of_mem (by simp [compV, haA1])]
              have hodd : Odd (compV A).card := by
                have : A ∈ oddComps := by rw [hodd2]; simp
                exact (Finset.mem_filter.mp this).2
              rcases hodd with ⟨r, hr⟩
              exact ⟨r, by omega⟩
            · by_cases hAA2 : A = A2
              · subst hAA2
                have hfilt : ((Finset.univ.erase a).erase b).filter (fun u => H.connectedComponentMk u = A) =
                    (compV A).erase b := by
                  ext u
                  simp only [compV, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true]
                  constructor
                  · rintro ⟨⟨hub, _⟩, hA⟩; exact ⟨hub, hA⟩
                  · rintro ⟨hub, hA⟩
                    refine ⟨⟨hub, ?_⟩, hA⟩
                    intro rfl; exact hA12 (haA1.symm.trans hA)
                rw [hfilt, Finset.card_erase_of_mem (by simp [compV, hbA2])]
                have hodd : Odd (compV A).card := by
                  have : A ∈ oddComps := by rw [hodd2]; simp
                  exact (Finset.mem_filter.mp this).2
                rcases hodd with ⟨r, hr⟩
                exact ⟨r, by omega⟩
              · have hfilt : ((Finset.univ.erase a).erase b).filter (fun u => H.connectedComponentMk u = A) =
                    compV A := by
                  ext u
                  simp only [compV, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true]
                  constructor
                  · exact fun h => h.2
                  · intro hA
                    refine ⟨⟨?_, ?_⟩, hA⟩
                    · intro rfl; exact hAA2 (hA.symm.trans hbA2)
                    · intro rfl; exact hAA1 (hA.symm.trans haA1)
                rw [hfilt]
                have hnot : A ∉ oddComps := by rw [hodd2]; simp [hAA1, hAA2]
                simp only [oddComps, Finset.mem_filter, Finset.mem_univ, true_and, Nat.not_odd_iff_even] at hnot
                exact hnot
        · push Not at hedge
          have hex3 : ∃ A3 : H.ConnectedComponent, A3 ≠ A1 ∧ A3 ≠ A2 := by
            by_contra hno3
            push Not at hno3
            obtain ⟨x1, hx1⟩ := A1.nonempty_supp
            obtain ⟨x2, hx2⟩ := A2.nonempty_supp
            obtain ⟨p⟩ := hCconn x1 x2
            have hcross : ∀ {u w : V} (q : C.Walk u w),
                H.connectedComponentMk u = A1 → H.connectedComponentMk w = A2 →
                ∃ a b, H.connectedComponentMk a = A1 ∧ H.connectedComponentMk b = A2 ∧ C.Adj a b := by
              intro u w q
              induction q with
              | nil => intro h1' h2'; exact (hA12 (h1'.symm.trans h2')).elim
              | @cons x y z hxy r ih =>
                intro hx' hz'
                by_cases hy1 : H.connectedComponentMk y = A1
                · exact ih hy1 hz'
                · have hy2 : H.connectedComponentMk y = A2 := hno3 _ hy1
                  exact ⟨x, y, hx', hy2, hxy⟩
            obtain ⟨a, b, ha, hb, hab⟩ := hcross p hx1 hx2
            exact hedge a b ha hb hab
          obtain ⟨A3, h31, h32⟩ := hex3
          have hA3_even : Even (compV A3).card := by
            have hnot : A3 ∉ oddComps := by rw [hodd2]; simp [h31, h32]
            simp only [oddComps, Finset.mem_filter, Finset.mem_univ, true_and, Nat.not_odd_iff_even] at hnot
            exact hnot
          have hA3_ge4 : 4 ≤ (compV A3).card := by
            have := hcomp_ge3 A3
            rcases hA3_even with ⟨r, hr⟩; omega
          have hA1_ge3 := hcomp_ge3 A1
          have hA2_ge3 := hcomp_ge3 A2
          have hsub3 : ({A1, A2, A3} : Finset H.ConnectedComponent) ⊆ Finset.univ := Finset.subset_univ _
          have hsum3 : (compV A1).card + (compV A2).card + (compV A3).card ≤ Fintype.card V := by
            have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun A => (compV A).card) hsub3 (fun _ _ _ => Nat.zero_le _)
            rw [hsum_comp] at hle
            have hsum_ins : ∑ A ∈ ({A1, A2, A3} : Finset H.ConnectedComponent), (compV A).card =
                (compV A1).card + (compV A2).card + (compV A3).card := by
              rw [Finset.sum_insert (by simp [hA12, h31.symm]), Finset.sum_pair h32.symm]; omega
            omega
          have hA1_eq3 : (compV A1).card = 3 := by omega
          have hA2_eq3 : (compV A2).card = 3 := by omega
          have hA3_eq4 : (compV A3).card = 4 := by omega
          have hall3 : ∀ u : V, u ∈ compV A1 ∨ u ∈ compV A2 ∨ u ∈ compV A3 := by
            intro u
            by_contra hnot
            push Not at hnot
            let A4 := H.connectedComponentMk u
            have h41 : A4 ≠ A1 := fun h => hnot.1 (by simp [compV, A4, h])
            have h42 : A4 ≠ A2 := fun h => hnot.2.1 (by simp [compV, A4, h])
            have h43 : A4 ≠ A3 := fun h => hnot.2.2 (by simp [compV, A4, h])
            have hsub4 : ({A1, A2, A3, A4} : Finset H.ConnectedComponent) ⊆ Finset.univ := Finset.subset_univ _
            have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun A => (compV A).card) hsub4 (fun _ _ _ => Nat.zero_le _)
            rw [hsum_comp] at hle
            rw [Finset.sum_insert (by simp [hA12, h31.symm, h41.symm]),
                Finset.sum_insert (by simp [h32.symm, h42.symm]),
                Finset.sum_pair h43.symm] at hle
            have := hcomp_ge3 A4
            omega
          have hnb_to_A3 : ∀ u ∈ compV A1 ∪ compV A2, ∀ w ∈ C.neighborFinset u, w ∈ compV A3 := by
            intro u hu w hw
            have huw : C.Adj u w := (mem_neighborFinset C u w).mp hw
            rcases Finset.mem_union.mp hu with hu1 | hu2
            · rcases hall3 w with hw1 | hw2 | hw3
              · exfalso; exact hCHdisj u w huw (hcomp_K3 A1 hA1_eq3 u hu1 w hw1 huw.ne)
              · exfalso
                simp only [compV, Finset.mem_filter, Finset.mem_univ, true_and] at hu1 hw2
                exact hedge u w hu1 hw2 huw
              · exact hw3
            · rcases hall3 w with hw1 | hw2 | hw3
              · exfalso
                simp only [compV, Finset.mem_filter, Finset.mem_univ, true_and] at hu2 hw1
                exact hedge w u hw1 hu2 huw.symm
              · exfalso; exact hCHdisj u w huw (hcomp_K3 A2 hA2_eq3 u hu2 w hw2 huw.ne)
              · exact hw3
          let S12 := compV A1 ∪ compV A2
          let pairs := (S12 ×ˢ compV A3).filter (fun p => C.Adj p.1 p.2)
          have hleft : pairs.card = 12 := by
            have h1 : pairs.card = ∑ u ∈ S12, ((compV A3).filter (fun w => C.Adj u w)).card := by
              rw [Finset.card_filter, Finset.sum_product]
              congr 1; ext u; rw [Finset.card_filter]
            rw [h1]
            have h2 : ∀ u ∈ S12, ((compV A3).filter (fun w => C.Adj u w)).card = 2 := by
              intro u hu
              have heq : (compV A3).filter (fun w => C.Adj u w) = C.neighborFinset u := by
                ext w
                simp only [Finset.mem_filter, mem_neighborFinset]
                exact ⟨fun h => h.2, fun h => ⟨hnb_to_A3 u hu w ((mem_neighborFinset C u w).mpr h), h⟩⟩
              rw [heq]; exact hCdeg u
            rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul]
            have hdisj12 : Disjoint (compV A1) (compV A2) := by
              rw [Finset.disjoint_left]
              intro u hu1 hu2
              simp only [compV, Finset.mem_filter, Finset.mem_univ, true_and] at hu1 hu2
              exact hA12 (hu1.symm.trans hu2)
            have hS12 : S12.card = 6 := by
              rw [Finset.card_union_of_disjoint hdisj12, hA1_eq3, hA2_eq3]
            rw [hS12]
          have hright : pairs.card ≤ 8 := by
            have h1 : pairs.card = ∑ w ∈ compV A3, (S12.filter (fun u => C.Adj u w)).card := by
              rw [Finset.card_filter, Finset.sum_product_right]
              congr 1; ext w; rw [Finset.card_filter]
            rw [h1]
            have h2 : ∀ w ∈ compV A3, (S12.filter (fun u => C.Adj u w)).card ≤ 2 := by
              intro w _
              have hsub : S12.filter (fun u => C.Adj u w) ⊆ C.neighborFinset w := by
                intro u hu
                rw [mem_neighborFinset]
                exact (Finset.mem_filter.mp hu).2.symm
              calc (S12.filter (fun u => C.Adj u w)).card
                  ≤ (C.neighborFinset w).card := Finset.card_le_card hsub
                _ = 2 := hCdeg w
            calc ∑ w ∈ compV A3, (S12.filter (fun u => C.Adj u w)).card
                ≤ ∑ _w ∈ compV A3, 2 := Finset.sum_le_sum h2
              _ = (compV A3).card * 2 := by rw [Finset.sum_const, smul_eq_mul]
              _ = 8 := by rw [hA3_eq4]
          omega
      · have hge3 : 3 ≤ oddComps.card := by omega
        obtain ⟨A1, hA1m⟩ := Finset.card_pos.mp (by omega : 0 < oddComps.card)
        have hcard_er1 : 2 ≤ (oddComps.erase A1).card := by
          rw [Finset.card_erase_of_mem hA1m]; omega
        obtain ⟨A2, hA2m⟩ := Finset.card_pos.mp (by omega : 0 < (oddComps.erase A1).card)
        have hcard_er2 : 1 ≤ ((oddComps.erase A1).erase A2).card := by
          rw [Finset.card_erase_of_mem hA2m]; omega
        obtain ⟨A3, hA3m⟩ := Finset.card_pos.mp (by omega : 0 < ((oddComps.erase A1).erase A2).card)
        have hA2_ne_A1 : A2 ≠ A1 := (Finset.mem_erase.mp hA2m).1
        have hA2_in : A2 ∈ oddComps := (Finset.mem_erase.mp hA2m).2
        have hA3_ne_A2 : A3 ≠ A2 := (Finset.mem_erase.mp hA3m).1
        have hA3_ne_A1 : A3 ≠ A1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hA3m).2).1
        have hA3_in : A3 ∈ oddComps := (Finset.mem_erase.mp (Finset.mem_erase.mp hA3m).2).2
        have hA1_odd : Odd (compV A1).card := (Finset.mem_filter.mp hA1m).2
        have hA2_odd : Odd (compV A2).card := (Finset.mem_filter.mp hA2_in).2
        have hA3_odd : Odd (compV A3).card := (Finset.mem_filter.mp hA3_in).2
        have hA1_ge3 := hcomp_ge3 A1
        have hA2_ge3 := hcomp_ge3 A2
        have hA3_ge3 := hcomp_ge3 A3
        have hsub3 : ({A1, A2, A3} : Finset H.ConnectedComponent) ⊆ Finset.univ := Finset.subset_univ _
        have hsum3 : (compV A1).card + (compV A2).card + (compV A3).card ≤ Fintype.card V := by
          have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun A => (compV A).card) hsub3 (fun _ _ _ => Nat.zero_le _)
          rw [hsum_comp] at hle
          rw [Finset.sum_insert (by simp [hA2_ne_A1.symm, hA3_ne_A1.symm]),
              Finset.sum_pair hA3_ne_A2.symm] at hle
          omega
        have hA1_eq3 : (compV A1).card = 3 := by
          rcases hA1_odd with ⟨r1, hr1⟩; rcases hA2_odd with ⟨r2, hr2⟩; rcases hA3_odd with ⟨r3, hr3⟩; omega
        have hA2_eq3 : (compV A2).card = 3 := by
          rcases hA1_odd with ⟨r1, hr1⟩; rcases hA2_odd with ⟨r2, hr2⟩; rcases hA3_odd with ⟨r3, hr3⟩; omega
        have hA3_eq3 : (compV A3).card = 3 := by
          rcases hA1_odd with ⟨r1, hr1⟩; rcases hA2_odd with ⟨r2, hr2⟩; rcases hA3_odd with ⟨r3, hr3⟩; omega
        have hall3 : ∀ u : V, u ∈ compV A1 ∨ u ∈ compV A2 ∨ u ∈ compV A3 := by
          intro u
          by_contra hnot
          push Not at hnot
          let A4 := H.connectedComponentMk u
          have h41 : A4 ≠ A1 := fun h => hnot.1 (by simp [compV, A4, h])
          have h42 : A4 ≠ A2 := fun h => hnot.2.1 (by simp [compV, A4, h])
          have h43 : A4 ≠ A3 := fun h => hnot.2.2 (by simp [compV, A4, h])
          have hsub4 : ({A1, A2, A3, A4} : Finset H.ConnectedComponent) ⊆ Finset.univ := Finset.subset_univ _
          have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun A => (compV A).card) hsub4 (fun _ _ _ => Nat.zero_le _)
          rw [hsum_comp] at hle
          rw [Finset.sum_insert (by simp [hA2_ne_A1.symm, hA3_ne_A1.symm, h41.symm]),
              Finset.sum_insert (by simp [hA3_ne_A2.symm, h42.symm]),
              Finset.sum_pair h43.symm] at hle
          have := hcomp_ge3 A4
          omega
        have hd12 : Disjoint (compV A1) (compV A2) := by
          rw [Finset.disjoint_left]; intro u h1' h2'
          simp only [compV, Finset.mem_filter, Finset.mem_univ, true_and] at h1' h2'
          exact hA2_ne_A1 (h2'.symm.trans h1')
        have hd13 : Disjoint (compV A1) (compV A3) := by
          rw [Finset.disjoint_left]; intro u h1' h3'
          simp only [compV, Finset.mem_filter, Finset.mem_univ, true_and] at h1' h3'
          exact hA3_ne_A1 (h3'.symm.trans h1')
        have hd23 : Disjoint (compV A2) (compV A3) := by
          rw [Finset.disjoint_left]; intro u h2' h3'
          simp only [compV, Finset.mem_filter, Finset.mem_univ, true_and] at h2' h3'
          exact hA3_ne_A2 (h3'.symm.trans h2')
        exact three_triangles_second_cycle c hCleG hHleG (fun _ _ => Iff.rfl) hCdeg hCHdisj
          (compV A1) (compV A2) (compV A3) hA1_eq3 hA2_eq3 hA3_eq3 hd12 hd13 hd23 hall3
          (hcomp_K3 A1 hA1_eq3) (hcomp_K3 A2 hA2_eq3) (hcomp_K3 A3 hA3_eq3)
