import OMAReductions.R_LovaszPlummerConjecture_sheehan_conjecture_R1

-- Reduction LovaszPlummerConjecture.sheehan_conjecture.R1.H2.R3 of step LovaszPlummerConjecture.sheehan_conjecture.R1.H2
-- Credit: @winsid96

/-!
# A parity criterion for the no-matching branch of Sheehan's conjecture

Keep the rim C and permit any subset of the other edges. For the resulting
graph K count all pairs (H,S) where H is a spanning 2-factor in K and S
contains the root and has no H-edge leaving it. The two open statements
ask for a choice of K making this count even, according as the unused
edges of G contain a triangle or do not. The test imposes only local edge
and degree constraints on H and S.

Disconnected factors cancel by flipping membership outside the root
component. Conversely, a minimal set of chords supporting another tour
leaves exactly two tours. Indeed, a disagreement between two completions
of the same chords propagates around C and forces the common chords to
form a perfect matching, excluded in the assigned branch. No bound on
the number of changed edges is needed.
-/

namespace OMA.R_LovaszPlummerConjecture_sheehan_conjecture_R1_H2_R3

open SimpleGraph LovaszPlummerConjecture Finset
open scoped Classical

/-- The unused edges contain a triangle. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : SimpleGraph V) (r : V), (∀ x, G.degree x = 4) → C ≤ G →
    (∀ x, C.degree x = 2) → C.Connected →
    (¬ ∃ (M : SimpleGraph V) (e : Sym2 V),
        M ≤ G ∧ e ∈ C.edgeSet ∧ (∀ u, M.degree u ≤ 1) ∧
          (∀ u, M.degree u = 0 → u ∈ e) ∧ (∀ f ∈ C.edgeSet, f ∉ M.edgeSet)) →
    (∃ x y z : V, (G \ C).Adj x y ∧ (G \ C).Adj y z ∧ (G \ C).Adj z x) →
    ∃ K : SimpleGraph V, C ≤ K ∧ K ≤ G ∧ Even
      (∑ H ∈ (Finset.univ : Finset (SimpleGraph V)).filter
          (fun H => H ≤ K ∧ ∀ x, H.degree x = 2),
        ((Finset.univ : Finset (Finset V)).filter (fun S => r ∈ S ∧
          ∀ x y, H.Adj x y → (x ∈ S ↔ y ∈ S))).card)

/-- The unused edges are triangle-free. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : SimpleGraph V) (r : V), (∀ x, G.degree x = 4) → C ≤ G →
    (∀ x, C.degree x = 2) → C.Connected →
    (¬ ∃ (M : SimpleGraph V) (e : Sym2 V),
        M ≤ G ∧ e ∈ C.edgeSet ∧ (∀ u, M.degree u ≤ 1) ∧
          (∀ u, M.degree u = 0 → u ∈ e) ∧ (∀ f ∈ C.edgeSet, f ∉ M.edgeSet)) →
    ¬ (∃ x y z : V, (G \ C).Adj x y ∧ (G \ C).Adj y z ∧ (G \ C).Adj z x) →
    ∃ K : SimpleGraph V, C ≤ K ∧ K ≤ G ∧ Even
      (∑ H ∈ (Finset.univ : Finset (SimpleGraph V)).filter
          (fun H => H ≤ K ∧ ∀ x, H.degree x = 2),
        ((Finset.univ : Finset (Finset V)).filter (fun S => r ∈ S ∧
          ∀ x y, H.Adj x y → (x ∈ S ↔ y ∈ S))).card)

section

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/221f49f3299965ac9763a55254922755969d6a37/proofs/oeis-a234644.R1.H1.lean#L421-L456 (via LTS Wiki)
lemma even_card_of_fpf_involution {α : Type*} [DecidableEq α] (s : Finset α)
    (f : α → α) (hmem : ∀ x ∈ s, f x ∈ s) (hinv : ∀ x ∈ s, f (f x) = x)
    (hne : ∀ x ∈ s, f x ≠ x) : Even s.card := by
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | h k ih =>
    rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · exact ⟨0, by simp at hn; omega⟩
    · set t := (s.erase a).erase (f a)
      have hfa : f a ∈ s := hmem a ha
      have hfa_ne : f a ≠ a := hne a ha
      have hfa_in_ea : f a ∈ s.erase a := mem_erase.mpr ⟨hfa_ne, hfa⟩
      have hcard : t.card + 2 = s.card := by
        have h1 := Finset.card_erase_add_one ha
        have h2 := Finset.card_erase_add_one hfa_in_ea
        have ht : t.card = ((s.erase a).erase (f a)).card := rfl
        omega
      have ht_mem : ∀ x ∈ t, f x ∈ t := by
        intro x hx
        have hx1 := mem_erase.mp hx
        have hx2 := mem_erase.mp hx1.2
        have hfx : f x ∈ s := hmem x hx2.2
        refine mem_erase.mpr ⟨?_, mem_erase.mpr ⟨?_, hfx⟩⟩
        · intro heq
          have := congrArg f heq
          rw [hinv x hx2.2, hinv a ha] at this
          exact hx2.1 this
        · intro heq
          have := congrArg f heq
          rw [hinv x hx2.2] at this
          exact hx1.1 this
      have ht_even : Even t.card :=
        ih t.card (by omega) t ht_mem
          (fun x hx => hinv x (mem_of_mem_erase (mem_of_mem_erase hx)))
          (fun x hx => hne x (mem_of_mem_erase (mem_of_mem_erase hx))) rfl
      rcases ht_even with ⟨r, hr⟩
      exact ⟨r + 1, by omega⟩

lemma spread {V : Type} {G : SimpleGraph V} (P : V → Prop)
    (step : ∀ x y, G.Adj x y → P x → P y) {x y : V}
    (hr : G.Reachable x y) (h : P x) : P y := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => exact h
  | cons e p ih => exact ih (step _ _ e h)

/-- Rooted colorings are counted with odd multiplicity exactly in
the connected case. Flip all colors outside the root's component. -/
theorem color_parity {V : Type} [Fintype V] [DecidableEq V] (r : V) (H : SimpleGraph V) :
    Odd ((Finset.univ : Finset (Finset V)).filter (fun S => r ∈ S ∧
        ∀ x y, H.Adj x y → (x ∈ S ↔ y ∈ S))).card ↔ H.Connected := by
  let B := (Finset.univ : Finset (Finset V)).filter (fun S => r ∈ S ∧
    ∀ x y, H.Adj x y → (x ∈ S ↔ y ∈ S))
  change Odd B.card ↔ H.Connected
  constructor
  · intro ho
    by_contra h
    have he : ∃ z, ¬ H.Reachable r z := by
      by_contra! h'
      exact h ((connected_iff_exists_forall_reachable H).mpr ⟨r, h'⟩)
    obtain ⟨z, hz⟩ := he
    let flip := fun S : Finset V =>
      (Finset.univ : Finset V).filter fun x => (H.Reachable r x ↔ x ∈ S)
    have iff_flip (S : Finset V) (x : V) : x ∈ flip S ↔ (H.Reachable r x ↔ x ∈ S) := by
      simp only [flip, mem_filter, mem_univ, true_and]
    apply (Nat.not_even_iff_odd.mpr ho)
    apply even_card_of_fpf_involution B flip
    · intro S hS
      obtain ⟨hr, hc⟩ := (mem_filter.mp hS).2
      refine mem_filter.mpr ⟨mem_univ _, (iff_flip S r).mpr (iff_of_true .rfl hr), ?_⟩
      intro x y hxy
      have hrxy : H.Reachable r x ↔ H.Reachable r y :=
        ⟨fun ht => ht.trans hxy.reachable, fun ht => ht.trans hxy.symm.reachable⟩
      rw [iff_flip, iff_flip, hrxy, hc x y hxy]
    · intro S _
      ext x
      rw [iff_flip, iff_flip]
      tauto
    · intro S _ hf
      have hx := iff_flip S z
      rw [hf] at hx
      tauto
  · intro hc
    have hb : B = {Finset.univ} := by
      ext S
      rw [mem_singleton]
      constructor
      · intro h
        obtain ⟨hr, hxy⟩ := (mem_filter.mp h).2
        ext x
        exact iff_of_true (spread (fun x => x ∈ S) (fun a b hab => (hxy a b hab).mp)
          (hc.preconnected r x) hr) (mem_univ _)
      · rintro rfl
        simp [B]
    rw [hb, card_singleton]
    exact odd_one

end

section

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/221f49f3299965ac9763a55254922755969d6a37/reductions/LovaszPlummerConjecture.sheehan_conjecture.R2.H2.R1.H2.R1.lean#L14-L22 (via LTS Wiki)
lemma rim_degree {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {v : V} {c : G.Walk v v} (hc : IsHamiltonianCycle G c)
    [DecidableRel c.toSubgraph.spanningCoe.Adj] (x : V) :
    c.toSubgraph.spanningCoe.degree x = 2 := by
  let R := c.toSubgraph.spanningCoe
  have hcard : (R.neighborSet x).ncard = R.degree x := by
    rw [Set.ncard_eq_toFinset_card']
    exact R.card_neighborFinset_eq_degree x
  exact hcard.symm.trans (hc.1.ncard_neighborSet_toSubgraph_eq_two (hc.2 x))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/221f49f3299965ac9763a55254922755969d6a37/reductions/LovaszPlummerConjecture.sheehan_conjecture.R1.H2.R2.lean#L39-L45 (via LTS Wiki)
lemma cycle_edges_nonempty {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V)
    {v : V} {c : G.Walk v v} (hc : IsHamiltonianCycle G c) :
    ∃ e : Sym2 V, e ∈ c.edges := by
  cases c with
  | nil => exact absurd rfl hc.1.ne_nil
  | cons _ _ => exact ⟨_, List.mem_cons_self⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/221f49f3299965ac9763a55254922755969d6a37/reductions/LovaszPlummerConjecture.sheehan_conjecture.R2.H2.R1.H2.R1.lean#L43-L192 (via LTS Wiki)
lemma connected_two_regular_hamiltonian_cycle {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hreg : ∀ v : V, G.degree v = 2) :
    ∃ (u : V) (c : G.Walk u u), c.IsHamiltonianCycle ∧ ∀ e ∈ G.edgeSet, e ∈ c.edges := by
  have hedg_card : G.edgeFinset.card = Fintype.card V := by
    have hsum := G.sum_degrees_eq_twice_card_edges
    have hsum_reg : (∑ v : V, G.degree v) = 2 * Fintype.card V := by
      simp [hreg, mul_comm]
    omega
  have hnot_acyc : ¬ G.IsAcyclic := by
    intro hacyc
    have hT : G.IsTree := ⟨hconn, hacyc⟩
    have htree_card := hT.card_edgeFinset
    omega
  have hex_cycle : ∃ (u : V) (c : G.Walk u u), c.IsCycle := by
    unfold SimpleGraph.IsAcyclic at hnot_acyc
    push Not at hnot_acyc
    rcases hnot_acyc with ⟨u, c, hc⟩
    exact ⟨u, c, hc⟩
  obtain ⟨u, c, hc⟩ := hex_cycle
  have hclosed : ∀ x ∈ c.support, ∀ w : V, G.Adj x w → w ∈ c.support := by
    intro x hx w hxw
    let c' : G.Walk x x := c.rotate x hx
    have hc' : c'.IsCycle := (SimpleGraph.Walk.isCycle_rotate hx).mpr hc
    have hlen3 : 3 ≤ c'.length := hc'.three_le_length
    have hmem_rot : ∀ z : V, z ∈ c'.support ↔ z ∈ c.support :=
      fun z => SimpleGraph.Walk.mem_support_rotate_iff c x hx
    cases hc'_eq : c' with
    | nil =>
        rw [hc'_eq] at hlen3
        simp at hlen3
    | @cons _ y₁ _ hadj₁ tail =>
        rw [hc'_eq] at hc' hlen3
        have htail_len : 2 ≤ tail.length := by
          simp only [SimpleGraph.Walk.length_cons] at hlen3
          omega
        rw [SimpleGraph.Walk.cons_isCycle_iff] at hc'
        rcases hc' with ⟨_, hs_not_edges⟩
        have hr_pos : 0 < tail.reverse.length := by
          rw [SimpleGraph.Walk.length_reverse]
          omega
        cases hr_eq : tail.reverse with
        | nil =>
            rw [hr_eq] at hr_pos
            simp at hr_pos
        | @cons _ y₂ _ hadj₂ rtail =>
            have hy₁_in : y₁ ∈ c.support := by
              rw [← hmem_rot y₁, hc'_eq]
              simp
            have hy₂_in : y₂ ∈ c.support := by
              rw [← hmem_rot y₂, hc'_eq]
              have hy₂_rev : y₂ ∈ tail.reverse.support := by
                rw [hr_eq]
                simp
              rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hy₂_rev
              exact List.mem_cons_of_mem x hy₂_rev
            have hy₁₂_ne : y₁ ≠ y₂ := by
              intro heq
              subst heq
              have he_rev : s(x, y₁) ∈ tail.reverse.edges := by
                rw [hr_eq]
                simp
              rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at he_rev
              exact hs_not_edges he_rev
            let pair : Finset V := {y₁, y₂}
            have hpair_sub : pair ⊆ G.neighborFinset x := by
              intro z hz
              simp only [pair, Finset.mem_insert, Finset.mem_singleton] at hz
              rw [SimpleGraph.mem_neighborFinset]
              rcases hz with rfl | rfl
              · exact hadj₁
              · exact hadj₂
            have hpair_card : pair.card = (G.neighborFinset x).card := by
              rw [SimpleGraph.card_neighborFinset_eq_degree, hreg x]
              simp [pair, hy₁₂_ne]
            have hpair_eq : pair = G.neighborFinset x :=
              Finset.eq_of_subset_of_card_le hpair_sub (le_of_eq hpair_card.symm)
            have hw_pair : w ∈ pair := by
              rw [hpair_eq, SimpleGraph.mem_neighborFinset]
              exact hxw
            simp only [pair, Finset.mem_insert, Finset.mem_singleton] at hw_pair
            rcases hw_pair with rfl | rfl
            · exact hy₁_in
            · exact hy₂_in
  have hall_supp : ∀ z : V, z ∈ c.support := by
    intro z
    obtain ⟨p⟩ := hconn u z
    have hwalk : ∀ {a b : V} (q : G.Walk a b), a ∈ c.support → b ∈ c.support := by
      intro a b q
      induction q with
      | nil => exact fun ha => ha
      | @cons a₁ b₁ _ hadj qtail ih =>
          intro ha₁
          exact ih (hclosed a₁ ha₁ b₁ hadj)
    exact hwalk p c.start_mem_support
  have hall_tail : ∀ z : V, z ∈ c.support.tail := by
    intro z
    by_cases hzu : z = u
    · subst hzu
      exact c.end_mem_tail_support hc.not_nil
    · have hz_supp := hall_supp z
      cases hc_supp : c.support with
      | nil =>
          exact False.elim (c.support_ne_nil hc_supp)
      | cons head tail_list =>
          have hhead : head = u := by
            have h0 := c.head_support
            simp [hc_supp] at h0
            exact h0
          rw [hc_supp] at hz_supp
          simp only [List.tail_cons]
          simp only [List.mem_cons] at hz_supp
          rcases hz_supp with rfl | htail_mem
          · exact False.elim (hzu hhead)
          · exact htail_mem
  have htail_nodup : c.support.tail.Nodup := hc.support_nodup
  have htail_finset : c.support.tail.toFinset = Finset.univ := by
    ext z
    simp [hall_tail z]
  have hc_len : c.length = Fintype.card V := by
    have hlen_tail : c.support.tail.length = c.length := by
      have hls := c.length_support
      cases hcs : c.support with
      | nil => exact False.elim (c.support_ne_nil hcs)
      | cons _ tl =>
          rw [hcs] at hls
          simp only [List.tail_cons, List.length_cons] at hls ⊢
          omega
    calc
      c.length = c.support.tail.length := hlen_tail.symm
      _ = c.support.tail.toFinset.card := (List.toFinset_card_of_nodup htail_nodup).symm
      _ = (Finset.univ : Finset V).card := congrArg Finset.card htail_finset
      _ = Fintype.card V := Finset.card_univ
  have hc_ham : c.IsHamiltonianCycle :=
    SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨hc, hc_len⟩
  have hedges_sub : c.edges.toFinset ⊆ G.edgeFinset := by
    intro e he
    rw [List.mem_toFinset] at he
    rw [SimpleGraph.mem_edgeFinset]
    exact c.edges_subset_edgeSet he
  have hedges_card : c.edges.toFinset.card = G.edgeFinset.card := by
    rw [List.toFinset_card_of_nodup hc.edges_nodup, SimpleGraph.Walk.length_edges, hc_len,
      hedg_card]
  have hedges_eq : c.edges.toFinset = G.edgeFinset :=
    Finset.eq_of_subset_of_card_le hedges_sub (le_of_eq hedges_card.symm)
  refine ⟨u, c, hc_ham, ?_⟩
  intro e he
  have he_fin : e ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr he
  rw [← hedges_eq, List.mem_toFinset] at he_fin
  exact he_fin

end

section

/-- A discrepancy at one vertex takes up both incident rim edges,
so it propagates to the next vertex in either direction. -/
lemma discrepancy {V : Type} [Fintype V] [DecidableEq V] (C H K : SimpleGraph V)
    (he : H ⊔ C = K ⊔ C) (x : V) (hc : C.degree x = 2)
    (hh : H.degree x = 2) (hk : K.degree x = 2)
    (hne : H.neighborFinset x ≠ K.neighborFinset x) :
    (H \ C).degree x = 1 ∧
      ∀ y, C.Adj x y → H.neighborFinset y ≠ K.neighborFinset y := by
  have diff (A B : SimpleGraph V) (ha : A.degree x = 2) (hb : B.degree x = 2)
      (h : A.neighborFinset x ≠ B.neighborFinset x) :
      ∃ y, A.Adj x y ∧ ¬ B.Adj x y := by
    by_contra! h'
    apply h
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      exact (mem_neighborFinset _ _ _).mpr (h' y ((mem_neighborFinset _ _ _).mp hy))
    · rw [card_neighborFinset_eq_degree, card_neighborFinset_eq_degree, ha, hb]
  obtain ⟨p, hp, hp'⟩ := diff H K hh hk hne
  obtain ⟨q, hq, hq'⟩ := diff K H hk hh (Ne.symm hne)
  have hpq : p ≠ q := by rintro rfl; exact hp' hq
  have hpc : C.Adj x p := by
    have h : (H ⊔ C).Adj x p := Or.inl hp
    rw [he] at h
    exact (show K.Adj x p ∨ C.Adj x p from h).resolve_left hp'
  have hqc : C.Adj x q := by
    have h : (K ⊔ C).Adj x q := Or.inl hq
    rw [← he] at h
    exact (show H.Adj x q ∨ C.Adj x q from h).resolve_left hq'
  have hpair : C.neighborFinset x = {p,q} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · simp [Finset.insert_subset_iff, hpc, hqc]
    · rw [card_neighborFinset_eq_degree, hc]
      simp [hpq]
  constructor
  · have herase : (H \ C).neighborFinset x = (H.neighborFinset x).erase p := by
      rw [neighborFinset_sdiff, hpair]
      ext y
      by_cases hy : y = q
      · subst y
        simp [hq']
      · simp [hy, and_comm]
    rw [← card_neighborFinset_eq_degree, herase, Finset.card_erase_of_mem
      ((mem_neighborFinset _ _ _).mpr hp), card_neighborFinset_eq_degree, hh]
  · intro y hy heq
    have hyc := (mem_neighborFinset _ _ _).mpr hy
    rw [hpair, mem_insert, mem_singleton] at hyc
    have hiff : H.Adj y x ↔ K.Adj y x := by
      rw [← mem_neighborFinset, ← mem_neighborFinset, heq]
    rcases hyc with rfl | rfl
    · exact hp' (hiff.mp hp.symm).symm
    · exact hq' (hiff.mpr hq.symm).symm

end

section

/-- Forget the colorings modulo two. -/
lemma sum_parity {V : Type} [Fintype V] [DecidableEq V] (r : V) (K : SimpleGraph V) :
    Even (∑ H ∈ (Finset.univ : Finset (SimpleGraph V)).filter
        (fun H => H ≤ K ∧ ∀ x, H.degree x = 2),
      ((Finset.univ : Finset (Finset V)).filter (fun S => r ∈ S ∧
        ∀ x y, H.Adj x y → (x ∈ S ↔ y ∈ S))).card) ↔ Even ((Finset.univ : Finset (SimpleGraph V)).filter
      (fun H => H ≤ K ∧ (∀ x, H.degree x = 2) ∧ H.Connected)).card := by
  rw [Finset.even_sum_iff_even_card_odd]
  apply iff_of_eq
  apply congrArg (fun S : Finset (SimpleGraph V) => Even S.card)
  ext H
  simp only [mem_filter, mem_univ, true_and, color_parity, and_assoc]

/-- A spanning graph of degree two that is connected gives a spanning cycle
in the original graph, with exactly the specified edge set. -/
lemma realize {V : Type} [Fintype V] [DecidableEq V] (G H : SimpleGraph V) (hle : H ≤ G)
    (hd : ∀ u, H.degree u = 2) (hc : H.Connected) :
    ∃ w : V, ∃ d : G.Walk w w, IsHamiltonianCycle G d ∧ d.toSubgraph.spanningCoe = H := by
  obtain ⟨w, c, hh, he⟩ := connected_two_regular_hamiltonian_cycle H hc hd
  have h : ∀ e ∈ c.edges, e ∈ G.edgeSet :=
    fun e h' => edgeSet_mono hle (c.edges_subset_edgeSet h')
  refine ⟨w, c.transfer G h, ⟨hh.isCycle.transfer h, fun u => ?_⟩, ?_⟩
  · rw [Walk.support_transfer]
    exact hh.mem_support u
  · apply SimpleGraph.edgeSet_injective
    ext e
    rw [Subgraph.edgeSet_spanningCoe, Walk.mem_edges_toSubgraph, Walk.edges_transfer]
    exact ⟨fun h' => c.edges_subset_edgeSet h', he e⟩

lemma rim_connected {V : Type} {G : SimpleGraph V} {v : V} {c : G.Walk v v}
    (hc : IsHamiltonianCycle G c) : c.toSubgraph.spanningCoe.Connected := by
  let C := c.toSubgraph.spanningCoe
  have he : ∀ e ∈ c.edges, e ∈ C.edgeSet := by
    intro e h
    exact (c.mem_edges_toSubgraph.mpr h : e ∈ c.toSubgraph.edgeSet)
  apply (connected_iff_exists_forall_reachable C).mpr
  refine ⟨v, fun x => ?_⟩
  have hx : x ∈ (c.transfer C he).support := by rw [Walk.support_transfer]; exact hc.2 x
  exact ⟨(c.transfer C he).takeUntil x hx⟩

lemma rim_ext {V : Type} [DecidableEq V] {G : SimpleGraph V} {v w : V}
    {c : G.Walk v v} {d : G.Walk w w} :
    d.edges.toFinset = c.edges.toFinset ↔ d.toSubgraph.spanningCoe = c.toSubgraph.spanningCoe := by
  constructor
  · intro h
    apply SimpleGraph.edgeSet_injective
    ext e
    rw [Subgraph.edgeSet_spanningCoe, Subgraph.edgeSet_spanningCoe, Walk.mem_edges_toSubgraph,
      Walk.mem_edges_toSubgraph, ← List.mem_toFinset, ← List.mem_toFinset, h]
  · intro h
    ext e
    rw [List.mem_toFinset, List.mem_toFinset, ← Walk.mem_edges_toSubgraph, ← Walk.mem_edges_toSubgraph,
      ← Subgraph.edgeSet_spanningCoe, ← Subgraph.edgeSet_spanningCoe, h]

end

section

/-- Under the no-matching hypothesis a spanning 2-factor is uniquely
determined by its edges outside the rim, even if disconnected. -/
theorem chords_injective {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {r : V} (c : G.Walk r r) (hc : IsHamiltonianCycle G c)
    (hm : (¬ ∃ (M : SimpleGraph V) (e : Sym2 V),
        M ≤ G ∧ e ∈ c.edges ∧ (∀ u, M.degree u ≤ 1) ∧
          (∀ u, M.degree u = 0 → u ∈ e) ∧ (∀ f ∈ c.edges, f ∉ M.edgeSet))) (hconn : c.toSubgraph.spanningCoe.Connected)
    (H K : SimpleGraph V) (hH : H ≤ G) (hh : ∀ x, H.degree x = 2)
    (hk : ∀ x, K.degree x = 2)
    (he : H ⊔ c.toSubgraph.spanningCoe = K ⊔ c.toSubgraph.spanningCoe) :
    H = K := by
  let C := c.toSubgraph.spanningCoe
  let P := fun x => H.neighborFinset x ≠ K.neighborFinset x
  by_contra hne
  have hex : ∃ x, P x := by
    by_contra! h
    apply hne
    ext x y
    have hxy : H.neighborFinset x = K.neighborFinset x := not_ne_iff.mp (h x)
    rw [← mem_neighborFinset, ← mem_neighborFinset, hxy]
  obtain ⟨x, hx⟩ := hex
  have hall (u : V) : P u :=
    spread (G := C) P (fun a b hab ha =>
      (discrepancy C H K he a (rim_degree hc a) (hh a) (hk a) ha).2 b hab)
      (hconn.preconnected x u) hx
  have hone (u : V) : (H \ C).degree u = 1 :=
    (discrepancy C H K he u (rim_degree hc u) (hh u) (hk u) (hall u)).1
  obtain ⟨e, hec⟩ := cycle_edges_nonempty G hc
  have via_set (M : SimpleGraph V) [DecidableRel M.Adj] (u : V) :
      M.degree u = (M.neighborSet u).ncard := by
    symm
    rw [Set.ncard_eq_toFinset_card']
    exact M.card_neighborFinset_eq_degree u
  simp only [via_set] at hm
  have hsize (u : V) : ((H \ C).neighborSet u).ncard = 1 :=
    (via_set (H \ C) u).symm.trans (hone u)
  apply hm
  refine ⟨H \ C, e, le_trans sdiff_le hH, hec, fun u => (hsize u).le, ?_, ?_⟩
  · intro u hu
    rw [hsize u] at hu
    contradiction
  · intro f hf hmem
    rw [edgeSet_sdiff] at hmem
    apply hmem.2
    unfold C
    rw [Subgraph.edgeSet_spanningCoe]
    exact c.mem_edges_toSubgraph.mpr hf

end

section

/-- Within a minimal choice of permitted chords supporting any second
cycle, there are exactly two connected spanning factors of degree two. -/
theorem isolate_pair {V : Type} [Fintype V] [DecidableEq V] (G C : SimpleGraph V)
    (hle : C ≤ G) (hd : ∀ x, C.degree x = 2) (hc : C.Connected)
    (hinj : ∀ H J : SimpleGraph V, H ≤ G → (∀ x, H.degree x = 2) →
      (∀ x, J.degree x = 2) → H ⊔ C = J ⊔ C → H = J)
    (ha : ∃ H : SimpleGraph V, H ≤ G ∧ (∀ x, H.degree x = 2) ∧ H.Connected ∧ H ≠ C) :
    ∃ K : SimpleGraph V, C ≤ K ∧ K ≤ G ∧ ((Finset.univ : Finset (SimpleGraph V)).filter
      (fun H => H ≤ K ∧ (∀ x, H.degree x = 2) ∧ H.Connected)).card = 2 := by
  let P := fun H : SimpleGraph V => H ≤ G ∧ (∀ x, H.degree x = 2) ∧ H.Connected ∧ H ≠ C
  obtain ⟨H, ⟨hH, hdH, hcH, hnH⟩, hmin⟩ :=
    exists_minimalFor_of_wellFoundedLT P (fun J => J ⊔ C) ha
  let K := H ⊔ C
  have hkg : K ≤ G := sup_le hH hle
  refine ⟨K, le_sup_right, hkg, ?_⟩
  have heq : ((Finset.univ : Finset (SimpleGraph V)).filter
      (fun H => H ≤ K ∧ (∀ x, H.degree x = 2) ∧ H.Connected)) = {H, C} := by
    ext J
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hj, hdj, hcj⟩
      by_cases h : J = C
      · exact Or.inr h
      left
      have hsub : J ⊔ C ≤ H ⊔ C := sup_le hj le_sup_right
      have hother : H ⊔ C ≤ J ⊔ C := hmin (j := J) ⟨hj.trans hkg, hdj, hcj, h⟩ hsub
      exact hinj J H (hj.trans hkg) hdj hdH (le_antisymm hsub hother)
    · rintro (rfl | rfl)
      · exact ⟨le_sup_left, hdH, hcH⟩
      · exact ⟨le_sup_right, hd, hc⟩
  rw [heq]
  simp [hnH]

/-- An even coloring count forces a connected spanning 2-factor besides C. -/
theorem detect {V : Type} [Fintype V] [DecidableEq V] (C K : SimpleGraph V)
    (hle : C ≤ K) (hd : ∀ x, C.degree x = 2) (hc : C.Connected)
    (r : V) (ht : Even (∑ H ∈ (Finset.univ : Finset (SimpleGraph V)).filter
        (fun H => H ≤ K ∧ ∀ x, H.degree x = 2),
      ((Finset.univ : Finset (Finset V)).filter (fun S => r ∈ S ∧
        ∀ x y, H.Adj x y → (x ∈ S ↔ y ∈ S))).card)) :
    ∃ H : SimpleGraph V, H ≤ K ∧ (∀ x, H.degree x = 2) ∧ H.Connected ∧ H ≠ C := by
  by_contra! hall
  have heq : ((Finset.univ : Finset (SimpleGraph V)).filter
      (fun H => H ≤ K ∧ (∀ x, H.degree x = 2) ∧ H.Connected)) = {C} := by
    ext H
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨hK, hh, hconn⟩
      exact hall H hK hh hconn
    · rintro rfl
      exact ⟨hle, hd, hc⟩
  have he := (sum_parity r K).mp ht
  rw [heq, card_singleton] at he
  exact (Nat.not_even_iff_odd.mpr odd_one) he

end

/-- The parity conditions are necessary as well as sufficient. -/
theorem converse (h : OMA.R_LovaszPlummerConjecture_sheehan_conjecture_R1.H2) : H1 ∧ H2 := by
  have aux : ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (C : SimpleGraph V) (r : V), (∀ x, G.degree x = 4) → C ≤ G →
    (∀ x, C.degree x = 2) → C.Connected →
    (¬ ∃ (M : SimpleGraph V) (e : Sym2 V),
        M ≤ G ∧ e ∈ C.edgeSet ∧ (∀ u, M.degree u ≤ 1) ∧
          (∀ u, M.degree u = 0 → u ∈ e) ∧ (∀ f ∈ C.edgeSet, f ∉ M.edgeSet)) →
      ∃ K : SimpleGraph V, C ≤ K ∧ K ≤ G ∧ Even
      (∑ H ∈ (Finset.univ : Finset (SimpleGraph V)).filter
          (fun H => H ≤ K ∧ ∀ x, H.degree x = 2),
        ((Finset.univ : Finset (Finset V)).filter (fun S => r ∈ S ∧
          ∀ x y, H.Adj x y → (x ∈ S ↔ y ∈ S))).card) := by
    intro V _ _ G _ C r hfour hle hd hcon hm
    obtain ⟨v, c, hc, hce⟩ := realize G C hle hd hcon
    have hmem (e : Sym2 V) : e ∈ c.edges ↔ e ∈ C.edgeSet := by
      rw [← Walk.mem_edges_toSubgraph, ← Subgraph.edgeSet_spanningCoe, hce]
    have hm' : (¬ ∃ (M : SimpleGraph V) (e : Sym2 V),
        M ≤ G ∧ e ∈ c.edges ∧ (∀ u, M.degree u ≤ 1) ∧
          (∀ u, M.degree u = 0 → u ∈ e) ∧ (∀ f ∈ c.edges, f ∉ M.edgeSet)) := by
      simpa only [hmem] using hm
    have hinj := chords_injective G c hc hm' (rim_connected hc)
    rw [hce] at hinj
    obtain ⟨w, d, hd', hne⟩ := h G hfour v c hc hm'
    have hdiff : d.toSubgraph.spanningCoe ≠ C := by
      intro heq
      exact hne (rim_ext.mpr (heq.trans hce.symm))
    obtain ⟨K, hck, hkg, htwo⟩ := isolate_pair G C hle hd hcon hinj
      ⟨d.toSubgraph.spanningCoe, d.toSubgraph.spanningCoe_le,
        fun x => rim_degree hd' x, rim_connected hd', hdiff⟩
    refine ⟨K, hck, hkg, (sum_parity r K).mpr ?_⟩
    rw [htwo]
    exact ⟨1, rfl⟩
  constructor <;> intro V _ _ G _ C r hfour hle hd hcon hm _ <;>
    exact aux G C r hfour hle hd hcon hm

theorem main : H1 → H2 → OMA.R_LovaszPlummerConjecture_sheehan_conjecture_R1.H2 := by
  intro h₁ h₂ V _ _ G _ hfour r c hc hm
  let C := c.toSubgraph.spanningCoe
  have hd : ∀ x, C.degree x = 2 := fun x => rim_degree hc x
  have hconn := rim_connected hc
  have hle : C ≤ G := c.toSubgraph.spanningCoe_le
  have hmem (e : Sym2 V) : e ∈ C.edgeSet ↔ e ∈ c.edges := by
    unfold C
    rw [Subgraph.edgeSet_spanningCoe, Walk.mem_edges_toSubgraph]
  have hm' : (¬ ∃ (M : SimpleGraph V) (e : Sym2 V),
        M ≤ G ∧ e ∈ C.edgeSet ∧ (∀ u, M.degree u ≤ 1) ∧
          (∀ u, M.degree u = 0 → u ∈ e) ∧ (∀ f ∈ C.edgeSet, f ∉ M.edgeSet)) := by
    simpa only [hmem] using hm
  have hex : ∃ K : SimpleGraph V, C ≤ K ∧ K ≤ G ∧ Even
      (∑ H ∈ (Finset.univ : Finset (SimpleGraph V)).filter
          (fun H => H ≤ K ∧ ∀ x, H.degree x = 2),
        ((Finset.univ : Finset (Finset V)).filter (fun S => r ∈ S ∧
          ∀ x y, H.Adj x y → (x ∈ S ↔ y ∈ S))).card) := by
    by_cases htri : (∃ x y z : V, (G \ C).Adj x y ∧ (G \ C).Adj y z ∧ (G \ C).Adj z x)
    · exact h₁ G C r hfour hle hd hconn hm' htri
    · exact h₂ G C r hfour hle hd hconn hm' htri
  obtain ⟨K, hck, hkg, htest⟩ := hex
  obtain ⟨H, hhk, hh, hconnH, hne⟩ := detect C K hck hd hconn r htest
  obtain ⟨w, d, hd', heq⟩ := realize G H (hhk.trans hkg) hh hconnH
  exact ⟨w, d, hd', fun he => hne (heq.symm.trans (rim_ext.mp he))⟩

end OMA.R_LovaszPlummerConjecture_sheehan_conjecture_R1_H2_R3
