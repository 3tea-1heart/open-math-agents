import OMAReductions.R_Erdos128_erdos_128_R3_H1_R3_H2_R1

/-
Step Erdos128.erdos_128.R3.H1.R3.H2.R1.H1:
Since 4 | Fintype.card V and Fintype.card V <= 10, Fintype.card V is 0, 4, or 8.
Using a 3-coloring C0, C1, C2 of G:
- |V| = 0: S = empty set works.
- |V| = 4: some color class has size >= 2 and 0 induced edges.
- |V| = 8: if some color class has size >= 4, it has 0 induced edges; otherwise the three
  classes have sizes 3, 3, 2. For u in the class of size 2, if u has <= 1 neighbor in one
  of the size-3 classes C, then insert u C has size 4 and <= 1 induced edge (50 * 1 <= 64);
  otherwise u has >= 2 neighbors in each size-3 class, and their union is an independent
  set of size >= 4 (since G is triangle-free) with 0 induced edges.
-/

namespace Erdos128R3H1R3H2

open Finset SimpleGraph

private lemma induce_edgeSet_ncard_zero {V : Type} (G : SimpleGraph V) (S : Set V)
    (hind : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) :
    (G.induce S).edgeSet.ncard = 0 := by
  have hempty : (G.induce S).edgeSet = ∅ := by
    ext e
    simp only [Set.mem_empty_iff_false, iff_false]
    intro he
    induction e using Sym2.ind with
    | _ a b =>
      exact hind a.1 a.2 b.1 b.2 he
  rw [hempty, Set.ncard_empty]

private lemma induce_edgeSet_ncard_insert_le_one {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (I : Finset V) (u : V)
    (hind : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y)
    (hdeg : (I.filter (G.Adj u)).card ≤ 1) :
    (G.induce ((insert u I : Finset V) : Set V)).edgeSet.ncard ≤ 1 := by
  have hsub : (G.induce ((insert u I : Finset V) : Set V)).edgeSet.Subsingleton := by
    intro e₁ he₁ e₂ he₂
    induction e₁ using Sym2.ind with
    | _ a₁ b₁ =>
      induction e₂ using Sym2.ind with
      | _ a₂ b₂ =>
        have h1 : G.Adj a₁.1 b₁.1 := he₁
        have h2 : G.Adj a₂.1 b₂.1 := he₂
        have ha₁ : a₁.1 = u ∨ a₁.1 ∈ I := Finset.mem_insert.mp (Finset.mem_coe.mp a₁.2)
        have hb₁ : b₁.1 = u ∨ b₁.1 ∈ I := Finset.mem_insert.mp (Finset.mem_coe.mp b₁.2)
        have ha₂ : a₂.1 = u ∨ a₂.1 ∈ I := Finset.mem_insert.mp (Finset.mem_coe.mp a₂.2)
        have hb₂ : b₂.1 = u ∨ b₂.1 ∈ I := Finset.mem_insert.mp (Finset.mem_coe.mp b₂.2)
        have huniq : ∀ x ∈ I, ∀ y ∈ I, G.Adj u x → G.Adj u y → x = y := by
          intro x hx y hy hux huy
          exact Finset.card_le_one.mp hdeg x
            (Finset.mem_filter.mpr ⟨hx, hux⟩) y (Finset.mem_filter.mpr ⟨hy, huy⟩)
        rcases ha₁ with ha₁u | ha₁I <;> rcases hb₁ with hb₁u | hb₁I
        · rw [ha₁u, hb₁u] at h1
          exact absurd h1 (G.loopless.irrefl u)
        · rw [ha₁u] at h1
          rcases ha₂ with ha₂u | ha₂I <;> rcases hb₂ with hb₂u | hb₂I
          · rw [ha₂u, hb₂u] at h2
            exact absurd h2 (G.loopless.irrefl u)
          · rw [ha₂u] at h2
            have hEq : b₁.1 = b₂.1 := huniq b₁.1 hb₁I b₂.1 hb₂I h1 h2
            have haEq : a₁ = a₂ := Subtype.ext (ha₁u.trans ha₂u.symm)
            have hbEq : b₁ = b₂ := Subtype.ext hEq
            rw [haEq, hbEq]
          · rw [hb₂u] at h2
            have hEq : b₁.1 = a₂.1 := huniq b₁.1 hb₁I a₂.1 ha₂I h1 h2.symm
            have haEq : a₁ = b₂ := Subtype.ext (ha₁u.trans hb₂u.symm)
            have hbEq : b₁ = a₂ := Subtype.ext hEq
            rw [haEq, hbEq, Sym2.eq_swap]
          · exact absurd h2 (hind a₂.1 ha₂I b₂.1 hb₂I)
        · rw [hb₁u] at h1
          rcases ha₂ with ha₂u | ha₂I <;> rcases hb₂ with hb₂u | hb₂I
          · rw [ha₂u, hb₂u] at h2
            exact absurd h2 (G.loopless.irrefl u)
          · rw [ha₂u] at h2
            have hEq : a₁.1 = b₂.1 := huniq a₁.1 ha₁I b₂.1 hb₂I h1.symm h2
            have haEq : a₁ = b₂ := Subtype.ext hEq
            have hbEq : b₁ = a₂ := Subtype.ext (hb₁u.trans ha₂u.symm)
            rw [haEq, hbEq, Sym2.eq_swap]
          · rw [hb₂u] at h2
            have hEq : a₁.1 = a₂.1 := huniq a₁.1 ha₁I a₂.1 ha₂I h1.symm h2.symm
            have haEq : a₁ = a₂ := Subtype.ext hEq
            have hbEq : b₁ = b₂ := Subtype.ext (hb₁u.trans hb₂u.symm)
            rw [haEq, hbEq]
          · exact absurd h2 (hind a₂.1 ha₂I b₂.1 hb₂I)
        · exact absurd h1 (hind a₁.1 ha₁I b₁.1 hb₁I)
  rcases hsub.eq_empty_or_singleton with h | ⟨e, h⟩
  · rw [h, Set.ncard_empty]; omega
  · rw [h, Set.ncard_singleton]

private lemma no_adj_of_common_neighbor {V : Type} [DecidableEq V] (G : SimpleGraph V)
    (hcf : G.CliqueFree 3) {u x y : V} (hux : G.Adj u x) (huy : G.Adj u y) : ¬ G.Adj x y := by
  intro hxy
  have hux_ne : u ≠ x := G.ne_of_adj hux
  have huy_ne : u ≠ y := G.ne_of_adj huy
  have hxy_ne : x ≠ y := G.ne_of_adj hxy
  have hcard : ({u, x, y} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hxy_ne]
    · simp [hux_ne, huy_ne]
  refine hcf {u, x, y} ⟨?_, hcard⟩
  intro a ha b hb hab
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at ha hb
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
  · exact absurd rfl hab
  · exact hux
  · exact huy
  · exact hux.symm
  · exact absurd rfl hab
  · exact hxy
  · exact huy.symm
  · exact hxy.symm
  · exact absurd rfl hab

end Erdos128R3H1R3H2

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R3_H1_R3_H2_R1.H1 := by
  classical
  intro V _ G hle hcf h4 hcol3 _ _ _ _ _
  obtain ⟨c⟩ := hcol3
  let C : Fin 3 → Finset V := fun i => Finset.univ.filter (fun v => c v = i)
  have hCind : ∀ i : Fin 3, ∀ x ∈ C i, ∀ y ∈ C i, ¬ G.Adj x y := by
    intro i x hx y hy hxy
    have hcx : c x = i := (Finset.mem_filter.mp hx).2
    have hcy : c y = i := (Finset.mem_filter.mp hy).2
    exact c.valid hxy (hcx.trans hcy.symm)
  have hsum : (C 0).card + (C 1).card + (C 2).card = Fintype.card V := by
    have hdisj01 : Disjoint (C 0) (C 1) := by
      rw [Finset.disjoint_left]
      intro v hv0 hv1
      have h0 := (Finset.mem_filter.mp hv0).2
      have h1 := (Finset.mem_filter.mp hv1).2
      exact absurd (h0.symm.trans h1) (by decide)
    have hdisj012 : Disjoint (C 0 ∪ C 1) (C 2) := by
      rw [Finset.disjoint_left]
      intro v hv01 hv2
      have h2 := (Finset.mem_filter.mp hv2).2
      rcases Finset.mem_union.mp hv01 with hv0 | hv1
      · exact absurd ((Finset.mem_filter.mp hv0).2.symm.trans h2) (by decide)
      · exact absurd ((Finset.mem_filter.mp hv1).2.symm.trans h2) (by decide)
    have hunion : C 0 ∪ C 1 ∪ C 2 = Finset.univ := by
      ext v
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, C]
      have hv : (c v).val < 3 := (c v).isLt
      have : c v = 0 ∨ c v = 1 ∨ c v = 2 := by
        cases hcv : c v with
        | mk k hk =>
          interval_cases k
          · left; rfl
          · right; left; rfl
          · right; right; rfl
      rcases this with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    rw [← Finset.card_union_of_disjoint hdisj01, ← Finset.card_union_of_disjoint hdisj012,
      hunion, Finset.card_univ]
  rcases h4 with ⟨m, hm⟩
  have hmle : m ≤ 2 := by omega
  interval_cases m
  · refine ⟨∅, by omega, ?_⟩
    rw [Erdos128R3H1R3H2.induce_edgeSet_ncard_zero G ∅ (by simp)]
    omega
  · have hpick : ∃ i : Fin 3, 2 ≤ (C i).card := by
      by_contra h
      push Not at h
      have h0 := h 0; have h1 := h 1; have h2 := h 2
      omega
    obtain ⟨i, hi⟩ := hpick
    refine ⟨(C i : Set V), ?_, ?_⟩
    · rw [Set.ncard_coe_finset]; omega
    · rw [Erdos128R3H1R3H2.induce_edgeSet_ncard_zero G (C i : Set V)
        (fun x hx y hy => hCind i x hx y hy)]
      omega
  · by_cases hbig : ∃ i : Fin 3, 4 ≤ (C i).card
    · obtain ⟨i, hi⟩ := hbig
      refine ⟨(C i : Set V), ?_, ?_⟩
      · rw [Set.ncard_coe_finset]; omega
      · rw [Erdos128R3H1R3H2.induce_edgeSet_ncard_zero G (C i : Set V)
          (fun x hx y hy => hCind i x hx y hy)]
        omega
    · push Not at hbig
      have h0 := hbig 0; have h1 := hbig 1; have h2 := hbig 2
      have hconfig : ∃ a b d : Fin 3, a ≠ b ∧ a ≠ d ∧ b ≠ d ∧
          (C a).card = 3 ∧ (C b).card = 3 ∧ (C d).card = 2 := by
        by_cases hc0 : (C 0).card = 2
        · exact ⟨1, 2, 0, by decide, by decide, by decide, by omega, by omega, hc0⟩
        · by_cases hc1 : (C 1).card = 2
          · exact ⟨0, 2, 1, by decide, by decide, by decide, by omega, by omega, hc1⟩
          · exact ⟨0, 1, 2, by decide, by decide, by decide, by omega, by omega, by omega⟩
      obtain ⟨a, b, d, hab, had, hbd, hca, hcb, hcd⟩ := hconfig
      have hdne : (C d).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨u, hu⟩ := hdne
      have hcu : c u = d := (Finset.mem_filter.mp hu).2
      have huCa : u ∉ C a := fun h => had ((Finset.mem_filter.mp h).2.symm.trans hcu)
      have huCb : u ∉ C b := fun h => hbd ((Finset.mem_filter.mp h).2.symm.trans hcu)
      by_cases hda : ((C a).filter (G.Adj u)).card ≤ 1
      · refine ⟨((insert u (C a) : Finset V) : Set V), ?_, ?_⟩
        · rw [Set.ncard_coe_finset, Finset.card_insert_of_notMem huCa]; omega
        · have he := Erdos128R3H1R3H2.induce_edgeSet_ncard_insert_le_one G (C a) u (hCind a) hda
          rw [hm]
          omega
      · by_cases hdb : ((C b).filter (G.Adj u)).card ≤ 1
        · refine ⟨((insert u (C b) : Finset V) : Set V), ?_, ?_⟩
          · rw [Set.ncard_coe_finset, Finset.card_insert_of_notMem huCb]; omega
          · have he := Erdos128R3H1R3H2.induce_edgeSet_ncard_insert_le_one G (C b) u (hCind b) hdb
            rw [hm]
            omega
        · let A' : Finset V := (C a).filter (G.Adj u)
          let B' : Finset V := (C b).filter (G.Adj u)
          have hA' : 2 ≤ A'.card := by
            change 2 ≤ ((C a).filter (G.Adj u)).card
            omega
          have hB' : 2 ≤ B'.card := by
            change 2 ≤ ((C b).filter (G.Adj u)).card
            omega
          have hdisj : Disjoint A' B' := by
            rw [Finset.disjoint_left]
            intro v hvA hvB
            have hva := (Finset.mem_filter.mp (Finset.mem_filter.mp hvA).1).2
            have hvb := (Finset.mem_filter.mp (Finset.mem_filter.mp hvB).1).2
            exact hab (hva.symm.trans hvb)
          have hindAB : ∀ x ∈ ((A' ∪ B' : Finset V) : Set V),
              ∀ y ∈ ((A' ∪ B' : Finset V) : Set V), ¬ G.Adj x y := by
            intro x hx y hy
            have hux : G.Adj u x := by
              rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with hxA | hxB
              · exact (Finset.mem_filter.mp hxA).2
              · exact (Finset.mem_filter.mp hxB).2
            have huy : G.Adj u y := by
              rcases Finset.mem_union.mp (Finset.mem_coe.mp hy) with hyA | hyB
              · exact (Finset.mem_filter.mp hyA).2
              · exact (Finset.mem_filter.mp hyB).2
            exact Erdos128R3H1R3H2.no_adj_of_common_neighbor G hcf hux huy
          refine ⟨((A' ∪ B' : Finset V) : Set V), ?_, ?_⟩
          · rw [Set.ncard_coe_finset, Finset.card_union_of_disjoint hdisj]
            omega
          · rw [Erdos128R3H1R3H2.induce_edgeSet_ncard_zero G _ hindAB]
            omega
