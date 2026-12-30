import OMAReductions.R_Erdos64_erdos_64_R1_H2_R2_H2_R5

-- Reduction Erdos64.erdos_64.R1.H2.R2.H2.R5.H2.R1 of step Erdos64.erdos_64.R1.H2.R2.H2.R5.H2
-- Credit: @chaplinkyle

/- Structural reduction of the 4-regular C_4-free leaf with a vertex failing the
(triangle ∧ triangle-free-edged 5-cycle) condition (R1.H2.R2.H2.R5.H2):
1. Restrict to the connected component of the witness vertex, preserving 4-regularity,
   C_4-freeness, and the witness property (since every neighbor of a component vertex lies
   in the component).
2. Handshaking parity proves every 4-regular graph is bridgeless.
3. Around the witness vertex v, C_4-freeness forces G[N(v)] to have maximum degree <= 1,
   yielding pairwise disjoint second neighborhoods and proving 13 <= |W| in general and
   17 <= |W| when N(v) is independent.
Splitting the negated conjunction gives H1 (independent neighborhood witness, |W| >= 17)
and H2 (vertex in a triangle lying on no triangle-free-edged 5-cycle, |W| >= 13). -/

namespace OMA.R_Erdos64_erdos_64_R1_H2_R2_H2_R5_H2_R1

open SimpleGraph
open scoped Classical

private theorem connected_induce_reachable {W : Type} (H : SimpleGraph W) (v0 : W) :
    (H.induce {w : W | H.Reachable v0 w}).Connected := by
  haveI : Nonempty {w : W | H.Reachable v0 w} := ⟨⟨v0, Reachable.refl v0⟩⟩
  refine ⟨fun x y => ?_⟩
  obtain ⟨p⟩ := x.2.symm.trans y.2
  exact ⟨p.induce {w : W | H.Reachable v0 w} (fun z hz => x.2.trans (p.takeUntil z hz).reachable)⟩

private theorem degree_induce_reachable {W : Type} (H : SimpleGraph W)
    [Fintype W] [DecidableRel H.Adj] (v0 : W)
    (u : {w : W | H.Reachable v0 w}) :
    (H.induce {w : W | H.Reachable v0 w}).degree u = H.degree u.1 := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun (w : {w : W | H.Reachable v0 w}) _ => w.1) ?_ ?_ ?_
  · intro w hw
    rw [mem_neighborFinset] at hw ⊢
    exact hw
  · intro _ _ _ _ h
    exact Subtype.ext h
  · intro w hw
    rw [mem_neighborFinset] at hw
    exact ⟨⟨w, u.2.trans hw.reachable⟩, (mem_neighborFinset _ _ _).mpr hw, rfl⟩

private theorem bridgeless_of_four_regular {W : Type} (H : SimpleGraph W)
    [Fintype W] [DecidableRel H.Adj]
    (h4 : ∀ v, H.degree v = 4)
    {a b : W} (hab : H.Adj a b) :
    ¬ H.IsBridge s(a, b) := by
  intro hbr
  let K := H.deleteEdges {s(a, b)}
  have hnotreach : ¬ K.Reachable a b := by
    rw [isBridge_iff] at hbr
    exact hbr
  let S : Set W := {w : W | K.Reachable a w}
  let G := K.induce S
  have haS : a ∈ S := Reachable.refl a
  have hbS : b ∉ S := hnotreach
  have hdegG : ∀ u : S, G.degree u = if u.1 = a then 3 else 4 := by
    intro u
    rw [← card_neighborFinset_eq_degree]
    by_cases hua : u.1 = a
    · rw [if_pos hua]
      have hcard : ((H.neighborFinset a).erase b).card = 3 := by
        rw [Finset.card_erase_of_mem ((mem_neighborFinset H a b).mpr hab),
          H.card_neighborFinset_eq_degree, h4 a]
      rw [← hcard]
      refine Finset.card_bij (fun (w : S) _ => w.1) ?_ ?_ ?_
      · intro w hw
        rw [mem_neighborFinset] at hw
        have hwK : K.Adj u.1 w.1 := hw
        rw [hua] at hwK
        rw [Finset.mem_erase, mem_neighborFinset]
        exact ⟨fun hwb => hbS (hwb ▸ w.2), hwK.1⟩
      · intro _ _ _ _ h; exact Subtype.ext h
      · intro w hw
        rw [Finset.mem_erase, mem_neighborFinset] at hw
        have hKaw : K.Adj a w := by
          refine ⟨hw.2, ?_⟩
          simp [hw.1, H.ne_of_adj hab]
        refine ⟨⟨w, hKaw.reachable⟩, ?_, rfl⟩
        rw [mem_neighborFinset]
        show K.Adj u.1 w
        rw [hua]
        exact hKaw
    · rw [if_neg hua]
      have hcard : (H.neighborFinset u.1).card = 4 := by
        rw [H.card_neighborFinset_eq_degree, h4 u.1]
      rw [← hcard]
      have hub : u.1 ≠ b := fun h => hbS (h ▸ u.2)
      refine Finset.card_bij (fun (w : S) _ => w.1) ?_ ?_ ?_
      · intro w hw
        rw [mem_neighborFinset] at hw ⊢
        exact hw.1
      · intro _ _ _ _ h; exact Subtype.ext h
      · intro w hw
        rw [mem_neighborFinset] at hw
        have hKuw : K.Adj u.1 w := by
          refine ⟨hw, ?_⟩
          simp [hua, hub]
        exact ⟨⟨w, u.2.trans hKuw.reachable⟩, (mem_neighborFinset _ _ _).mpr hKuw, rfl⟩
  have hsum_even : Even (∑ u : S, G.degree u) := by
    rw [G.sum_degrees_eq_twice_card_edges]
    exact even_two_mul _
  have hsum_val : ∑ u : S, G.degree u = 3 + 4 * ((Finset.univ : Finset S).card - 1) := by
    have ha_mem : (⟨a, haS⟩ : S) ∈ (Finset.univ : Finset S) := Finset.mem_univ _
    rw [← Finset.add_sum_erase _ _ ha_mem, hdegG ⟨a, haS⟩, if_pos rfl]
    have hrest : ∑ u ∈ (Finset.univ : Finset S).erase ⟨a, haS⟩, G.degree u =
        4 * ((Finset.univ : Finset S).card - 1) := by
      calc ∑ u ∈ (Finset.univ : Finset S).erase ⟨a, haS⟩, G.degree u
          = ∑ _u ∈ (Finset.univ : Finset S).erase ⟨a, haS⟩, 4 := by
            refine Finset.sum_congr rfl fun u hu => ?_
            rw [Finset.mem_erase] at hu
            rw [hdegG u, if_neg (fun h => hu.1 (Subtype.ext h))]
        _ = 4 * ((Finset.univ : Finset S).erase ⟨a, haS⟩).card := by simp [mul_comm]
        _ = 4 * ((Finset.univ : Finset S).card - 1) := by rw [Finset.card_erase_of_mem ha_mem]
    rw [hrest]
  rw [hsum_val] at hsum_even
  obtain ⟨k, hk⟩ := hsum_even
  omega

private theorem card_ge_seventeen {W : Type} (H : SimpleGraph W)
    [Fintype W] [DecidableRel H.Adj]
    (h4 : ∀ v, H.degree v = 4)
    (hc4 : ∀ a x b y, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y)
    {v : W} (hind : ∀ a b, H.Adj v a → H.Adj v b → ¬ H.Adj a b) :
    17 ≤ Fintype.card W := by
  let N1 := H.neighborFinset v
  let f : W → Finset W := fun u => (H.neighborFinset u).erase v
  let N2 := N1.biUnion f
  have hvN1 : v ∉ N1 := by simp [N1, mem_neighborFinset]
  have hvN2 : v ∉ N2 := by simp [N2, f]
  have hdisj12 : Disjoint N1 N2 := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    simp only [N2, f, Finset.mem_biUnion, Finset.mem_erase, mem_neighborFinset] at hw2
    obtain ⟨u, hu1, _, huw⟩ := hw2
    rw [mem_neighborFinset] at hw1 hu1
    exact hind u w hu1 hw1 huw
  have hpw : (N1 : Set W).PairwiseDisjoint f := by
    intro u1 hu1 u2 hu2 hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    simp only [f, Finset.mem_erase, mem_neighborFinset] at hw1 hw2
    rw [Finset.mem_coe, mem_neighborFinset] at hu1 hu2
    rcases hc4 u1 v u2 w hu1.symm hu2 hw2.2 hw1.2.symm with h | h
    · exact hne h
    · exact hw1.1 h.symm
  have hN2card : N2.card = 3 * N1.card := by
    rw [Finset.card_biUnion hpw]
    calc ∑ u ∈ N1, (f u).card = ∑ _u ∈ N1, 3 := Finset.sum_congr rfl fun u hu => by
          rw [mem_neighborFinset] at hu
          have hvu : v ∈ H.neighborFinset u := (mem_neighborFinset H u v).mpr hu.symm
          rw [Finset.card_erase_of_mem hvu, H.card_neighborFinset_eq_degree, h4 u]
      _ = 3 * N1.card := by simp [mul_comm]
  have hdisj_v : Disjoint ({v} : Finset W) (N1 ∪ N2) := by
    simp [hvN1, hvN2]
  have htot : ({v} ∪ (N1 ∪ N2)).card ≤ Fintype.card W := by
    rw [← Finset.card_univ]; exact Finset.card_le_card (Finset.subset_univ _)
  rw [Finset.card_union_of_disjoint hdisj_v, Finset.card_singleton,
    Finset.card_union_of_disjoint hdisj12, hN2card, H.card_neighborFinset_eq_degree, h4 v] at htot
  omega

private theorem card_ge_thirteen {W : Type} (H : SimpleGraph W)
    [Fintype W] [DecidableRel H.Adj]
    (h4 : ∀ v, H.degree v = 4)
    (hc4 : ∀ a x b y, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y)
    (v : W) :
    13 ≤ Fintype.card W := by
  let N1 := H.neighborFinset v
  let f : W → Finset W := fun u => (H.neighborFinset u).filter (fun w => w ≠ v ∧ w ∉ N1)
  let N2 := N1.biUnion f
  have hvN1 : v ∉ N1 := by simp [N1, mem_neighborFinset]
  have hvN2 : v ∉ N2 := by
    simp only [N2, f, Finset.mem_biUnion, Finset.mem_filter]
    rintro ⟨_, _, _, hne, _⟩
    exact hne rfl
  have hdisj12 : Disjoint N1 N2 := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    simp only [N2, f, Finset.mem_biUnion, Finset.mem_filter] at hw2
    obtain ⟨_, _, _, _, hnot⟩ := hw2
    exact hnot hw1
  have hpw : (N1 : Set W).PairwiseDisjoint f := by
    intro u1 hu1 u2 hu2 hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    simp only [f, Finset.mem_filter, mem_neighborFinset] at hw1 hw2
    rw [Finset.mem_coe, mem_neighborFinset] at hu1 hu2
    rcases hc4 u1 v u2 w hu1.symm hu2 hw2.1 hw1.1.symm with h | h
    · exact hne h
    · exact hw1.2.1 h.symm
  have hfu : ∀ u ∈ N1, 2 ≤ (f u).card := by
    intro u hu
    rw [mem_neighborFinset] at hu
    have hinter_le : ((H.neighborFinset u) ∩ N1).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro w1 hw1 w2 hw2
      simp only [Finset.mem_inter, N1, mem_neighborFinset] at hw1 hw2
      rcases hc4 v w1 u w2 hw1.2 hw1.1.symm hw2.1 hw2.2.symm with h | h
      · exact False.elim (hu.ne h)
      · exact h
    have hsub : H.neighborFinset u ⊆ f u ∪ ({v} ∪ ((H.neighborFinset u) ∩ N1)) := by
      intro w hw
      by_cases hwv : w = v
      · simp [hwv]
      · by_cases hwN1 : w ∈ N1
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hw, hwN1⟩))
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hw, hwv, hwN1⟩)
    have hcard_le := Finset.card_le_card hsub
    have h4u : (H.neighborFinset u).card = 4 := by rw [H.card_neighborFinset_eq_degree, h4 u]
    have h1 := Finset.card_union_le (f u) ({v} ∪ ((H.neighborFinset u) ∩ N1))
    have h2 := Finset.card_union_le ({v} : Finset W) ((H.neighborFinset u) ∩ N1)
    simp only [Finset.card_singleton] at h2
    omega
  have hN2card : 2 * N1.card ≤ N2.card := by
    rw [Finset.card_biUnion hpw]
    calc 2 * N1.card = ∑ _u ∈ N1, 2 := by simp [mul_comm]
      _ ≤ ∑ u ∈ N1, (f u).card := Finset.sum_le_sum hfu
  have hdisj_v : Disjoint ({v} : Finset W) (N1 ∪ N2) := by
    simp [hvN1, hvN2]
  have htot : ({v} ∪ (N1 ∪ N2)).card ≤ Fintype.card W := by
    rw [← Finset.card_univ]; exact Finset.card_le_card (Finset.subset_univ _)
  rw [Finset.card_union_of_disjoint hdisj_v, Finset.card_singleton,
    Finset.card_union_of_disjoint hdisj12] at htot
  have hN1 : N1.card = 4 := by rw [H.card_neighborFinset_eq_degree, h4 v]
  omega

/-- Connected bridgeless 4-regular C_4-free graphs of order >= 17 with a vertex
whose neighborhood is independent. -/
def H1 : Prop :=
  ∀ (W : Type) (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj],
    H.Connected →
    17 ≤ Fintype.card W →
    (∀ v, H.degree v = 4) →
    (∀ ⦃a b⦄, H.Adj a b → ¬ H.IsBridge s(a, b)) →
    (∀ a x b y, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y) →
    (∃ v : W, ∀ a b, H.Adj v a → H.Adj v b → ¬ H.Adj a b) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ H

/-- Connected bridgeless 4-regular C_4-free graphs of order >= 13 with a vertex
lying in a triangle but on no triangle-free-edged 5-cycle. -/
def H2 : Prop :=
  ∀ (W : Type) (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj],
    H.Connected →
    13 ≤ Fintype.card W →
    (∀ v, H.degree v = 4) →
    (∀ ⦃a b⦄, H.Adj a b → ¬ H.IsBridge s(a, b)) →
    (∀ a x b y, H.Adj a x → H.Adj x b → H.Adj b y → H.Adj y a → a = b ∨ x = y) →
    (∃ v : W, (∃ a b, H.Adj v a ∧ H.Adj a b ∧ H.Adj b v) ∧
      ¬ ∃ f : Fin 5 ↪ W, f 0 = v ∧ ∀ j : Fin 5,
        H.Adj (f j) (f (j + 1)) ∧ ¬ ∃ z, H.Adj (f j) z ∧ H.Adj z (f (j + 1))) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ H

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R1_H2_R2_H2_R5.H2 := by
  intro h1 h2 V G _ _ _ h4 hc4 hwit
  obtain ⟨v0, hv0⟩ := hwit
  let C : Set V := {w : V | G.Reachable v0 w}
  let H' := G.induce C
  let v0' : C := ⟨v0, Reachable.refl v0⟩
  have hconn : H'.Connected := connected_induce_reachable G v0
  have h4' : ∀ u : C, H'.degree u = 4 := fun u => by
    rw [degree_induce_reachable G v0 u, h4 u.1]
  have hnob' : ∀ ⦃a b : C⦄, H'.Adj a b → ¬ H'.IsBridge s(a, b) :=
    fun _ _ hab => bridgeless_of_four_regular H' h4' hab
  have hc4' : ∀ a x b y : C, H'.Adj a x → H'.Adj x b → H'.Adj b y → H'.Adj y a → a = b ∨ x = y := by
    intro a x b y hax hxb hby hya
    rcases hc4 a.1 x.1 b.1 y.1 hax hxb hby hya with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)
  have hsub : ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ H' := by
    by_cases htri : ∃ a b : C, H'.Adj v0' a ∧ H'.Adj a b ∧ H'.Adj b v0'
    · have htriG : ∃ a b : V, G.Adj v0 a ∧ G.Adj a b ∧ G.Adj b v0 := by
        obtain ⟨a, b, h1a, h2a, h3a⟩ := htri
        exact ⟨a.1, b.1, h1a, h2a, h3a⟩
      have hno5G : ¬ ∃ f : Fin 5 ↪ V, f 0 = v0 ∧ ∀ j : Fin 5,
          G.Adj (f j) (f (j + 1)) ∧ ¬ ∃ z, G.Adj (f j) z ∧ G.Adj z (f (j + 1)) :=
        fun h5 => hv0 ⟨htriG, h5⟩
      have hno5' : ¬ ∃ f : Fin 5 ↪ C, f 0 = v0' ∧ ∀ j : Fin 5,
          H'.Adj (f j) (f (j + 1)) ∧ ¬ ∃ z : C, H'.Adj (f j) z ∧ H'.Adj z (f (j + 1)) := by
        rintro ⟨f, hf0, hfj⟩
        refine hno5G ⟨f.trans (Function.Embedding.subtype _), ?_, ?_⟩
        · exact congrArg Subtype.val hf0
        · intro j
          refine ⟨(hfj j).1, ?_⟩
          rintro ⟨z, hz1, hz2⟩
          have hzC : z ∈ C := (f j).2.trans hz1.reachable
          exact (hfj j).2 ⟨⟨z, hzC⟩, hz1, hz2⟩
      have h13 : 13 ≤ Fintype.card C := card_ge_thirteen H' h4' hc4' v0'
      exact h2 C H' hconn h13 h4' hnob' hc4' ⟨v0', htri, hno5'⟩
    · have hind' : ∀ a b : C, H'.Adj v0' a → H'.Adj v0' b → ¬ H'.Adj a b := by
        intro a b ha hb hab
        exact htri ⟨a, b, ha, hab, hb.symm⟩
      have h17 : 17 ≤ Fintype.card C := card_ge_seventeen H' h4' hc4' hind'
      exact h1 C H' hconn h17 h4' hnob' hc4' ⟨v0', hind'⟩
  obtain ⟨k, hk, ⟨f⟩⟩ := hsub
  refine ⟨k, hk, ⟨(Embedding.induce C).toCopy.comp f⟩⟩

end OMA.R_Erdos64_erdos_64_R1_H2_R2_H2_R5_H2_R1
