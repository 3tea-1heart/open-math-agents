import OMAReductions.R_Erdos128_erdos_128_R3_H2_R3_H1_R1

/-
Step Erdos128.erdos_128.R3.H2.R3.H1.R1.H1:
Since 4 | Fintype.card V and Fintype.card V <= 10, we have Fintype.card V in {0, 4, 8}.
The independence-number bound 5 * I.ncard < 2 * Fintype.card V rules out 0 and 4 and forces
every vertex degree to be at most 3 when Fintype.card V = 8. Every triangle-free graph on 8
vertices with maximum degree at most 3 is 3-colorable (either greedily if max degree <= 2, or
by coloring N(v) of size 3 with color 0 and 2-coloring the remaining 4-vertex triangle-free
induced subgraph with colors 1 and 2, giving v color 1), contradicting not G.Colorable 3.
-/

namespace Erdos128SmallCard

open Finset SimpleGraph

private lemma indep_neighborFinset {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcf : G.CliqueFree 3) (v : V) :
    G.IsIndepSet (G.neighborFinset v : Set V) := by
  intro x hx y hy hxy hadj
  simp only [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hx hy
  have hvx : v ≠ x := G.ne_of_adj hx
  have hvy : v ≠ y := G.ne_of_adj hy
  have hcard : ({v, x, y} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hxy]
    · simp [hvx, hvy]
  have hclique : G.IsNClique 3 ({v, x, y} : Finset V) := by
    refine ⟨?_, hcard⟩
    intro a ha b hb hab
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · exact absurd rfl hab
    · exact hx
    · exact hy
    · exact hx.symm
    · exact absurd rfl hab
    · exact hadj
    · exact hy.symm
    · exact hadj.symm
    · exact absurd rfl hab
  exact hcf {v, x, y} hclique

private lemma greedy_color {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (hk : 0 < k) (S : Finset V)
    (hdeg : ∀ v ∈ S, (S.filter (G.Adj v)).card < k) :
    ∃ f : V → Fin k, ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → f x ≠ f y := by
  have aux : ∀ T : Finset V, T ⊆ S →
      ∃ f : V → Fin k, ∀ x ∈ T, ∀ y ∈ T, G.Adj x y → f x ≠ f y := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨fun _ => ⟨0, hk⟩, by simp⟩
    | @insert a T ha ih =>
      intro hsub
      have hTsub : T ⊆ S := (Finset.subset_insert a T).trans hsub
      obtain ⟨f, hf⟩ := ih hTsub
      have haS : a ∈ S := hsub (Finset.mem_insert_self a T)
      let used : Finset (Fin k) := (T.filter (G.Adj a)).image f
      have hused_card : used.card < (Finset.univ : Finset (Fin k)).card := by
        calc used.card
            ≤ (T.filter (G.Adj a)).card := Finset.card_image_le
          _ ≤ (S.filter (G.Adj a)).card :=
              Finset.card_le_card (Finset.filter_subset_filter _ hTsub)
          _ < k := hdeg a haS
          _ = (Finset.univ : Finset (Fin k)).card := by simp
      have hfree : ((Finset.univ : Finset (Fin k)) \ used).Nonempty := by
        rw [← Finset.card_pos, Finset.card_sdiff]
        have hle : (used ∩ Finset.univ).card ≤ used.card := Finset.card_le_card Finset.inter_subset_left
        omega
      obtain ⟨c, hc⟩ := hfree
      have hcnot : c ∉ used := (Finset.mem_sdiff.mp hc).2
      refine ⟨Function.update f a c, ?_⟩
      intro x hx y hy hadj
      rcases Finset.mem_insert.mp hx with rfl | hxT <;>
        rcases Finset.mem_insert.mp hy with rfl | hyT
      · exact absurd hadj (G.loopless.irrefl _)
      · have hya : y ≠ x := fun h => ha (h ▸ hyT)
        rw [Function.update_self, Function.update_of_ne hya]
        intro hEq
        exact hcnot (Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hyT, hadj⟩, hEq.symm⟩)
      · have hxa : x ≠ y := fun h => ha (h ▸ hxT)
        rw [Function.update_of_ne hxa, Function.update_self]
        intro hEq
        exact hcnot (Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hxT, hadj.symm⟩, hEq⟩)
      · have hxa : x ≠ a := fun h => ha (h ▸ hxT)
        have hya : y ≠ a := fun h => ha (h ▸ hyT)
        rw [Function.update_of_ne hxa, Function.update_of_ne hya]
        exact hf x hxT y hyT hadj
  exact aux S Finset.Subset.rfl

private lemma two_color_four {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcf : G.CliqueFree 3)
    (R : Finset V) (hR : R.card = 4) :
    ∃ g : V → Fin 2, ∀ x ∈ R, ∀ y ∈ R, G.Adj x y → g x ≠ g y := by
  by_cases hlow : ∀ x ∈ R, (R.filter (G.Adj x)).card ≤ 1
  · exact greedy_color G (by decide) R (fun x hx => by have := hlow x hx; omega)
  · push Not at hlow
    obtain ⟨x, hxR, hdegx⟩ := hlow
    let B : Finset V := R.filter (G.Adj x)
    let C : Finset V := R \ B
    have hBR : B ⊆ R := Finset.filter_subset _ _
    have hBcard : 2 ≤ B.card := hdegx
    have hCcard : C.card ≤ 2 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hBR]
      omega
    have hxC : x ∈ C := by
      refine Finset.mem_sdiff.mpr ⟨hxR, ?_⟩
      simp [B]
    have hBindep : ∀ a ∈ B, ∀ b ∈ B, ¬ G.Adj a b := by
      intro a ha b hb hadj
      have ha' : a ∈ (G.neighborFinset x : Set V) := by
        simp only [Finset.mem_coe, SimpleGraph.mem_neighborFinset]
        exact (Finset.mem_filter.mp ha).2
      have hb' : b ∈ (G.neighborFinset x : Set V) := by
        simp only [Finset.mem_coe, SimpleGraph.mem_neighborFinset]
        exact (Finset.mem_filter.mp hb).2
      exact indep_neighborFinset G hcf x ha' hb' (G.ne_of_adj hadj) hadj
    have hCindep : ∀ a ∈ C, ∀ b ∈ C, ¬ G.Adj a b := by
      intro a ha b hb hadj
      have haR : a ∈ R := (Finset.mem_sdiff.mp ha).1
      have hbR : b ∈ R := (Finset.mem_sdiff.mp hb).1
      have haB : a ∉ B := (Finset.mem_sdiff.mp ha).2
      have hbB : b ∉ B := (Finset.mem_sdiff.mp hb).2
      by_cases hax : a = x
      · subst hax
        exact hbB (Finset.mem_filter.mpr ⟨hbR, hadj⟩)
      · by_cases hbx : b = x
        · subst hbx
          exact haB (Finset.mem_filter.mpr ⟨haR, hadj.symm⟩)
        · have hab : a ≠ b := G.ne_of_adj hadj
          have hsub : ({x, a, b} : Finset V) ⊆ C := by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl <;> assumption
          have h3 : ({x, a, b} : Finset V).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
            · simp [hab]
            · simp [Ne.symm hax, Ne.symm hbx]
          have := Finset.card_le_card hsub
          omega
    refine ⟨fun z => if z ∈ B then 0 else 1, ?_⟩
    intro a ha b hb hadj
    by_cases haB : a ∈ B <;> by_cases hbB : b ∈ B
    · exact absurd hadj (hBindep a haB b hbB)
    · simp [haB, hbB]
    · simp [haB, hbB]
    · exact absurd hadj (hCindep a (Finset.mem_sdiff.mpr ⟨ha, haB⟩)
        b (Finset.mem_sdiff.mpr ⟨hb, hbB⟩))

end Erdos128SmallCard

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R3_H2_R3_H1_R1.H1 := by
  intro V _ _ G _ hle hcf h4 _ hnc halpha _ _ _ _ _
  exfalso
  have hcard8 : Fintype.card V = 8 := by
    rcases h4 with ⟨m, hm⟩
    have hmle : m ≤ 2 := by omega
    interval_cases m
    · have h0 := halpha ∅ (by intro x hx; exact False.elim hx)
      rw [Set.ncard_empty] at h0
      omega
    · have hpos : 0 < Fintype.card V := by omega
      have : Nonempty V := Fintype.card_pos_iff.mp hpos
      let v : V := Classical.arbitrary V
      have hdegv : (G.neighborFinset v).card ≤ 1 := by
        have hI := halpha (G.neighborFinset v : Set V) (Erdos128SmallCard.indep_neighborFinset G hcf v)
        rw [Set.ncard_coe_finset] at hI
        omega
      have hrem : (Finset.univ \ insert v (G.neighborFinset v)).Nonempty := by
        rw [← Finset.card_pos, Finset.card_sdiff]
        have h1 : (insert v (G.neighborFinset v) ∩ Finset.univ).card ≤ 2 := by
          have : (insert v (G.neighborFinset v)).card ≤ (G.neighborFinset v).card + 1 :=
            Finset.card_insert_le _ _
          have hle2 : (insert v (G.neighborFinset v) ∩ Finset.univ).card ≤
              (insert v (G.neighborFinset v)).card := Finset.card_le_card Finset.inter_subset_left
          omega
        simp only [Finset.card_univ]
        omega
      obtain ⟨w, hw⟩ := hrem
      have hwnot : w ∉ insert v (G.neighborFinset v) := (Finset.mem_sdiff.mp hw).2
      have hwv : w ≠ v := by
        intro h
        subst h
        exact hwnot (Finset.mem_insert_self _ _)
      have hnad : ¬ G.Adj v w := fun h =>
        hwnot (Finset.mem_insert_of_mem ((SimpleGraph.mem_neighborFinset G v w).mpr h))
      have hind2 : G.IsIndepSet (({v, w} : Finset V) : Set V) := by
        intro a ha b hb hab hadj
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact absurd rfl hab
        · exact hnad hadj
        · exact hnad hadj.symm
        · exact absurd rfl hab
      have hI := halpha (({v, w} : Finset V) : Set V) hind2
      rw [Set.ncard_coe_finset, Finset.card_pair (Ne.symm hwv)] at hI
      omega
    · omega
  have hdeg3 : ∀ v : V, (G.neighborFinset v).card ≤ 3 := by
    intro v
    have hI := halpha (G.neighborFinset v : Set V) (Erdos128SmallCard.indep_neighborFinset G hcf v)
    rw [Set.ncard_coe_finset] at hI
    omega
  apply hnc
  by_cases hdeg2 : ∀ v : V, (G.neighborFinset v).card ≤ 2
  · obtain ⟨f, hf⟩ := Erdos128SmallCard.greedy_color G (by decide : 0 < 3) Finset.univ (by
      intro v _
      have hEq : Finset.univ.filter (G.Adj v) = G.neighborFinset v := by
        ext u
        simp [SimpleGraph.mem_neighborFinset]
      rw [hEq]
      have := hdeg2 v
      omega)
    exact ⟨SimpleGraph.Coloring.mk f (fun {x y} hxy => hf x (Finset.mem_univ x) y (Finset.mem_univ y) hxy)⟩
  · push Not at hdeg2
    obtain ⟨v, hv2⟩ := hdeg2
    have hv3 : (G.neighborFinset v).card = 3 := by
      have := hdeg3 v
      omega
    let A : Finset V := G.neighborFinset v
    have hvA : v ∉ A := by
      simp [A, SimpleGraph.mem_neighborFinset]
    let R : Finset V := Finset.univ \ insert v A
    have hRcard : R.card = 4 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_insert_of_notMem hvA,
        Finset.card_univ, hcard8, hv3]
    obtain ⟨g, hg⟩ := Erdos128SmallCard.two_color_four G hcf R hRcard
    let col : V → Fin 3 := fun z =>
      if z ∈ A then 0 else if z = v then 1 else if g z = 0 then 1 else 2
    have hfin2 : ∀ t : Fin 2, t = 0 ∨ t = 1 := fun ⟨k, hk⟩ => by
      interval_cases k
      · left; rfl
      · right; rfl
    have hcol : ∀ {x y : V}, G.Adj x y → col x ≠ col y := by
      intro x y hxy
      by_cases hxA : x ∈ A <;> by_cases hyA : y ∈ A
      · exact absurd hxy (Erdos128SmallCard.indep_neighborFinset G hcf v hxA hyA (G.ne_of_adj hxy))
      · by_cases hyv : y = v
        · simp [col, hxA, hyv, hvA]
        · by_cases hgy : g y = 0 <;> simp [col, hxA, hyA, hyv, hgy]
      · by_cases hxv : x = v
        · simp [col, hyA, hxv, hvA]
        · by_cases hgx : g x = 0 <;> simp [col, hxA, hyA, hxv, hgx]
      · have hxv : x ≠ v := fun h =>
          hyA ((SimpleGraph.mem_neighborFinset G v y).mpr (h ▸ hxy))
        have hyv : y ≠ v := fun h =>
          hxA ((SimpleGraph.mem_neighborFinset G v x).mpr (h ▸ hxy.symm))
        have hxR : x ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, by simp [hxv, hxA]⟩
        have hyR : y ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, by simp [hyv, hyA]⟩
        have hne := hg x hxR y hyR hxy
        rcases hfin2 (g x) with hgx | hgx <;> rcases hfin2 (g y) with hgy | hgy
        · exact absurd (hgx.trans hgy.symm) hne
        · simp [col, hxA, hyA, hxv, hyv, hgx, hgy]
        · simp [col, hxA, hyA, hxv, hyv, hgx, hgy]
        · exact absurd (hgx.trans hgy.symm) hne
    exact ⟨SimpleGraph.Coloring.mk col hcol⟩
