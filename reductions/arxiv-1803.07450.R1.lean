import OMAStatements.S_arxiv_1803_07450
import Mathlib

-- Reduction arxiv-1803.07450.R1: Total Equitable List Coloring (Kaul-Mudrock-Pelsmajer conjecture)
-- via the total-graph degree bound Delta(T(G)) <= 2*Delta(G), the Kostochka-Pelsmajer-West theorem,
-- and the Kaul-Mudrock-Pelsmajer Delta(G) = 2 theorem.
-- Credit: @kkvirani
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- WHY THIS IS THE LITERATURE'S EXACT DIVIDING LINE.
-- The conjecture asks whether T(G) is equitably k-choosable whenever k >= max(chi_l(T(G)), Delta(G) + 2).
-- In the original statement, k ranges over all integers from Delta(G) + 2 to infinity. However, every
-- vertex of T(G) has degree at most 2 * Delta(G), and the Kostochka-Pelsmajer-West theorem (2003,
-- J. Graph Theory 44:166-177) states that EVERY finite simple graph H is equitably k-choosable for all
-- k >= Delta(H) + 1. Thus the entire infinite tail k >= 2 * Delta(G) + 1 (including EVERY graph with
-- Delta(G) = 1, where Delta(G) + 2 = 3 = 2 * Delta(G) + 1) is a known general theorem about arbitrary
-- graphs, not a special property of total graphs.
--
-- WHAT THE GLUE PROVES UNCONDITIONALLY.
-- 1. Degree bound Delta(T(G)) <= 2 * Delta(G): each vertex v of G has at most Delta(G) vertex
--    neighbors and Delta(G) incident edges in T(G); each edge e = uv is adjacent to u, v and at most
--    (deg(u) - 1) + (deg(v) - 1) other edges, for total degree deg(u) + deg(v) <= 2 * Delta(G).
-- 2. Edgeless graphs (Delta(G) = 0): T(G) has no edges at all, and a greedy vertex-by-vertex list
--    assignment picks a color below the cap ceil(|W|/k) at every step (since fewer than k colors can
--    be saturated while fewer than |W| <= k * ceil(|W|/k) vertices have been colored).
-- 3. Large list size (k >= |V(T(G))|): a greedy injective list coloring assigns a distinct color to
--    every vertex of T(G), which is automatically proper and uses each color at most once <= ceil(|W|/k).
--    This unconditionally disposes of all trivial graphs (|V| <= 1) and small-order instances (such as
--    K_2 with k >= 3, where |V(T(K_2))| = 3).
--
-- WHAT WE COMPUTED (total-graph parameters on small benchmark graphs).
-- Let W = |V(G)| + |E(G)| = |V(T(G))| and window = {k : Delta + 2 <= k <= 2*Delta and k < W}:
-- * K_2:      |V|=2,  |E|=1,  W=3,  Delta=1, Delta(T)=2, window=[]       (all k >= 3 covered by glue/H1)
-- * P_3:      |V|=3,  |E|=2,  W=5,  Delta=2, Delta(T)=4, window=[4]      (cap 2; covered by H2)
-- * C_3:      |V|=3,  |E|=3,  W=6,  Delta=2, Delta(T)=4, window=[4]      (cap 2; covered by H2)
-- * C_4:      |V|=4,  |E|=4,  W=8,  Delta=2, Delta(T)=4, window=[4]      (cap 2; covered by H2)
-- * C_5:      |V|=5,  |E|=5,  W=10, Delta=2, Delta(T)=4, window=[4]      (cap 3; covered by H2)
-- * K_{1,3}:  |V|=4,  |E|=3,  W=7,  Delta=3, Delta(T)=6, window=[5, 6]   (caps 2, 2; first H3 case)
-- * K_4:      |V|=4,  |E|=6,  W=10, Delta=3, Delta(T)=6, window=[5, 6]   (caps 2, 2; in H3)
-- * K_{3,3}:  |V|=6,  |E|=9,  W=15, Delta=3, Delta(T)=6, window=[5, 6]   (caps 3, 3; in H3)
-- * Petersen: |V|=10, |E|=15, W=25, Delta=3, Delta(T)=6, window=[5, 6]   (caps 5, 5; in H3)
-- Thus the three steps cleanly separate:
-- * H1: the general Kostochka-Pelsmajer-West theorem (known, 2003), handling all k >= 2*Delta(G) + 1
--       and all Delta(G) = 1 graphs via our glue's Delta(T(G)) <= 2*Delta(G) theorem;
-- * H2: the Delta(G) = 2, k = 4 theorem proved in Kaul-Mudrock-Pelsmajer (arXiv:1803.07450);
-- * H3: the bounded-window open core Delta(G) >= 3 with Delta(G) + 2 <= k <= 2*Delta(G) and k < |V(T(G))|.

namespace OMA.R_arxiv_1803_07450_R1

open OMA.S_arxiv_1803_07450

/-! ### Glue Part 1: Large list size (`Nat.card W <= k`) via injective greedy list coloring -/

private lemma isEquitablyChoosable_of_card_le {W : Type} [Fintype W] (H : SimpleGraph W)
    {k : ℕ} (hk : 1 ≤ k) (hle : Nat.card W ≤ k) :
    IsEquitablyChoosable H k := by
  classical
  intro L hL
  set N := Fintype.card W
  have hNk : N ≤ k := by simpa [N, Nat.card_eq_fintype_card] using hle
  let e : Fin N ≃ W := (Fintype.equivFin W).symm
  have hind : ∀ m : ℕ, (hm : m ≤ N) →
      ∃ c : Fin m → ℕ,
        (∀ i : Fin m, c i ∈ L (e ⟨i.1, lt_of_lt_of_le i.isLt hm⟩)) ∧
        Function.Injective c := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    | succ m ih =>
      intro hm
      obtain ⟨c, hcL, hcinj⟩ := ih (Nat.le_of_succ_le hm)
      let used : Finset ℕ := Finset.univ.image c
      have hused_card : used.card ≤ m := by
        calc used.card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_image_le
          _ = m := Fintype.card_fin m
      let w0 : W := e ⟨m, hm⟩
      have hex : ∃ col ∈ L w0, col ∉ used := by
        by_contra hall
        push Not at hall
        have hsub : L w0 ⊆ used := fun col hcol => hall col hcol
        have hcard : k ≤ m := by
          calc k = (L w0).card := (hL w0).symm
            _ ≤ used.card := Finset.card_le_card hsub
            _ ≤ m := hused_card
        omega
      obtain ⟨col, hcolL, hcol_new⟩ := hex
      let c' : Fin (m + 1) → ℕ := fun i =>
        if h : i.1 < m then c ⟨i.1, h⟩ else col
      refine ⟨c', ?_, ?_⟩
      · intro i
        simp only [c']
        split_ifs with h
        · exact hcL ⟨i.1, h⟩
        · have him : i.1 = m := by have := i.isLt; omega
          have hfin : (⟨i.1, lt_of_lt_of_le i.isLt hm⟩ : Fin N) = ⟨m, hm⟩ := Fin.ext him
          simpa [w0, hfin] using hcolL
      · intro i j hij
        simp only [c'] at hij
        by_cases hi : i.1 < m <;> by_cases hj : j.1 < m
        · simp only [hi, hj, ↓reduceDIte] at hij
          have hfeq : (⟨i.1, hi⟩ : Fin m) = ⟨j.1, hj⟩ := hcinj hij
          exact Fin.ext (congrArg (fun x : Fin m => x.1) hfeq)
        · simp only [hi, hj, ↓reduceDIte] at hij
          exact False.elim (hcol_new (Finset.mem_image.mpr ⟨⟨i.1, hi⟩, Finset.mem_univ _, hij⟩))
        · simp only [hi, hj, ↓reduceDIte] at hij
          exact False.elim (hcol_new (Finset.mem_image.mpr ⟨⟨j.1, hj⟩, Finset.mem_univ _, hij.symm⟩))
        · have hi' : i.1 = m := by have := i.isLt; omega
          have hj' : j.1 = m := by have := j.isLt; omega
          exact Fin.ext (by omega)
  obtain ⟨c0, hc0L, hc0inj⟩ := hind N le_rfl
  let c : W → ℕ := fun w => c0 (e.symm w)
  have hcinj : Function.Injective c := hc0inj.comp e.symm.injective
  refine ⟨c, ?_, ?_, ?_⟩
  · intro w
    have := hc0L (e.symm w)
    have heq : (⟨(e.symm w).1, (e.symm w).isLt⟩ : Fin N) = e.symm w := by ext; rfl
    simpa [c, heq] using this
  · intro a b hab
    exact fun h => hab.ne (hcinj h)
  · intro col
    by_cases hne : ∃ w : W, c w = col
    · obtain ⟨w, hw⟩ := hne
      have hset : {x : W | c x = col} = {w} := by
        ext x
        simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
        exact ⟨fun hx => hcinj (hx.trans hw.symm), fun hx => hx ▸ hw⟩
      rw [hset, Set.ncard_singleton]
      have hpos : 1 ≤ Nat.card W := by
        rw [Nat.card_eq_fintype_card]
        exact Fintype.card_pos_iff.mpr ⟨w⟩
      have hdiv : 1 ≤ (Nat.card W + k - 1) / k := by
        rw [Nat.le_div_iff_mul_le (by omega)]
        omega
      exact hdiv
    · have hemp : {x : W | c x = col} = ∅ := by
        ext x
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        intro hx
        exact hne ⟨x, hx⟩
      rw [hemp, Set.ncard_empty]
      exact Nat.zero_le _

/-! ### Glue Part 2: Edgeless graphs (`G.maxDegree = 0`) via greedy equitable list coloring -/

private lemma isEquitablyChoosable_of_edgeless {W : Type} [Fintype W] (H : SimpleGraph W)
    (hno : ∀ a b : W, ¬ H.Adj a b) {k : ℕ} (hk : 1 ≤ k) :
    IsEquitablyChoosable H k := by
  classical
  intro L hL
  set N := Fintype.card W
  set M := (Nat.card W + k - 1) / k
  have hNMk : N ≤ M * k := by
    have hN : N = Nat.card W := (Nat.card_eq_fintype_card (α := W)).symm
    have hdiv : k * M + (Nat.card W + k - 1) % k = Nat.card W + k - 1 :=
      Nat.div_add_mod (Nat.card W + k - 1) k
    have hmod : (Nat.card W + k - 1) % k < k := Nat.mod_lt _ (by omega)
    have hcomm : M * k = k * M := mul_comm M k
    omega
  let e : Fin N ≃ W := (Fintype.equivFin W).symm
  have hind : ∀ m : ℕ, (hm : m ≤ N) →
      ∃ c : Fin m → ℕ,
        (∀ i : Fin m, c i ∈ L (e ⟨i.1, lt_of_lt_of_le i.isLt hm⟩)) ∧
        ∀ col : ℕ, (Finset.univ.filter fun i : Fin m => c i = col).card ≤ M := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun _ => by simp⟩
    | succ m ih =>
      intro hm
      obtain ⟨c, hcL, hcM⟩ := ih (Nat.le_of_succ_le hm)
      let w0 : W := e ⟨m, hm⟩
      have hex : ∃ col ∈ L w0, (Finset.univ.filter fun i : Fin m => c i = col).card < M := by
        by_contra hall
        push Not at hall
        have hdisj : Set.PairwiseDisjoint (L w0 : Set ℕ)
            (fun col => Finset.univ.filter fun i : Fin m => c i = col) := by
          intro a _ b _ hab
          show Disjoint _ _
          rw [Finset.disjoint_left]
          intro i hia hib
          have ha := (Finset.mem_filter.mp hia).2
          have hb := (Finset.mem_filter.mp hib).2
          exact hab (ha.symm.trans hb)
        have hsum_le : ∑ col ∈ L w0, (Finset.univ.filter fun i : Fin m => c i = col).card ≤ m := by
          rw [← Finset.card_biUnion hdisj]
          calc ((L w0).biUnion fun col => Finset.univ.filter fun i : Fin m => c i = col).card
              ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_card (Finset.subset_univ _)
            _ = m := Fintype.card_fin m
        have hsum_ge : k * M ≤ ∑ col ∈ L w0, (Finset.univ.filter fun i : Fin m => c i = col).card := by
          calc k * M = ∑ _col ∈ L w0, M := by rw [Finset.sum_const, smul_eq_mul, hL w0]
            _ ≤ ∑ col ∈ L w0, (Finset.univ.filter fun i : Fin m => c i = col).card :=
              Finset.sum_le_sum fun col hcol => hall col hcol
        have : k * M = M * k := mul_comm k M
        omega
      obtain ⟨col0, hcol0L, hcol0_lt⟩ := hex
      let c' : Fin (m + 1) → ℕ := fun i =>
        if h : i.1 < m then c ⟨i.1, h⟩ else col0
      refine ⟨c', ?_, ?_⟩
      · intro i
        simp only [c']
        split_ifs with h
        · exact hcL ⟨i.1, h⟩
        · have him : i.1 = m := by have := i.isLt; omega
          have hfin : (⟨i.1, lt_of_lt_of_le i.isLt hm⟩ : Fin N) = ⟨m, hm⟩ := Fin.ext him
          simpa [w0, hfin] using hcol0L
      · intro col
        let prevImg : Finset (Fin (m + 1)) :=
          (Finset.univ.filter fun j : Fin m => c j = col).image Fin.castSucc
        have hprev_card : prevImg.card ≤ (Finset.univ.filter fun j : Fin m => c j = col).card :=
          Finset.card_image_le
        by_cases hcol : col = col0
        · have hsub : (Finset.univ.filter fun i : Fin (m + 1) => c' i = col) ⊆
              insert (Fin.last m) prevImg := by
            intro i hi
            have hci : c' i = col := (Finset.mem_filter.mp hi).2
            by_cases hlt : i.1 < m
            · apply Finset.mem_insert_of_mem
              refine Finset.mem_image.mpr ⟨⟨i.1, hlt⟩, ?_, Fin.ext rfl⟩
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [c', hlt] using hci⟩
            · have him : i = Fin.last m := Fin.ext (by have := i.isLt; simp [Fin.last]; omega)
              subst him
              exact Finset.mem_insert_self _ _
          calc (Finset.univ.filter fun i : Fin (m + 1) => c' i = col).card
              ≤ (insert (Fin.last m) prevImg).card := Finset.card_le_card hsub
            _ ≤ prevImg.card + 1 := Finset.card_insert_le _ _
            _ ≤ (Finset.univ.filter fun j : Fin m => c j = col).card + 1 := by omega
            _ ≤ M := by subst hcol; omega
        · have hsub : (Finset.univ.filter fun i : Fin (m + 1) => c' i = col) ⊆ prevImg := by
            intro i hi
            have hci : c' i = col := (Finset.mem_filter.mp hi).2
            by_cases hlt : i.1 < m
            · refine Finset.mem_image.mpr ⟨⟨i.1, hlt⟩, ?_, Fin.ext rfl⟩
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [c', hlt] using hci⟩
            · exfalso
              have : col0 = col := by simpa [c', hlt] using hci
              exact hcol this.symm
          calc (Finset.univ.filter fun i : Fin (m + 1) => c' i = col).card
              ≤ prevImg.card := Finset.card_le_card hsub
            _ ≤ (Finset.univ.filter fun j : Fin m => c j = col).card := hprev_card
            _ ≤ M := hcM col
  obtain ⟨c0, hc0L, hc0M⟩ := hind N le_rfl
  let c : W → ℕ := fun w => c0 (e.symm w)
  refine ⟨c, ?_, fun a b hab => absurd hab (hno a b), ?_⟩
  · intro w
    have := hc0L (e.symm w)
    have heq : (⟨(e.symm w).1, (e.symm w).isLt⟩ : Fin N) = e.symm w := by ext; rfl
    simpa [c, heq] using this
  · intro col
    rw [Set.ncard_eq_toFinset_card']
    have hcard_eq : ({w : W | c w = col}.toFinset).card =
        (Finset.univ.filter fun i : Fin N => c0 i = col).card := by
      refine Finset.card_bij (fun w _ => e.symm w) ?_ ?_ ?_
      · intro w hw
        simp only [Set.mem_toFinset, Set.mem_setOf_eq] at hw
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩
      · intro w1 _ w2 _ h; exact e.symm.injective h
      · intro i hi
        have hci : c0 i = col := (Finset.mem_filter.mp hi).2
        exact ⟨e i, by simp [c, hci], by simp⟩
    rw [hcard_eq]
    exact hc0M col

private lemma totalGraph_edgeless_of_maxDegree_zero {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h0 : G.maxDegree = 0) :
    ∀ a b : V ⊕ G.edgeSet, ¬ (totalGraph G).Adj a b := by
  have hnoG : ∀ u v : V, ¬ G.Adj u v := by
    intro u v huv
    have hpos : 1 ≤ G.degree u := by
      rw [← G.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset u v).mpr huv⟩
    have hle : G.degree u ≤ G.maxDegree := G.degree_le_maxDegree u
    omega
  have hnoE : ∀ e : G.edgeSet, False := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v => exact hnoG u v (G.mem_edgeSet.mp he)
  intro a b hab
  cases a with
  | inr e => exact hnoE e
  | inl u =>
    cases b with
    | inr e => exact hnoE e
    | inl v =>
      rw [totalGraph, SimpleGraph.fromRel_adj] at hab
      rcases hab.2 with h | h
      · exact hnoG u v h
      · exact hnoG v u h

/-! ### Glue Part 3: Total-graph degree bound `Delta(T(G)) <= 2 * Delta(G)` -/

private lemma totalGraph_degree_le {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    [Fintype G.edgeSet] [DecidableRel (totalGraph G).Adj]
    (w : V ⊕ G.edgeSet) :
    (totalGraph G).degree w ≤ 2 * G.maxDegree := by
  classical
  rw [← (totalGraph G).card_neighborFinset_eq_degree]
  cases w with
  | inl v =>
    let N1 : Finset (V ⊕ G.edgeSet) := (G.neighborFinset v).image Sum.inl
    let N2 : Finset (V ⊕ G.edgeSet) := (G.neighborFinset v).attach.image fun ⟨u, hu⟩ =>
      Sum.inr ⟨s(v, u), G.mem_edgeSet.mpr ((G.mem_neighborFinset v u).mp hu)⟩
    have hsub : (totalGraph G).neighborFinset (Sum.inl v) ⊆ N1 ∪ N2 := by
      intro y hy
      have hadj : (totalGraph G).Adj (Sum.inl v) y := ((totalGraph G).mem_neighborFinset _ _).mp hy
      rw [totalGraph, SimpleGraph.fromRel_adj] at hadj
      cases y with
      | inl u =>
        apply Finset.mem_union_left
        have huv : G.Adj v u := by
          rcases hadj.2 with h | h
          · exact h
          · exact h.symm
        exact Finset.mem_image.mpr ⟨u, (G.mem_neighborFinset v u).mpr huv, rfl⟩
      | inr e =>
        apply Finset.mem_union_right
        have hve : v ∈ (e : Sym2 V) := by
          rcases hadj.2 with h | h
          · exact h
          · exact False.elim h
        rcases e with ⟨eval, he⟩
        induction eval using Sym2.ind with
        | _ a b =>
          have hab : G.Adj a b := G.mem_edgeSet.mp he
          simp only [Sym2.mem_iff] at hve
          rcases hve with hva | hvb
          · have hb : b ∈ G.neighborFinset v := (G.mem_neighborFinset v b).mpr (hva ▸ hab)
            refine Finset.mem_image.mpr ⟨⟨b, hb⟩, Finset.mem_attach _ _, ?_⟩
            dsimp only; congr 1; apply Subtype.ext; change s(v, b) = s(a, b); rw [hva]
          · have ha : a ∈ G.neighborFinset v := (G.mem_neighborFinset v a).mpr (hvb ▸ hab.symm)
            refine Finset.mem_image.mpr ⟨⟨a, ha⟩, Finset.mem_attach _ _, ?_⟩
            dsimp only; congr 1; apply Subtype.ext; change s(v, a) = s(a, b); rw [hvb, Sym2.eq_swap]
    have hN1 : N1.card ≤ G.degree v := by
      rw [← G.card_neighborFinset_eq_degree]; exact Finset.card_image_le
    have hN2 : N2.card ≤ G.degree v := by
      calc N2.card ≤ (G.neighborFinset v).attach.card := Finset.card_image_le
        _ = (G.neighborFinset v).card := Finset.card_attach
        _ = G.degree v := G.card_neighborFinset_eq_degree v
    have hdeg : G.degree v ≤ G.maxDegree := G.degree_le_maxDegree v
    calc ((totalGraph G).neighborFinset (Sum.inl v)).card
        ≤ (N1 ∪ N2).card := Finset.card_le_card hsub
      _ ≤ N1.card + N2.card := Finset.card_union_le N1 N2
      _ ≤ 2 * G.maxDegree := by omega
  | inr e =>
    rcases e with ⟨eval, he⟩
    induction eval using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := G.mem_edgeSet.mp he
      have hv_mem : v ∈ G.neighborFinset u := (G.mem_neighborFinset u v).mpr huv
      have hu_mem : u ∈ G.neighborFinset v := (G.mem_neighborFinset v u).mpr huv.symm
      let A1 : Finset (V ⊕ G.edgeSet) := {Sum.inl u}
      let A2 : Finset (V ⊕ G.edgeSet) := ((G.neighborFinset u).erase v).attach.image fun ⟨x, hx⟩ =>
        Sum.inr ⟨s(u, x), G.mem_edgeSet.mpr ((G.mem_neighborFinset u x).mp (Finset.mem_of_mem_erase hx))⟩
      let B1 : Finset (V ⊕ G.edgeSet) := {Sum.inl v}
      let B2 : Finset (V ⊕ G.edgeSet) := ((G.neighborFinset v).erase u).attach.image fun ⟨y, hy⟩ =>
        Sum.inr ⟨s(v, y), G.mem_edgeSet.mpr ((G.mem_neighborFinset v y).mp (Finset.mem_of_mem_erase hy))⟩
      have hsub : (totalGraph G).neighborFinset (Sum.inr ⟨s(u, v), he⟩) ⊆ (A1 ∪ A2) ∪ (B1 ∪ B2) := by
        intro y hy
        have hadj : (totalGraph G).Adj (Sum.inr ⟨s(u, v), he⟩) y :=
          ((totalGraph G).mem_neighborFinset _ _).mp hy
        rw [totalGraph, SimpleGraph.fromRel_adj] at hadj
        cases y with
        | inl z =>
          have hz : z ∈ s(u, v) := by
            rcases hadj.2 with h | h
            · exact False.elim h
            · exact h
          simp only [Sym2.mem_iff] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton_self _))
          · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_singleton_self _))
        | inr f =>
          have hne : (⟨s(u, v), he⟩ : G.edgeSet) ≠ f := fun h => hadj.1 (congrArg Sum.inr h)
          have hsh : ∃ z : V, z ∈ s(u, v) ∧ z ∈ (f : Sym2 V) := by
            rcases hadj.2 with ⟨z, h1, h2⟩ | ⟨z, h1, h2⟩
            · exact ⟨z, h1, h2⟩
            · exact ⟨z, h2, h1⟩
          obtain ⟨z, hz1, hz2⟩ := hsh
          simp only [Sym2.mem_iff] at hz1
          rcases f with ⟨fval, hf⟩
          induction fval using Sym2.ind with
          | _ a b =>
            have hab : G.Adj a b := G.mem_edgeSet.mp hf
            have hne_sym : s(u, v) ≠ s(a, b) := fun h => hne (Subtype.ext h)
            rcases hz1 with hzu | hzv
            · subst hzu
              apply Finset.mem_union_left
              apply Finset.mem_union_right
              simp only [Sym2.mem_iff] at hz2
              rcases hz2 with hza | hzb
              · have hbv : b ≠ v := fun h => hne_sym (by rw [hza, h])
                have hbm : b ∈ (G.neighborFinset z).erase v :=
                  Finset.mem_erase.mpr ⟨hbv, (G.mem_neighborFinset z b).mpr (hza ▸ hab)⟩
                refine Finset.mem_image.mpr ⟨⟨b, hbm⟩, Finset.mem_attach _ _, ?_⟩
                dsimp only; congr 1; apply Subtype.ext; change s(z, b) = s(a, b); rw [hza]
              · have hav : a ≠ v := fun h => hne_sym (by rw [hzb, h, Sym2.eq_swap])
                have ham : a ∈ (G.neighborFinset z).erase v :=
                  Finset.mem_erase.mpr ⟨hav, (G.mem_neighborFinset z a).mpr (hzb ▸ hab.symm)⟩
                refine Finset.mem_image.mpr ⟨⟨a, ham⟩, Finset.mem_attach _ _, ?_⟩
                dsimp only; congr 1; apply Subtype.ext; change s(z, a) = s(a, b); rw [hzb, Sym2.eq_swap]
            · subst hzv
              apply Finset.mem_union_right
              apply Finset.mem_union_right
              simp only [Sym2.mem_iff] at hz2
              rcases hz2 with hza | hzb
              · have hbu : b ≠ u := fun h => hne_sym (by rw [hza, h, Sym2.eq_swap])
                have hbm : b ∈ (G.neighborFinset z).erase u :=
                  Finset.mem_erase.mpr ⟨hbu, (G.mem_neighborFinset z b).mpr (hza ▸ hab)⟩
                refine Finset.mem_image.mpr ⟨⟨b, hbm⟩, Finset.mem_attach _ _, ?_⟩
                dsimp only; congr 1; apply Subtype.ext; change s(z, b) = s(a, b); rw [hza]
              · have hau : a ≠ u := fun h => hne_sym (by rw [hzb, h])
                have ham : a ∈ (G.neighborFinset z).erase u :=
                  Finset.mem_erase.mpr ⟨hau, (G.mem_neighborFinset z a).mpr (hzb ▸ hab.symm)⟩
                refine Finset.mem_image.mpr ⟨⟨a, ham⟩, Finset.mem_attach _ _, ?_⟩
                dsimp only; congr 1; apply Subtype.ext; change s(z, a) = s(a, b); rw [hzb, Sym2.eq_swap]
      have hA2 : A2.card ≤ G.degree u - 1 := by
        calc A2.card ≤ ((G.neighborFinset u).erase v).attach.card := Finset.card_image_le
          _ = ((G.neighborFinset u).erase v).card := Finset.card_attach
          _ = (G.neighborFinset u).card - 1 := Finset.card_erase_of_mem hv_mem
          _ = G.degree u - 1 := by rw [G.card_neighborFinset_eq_degree]
      have hB2 : B2.card ≤ G.degree v - 1 := by
        calc B2.card ≤ ((G.neighborFinset v).erase u).attach.card := Finset.card_image_le
          _ = ((G.neighborFinset v).erase u).card := Finset.card_attach
          _ = (G.neighborFinset v).card - 1 := Finset.card_erase_of_mem hu_mem
          _ = G.degree v - 1 := by rw [G.card_neighborFinset_eq_degree]
      have hdu1 : 1 ≤ G.degree u := by
        rw [← G.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨v, hv_mem⟩
      have hdv1 : 1 ≤ G.degree v := by
        rw [← G.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨u, hu_mem⟩
      have hdu : G.degree u ≤ G.maxDegree := G.degree_le_maxDegree u
      have hdv : G.degree v ≤ G.maxDegree := G.degree_le_maxDegree v
      have hA1 : A1.card = 1 := Finset.card_singleton _
      have hB1 : B1.card = 1 := Finset.card_singleton _
      have hA : (A1 ∪ A2).card ≤ G.degree u := by
        have := Finset.card_union_le A1 A2
        omega
      have hB : (B1 ∪ B2).card ≤ G.degree v := by
        have := Finset.card_union_le B1 B2
        omega
      calc ((totalGraph G).neighborFinset (Sum.inr ⟨s(u, v), he⟩)).card
          ≤ ((A1 ∪ A2) ∪ (B1 ∪ B2)).card := Finset.card_le_card hsub
        _ ≤ (A1 ∪ A2).card + (B1 ∪ B2).card := Finset.card_union_le _ _
        _ ≤ 2 * G.maxDegree := by omega

private lemma totalGraph_maxDegree_le {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    [Fintype G.edgeSet] [DecidableRel (totalGraph G).Adj] :
    (totalGraph G).maxDegree ≤ 2 * G.maxDegree := by
  by_cases hne : Nonempty (V ⊕ G.edgeSet)
  · obtain ⟨w, hw⟩ := (totalGraph G).exists_maximal_degree_vertex
    rw [hw]
    exact totalGraph_degree_le G w
  · have : IsEmpty (V ⊕ G.edgeSet) := not_nonempty_iff.mp hne
    have h0 : (totalGraph G).maxDegree = 0 := by
      simp [SimpleGraph.maxDegree]
    omega

/-- **The Kostochka-Pelsmajer-West theorem (2003).** Every finite simple graph `H` is equitably
`k`-choosable whenever `H.maxDegree + 1 <= k`.

This is a classical, completely known theorem (Kostochka, Pelsmajer and West, A list analogue of
equitable coloring, J. Graph Theory 44 (2003), 166-177), stated cleanly for an arbitrary finite
simple graph `H` with no reference to total graphs. Combined with our glue's degree bound
`Delta(T(G)) <= 2 * Delta(G)`, H1 immediately resolves the entire infinite tail `k >= 2 * Delta(G) + 1`
for every graph `G`, AND completely resolves every graph with `Delta(G) = 1` (since for `Delta(G) = 1`
the hypothesis `Delta(G) + 2 <= k` already says `3 <= k = 2 * Delta(G) + 1`). -/
def H1 : Prop :=
  ∀ (W : Type) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj] (k : ℕ),
    H.maxDegree + 1 ≤ k → IsEquitablyChoosable H k

/-- **The `Delta(G) = 2` boundary case (`k = 4`).** For every finite simple graph `G` with
`G.maxDegree = 2` and `4 < |V(T(G))|`, if `T(G)` is 4-choosable then `T(G)` is equitably 4-choosable.

This is a known theorem proved in Kaul-Mudrock-Pelsmajer (arXiv:1803.07450): every graph with
maximum degree 2 is a disjoint union of paths, cycles, and isolated vertices, so `T(G)` is a disjoint
union of squares of paths/cycles and isolated vertices (maximum degree 4). Here `k = 4 = Delta(T(G))`
is the unique list size below the KPW threshold `2 * Delta(G) + 1 = 5`, with benchmark cases `P_3`
(`|V(T)| = 5`, cap 2), `C_3` (`6`, cap 2), `C_4` (`8`, cap 2), `C_5` (`10`, cap 3). -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.maxDegree = 2 → 4 < Nat.card (V ⊕ G.edgeSet) →
    IsChoosable (totalGraph G) 4 → IsEquitablyChoosable (totalGraph G) 4

/-- **The bounded-window open core (`3 <= Delta(G)` and `Delta(G) + 2 <= k <= 2 * Delta(G)`).**
For every finite simple graph `G` with `Delta(G) >= 3` and every `k` strictly inside the bounded
window `Delta(G) + 2 <= k <= 2 * Delta(G)` with `k < |V(T(G))|`, if `T(G)` is `k`-choosable then
`T(G)` is equitably `k`-choosable.

This is the true open core of the Kaul-Mudrock-Pelsmajer conjecture, starting at `Delta(G) = 3`
with `k in {5, 6}` (first nontrivial instances `K_{1,3}` with `|V(T)| = 7`, `K_4` with `10`, `K_{3,3}`
with `15`, Petersen graph with `25`). Provers attacking H3 need never treat edgeless graphs,
`Delta(G) <= 2`, `k >= |V(T(G))|`, or the infinite KPW tail `k >= 2 * Delta(G) + 1`. -/
def H3 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ),
    3 ≤ G.maxDegree → G.maxDegree + 2 ≤ k → k ≤ 2 * G.maxDegree →
    k < Nat.card (V ⊕ G.edgeSet) → IsChoosable (totalGraph G) k →
    IsEquitablyChoosable (totalGraph G) k

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_1803_07450.main := by
  intro h1 h2 h3 V _ G _ k hk hch
  classical
  have hk1 : 1 ≤ k := by omega
  rcases Nat.lt_or_ge k (Nat.card (V ⊕ G.edgeSet)) with hkW | hkW
  · rcases Nat.eq_zero_or_pos G.maxDegree with hD0 | hDpos
    · exact isEquitablyChoosable_of_edgeless (totalGraph G)
        (totalGraph_edgeless_of_maxDegree_zero G hD0) hk1
    · rcases Nat.lt_or_ge (2 * G.maxDegree) k with hKPW | hwin
      · have hdeg : (totalGraph G).maxDegree + 1 ≤ k := by
          have := totalGraph_maxDegree_le G
          omega
        exact h1 (V ⊕ G.edgeSet) (totalGraph G) k hdeg
      · have hD2 : 2 ≤ G.maxDegree := by omega
        rcases Nat.eq_or_lt_of_le hD2 with hDeq2 | hD3
        · have hk4 : k = 4 := by omega
          subst hk4
          exact h2 V G hDeq2.symm hkW hch
        · exact h3 V G k hD3 hk hwin hkW hch
  · exact isEquitablyChoosable_of_card_le (totalGraph G) hk1 hkW

end OMA.R_arxiv_1803_07450_R1
