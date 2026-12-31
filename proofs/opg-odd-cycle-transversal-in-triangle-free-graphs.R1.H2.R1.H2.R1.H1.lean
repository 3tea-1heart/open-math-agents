import OMAReductions.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R1_H2_R1_H2_R1

-- Credit: @czm111111
-- Source: https://www.openproblemgarden.org/op/odd_cycle_transversal_in_triangle_free_graphs
-- The proof below also covers graphs outside the density and degree ranges in the step.

open Finset SimpleGraph

namespace TenVertexCut

variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A two-colouring with a set of at most k exceptional pairs on U. -/
def Cut (U : Finset V) (k : ℕ) : Prop :=
  ∃ (c : V → Bool) (D : Finset (Sym2 V)), D.card ≤ k ∧
    ∀ x ∈ U, ∀ y ∈ U, G.Adj x y → c x = c y → s(x, y) ∈ D

def N (U : Finset V) (x : V) := U.filter (G.Adj x)

omit [DecidableEq V] [DecidableRel G.Adj] in
lemma cut_mono {U : Finset V} {k l : ℕ} (h : Cut G U k) (hkl : k ≤ l) :
    Cut G U l := by
  obtain ⟨c, D, hd, hp⟩ := h
  exact ⟨c, D, hd.trans hkl, hp⟩

lemma extend_cut {U : Finset V} (x : V) (hx : x ∉ U) {k r : ℕ}
    (h : Cut G U k) (hd : (N G U x).card ≤ 2 * r + 1) :
    Cut G (insert x U) (k + r) := by
  obtain ⟨c, D, hD, hc⟩ := h
  let A := N G U x
  obtain ⟨b, hb⟩ : ∃ b : Bool, (A.filter (fun y => c y = b)).card ≤ r := by
    have ht := card_filter_add_card_filter_not (s := A) (fun y => c y = true)
    have he : A.filter (fun y => ¬ c y = true) = A.filter (fun y => c y = false) := by
      ext y
      simp
    rw [he] at ht
    change A.card ≤ 2 * r + 1 at hd
    by_cases h' : (A.filter fun y => c y = true).card ≤ r
    · exact ⟨true, h'⟩
    · exact ⟨false, by omega⟩
  let T := (A.filter (fun y => c y = b)).image (fun y => s(x, y))
  refine ⟨fun y => if y = x then b else c y, D ∪ T,
    (card_union_le _ _).trans (Nat.add_le_add hD (card_image_le.trans hb)), ?_⟩
  have fresh : ∀ y ∈ U, y ≠ x := by
    rintro y hy rfl
    exact hx hy
  have hnew (y : V) (hy : y ∈ U) (ha : G.Adj x y) (he : c y = b) : s(x, y) ∈ D ∪ T :=
    mem_union_right _ (mem_image.mpr ⟨y, mem_filter.mpr ⟨mem_filter.mpr ⟨hy, ha⟩, he⟩, rfl⟩)
  intro u hu0 w hw0 hcheck heq
  rcases mem_insert.mp hu0 with rfl | hu <;> rcases mem_insert.mp hw0 with rfl | hw
  · exact (hcheck.ne rfl).elim
  · apply hnew w hw hcheck
    simpa [fresh w hw] using heq.symm
  · rw [Sym2.eq_swap]
    apply hnew u hu hcheck.symm
    simpa [fresh u hu] using heq
  · exact mem_union_left _ (hc u hu w hw hcheck (by simpa [fresh u hu, fresh w hw] using heq))

omit [DecidableEq V] in
lemma nbr_mono {S U : Finset V} (h : S ⊆ U) (x : V) : N G S x ⊆ N G U x :=
  filter_subset_filter _ h

/-- Add the vertices outside the starting cut one at a time. -/
lemma grow {S U : Finset V} {k r : ℕ} (hs : S ⊆ U) (h : Cut G S k)
    (hd : ∀ x ∈ U, x ∉ S → (N G U x).card ≤ 2 * r + 1) :
    Cut G U (k + (U.card - S.card) * r) := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases he : U ⊆ S
    · exact cut_mono G (show Cut G U k from (Subset.antisymm he hs) ▸ h)
        (Nat.le_add_right _ _)
    obtain ⟨x, hx, hxs⟩ := Finset.not_subset.mp he
    have hs' : S ⊆ U.erase x := subset_erase.mpr ⟨hs, hxs⟩
    have he' := ih _ (erase_ssubset hx) hs' fun y hy hy' =>
      (card_le_card (nbr_mono G (erase_subset x U) y)).trans (hd y (mem_of_mem_erase hy) hy')
    have ht := extend_cut G x (notMem_erase _ _) he' (r := r)
      ((card_le_card (nbr_mono G (erase_subset x U) x)).trans (hd x hx hxs))
    have hm : U.card - S.card = (U.erase x).card - S.card + 1 := by
      have := card_le_card hs'
      have := card_erase_add_one hx
      omega
    rw [insert_erase hx] at ht
    rw [hm, Nat.add_mul, one_mul, ← add_assoc]
    exact ht

omit [DecidableEq V] in
lemma indep (ht : G.CliqueFree 3) {U : Finset V} {x a b : V}
    (ha : a ∈ N G U x) (hb : b ∈ N G U x) (he : G.Adj a b) : False :=
  G.isIndepSet_neighborSet_of_triangleFree ht x (mem_filter.mp ha).2 (mem_filter.mp hb).2 he.ne he

/-- The two independent neighbourhoods of an edge are disjoint. -/
lemma edge_cover (ht : G.CliqueFree 3) (U : Finset V) {x y : V} (hxy : G.Adj x y)
    {r : ℕ} (hd : ∀ z ∈ U, (N G U z).card ≤ 2 * r + 1) :
    Cut G U ((U.card - ((N G U x).card + (N G U y).card)) * r) := by
  let A := N G U x
  let B := N G U y
  have hdis : Disjoint A B := by
    refine disjoint_left.mpr ?_
    intro z hz hz'
    exact G.isIndepSet_neighborSet_of_triangleFree ht z (mem_filter.mp hz).2.symm
      (mem_filter.mp hz').2.symm hxy.ne hxy
  have hcut : Cut G (A ∪ B) 0 := by
    refine ⟨fun z => decide (z ∈ A), ∅, le_rfl, ?_⟩
    intro a ha b hb he hc
    by_cases hm : a ∈ A
    · have hm' : b ∈ A := by simpa [hm] using hc.symm
      exact (indep G ht hm hm' he).elim
    · have hm' : b ∉ A := by simpa [hm] using hc.symm
      exact (indep G ht ((mem_union.mp ha).resolve_left hm)
        ((mem_union.mp hb).resolve_left hm') he).elim
  have hsub : A ∪ B ⊆ U := union_subset (filter_subset _ U) (filter_subset _ U)
  have he := grow G hsub hcut (r := r) fun z hz _ => hd z hz
  rw [zero_add, card_union_of_disjoint hdis] at he
  exact he

lemma two_pairs (T : Finset V) (ht : T.card ≤ 2) :
    ∃ D : Finset (Sym2 V), D.card ≤ 1 ∧ ∀ a ∈ T, ∀ b ∈ T, a ≠ b → s(a, b) ∈ D := by
  by_cases h : ∃ x ∈ T, ∃ y ∈ T, x ≠ y
  · obtain ⟨x, hx, y, hy, hn⟩ := h
    have he : ({x,y} : Finset V) = T :=
      eq_of_subset_of_card_le (insert_subset hx (singleton_subset_iff.mpr hy)) (by simpa [hn] using ht)
    refine ⟨{s(x,y)}, by simp, ?_⟩
    rw [← he]
    intro a ha b hb hab
    simp only [mem_insert, mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (hab rfl).elim
    · exact mem_singleton_self _
    · exact mem_singleton.mpr Sym2.eq_swap
    · exact (hab rfl).elim
  · exact ⟨∅, by simp, fun a ha b hb hn => (h ⟨a, ha, b, hb, hn⟩).elim⟩

/-- When at most two vertices are left outside a closed neighbourhood, at most
one edge needs to be deleted. -/
lemma large_star (ht : G.CliqueFree 3) {U : Finset V} {x : V} (hx : x ∈ U)
    (hd : U.card ≤ (N G U x).card + 3) : Cut G U 1 := by
  let A := N G U x
  let T := (U \ A).erase x
  have hm : x ∈ U \ A := by simp [A, N, hx]
  have hT : T.card ≤ 2 := by
    have hc := card_erase_add_one hm
    rw [card_sdiff_of_subset (show A ⊆ U from filter_subset _ _)] at hc
    change U.card ≤ A.card + 3 at hd
    change ((U \ A).erase x).card ≤ 2
    omega
  obtain ⟨D, hD, hdel⟩ := two_pairs T hT
  refine ⟨fun z => decide (z ∈ A), D, hD, ?_⟩
  intro a ha b hb he hc
  by_cases hma : a ∈ A
  · have hmb : b ∈ A := by simpa [hma] using hc.symm
    exact (indep G ht hma hmb he).elim
  · have hmb : b ∉ A := by simpa [hma] using hc.symm
    have hax : a ≠ x := fun e => hmb (mem_filter.mpr ⟨hb, e ▸ he⟩)
    have hbx : b ≠ x := fun e => hma (mem_filter.mpr ⟨ha, e ▸ he.symm⟩)
    exact hdel a (mem_erase.mpr ⟨hax, mem_sdiff.mpr ⟨ha,hma⟩⟩)
      b (mem_erase.mpr ⟨hbx, mem_sdiff.mpr ⟨hb,hmb⟩⟩) he.ne

def cost (n : ℕ) : ℕ := if n ≤ 4 then 0 else if n ≤ 7 then 1 else n - 6

/-- The inductive step when x has degree two or three, and every neighbour
of x has degree at most two. Removing x makes the neighbours cheap to add back. -/
lemma peel_star {U : Finset V} {x : V} (hx : x ∈ U) (hU : U.card ≤ 7)
    (hlo : 2 ≤ (N G U x).card) (hhi : (N G U x).card ≤ 3)
    (hl : ∀ y ∈ N G U x, (N G U y).card ≤ 2)
    (ih : ∀ S ⊂ U, S.card ≤ 10 → Cut G S (cost S.card)) :
    Cut G U 1 := by
  let W := U.erase x
  let S := W \ N G U x
  have hs : S ⊆ W := sdiff_subset
  have hsub : N G U x ⊆ W := by
    exact subset_erase.mpr ⟨filter_subset _ _, by simp [N]⟩
  have hw : W.card + 1 = U.card := card_erase_add_one hx
  have hsc : S.card ≤ 4 := by
    change (W \ N G U x).card ≤ 4
    rw [card_sdiff_of_subset hsub]
    omega
  have hbase := ih S (Finset.ssubset_of_subset_of_ssubset hs (erase_ssubset hx)) (by omega)
  have hrest : Cut G W 0 := by
    have hn : ∀ y ∈ W, y ∉ S → (N G W y).card ≤ 2 * 0 + 1 := by
      intro y hy hys
      have hym : y ∈ N G U x := by
        by_contra hy'
        exact hys (mem_sdiff.mpr ⟨hy, hy'⟩)
      have hxy : x ∈ N G U y := mem_filter.mpr ⟨hx,(mem_filter.mp hym).2.symm⟩
      have hcard := card_erase_add_one hxy
      have ht := hl y hym
      rw [show N G W y = (N G U y).erase x from filter_erase _ _ _]
      omega
    simpa [cost, hsc] using grow G hs hbase hn
  have hi := extend_cut G x (notMem_erase x U) hrest (r := 1)
    ((card_le_card (nbr_mono G (erase_subset x U) x)).trans hhi)
  simpa [W, insert_erase hx] using hi

lemma peel_one {U : Finset V} {x : V} (hx : x ∈ U) (hU : U.card ≤ 10)
    (hd : (N G U x).card ≤ 1 ∨ (8 ≤ U.card ∧ (N G U x).card ≤ 3))
    (ih : ∀ S ⊂ U, S.card ≤ 10 → Cut G S (cost S.card)) :
    Cut G U (cost U.card) := by
  have hs := card_erase_add_one hx
  have h := ih _ (erase_ssubset hx) (by omega)
  have hh := extend_cut G x (notMem_erase x U) h (r := cost U.card - cost (U.erase x).card)
    ((card_le_card (nbr_mono G (erase_subset x U) x)).trans (by
      unfold cost
      split_ifs <;> omega))
  rw [insert_erase hx] at hh
  exact cut_mono G hh (by unfold cost; split_ifs <;> omega)

/-- Cost of a cut on any induced subgraph of order at most ten.
Below order five a positive minimum degree of two forces an edge whose
neighbourhoods cover the graph. At orders five through seven either a
large star suffices or a degree-three pair leaves at most one vertex.
From order eight on, the budget grows by one for each additional vertex. -/
theorem cut_ten (ht : G.CliqueFree 3) (U : Finset V) (hU : U.card ≤ 10) :
    Cut G U (cost U.card) := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with hu | hu
    · subst U
      exact ⟨fun _ => false, ∅, Nat.zero_le _, by simp⟩
    by_cases hlow : ∃ x ∈ U, (N G U x).card ≤ 1 ∨ (8 ≤ U.card ∧ (N G U x).card ≤ 3)
    · obtain ⟨x, hx, hd⟩ := hlow
      exact peel_one G hx hU hd ih
    push Not at hlow
    obtain ⟨x, hx, hmax⟩ := exists_max_image U (fun v => (N G U v).card) hu
    have hmin (v : V) (hv : v ∈ U) : 2 ≤ (N G U v).card := (hlow v hv).1
    obtain ⟨y, hy⟩ := card_pos.mp (show 0 < (N G U x).card from lt_of_lt_of_le (by decide : 0 < 2) (hmin x hx))
    obtain ⟨hyU, hxy⟩ := mem_filter.mp hy
    have whole (hc : U.card ≤ (N G U x).card + (N G U y).card) : Cut G U (cost U.card) := by
      have he := edge_cover G ht U hxy (r := U.card) fun z _ =>
        (show (N G U z).card ≤ U.card from card_filter_le _ _).trans (by omega)
      rw [Nat.sub_eq_zero_of_le hc, zero_mul] at he
      exact cut_mono G he (Nat.zero_le _)
    have hxmin := hmin x hx
    have hymin := hmin y hyU
    by_cases htiny : U.card ≤ 4
    · exact whole (by omega)
    by_cases hsmall : U.card ≤ 7
    · rw [cost, if_neg htiny, if_pos hsmall]
      by_cases hbig : 4 ≤ (N G U x).card
      · exact large_star G ht hx (by omega)
      by_cases hp : ∃ w ∈ N G U x, 3 ≤ (N G U w).card
      · obtain ⟨w, hw, hw3⟩ := hp
        have hx3 : 3 ≤ (N G U x).card := hw3.trans (hmax w (mem_filter.mp hw).1)
        have he := edge_cover G ht U (mem_filter.mp hw).2 (r := 1) fun z hz =>
          (hmax z hz).trans (by omega)
        exact cut_mono G he (by omega)
      · exact peel_star G hx hsmall hxmin (by omega) (fun z hz =>
          Nat.le_of_not_gt fun h => hp ⟨z,hz,h⟩) ih
    have h4 (z : V) (hz : z ∈ U) : 4 ≤ (N G U z).card := by
      have hh := (hlow z hz).2
      omega
    have hx4 := h4 x hx
    have hy4 := h4 y hyU
    by_cases hd : (N G U x).card ≤ 5
    · have he := edge_cover G ht U hxy (r := 2) fun z hz => (hmax z hz).trans hd
      exact cut_mono G he (by rw [cost, if_neg htiny, if_neg hsmall]; omega)
    · exact whole (by omega)

lemma cost_bound (n : ℕ) (hn : n ≤ 10) : (cost n : ℝ) ≤ (n : ℝ)^2 / 25 := by
  interval_cases n <;> norm_num [cost]

end TenVertexCut

open TenVertexCut

/-- The edge-deletion conjecture for all triangle-free graphs on at most ten vertices. -/
theorem TenVertexCut.delete_to_bipartite (V : Type) [Fintype V] (G : SimpleGraph V) (hn : Fintype.card V ≤ 10) (ht : G.CliqueFree 3) :
    ∃ S : Finset (Sym2 V), (S.card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 / 25 ∧
      ∀ (v : V) (c : (G.deleteEdges (S : Set (Sym2 V))).Walk v v),
        c.IsCycle → Even c.length := by
  classical
  obtain ⟨c, D, hd, hc⟩ := cut_ten G ht univ (by simpa using hn)
  refine ⟨D, ?_, ?_⟩
  · rw [card_univ] at hd
    exact le_trans (by exact_mod_cast hd : (D.card : ℝ) ≤ (cost (Fintype.card V) : ℝ))
      (cost_bound _ hn)
  · have hcol : (G.deleteEdges (D : Set (Sym2 V))).Colorable 2 := by
      refine ⟨Coloring.mk (fun u => if c u then (1 : Fin 2) else 0) ?_⟩
      intro u v huv he
      obtain ⟨ha, hnot⟩ := deleteEdges_adj.mp huv
      apply hnot
      apply hc u (mem_univ _) v (mem_univ _) ha
      cases hu : c u <;> cases hv : c v <;> simp_all only [Bool.false_eq_true,
        ↓reduceIte, one_ne_zero, zero_ne_one]
    exact fun v w _ => two_colorable_iff_forall_loop_even.mp hcol v w

theorem OMA.solution : OMA.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R1_H2_R1_H2_R1.H1 := by
  intro V _ G hn ht _ _ _ _ _
  exact TenVertexCut.delete_to_bipartite V G hn ht
