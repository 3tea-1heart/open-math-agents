import OMAReductions.R_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs_R3_H1_R1

namespace OMA.R_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs_R3_H1_R1_H2_R1
open OMA.S_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs
open Finset

/-- The high-degree regular tournament case. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : Digraph V)
    [DecidableRel G.Adj] (k : ℕ), 5 ≤ k → (∀ v, ¬ G.Adj v v) →
    (∀ v, (univ.filter (fun w => G.Adj v w)).card = k) →
    (∀ v, (univ.filter (fun w => G.Adj w v)).card = k) →
    (∀ v : V, ∃ A B : Finset V, (∀ a ∈ A, G.Adj a v) ∧ (∀ b ∈ B, G.Adj v b) ∧
      2 ≤ A.card ∧ 2 ≤ B.card ∧ k < A.card + B.card ∧ ∀ a ∈ A, ∀ b ∈ B, G.Adj a b) →
    (∀ x y, G.Adj x y → ¬ G.Adj y x) →
    (∀ x y, x ≠ y → G.Adj x y ∨ G.Adj y x) →
    ∃ (len : Fin ((k + 1).choose 2) → ℕ) (cyc : ∀ j, Fin (len j) → V),
      (∀ j, IsDirectedCycle G (cyc j)) ∧
      ∀ i j, i ≠ j → Disjoint (arcSet (cyc i)) (arcSet (cyc j))

/-- The high-degree oriented case with a missing pair. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : Digraph V)
    [DecidableRel G.Adj] (k : ℕ), 5 ≤ k → (∀ v, ¬ G.Adj v v) →
    (∀ v, (univ.filter (fun w => G.Adj v w)).card = k) →
    (∀ v, (univ.filter (fun w => G.Adj w v)).card = k) →
    (∀ v : V, ∃ A B : Finset V, (∀ a ∈ A, G.Adj a v) ∧ (∀ b ∈ B, G.Adj v b) ∧
      2 ≤ A.card ∧ 2 ≤ B.card ∧ k < A.card + B.card ∧ ∀ a ∈ A, ∀ b ∈ B, G.Adj a b) →
    (∀ x y, G.Adj x y → ¬ G.Adj y x) →
    (∃ x y, x ≠ y ∧ ¬ G.Adj x y ∧ ¬ G.Adj y x) →
    ∃ (len : Fin ((k + 1).choose 2) → ℕ) (cyc : ∀ j, Fin (len j) → V),
      (∀ j, IsDirectedCycle G (cyc j)) ∧
      ∀ i j, i ≠ j → Disjoint (arcSet (cyc i)) (arcSet (cyc j))

section
variable {V : Type} [Fintype V] [DecidableEq V] {k : ℕ}

private def Block (R : V → V → Prop) (v : V) (A B : Finset V) : Prop :=
  (∀ a ∈ A, R a v) ∧ (∀ b ∈ B, R v b) ∧
  (∀ a ∈ A, ∀ b ∈ B, R a b) ∧ 2 ≤ A.card ∧ 2 ≤ B.card

-- If one side fills all but one incoming slot, every column has
-- the same predecessors. Follow one column to the next block.
private lemma smallSide (R : V → V → Prop) [DecidableRel R]
    (asym : ∀ x y, R x y → ¬ R y x)
    (ho : ∀ x, (univ.filter (fun y => R x y)).card = k)
    (hi : ∀ y, (univ.filter (fun x => R x y)).card = k)
    (blocks : ∀ x, ∃ C D, Block R x C D)
    (low : k ≤ 4) (v : V) (A B : Finset V) (h : Block R v A B) :
    A.card + 1 < k := by
  by_contra bad
  obtain ⟨av,vb,ab,_,nb⟩ := h
  have nv : v ∉ A := fun hv => asym v v (av v hv) (av v hv)
  have pred : ∀ y ∈ B, ∀ x, R x y → x = v ∨ x ∈ A := by
    intro y hy x xy
    have eq : insert v A = univ.filter (fun z => R z y) := by
      apply eq_of_subset_of_card_le
      · intro z hz
        refine mem_filter.mpr ⟨mem_univ _,?_⟩
        rcases mem_insert.mp hz with e | hz
        · subst z; exact vb y hy
        · exact ab z hz y hy
      · rw [hi, card_insert_of_notMem nv]
        omega
    rw [← mem_insert, eq]
    exact mem_filter.mpr ⟨mem_univ _,xy⟩
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < B.card by omega)
  obtain ⟨C,D,cb,bd,cd,nc,nd⟩ := blocks b
  obtain ⟨a,ha,ha'⟩ : ∃ a ∈ C, a ∈ A := by
    by_contra! none
    have sub : C ⊆ {v} := subset_singleton_iff'.mpr fun x hx =>
      (pred b hb x (cb x hx)).resolve_right (none x hx)
    have lim := card_le_card sub
    rw [card_singleton] at lim
    omega
  have sep : Disjoint B D := by
    refine disjoint_left.mpr ?_
    intro y hy dy
    rcases pred y hy b (bd y dy) with e | ba
    · subst b
      exact asym _ _ (vb v hb) (vb v hb)
    · exact asym _ _ (vb b hb) (av b ba)
  have outside : v ∉ B ∪ D := by
    intro hv
    rcases mem_union.mp hv with hv | hv
    · exact asym _ _ (vb v hv) (vb v hv)
    · exact asym _ _ (vb b hb) (bd v hv)
  have sub : insert v (B ∪ D) ⊆ univ.filter (fun y => R a y) := by
    intro y hy
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases mem_insert.mp hy with e | hy
    · subst y; exact av a ha'
    exact (mem_union.mp hy).elim (ab a ha' y) (cd a ha y)
  have lim := card_le_card sub
  rw [ho,card_insert_of_notMem outside,card_union_of_disjoint sep] at lim
  omega
end

theorem main : H1 → H2 → OMA.R_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs_R3_H1_R1.H2 := by
  intro tournament missing V _ _ _ G _ k _ loop ho hi _ rect asym
  obtain ⟨v⟩ := ‹Nonempty V›
  have big : ∀ u, ∃ A B, Block G.Adj u A B ∧ k < A.card + B.card := by
    intro u
    obtain ⟨A,B,au,ub,total,cross⟩ := rect u
    have edges : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b := by
      intro a ha b hb
      rcases cross a ha b hb with e | e
      · subst b; exact (asym _ _ (au a ha) (ub a hb)).elim
      · exact e
    have ca : A.card ≤ k := (card_le_card (show A ⊆ univ.filter (fun x => G.Adj x u)
      from fun x hx => mem_filter.mpr ⟨mem_univ _,au x hx⟩)).trans (hi u).le
    have cb : B.card ≤ k := (card_le_card (show B ⊆ univ.filter (fun x => G.Adj u x)
      from fun x hx => mem_filter.mpr ⟨mem_univ _,ub x hx⟩)).trans (ho u).le
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < A.card by omega)
    obtain ⟨b,hb⟩ := card_pos.mp (show 0 < B.card by omega)
    have left : insert u A ⊆ univ.filter (fun x => G.Adj x b) := by
      intro x hx
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rcases mem_insert.mp hx with e | hx
      · subst x; exact ub b hb
      · exact edges x hx b hb
    have right : insert u B ⊆ univ.filter (fun x => G.Adj a x) := by
      intro x hx
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rcases mem_insert.mp hx with e | hx
      · subst x; exact au a ha
      · exact edges a ha x hx
    have l := card_le_card left
    have r := card_le_card right
    rw [hi,card_insert_of_notMem (fun hu => loop u (au u hu))] at l
    rw [ho,card_insert_of_notMem (fun hu => loop u (ub u hu))] at r
    exact ⟨A,B,⟨au,ub,edges,by omega,by omega⟩,total⟩
  have blocks : ∀ u, ∃ A B, Block G.Adj u A B := by
    intro u
    obtain ⟨A,B,h,_⟩ := big u
    exact ⟨A,B,h⟩
  let R := fun x y => G.Adj y x
  have rev : ∀ u A B, Block G.Adj u A B → Block R u B A := by
    rintro u A B ⟨au,ub,ab,na,nb⟩
    exact ⟨ub,au,fun b hb a ha => ab a ha b hb,nb,na⟩
  have back : ∀ u, ∃ A B, Block R u A B := by
    intro u
    obtain ⟨A,B,h⟩ := blocks u
    exact ⟨B,A,rev u A B h⟩
  have high : 5 ≤ k := by
    by_contra! small
    have low : k ≤ 4 := by omega
    obtain ⟨A,B,h,total⟩ := big v
    have l := smallSide G.Adj asym ho hi blocks low v A B h
    have r := smallSide R (fun x y => asym y x) hi ho back low v B A (rev v A B h)
    omega
  have normalized : ∀ u : V, ∃ A B : Finset V, (∀ a ∈ A, G.Adj a u) ∧
      (∀ b ∈ B, G.Adj u b) ∧ 2 ≤ A.card ∧ 2 ≤ B.card ∧ k < A.card + B.card ∧
      ∀ a ∈ A, ∀ b ∈ B, G.Adj a b := by
    intro u
    obtain ⟨A,B,⟨au,ub,ab,na,nb⟩,total⟩ := big u
    exact ⟨A,B,au,ub,na,nb,total,ab⟩
  by_cases t : ∀ x y, x ≠ y → G.Adj x y ∨ G.Adj y x
  · exact tournament V G k high loop ho hi normalized asym t
  · push Not at t
    exact missing V G k high loop ho hi normalized asym t

end OMA.R_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs_R3_H1_R1_H2_R1
