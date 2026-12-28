import OMAReductions.R_opg_oriented_trees_in_n_chromatic_digraphs_R2_H2_R2

/-
For every positive demand split, force two adjacent eligible centers.
Keep just one direction of each host edge, so the in and out sets
at one center are automatically disjoint. The local coloring proof
adapts the private greedy and arc-count arguments of PR #288807.
-/

namespace OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R2_H2_R2_H1_R1
open OMA.S_opg_oriented_trees_in_n_chromatic_digraphs
open Finset SimpleGraph
open scoped Classical

private theorem color_of_small_out {V : Type} (R : V → V → Prop) (S : Finset V)
    (a : ℕ) (ha : 0 < a) (hout : ∀ x ∈ S, (S.filter (R x)).card < a) :
    ∃ c : V → Fin (2*a-1), ∀ x ∈ S, ∀ y ∈ S, (fromRel R).Adj x y → c x ≠ c y := by
  classical
  let G := fromRel R
  let p := 2*a-1
  have hp : 0 < p := by unfold p; omega
  have small (U : Finset V) (sub : U ⊆ S) (hu : U.Nonempty) :
      ∃ x ∈ U, (U.filter (G.Adj x)).card < p := by
    by_contra! big
    have trans : (∑ x ∈ U, (U.filter (R x)).card) =
        ∑ y ∈ U, (U.filter (fun x => R x y)).card := by
      have cnt (T : Finset V) (q : V → Prop) [DecidablePred q] :
          (T.filter q).card = ∑ x ∈ T, if q x then 1 else 0 := by simp
      simp only [cnt]
      rw [Finset.sum_comm]
    have mass : (∑ x ∈ U, (U.filter (R x)).card) ≤ U.card * (a-1) := calc
      _ ≤ ∑ _x ∈ U, (a-1) := by
        apply sum_le_sum
        intro x hx
        have le : (U.filter (R x)).card ≤ (S.filter (R x)).card :=
          card_le_card fun y hy => mem_filter.mpr ⟨sub (mem_filter.mp hy).1,(mem_filter.mp hy).2⟩
        have := hout x (sub hx)
        omega
      _ = _ := by simp
    have deg : U.card * p ≤ (∑ x ∈ U, (U.filter (R x)).card) +
        ∑ x ∈ U, (U.filter (R x)).card := calc
      _ = ∑ _x ∈ U, p := by simp
      _ ≤ ∑ x ∈ U, (U.filter (G.Adj x)).card := sum_le_sum big
      _ ≤ ∑ x ∈ U, ((U.filter (R x)).card + (U.filter (fun y => R y x)).card) := by
        apply sum_le_sum
        intro x _
        have incl : U.filter (G.Adj x) ⊆ U.filter (R x) ∪ U.filter (fun y => R y x) := by
          intro y hy
          obtain ⟨hyU,hxy⟩ := mem_filter.mp hy
          rcases ((fromRel_adj _ _ _).mp hxy).2 with h|h
          · exact mem_union_left _ (mem_filter.mpr ⟨hyU,h⟩)
          · exact mem_union_right _ (mem_filter.mpr ⟨hyU,h⟩)
        exact (card_le_card incl).trans (card_union_le _ _)
      _ = _ := by rw [sum_add_distrib, ← trans]
    have eq : p = (a-1)+(a-1)+1 := by unfold p; omega
    rw [eq,Nat.mul_add,Nat.mul_add,Nat.mul_one] at deg
    have := hu.card_pos
    omega
  have paint (T : Finset V) : T ⊆ S →
      ∃ c : V → Fin p, ∀ x ∈ T, ∀ y ∈ T, G.Adj x y → c x ≠ c y := by
    induction T using Finset.strongInductionOn with
    | _ T ih =>
      intro sub
      by_cases hs : T.Nonempty
      · obtain ⟨u, hu, hd⟩ := small T sub hs
        obtain ⟨f, hf⟩ := ih _ (erase_ssubset hu) (fun _ hx => sub (mem_of_mem_erase hx))
        obtain ⟨a, _, ha⟩ := exists_mem_notMem_of_card_lt_card
          (show ((T.filter (G.Adj u)).image f).card < (univ : Finset (Fin p)).card by
            rw [card_univ, Fintype.card_fin]
            exact card_image_le.trans_lt hd)
        have avoid (y : V) (hy : y ∈ T) (h : G.Adj u y) : a ≠ f y :=
          fun e => ha (mem_image.mpr ⟨y, mem_filter.mpr ⟨hy,h⟩, e.symm⟩)
        refine ⟨fun y => if y = u then a else f y, ?_⟩
        intro x hx y hy h
        by_cases ex : x = u
        · subst x
          simpa [h.ne.symm] using avoid y hy h
        by_cases ey : y = u
        · subst y
          simpa [ex] using (avoid x hx h.symm).symm
        simpa [ex,ey] using hf x (mem_erase.mpr ⟨ex,hx⟩) y (mem_erase.mpr ⟨ey,hy⟩) h
      · exact ⟨fun _ => ⟨0,hp⟩, fun x hx => (hs ⟨x,hx⟩).elim⟩
  exact paint S (fun _ hx => hx)

private theorem centers {k : ℕ} {V : Type} [Fintype V] (D : Digraph V)
    (hc : ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber)
    (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hab : a+b = k-1) :
    ∃ R : V → V → Prop, (∀ x y, R x y → D.Adj x y ∧ ¬ R y x) ∧
      ∃ x y, R x y ∧ ∀ z, z = x ∨ z = y →
        a ≤ (univ.filter (R z)).card ∧ b ≤ (univ.filter (fun w => R w z)).card := by
  classical
  obtain ⟨R,asymmR,cover⟩ : ∃ R : V → V → Prop,
      (∀ x y, R x y → D.Adj x y ∧ ¬ R y x) ∧
      (∀ x y, (fromRel D.Adj).Adj x y → R x y ∨ R y x) := by
    let e := Fintype.equivFin V
    let R := fun x y => x ≠ y ∧ D.Adj x y ∧ (¬ D.Adj y x ∨ e x < e y)
    have asymmR : ∀ x y, R x y → D.Adj x y ∧ ¬ R y x := by
      rintro x y ⟨_,h,h'⟩
      refine ⟨h, ?_⟩
      rintro ⟨_,g,g'⟩
      exact (lt_asymm (h'.resolve_left (not_not.mpr g))) (g'.resolve_left (not_not.mpr h))
    have cover (x y : V) (h : (fromRel D.Adj).Adj x y) : R x y ∨ R y x := by
      obtain ⟨ne,ar⟩ := (fromRel_adj _ _ _).mp h
      rcases lt_or_gt_of_ne (e.injective.ne ne) with l|l
      · by_cases hxy : D.Adj x y
        · exact .inl ⟨ne,hxy,.inr l⟩
        exact .inr ⟨ne.symm,ar.resolve_left hxy,.inl hxy⟩
      · by_cases hyx : D.Adj y x
        · exact .inr ⟨ne.symm,hyx,.inr l⟩
        exact .inl ⟨ne,ar.resolve_right hyx,.inl hyx⟩
    exact ⟨R,asymmR,cover⟩
  refine ⟨R, asymmR, ?_⟩
  by_contra absent
  let A := fun x => (univ.filter (R x)).card < a
  let B := fun x => (univ.filter (fun y => R y x)).card < b
  have good (x : V) (u : ¬ A x) (v : ¬ B x) :
      a ≤ (univ.filter (R x)).card ∧ b ≤ (univ.filter (fun w => R w x)).card :=
    ⟨le_of_not_gt u, le_of_not_gt v⟩
  have smallA : ∀ x ∈ univ.filter A, ((univ.filter A).filter (R x)).card < a := by
    intro x hx
    have incl : (univ.filter A).filter (R x) ⊆ univ.filter (R x) :=
      fun y hy => mem_filter.mpr ⟨mem_univ y,(mem_filter.mp hy).2⟩
    exact (card_le_card incl).trans_lt (mem_filter.mp hx).2
  have smallB : ∀ x ∈ univ.filter B, ((univ.filter B).filter (fun y => R y x)).card < b := by
    intro x hx
    have incl : (univ.filter B).filter (fun y => R y x) ⊆ univ.filter (fun y => R y x) :=
      fun y hy => mem_filter.mpr ⟨mem_univ y,(mem_filter.mp hy).2⟩
    exact (card_le_card incl).trans_lt (mem_filter.mp hx).2
  obtain ⟨f,hf⟩ := color_of_small_out R _ a ha smallA
  obtain ⟨g,hg⟩ := color_of_small_out (fun x y => R y x) _ b hb smallB
  let P := Option (Fin (2*a-1) ⊕ Fin (2*b-1))
  let c : V → Option (Fin (2*a-1) ⊕ Fin (2*b-1)) := fun x =>
    if A x then some (.inl (f x))
    else if B x then some (.inr (g x))
    else none
  have sep {x y : V} (h : (fromRel D.Adj).Adj x y) : c x ≠ c y := by
    have rel := cover x y h
    by_cases ax : A x
    · by_cases ay : A y
      · have d := hf x (mem_filter.mpr ⟨mem_univ _,ax⟩) y (mem_filter.mpr ⟨mem_univ _,ay⟩)
          ((fromRel_adj _ _ _).mpr ⟨h.ne,rel⟩)
        simpa [c,ax,ay] using d
      by_cases by' : B y <;> simp [c,ax,ay,by'] <;> (intro eq; cases eq)
    by_cases ay : A y
    · by_cases bx : B x <;> simp [c,ax,ay,bx] <;> (intro eq; cases eq)
    by_cases bx : B x
    · by_cases by' : B y
      · have d := hg x (mem_filter.mpr ⟨mem_univ _,bx⟩) y (mem_filter.mpr ⟨mem_univ _,by'⟩)
          ((fromRel_adj _ _ _).mpr ⟨h.ne,rel.symm⟩)
        simpa [c,ax,ay,bx,by'] using d
      simp [c,ax,ay,bx,by']
    by_cases by' : B y
    · simp [c,ax,ay,bx,by']
    exfalso
    apply absent
    rcases rel with r|r
    · refine ⟨x,y,r,?_⟩
      rintro z (rfl|rfl)
      · exact good _ ax bx
      · exact good _ ay by'
    · refine ⟨y,x,r,?_⟩
      rintro z (rfl|rfl)
      · exact good _ ay by'
      · exact good _ ax bx
  let q := Fintype.equivFin P
  have low : (fromRel D.Adj).chromaticNumber ≤ (Fintype.card P : ℕ∞) :=
    chromaticNumber_le_iff_colorable.mpr
      ⟨Coloring.mk (fun x => q (c x)) (fun {_ _} h => q.injective.ne (sep h))⟩
  have bad : 2*k-2 ≤ Fintype.card P := by exact_mod_cast hc.trans low
  simp only [P, Fintype.card_option, Fintype.card_sum, Fintype.card_fin] at bad
  omega

/-- Place a mixed star given just one eligible center. -/
def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∀ (V : Type) [Fintype V] (D : Digraph V)
    (T : Digraph (Fin k)), IsOrientedTree T →
    ∀ u, (∀ i j, T.Adj i j → i = u ∨ j = u) →
    ∀ R : V → V → Prop, (∀ x y, R x y → D.Adj x y ∧ ¬ R y x) →
    ∀ z, (univ.filter (T.Adj u)).card ≤ (univ.filter (R z)).card →
      (univ.filter (fun v => T.Adj v u)).card ≤ (univ.filter (fun w => R w z)).card →
      ContainsSubdigraph D T

/-- The remaining trees with adjacent eligible centers for each split. -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∀ (V : Type) [Fintype V] (D : Digraph V),
    ((2*k-2 : ℕ) : ℕ∞) ≤ (fromRel D.Adj).chromaticNumber →
    (∀ a b : ℕ, 0 < a → 0 < b → a+b = k-1 →
      ∃ R : V → V → Prop, (∀ x y, R x y → D.Adj x y ∧ ¬ R y x) ∧
        ∃ x y, R x y ∧ ∀ z, z = x ∨ z = y →
          a ≤ (univ.filter (R z)).card ∧ b ≤ (univ.filter (fun w => R w z)).card) →
    ∀ T : Digraph (Fin k), IsOrientedTree T →
    (¬ ∃ c : Fin k → Bool, (∃ x, c x = true) ∧ (∃ x, c x = false) ∧
      ∀ x y, T.Adj x y → c x = true ∧ c y = false) →
    (¬ ∃ u : Fin k, (∀ i j, T.Adj i j → i = u ∨ j = u) ∧
      0 < (univ.filter (T.Adj u)).card ∧ 0 < (univ.filter (fun v => T.Adj v u)).card ∧
      (univ.filter (T.Adj u)).card + (univ.filter (fun v => T.Adj v u)).card = k-1) →
    ContainsSubdigraph D T

theorem main : H1 → H2 → OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R2_H2_R2.H1 := by
  intro star rest k hk V _ D hc T ht mixed
  by_cases h : ∃ u : Fin k, (∀ i j, T.Adj i j → i = u ∨ j = u) ∧
      0 < (univ.filter (T.Adj u)).card ∧ 0 < (univ.filter (fun v => T.Adj v u)).card ∧
      (univ.filter (T.Adj u)).card + (univ.filter (fun v => T.Adj v u)).card = k-1
  · obtain ⟨u,touch,ha,hb,eq⟩ := h
    obtain ⟨R,hr,x,y,_,both⟩ := centers D hc _ _ ha hb eq
    obtain ⟨outdeg,indeg⟩ := both x (.inl rfl)
    exact star k hk V D T ht u touch R hr x outdeg indeg
  exact rest k hk V D hc (centers D hc) T ht mixed h

end OMA.R_opg_oriented_trees_in_n_chromatic_digraphs_R2_H2_R2_H1_R1
