import OMAReductions.R_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs_R2_H2_R2_H1_R1
import Mathlib

-- Credit: @aasper03

/-!
A regular loopless digraph with exactly one reciprocal pair has at least
2k + 2 vertices in this branch. At a vertex outside the reciprocal pair,
the incoming and outgoing neighborhoods are disjoint, forcing at least
2k + 1 vertices. At equality an endpoint of the pair must miss another
vertex, but every vertex outside the reciprocal pair must be adjacent in
one direction to every other vertex. This rules out equality.
-/

namespace OMA.R_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs_R2_H2_R2_H1_R1_H1_R1

open OMA.S_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs
open Finset

private theorem order_bound {V : Type} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (k : ℕ)
    (hloop : ∀ v, ¬ G.Adj v v)
    (hout : ∀ v, (univ.filter (G.Adj v)).card = k)
    (hin : ∀ v, (univ.filter (fun u => G.Adj u v)).card = k)
    (horder : 2 < Fintype.card V)
    (hone : ({e : Sym2 V | ∃ u v, e = s(u, v) ∧ G.Adj u v ∧ G.Adj v u} : Set (Sym2 V)).ncard = 1) :
    2 * k + 2 ≤ Fintype.card V := by
  classical
  let D : Set (Sym2 V) := {e | ∃ u v, e = s(u, v) ∧ G.Adj u v ∧ G.Adj v u}
  obtain ⟨e, he⟩ := Set.ncard_eq_one.mp (show D.ncard = 1 from hone)
  have hm : e ∈ D := by rw [he]; exact Set.mem_singleton e
  obtain ⟨a, b, hab, hab', hba'⟩ := hm
  have ends {x y : V} (hxy : G.Adj x y) (hyx : G.Adj y x) : x = a ∨ x = b := by
    have hh : s(x, y) ∈ D := ⟨x, y, rfl, hxy, hyx⟩
    rw [he, Set.mem_singleton_iff, hab] at hh
    exact Sym2.mem_iff.mp (hh ▸ Sym2.mem_iff.mpr (Or.inl rfl))
  let O (v : V) := univ.filter (G.Adj v)
  let I (v : V) := univ.filter fun u => G.Adj u v
  let covered (v : V) := insert v (O v ∪ I v)
  have hsize (v : V) :
      (covered v).card + (O v ∩ I v).card = 2 * k + 1 := by
    have hne : v ∉ O v ∪ I v := by simpa [O, I] using hloop v
    have hO : (O v).card = k := hout v
    have hI : (I v).card = k := hin v
    have hsum := card_union_add_card_inter (O v) (I v)
    rw [hO, hI] at hsum
    change (insert v (O v ∪ I v)).card + (O v ∩ I v).card = _
    rw [card_insert_of_notMem hne]
    omega
  have hfull (x : V) (hxa : x ≠ a) (hxb : x ≠ b) : (covered x).card = 2 * k + 1 := by
    have hzero : O x ∩ I x = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      obtain ⟨hyO, hyI⟩ := mem_inter.mp hy
      exact (ends (mem_filter.mp hyO).2 (mem_filter.mp hyI).2).elim hxa hxb
    simpa [hzero] using hsize x
  have hcard2 : ({a, b} : Finset V).card < (univ : Finset V).card := by
    have hle : ({a, b} : Finset V).card ≤ 2 := by
      by_cases h : a = b
      · simp [h]
      · rw [card_insert_of_notMem (by simpa using h), card_singleton]
    rw [card_univ]
    omega
  obtain ⟨w, _, hw⟩ := exists_mem_notMem_of_card_lt_card hcard2
  have hw' : w ≠ a ∧ w ≠ b := by simpa using hw
  have hmin := card_le_card (subset_univ (covered w))
  rw [hfull w hw'.1 hw'.2, card_univ] at hmin
  by_cases hEq : Fintype.card V = 2 * k + 1
  · have hapos : 0 < (O a ∩ I a).card :=
      card_pos.mpr ⟨b, mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hab'⟩,
        mem_filter.mpr ⟨mem_univ _, hba'⟩⟩⟩
    have hs := hsize a
    have hmiss : (covered a).card < (univ : Finset V).card := by rw [card_univ, hEq]; omega
    obtain ⟨x, _, hx⟩ := exists_mem_notMem_of_card_lt_card hmiss
    have hxa : x ≠ a := fun hx' => hx (mem_insert.mpr (Or.inl hx'))
    have hax : ¬ G.Adj a x := fun h =>
      hx (mem_insert.mpr (Or.inr (mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_univ _, h⟩)))))
    have hxa' : ¬ G.Adj x a := fun h =>
      hx (mem_insert.mpr (Or.inr (mem_union.mpr (Or.inr (mem_filter.mpr ⟨mem_univ _, h⟩)))))
    have hxb : x ≠ b := fun he => hax (he.symm ▸ hab')
    have hxfull : covered x = univ := eq_univ_of_card (covered x) ((hfull x hxa hxb).trans hEq.symm)
    have hna : a ∉ covered x := by simp [covered, O, I, Ne.symm hxa, hax, hxa']
    exact False.elim (hna (hxfull.symm ▸ mem_univ a))
  · omega

/-- Cubic digraphs with one reciprocal pair. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : Digraph V)
    [DecidableRel G.Adj],
    (∀ v, ¬ G.Adj v v) →
    (∀ v, (univ.filter (fun w => G.Adj v w)).card = 3) →
    (∀ v, (univ.filter (fun w => G.Adj w v)).card = 3) → 8 ≤ Fintype.card V →
    ({e : Sym2 V | ∃ u v, e = s(u, v) ∧ G.Adj u v ∧ G.Adj v u} : Set (Sym2 V)).ncard = 1 →
    ∃ (len : Fin 6 → ℕ) (cyc : ∀ j, Fin (len j) → V),
      (∀ j, IsDirectedCycle G (cyc j)) ∧
      ∀ i j, i ≠ j → Disjoint (arcSet (cyc i)) (arcSet (cyc j))

/-- Degree at least four with one reciprocal pair. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : Digraph V)
    [DecidableRel G.Adj] (k : ℕ), 4 ≤ k →
    (∀ v, ¬ G.Adj v v) →
    (∀ v, (univ.filter (fun w => G.Adj v w)).card = k) →
    (∀ v, (univ.filter (fun w => G.Adj w v)).card = k) → 2 * k + 2 ≤ Fintype.card V →
    ({e : Sym2 V | ∃ u v, e = s(u, v) ∧ G.Adj u v ∧ G.Adj v u} : Set (Sym2 V)).ncard = 1 →
    ∃ (len : Fin ((k + 1).choose 2) → ℕ) (cyc : ∀ j, Fin (len j) → V),
      (∀ j, IsDirectedCycle G (cyc j)) ∧
      ∀ i j, i ≠ j → Disjoint (arcSet (cyc i)) (arcSet (cyc j))

theorem main : H1 → H2 → OMA.R_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs_R2_H2_R2_H1_R1.H1 := by
  intro cubic large V _ _ _ G _ k hk hloop hout hin hcard hone
  have hmin := order_bound G k hloop hout hin (by omega) hone
  rcases eq_or_lt_of_le hk with rfl | hk'
  · exact cubic V G hloop hout hin hmin hone
  · exact large V G k (by omega) hloop hout hin hmin hone

end OMA.R_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs_R2_H2_R2_H1_R1_H1_R1
