import OMAReductions.R_opg_caccetta_haggkvist_conjecture_R2_H2_R1_H2_R1_H2_R1

/-!
# A directed triangle in the short dense range

Source: https://www.openproblemgarden.org/op/caccetta_haggkvist_conjecture
Source: https://dwest.web.illinois.edu/openp/cacchagg.html
Credit: L. Caccetta and R. Häggkvist for the problem, C. T. Hoàng and
B. Reed for the known degree-four case.

Choose a vertex v of indegree at least r. If there is no triangle, the
predecessors of v and the successors of each successor y of v are
disjoint. Since n ≤ 2r+2, there is room outside their union only for
v and y. In particular, y must send an arc to every other successor of v.
Two distinct successors would then form a digon.
-/

namespace DenseTriangle

open Finset OMA.S_opg_caccetta_haggkvist_conjecture

theorem force_arc {V : Type} [Fintype V] {G : Digraph V} [DecidableRel G.Adj]
    {r : ℕ} (size : Fintype.card V ≤ 2 * r + 2)
    (ori : ∀ u w, G.Adj u w → ¬ G.Adj w u)
    (free : ¬ ∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a)
    {v y z : V} (hin : r ≤ (univ.filter (fun w => G.Adj w v)).card)
    (hout : outdegree G y = r) (hy : G.Adj v y) (hz : G.Adj v z) (hne : y ≠ z) :
    G.Adj y z := by
  classical
  by_contra miss
  let P := univ.filter (fun w => G.Adj w v)
  let Q := univ.filter (fun w => G.Adj y w)
  have d : Disjoint P Q := by
    refine disjoint_left.mpr ?_
    intro t ht hu
    exact free ⟨v, y, t, hy, (mem_filter.mp hu).2, (mem_filter.mp ht).2⟩
  have loop (t : V) : ¬ G.Adj t t := fun h => ori t t h h
  have h1 : z ∉ P ∪ Q := by simp [P, Q, ori v z hz, miss]
  have h2 : y ∉ insert z (P ∪ Q) := by simp [P, Q, hne, ori v y hy, loop]
  have h3 : v ∉ insert y (insert z (P ∪ Q)) := by
    have nvy : v ≠ y := fun h => loop y (h ▸ hy)
    have nvz : v ≠ z := fun h => loop z (h ▸ hz)
    simp [P, Q, nvy, nvz, loop, ori v y hy]
  have upper := (insert v (insert y (insert z (P ∪ Q)))).card_le_univ
  rw [card_insert_of_notMem h3, card_insert_of_notMem h2, card_insert_of_notMem h1,
    card_union_of_disjoint d] at upper
  change r ≤ P.card at hin
  change Q.card = r at hout
  omega

theorem cycle_three {V : Type} {G : Digraph V} (ori : ∀ u w, G.Adj u w → ¬ G.Adj w u)
    {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) :
    HasDirectedCycleOfLength G 3 := by
  have ne {x y : V} (h : G.Adj x y) : x ≠ y := fun e => ori x y h (e ▸ h)
  let f : Fin 3 → V := ![a,b,c]
  refine ⟨by decide, f, ?_, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;>
      simp [f, ne hab, ne hbc, ne hca, (ne hab).symm, (ne hbc).symm, (ne hca).symm] at h ⊢
  · intro i
    fin_cases i
    · exact hab
    · exact hbc
    · exact hca

end DenseTriangle

open Finset OMA.S_opg_caccetta_haggkvist_conjecture

theorem OMA.solution : OMA.R_opg_caccetta_haggkvist_conjecture_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro V _ _ G _ r hn hr ori _ deg _ _ total hceil
  obtain ⟨v, hv⟩ : ∃ v, r ≤ (univ.filter (fun w => G.Adj w v)).card := by
    by_contra h
    have hlt (v : V) (_ : v ∈ univ) :
        (univ.filter (fun w => G.Adj w v)).card < r := lt_of_not_ge (fun e => h ⟨v, e⟩)
    have hsum := Finset.sum_lt_sum_of_nonempty univ_nonempty hlt
    rw [total] at hsum
    simp [mul_comm] at hsum
  have hlarge : 1 < (univ.filter (fun w => G.Adj v w)).card :=
    show 1 < outdegree G v by rw [deg]; omega
  obtain ⟨y, z, hy, hz, hne⟩ := Finset.one_lt_card_iff.mp hlarge
  have hyv := (mem_filter.mp hy).2
  have hzv := (mem_filter.mp hz).2
  have tri : ∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a := by
    by_contra free
    have small : Fintype.card V ≤ 2 * r + 2 := by omega
    exact ori y z (DenseTriangle.force_arc small ori free hv (deg y) hyv hzv hne)
      (DenseTriangle.force_arc small ori free hv (deg z) hzv hyv hne.symm)
  obtain ⟨a, b, c, hab, hbc, hca⟩ := tri
  exact ⟨3, hceil, DenseTriangle.cycle_three ori hab hbc hca⟩
