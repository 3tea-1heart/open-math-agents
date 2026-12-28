import OMAReductions.R_Erdos743_erdos_743_variants_bounded_degree_R2_H1_R2
import Mathlib

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/374125
/- Pair odd vertices and join each pair through a distinct common neighbor. -/

-- Credit: @bigdegenenergy

namespace OMA.R_Erdos743_erdos_743_variants_bounded_degree_R2_H1_R2

open Finset SimpleGraph
open scoped Classical

private lemma edge_degree {n : ℕ} {x y : Fin n} (hxy : x ≠ y) (v : Fin n) :
    (edge x y).degree v = (if v = x ∨ v = y then 1 else 0) := by
  have hs : (edge x y).neighborFinset v =
      if v = x then {y} else if v = y then {x} else ∅ := by
    ext w
    rw [mem_neighborFinset, edge_adj]
    split_ifs <;> simp only [mem_singleton, notMem_empty] <;> grind
  rw [← card_neighborFinset_eq_degree, hs]
  by_cases hx : v = x <;> by_cases hy : v = y <;> simp [hx, hy, hxy, hxy.symm]

-- Only track how often vertices are used. The handshaking identity
-- recovers the edge budget from these degrees at the end.
private lemma seed_for {n : ℕ} (hn : 40 ≤ n) (G : SimpleGraph (Fin n))
    (hmin : ∀ v : Fin n, 9 * n ≤ 10 * G.degree v) (A : Finset (Fin n)) (hA : Even A.card) :
    ∃ (B : SimpleGraph (Fin n)) (C : Finset (Fin n)), B ≤ G ∧
      2 * C.card = A.card ∧
      ∀ v : Fin n, B.degree v = (if v ∈ A then 1 else 0) + (if v ∈ C then 2 else 0) := by
  classical
  induction A using Finset.case_strong_induction_on with
  | h₀ =>
    exact ⟨⊥, ∅, bot_le, by simp, by simp⟩
  | h₁ x A hx ih =>
    rw [card_insert_of_notMem hx, Nat.even_iff] at hA
    obtain ⟨y, hy⟩ := card_pos.mp (show 0 < A.card by omega)
    have hxy : x ≠ y := fun h => hx (h ▸ hy)
    let D := A.erase y
    have hDA : D ⊆ A := erase_subset _ _
    have hDy : y ∉ D := notMem_erase _ _
    have hDx : x ∉ D := fun h => hx (hDA h)
    have hcard : D.card = A.card - 1 := card_erase_of_mem hy
    have hEven : Even D.card := Nat.even_iff.mpr (by omega)
    obtain ⟨B, C, hBG, hCc, hdeg⟩ := ih D hDA hEven
    have hC : 2 * C.card ≤ n := by
      have h := card_le_univ D
      simpa [← hCc] using h
    let bad := C ∪ (B.neighborFinset x ∪ B.neighborFinset y)
    -- Neither endpoint has been paired yet, so each can have been
    -- used only as an intermediate vertex, with at most two neighbours.
    have cap (v : Fin n) (hv : v ∉ D) : (B.neighborFinset v).card ≤ 2 := by
      rw [card_neighborFinset_eq_degree, hdeg, if_neg hv]
      split <;> decide
    have hbad : bad.card ≤ C.card + (2 + 2) :=
      (card_union_le _ _).trans (Nat.add_le_add le_rfl
        ((card_union_le _ _).trans (Nat.add_le_add (cap x hDx) (cap y hDy))))
    have hroom : bad.card + ∑ u ∈ ({x, y} : Finset (Fin n)), (n - G.degree u) < n := by
      rw [sum_pair hxy]
      have h₁ := hmin x
      have h₂ := hmin y
      omega
    obtain ⟨w, hwb, hw⟩ := fresh_vertex G {x, y} bad hroom
    simp only [bad, mem_union, mem_neighborFinset, not_or] at hwb
    obtain ⟨hwC, hxB, hyB⟩ := hwb
    have hwx := hw x (by simp)
    have hwy := hw y (by simp)
    have hxw := hwx.ne
    have hyw := hwy.ne
    have dx : Disjoint B (edge x w) := (disjoint_edge (G := B)).mpr hxB
    have dy : Disjoint (B ⊔ edge x w) (edge y w) := by
      apply (disjoint_edge (G := B ⊔ edge x w)).mpr
      rintro (h | h)
      · exact hyB h
      · simp [edge_adj, hxy.symm, hyw] at h
    have hex : edge x w ≤ G := (edge_le_iff (G := G)).mpr (Or.inr hwx)
    have hey : edge y w ≤ G := (edge_le_iff (G := G)).mpr (Or.inr hwy)
    refine ⟨B ⊔ edge x w ⊔ edge y w, insert w C, sup_le (sup_le hBG hex) hey, ?_, ?_⟩
    · rw [card_insert_of_notMem hwC, card_insert_of_notMem hx]
      omega
    · intro v
      rw [degree_union dy, degree_union dx, hdeg, edge_degree hxw, edge_degree hyw]
      simp only [D, mem_erase, mem_insert]
      grind only

end OMA.R_Erdos743_erdos_743_variants_bounded_degree_R2_H1_R2

open Finset SimpleGraph OMA.R_Erdos743_erdos_743_variants_bounded_degree_R2_H1_R2
open scoped Classical

theorem OMA.solution : OMA.R_Erdos743_erdos_743_variants_bounded_degree_R2_H1_R2.H2 := by
  classical
  intro n hn G hmin
  let A := univ.filter fun v : Fin n => Odd (Gᶜ.degree v)
  have hA : Even A.card := Gᶜ.even_card_odd_degree_vertices
  obtain ⟨B, C, hBG, hCc, hdeg⟩ := seed_for hn G hmin A hA
  refine ⟨B, hBG, ?_, ?_, ?_⟩
  · have total (S : Finset (Fin n)) (k : ℕ) :
        (∑ v, if v ∈ S then k else 0) = S.card * k := by
      have hs : univ.filter (fun v => v ∈ S) = S := by ext; simp
      rw [← sum_filter, hs, sum_const, smul_eq_mul]
    have e := B.sum_degrees_eq_twice_card_edges
    simp only [hdeg, sum_add_distrib, total, mul_one] at e
    have hle : A.card ≤ n := by simpa using card_le_univ A
    omega
  · intro v
    rw [hdeg]
    split <;> split <;> decide
  · intro v
    rw [degree_compl_difference hBG, hdeg, Nat.even_iff]
    simp only [A, mem_filter, mem_univ, true_and, Nat.odd_iff]
    split <;> split <;> omega
