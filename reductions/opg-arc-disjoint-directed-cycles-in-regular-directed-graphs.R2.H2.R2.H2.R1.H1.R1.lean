import OMAReductions.R_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs_R2_H2_R2_H2_R1
import Mathlib

-- Credit: @aasper03

/-!
In an oriented regular digraph of degree three there are at least seven vertices.
At equality the graph is a tournament. Label one vertex 0, its three out-neighbors
1 through 3, and its three in-neighbors 4 through 6. The orientations of the other
15 pairs give a mask. The checked table covers every mask with out-degree three
at each vertex and verifies six disjoint directed cycles for each covered mask.
The remaining cases have eight vertices or at least nine vertices.
-/

open Finset

namespace OMA.R_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs_R2_H2_R2_H2_R1_H1_R1
open OMA.S_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs

private theorem normalForm (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (G : Digraph V) [DecidableRel G.Adj]
    (hloop : ∀ v, ¬ G.Adj v v)
    (hout : ∀ v, (univ.filter (G.Adj v)).card = 3)
    (hin : ∀ v, (univ.filter (fun u => G.Adj u v)).card = 3)
    (hcard : Fintype.card V = 7)
    (hori : ∀ u v, G.Adj u v → ¬ G.Adj v u) :
    ∃ e : Fin 7 ≃ V,
      (∀ u v, u ≠ v → G.Adj (e u) (e v) ∨ G.Adj (e v) (e u)) ∧
      (∀ i : Fin 7, i ≠ 0 → (G.Adj (e 0) (e i) ↔ i.val ≤ 3)) := by
  classical
  have hcover (v : V) : insert v ((univ.filter (G.Adj v)) ∪
      (univ.filter (fun u => G.Adj u v))) = univ := by
    apply eq_univ_of_card
    have hd : Disjoint (univ.filter (G.Adj v)) (univ.filter fun u => G.Adj u v) := by
      rw [Finset.disjoint_left]
      exact fun x hx hy => hori v x (mem_filter.mp hx).2 (mem_filter.mp hy).2
    rw [card_insert_of_notMem (by simpa using hloop v), card_union_of_disjoint hd,
      hout, hin, hcard]
  let root : V := Classical.choice (inferInstance : Nonempty V)
  let Out := univ.filter (G.Adj root)
  let In := univ.filter (fun u => G.Adj u root)
  let outOrder : Fin 3 ≃ Out := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hout root)).symm
  let inOrder : Fin 3 ≃ In := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hin root)).symm
  let label (i : Fin 7) : V :=
    if i = 0 then root else
    if hi : i.val ≤ 3 then (outOrder ⟨i.val - 1, by omega⟩).val
    else (inOrder ⟨i.val - 4, by omega⟩).val
  have labelZero : label 0 = root := by simp [label]
  have outAdj {i : Fin 7} (hi0 : i ≠ 0) (hi3 : i.val ≤ 3) : G.Adj root (label i) := by
    simpa only [label, if_neg hi0, dif_pos hi3] using
      (mem_filter.mp (outOrder ⟨i.val - 1, by omega⟩).property).2
  have inAdj {i : Fin 7} (hi3 : ¬i.val ≤ 3) : G.Adj (label i) root := by
    have hi0 : i ≠ 0 := by
      intro heq
      subst i
      exact hi3 (by decide)
    simpa only [label, if_neg hi0, dif_neg hi3] using
      (mem_filter.mp (inOrder ⟨i.val - 4, by omega⟩).property).2
  have surj : Function.Surjective label := by
    intro v
    have hm : v ∈ insert root (Out ∪ In) := by
      change v ∈ insert root ((univ.filter (G.Adj root)) ∪ (univ.filter (fun u => G.Adj u root)))
      rw [hcover]
      exact mem_univ _
    rcases mem_insert.mp hm with hv | hv
    · exact ⟨0, labelZero.trans hv.symm⟩
    rcases mem_union.mp hv with ho | hi
    · obtain ⟨j, hj⟩ := outOrder.surjective ⟨v, ho⟩
      let i : Fin 7 := ⟨j.val + 1, by omega⟩
      have h0 : i ≠ 0 := by intro he; have he' := congrArg Fin.val he; simp [i] at he'
      have h3 : i.val ≤ 3 := by change j.val + 1 ≤ 3; omega
      have hidx : (⟨i.val - 1, by omega⟩ : Fin 3) = j := by apply Fin.ext; simp [i]
      exact ⟨i, by simp only [label, if_neg h0, dif_pos h3, hidx, hj]⟩
    · obtain ⟨j, hj⟩ := inOrder.surjective ⟨v, hi⟩
      let i : Fin 7 := ⟨j.val + 4, by omega⟩
      have h0 : i ≠ 0 := by intro he; have he' := congrArg Fin.val he; simp [i] at he'
      have h3 : ¬i.val ≤ 3 := by change ¬j.val + 4 ≤ 3; omega
      have hidx : (⟨i.val - 4, by omega⟩ : Fin 3) = j := by apply Fin.ext; simp [i]
      exact ⟨i, by simp only [label, if_neg h0, dif_neg h3, hidx, hj]⟩
  have inj : Function.Injective label :=
    (Finite.injective_iff_surjective_of_equiv (Fintype.equivFinOfCardEq hcard).symm).mpr surj
  let e := Equiv.ofBijective label ⟨inj, surj⟩
  refine ⟨e, ?_, ?_⟩
  · intro u v huv
    have hmem : e v ∈ insert (e u) ((univ.filter (G.Adj (e u))) ∪
        (univ.filter (fun x => G.Adj x (e u)))) := by rw [hcover]; exact mem_univ _
    rcases mem_insert.mp hmem with he | he
    · exact False.elim (huv (e.injective he).symm)
    rcases mem_union.mp he with he | he
    · exact Or.inl (mem_filter.mp he).2
    · exact Or.inr (mem_filter.mp he).2
  · intro i hi
    change G.Adj (label 0) (label i) ↔ i.val ≤ 3
    rw [labelZero]
    exact ⟨fun h => by_contra fun hn => hori root _ h (inAdj hn), fun h => outAdj hi h⟩

private def adj (mask : Nat) (u v : Fin 7) : Bool :=
  if u = v then false else
  if u = 0 then decide (v.val ≤ 3) else
  if v = 0 then decide (3 < u.val) else
  if u.val < v.val then
    mask.testBit ((u.val - 1) * 6 - (u.val - 1) * u.val / 2 + (v.val - u.val - 1))
  else
    !(mask.testBit ((v.val - 1) * 6 - (v.val - 1) * v.val / 2 + (u.val - v.val - 1)))

private abbrev Pack := (len : Fin 6 → ℕ) × (∀ j, Fin (len j) → Fin 7)

private def Valid (mask : Nat) (p : Pack) :=
  (∀ j, 2 ≤ p.1 j) ∧
  (∀ j, ∀ a b : Fin (p.1 j), p.2 j a = p.2 j b → a = b) ∧
  (∀ j, ∀ a : Fin (p.1 j), adj mask (p.2 j a) (p.2 j (finRotate _ a)) = true) ∧
  ∀ i j, i ≠ j → ∀ a : Fin (p.1 i), ∀ b : Fin (p.1 j),
    (p.2 i a, p.2 i (finRotate _ a)) ≠ (p.2 j b, p.2 j (finRotate _ b))

private def len0 : Fin 6 → ℕ := ![3, 3, 3, 4, 4, 4]

private def cyc0 (i : Fin 6) (t : Fin (len0 i)) : Fin 7 :=
  let data : Fin 6 → Fin 4 → Fin 7 := ![![0, 1, 4, 0], ![0, 2, 5, 0], ![0, 3, 6, 0], ![1, 5, 3, 2], ![1, 6, 4, 3], ![2, 6, 5, 4]]
  data i (Fin.ofNat 4 t.val)

private def len1 : Fin 6 → ℕ := ![3, 3, 3, 3, 3, 3]

private def cyc1 (i : Fin 6) (t : Fin (len1 i)) : Fin 7 :=
  let data : Fin 6 → Fin 4 → Fin 7 := ![![0, 1, 5, 0], ![0, 2, 6, 0], ![0, 3, 4, 0], ![1, 3, 2, 0], ![1, 6, 4, 0], ![2, 5, 4, 0]]
  data i (Fin.ofNat 4 t.val)

private def len2 : Fin 6 → ℕ := ![3, 3, 3, 4, 4, 4]

private def cyc2 (i : Fin 6) (t : Fin (len2 i)) : Fin 7 :=
  let data : Fin 6 → Fin 4 → Fin 7 := ![![0, 1, 5, 0], ![0, 2, 4, 0], ![1, 2, 3, 0], ![0, 3, 4, 6], ![1, 6, 5, 4], ![2, 6, 3, 5]]
  data i (Fin.ofNat 4 t.val)

private def certificates : List (Nat × Pack) := [
  (2460, ⟨len0, fun k t => (![0, 1, 2, 3, 4, 5, 6] : Fin 7 → Fin 7) (cyc0 k t)⟩),
  (2521, ⟨len0, fun k t => (![0, 2, 1, 3, 4, 5, 6] : Fin 7 → Fin 7) (cyc0 k t)⟩),
  (2970, ⟨len1, fun k t => (![0, 1, 2, 3, 4, 5, 6] : Fin 7 → Fin 7) (cyc1 k t)⟩),
  (3001, ⟨len1, fun k t => (![0, 2, 1, 3, 4, 5, 6] : Fin 7 → Fin 7) (cyc1 k t)⟩),
  (3388, ⟨len0, fun k t => (![0, 1, 3, 2, 4, 5, 6] : Fin 7 → Fin 7) (cyc0 k t)⟩),
  (3418, ⟨len1, fun k t => (![0, 3, 1, 2, 4, 5, 6] : Fin 7 → Fin 7) (cyc1 k t)⟩),
  (3449, ⟨len1, fun k t => (![0, 1, 3, 2, 4, 5, 6] : Fin 7 → Fin 7) (cyc1 k t)⟩),
  (3478, ⟨len1, fun k t => (![0, 2, 3, 1, 4, 5, 6] : Fin 7 → Fin 7) (cyc1 k t)⟩),
  (3509, ⟨len1, fun k t => (![0, 3, 2, 1, 4, 5, 6] : Fin 7 → Fin 7) (cyc1 k t)⟩),
  (3539, ⟨len0, fun k t => (![0, 2, 3, 1, 4, 5, 6] : Fin 7 → Fin 7) (cyc0 k t)⟩),
  (3898, ⟨len0, fun k t => (![0, 3, 1, 2, 4, 5, 6] : Fin 7 → Fin 7) (cyc0 k t)⟩),
  (4019, ⟨len0, fun k t => (![0, 3, 2, 1, 4, 5, 6] : Fin 7 → Fin 7) (cyc0 k t)⟩),
  (6492, ⟨len0, fun k t => (![0, 1, 2, 3, 5, 4, 6] : Fin 7 → Fin 7) (cyc0 k t)⟩),
  (6613, ⟨len0, fun k t => (![0, 2, 1, 3, 5, 4, 6] : Fin 7 → Fin 7) (cyc0 k t)⟩),
  (6972, ⟨len0, fun k t => (![0, 1, 3, 2, 5, 4, 6] : Fin 7 → Fin 7) (cyc0 k t)⟩),
  (7002, ⟨len1, fun k t => (![0, 2, 3, 1, 5, 4, 6] : Fin 7 → Fin 7) (cyc1 k t)⟩),
  (7033, ⟨len1, fun k t => (![0, 3, 2, 1, 5, 4, 6] : Fin 7 → Fin 7) (cyc1 k t)⟩),
  (7062, ⟨len1, fun k t => (![0, 3, 1, 2, 5, 4, 6] : Fin 7 → Fin 7) (cyc1 k t)⟩),
  (7093, ⟨len1, fun k t => (![0, 1, 3, 2, 5, 4, 6] : Fin 7 → Fin 7) (cyc1 k t)⟩),
  (7123, ⟨len0, fun k t => (![0, 2, 3, 1, 5, 4, 6] : Fin 7 → Fin 7) (cyc0 k t)⟩),
  (7510, ⟨len1, fun k t => (![0, 1, 2, 3, 5, 4, 6] : Fin 7 → Fin 7) (cyc1 k t)⟩),
  (7541, ⟨len1, fun k t => (![0, 2, 1, 3, 5, 4, 6] : Fin 7 → Fin 7) (cyc1 k t)⟩),
  (7990, ⟨len0, fun k t => (![0, 3, 1, 2, 5, 4, 6] : Fin 7 → Fin 7) (cyc0 k t)⟩),
  (8051, ⟨len0, fun k t => (![0, 3, 2, 1, 5, 4, 6] : Fin 7 → Fin 7) (cyc0 k t)⟩),
  (9116, ⟨len1, fun k t => (![1, 5, 6, 4, 2, 3, 0] : Fin 7 → Fin 7) (cyc1 k t)⟩),
  (9177, ⟨len1, fun k t => (![2, 5, 6, 4, 1, 3, 0] : Fin 7 → Fin 7) (cyc1 k t)⟩),
  (9564, ⟨len1, fun k t => (![1, 6, 4, 5, 2, 3, 0] : Fin 7 → Fin 7) (cyc1 k t)⟩),
  (9685, ⟨len1, fun k t => (![2, 6, 4, 5, 1, 3, 0] : Fin 7 → Fin 7) (cyc1 k t)⟩),
  (10044, ⟨len1, fun k t => (![1, 4, 5, 6, 3, 2, 0] : Fin 7 → Fin 7) (cyc1 k t)⟩),
  (10074, ⟨len1, fun k t => (![4, 6, 1, 0, 2, 5, 3] : Fin 7 → Fin 7) (cyc1 k t)⟩),
  (10105, ⟨len2, fun k t => (![0, 1, 2, 3, 4, 5, 6] : Fin 7 → Fin 7) (cyc2 k t)⟩),
  (10134, ⟨len2, fun k t => (![0, 1, 3, 2, 5, 6, 4] : Fin 7 → Fin 7) (cyc2 k t)⟩),
  (10165, ⟨len1, fun k t => (![4, 6, 2, 0, 1, 5, 3] : Fin 7 → Fin 7) (cyc1 k t)⟩),
  (10195, ⟨len1, fun k t => (![1, 2, 3, 6, 0, 4, 5] : Fin 7 → Fin 7) (cyc1 k t)⟩),
  (10460, ⟨len1, fun k t => (![1, 4, 5, 6, 2, 3, 0] : Fin 7 → Fin 7) (cyc1 k t)⟩),
  (10701, ⟨len1, fun k t => (![2, 4, 5, 6, 1, 3, 0] : Fin 7 → Fin 7) (cyc1 k t)⟩),
  (10940, ⟨len1, fun k t => (![1, 6, 4, 5, 3, 2, 0] : Fin 7 → Fin 7) (cyc1 k t)⟩),
  (10970, ⟨len2, fun k t => (![0, 1, 3, 2, 4, 5, 6] : Fin 7 → Fin 7) (cyc2 k t)⟩),
  (11001, ⟨len1, fun k t => (![4, 6, 1, 0, 3, 5, 2] : Fin 7 → Fin 7) (cyc1 k t)⟩),
  (11150, ⟨len1, fun k t => (![4, 6, 2, 0, 3, 5, 1] : Fin 7 → Fin 7) (cyc1 k t)⟩),
  (11181, ⟨len2, fun k t => (![0, 1, 2, 3, 6, 4, 5] : Fin 7 → Fin 7) (cyc2 k t)⟩),
  (11211, ⟨len1, fun k t => (![1, 2, 3, 5, 0, 6, 4] : Fin 7 → Fin 7) (cyc1 k t)⟩),
  (11388, ⟨len1, fun k t => (![1, 5, 6, 4, 3, 2, 0] : Fin 7 → Fin 7) (cyc1 k t)⟩),
  (11478, ⟨len1, fun k t => (![4, 6, 3, 0, 1, 5, 2] : Fin 7 → Fin 7) (cyc1 k t)⟩),
  (11509, ⟨len2, fun k t => (![0, 1, 2, 3, 5, 6, 4] : Fin 7 → Fin 7) (cyc2 k t)⟩),
  (11598, ⟨len2, fun k t => (![0, 1, 3, 2, 6, 4, 5] : Fin 7 → Fin 7) (cyc2 k t)⟩),
  (11629, ⟨len1, fun k t => (![4, 6, 3, 0, 2, 5, 1] : Fin 7 → Fin 7) (cyc1 k t)⟩),
  (11719, ⟨len1, fun k t => (![1, 2, 3, 4, 0, 5, 6] : Fin 7 → Fin 7) (cyc1 k t)⟩),
  (11898, ⟨len1, fun k t => (![2, 3, 1, 4, 0, 5, 6] : Fin 7 → Fin 7) (cyc1 k t)⟩),
  (11958, ⟨len1, fun k t => (![2, 3, 1, 5, 0, 6, 4] : Fin 7 → Fin 7) (cyc1 k t)⟩),
  (12019, ⟨len1, fun k t => (![1, 3, 2, 6, 0, 4, 5] : Fin 7 → Fin 7) (cyc1 k t)⟩),
  (12078, ⟨len1, fun k t => (![2, 3, 1, 6, 0, 4, 5] : Fin 7 → Fin 7) (cyc1 k t)⟩),
  (12139, ⟨len1, fun k t => (![1, 3, 2, 5, 0, 6, 4] : Fin 7 → Fin 7) (cyc1 k t)⟩),
  (12199, ⟨len1, fun k t => (![1, 3, 2, 4, 0, 5, 6] : Fin 7 → Fin 7) (cyc1 k t)⟩),
  (13148, ⟨len0, fun k t => (![0, 1, 2, 3, 5, 6, 4] : Fin 7 → Fin 7) (cyc0 k t)⟩),
  (13269, ⟨len0, fun k t => (![0, 2, 1, 3, 5, 6, 4] : Fin 7 → Fin 7) (cyc0 k t)⟩),
  (14166, ⟨len1, fun k t => (![0, 1, 2, 3, 5, 6, 4] : Fin 7 → Fin 7) (cyc1 k t)⟩),
  (14197, ⟨len1, fun k t => (![0, 2, 1, 3, 5, 6, 4] : Fin 7 → Fin 7) (cyc1 k t)⟩),
  (14972, ⟨len0, fun k t => (![0, 1, 3, 2, 5, 6, 4] : Fin 7 → Fin 7) (cyc0 k t)⟩),
  (15062, ⟨len1, fun k t => (![0, 3, 1, 2, 5, 6, 4] : Fin 7 → Fin 7) (cyc1 k t)⟩),
  (15093, ⟨len1, fun k t => (![0, 1, 3, 2, 5, 6, 4] : Fin 7 → Fin 7) (cyc1 k t)⟩),
  (15182, ⟨len1, fun k t => (![0, 2, 3, 1, 5, 6, 4] : Fin 7 → Fin 7) (cyc1 k t)⟩),
  (15213, ⟨len1, fun k t => (![0, 3, 2, 1, 5, 6, 4] : Fin 7 → Fin 7) (cyc1 k t)⟩),
  (15303, ⟨len0, fun k t => (![0, 2, 3, 1, 5, 6, 4] : Fin 7 → Fin 7) (cyc0 k t)⟩),
  (15990, ⟨len0, fun k t => (![0, 3, 1, 2, 5, 6, 4] : Fin 7 → Fin 7) (cyc0 k t)⟩),
  (16231, ⟨len0, fun k t => (![0, 3, 2, 1, 5, 6, 4] : Fin 7 → Fin 7) (cyc0 k t)⟩),
  (17820, ⟨len0, fun k t => (![0, 1, 2, 3, 4, 6, 5] : Fin 7 → Fin 7) (cyc0 k t)⟩),
  (17881, ⟨len0, fun k t => (![0, 2, 1, 3, 4, 6, 5] : Fin 7 → Fin 7) (cyc0 k t)⟩),
  (18330, ⟨len1, fun k t => (![0, 1, 2, 3, 4, 6, 5] : Fin 7 → Fin 7) (cyc1 k t)⟩),
  (18361, ⟨len1, fun k t => (![0, 2, 1, 3, 4, 6, 5] : Fin 7 → Fin 7) (cyc1 k t)⟩),
  (19644, ⟨len0, fun k t => (![0, 1, 3, 2, 4, 6, 5] : Fin 7 → Fin 7) (cyc0 k t)⟩),
  (19674, ⟨len1, fun k t => (![0, 3, 1, 2, 4, 6, 5] : Fin 7 → Fin 7) (cyc1 k t)⟩),
  (19705, ⟨len1, fun k t => (![0, 1, 3, 2, 4, 6, 5] : Fin 7 → Fin 7) (cyc1 k t)⟩),
  (19854, ⟨len1, fun k t => (![0, 2, 3, 1, 4, 6, 5] : Fin 7 → Fin 7) (cyc1 k t)⟩),
  (19885, ⟨len1, fun k t => (![0, 3, 2, 1, 4, 6, 5] : Fin 7 → Fin 7) (cyc1 k t)⟩),
  (19915, ⟨len0, fun k t => (![0, 2, 3, 1, 4, 6, 5] : Fin 7 → Fin 7) (cyc0 k t)⟩),
  (20154, ⟨len0, fun k t => (![0, 3, 1, 2, 4, 6, 5] : Fin 7 → Fin 7) (cyc0 k t)⟩),
  (20395, ⟨len0, fun k t => (![0, 3, 2, 1, 4, 6, 5] : Fin 7 → Fin 7) (cyc0 k t)⟩),
  (21404, ⟨len1, fun k t => (![1, 6, 5, 4, 2, 3, 0] : Fin 7 → Fin 7) (cyc1 k t)⟩),
  (21465, ⟨len1, fun k t => (![2, 6, 5, 4, 1, 3, 0] : Fin 7 → Fin 7) (cyc1 k t)⟩),
  (21852, ⟨len1, fun k t => (![1, 4, 6, 5, 2, 3, 0] : Fin 7 → Fin 7) (cyc1 k t)⟩),
  (21973, ⟨len1, fun k t => (![2, 4, 6, 5, 1, 3, 0] : Fin 7 → Fin 7) (cyc1 k t)⟩),
  (22332, ⟨len1, fun k t => (![1, 5, 4, 6, 3, 2, 0] : Fin 7 → Fin 7) (cyc1 k t)⟩),
  (22362, ⟨len2, fun k t => (![0, 1, 3, 2, 4, 6, 5] : Fin 7 → Fin 7) (cyc2 k t)⟩),
  (22393, ⟨len1, fun k t => (![4, 5, 1, 0, 3, 6, 2] : Fin 7 → Fin 7) (cyc1 k t)⟩),
  (22422, ⟨len1, fun k t => (![4, 5, 2, 0, 3, 6, 1] : Fin 7 → Fin 7) (cyc1 k t)⟩),
  (22453, ⟨len2, fun k t => (![0, 1, 2, 3, 5, 4, 6] : Fin 7 → Fin 7) (cyc2 k t)⟩),
  (22483, ⟨len1, fun k t => (![1, 2, 3, 6, 0, 5, 4] : Fin 7 → Fin 7) (cyc1 k t)⟩),
  (22748, ⟨len1, fun k t => (![1, 5, 4, 6, 2, 3, 0] : Fin 7 → Fin 7) (cyc1 k t)⟩),
  (22989, ⟨len1, fun k t => (![2, 5, 4, 6, 1, 3, 0] : Fin 7 → Fin 7) (cyc1 k t)⟩),
  (23228, ⟨len1, fun k t => (![1, 4, 6, 5, 3, 2, 0] : Fin 7 → Fin 7) (cyc1 k t)⟩),
  (23258, ⟨len1, fun k t => (![4, 5, 1, 0, 2, 6, 3] : Fin 7 → Fin 7) (cyc1 k t)⟩),
  (23289, ⟨len2, fun k t => (![0, 1, 2, 3, 4, 6, 5] : Fin 7 → Fin 7) (cyc2 k t)⟩),
  (23438, ⟨len2, fun k t => (![0, 1, 3, 2, 6, 5, 4] : Fin 7 → Fin 7) (cyc2 k t)⟩),
  (23469, ⟨len1, fun k t => (![4, 5, 2, 0, 1, 6, 3] : Fin 7 → Fin 7) (cyc1 k t)⟩),
  (23499, ⟨len1, fun k t => (![1, 2, 3, 5, 0, 4, 6] : Fin 7 → Fin 7) (cyc1 k t)⟩),
  (23676, ⟨len1, fun k t => (![1, 6, 5, 4, 3, 2, 0] : Fin 7 → Fin 7) (cyc1 k t)⟩),
  (23766, ⟨len2, fun k t => (![0, 1, 3, 2, 5, 4, 6] : Fin 7 → Fin 7) (cyc2 k t)⟩),
  (23797, ⟨len1, fun k t => (![4, 5, 3, 0, 2, 6, 1] : Fin 7 → Fin 7) (cyc1 k t)⟩),
  (23886, ⟨len1, fun k t => (![4, 5, 3, 0, 1, 6, 2] : Fin 7 → Fin 7) (cyc1 k t)⟩),
  (23917, ⟨len2, fun k t => (![0, 1, 2, 3, 6, 5, 4] : Fin 7 → Fin 7) (cyc2 k t)⟩),
  (24007, ⟨len1, fun k t => (![1, 2, 3, 4, 0, 6, 5] : Fin 7 → Fin 7) (cyc1 k t)⟩),
  (24186, ⟨len1, fun k t => (![2, 3, 1, 4, 0, 6, 5] : Fin 7 → Fin 7) (cyc1 k t)⟩),
  (24246, ⟨len1, fun k t => (![2, 3, 1, 5, 0, 4, 6] : Fin 7 → Fin 7) (cyc1 k t)⟩),
  (24307, ⟨len1, fun k t => (![1, 3, 2, 6, 0, 5, 4] : Fin 7 → Fin 7) (cyc1 k t)⟩),
  (24366, ⟨len1, fun k t => (![2, 3, 1, 6, 0, 5, 4] : Fin 7 → Fin 7) (cyc1 k t)⟩),
  (24427, ⟨len1, fun k t => (![1, 3, 2, 5, 0, 4, 6] : Fin 7 → Fin 7) (cyc1 k t)⟩),
  (24487, ⟨len1, fun k t => (![1, 3, 2, 4, 0, 6, 5] : Fin 7 → Fin 7) (cyc1 k t)⟩),
  (25820, ⟨len0, fun k t => (![0, 1, 2, 3, 6, 4, 5] : Fin 7 → Fin 7) (cyc0 k t)⟩),
  (26061, ⟨len0, fun k t => (![0, 2, 1, 3, 6, 4, 5] : Fin 7 → Fin 7) (cyc0 k t)⟩),
  (26300, ⟨len0, fun k t => (![0, 1, 3, 2, 6, 4, 5] : Fin 7 → Fin 7) (cyc0 k t)⟩),
  (26330, ⟨len1, fun k t => (![0, 2, 3, 1, 6, 4, 5] : Fin 7 → Fin 7) (cyc1 k t)⟩),
  (26361, ⟨len1, fun k t => (![0, 3, 2, 1, 6, 4, 5] : Fin 7 → Fin 7) (cyc1 k t)⟩),
  (26510, ⟨len1, fun k t => (![0, 3, 1, 2, 6, 4, 5] : Fin 7 → Fin 7) (cyc1 k t)⟩),
  (26541, ⟨len1, fun k t => (![0, 1, 3, 2, 6, 4, 5] : Fin 7 → Fin 7) (cyc1 k t)⟩),
  (26571, ⟨len0, fun k t => (![0, 2, 3, 1, 6, 4, 5] : Fin 7 → Fin 7) (cyc0 k t)⟩),
  (27854, ⟨len1, fun k t => (![0, 1, 2, 3, 6, 4, 5] : Fin 7 → Fin 7) (cyc1 k t)⟩),
  (27885, ⟨len1, fun k t => (![0, 2, 1, 3, 6, 4, 5] : Fin 7 → Fin 7) (cyc1 k t)⟩),
  (28334, ⟨len0, fun k t => (![0, 3, 1, 2, 6, 4, 5] : Fin 7 → Fin 7) (cyc0 k t)⟩),
  (28395, ⟨len0, fun k t => (![0, 3, 2, 1, 6, 4, 5] : Fin 7 → Fin 7) (cyc0 k t)⟩),
  (29404, ⟨len0, fun k t => (![0, 1, 2, 3, 6, 5, 4] : Fin 7 → Fin 7) (cyc0 k t)⟩),
  (29645, ⟨len0, fun k t => (![0, 2, 1, 3, 6, 5, 4] : Fin 7 → Fin 7) (cyc0 k t)⟩),
  (30332, ⟨len0, fun k t => (![0, 1, 3, 2, 6, 5, 4] : Fin 7 → Fin 7) (cyc0 k t)⟩),
  (30422, ⟨len1, fun k t => (![0, 2, 3, 1, 6, 5, 4] : Fin 7 → Fin 7) (cyc1 k t)⟩),
  (30453, ⟨len1, fun k t => (![0, 3, 2, 1, 6, 5, 4] : Fin 7 → Fin 7) (cyc1 k t)⟩),
  (30542, ⟨len1, fun k t => (![0, 3, 1, 2, 6, 5, 4] : Fin 7 → Fin 7) (cyc1 k t)⟩),
  (30573, ⟨len1, fun k t => (![0, 1, 3, 2, 6, 5, 4] : Fin 7 → Fin 7) (cyc1 k t)⟩),
  (30663, ⟨len0, fun k t => (![0, 2, 3, 1, 6, 5, 4] : Fin 7 → Fin 7) (cyc0 k t)⟩),
  (31438, ⟨len1, fun k t => (![0, 1, 2, 3, 6, 5, 4] : Fin 7 → Fin 7) (cyc1 k t)⟩),
  (31469, ⟨len1, fun k t => (![0, 2, 1, 3, 6, 5, 4] : Fin 7 → Fin 7) (cyc1 k t)⟩),
  (32366, ⟨len0, fun k t => (![0, 3, 1, 2, 6, 5, 4] : Fin 7 → Fin 7) (cyc0 k t)⟩),
  (32487, ⟨len0, fun k t => (![0, 3, 2, 1, 6, 5, 4] : Fin 7 → Fin 7) (cyc0 k t)⟩)]

private def regularB (n : Nat) :=
  (List.finRange 7).all (fun u => ((List.finRange 7).filter (adj n u)).length == 3)

private def recorded (n : Nat) : Bool :=
  certificates.any (fun x => x.1 == n)

private def covers (lo size : Nat) : Bool :=
  (List.range size).all (fun n => !regularB (lo + n) || recorded (lo + n))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem coverChunks (i : Fin 256) : covers (i.val * 128) 128 = true := by
  fin_cases i <;> decide +kernel

private def edgeIndex (u v : Fin 7) : Nat :=
  (u.val - 1) * 6 - (u.val - 1) * u.val / 2 + (v.val - u.val - 1)

private def endpoints : Fin 15 → Fin 7 × Fin 7 :=
  ![(1,2), (1,3), (1,4), (1,5), (1,6), (2,3), (2,4), (2,5), (2,6),
    (3,4), (3,5), (3,6), (4,5), (4,6), (5,6)]

private lemma endpoint_index (u v : Fin 7) (hu : u ≠ 0) (huv : u < v) :
    ∃ hi : edgeIndex u v < 15, endpoints ⟨edgeIndex u v, hi⟩ = (u, v) := by
  fin_cases u <;> fin_cases v <;> first | contradiction | (exact ⟨by decide, rfl⟩)

private theorem fitsMask (V : Type) (G : Digraph V) [DecidableRel G.Adj] (e : Fin 7 ≃ V)
    (hloop : ∀ v, ¬ G.Adj v v)
    (hori : ∀ u v, G.Adj u v → ¬ G.Adj v u)
    (hpair : ∀ u v, u ≠ v → G.Adj (e u) (e v) ∨ G.Adj (e v) (e u))
    (hroot : ∀ i : Fin 7, i ≠ 0 → (G.Adj (e 0) (e i) ↔ i.val ≤ 3)) :
    ∃ n < 32768, ∀ u v : Fin 7, adj n u v = true ↔ G.Adj (e u) (e v) := by
  let bit (j : Fin 15) := decide (G.Adj (e (endpoints j).1) (e (endpoints j).2))
  let flags := (List.finRange 15).map bit
  have hlen : flags.length = 15 := by simp [flags]
  let n := (BitVec.ofBoolListLE flags).toNat
  have hn : n < 32768 := by simpa [hlen] using (BitVec.ofBoolListLE flags).isLt
  have hb (j : Fin 15) : n.testBit j.val = true ↔
      G.Adj (e (endpoints j).1) (e (endpoints j).2) := by
    change (BitVec.ofBoolListLE flags).getLsbD j.val = true ↔ _
    rw [BitVec.getLsbD_ofBoolListLE]
    have hj : j.val < flags.length := by rw [hlen]; exact j.isLt
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    simp [flags, bit]
  have hordered (u v : Fin 7) (hu : u ≠ 0) (huv : u < v) :
      n.testBit (edgeIndex u v) = true ↔ G.Adj (e u) (e v) := by
    obtain ⟨hi, hp⟩ := endpoint_index u v hu huv
    simpa only [hp] using hb ⟨edgeIndex u v, hi⟩
  have hreverse (u v : Fin 7) (huv : u ≠ v) :
      ¬G.Adj (e u) (e v) ↔ G.Adj (e v) (e u) :=
    ⟨fun h => (hpair u v huv).resolve_left h, fun h => hori _ _ h⟩
  refine ⟨n, hn, fun u v => ?_⟩
  by_cases heq : u = v
  · subst v
    simp [adj, hloop]
  by_cases hu : u = 0
  · subst u
    simpa [adj, heq] using (hroot v (Ne.symm heq)).symm
  by_cases hv : v = 0
  · subst v
    simp [adj, heq]
    rw [← hreverse 0 u (Ne.symm hu), hroot u hu]
    omega
  by_cases hvu : u < v
  · simpa [adj, heq, hu, hv, hvu, edgeIndex] using hordered u v hu hvu
  · simp only [adj, if_neg heq, if_neg hu, if_neg hv]
    have hvu' : ¬u.val < v.val := hvu
    rw [if_neg hvu']
    have huv' : v < u := lt_of_le_of_ne (not_lt.mp hvu) (Ne.symm heq)
    change (!n.testBit (edgeIndex v u)) = true ↔ _
    rw [Bool.not_eq_true', ← Bool.not_eq_true, hordered v u hv huv', hreverse v u (Ne.symm heq)]

private theorem regularMask (V : Type) [Fintype V] (G : Digraph V) [DecidableRel G.Adj]
    (e : Fin 7 ≃ V) (hout : ∀ v, (univ.filter (G.Adj v)).card = 3)
    (n : Nat) (h : ∀ u v : Fin 7, adj n u v = true ↔ G.Adj (e u) (e v)) :
    regularB n = true := by
  rw [regularB, List.all_eq_true]
  intro u _
  apply beq_iff_eq.mpr
  let L := (List.finRange 7).filter (adj n u)
  change L.length = 3
  have hnodup : L.Nodup := (List.nodup_finRange 7).filter _
  have heq : L.toFinset.map e.toEmbedding = univ.filter (G.Adj (e u)) := by
    ext v
    rcases e.surjective v with ⟨i, rfl⟩
    simp [L, h]
  rw [← List.toFinset_card_of_nodup hnodup, ← card_map e.toEmbedding, heq, hout]

private def ValidPair (x : Nat × Pack) : Prop := Valid x.1 x.2

private instance (x : Nat × Pack) : Decidable (ValidPair x) := by
  unfold ValidPair Valid
  infer_instance

private def validAt (i : Nat) : Bool :=
  match certificates[i]? with
  | some p => decide (ValidPair p)
  | none => true

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem validChunks (i : Fin 17) :
    ∀ j : Fin 8, validAt (i.val * 8 + j.val) = true := by
  fin_cases i <;> decide +kernel

private theorem certified (n : Nat) (hn : n < 32768) (hreg : regularB n = true) :
    ∃ p : Pack, Valid n p := by
  have hcover := coverChunks ⟨n / 128, by omega⟩
  have hm := List.all_eq_true.mp hcover (n % 128) (List.mem_range.mpr (by omega))
  have hadd : n / 128 * 128 + n % 128 = n := by omega
  change (!regularB (n / 128 * 128 + n % 128) || recorded (n / 128 * 128 + n % 128)) = true at hm
  rw [hadd, hreg] at hm
  have hr : recorded n = true := by simpa using hm
  obtain ⟨p, hp, he⟩ := List.any_eq_true.mp hr
  have he' : p.1 = n := beq_iff_eq.mp he
  obtain ⟨j, hj, hjp⟩ := List.mem_iff_getElem.mp hp
  have hlen : certificates.length = 132 := rfl
  have hchecked := validChunks ⟨j / 8, by omega⟩ ⟨j % 8, by omega⟩
  have hadd' : j / 8 * 8 + j % 8 = j := by omega
  change validAt (j / 8 * 8 + j % 8) = true at hchecked
  rw [hadd'] at hchecked
  have hvalid : ValidPair p := by
    apply of_decide_eq_true
    simpa only [validAt, List.getElem?_eq_getElem hj, hjp] using hchecked
  exact ⟨p.2, he' ▸ hvalid⟩

private theorem degreeThreeSeven (V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
    (G : Digraph V) [DecidableRel G.Adj]
    (hloop : ∀ v, ¬ G.Adj v v)
    (hout : ∀ v, (univ.filter (G.Adj v)).card = 3)
    (hin : ∀ v, (univ.filter (fun u => G.Adj u v)).card = 3)
    (hcard : Fintype.card V = 7)
    (hori : ∀ u v, G.Adj u v → ¬ G.Adj v u) :
    ∃ (len : Fin 6 → ℕ) (cyc : ∀ j, Fin (len j) → V),
      (∀ j, IsDirectedCycle G (cyc j)) ∧
      ∀ i j, i ≠ j → Disjoint (arcSet (cyc i)) (arcSet (cyc j)) := by
  obtain ⟨e, hpair, hroot⟩ := normalForm V G hloop hout hin hcard hori
  obtain ⟨n, hn, hm⟩ := fitsMask V G e hloop hori hpair hroot
  obtain ⟨⟨len, cycle⟩, hlen, hinj, harcs, hdis⟩ :=
    certified n hn (regularMask V G e hout n hm)
  refine ⟨len, fun j i => e (cycle j i), ?_, ?_⟩
  · exact fun j => ⟨hlen j, fun _ _ he => hinj j _ _ (e.injective he),
      fun i => (hm _ _).mp (harcs j i)⟩
  · intro i j hne
    rw [Set.disjoint_left]
    rintro p ⟨a, rfl⟩ ⟨b, hb⟩
    have h1 := e.injective (congrArg Prod.fst hb)
    have h2 := e.injective (congrArg Prod.snd hb)
    exact hdis i j hne a b (Prod.ext h1.symm h2.symm)


/-- The oriented degree-three problem on eight vertices. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : Digraph V)
    [DecidableRel G.Adj],
    (∀ v, ¬ G.Adj v v) →
    (∀ v, (univ.filter (G.Adj v)).card = 3) →
    (∀ v, (univ.filter (fun u => G.Adj u v)).card = 3) → Fintype.card V = 8 →
    (∀ u v, G.Adj u v → ¬ G.Adj v u) →
    ∃ (len : Fin 6 → ℕ) (cyc : ∀ j, Fin (len j) → V),
      (∀ j, IsDirectedCycle G (cyc j)) ∧
      ∀ i j, i ≠ j → Disjoint (arcSet (cyc i)) (arcSet (cyc j))

/-- The oriented degree-three problem on nine or more vertices. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : Digraph V)
    [DecidableRel G.Adj],
    (∀ v, ¬ G.Adj v v) →
    (∀ v, (univ.filter (G.Adj v)).card = 3) →
    (∀ v, (univ.filter (fun u => G.Adj u v)).card = 3) → 9 ≤ Fintype.card V →
    (∀ u v, G.Adj u v → ¬ G.Adj v u) →
    ∃ (len : Fin 6 → ℕ) (cyc : ∀ j, Fin (len j) → V),
      (∀ j, IsDirectedCycle G (cyc j)) ∧
      ∀ i j, i ≠ j → Disjoint (arcSet (cyc i)) (arcSet (cyc j))

theorem main : H1 → H2 →
    OMA.R_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs_R2_H2_R2_H2_R1.H1 := by
  intro h1 h2 V _ _ _ G _ hloop hout hin _ hori
  let root : V := Classical.choice (inferInstance : Nonempty V)
  let O := univ.filter (G.Adj root)
  let I := univ.filter fun u => G.Adj u root
  have hd : Disjoint O I := by
    rw [Finset.disjoint_left]
    exact fun x hx hy => hori root x (mem_filter.mp hx).2 (mem_filter.mp hy).2
  have hr : root ∉ O ∪ I := by simpa [O, I] using hloop root
  have hmin : 7 ≤ Fintype.card V := by
    have hc := card_le_card (subset_univ (insert root (O ∪ I)))
    have hO : O.card = 3 := hout root
    have hI : I.card = 3 := hin root
    rw [card_insert_of_notMem hr, card_union_of_disjoint hd, hO, hI, card_univ] at hc
    exact hc
  by_cases hseven : Fintype.card V = 7
  · exact degreeThreeSeven V G hloop hout hin hseven hori
  by_cases height : Fintype.card V = 8
  · exact h1 V G hloop hout hin height hori
  exact h2 V G hloop hout hin (by omega) hori

end OMA.R_opg_arc_disjoint_directed_cycles_in_regular_directed_graphs_R2_H2_R2_H2_R1_H1_R1
