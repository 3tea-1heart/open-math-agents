import OMAStatements.S_mo_379524

open OMA.S_mo_379524

namespace Tableau379524

lemma cell (i j : ℕ) : (i,j) ∈ diagram ↔ i < 4 ∧ j < 3 := by
  simp only [diagram, YoungDiagram.mem_ofRowLens, List.length_replicate, List.getElem_replicate]
  grind

def mkT (p : Grid) (hp : Ordered p) : SemistandardYoungTableau diagram where
  entry i j := if h : i < 4 ∧ j < 3 then p ⟨i,h.1⟩ ⟨j,h.2⟩ else 0
  row_weak' := by
    intro i j1 j2 hj hc
    have h := (cell i j2).1 hc
    have h1 : i < 4 ∧ j1 < 3 := ⟨h.1, lt_trans hj h.2⟩
    simp only [dif_pos h, dif_pos h1]
    exact hp.1 ⟨i,h.1⟩ ⟨j1,h1.2⟩ ⟨j2,h.2⟩ hj
  col_strict' := by
    intro i1 i2 j hi hc
    have h := (cell i2 j).1 hc
    have h1 : i1 < 4 ∧ j < 3 := ⟨lt_trans hi h.1,h.2⟩
    simp only [dif_pos h, dif_pos h1]
    exact hp.2 ⟨i1,h1.1⟩ ⟨i2,h.1⟩ ⟨j,h.2⟩ hi
  zeros' := λ {i j} h ↦ dif_neg (mt (cell i j).2 h)

lemma ordT (p : Grid) : Ordered p ↔ ∃ T : SemistandardYoungTableau diagram, display T = p := by
  constructor
  · intro hp
    refine ⟨mkT p hp, ?_⟩
    funext i j
    exact dif_pos (show i.val < 4 ∧ j.val < 3 from ⟨i.2, j.2⟩)
  · rintro ⟨T, rfl⟩
    exact ⟨λ i j k h ↦ T.row_weak h ((cell _ _).2 ⟨i.2,k.2⟩),
      λ i k j h ↦ T.col_strict h ((cell _ _).2 ⟨k.2,j.2⟩)⟩

lemma injT : Function.Injective display := by
  intro T U h
  apply SemistandardYoungTableau.ext
  intro i j
  by_cases hc : (i,j) ∈ diagram
  · have h' := (cell i j).1 hc
    exact congrArg (λ z : Grid ↦ z ⟨i,h'.1⟩ ⟨j,h'.2⟩) h
  · rw [T.zeros hc,U.zeros hc]

lemma insE (x : ℕ) (l : List ℕ) :
    insertAscending x l = List.orderedInsert (· ≤ ·) x l := by
  induction l with
  | nil => rfl
  | cons y ys ih => simp [insertAscending, List.orderedInsert_cons, ih]

lemma sortE (l : List ℕ) : sortAscending l = List.insertionSort (· ≤ ·) l := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [sortAscending, insE, ih]

lemma gridE (p q : Grid) (h : ∀ i j, p i j = q i j) : p = q := funext λ i ↦ funext (h i)

set_option maxHeartbeats 3000000 in
lemma rotP : ∀ k : Fin 9, profile (k + 1) = rotate 1 (profile k) := by
  intro k
  apply gridE
  fin_cases k <;> decide

set_option maxHeartbeats 3200000 in
lemma rotT : ∀ k : Fin 9, promote (target k) = target (k + 1) := by
  intro k
  apply gridE
  fin_cases k <;> decide +kernel

set_option maxHeartbeats 3000000 in
lemma bal : ∀ k : Fin 9, balancedRotations (profile k) = [3 - k] := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma trE (k : Fin 9) : transfer (profile k) = some (target k) := by
  simp only [transfer, bal, Option.some.injEq]
  apply gridE
  fin_cases k <;> decide +kernel

end Tableau379524

open Tableau379524

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_379524.main := by
  refine ⟨ordT, injT, ?_, rotP, rotT, bal, ?_⟩
  · intro l
    rw [sortE]
    exact ⟨List.pairwise_insertionSort (· ≤ ·) l, List.perm_insertionSort (· ≤ ·) l⟩
  · intro k
    have ho : Ordered (target k) := by unfold Ordered; revert k; decide +kernel
    obtain ⟨T,h⟩ := (ordT _).1 ho
    refine ⟨T, ?_, h, ?_, ?_⟩
    · rw [h, trE]
    · change ∀ i j, 1 ≤ display T i j ∧ display T i j ≤ 9
      rw [h]
      fin_cases k <;> decide +kernel
    · rw [h]
      fin_cases k <;> decide +kernel
