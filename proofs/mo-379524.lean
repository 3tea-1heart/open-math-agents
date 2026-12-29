import OMAStatements.S_mo_379524

open OMA.S_mo_379524

namespace OMA.P_mo_379524

lemma cell (i j : ℕ) : (i,j) ∈ diagram ↔ i < 4 ∧ j < 3 := by
  simp only [diagram, YoungDiagram.mem_ofRowLens, List.length_replicate, List.getElem_replicate]
  exact ⟨fun ⟨h,hj⟩ => ⟨h,hj⟩, fun ⟨h,hj⟩ => ⟨h,hj⟩⟩

def makeTable (p : Grid) (hp : Ordered p) : SemistandardYoungTableau diagram where
  entry i j := if h : i < 4 ∧ j < 3 then p ⟨i,h.1⟩ ⟨j,h.2⟩ else 0
  row_weak' := by
    intro i j1 j2 hj hc
    have h := (cell i j2).mp hc
    have h1 : i < 4 ∧ j1 < 3 := ⟨h.1, lt_trans hj h.2⟩
    simp only [dif_pos h, dif_pos h1]
    exact hp.1 ⟨i,h.1⟩ ⟨j1,h1.2⟩ ⟨j2,h.2⟩ hj
  col_strict' := by
    intro i1 i2 j hi hc
    have h := (cell i2 j).mp hc
    have h1 : i1 < 4 ∧ j < 3 := ⟨lt_trans hi h.1,h.2⟩
    simp only [dif_pos h, dif_pos h1]
    exact hp.2 ⟨i1,h1.1⟩ ⟨i2,h.1⟩ ⟨j,h.2⟩ hi
  zeros' := by
    intro i j h
    exact dif_neg (mt (cell i j).mpr h)

lemma makeDisplay (p : Grid) (hp : Ordered p) : display (makeTable p hp) = p := by
  funext i j
  change (if h : i.val < 4 ∧ j.val < 3 then p ⟨i.val,h.1⟩ ⟨j.val,h.2⟩ else 0) = p i j
  rw [dif_pos ⟨i.isLt,j.isLt⟩]

lemma orderEquiv (p : Grid) : Ordered p ↔ ∃ T : SemistandardYoungTableau diagram, display T = p := by
  constructor
  · intro hp
    exact ⟨makeTable p hp, makeDisplay p hp⟩
  · rintro ⟨T, rfl⟩
    constructor
    · intro i j j' h
      exact T.row_weak h ((cell _ _).mpr ⟨i.isLt,j'.isLt⟩)
    · intro i i' j h
      exact T.col_strict h ((cell _ _).mpr ⟨i'.isLt,j.isLt⟩)

lemma displayInj : Function.Injective display := by
  intro T U h
  apply SemistandardYoungTableau.ext
  intro i j
  by_cases hc : (i,j) ∈ diagram
  · have h' := (cell i j).mp hc
    exact congrFun (congrFun h (⟨i,h'.1⟩ : Fin 4)) (⟨j,h'.2⟩ : Fin 3)
  · rw [T.zeros hc,U.zeros hc]

lemma insertEq (x : ℕ) (l : List ℕ) :
    insertAscending x l = List.orderedInsert (· ≤ ·) x l := by
  induction l with
  | nil => rfl
  | cons y ys ih => simp [insertAscending, List.orderedInsert_cons, ih]

lemma sortEq (l : List ℕ) : sortAscending l = List.insertionSort (· ≤ ·) l := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [sortAscending, insertEq, ih]

lemma gridEq (p q : Grid) (h : ∀ i j, p i j = q i j) : p = q := funext fun i => funext (h i)

set_option maxHeartbeats 0 in
lemma profileStep : ∀ k : Fin 9, profile (k + 1) = rotate 1 (profile k) := by
  intro k
  apply gridEq
  fin_cases k <;> decide

set_option maxHeartbeats 3200000 in
lemma targetStep : ∀ k : Fin 9, promote (target k) = target (k + 1) := by
  intro k
  apply gridEq
  fin_cases k <;> decide +kernel

set_option maxHeartbeats 0 in
lemma balances : ∀ k : Fin 9, balancedRotations (profile k) = [3 - k] := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
lemma transferEq (k : Fin 9) : transfer (profile k) = some (target k) := by
  simp only [transfer, balances, Option.some.injEq]
  apply gridEq
  fin_cases k <;> decide +kernel

end OMA.P_mo_379524

open OMA.P_mo_379524

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_379524.main := by
  refine ⟨orderEquiv, displayInj, ?_, profileStep, targetStep, balances, ?_⟩
  · intro l
    rw [sortEq]
    exact ⟨List.pairwise_insertionSort (· ≤ ·) l, List.perm_insertionSort (· ≤ ·) l⟩
  · intro k
    have ho : Ordered (target k) := by unfold Ordered; revert k; decide +kernel
    let T := makeTable (target k) ho
    have h : display T = target k := makeDisplay _ _
    refine ⟨T, ?_, h, ?_, ?_⟩
    · rw [h, transferEq]
    · change ∀ i j, 1 ≤ display T i j ∧ display T i j ≤ 9
      rw [h]
      fin_cases k <;> decide +kernel
    · rw [h]
      fin_cases k <;> decide +kernel
