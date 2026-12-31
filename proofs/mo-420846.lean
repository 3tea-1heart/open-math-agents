import OMAStatements.S_mo_420846
import Mathlib.Data.List.Sort
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace OMA.Mo420846
open OMA.S_mo_420846

abbrev Row := List ℕ

variable {N x d : ℕ} {A B : Row} {S T : LusztigSymbol}

abbrev Inc (A : Row) := A.Pairwise (· < ·)
abbrev Bdd (N : ℕ) (A : Row) := ∀ x ∈ A, x < N
def C (N : ℕ) (A : Row) :=
  (List.range N).filter fun y => !(N - 1 - y ∈ A)
def up (A : Row) := A.map (· + 1)
def parts (A : Row) :=
  (A.zipIdx.map fun p => p.1 - p.2).reverse

lemma eqRow (ha : Inc A) (hb : Inc B)
    (h : ∀ x, x ∈ A ↔ x ∈ B) : A = B :=
  List.Pairwise.eq_of_mem_iff ha hb h

lemma memC :
    x ∈ C N A ↔ x < N ∧ N - 1 - x ∉ A := by
  simp [C]

lemma incC (N : ℕ) (A : Row) : Inc (C N A) :=
  List.pairwise_lt_range.filter _

lemma bddC (N : ℕ) (A : Row) : Bdd N (C N A) :=
  fun _ h => (memC.mp h).1

lemma incUp (h : Inc A) : Inc (up A) := by
  simpa [up, List.pairwise_map] using h

lemma incShift (h : Inc A) : Inc (shiftRow A) := by
  simpa [shiftRow, List.pairwise_cons, List.pairwise_map] using h

lemma memUp :
    x ∈ up A ↔ 0 < x ∧ x - 1 ∈ A := by
  cases x <;> simp [up, List.mem_map]

lemma memShift :
    x ∈ shiftRow A ↔ x = 0 ∨ x - 1 ∈ A := by
  change x ∈ 0 :: up A ↔ _
  cases x <;> simp [memUp]

lemma cTwice (ha : Inc A) (hb : Bdd N A) :
    C N (C N A) = A := by
  apply eqRow (incC _ _) ha
  intro x
  by_cases hx : x < N
  · have h₁ : N - 1 - x < N := by omega
    have h₂ : N - 1 - (N - 1 - x) = x := by omega
    simp [memC, hx, h₁, h₂]
  · simp [memC, hx, show x ∉ A from fun h => hx (hb x h)]

lemma cStep (hb : Bdd N A) :
    C (N + 1) A = shiftRow (C N A) := by
  apply eqRow (incC _ _) (incShift (incC _ _))
  intro x
  cases x with
  | zero => simp [memC, memShift, show N ∉ A from fun h => by have := hb N h; omega]
  | succ x =>
    simp only [memC, memShift, Nat.succ_ne_zero, false_or, Nat.add_sub_cancel]
    rw [show N - (x + 1) = N - 1 - x by omega]
    simp

lemma cAppend :
    C (N + 1) (A ++ [N]) = up (C N A) := by
  apply eqRow (incC _ _) (incUp (incC _ _))
  intro x
  cases x with
  | zero => simp [memC, memUp]
  | succ x =>
    simp only [memC, memUp, Nat.zero_lt_succ, Nat.succ_sub_one, true_and,
      List.mem_append, List.mem_singleton]
    rw [show N - (x + 1) = N - 1 - x by omega]
    by_cases h : x < N
    · have h' : N - 1 - x ≠ N := by omega
      simp [h, h', show x + 1 < N + 1 by omega]
    · simp [h, show ¬ x + 1 < N + 1 by omega]

lemma cShift :
    C (N + 1) (shiftRow A) = C N A := by
  apply eqRow (incC _ _) (incC _ _)
  intro x
  simp only [memC, memShift, Nat.add_sub_cancel]
  rw [show N - x - 1 = N - 1 - x by omega]
  by_cases h : x < N
  · simp [h, show x < N + 1 by omega, show N - x ≠ 0 by omega]
  · simp [h, show N - x = 0 by omega]

lemma splitRow (ha : Inc A) (hb : Bdd (N + 1) A) :
    Bdd N A ∨ ∃ B, Inc B ∧ Bdd N B ∧ A = B ++ [N] := by
  by_cases h : N ∈ A
  · obtain ⟨B, D, rfl⟩ := List.append_of_mem h
    have htail := (List.pairwise_append.mp ha).2.2
    have e : D = [] := by
      cases D with
      | nil => rfl
      | cons d D =>
        have hd := (List.pairwise_cons.mp (List.pairwise_append.mp ha).2.1).1 d (by simp)
        have := hb d (by simp)
        omega
    subst D
    refine Or.inr ⟨B, (List.pairwise_append.mp ha).1, ?_, by simp⟩
    intro x hx
    exact htail x hx N (by simp)
  · exact Or.inl fun x hx => by have := hb x hx; have : x ≠ N := fun e => h (e ▸ hx); omega

lemma lenParts (A : Row) : (parts A).length = A.length := by
  simp [parts]

lemma partsAppend (A : Row) (x : ℕ) :
    parts (A ++ [x]) = (x - A.length) :: parts A := by
  simp [parts, List.zipIdx_append]

lemma incIndex (h : Inc A) (i : ℕ) (hi : i < A.length) :
    i ≤ A[i] := by
  induction i with
  | zero => omega
  | succ i ih =>
    have h' : i < A.length := by omega
    have := ih h'
    have hlt : A[i] < A[i+1] := List.pairwise_iff_getElem.mp h i (i+1) h' hi (by omega)
    omega

lemma partsMap (h : Inc A) :
    parts (up A) = (parts A).map (· + 1) := by
  unfold parts
  rw [List.map_reverse]
  apply congrArg List.reverse
  apply List.ext_getElem
  · simp [up]
  · intro i h₁ h₂
    simp only [up, List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
    have := incIndex h i (by simpa [up] using h₁)
    omega

lemma partsShift (A : Row) :
    parts (shiftRow A) = parts A ++ [0] := by
  simp only [parts, shiftRow, List.zipIdx_cons', List.map_cons, List.reverse_cons]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp [List.getElem_zipIdx, Nat.add_comm]
    omega

lemma partitionParts (A : Row) :
    rowToPartition A = (parts A).filter (· > 0) := by
  simp [rowToPartition, parts, List.filter_reverse]

lemma partsBound (ha : Inc A) (hb : Bdd N A) :
    A.length ≤ N ∧ (∀ x ∈ parts A, x ≤ N - A.length) ∧
      (parts A).Pairwise (· ≥ ·) := by
  induction N generalizing A with
  | zero =>
    have : A = [] := List.eq_nil_iff_forall_not_mem.mpr fun x hx => by have := hb x hx; omega
    subst A
    simp [parts]
  | succ N ih =>
    rcases splitRow ha hb with h | ⟨B, hi, hd, rfl⟩
    · obtain ⟨h₁, h₂, h₃⟩ := ih ha h
      exact ⟨by omega, fun x hx => by have := h₂ x hx; omega, h₃⟩
    · obtain ⟨h₁, h₂, h₃⟩ := ih hi hd
      simp only [partsAppend, List.length_append, List.length_singleton,
        List.pairwise_cons, List.mem_cons]
      refine ⟨by omega, ?_, h₂, h₃⟩
      intro x hx
      rcases hx with rfl | hx
      · omega
      · have := h₂ x hx
        omega

lemma countParts (A : Row) (j : ℕ) :
    (rowToPartition A).countP (· > j) = (parts A).countP (· > j) := by
  rw [partitionParts, List.countP_filter]
  apply List.countP_congr
  intro x _
  by_cases h : x > j
  · simp [h, show x > 0 by omega]
  · simp [h]

lemma sumFilter (P : Row) :
    (P.filter (· > 0)).sum = P.sum := by
  induction P with
  | nil => rfl
  | cons x P ih =>
    cases x <;> simp [ih]

lemma sumParts (A : Row) : (rowToPartition A).sum = (parts A).sum := by
  rw [partitionParts, sumFilter]

lemma sumUp (A : Row) : (up A).sum = A.sum + A.length := by
  induction A with
  | nil => rfl
  | cons x A ih =>
    change x + 1 + (up A).sum = x + A.sum + (A.length + 1)
    omega

lemma columns (ha : Inc A) (hb : Bdd N A) :
    (C N A).length + A.length = N ∧
    parts (C N A) = (List.range (N - A.length)).map
      (fun j => (parts A).countP (· > j)) ∧
    (parts (C N A)).sum = (parts A).sum := by
  induction N generalizing A with
  | zero =>
    have : A = [] := List.eq_nil_iff_forall_not_mem.mpr fun x hx => by have := hb x hx; omega
    subst A
    decide
  | succ N ih =>
    rcases splitRow ha hb with h | ⟨B, hi, hd, rfl⟩
    · obtain ⟨hl, hp, hs⟩ := ih ha h
      rw [cStep h, partsShift, List.sum_append]
      have e : N + 1 - A.length = (N - A.length) + 1 := by omega
      have hz : (parts A).countP (· > N - A.length) = 0 := by
        apply List.countP_eq_zero.mpr
        intro x hx
        have := (partsBound ha h).2.1 x hx
        simp [show ¬ x > N - A.length by omega]
      refine ⟨?_, ?_, by simpa using hs⟩
      · simp [shiftRow]
        omega
      · rw [e, List.range_succ, List.map_append, hp]
        simp [hz]
    · obtain ⟨hl, hp, hs⟩ := ih hi hd
      rw [cAppend, partsMap (incC _ _), partsAppend]
      have e : N + 1 - (B ++ [N]).length = N - B.length := by simp
      rw [e]
      refine ⟨?_, ?_, ?_⟩
      · simp [up]
        omega
      · rw [hp, List.map_map]
        apply List.map_congr_left
        intro j hj
        have hj' := List.mem_range.mp hj
        simp [show j < N - B.length from hj', Nat.add_comm]
      · have hu := sumUp (parts (C N B))
        rw [lenParts] at hu
        change (up (parts (C N B))).sum = _
        rw [hu, hs]
        simp only [List.sum_cons]
        omega

lemma filterRange {m n : ℕ} (h : m ≤ n) :
    (List.range n).filter (· < m) = List.range m := by
  apply eqRow (List.pairwise_lt_range.filter _) List.pairwise_lt_range
  intro x
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
  omega

lemma transpose (ha : Inc A) (hb : Bdd N A) :
    rowToPartition (C N A) = conjPartition (rowToPartition A) := by
  rw [partitionParts (C N A), (columns ha hb).2.1]
  simp_rw [← countParts]
  have hs : (rowToPartition A).Pairwise (· ≥ ·) := by
    rw [partitionParts]
    exact (partsBound ha hb).2.2.filter _
  have hb' : ∀ x ∈ rowToPartition A, x ≤ N - A.length := by
    rw [partitionParts]
    exact fun x hx => (partsBound ha hb).2.1 x (List.mem_filter.mp hx).1
  cases he : rowToPartition A with
  | nil => simp [conjPartition]
  | cons m P =>
    unfold conjPartition
    rw [List.filter_map]
    have e : (fun j => decide (0 < (m :: P).countP (· > j))) = (fun j => decide (j < m)) := by
      funext j
      rw [Bool.eq_iff_iff]
      simp only [decide_eq_true_eq]
      constructor
      · intro hj
        have hne : (m :: P).countP (· > j) ≠ 0 := by omega
        by_contra! h
        apply hne
        apply List.countP_eq_zero.mpr
        intro x hx
        have hxm : x ≤ m := by
          rcases List.mem_cons.mp hx with rfl | hx
          · omega
          · exact (List.pairwise_cons.mp (he ▸ hs)).1 x hx
        simp [show ¬ x > j by omega]
      · intro hj
        simp [hj]
    change ((List.range (N - A.length)).filter
      (fun j => decide (0 < (m :: P).countP (· > j)))).map _ = _
    rw [e, filterRange (hb' m (he.symm ▸ List.mem_cons_self))]

lemma partsInj (ha : Inc A) (hb : Inc B)
    (h : parts A = parts B) : A = B := by
  have he := congrArg List.reverse h
  simp only [parts, List.reverse_reverse] at he
  apply List.ext_getElem
  · have := congrArg List.length h
    simpa [lenParts] using this
  · intro i h₁ h₂
    have hh := congrArg (fun l : Row => l[i]!) he
    have := incIndex ha i h₁
    have := incIndex hb i h₂
    simp [List.getElem_zipIdx, h₁, h₂] at hh
    omega

lemma unfilter {P Q : Row} (hp : P.Pairwise (· ≥ ·))
    (hq : Q.Pairwise (· ≥ ·)) (hl : P.length = Q.length)
    (hf : P.filter (· > 0) = Q.filter (· > 0)) : P = Q := by
  induction P generalizing Q with
  | nil => exact (List.length_eq_zero_iff.mp hl.symm).symm
  | cons p P ih =>
    cases Q with
    | nil => simp at hl
    | cons q Q =>
      have hz (R : Row) (h : (0 :: R).Pairwise (· ≥ ·)) :
          R = List.replicate R.length 0 := by
        apply List.ext_getElem
        · simp
        · intro i hi _
          have := (List.pairwise_cons.mp h).1 R[i] (List.getElem_mem hi)
          simp
          omega
      cases p <;> cases q
      · rw [hz P hp, hz Q hq]
        simpa using hl
      · rw [hz P hp] at hf
        simp at hf
      · rw [hz Q hq] at hf
        simp at hf
      · simp at hf hl
        rw [hf.1, ih (List.pairwise_cons.mp hp).2 (List.pairwise_cons.mp hq).2 hl hf.2]

def D (N : ℕ) (S : LusztigSymbol) : LusztigSymbol :=
  ⟨C N S.bot, C N S.top⟩

abbrev Fits (N : ℕ) (S : LusztigSymbol) := Bdd N S.top ∧ Bdd N S.bot

lemma validD (N : ℕ) (S : LusztigSymbol) : IsValidSymbol (D N S) :=
  ⟨incC _ _, incC _ _⟩

lemma fitsD (N : ℕ) (S : LusztigSymbol) : Fits N (D N S) :=
  ⟨bddC _ _, bddC _ _⟩

lemma foldBound (A : Row) (k n : ℕ) :
    A.foldl max k ≤ n ↔ k ≤ n ∧ ∀ x ∈ A, x ≤ n := by
  induction A generalizing k with
  | nil => simp
  | cons a A ih =>
    simp only [List.foldl_cons, ih, max_le_iff, List.forall_mem_cons]
    tauto

lemma fitsMax (N : ℕ) (S : LusztigSymbol) :
    Fits (N + 1) S ↔ symbolMax S ≤ N := by
  simp [Fits, Bdd, symbolMax, foldBound, Nat.lt_succ_iff]

lemma canonical (S : LusztigSymbol) :
    dualSymbol S = D (symbolMax S + 1) S := by
  simp [dualSymbol, dualSymbolAt, D, C, compRevRow]

lemma fitsCanonical (S : LusztigSymbol) : Fits (symbolMax S + 1) S :=
  (fitsMax _ _).mpr le_rfl

lemma dTwice (hs : IsValidSymbol S)
    (hf : Fits N S) : D N (D N S) = S := by
  cases S
  simp [D, cTwice hs.1 hf.1, cTwice hs.2 hf.2]

lemma dStep (h : Fits N S) :
    D (N + 1) S = shift (D N S) := by
  simp [D, shift, cStep h.1, cStep h.2]

lemma dShift (S : LusztigSymbol) :
    D (N + 1) (shift S) = D N S := by
  simp [D, shift, cShift]

lemma shiftFits (h : Fits N S) :
    Fits (N + 1) (shift S) := by
  have f {A : Row} (hh : Bdd N A) : Bdd (N + 1) (shiftRow A) := by
    intro x hx
    rcases memShift.mp hx with rfl | hx
    · omega
    · have := hh _ hx
      omega
  exact ⟨f h.1, f h.2⟩

lemma validShift (h : IsValidSymbol S) :
    IsValidSymbol (shift S) := ⟨incShift h.1, incShift h.2⟩

lemma iterAdd (a b : ℕ) (S : LusztigSymbol) :
    shiftIter (a + b) S = shiftIter b (shiftIter a S) := by
  induction b with
  | zero => rfl
  | succ b ih => rw [Nat.add_succ, shiftIter, shiftIter, ih]

lemma eqvRefl (S : LusztigSymbol) : ShiftEquiv S S := ⟨0, 0, rfl⟩

lemma eqvSymm (h : ShiftEquiv S T) : ShiftEquiv T S := by
  obtain ⟨a, b, e⟩ := h
  exact ⟨b, a, e.symm⟩

lemma eqvTrans {S T U : LusztigSymbol} (h : ShiftEquiv S T)
    (j : ShiftEquiv T U) : ShiftEquiv S U := by
  obtain ⟨a, b, e⟩ := h
  obtain ⟨c, d, f⟩ := j
  refine ⟨a + c, d + b, ?_⟩
  rw [iterAdd, e, ← iterAdd, Nat.add_comm b c, iterAdd, f, ← iterAdd]

lemma dCut (h : Fits N S) (k : ℕ) :
    D (N + k) S = shiftIter k (D N S) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.add_succ, dStep, shiftIter, ih]
    exact ⟨fun x hx => by have := h.1 x hx; omega, fun x hx => by have := h.2 x hx; omega⟩

lemma dEqv (h : Fits (N + 1) S) :
    ShiftEquiv (D (N + 1) S) (dualSymbol S) := by
  rw [canonical]
  have hl := (fitsMax _ _).mp h
  refine ⟨0, N - symbolMax S, ?_⟩
  rw [shiftIter, ← dCut (fitsCanonical S)]
  congr 1
  omega

lemma dOneShift (S : LusztigSymbol) :
    ShiftEquiv (dualSymbol (shift S)) (dualSymbol S) := by
  have h := dEqv (shiftFits (fitsCanonical S))
  rw [dShift, ← canonical] at h
  exact eqvSymm h

lemma dIter (k : ℕ) (S : LusztigSymbol) :
    ShiftEquiv (dualSymbol (shiftIter k S)) (dualSymbol S) := by
  induction k with
  | zero => exact eqvRefl _
  | succ k ih => exact eqvTrans (dOneShift _) ih

lemma dRespects (h : ShiftEquiv S T) :
    ShiftEquiv (dualSymbol S) (dualSymbol T) := by
  obtain ⟨a, b, e⟩ := h
  have ha := dIter a S
  rw [e] at ha
  exact eqvTrans (eqvSymm ha) (dIter b T)

lemma dualTwice (h : IsValidSymbol S) :
    ShiftEquiv (dualSymbol (dualSymbol S)) S := by
  rw [canonical S]
  have he := dEqv (fitsD (symbolMax S + 1) S)
  rw [dTwice h (fitsCanonical S)] at he
  exact eqvSymm he

lemma shiftInj (h : shift S = shift T) : S = T := by
  have aux {A B : Row} (h : shiftRow A = shiftRow B) : A = B := by
    have e (x : ℕ) : x + 1 - 1 = x := by omega
    have hh := congrArg (fun l : Row => l.map (· - 1)) h
    change (shiftRow A).map (· - 1) = (shiftRow B).map (· - 1) at hh
    simpa [shiftRow, List.map_map, Function.comp_def, e] using hh
  cases S
  cases T
  simp only [shift, LusztigSymbol.mk.injEq] at h ⊢
  exact ⟨aux h.1, aux h.2⟩

lemma iterInj (k : ℕ) (h : shiftIter k S = shiftIter k T) :
    S = T := by
  induction k with
  | zero => exact h
  | succ k ih => exact ih (shiftInj h)

lemma iterLen (k : ℕ) (S : LusztigSymbol) :
    (shiftIter k S).top.length = S.top.length + k ∧
    (shiftIter k S).bot.length = S.bot.length + k := by
  induction k with
  | zero => simp [shiftIter]
  | succ k ih => simp [shiftIter, shift, shiftRow, ih, Nat.add_assoc]

lemma eqOfEqv (h : ShiftEquiv S T)
    (hl : S.top.length + S.bot.length = T.top.length + T.bot.length) : S = T := by
  obtain ⟨a, b, e⟩ := h
  obtain ⟨ha, ha'⟩ := iterLen a S
  obtain ⟨hb, hb'⟩ := iterLen b T
  rw [e, hb] at ha
  rw [e, hb'] at ha'
  have : a = b := by omega
  subst b
  exact iterInj a e

lemma iterValid (h : IsValidSymbol S) (k : ℕ) :
    IsValidSymbol (shiftIter k S) := by
  induction k with
  | zero => exact h
  | succ k ih => exact validShift ih

lemma iterParts (k : ℕ) (S : LusztigSymbol) :
    rowToPartition (shiftIter k S).top = rowToPartition S.top ∧
    rowToPartition (shiftIter k S).bot = rowToPartition S.bot := by
  have hh (A : Row) : rowToPartition (shiftRow A) = rowToPartition A := by
    simp [partitionParts, partsShift, List.filter_append]
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih => simpa [shiftIter, shift, hh] using ih

lemma iterDef (k : ℕ) (S : LusztigSymbol) :
    signedDefect (shiftIter k S) = signedDefect S := by
  unfold signedDefect
  rw [(iterLen k S).1, (iterLen k S).2]
  omega

lemma classify (hs : IsValidSymbol S) (ht : IsValidSymbol T) :
    ShiftEquiv S T ↔ signedDefect S = signedDefect T ∧
      rowToPartition S.top = rowToPartition T.top ∧ rowToPartition S.bot = rowToPartition T.bot := by
  constructor
  · rintro ⟨a, b, e⟩
    exact ⟨(iterDef a S).symm.trans (e ▸ iterDef b T),
      (iterParts a S).1.symm.trans (e ▸ (iterParts b T).1),
      (iterParts a S).2.symm.trans (e ▸ (iterParts b T).2)⟩
  · rintro ⟨hd, hp, hq⟩
    let a := T.top.length - S.top.length
    let b := S.top.length - T.top.length
    have same {A B : Row} (ha : Inc A) (hb : Inc B) (hl : A.length = B.length)
        (hp : rowToPartition A = rowToPartition B) : A = B := by
      have bound {L : Row} : Bdd (L.foldl max 0 + 1) L := by
        intro x hx
        have := ((foldBound L 0 _).mp le_rfl).2 x hx
        omega
      apply partsInj ha hb
      exact unfilter (partsBound ha bound).2.2 (partsBound hb bound).2.2
        (by simpa [lenParts] using hl) (by simpa only [partitionParts] using hp)
    refine ⟨a, b, ?_⟩
    have h₁ := same (iterValid hs a).1 (iterValid ht b).1
      (by rw [(iterLen a S).1, (iterLen b T).1]; dsimp [a, b]; omega)
      (by simpa only [(iterParts a S).1, (iterParts b T).1] using hp)
    have h₂ := same (iterValid hs a).2 (iterValid ht b).2
      (by rw [(iterLen a S).2, (iterLen b T).2]; dsimp [a, b]; unfold signedDefect at hd; omega)
      (by simpa only [(iterParts a S).2, (iterParts b T).2] using hq)
    exact congrArg₂ LusztigSymbol.mk h₁ h₂

def tri (n : ℕ) := (List.range n).sum

lemma triStep (n : ℕ) : tri (n + 1) = tri n + n := by
  simp [tri, List.range_succ, List.sum_append]

lemma triDouble (n : ℕ) : 2 * tri n + n = n ^ 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [triStep]
    nlinarith only [ih]

lemma rowSum (ha : Inc A) (hb : Bdd N A) :
    A.sum = (parts A).sum + tri A.length := by
  induction N generalizing A with
  | zero =>
    have : A = [] := List.eq_nil_iff_forall_not_mem.mpr fun x hx => by have := hb x hx; omega
    subst A
    rfl
  | succ N ih =>
    rcases splitRow ha hb with h | ⟨B, hi, hd, rfl⟩
    · exact ih ha h
    · have h := ih hi hd
      have hh := (partsBound hi hd).1
      simp only [List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero, partsAppend,
        List.length_append, List.length_singleton, triStep]
      omega

lemma squareMod (n : ℕ) : n ^ 2 % 4 = n % 2 := by
  rw [Nat.pow_mod, ← Nat.mod_mod_of_dvd n (by decide : 2 ∣ 4)]
  have := Nat.mod_lt n (by decide : 0 < 4)
  interval_cases h : n%4 <;> decide

lemma rankBase {a b : ℕ} (h : b ≤ a) :
    tri a + tri b = (a + b - 1) ^ 2 / 4 + (a - b) ^ 2 / 4 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  by_cases hz : b + d + b = 0
  · obtain ⟨rfl,rfl⟩ : b=0 ∧ d=0 := by omega
    decide
  · let w := b + d + b - 1
    have hw : w + 1 = b + d + b := by dsimp [w]; omega
    rw [show b + d - b = d by omega]
    change tri (b + d) + tri b = w ^ 2 / 4 + d ^ 2 / 4
    have hm : w ^ 2 % 4 + d ^ 2 % 4 = 1 := by
      rw [squareMod, squareMod]
      omega
    have hp : (w + 1) ^ 2 + d ^ 2 = 2 * ((b + d) ^ 2 + b ^ 2) := by
      rw [hw]
      ring
    have he : w ^ 2 + d ^ 2 = 4 * (tri (b + d) + tri b) + 1 := by
      nlinarith only [hp, hw, triDouble (b + d), triDouble b]
    omega

lemma rankFormula (hs : IsValidSymbol S) :
    rank S = (rowToPartition S.top).sum + (rowToPartition S.bot).sum + defect S ^ 2 / 4 := by
  have hf := fitsCanonical S
  rw [rank, rowSum hs.1 hf.1, rowSum hs.2 hf.2, sumParts, sumParts]
  unfold defect
  split
  · rename_i h
    have := rankBase h
    omega
  · rename_i h
    have he := rankBase (show S.top.length ≤ S.bot.length by omega)
    rw [Nat.add_comm S.bot.length S.top.length] at he
    omega

lemma defectD (hs : IsValidSymbol S) (hf : Fits N S) :
    signedDefect (D N S) = signedDefect S ∧ defect (D N S) = defect S := by
  have h₁ := (columns hs.1 hf.1).1
  have h₂ := (columns hs.2 hf.2).1
  constructor
  · change ((C N S.bot).length : Int) - (C N S.top).length =
      (S.top.length : Int) - S.bot.length
    omega
  · unfold defect
    change (if (C N S.bot).length ≥ (C N S.top).length then _ else _) = _
    split <;> split <;> simp only [D] at * <;> omega

lemma rankD (hs : IsValidSymbol S) (hf : Fits N S) :
    rank (D N S) = rank S := by
  rw [rankFormula (validD _ _), rankFormula hs, (defectD hs hf).2]
  simp only [D, sumParts, (columns hs.1 hf.1).2.2, (columns hs.2 hf.2).2.2]
  omega

def hookList (A B : Row) (d : ℕ) :=
  A.filter fun x => d ≤ x && !(x - d ∈ B)

lemma memHook {d x : ℕ} :
    x ∈ (hookList A B d).toFinset ↔ x ∈ A ∧ d ≤ x ∧ x - d ∉ B := by
  simp [hookList]

lemma hookDual {A B : Row}
    (ha : Inc A) (ba : Bdd N A) (bb : Bdd N B) :
    (hookList A B d).length = (hookList (C N B) (C N A) d).length := by
  have h₁ : (hookList A B d).Nodup := ha.nodup.filter _
  have h₂ : (hookList (C N B) (C N A) d).Nodup := (incC N B).nodup.filter _
  rw [← List.toFinset_card_of_nodup h₁, ← List.toFinset_card_of_nodup h₂]
  let f (x : ℕ) := N - 1 - (x - d)
  have fProp {U V : Row} {x : ℕ} (hu : Bdd N U)
      (hx : x ∈ (hookList U V d).toFinset) :
      f x ∈ (hookList (C N V) (C N U) d).toFinset ∧ f (f x) = x := by
    obtain ⟨hx, hd, hm⟩ := memHook.mp hx
    have hb := hu x hx
    have h₁ : f x < N := by dsimp [f]; omega
    have h₂ : d ≤ f x := by dsimp [f]; omega
    have h₃ : N - 1 - f x = x - d := by dsimp [f]; omega
    have h₄ : N - 1 - (f x - d) = x := by dsimp [f]; omega
    exact ⟨memHook.mpr ⟨memC.mpr ⟨h₁, h₃ ▸ hm⟩, h₂,
      fun hc => by
        apply (memC.mp hc).2
        rw [h₄]
        exact hx⟩, h₄⟩
  apply Finset.card_bij' (fun x _ => f x) (fun y _ => f y)
  · exact fun _ hx => (fProp ba hx).1
  · intro y hy
    have hh := (fProp (bddC N B) hy).1
    have tc {R : Row} (hr : Bdd N R) {x : ℕ} :
        x ∈ C N (C N R) ↔ x ∈ R := by
      by_cases h : x < N
      · have h₁ : N - 1 - x < N := by omega
        have h₂ : N - 1 - (N - 1 - x) = x := by omega
        simp [memC, h, h₁, h₂]
      · simp [memC, h, show x ∉ R from fun hx => h (hr x hx)]
    rw [memHook] at hh ⊢
    simpa only [tc ba, tc bb] using hh
  · exact fun _ hx => (fProp ba hx).2
  · exact fun _ hy => (fProp (bddC _ _) hy).2

lemma hookCount (hs : IsValidSymbol S) (hf : Fits N S)
    (d : ℕ) : countHooks (D N S) d = countHooks S d := by
  simp only [countHooks, D, List.countP_eq_length_filter]
  change (hookList (C N S.bot) (C N S.bot) d).length +
    (hookList (C N S.top) (C N S.top) d).length =
    (hookList S.top S.top d).length + (hookList S.bot S.bot d).length
  rw [← hookDual hs.1 hf.1 hf.1, ← hookDual hs.2 hf.2 hf.2, Nat.add_comm]

lemma cohookCount (hs : IsValidSymbol S) (hf : Fits N S)
    (d : ℕ) : countCohooks (D N S) d = countCohooks S d := by
  simp only [countCohooks, D, List.countP_eq_length_filter]
  change (hookList (C N S.bot) (C N S.top) d).length +
    (hookList (C N S.top) (C N S.bot) d).length =
    (hookList S.top S.bot d).length + (hookList S.bot S.top d).length
  rw [← hookDual hs.1 hf.1 hf.2, ← hookDual hs.2 hf.2 hf.1]

lemma conjTwice (ha : Inc A) (hf : Bdd N A) :
    conjPartition (conjPartition (rowToPartition A)) = rowToPartition A := by
  rw [← transpose ha hf, ← transpose (incC N A) (bddC N A), cTwice ha hf]

lemma dParts (hs : IsValidSymbol S) (hf : Fits N S) :
    rowToPartition (D N S).top = conjPartition (rowToPartition S.bot) ∧
    rowToPartition (D N S).bot = conjPartition (rowToPartition S.top) :=
  ⟨transpose hs.2 hf.2, transpose hs.1 hf.1⟩

lemma ordered (h : IsValidSymbol S) :
    ShiftEquiv (dualSymbol S) S ↔ rowToPartition S.bot = conjPartition (rowToPartition S.top) := by
  rw [canonical, classify (validD _ _) h]
  obtain ⟨hp, hq⟩ := dParts h (fitsCanonical S)
  rw [(defectD h (fitsCanonical S)).1, hp, hq]
  simp only [true_and]
  constructor
  · exact fun he => he.2.symm
  · intro he
    exact ⟨by rw [he, conjTwice h.1 (fitsCanonical S).1], he.symm⟩

lemma eqvFixed (h : Fits N S) :
    ShiftEquiv (D N S) (dualSymbol S) := by
  have hh : Fits (N + 1) S :=
    ⟨fun x hx => by have := h.1 x hx; omega, fun x hx => by have := h.2 x hx; omega⟩
  have h' := dEqv hh
  rw [dStep h] at h'
  exact eqvTrans ⟨1, 0, rfl⟩ h'

lemma totalD (hs : IsValidSymbol S) (hf : Fits N S) :
    (D N S).top.length + (D N S).bot.length + (S.top.length + S.bot.length) = 2 * N := by
  have h₁ := (columns hs.1 hf.1).1
  have h₂ := (columns hs.2 hf.2).1
  change (C N S.bot).length + (C N S.top).length + _ = _
  omega

lemma iterMem (k : ℕ) (S : LusztigSymbol) :
    (∀ x ∈ S.top, x + k ∈ (shiftIter k S).top) ∧
    (∀ x ∈ S.bot, x + k ∈ (shiftIter k S).bot) := by
  induction k with
  | zero => simp [shiftIter]
  | succ k ih =>
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · exact memShift.mpr (Or.inr (by simpa using ih.1 x hx))
    · exact memShift.mpr (Or.inr (by simpa using ih.2 x hx))

lemma fixedFits (hs : IsValidSymbol S)
    (he : ShiftEquiv (dualSymbol S) S) : Fits (S.top.length + S.bot.length) S := by
  let N := symbolMax S + 1
  let t := S.top.length + S.bot.length
  have hf : Fits N S := fitsCanonical S
  by_cases hn : N ≤ t
  · exact ⟨fun x hx => by have := hf.1 x hx; omega, fun x hx => by have := hf.2 x hx; omega⟩
  · let k := N - t
    have h : ShiftEquiv (D N S) (shiftIter k S) :=
      eqvTrans (by simpa only [canonical] using he) ⟨k, 0, rfl⟩
    have hl := totalD hs hf
    obtain ⟨ht, hb⟩ := iterLen k S
    have e := eqOfEqv h (by rw [ht, hb]; dsimp [k, t]; dsimp [t] at hn; omega)
    have ⟨hm, hm'⟩ := iterMem k S
    rw [← e] at hm hm'
    exact ⟨fun x hx => by have := (fitsD N S).1 (x+k) (hm x hx); dsimp [k, t] at this; omega,
      fun x hx => by have := (fitsD N S).2 (x+k) (hm' x hx); dsimp [k, t] at this; omega⟩

lemma reflected (hs : IsValidSymbol S) :
    ShiftEquiv (dualSymbol S) S ↔
      (∀ x ∈ S.top, x < S.top.length + S.bot.length) ∧
      (∀ y ∈ S.bot, y < S.top.length + S.bot.length) ∧
      ∀ x : ℕ, x < S.top.length + S.bot.length →
        (x ∈ S.bot ↔ S.top.length + S.bot.length - 1 - x ∉ S.top) := by
  let t := S.top.length + S.bot.length
  constructor
  · intro h
    have hf : Fits t S := fixedFits hs h
    have ht := totalD hs hf
    have e : D t S = S := eqOfEqv (eqvTrans (eqvFixed hf) h) (by
      change (D t S).top.length + (D t S).bot.length + t = 2 * t at ht
      change (D t S).top.length + (D t S).bot.length = t
      omega)
    refine ⟨hf.1, hf.2, fun x hx => ?_⟩
    have hb : C t S.top = S.bot := congrArg LusztigSymbol.bot e
    have hm := memC (N := t) (A := S.top) (x := x)
    rw [hb] at hm
    exact hm.trans (and_iff_right hx)
  · rintro ⟨ht, hb, hr⟩
    have hf : Fits t S := ⟨ht, hb⟩
    have e : C t S.top = S.bot := by
      apply eqRow (incC _ _) hs.2
      intro x
      by_cases hx : x < t
      · simpa only [memC, hx, true_and] using (hr x hx).symm
      · simp [memC, hx, show x ∉ S.bot from fun h => hx (hb x h)]
    have e' : C t S.bot = S.top := by rw [← e, cTwice hs.1 ht]
    have h : D t S = S := congrArg₂ LusztigSymbol.mk e' e
    have hm := eqvFixed hf
    rw [h] at hm
    exact eqvSymm hm

lemma orderedRank (hs : IsValidSymbol S)
    (he : ShiftEquiv (dualSymbol S) S) :
    rank S - defect S ^ 2 / 4 = 2 * (rowToPartition S.top).sum := by
  rw [rankFormula hs, sumParts, sumParts]
  have he' := (classify (validD _ _) hs).mp (canonical S ▸ he)
  have e := congrArg List.sum he'.2.2
  have hh := (columns hs.1 (fitsCanonical S).1).2.2
  simp only [D, sumParts] at e
  omega

lemma unordered (hs : IsValidSymbol S) :
    UnorderedShiftEquiv (dualSymbol S) S ↔
      rowToPartition S.bot = conjPartition (rowToPartition S.top) ∨
      (S.top.length = S.bot.length ∧
        conjPartition (rowToPartition S.top) = rowToPartition S.top ∧
        conjPartition (rowToPartition S.bot) = rowToPartition S.bot) := by
  rw [UnorderedShiftEquiv, ordered hs, canonical]
  have hv : IsValidSymbol (swapRows S) := ⟨hs.2, hs.1⟩
  rw [classify (validD _ _) hv, (defectD hs (fitsCanonical S)).1]
  obtain ⟨h₁, h₂⟩ := dParts hs (fitsCanonical S)
  rw [h₁, h₂]
  change (_ ∨ (signedDefect S = signedDefect (swapRows S) ∧
    conjPartition (rowToPartition S.bot) = rowToPartition S.bot ∧
    conjPartition (rowToPartition S.top) = rowToPartition S.top)) ↔ _
  have e : signedDefect S = signedDefect (swapRows S) ↔ S.top.length = S.bot.length := by
    simp only [signedDefect, swapRows]
    omega
  rw [e]
  tauto

lemma cNil (N : ℕ) : C N [] = List.range N := by
  simp [C]

lemma cRange (N : ℕ) : C N (List.range N) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro x hx
  obtain ⟨h, hm⟩ := memC.mp hx
  exact hm (List.mem_range.mpr (by omega))

lemma familyTriv (n : ℕ) :
    let triv : LusztigSymbol := ⟨[n], []⟩
    let stein : LusztigSymbol := ⟨List.range (n + 1), (List.range n).map (· + 1)⟩
    IsValidSymbol triv ∧ IsValidSymbol stein ∧ dualSymbol triv = stein ∧
      rank triv = n ∧ defect triv = 1 ∧ rank stein = n ∧ defect stein = 1 := by
  dsimp only
  let T : LusztigSymbol := ⟨[n], []⟩
  let U : LusztigSymbol := ⟨List.range (n + 1), (List.range n).map (· + 1)⟩
  have hv : IsValidSymbol T := by simp [T, IsValidSymbol]
  have hm : symbolMax T = n := by simp [T, symbolMax]
  have hfit : Fits (n + 1) T := by rw [← hm]; exact fitsCanonical T
  have he : D (n + 1) T = U := by
    have h := cAppend (N := n) (A := [])
    simp only [List.nil_append, cNil] at h
    simp [D, T, U, cNil, h, up]
  change IsValidSymbol T ∧ IsValidSymbol U ∧ dualSymbol T = U ∧
    rank T = n ∧ defect T = 1 ∧ rank U = n ∧ defect U = 1
  have hr : rank T = n := by simp [rank, T]
  have hd : defect T = 1 := by simp [defect, T]
  refine ⟨hv, he ▸ validD (n + 1) T, ?_, hr, hd, ?_, ?_⟩
  · rw [canonical, hm, he]
  · rw [← he, rankD hv hfit, hr]
  · rw [← he, (defectD hv hfit).2, hd]

lemma familyCusp (d : ℕ) :
    let S : LusztigSymbol := ⟨List.range d, []⟩
    IsValidSymbol S ∧ rank S = d ^ 2 / 4 ∧ defect S = d ∧ ShiftEquiv (dualSymbol S) S := by
  let S : LusztigSymbol := ⟨List.range d, []⟩
  change IsValidSymbol S ∧ rank S = d ^ 2 / 4 ∧ defect S = d ∧ ShiftEquiv (dualSymbol S) S
  have hf : Fits d S := by simp [Fits, Bdd, S]
  have h : D d S = S := by simp [D, S, cNil, cRange]
  have hm := eqvFixed hf
  rw [h] at hm
  refine ⟨⟨List.pairwise_lt_range, List.Pairwise.nil⟩, ?_, ?_, eqvSymm hm⟩
  · have hb := rankBase (a := d) (b := 0) (Nat.zero_le d)
    change tri d + 0 = (d + 0 - 1)^2 / 4 + (d - 0)^2 / 4 at hb
    simp only [rank, S, List.sum_nil, List.length_range, List.length_nil, Nat.add_zero]
    simp only [tri, Nat.add_zero, Nat.sub_zero] at hb
    omega
  · simp [defect, S]

end OMA.Mo420846
open OMA.S_mo_420846 OMA.Mo420846 in
theorem OMA.solution : type_of% @OMA.S_mo_420846.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro S _ M h
    have hf := (fitsMax M S).mpr h
    exact ⟨validD (M + 1) S, dEqv hf⟩
  · exact fun _ _ _ _ h => dRespects h
  · exact fun _ h => dualTwice h
  · intro S hs
    rw [canonical]
    have hf := fitsCanonical S
    exact ⟨(defectD hs hf).1, (defectD hs hf).2, rankD hs hf,
      fun d _ => hookCount hs hf d, fun d _ => cohookCount hs hf d⟩
  · intro S hs
    rw [canonical]
    have h := dParts hs (fitsCanonical S)
    exact ⟨h.1, h.2, rankFormula hs⟩
  · exact fun _ _ hs ht => classify hs ht
  · exact fun _ hs => ⟨ordered hs, reflected hs, orderedRank hs⟩
  · exact fun _ hs => unordered hs
  · exact fun n _ => familyTriv n
  · exact familyCusp
