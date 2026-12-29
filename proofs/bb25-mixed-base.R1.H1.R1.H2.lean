import OMAReductions.R_bb25_mixed_base_R1_H1_R1
import Mathlib.Tactic.IntervalCases

-- Step bb25-mixed-base.R1.H1.R1.H2: state A never reads 4 with exactly 2 2 1 left on its right.
-- Credit: @Pampasgras
-- Idea: follow only the last four written cells. Whatever the rest of the tape does, and in whichever state the
-- head comes back, these cells take finitely many values (found by an exhaustive search), and 4 2 2 1 is not one.

namespace OMA.P_bb25_mixed_base_R1_H1_R1_H2
open OMA.S_bb25_mixed_base
open State Symbol

/-- The possible last four cells of the tape while the head is to the left of them. -/
inductive Out : List Symbol → Prop
  | e0 : Out [s1, s4, s2, s1]
  | e1 : Out [s2, s1, s2, s1]
  | e2 : Out [s2, s2, s2, s1]
  | e3 : Out [s2, s4, s2, s1]
  | cons (x : Symbol) {t : List Symbol} : Out t → Out (x :: t)

/-- The head is left of the last four cells, or on one of them in one of the listed ways. -/
inductive Good : Cfg → Prop
  | i0 (l : List Symbol) : Good ⟨A, l, s0, [s0, s2, s1]⟩
  | i1 (l : List Symbol) : Good ⟨A, l, s1, [s1, s2, s1]⟩
  | i2 (l : List Symbol) : Good ⟨A, l, s1, [s2, s2, s1]⟩
  | i3 (l : List Symbol) : Good ⟨A, l, s1, [s4, s2, s1]⟩
  | i4 (l : List Symbol) : Good ⟨A, l, s2, [s1, s2, s1]⟩
  | i5 (l : List Symbol) : Good ⟨A, l, s2, [s2, s2, s1]⟩
  | i6 (l : List Symbol) : Good ⟨A, l, s2, [s4, s2, s1]⟩
  | i7 (l : List Symbol) : Good ⟨B, l, s0, [s4, s2, s1]⟩
  | i8 (l : List Symbol) : Good ⟨B, l, s1, [s4, s2, s1]⟩
  | i9 (l : List Symbol) : Good ⟨B, l, s2, [s1, s2, s1]⟩
  | i10 (l : List Symbol) : Good ⟨B, l, s2, [s2, s2, s1]⟩
  | i11 (l : List Symbol) : Good ⟨B, l, s2, [s4, s2, s1]⟩
  | i12 (l : List Symbol) : Good ⟨A, s0 :: l, s3, [s2, s1]⟩
  | i13 (l : List Symbol) : Good ⟨A, s1 :: l, s0, [s2, s2]⟩
  | i14 (l : List Symbol) : Good ⟨A, s1 :: l, s1, [s2, s1]⟩
  | i15 (l : List Symbol) : Good ⟨A, s1 :: l, s2, [s2, s1]⟩
  | i16 (l : List Symbol) : Good ⟨A, s1 :: l, s3, [s2, s1]⟩
  | i17 (l : List Symbol) : Good ⟨A, s1 :: l, s4, [s2, s1]⟩
  | i18 (l : List Symbol) : Good ⟨A, s3 :: l, s4, [s2, s1]⟩
  | i19 (l : List Symbol) : Good ⟨B, s0 :: l, s1, [s2, s1]⟩
  | i20 (l : List Symbol) : Good ⟨B, s0 :: l, s2, [s2, s1]⟩
  | i21 (l : List Symbol) : Good ⟨B, s0 :: l, s4, [s2, s1]⟩
  | i22 (l : List Symbol) : Good ⟨B, s1 :: l, s0, [s2, s1]⟩
  | i23 (l : List Symbol) : Good ⟨A, s1 :: s0 :: l, s2, [s1]⟩
  | i24 (l : List Symbol) : Good ⟨A, s3 :: s0 :: l, s1, [s1]⟩
  | i25 (l : List Symbol) : Good ⟨A, s3 :: s0 :: l, s2, [s1]⟩
  | i26 (l : List Symbol) : Good ⟨A, s0 :: s1 :: l, s1, [s2]⟩
  | i27 (l : List Symbol) : Good ⟨A, s1 :: s1 :: l, s0, [s1]⟩
  | i28 (l : List Symbol) : Good ⟨A, s1 :: s1 :: l, s2, [s1]⟩
  | i29 (l : List Symbol) : Good ⟨A, s3 :: s1 :: l, s1, [s1]⟩
  | i30 (l : List Symbol) : Good ⟨A, s1 :: s3 :: l, s2, [s1]⟩
  | i31 (l : List Symbol) : Good ⟨B, s0 :: s1 :: l, s2, [s1]⟩
  | i32 (l : List Symbol) : Good ⟨B, s1 :: s1 :: l, s2, [s2]⟩
  | i33 (l : List Symbol) : Good ⟨A, s1 :: s0 :: s1 :: l, s1, []⟩
  | i34 (l : List Symbol) : Good ⟨A, s3 :: s0 :: s1 :: l, s0, []⟩
  | i35 (l : List Symbol) : Good ⟨A, s1 :: s1 :: s1 :: l, s2, []⟩
  | i36 (l : List Symbol) : Good ⟨A, s3 :: s1 :: s1 :: l, s0, []⟩
  | i37 (l : List Symbol) : Good ⟨A, s3 :: s0 :: s3 :: l, s0, []⟩
  | i38 (l : List Symbol) : Good ⟨B, s0 :: s1 :: s0 :: l, s1, []⟩
  | i39 (l : List Symbol) : Good ⟨B, s0 :: s3 :: s0 :: l, s1, []⟩
  | i40 (l : List Symbol) : Good ⟨B, s1 :: s3 :: s0 :: l, s0, []⟩
  | i41 (l : List Symbol) : Good ⟨B, s0 :: s1 :: s1 :: l, s0, []⟩
  | i42 (l : List Symbol) : Good ⟨B, s0 :: s1 :: s1 :: l, s1, []⟩
  | i43 (l : List Symbol) : Good ⟨B, s1 :: s1 :: s1 :: l, s1, []⟩
  | i44 (l : List Symbol) : Good ⟨B, s1 :: s3 :: s1 :: l, s0, []⟩
  | i45 (l : List Symbol) : Good ⟨B, s0 :: s1 :: s3 :: l, s1, []⟩
  | out (q : State) (l : List Symbol) (h : Symbol) {r : List Symbol} : Out r → Good ⟨q, l, h, r⟩

theorem right (q : State) (l : List Symbol) {r : List Symbol} (hr : Out r) :
    Good ⟨q, l, r.headD s0, r.tail⟩ := by
  cases hr with
  | cons x ht => exact Good.out q l x ht
  | _ => cases q <;> constructor

theorem good_step {c d : Cfg} (hc : Good c) (hs : step c = some d) : Good d := by
  cases hc with
  | out q l h hr =>
    cases q <;> cases h <;> simp only [step, table, Option.some.injEq, reduceCtorEq] at hs <;> subst hs <;>
      first
        | exact right _ _ hr
        | exact Good.out _ _ _ (Out.cons _ hr)
  | _ =>
    simp only [step, table, Option.some.injEq] at hs
    subst hs
    first
      | exact Good.out _ _ _ .e0
      | exact Good.out _ _ _ .e1
      | exact Good.out _ _ _ .e2
      | exact Good.out _ _ _ .e3
      | constructor

theorem good_run (n : ℕ) : ∀ c, run (24 + n) = some c → Good c := by
  induction n with
  | zero =>
    intro c hc
    have h0 : run 24 = some ⟨B, [s1, s1, s1, s1], s0, [s4, s2, s1]⟩ := rfl
    rw [Nat.add_zero, h0] at hc
    cases hc
    constructor
  | succ n ih =>
    intro c hc
    rw [← Nat.add_assoc, run, Option.bind_eq_some_iff] at hc
    obtain ⟨b, hb, hs⟩ := hc
    exact good_step (ih b hb) hs

theorem out_ne {r : List Symbol} (hr : Out r) : r ≠ [s2, s2, s1] := by
  rintro rfl
  cases hr with
  | cons _ h => cases h with
    | cons _ h => cases h with
      | cons _ h => cases h

end OMA.P_bb25_mixed_base_R1_H1_R1_H2

open OMA.S_bb25_mixed_base OMA.P_bb25_mixed_base_R1_H1_R1_H2 State Symbol in
theorem OMA.solution : OMA.R_bb25_mixed_base_R1_H1_R1.H2 := by
  intro n l h
  by_cases p : n < 24
  · interval_cases n <;> simp [run, step, table] at h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt p)
    cases good_run k _ h with
    | out _ _ _ hr => exact out_ne hr rfl

