import OMAStatements.S_bb25_mixed_base

-- Reduction bb25-mixed-base.R1 of BB(2,5): does a counter in mixed base 2 and 3 that overflows irregularly ever halt?
-- Credit: @Pampasgras
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- Idea: cells right of the head never hold 3 (every left move writes 2, 4, 1 or 0), so B can only scan a 3
-- after A scanned a 3 and moved left. If every 3 on the tape has a 0 on its left, that never happens.
-- That property can only break when A scans 0 with a 1 on its right (then B writes 3 next to that 1),
-- and the three hypotheses below exclude the only three ways to reach that situation.

namespace OMA.R_bb25_mixed_base_R1
open OMA.S_bb25_mixed_base
open State Symbol

/-- State A never scans 3 while the cell two to its left holds 0. -/
def H1 : Prop := ∀ (n : ℕ) (l r : List Symbol),
  run n = some ⟨A, l, s3, r⟩ → l.tail.headD s0 ≠ s0

/-- State A never scans 2 while the cell to its right holds 0. -/
def H2 : Prop := ∀ (n : ℕ) (l r : List Symbol),
  run n = some ⟨A, l, s2, r⟩ → r.headD s0 ≠ s0

/-- A right move into state A (from A on 4, B on 1, B on 2) never lands on 0 followed by 1. -/
def H3 : Prop := ∀ (n : ℕ) (q : State) (l : List Symbol) (h : Symbol) (r : List Symbol),
  run n = some ⟨q, l, h, s0 :: s1 :: r⟩ → (q = A → h ≠ s4) ∧ (q = B → h ≠ s1 ∧ h ≠ s2)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_bb25_mixed_base.main := by
  intro h1 h2 h3
  -- every 3 left of the head has a 0 on its left
  have push (b : Symbol) (l : List Symbol)
      (hl : ∀ u v : List Symbol, l = u ++ s3 :: v → v.headD s0 = s0)
      (hb : b = s3 → l.headD s0 = s0) :
      ∀ u v : List Symbol, b :: l = u ++ s3 :: v → v.headD s0 = s0 := by
    intro u v e
    cases u with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      exact hb rfl
    | cons c u =>
      simp only [List.cons_append, List.cons.injEq] at e
      exact hl u v e.2
  have pop (l : List Symbol)
      (hl : ∀ u v : List Symbol, l = u ++ s3 :: v → v.headD s0 = s0) :
      (∀ u v : List Symbol, l.tail = u ++ s3 :: v → v.headD s0 = s0) ∧
      (l.headD s0 = s3 → l.tail.headD s0 = s0) := by
    cases l with
    | nil => exact ⟨hl, by simp⟩
    | cons a t =>
      refine ⟨fun u v e => hl (a :: u) v (by simp only [List.tail_cons] at e; rw [e]; rfl), fun ha => ?_⟩
      simp only [List.headD_cons] at ha
      subst ha
      exact hl [] t (by simp)
  have inv (n : ℕ) : ∃ q l h r, run n = some ⟨q, l, h, r⟩ ∧
      s3 ∉ r ∧ (∀ u v : List Symbol, l = u ++ s3 :: v → v.headD s0 = s0) ∧
      (h = s3 → l.headD s0 = s0) ∧ (q = B → h = s1 → l.headD s0 = s0) ∧
      (q = B → h ≠ s3) ∧ (q = A → h = s0 → r.headD s0 ≠ s1) ∧
      (q = B → h = s0 → l.headD s0 ≠ s0) := by
    induction n with
    | zero =>
      refine ⟨A, [], s0, [], rfl, by simp, fun u v e => ?_, by simp, by simp, by simp, by simp, by simp⟩
      simp at e
    | succ n ih =>
      obtain ⟨q, l, h, r, hr, i1, ig, i3, ik, il, im, iN⟩ := ih
      have e : run (n + 1) = step ⟨q, l, h, r⟩ := by rw [run, hr]; rfl
      rw [e]
      have hd : r.headD s0 ≠ s3 := by
        intro hh
        apply i1
        cases r with
        | nil => simp at hh
        | cons a t => simp only [List.headD_cons] at hh; simp [hh]
      have tl : s3 ∉ r.tail := fun hm => i1 (List.mem_of_mem_tail hm)
      have right3 : r.headD s0 = s0 → r.tail.headD s0 = s1 →
          (q = A → h ≠ s4) ∧ (q = B → h ≠ s1 ∧ h ≠ s2) := by
        intro e0 e1
        rcases r with _ | ⟨a, _ | ⟨b, t⟩⟩
        · simp at e1
        · simp at e1
        · simp only [List.headD_cons, List.tail_cons] at e0 e1
          subst e0
          subst e1
          exact h3 n q l h t hr
      have pl := pop l ig
      rcases q with _ | _ <;> rcases h with _ | _ | _ | _ | _
      · -- A 0 : 1 R B
        refine ⟨B, s1 :: l, r.headD s0, r.tail, rfl, tl, push s1 l ig (by simp),
          fun e => absurd e hd, fun _ e => absurd e (im rfl rfl), fun _ => hd, by simp, by simp⟩
      · -- A 1 : 2 L A
        exact ⟨A, l.tail, l.headD s0, s2 :: r, rfl, by simp [i1], pl.1, pl.2, by simp, by simp,
          by simp, by simp⟩
      · -- A 2 : 0 R B
        exact ⟨B, s0 :: l, r.headD s0, r.tail, rfl, tl, push s0 l ig (by simp),
          fun e => absurd e hd, by simp, fun _ => hd, by simp,
          fun _ e => absurd e (h2 n l r hr)⟩
      · -- A 3 : 4 L B
        have hl0 : l.headD s0 = s0 := i3 rfl
        refine ⟨B, l.tail, l.headD s0, s4 :: r, rfl, by simp [i1], pl.1, ?_, ?_, ?_, by simp,
          fun _ _ => h1 n l r hr⟩
        · rw [hl0]; simp
        · rw [hl0]; simp
        · rw [hl0]; simp
      · -- A 4 : 1 R A
        exact ⟨A, s1 :: l, r.headD s0, r.tail, rfl, tl, push s1 l ig (by simp),
          fun e => absurd e hd, by simp, by simp, fun _ e0 e1 => (right3 e0 e1).1 rfl rfl, by simp⟩
      · -- B 0 : 1 L A
        exact ⟨A, l.tail, l.headD s0, s1 :: r, rfl, by simp [i1], pl.1, pl.2, by simp, by simp,
          fun _ e => absurd e (iN rfl rfl), by simp⟩
      · -- B 1 : 3 R A
        exact ⟨A, s3 :: l, r.headD s0, r.tail, rfl, tl, push s3 l ig (fun _ => ik rfl rfl),
          fun e => absurd e hd, by simp, by simp, fun _ e0 e1 => ((right3 e0 e1).2 rfl).1 rfl,
          by simp⟩
      · -- B 2 : 1 R A
        exact ⟨A, s1 :: l, r.headD s0, r.tail, rfl, tl, push s1 l ig (by simp),
          fun e => absurd e hd, by simp, by simp, fun _ e0 e1 => ((right3 e0 e1).2 rfl).2 rfl,
          by simp⟩
      · -- B 3 : halt, excluded
        exact absurd rfl (il rfl)
      · -- B 4 : 0 L A
        exact ⟨A, l.tail, l.headD s0, s0 :: r, rfl, by simp [i1], pl.1, pl.2, by simp, by simp,
          by simp, by simp⟩
  intro n
  obtain ⟨q, l, h, r, hc, _⟩ := inv n
  rw [hc]
  exact Option.some_ne_none _

end OMA.R_bb25_mixed_base_R1
