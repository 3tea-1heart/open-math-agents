import OMAStatements.S_bb25_peculiar_pattern
import Mathlib

namespace OMA.R_bb25_peculiar_pattern_R1
open OMA.S_bb25_peculiar_pattern
open State Symbol

def H1 : Prop := ∀ (n : ℕ) (l r : List Symbol),
  run n = some ⟨A, l, s0, s2 :: r⟩ →
  ∃ k : ℕ, ∃ t : List Symbol, r = List.replicate k s2 ++ s1 :: t

def H2 : Prop := ∀ (n : ℕ) (l r : List Symbol),
  run n = some ⟨A, l, s1, s2 :: r⟩ →
  ∃ k : ℕ, ∃ t : List Symbol, r = List.replicate k s2 ++ s1 :: t

theorem main : H1 → H2 → type_of% @OMA.S_bb25_peculiar_pattern.main := by
  intro hz ho
  let safe (r : List Symbol) := ∃ k : ℕ, ∃ t : List Symbol,
    r = List.replicate k s2 ++ s1 :: t
  have inv (n : ℕ) : ∃ (q : State) (l : List Symbol) (h : Symbol) (r : List Symbol),
      run n = some ⟨q, l, h, r⟩ ∧ s0 ∉ l ∧ s4 ∉ r ∧
      (q = B → h ≠ s4 ∧ (h = s0 → l.headD s0 ≠ s4) ∧ (h = s2 → safe r)) := by
    induction n with
    | zero => exact ⟨A, [], s0, [], rfl, by simp, by simp, by simp⟩
    | succ n ih =>
      obtain ⟨q, l, h, r, old, hl, hr, hb⟩ := ih
      have nxt : run (n+1) = step ⟨q,l,h,r⟩ := by rw [run, old] <;> rfl
      have tl : s0 ∉ l.tail := fun u => hl (List.mem_of_mem_tail u)
      have tr : s4 ∉ r.tail := fun u => hr (List.mem_of_mem_tail u)
      have hd : r.headD s0 ≠ s4 := by
        cases r with
        | nil => simp
        | cons a t => exact fun e => hr (List.mem_cons.mpr (Or.inl e.symm))
      rw [nxt]
      cases q with
      | A =>
        cases h with
        | s0 =>
          refine ⟨B, s1 :: l, r.headD s0, r.tail, rfl, by simp [hl], tr,
            fun _ => ⟨hd, by simp, ?_⟩⟩
          cases r with
          | nil => simp
          | cons a t =>
            intro e
            change a = s2 at e
            subst a
            exact hz n l t old
        | s1 =>
          refine ⟨B, s3 :: l, r.headD s0, r.tail, rfl, by simp [hl], tr,
            fun _ => ⟨hd, by simp, ?_⟩⟩
          cases r with
          | nil => simp
          | cons a t =>
            intro e
            change a = s2 at e
            subst a
            exact ho n l t old
        | s2 => exact ⟨A, l.tail, l.headD s0, s1 :: r, rfl, tl, by simp [hr], by simp⟩
        | s3 => exact ⟨A, l.tail, l.headD s0, s2 :: r, rfl, tl, by simp [hr], by simp⟩
        | s4 => exact ⟨A, s3 :: l, r.headD s0, r.tail, rfl, by simp [hl], tr, by simp⟩
      | B =>
        obtain ⟨ne, front, block⟩ := hb rfl
        cases h with
        | s0 =>
          refine ⟨B, l.tail, l.headD s0, s1 :: r, rfl, tl, by simp [hr],
            fun _ => ⟨front rfl, ?_, fun _ => ⟨0, r, rfl⟩⟩⟩
          cases l with
          | nil => simp
          | cons a t =>
            intro e
            exact (hl (List.mem_cons.mpr (Or.inl (Eq.symm (show a = s0 from e))))).elim
        | s1 => exact ⟨A, s2 :: l, r.headD s0, r.tail, rfl, by simp [hl], tr, by simp⟩
        | s2 =>
          refine ⟨B, s4 :: l, r.headD s0, r.tail, rfl, by simp [hl], tr,
            fun _ => ⟨hd, ?_⟩⟩
          obtain ⟨k, t, e⟩ := block rfl
          rw [e]
          cases k with
          | zero => simp
          | succ k =>
            rw [List.replicate_succ, List.cons_append]
            exact ⟨by simp, fun _ => ⟨k, t, rfl⟩⟩
        | s3 => exact ⟨A, l.tail, l.headD s0, s0 :: r, rfl, tl, by simp [hr], by simp⟩
        | s4 => exact (ne rfl).elim
  intro n
  obtain ⟨q,l,h,r,e,_⟩ := inv n
  rw [e]
  exact Option.some_ne_none _

end OMA.R_bb25_peculiar_pattern_R1
