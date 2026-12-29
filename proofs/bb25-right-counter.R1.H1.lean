import OMAReductions.R_bb25_right_counter_R1
import Mathlib

-- Step H1 of reduction bb25-right-counter.R1 (reduction by @bigdegenenergy).
-- Written by Claude Code (Claude Opus) agents.

namespace OMA.BB25RC
open OMA.S_bb25_right_counter OMA.R_bb25_right_counter_R1

def Lc (l : List (Option Bool)) : List Symbol :=
  l.map fun | none => .s1 | some false => .s2 | some true => .s3
def Rc (r : List (Option Bool)) : List Symbol :=
  r.map fun | none => .s2 | some false => .s3 | some true => .s4
def enc (s : State × List (Option Bool) × List (Option Bool)) : Cfg :=
  ⟨s.1, Lc s.2.1, (Rc s.2.2).headD .s0, (Rc s.2.2).tail⟩

def Reach (c : Cfg) (d : Option Cfg) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ((fun c : Option Cfg => c.bind step)^[n]) (some c) = d

theorem iter_none (n : ℕ) : ((fun c : Option Cfg => c.bind step)^[n]) none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih]; rfl

theorem reach_step {c c' : Cfg} (h : step c = some c') : Reach c (some c') :=
  ⟨1, Nat.one_pos, by simp [h]⟩

theorem reach_halt {c : Cfg} (h : step c = none) : Reach c none :=
  ⟨1, Nat.one_pos, by simp [h]⟩

theorem reach_trans {c c' : Cfg} {d : Option Cfg} (h1 : Reach c (some c')) (h2 : Reach c' d) :
    Reach c d := by
  obtain ⟨n, hn, e⟩ := h1
  obtain ⟨m, hm, e2⟩ := h2
  exact ⟨m + n, by omega, by rw [Function.iterate_add_apply, e, e2]⟩

theorem reach_st {c c' : Cfg} {d : Option Cfg} (h : step c = some c') (h2 : Reach c' d) :
    Reach c d := reach_trans (reach_step h) h2

theorem sweepA (l r : List (Option Bool)) :
    Reach ⟨.A, (Lc l).tail, (Lc l).headD .s0, Rc r⟩ (some (enc (H1.a l r))) := by
  induction l generalizing r with
  | nil => exact reach_step rfl
  | cons x l ih =>
    rcases x with _ | _ | _
    · exact reach_step rfl
    · exact reach_st (by rfl) (ih (some false :: r))
    · exact reach_st (by rfl) (ih (some true :: r))

theorem sweepB (l r : List (Option Bool)) :
    Reach ⟨.B, (Lc l).tail, (Lc l).headD .s0, Rc r⟩ ((H1.b l r).map enc) := by
  induction l generalizing r with
  | nil => exact reach_st (by rfl) (reach_step rfl)
  | cons x l ih =>
    rcases x with _ | _ | _
    · exact reach_halt rfl
    · exact reach_st (by rfl) (ih (some false :: r))
    · exact reach_step rfl

theorem go_nil (q : State) (l : List (Option Bool)) :
    Reach (enc (q, l, [])) ((H1.go q l []).map enc) := by
  cases q
  · exact reach_step rfl
  · exact reach_st (by rfl) (sweepA l [none])

theorem go_ok (r : List (Option Bool)) : ∀ (q : State) (l : List (Option Bool)),
    Reach (enc (q, l, r)) ((H1.go q l r).map enc) := by
  induction r using List.twoStepInduction with
  | nil => exact go_nil
  | singleton x =>
    intro q l
    cases q <;> rcases x with _ | _ | _
    · exact reach_st (by rfl) (sweepA l [some false])
    · exact reach_st (by rfl) (sweepA l [some true])
    · exact reach_st (by rfl) (go_nil .B (some false :: l))
    · exact reach_st (by rfl) (sweepB l [some false])
    · exact reach_st (by rfl) (go_nil .A (none :: l))
    · exact reach_st (by rfl) (go_nil .A (some true :: l))
  | cons_cons x y r ih2 ih1 =>
    intro q l
    cases q <;> rcases x with _ | _ | _
    · exact reach_st (by rfl) (sweepA l (some false :: y :: r))
    · exact reach_st (by rfl) (sweepA l (some true :: y :: r))
    · exact reach_st (by rfl) (ih1 y .B (some false :: l))
    · exact reach_st (by rfl) (sweepB l (some false :: y :: r))
    · rcases y with _ | _ | _
      · exact reach_st (by rfl) (ih1 none .A (none :: l))
      · exact reach_st (by rfl) (reach_st (by rfl) (reach_st (by rfl)
          (reach_st (by rfl) (ih2 .B (some false :: some false :: l)))))
      · exact reach_st (by rfl) (ih1 (some true) .A (none :: l))
    · exact reach_st (by rfl) (ih1 y .A (some true :: l))

end OMA.BB25RC

theorem OMA.solution : OMA.R_bb25_right_counter_R1.H1 := by
  intro s
  obtain ⟨q, l, r⟩ := s
  exact OMA.BB25RC.go_ok r q l
