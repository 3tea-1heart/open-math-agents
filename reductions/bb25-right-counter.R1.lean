import OMAStatements.S_bb25_right_counter
import Mathlib

-- Credit: @bigdegenenergy
-- Stack alphabets adapted from the DeepMind Cryptids BB25 reduction for holdout 20.
open OMA.S_bb25_right_counter

namespace OMA.R_bb25_right_counter_R1

-- Left codes none, some false, some true stand for symbols 1, 2, 3.
-- The same right codes stand for symbols 2, 3, 4.
-- The B case with two adjacent threes makes four machine steps in one rule.
def H1 : Prop :=
  let Triple := State × List (Option Bool) × List (Option Bool)
  let rec a : List (Option Bool) → List (Option Bool) → Triple
    | [], r => (.B, [none], r)
    | none :: l, r => (.A, some false :: l, r)
    | some false :: l, r => a l (some false :: r)
    | some true :: l, r => a l (some true :: r)
  let rec b : List (Option Bool) → List (Option Bool) → Option Triple
    | [], r => some (.B, [none], none :: r)
    | none :: _, _ => none
    | some false :: l, r => b l (some false :: r)
    | some true :: l, r => some (.A, none :: l, r)
  let rec go : State → List (Option Bool) → List (Option Bool) → Option Triple
    | .A, l, [] => some (.B, none :: l, [])
    | .A, l, none :: r => some (a l (some false :: r))
    | .A, l, some false :: r => some (a l (some true :: r))
    | .A, l, some true :: r => go .B (some false :: l) r
    | .B, l, [] => some (a l [none])
    | .B, l, none :: r => b l (some false :: r)
    | .B, l, some false :: some false :: r => go .B (some false :: some false :: l) r
    | .B, l, some false :: r => go .A (none :: l) r
    | .B, l, some true :: r => go .A (some true :: l) r
  let encode (s : Triple) : Cfg :=
    let l := s.2.1.map fun | none => .s1 | some false => .s2 | some true => .s3
    let r := s.2.2.map fun | none => .s2 | some false => .s3 | some true => .s4
    ⟨s.1, l, r.headD .s0, r.tail⟩
  ∀ s : Triple, ∃ n : ℕ, 0 < n ∧
    ((fun c : Option Cfg => c.bind step)^[n]) (some (encode s)) =
      (go s.1 s.2.1 s.2.2).map encode

-- The open step uses two structural scans of ternary lists per round.
-- The only failure occurs when the B return scan skips twos and finds a one.
-- This removes head positions, blank cells and intermediate bouncer states.
def H2 : Prop :=
  let Triple := State × List (Option Bool) × List (Option Bool)
  let rec a : List (Option Bool) → List (Option Bool) → Triple
    | [], r => (.B, [none], r)
    | none :: l, r => (.A, some false :: l, r)
    | some false :: l, r => a l (some false :: r)
    | some true :: l, r => a l (some true :: r)
  let rec b : List (Option Bool) → List (Option Bool) → Option Triple
    | [], r => some (.B, [none], none :: r)
    | none :: _, _ => none
    | some false :: l, r => b l (some false :: r)
    | some true :: l, r => some (.A, none :: l, r)
  let rec go : State → List (Option Bool) → List (Option Bool) → Option Triple
    | .A, l, [] => some (.B, none :: l, [])
    | .A, l, none :: r => some (a l (some false :: r))
    | .A, l, some false :: r => some (a l (some true :: r))
    | .A, l, some true :: r => go .B (some false :: l) r
    | .B, l, [] => some (a l [none])
    | .B, l, none :: r => b l (some false :: r)
    | .B, l, some false :: some false :: r => go .B (some false :: some false :: l) r
    | .B, l, some false :: r => go .A (none :: l) r
    | .B, l, some true :: r => go .A (some true :: l) r
  ∀ n : ℕ, ((fun s : Option Triple =>
    s.bind fun (q, l, r) => go q l r)^[n]) (some (.A, [], [])) ≠ none

theorem step_iterate_blank (n : ℕ) :
    ((fun c : Option Cfg => c.bind step)^[n]) (run 0) = run n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih]; rfl

private theorem step_iterate_none (n : ℕ) :
    ((fun c : Option Cfg => c.bind step)^[n]) none = none := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih]; rfl

private theorem liftRounds {α : Type} (encode : α → Cfg) (init : α)
    (next : α → Option α) (hinit : run 0 = some (encode init))
    (hsound : ∀ s : α, ∃ n : ℕ, 0 < n ∧
      ((fun c : Option Cfg => c.bind step)^[n]) (some (encode s)) = (next s).map encode)
    (hsafe : ∀ k : ℕ, ((fun c : Option α => c.bind next)^[k]) (some init) ≠ none) :
    ∀ n : ℕ, run n ≠ none := by
  let rounds (k : ℕ) := ((fun c : Option α => c.bind next)^[k]) (some init)
  have reaches : ∀ k : ℕ, ∃ t : ℕ, k ≤ t ∧ run t = (rounds k).map encode := by
    intro k
    induction k with
    | zero => exact ⟨0, Nat.le_refl _, hinit⟩
    | succ k ih =>
      obtain ⟨t, ht, heq⟩ := ih
      cases hr : rounds k with
      | none => exact False.elim (hsafe k hr)
      | some s =>
        obtain ⟨n, hn, hnext⟩ := hsound s
        refine ⟨n + t, by omega, ?_⟩
        rw [← step_iterate_blank, Function.iterate_add_apply, step_iterate_blank, heq, hr]
        rw [show rounds (k + 1) = (rounds k).bind next by
          exact Function.iterate_succ_apply' (fun c : Option α => c.bind next) k (some init), hr]
        exact hnext
  intro n hhalt
  obtain ⟨t, ht, heq⟩ := reaches n
  have hrun : run t = none := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
    rw [Nat.add_comm, ← step_iterate_blank, Function.iterate_add_apply,
      step_iterate_blank, hhalt, step_iterate_none]
  cases hr : rounds n with
  | none => exact hsafe n hr
  | some s => simp [hr, hrun] at heq

private theorem sweepA_eq (l r : List (Option Bool)) :
    H1.a l r = H2.a l r := by
  induction l generalizing r with
  | nil => rfl
  | cons x l ih =>
    cases x with
    | none => rfl
    | some x =>
      cases x <;> first | rfl | apply ih

private theorem sweepB_eq (l r : List (Option Bool)) :
    H1.b l r = H2.b l r := by
  induction l generalizing r with
  | nil => rfl
  | cons x l ih =>
    cases x with
    | none => rfl
    | some x =>
      cases x <;> first | rfl | apply ih

private theorem round_eq (q : State) (l r : List (Option Bool)) :
    H1.go q l r = H2.go q l r := by
  induction r using List.twoStepInduction generalizing q l with
  | nil =>
    cases q
    · rfl
    · exact congrArg some (sweepA_eq l [none])
  | singleton x =>
    cases q <;> cases x <;> try (rename_i x; cases x)
    all_goals
      first
      | rfl
      | exact congrArg some (sweepA_eq l [some false])
      | exact congrArg some (sweepA_eq l [some true])
      | exact congrArg some (sweepA_eq (some false :: l) [none])
      | exact sweepB_eq l [some false]
  | cons_cons x y r ih2 ih1 =>
    cases q <;> cases x <;> try (rename_i x; cases x)
    · exact congrArg some (sweepA_eq l (some false :: y :: r))
    · exact congrArg some (sweepA_eq l (some true :: y :: r))
    · exact ih1 y .B (some false :: l)
    · exact sweepB_eq l (some false :: y :: r)
    · cases y
      · exact ih1 none .A (none :: l)
      · rename_i y
        cases y
        · exact ih2 .B (some false :: some false :: l)
        · exact ih1 (some true) .A (none :: l)
    · exact ih1 y .A (some true :: l)

theorem main : H1 → H2 → type_of% @OMA.S_bb25_right_counter.main := by
  intro hsound hsafe
  refine liftRounds _ (State.A, [], []) _ rfl hsound ?_
  unfold H2 at hsafe
  simpa only [round_eq] using hsafe

end OMA.R_bb25_right_counter_R1
