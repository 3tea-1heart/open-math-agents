import OMAStatements.S_bb25_sideway_spikes
import Mathlib.Logic.Function.Iterate

/-!
# Closed-form milestone shift rules and parity reduction for BB(2,5) Sideway Spikes

From the blank tape, `bb25-sideway-spikes` (`1RB---4RB2RB4LA_2LB3LA3LB0RA0RB`) repeatedly visits
clean `{s2, s3}` milestone configurations of the form
`milestone k w := ⟨.A, [], .s0, .s3 :: (List.replicate k .s2 ++ w.map symOfBool)⟩`,
where `symOfBool false = .s2` and `symOfBool true = .s3`.

We prove **unconditionally** in Lean 4:
1. Exact multi-step simulation lemmas for `step` (`steps_eq_iterate`, `steps_add`, `run_add`,
   `run_ne_none_of_le`).
2. Sweeping helper rules:
   - `rule_B0_to_milestone`: state `B` sweeps left across `s0^a` to the boundary `s1`, returning
     to `milestone (a + 1)` in `a + 2` steps.
   - `rule_A22_run`: state `A` sweeps right across `s2^(2*m)`, writing `s0^(2*m)` on the left in
     `4*m` steps (`[A:2] 2 2 → 0 0 [A:2]`).
3. Three exact, unconditional closed-form milestone shift rules (holding for **every** suffix `w`):
   - `rule_even_10`: `milestone (2*m) (true :: false :: w) → milestone (2*m+1) (true :: true :: w)`
     in `6*m + 7` steps (`m ≥ 1`).
   - `rule_odd_110`: `milestone (2*m+1) (true :: true :: false :: w) → milestone (2*m+2) (true :: true :: true :: w)`
     in `6*m + 13` steps (`m ≥ 0`).
   - `rule_even_1110`: `milestone (2*m) (true :: true :: true :: false :: w) → milestone (2*m+1) (true :: false :: true :: true :: w)`
     in `6*m + 11` steps (`m ≥ 1`).
4. Direct execution from the blank tape to `milestone 6 [true, false, true, false, false, true, false]`
   at step `116`.

This reduces non-halting (`∀ n, run n ≠ none`) to two disjoint, reachability-guarded obligations
for the remaining prefixes:
- `H1`: reachable even milestones (`k = 2*m`, `m ≥ 3`) whose suffix does not match `10*` or `1110*`
  advance cleanly to some `milestone (2*m + 1) w'` in `s > 0` steps.
- `H2`: reachable odd milestones (`k = 2*m + 1`, `m ≥ 2`) whose suffix does not match `110*`
  advance cleanly to some `milestone (2*m + 2) w'` in `s > 0` steps.
-/

namespace OMA.R_bb25_sideway_spikes_R1

open OMA.S_bb25_sideway_spikes

/-- `H1`: every reachable even milestone (`m ≥ 3`) not handled by `rule_even_10` or
`rule_even_1110` advances cleanly to the next milestone. -/
def H1 : Prop :=
  ∀ m : ℕ, 3 ≤ m → ∀ w : List Bool,
    (∀ u, w ≠ true :: false :: u) →
    (∀ u, w ≠ true :: true :: true :: false :: u) →
    (∃ t : ℕ, run t = some ⟨.A, [], .s0, .s3 :: (List.replicate (2 * m) .s2 ++
      w.map fun b => if b then .s3 else .s2)⟩) →
    ∃ s : ℕ, 0 < s ∧ ∃ w' : List Bool,
      Nat.iterate (fun o => o.bind step) s
        (some ⟨.A, [], .s0, .s3 :: (List.replicate (2 * m) .s2 ++
          w.map fun b => if b then .s3 else .s2)⟩) =
      some ⟨.A, [], .s0, .s3 :: (List.replicate (2 * m + 1) .s2 ++
        w'.map fun b => if b then .s3 else .s2)⟩

/-- `H2`: every reachable odd milestone (`m ≥ 2`) not handled by `rule_odd_110`
advances cleanly to the next milestone. -/
def H2 : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∀ w : List Bool,
    (∀ u, w ≠ true :: true :: false :: u) →
    (∃ t : ℕ, run t = some ⟨.A, [], .s0, .s3 :: (List.replicate (2 * m + 1) .s2 ++
      w.map fun b => if b then .s3 else .s2)⟩) →
    ∃ s : ℕ, 0 < s ∧ ∃ w' : List Bool,
      Nat.iterate (fun o => o.bind step) s
        (some ⟨.A, [], .s0, .s3 :: (List.replicate (2 * m + 1) .s2 ++
          w.map fun b => if b then .s3 else .s2)⟩) =
      some ⟨.A, [], .s0, .s3 :: (List.replicate (2 * m + 2) .s2 ++
        w'.map fun b => if b then .s3 else .s2)⟩

section Helpers

private abbrev symOfBool (b : Bool) : Symbol := if b then .s3 else .s2

private abbrev milestone (k : ℕ) (w : List Bool) : Cfg :=
  ⟨.A, [], .s0, .s3 :: (List.replicate k .s2 ++ w.map symOfBool)⟩

private def steps : ℕ → Cfg → Option Cfg
  | 0, c => some c
  | n + 1, c => (step c).bind (steps n)

private lemma iterate_none (k : ℕ) : Nat.iterate (fun o => o.bind step) k none = none := by
  induction k with
  | zero => rfl
  | succ k ih => simp [Function.iterate_succ_apply, ih]

private lemma steps_eq_iterate (s : ℕ) (c : Cfg) :
    steps s c = Nat.iterate (fun o => o.bind step) s (some c) := by
  induction s generalizing c with
  | zero => rfl
  | succ s ih =>
    rw [steps, Function.iterate_succ_apply]
    cases hs : step c with
    | none => simp [hs, iterate_none]
    | some c' => simpa [hs] using ih c'

private lemma steps_add (a b : ℕ) (c : Cfg) :
    steps (a + b) c = (steps a c).bind (steps b) := by
  induction a generalizing c with
  | zero => simp [steps]
  | succ a ih =>
    rw [Nat.succ_add, steps]
    cases hs : step c with
    | none => simp [steps, hs]
    | some c' => simp [steps, hs, ih c']

private lemma run_add (t s : ℕ) :
    run (t + s) = (run t).bind (steps s) := by
  induction s generalizing t with
  | zero =>
    simp [steps]
  | succ s ih =>
    rw [Nat.add_succ, run, ih]
    cases run t with
    | none => simp
    | some c =>
      rw [Option.bind_some]
      have : steps (s + 1) c = (steps s c).bind step := by
        rw [steps_add]
        cases steps s c <;> simp [steps]
      simp [this]

private lemma run_ne_none_of_le {a b : ℕ} (hab : a ≤ b) (h : run b ≠ none) : run a ≠ none := by
  intro ha
  have heq : b = a + (b - a) := (Nat.add_sub_cancel' hab).symm
  rw [heq, run_add, ha] at h
  exact h rfl

private lemma rule_B0_to_milestone (a : ℕ) (r : List Symbol) :
    steps (a + 2) ⟨.B, List.replicate a .s0 ++ [.s1], .s0, r⟩ =
      some ⟨.A, [], .s0, .s3 :: (List.replicate (a + 1) .s2 ++ r)⟩ := by
  induction a generalizing r with
  | zero =>
    simp [steps, step, table]
  | succ a ih =>
    have h1 : steps 1 ⟨.B, .s0 :: (List.replicate a .s0 ++ [.s1]), .s0, r⟩ =
        some ⟨.B, List.replicate a .s0 ++ [.s1], .s0, .s2 :: r⟩ := by
      simp [steps, step, table]
    rw [show a + 1 + 2 = 1 + (a + 2) by omega, steps_add, List.replicate_succ, List.cons_append,
      h1, Option.bind_some, ih]
    simp [List.replicate_succ', List.append_assoc]

private lemma rule_A22_run (m : ℕ) (l r : List Symbol) :
    steps (4 * m) ⟨.A, l, .s2, List.replicate (2 * m) .s2 ++ r⟩ =
      some ⟨.A, List.replicate (2 * m) .s0 ++ l, .s2, r⟩ := by
  induction m generalizing l r with
  | zero => simp [steps]
  | succ m ih =>
    have h4 : steps 4 ⟨.A, l, .s2, .s2 :: .s2 :: (List.replicate (2 * m) .s2 ++ r)⟩ =
        some ⟨.A, .s0 :: .s0 :: l, .s2, List.replicate (2 * m) .s2 ++ r⟩ := by
      simp [steps, step, table]
    rw [show 4 * (m + 1) = 4 + 4 * m by omega, steps_add,
      show 2 * (m + 1) = (2 * m) + 2 by omega,
      show List.replicate (2 * m + 2) .s2 ++ r = .s2 :: .s2 :: (List.replicate (2 * m) .s2 ++ r) by
        simp [List.replicate_succ],
      h4, Option.bind_some, ih]
    simp [List.replicate_succ', List.append_assoc]

private lemma rule_even_10 (m : ℕ) (hm : 1 ≤ m) (w : List Bool) :
    steps (6 * m + 7) (milestone (2 * m) (true :: false :: w)) =
      some (milestone (2 * m + 1) (true :: true :: w)) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [show 1 + j = j + 1 by omega]
  let r := w.map symOfBool
  have hhead : steps 2 (milestone (2 * (j + 1)) (true :: false :: w)) =
      some ⟨.A, [.s0, .s1], .s2, List.replicate (2 * j) .s2 ++ (.s2 :: .s3 :: .s2 :: r)⟩ := by
    change steps 2 ⟨.A, [], .s0, .s3 :: (List.replicate (2 * (j + 1)) .s2 ++ .s3 :: .s2 :: r)⟩ = _
    rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega, List.replicate_succ, List.cons_append]
    have hrep : List.replicate (2 * j + 1) Symbol.s2 ++ (.s3 :: .s2 :: r) =
        List.replicate (2 * j) .s2 ++ (.s2 :: .s3 :: .s2 :: r) := by
      rw [List.replicate_succ', List.append_assoc]
      rfl
    rw [hrep]
    simp [steps, step, table]
  have hsweep := rule_A22_run j [.s0, .s1] (.s2 :: .s3 :: .s2 :: r)
  have hL : List.replicate (2 * j) Symbol.s0 ++ [.s0, .s1] =
      List.replicate (2 * j + 1) Symbol.s0 ++ [.s1] := by
    rw [List.replicate_succ', List.append_assoc]
    rfl
  rw [hL] at hsweep
  have hturn : steps 7 ⟨.A, List.replicate (2 * j + 1) .s0 ++ [.s1], .s2, .s2 :: .s3 :: .s2 :: r⟩ =
      some ⟨.B, List.replicate (2 * j + 2) .s0 ++ [.s1], .s0, .s3 :: .s3 :: r⟩ := by
    have hr : List.replicate (2 * j + 1) Symbol.s0 ++ [.s1] =
        .s0 :: (List.replicate (2 * j) .s0 ++ [.s1]) := by
      rw [List.replicate_succ, List.cons_append]
    rw [hr]
    simp [steps, step, table, List.replicate_succ, List.cons_append]
  have hback := rule_B0_to_milestone (2 * j + 2) (.s3 :: .s3 :: r)
  rw [show 6 * (j + 1) + 7 = 2 + (4 * j + (7 + (2 * j + 2 + 2))) by omega,
    steps_add, hhead, Option.bind_some,
    steps_add, hsweep, Option.bind_some,
    steps_add, hturn, Option.bind_some, hback]
  rfl

private lemma rule_odd_110 (m : ℕ) (w : List Bool) :
    steps (6 * m + 13) (milestone (2 * m + 1) (true :: true :: false :: w)) =
      some (milestone (2 * m + 2) (true :: true :: true :: w)) := by
  let r := w.map symOfBool
  have hhead : steps 2 (milestone (2 * m + 1) (true :: true :: false :: w)) =
      some ⟨.A, [.s0, .s1], .s2, List.replicate (2 * m) .s2 ++ (.s3 :: .s3 :: .s2 :: r)⟩ := by
    change steps 2 ⟨.A, [], .s0, .s3 :: (List.replicate (2 * m + 1) .s2 ++ .s3 :: .s3 :: .s2 :: r)⟩ = _
    rw [List.replicate_succ, List.cons_append]
    simp [steps, step, table]
  have hsweep := rule_A22_run m [.s0, .s1] (.s3 :: .s3 :: .s2 :: r)
  have hL : List.replicate (2 * m) Symbol.s0 ++ [.s0, .s1] =
      List.replicate (2 * m + 1) Symbol.s0 ++ [.s1] := by
    rw [List.replicate_succ', List.append_assoc]
    rfl
  rw [hL] at hsweep
  have hturn : steps 8 ⟨.A, List.replicate (2 * m + 1) .s0 ++ [.s1], .s2, .s3 :: .s3 :: .s2 :: r⟩ =
      some ⟨.B, List.replicate (2 * m + 1) .s0 ++ [.s1], .s0, .s3 :: .s3 :: .s3 :: r⟩ := by
    simp [steps, step, table]
  have hback := rule_B0_to_milestone (2 * m + 1) (.s3 :: .s3 :: .s3 :: r)
  rw [show 6 * m + 13 = 2 + (4 * m + (8 + (2 * m + 1 + 2))) by omega,
    steps_add, hhead, Option.bind_some,
    steps_add, hsweep, Option.bind_some,
    steps_add, hturn, Option.bind_some, hback]
  rfl

private lemma rule_even_1110 (m : ℕ) (hm : 1 ≤ m) (w : List Bool) :
    steps (6 * m + 11) (milestone (2 * m) (true :: true :: true :: false :: w)) =
      some (milestone (2 * m + 1) (true :: false :: true :: true :: w)) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [show 1 + j = j + 1 by omega]
  let r := w.map symOfBool
  have hhead : steps 2 (milestone (2 * (j + 1)) (true :: true :: true :: false :: w)) =
      some ⟨.A, [.s0, .s1], .s2, List.replicate (2 * j) .s2 ++ (.s2 :: .s3 :: .s3 :: .s3 :: .s2 :: r)⟩ := by
    change steps 2 ⟨.A, [], .s0, .s3 :: (List.replicate (2 * (j + 1)) .s2 ++ .s3 :: .s3 :: .s3 :: .s2 :: r)⟩ = _
    rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega, List.replicate_succ, List.cons_append]
    have hrep : List.replicate (2 * j + 1) Symbol.s2 ++ (.s3 :: .s3 :: .s3 :: .s2 :: r) =
        List.replicate (2 * j) .s2 ++ (.s2 :: .s3 :: .s3 :: .s3 :: .s2 :: r) := by
      rw [List.replicate_succ', List.append_assoc]
      rfl
    rw [hrep]
    simp [steps, step, table]
  have hsweep := rule_A22_run j [.s0, .s1] (.s2 :: .s3 :: .s3 :: .s3 :: .s2 :: r)
  have hL : List.replicate (2 * j) Symbol.s0 ++ [.s0, .s1] =
      List.replicate (2 * j + 1) Symbol.s0 ++ [.s1] := by
    rw [List.replicate_succ', List.append_assoc]
    rfl
  rw [hL] at hsweep
  have hturn : steps 11 ⟨.A, List.replicate (2 * j + 1) .s0 ++ [.s1], .s2,
      .s2 :: .s3 :: .s3 :: .s3 :: .s2 :: r⟩ =
      some ⟨.B, List.replicate (2 * j + 2) .s0 ++ [.s1], .s0, .s3 :: .s2 :: .s3 :: .s3 :: r⟩ := by
    have hr : List.replicate (2 * j + 1) Symbol.s0 ++ [.s1] =
        .s0 :: (List.replicate (2 * j) .s0 ++ [.s1]) := by
      rw [List.replicate_succ, List.cons_append]
    rw [hr]
    simp [steps, step, table, List.replicate_succ, List.cons_append]
  have hback := rule_B0_to_milestone (2 * j + 2) (.s3 :: .s2 :: .s3 :: .s3 :: r)
  rw [show 6 * (j + 1) + 11 = 2 + (4 * j + (11 + (2 * j + 2 + 2))) by omega,
    steps_add, hhead, Option.bind_some,
    steps_add, hsweep, Option.bind_some,
    steps_add, hturn, Option.bind_some, hback]
  rfl

private lemma run_116 :
    run 116 = some (milestone 6 [true, false, true, false, false, true, false]) := by
  rfl

private lemma advance_milestone (h1 : H1) (h2 : H2) (k : ℕ) (hk : 6 ≤ k) (w : List Bool)
    (hreach : ∃ t, run t = some (milestone k w)) :
    ∃ s : ℕ, 0 < s ∧ ∃ w' : List Bool, steps s (milestone k w) = some (milestone (k + 1) w') := by
  by_cases hpar : k % 2 = 0
  · let m := k / 2
    have hkm : k = 2 * m := by omega
    have hm : 3 ≤ m := by omega
    rw [hkm] at hreach ⊢
    by_cases p1 : ∃ u, w = true :: false :: u
    · obtain ⟨u, rfl⟩ := p1
      exact ⟨6 * m + 7, by omega, true :: true :: u, rule_even_10 m (by omega) u⟩
    · by_cases p2 : ∃ u, w = true :: true :: true :: false :: u
      · obtain ⟨u, rfl⟩ := p2
        exact ⟨6 * m + 11, by omega, true :: false :: true :: true :: u, rule_even_1110 m (by omega) u⟩
      · obtain ⟨s, hs, w', hw'⟩ := h1 m hm w (fun u h => p1 ⟨u, h⟩) (fun u h => p2 ⟨u, h⟩) hreach
        exact ⟨s, hs, w', by rwa [steps_eq_iterate]⟩
  · let m := k / 2
    have hkm : k = 2 * m + 1 := by omega
    have hm : 2 ≤ m := by omega
    rw [hkm] at hreach ⊢
    by_cases p1 : ∃ u, w = true :: true :: false :: u
    · obtain ⟨u, rfl⟩ := p1
      exact ⟨6 * m + 13, by omega, true :: true :: true :: u, rule_odd_110 m u⟩
    · obtain ⟨s, hs, w', hw'⟩ := h2 m hm w (fun u h => p1 ⟨u, h⟩) hreach
      exact ⟨s, hs, w', by rwa [steps_eq_iterate]⟩

private lemma exists_milestone_ge (h1 : H1) (h2 : H2) (N : ℕ) :
    ∃ t ≥ N, ∃ k ≥ 6, ∃ w : List Bool, run t = some (milestone k w) := by
  induction N with
  | zero => exact ⟨116, by omega, 6, by omega, [true, false, true, false, false, true, false], run_116⟩
  | succ N ih =>
    obtain ⟨t, ht, k, hk, w, hr⟩ := ih
    obtain ⟨s, hs, w', hst⟩ := advance_milestone h1 h2 k hk w ⟨t, hr⟩
    refine ⟨t + s, by omega, k + 1, by omega, w', ?_⟩
    rw [run_add, hr, Option.bind_some, hst]

end Helpers

theorem main : H1 → H2 → type_of% @OMA.S_bb25_sideway_spikes.main := fun h1 h2 n => by
  obtain ⟨t, ht, _, _, _, hr⟩ := exists_milestone_ge h1 h2 n
  exact run_ne_none_of_le ht (by simp [hr])

end OMA.R_bb25_sideway_spikes_R1
