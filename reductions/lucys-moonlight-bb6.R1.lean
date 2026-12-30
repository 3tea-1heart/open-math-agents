import OMAStatements.S_lucys_moonlight_bb6
import Mathlib

namespace OMA.R_lucys_moonlight_bb6_R1
open OMA.S_lucys_moonlight_bb6

private theorem advance {n a b : ℕ} (h : run n = some (a, b)) :
    run (n + 1) = step (a, b) := by
  unfold run at *
  rw [Function.iterate_succ_apply', h]
  rfl

private theorem burn (a b : ℕ) (h : (if b % 3 = 0 then 1 else 2 : ℕ) ≤ a) :
    step (a, b) = some (a - (if b % 3 = 0 then 1 else 2),
      8 * (b / 3) + (if b % 3 = 0 then 6 else if b % 3 = 1 then 16 else 22)) := by
  by_cases e : b % 3 = 0
  · simp only [if_pos e] at h ⊢
    match a with
    | 0 => omega
    | 1 => simp [step, e]
    | k + 2 => simp [step, e]
  · simp only [if_neg e] at h ⊢
    match a with
    | 0 => omega
    | 1 => omega
    | k + 2 => by_cases d : b % 3 = 1 <;> simp [step, e, d]

private theorem tailRun (g : ℕ → ℕ) (hg : ∀ x, g x = 8 * (x / 3) + 5)
    (j n b : ℕ) (h : run n = some (0, b))
    (hz : (g^[j] b) % 3 = 0) (hp : ∀ i < j, (g^[i] b) % 3 ≠ 0) :
    ∃ m, run m = some (2 * (g^[j] b / 3), 8) := by
  induction j generalizing n b with
  | zero =>
    change b % 3 = 0 at hz
    exact ⟨n + 1, by rw [advance h]; simp [step, hz]⟩
  | succ j ih =>
    have hn : b % 3 ≠ 0 := hp 0 (Nat.zero_lt_succ j)
    rw [Function.iterate_succ_apply] at hz ⊢
    refine ih (n + 1) (g b) ?_ hz ?_
    · rw [advance h, hg]
      simp [step, hn]
    · intro i hi
      simpa only [Function.iterate_succ_apply] using hp (i + 1) (Nat.succ_lt_succ hi)

/-- Every reachable zero-fuel tail hits a multiple of three. -/
def H1 : Prop :=
  let g : ℕ → ℕ := fun x => 8 * (x / 3) + 5
  ∀ n x : ℕ, run n = some (0, x) →
    ∃ j : ℕ, (g^[j] x) % 3 = 0 ∧ ∀ i < j, (g^[i] x) % 3 ≠ 0

/-- A decreasing certificate on launch values, using only one-variable arithmetic. -/
def H2 : Prop :=
  let g : ℕ → ℕ := fun x => 8 * (x / 3) + 5
  let f : ℕ → ℕ := fun x => 8 * (x / 3) +
    (if x % 3 = 0 then 6 else if x % 3 = 1 then 16 else 22)
  let b : ℕ → ℕ := fun i => f^[i] 8
  let c : ℕ → ℕ := fun i => if b i % 3 = 0 then 1 else 2
  let cost : ℕ → ℕ := fun t => ∑ i ∈ Finset.range t, c i
  ∃ S : Set ℕ, ∃ rank : ℕ → ℕ, 14 ∈ S ∧ ∀ a ∈ S, ∃ t : ℕ,
    (cost t = a ∧ ∀ j : ℕ, (g^[j] (b t)) % 3 = 0 →
      (∀ i < j, (g^[i] (b t)) % 3 ≠ 0) →
      2 * (g^[j] (b t) / 3) ∈ S ∧ rank (2 * (g^[j] (b t) / 3)) < rank a) ∨
    (cost t + 1 = a ∧ (b t % 3 = 1 ∨
      (b t % 3 = 2 ∧ 2 * (b t / 3) + 4 ∈ S ∧ rank (2 * (b t / 3) + 4) < rank a)))

theorem main : H1 → H2 → type_of% @OMA.S_lucys_moonlight_bb6.main := by
  intro tails cert
  let g : ℕ → ℕ := fun x => 8 * (x / 3) + 5
  let f : ℕ → ℕ := fun x => 8 * (x / 3) +
    (if x % 3 = 0 then 6 else if x % 3 = 1 then 16 else 22)
  let b : ℕ → ℕ := fun i => f^[i] 8
  let c : ℕ → ℕ := fun i => if b i % 3 = 0 then 1 else 2
  let cost : ℕ → ℕ := fun t => ∑ i ∈ Finset.range t, c i
  have block (n a : ℕ) (start : run n = some (a, 8)) (t : ℕ) (le : cost t ≤ a) :
      run (n + t) = some (a - cost t, b t) := by
    induction t with
    | zero => simpa [cost, b] using start
    | succ t ih =>
      have e : cost (t + 1) = cost t + c t := Finset.sum_range_succ c t
      have eb : b (t + 1) = f (b t) := Function.iterate_succ_apply' f t 8
      have h := advance (ih (by omega))
      have hle : c t ≤ a - cost t := by omega
      rw [burn (a - cost t) (b t) hle] at h
      rw [e, eb, ← Nat.sub_sub]
      exact h
  obtain ⟨S, rank, seed, descend⟩ := cert
  have done (w : ℕ) : ∀ a ∈ S, rank a = w → ∀ n, run n = some (a, 8) →
      ∃ m, run m = none := by
    induction w using Nat.strong_induction_on with
    | h w ih =>
      intro a ha hw n hn
      obtain ⟨t, ht⟩ := descend a ha
      rcases ht with ⟨eq, ret⟩ | ⟨eq, casesB⟩
      · change cost t = a at eq
        have z : run (n + t) = some (0, b t) := by
          simpa only [eq, Nat.sub_self] using block n a hn t eq.le
        obtain ⟨j, hj, hp⟩ := tails (n + t) (b t) z
        obtain ⟨m, hm⟩ := tailRun g (fun _ => rfl) j (n + t) (b t) z hj hp
        obtain ⟨mem, lt⟩ := ret j hj hp
        exact ih _ (lt.trans_eq hw) _ mem rfl m hm
      · change cost t + 1 = a at eq
        have one : run (n + t) = some (1, b t) := by
          have d : a - cost t = 1 := by omega
          rw [block n a hn t (by omega), d]
        rcases casesB with stop | ⟨reset, mem, lt⟩
        · change b t % 3 = 1 at stop
          exact ⟨n + t + 1, by rw [advance one]; simp [step, stop]⟩
        · change b t % 3 = 2 at reset
          apply ih _ (lt.trans_eq hw) _ mem rfl (n + t + 1)
          rw [advance one]
          simp [step, reset] <;> rfl
  exact done _ 14 seed rfl 3 (by rfl)

end OMA.R_lucys_moonlight_bb6_R1
