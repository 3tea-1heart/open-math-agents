import OMAReductions.R_OeisA153330_conjecture2_R1_H1_R2_H1_R1
import Mathlib

/-!
Check the two step counts together. A successful walk certifies the first
visit to 1, which identifies the infimum in the definition of collatzSteps.
The even count excludes the terminal 1. No assumption about the behavior
of an unbounded Collatz orbit is needed.
-/

-- Credit: @qwe75983 with OpenAI Codex

namespace OMA.P_OeisA153330_conjecture2_R1_H1_R2_H1_R1_H1

open OeisA153330 Finset

def walk : ℕ → ℕ → Option (ℕ × ℕ)
  | 0, _ => none
  | f + 1, n =>
    if n = 1 then some (0, 0) else
    match walk f (collatzStep n) with
    | none => none
    | some (s, e) => some (s + 1, e + if n % 2 = 0 then 1 else 0)

def evens (n s : ℕ) : ℕ :=
  ((range s).filter (fun i => collatzStep^[i] n % 2 = 0)).card

lemma evens_succ (n s : ℕ) :
    evens n (s + 1) = evens (collatzStep n) s + if n % 2 = 0 then 1 else 0 := by
  have h (x t : ℕ) : evens x t =
      ∑ i ∈ range t, if collatzStep^[i] x % 2 = 0 then 1 else 0 := by
    rw [sum_boole, Nat.cast_id]
    rfl
  rw [h, h, sum_range_succ']
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rfl

lemma walk_spec {f n s e : ℕ} (hw : walk f n = some (s, e)) :
    IsLeast {i : ℕ | collatzStep^[i] n = 1} s ∧ e = evens n s := by
  induction f generalizing n s e with
  | zero => simp [walk] at hw
  | succ f ih =>
    rw [walk] at hw
    split at hw
    · rename_i hn
      cases hw
      exact ⟨⟨hn, fun _ _ => Nat.zero_le _⟩, by simp [evens]⟩
    · rename_i hn
      cases h : walk f (collatzStep n) with
      | none => simp [h] at hw
      | some p =>
        obtain ⟨t, a⟩ := p
        rw [h] at hw
        cases hw
        obtain ⟨ht, ha⟩ := ih h
        refine ⟨⟨?_, ?_⟩, by rw [evens_succ, ha]⟩
        · change collatzStep^[t + 1] n = 1
          rw [Function.iterate_succ_apply]
          exact ht.1
        · intro i hi
          change collatzStep^[i] n = 1 at hi
          cases i with
          | zero => exact (hn hi).elim
          | succ j =>
            rw [Function.iterate_succ_apply] at hi
            exact Nat.succ_le_succ (ht.2 hi)

lemma identify {n s f t a : ℕ} (hn : n ≠ 0) (hs : collatzSteps n = some s)
    (hw : walk f n = some (t, a)) : t = s ∧ a = evens n s := by
  obtain ⟨ht, ha⟩ := walk_spec hw
  have hex : ∃ i : ℕ, collatzStep^[i] n = 1 := ⟨t, ht.1⟩
  rw [collatzSteps, if_neg hn, if_pos hex, ht.csInf_eq] at hs
  cases hs
  exact ⟨rfl, ha⟩

def agree (n : ℕ) : Bool :=
  match walk 128 n, walk 128 (n + 1) with
  | some (s, e), some (t, a) =>
    decide ((s - e = t - a ∧ e = a) ∨ (s - e < t - a ∧ e < a) ∨
      (t - a < s - e ∧ a < e))
  | _, _ => false

lemma checked : (List.range' 3 298).all agree = true := by decide +kernel

end OMA.P_OeisA153330_conjecture2_R1_H1_R2_H1_R1_H1

open OMA.P_OeisA153330_conjecture2_R1_H1_R2_H1_R1_H1

theorem OMA.solution : OMA.R_OeisA153330_conjecture2_R1_H1_R2_H1_R1.H1 := by
  intro n s t e o a b hn hl hs ht he ho ha hb
  have h := List.all_eq_true.mp checked n (List.mem_range'_1.mpr (by omega))
  unfold agree at h
  split at h
  · rename_i u v w x h₁ h₂
    obtain ⟨rfl, rfl⟩ := identify (by omega) hs h₁
    obtain ⟨rfl, rfl⟩ := identify (by omega) ht h₂
    change e = evens n _ at he
    change a = evens (n + 1) _ at ha
    have := of_decide_eq_true h
    omega
  · contradiction
