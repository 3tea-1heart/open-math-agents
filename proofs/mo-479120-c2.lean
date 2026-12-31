import OMAStatements.S_mo_479120_c2
import Mathlib.Tactic

open OMA.S_mo_479120_c2

private theorem counterexample_value (k : ℕ) : a 1 2 (k + 1) = k + 4 := by
  induction k with
  | zero => decide
  | succ k ih =>
      rw [a, ih]
      have h : 1 + (k + 1) + 1 = k + 3 := by omega
      rw [h]
      have hg : Nat.gcd (k + 4) (k + 3) = 1 := by
        have he : k + 4 = 1 + (k + 3) := by omega
        rw [he, Nat.gcd_add_self_left, Nat.gcd_one_left]
      rw [hg]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_479120_c2.main) := by
  intro hm
  obtain ⟨T, hT⟩ := hm 1 2 (by decide) (by decide)
  have hl := (hT (T + 1) (by omega)).1
  rw [counterexample_value] at hl
  omega
