import OMAStatements.S_oeis_a182868
import Mathlib

open OMA.S_oeis_a182868

theorem c (L : ℕ) : corner L = ((L + 1) ^ 2 / 4, if L % 4 % 3 = 0 then -((L + 1) / 4 : ℤ) else (L + 3) / 4, if L % 4 < 2 then (L / 4 : ℤ) else -((L + 2) / 4)) := by
  induction L with
  | zero => rfl
  | succ L h =>
    simp only [corner, h, legLength, dir, Prod.mk.injEq]
    refine ⟨?_, ?_⟩
    · obtain ⟨a, rfl | rfl⟩ := L.even_or_odd' <;> ring_nf <;> omega
    · push_cast
      split_ifs <;> simp <;> omega

theorem g (r j c : ℕ) : ((4 * r + j) * (4 * r + j + c)).gcd 4 = (j * (j + c)).gcd 4 := by
  rw [show (4 * r + j) * (4 * r + j + c) = 4 * (r * (4 * r + 2 * j + c)) + j * (j + c) by ring]
  simp

theorem OMA.solution : type_of% @OMA.S_oeis_a182868.main := by
  intro f j r
  refine ⟨⟨4 * r + j + ![0, 1, 0, 2] f - 1, (4 * r + j + ![0, 1, 0, 2] f + 1) / 4, ?_⟩, 4 * r + j + ![0, 1, 0, 2] f - 1, ![r + 1 + j / 3, r + 1, r + j / 3, r + j / 3] f, ?_⟩ <;>
  rcases r with _ | r
  all_goals
    first
    | decide +revert
    | simp only [row, g, c, legLength, dir]
      fin_cases f <;> fin_cases j <;> simp [site, axis, center, fixedSite, stride] <;> ring_nf <;> grind
