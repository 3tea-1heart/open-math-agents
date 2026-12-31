import OMAStatements.S_mo_230382_c2
import Mathlib

/-!
Disproof of `mo-230382-c2`:
Take the non-degenerate interior instance `N = 5000`, `r = 4999` (`5000 ≤ N`, `1 ≤ r < N`).
Then `C(N - 1, r) = C(4999, 4999) = 1`, whereas choosing `m₀ = 1`, `m₁ = 4999`, `j = 1` gives
`C(1, 1) * C(4999, 4998) = 4999 > 1`, contradicting `IsGreatest`.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_230382_c2.main) := by
  intro h
  have hmem := (h 5000 4999 (by norm_num) (by norm_num) (by norm_num)).2
    (show 4999 ∈ {x : ℕ | ∃ m₀ m₁ j : ℕ, 1 ≤ m₀ ∧ 1 ≤ m₁ ∧ m₀ + m₁ = 5000 ∧ j ≤ 4999 ∧
        x = m₀.choose j * m₁.choose (4999 - j)} from
      ⟨1, 4999, 1, by norm_num, by norm_num, by norm_num, by norm_num, by
        rw [Nat.choose_self, show 4999 - 1 = 4998 by norm_num, Nat.choose_symm_of_eq_add (by norm_num : 4999 = 4998 + 1), Nat.choose_one_right, one_mul]⟩)
  rw [show 5000 - 1 = 4999 by norm_num, Nat.choose_self] at hmem
  omega
