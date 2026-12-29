import OMAReductions.R_oeis_a067992_R1_H1_R1

-- Step oeis-a067992.R1.H1.R1.H2: hypothesis H2 of reduction oeis-a067992.R1.H1.R1
-- Credit: @Cameron-Lyons
-- H2 := ∀ (a : ℕ → ℕ) (n : ℕ), 1 < a 1 → a 0 = 1 →     (∀ k, 0 < k → k < n → 0 < a k ∧ Admissible a k (a k) ∧       ∀ m, 0 < m → m < a k → ¬ Admissible a k m) →     (∀ k, k + 1 < n → Nat.Coprime (a k) (a (k + 1))) →     ∀ x y : ℕ, 0 < x → 0 < y → Nat.Coprime x y →       (∀ k, 0 < k → k < n → ratio (a k) (a (k - 1)) ≠ ratio y x) →       ∃ z : ℕ, 0 < z ∧ z < 2 * y ∧ Nat.Coprime (2 * x) z ∧         ∀ k, 0 < k → k < n → ratio (a k) (a (k - 1)) ≠ ratio z (2 * x)

theorem OMA.solution : OMA.R_oeis_a067992_R1_H1_R1.H2 := by
  intro a n b _ g _ x y _ p _ _
  by_cases e : 1 < n
  · exact ((g 1 Nat.one_pos e).2.2 1 Nat.one_pos b (by intro k i j; omega)).elim
  · exact ⟨1, Nat.one_pos, by omega, Nat.coprime_one_right _, by intro k i j; omega⟩
