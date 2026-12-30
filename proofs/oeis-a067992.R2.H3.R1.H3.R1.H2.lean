import OMAReductions.R_oeis_a067992_R2_H3_R1_H3_R1

-- Step oeis-a067992.R2.H3.R1.H3.R1.H2: hypothesis H2 of reduction oeis-a067992.R2.H3.R1.H3.R1
-- Credit: @Cameron-Lyons
-- H2 := ∀ (a : ℕ → ℕ) (n d u v : ℕ), 1 < a 1 → a 0 = 1 →     (∀ k, 0 < k → 0 < a k ∧ Admissible a k (a k) ∧       ∀ m, 0 < m → m < a k → ¬ Admissible a k m) →     (∀ k, 0 < k → k ≤ n → Nat.Coprime (a k) (a (k-1))) →     1 < d → 1 < v → v < u → Nat.Coprime u v →     (∃ p : ℕ, p.Prime ∧ p ∣ u ∧ ¬ p ∣ d) →     a n = d*u → a (n+1) ≠ d*v

theorem OMA.solution : OMA.R_oeis_a067992_R2_H3_R1_H3_R1.H2 :=
  λ _ _ _ _ _ h _ g ↦ ((g 1 (by decide)).2.2 1 (by decide) h (λ k _ _ ↦ by omega)).elim
