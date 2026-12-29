import OMAStatements.S_mo_210824

/- 将有理数 abc 界与多项式的估计分开。后者给出比题中两个界都强的统一下界。 -/
namespace OMA.R_mo_210824_R1

open Polynomial OMA.S_mo_210824

def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
    ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → a + b = c → Nat.Coprime a b →
      (c : ℝ) ≤ K * (((a * b * c).primeFactors.prod id : ℕ) : ℝ) ^ (1 + ε)

def H2 : Prop :=
  (∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
    ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → a + b = c → Nat.Coprime a b →
      (c : ℝ) ≤ K * (((a * b * c).primeFactors.prod id : ℕ) : ℝ) ^ (1 + ε)) →
  ∀ f : ℤ[X], (2 ≤ f.natDegree ∧ DistinctRoots f) ∨ SpecialForm f →
    ∃ N : ℕ, ∀ n : ℤ, N ≤ n.natAbs → f.eval n ≠ 0 →
      Real.exp ((logStar 2 n.natAbs) ^ 2) ≤ (rad (f.eval n) : ℝ)

theorem main : H1 → H2 → type_of% @OMA.S_mo_210824.main := by
  intro h1 h2
  have h := h2 h1
  constructor
  · intro f hd hs
    obtain ⟨N, hN⟩ := h f (.inl ⟨hd, hs⟩)
    refine ⟨1, N, one_pos, ?_⟩
    intro n hn hn'
    have h₂ : 1 ≤ logStar 2 n.natAbs := le_max_left _ _
    have h₃ : 1 ≤ logStar 3 n.natAbs := le_max_left _ _
    have h₄ : 1 ≤ logStar 4 n.natAbs := le_max_left _ _
    have h₃₂ : logStar 3 n.natAbs ≤ logStar 2 n.natAbs :=
      max_le h₂ ((Real.log_le_sub_one_of_pos (zero_lt_one.trans_le h₂)).trans
        (sub_le_self _ zero_le_one))
    rw [one_mul]
    apply le_trans _ (hN n hn hn')
    apply le_trans (div_le_self (mul_nonneg (zero_le_one.trans h₂) (zero_le_one.trans h₃)) h₄)
    apply le_trans (mul_le_mul_of_nonneg_left h₃₂ (zero_le_one.trans h₂))
    rw [← sq]
    exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  · intro f hf
    obtain ⟨N, hN⟩ := h f (.inr hf)
    refine ⟨1, N, one_pos, ?_⟩
    intro n hn hn'
    rw [one_mul]
    exact (Real.exp_le_exp.mpr (div_le_self (sq_nonneg _) (show 1 ≤ logStar 3 n.natAbs from
      le_max_left _ _))).trans (hN n hn hn')

end OMA.R_mo_210824_R1
