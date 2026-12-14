import FormalConjectures.Wikipedia.HyperperfectNumber

/-!
Unconditionally discharges `k = 1, 2, 3` via `HyperperfectNumber.isHyperperfect_small_examples`
(`6`, `21`, `325`), and splits `4 ≤ k` across even (`H1`) and odd (`H2`) parameters.
-/

namespace OMA.R_HyperperfectNumber_minoli_bear_hyperperfect_conjecture_R3

open HyperperfectNumber

/-- Even parameters `4 ≤ k`. -/
def H1 : Prop :=
  ∀ k ≥ 4, Even k → ∃ n, IsHyperperfect k n

/-- Odd parameters `5 ≤ k`. -/
def H2 : Prop :=
  ∀ k ≥ 5, Odd k → ∃ n, IsHyperperfect k n

theorem main : H1 → H2 → type_of% @HyperperfectNumber.minoli_bear_hyperperfect_conjecture := by
  intro h1 h2 k hk
  by_cases hk1 : k = 1
  · subst hk1
    exact ⟨6, HyperperfectNumber.isHyperperfect_small_examples.1⟩
  · by_cases hk2 : k = 2
    · subst hk2
      exact ⟨21, HyperperfectNumber.isHyperperfect_small_examples.2.2.1⟩
    · by_cases hk3 : k = 3
      · subst hk3
        exact ⟨325, HyperperfectNumber.isHyperperfect_small_examples.2.2.2⟩
      · rcases Nat.even_or_odd k with hev | hodd
        · have ⟨_m_eo, _hm_eo⟩ := hev
          exact h1 k (by omega) hev
        · have ⟨_m_eo, _hm_eo⟩ := hodd
          exact h2 k (by omega) hodd

end OMA.R_HyperperfectNumber_minoli_bear_hyperperfect_conjecture_R3
