import OMAStatements.S_arxiv_1906_05798

/-!
# Reduction for arXiv:1906.05798

We unconditionally discharge `n = 1` (since `cardDistinctFactors 1 = 0`, contradicting
`0 < a₁ ≤ max a₁ a₂ ≤ 0`). Remaining odd integers `n ≥ 3` are split modulo `4`:
* `H1`: `n % 4 = 1` (`3 ≤ n`),
* `H2`: `n % 4 = 3` (`3 ≤ n`).
-/

namespace OMA.R_arxiv_1906_05798_R2

private lemma not_strongAlpha_one : ¬ OMA.S_arxiv_1906_05798.IsStrongAlpha 1 := by
  rintro ⟨_, a1, a2, ha1, _, hmax, _⟩
  have hcard : ArithmeticFunction.cardDistinctFactors 1 = 0 := by simp
  rw [hcard] at hmax
  omega

def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → n % 4 = 1 → ¬ OMA.S_arxiv_1906_05798.IsStrongAlpha n

def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n → n % 4 = 3 → ¬ OMA.S_arxiv_1906_05798.IsStrongAlpha n

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1906_05798.main := by
  intro h1 h2 n hodd
  obtain ⟨k, rfl⟩ := hodd
  by_cases hk : k = 0
  · subst hk
    exact not_strongAlpha_one
  · have hge3 : 3 ≤ 2 * k + 1 := by omega
    have hmod4 : (2 * k + 1) % 4 = 1 ∨ (2 * k + 1) % 4 = 3 := by omega
    rcases hmod4 with h1m | h3m
    · exact h1 (2 * k + 1) hge3 h1m
    · exact h2 (2 * k + 1) hge3 h3m

end OMA.R_arxiv_1906_05798_R2
