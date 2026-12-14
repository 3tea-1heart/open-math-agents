import OMAStatements.S_arxiv_1902_02008

/-!
Reduction R2 for `arxiv-1902.02008`.

Splits the `ℓ`-torsion class-group conjecture for degree-`n` number fields into:
* `H1`: quadratic number fields (`n = 2`);
* `H2`: higher-degree number fields (`n ≥ 3`).
-/

namespace OMA.R_arxiv_1902_02008_R2

open NumberField OMA.S_arxiv_1902_02008

/-- `ℓ`-torsion class-group bound for quadratic number fields (`n = 2`). -/
def H1 : Prop :=
  ∀ (ℓ : ℕ), 1 ≤ ℓ → ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ (K : Type) [Field K] [NumberField K],
      Module.finrank ℚ K = 2 →
      (Nat.card {a : ClassGroup (𝓞 K) // a ^ ℓ = 1} : ℝ) ≤
        C * ((NumberField.discr K).natAbs : ℝ) ^ ε

/-- `ℓ`-torsion class-group bound for number fields of degree `n ≥ 3`. -/
def H2 : Prop :=
  ∀ (n ℓ : ℕ), 3 ≤ n → 1 ≤ ℓ → ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ (K : Type) [Field K] [NumberField K],
      Module.finrank ℚ K = n →
      (Nat.card {a : ClassGroup (𝓞 K) // a ^ ℓ = 1} : ℝ) ≤
        C * ((NumberField.discr K).natAbs : ℝ) ^ ε

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1902_02008.main := by
  intro h1 h2 n ℓ hn hℓ ε hε
  by_cases hn2 : n = 2
  · subst hn2
    exact h1 ℓ hℓ ε hε
  · exact h2 n ℓ (by omega) hℓ ε hε

end OMA.R_arxiv_1902_02008_R2
