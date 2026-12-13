import OMAReductions.R_Lemoine_lemoine_conjecture_R1

/-!
# Split of `Lemoine.lemoine_conjecture.R1.H2` by Residue `n mod 4` (`1` vs `3`)

Separates odd integers `n > 10001` into `n % 4 = 1` (forcing `p % 4 = 3` whenever `q` is odd)
and `n % 4 = 3` (forcing `p % 4 = 1` whenever `q` is odd).
-/

namespace OMA.R_Lemoine_lemoine_conjecture_R1_H2_R2

/-- Lemoine's conjecture for `10001 < n` with `n % 4 = 1`. -/
def H1 : Prop :=
  ∀ n : ℕ, 10001 < n → n % 4 = 1 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 2 * q = n

/-- Lemoine's conjecture for `10001 < n` with `n % 4 = 3`. -/
def H2 : Prop :=
  ∀ n : ℕ, 10001 < n → n % 4 = 3 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + 2 * q = n

theorem main : H1 → H2 → OMA.R_Lemoine_lemoine_conjecture_R1.H2 := by
  intro h1 h2 n hn hodd
  obtain ⟨k, hk⟩ := hodd
  by_cases hmod : n % 4 = 1
  · exact h1 n hn hmod
  · exact h2 n hn (by omega)

end OMA.R_Lemoine_lemoine_conjecture_R1_H2_R2
