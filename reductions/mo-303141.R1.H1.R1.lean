import OMAReductions.R_mo_303141_R1

/-!
# Pairwise Coprimality and Lower Bound `65 ≤ C` for `6`-Full Triples in mo-303141.R1.H1

For any positive `6`-full integers `A, B, C` with `A + B = C` and `gcd(gcd(A, B), C) = 1`, `A` and
`B` are coprime (`Nat.gcd A B = 1`), so they cannot both equal `1`; any `6`-full integer `n > 1`
satisfies `64 ≤ n`, forcing `65 ≤ C`.
-/

namespace OMA.R_mo_303141_R1_H1_R1

/-- Every `6`-full integer `n > 1` is at least `64`, forcing `65 ≤ C` in any coprime `6`-full triple `A + B = C`. -/
def H1 : Prop :=
  (∀ n : ℕ, 1 < n → (∀ p ∈ n.primeFactors, 6 ≤ n.factorization p) → 64 ≤ n) ∧
  ∀ A B C : ℕ, 0 < A → 0 < B → A + B = C → Nat.gcd (Nat.gcd A B) C = 1 →
    (∀ p ∈ A.primeFactors, 6 ≤ A.factorization p) →
    (∀ p ∈ B.primeFactors, 6 ≤ B.factorization p) →
    (∀ p ∈ C.primeFactors, 6 ≤ C.factorization p) →
    Nat.gcd A B = 1 ∧ Nat.gcd A C = 1 ∧ Nat.gcd B C = 1 ∧ 65 ≤ C

/-- Impossibility of single-sixth-power `6`-full coprime triples equipped with `65 ≤ C`. -/
def H2 : Prop :=
  ∀ A B C : ℕ, 0 < A → 0 < B → 65 ≤ C → A + B = C →
    Nat.gcd A B = 1 → Nat.gcd A C = 1 → Nat.gcd B C = 1 →
    (∀ p ∈ A.primeFactors, 6 ≤ A.factorization p) →
    (∀ p ∈ B.primeFactors, 6 ≤ B.factorization p) →
    (∀ p ∈ C.primeFactors, 6 ≤ C.factorization p) →
    ((∃ x : ℕ, A = x ^ 6) ∧ ¬ (∃ x : ℕ, B = x ^ 6) ∧ ¬ (∃ x : ℕ, C = x ^ 6)) ∨
      (¬ (∃ x : ℕ, A = x ^ 6) ∧ (∃ x : ℕ, B = x ^ 6) ∧ ¬ (∃ x : ℕ, C = x ^ 6)) ∨
      (¬ (∃ x : ℕ, A = x ^ 6) ∧ ¬ (∃ x : ℕ, B = x ^ 6) ∧ (∃ x : ℕ, C = x ^ 6)) →
    False

theorem main : H1 → H2 → OMA.R_mo_303141_R1.H1 := by
  rintro ⟨_, htrip⟩ h2 A B C hA hB hSum hg hfA hfB hfC hcases
  obtain ⟨hAB, hAC, hBC, hC65⟩ := htrip A B C hA hB hSum hg hfA hfB hfC
  exact h2 A B C hA hB hC65 hSum hAB hAC hBC hfA hfB hfC hcases

end OMA.R_mo_303141_R1_H1_R1
