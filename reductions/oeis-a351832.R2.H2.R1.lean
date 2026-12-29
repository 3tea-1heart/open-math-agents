import OMAReductions.R_oeis_a351832_R2

/-!
Split H2 at n = 300.
-/

namespace OMA.R_oeis_a351832_R2_H2_R1

open Polynomial IntermediateField AdjoinRoot

def H1 : Prop :=
  ∀ (n c r d : ℕ), n ≤ 300 → ∀ (P : ℚ[X]),
    ((n%8 = 2 ∧ d = 8) ∨ (n%16 = 6 ∧ d = 4)) →
    ¬ (n%952 = 934 ∨ n%1544 = 1158 ∨ n%1608 = 702 ∨
        n%2856 = 2646 ∨ n%2952 = 2430 ∨ n%4824 = 1206) →
    c+n = (n+1)^6 → r < 32 → (r^6+c)%(4*d) = d →
    P = ((C (32:ℚ)*X+C (r:ℚ))^6+C (c:ℚ))*C (d:ℚ)⁻¹ → Irreducible P →
    (∀ t : ℕ, ∃ u : ℕ, eval (t:ℚ) P = (u:ℚ) ∧ u%4 = 1) →
    (∀ M : ℕ, 0 < M → ∃ t u : ℕ, eval (t:ℚ) P = (u:ℚ) ∧ u.Coprime (4*M)) →
    ∃ t u : ℕ, eval (t:ℚ) P = (u:ℚ) ∧
      ∀ p : ℕ, p.Prime → p%4 = 3 → p^2 ≤ u → Even (padicValNat p u)

def H2 : Prop :=
  ∀ (n c r d : ℕ), 300 < n → ∀ (P : ℚ[X]),
    ((n%8 = 2 ∧ d = 8) ∨ (n%16 = 6 ∧ d = 4)) →
    ¬ (n%952 = 934 ∨ n%1544 = 1158 ∨ n%1608 = 702 ∨
        n%2856 = 2646 ∨ n%2952 = 2430 ∨ n%4824 = 1206) →
    c+n = (n+1)^6 → r < 32 → (r^6+c)%(4*d) = d →
    P = ((C (32:ℚ)*X+C (r:ℚ))^6+C (c:ℚ))*C (d:ℚ)⁻¹ → Irreducible P →
    (∀ t : ℕ, ∃ u : ℕ, eval (t:ℚ) P = (u:ℚ) ∧ u%4 = 1) →
    (∀ M : ℕ, 0 < M → ∃ t u : ℕ, eval (t:ℚ) P = (u:ℚ) ∧ u.Coprime (4*M)) →
    ∃ t u : ℕ, eval (t:ℚ) P = (u:ℚ) ∧
      ∀ p : ℕ, p.Prime → p%4 = 3 → p^2 ≤ u → Even (padicValNat p u)

theorem main : H1 → H2 → OMA.R_oeis_a351832_R2.H2 := by
  intro h1 h2 n c r d
  by_cases h : n ≤ 300
  · exact h1 n c r d h
  · exact h2 n c r d (Nat.lt_of_not_ge h)

end OMA.R_oeis_a351832_R2_H2_R1
