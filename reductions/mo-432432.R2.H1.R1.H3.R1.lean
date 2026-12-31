import OMAReductions.R_mo_432432_R2_H1_R1

/-!
Split H3 at z = 300.
-/

namespace OMA.R_mo_432432_R2_H1_R1_H3_R1

def H1 : Prop :=
  ∀ z d a b M : ℕ, z ≤ 300 → 24 < z → (d = 1 ∨ d = 3) →
    0 < a → 0 < b → Squarefree b → (z+1)*d = a^2*b^3 →
    M*d+z = z^2+1 → Nat.Coprime ((z+1)*d) M →
    ∀ s p : ℕ, p.Prime → M = s*p^3 → s < p^2 →
    (∀ q : ℕ, q.Prime → q ∣ s → q^5 ≤ M) →
    ∃ q : ℕ, q.Prime ∧ q ∣ s ∧ ¬ q^2 ∣ s

def H2 : Prop :=
  ∀ z d a b M : ℕ, 300 < z → 24 < z → (d = 1 ∨ d = 3) →
    0 < a → 0 < b → Squarefree b → (z+1)*d = a^2*b^3 →
    M*d+z = z^2+1 → Nat.Coprime ((z+1)*d) M →
    ∀ s p : ℕ, p.Prime → M = s*p^3 → s < p^2 →
    (∀ q : ℕ, q.Prime → q ∣ s → q^5 ≤ M) →
    ∃ q : ℕ, q.Prime ∧ q ∣ s ∧ ¬ q^2 ∣ s

theorem main : H1 → H2 → OMA.R_mo_432432_R2_H1_R1.H3 := by
  intro h1 h2 z d a b M
  by_cases h : z ≤ 300
  · exact h1 z d a b M h
  · exact h2 z d a b M (Nat.lt_of_not_ge h)

end OMA.R_mo_432432_R2_H1_R1_H3_R1
