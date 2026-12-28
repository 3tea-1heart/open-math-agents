import OMAReductions.R_OeisA195441_conjecture_R1_H2_R1_H1_R1

/-!
Split H2 at q = 300.
-/

namespace OMA.R_OeisA195441_conjecture_R1_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ q p j : ℕ, q ≤ 300 → q.Prime → 61 < q → q % 30 = 1 →
    p.Prime → p = Nat.maxPrimeFac (q+1) → q+1 = p*(p^j+1) →
    ∃ p : ℕ, p.Prime ∧ ¬p ∣ q-1 ∧ p ≤ (p.digits (q-2)).sum

def H2 : Prop :=
  ∀ q p j : ℕ, 300 < q → q.Prime → 61 < q → q % 30 = 1 →
    p.Prime → p = Nat.maxPrimeFac (q+1) → q+1 = p*(p^j+1) →
    ∃ p : ℕ, p.Prime ∧ ¬p ∣ q-1 ∧ p ≤ (p.digits (q-2)).sum

theorem main : H1 → H2 → OMA.R_OeisA195441_conjecture_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 q p j
  by_cases h : q ≤ 300
  · exact h1 q p j h
  · exact h2 q p j (Nat.lt_of_not_ge h)

end OMA.R_OeisA195441_conjecture_R1_H2_R1_H1_R1_H2_R1
