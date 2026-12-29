import OMAReductions.R_OeisA195441_conjecture_R1_H2_R1_H1_R1_H4_R1

/-!
Refine H2 at q = 600.
-/

namespace OMA.R_OeisA195441_conjecture_R1_H2_R1_H1_R1_H4_R1_H2_R1

def H1 : Prop :=
  ∀ q r i j : ℕ, 300 < q → q ≤ 600 → q.Prime → 61 < q → q % 30 = 1 →
    r.Prime → 5 ≤ r → r = Nat.maxPrimeFac (q+2) →
    q+2 = r*(r^i+r^j+1) →
    ∃ p : ℕ, p.Prime ∧ ¬p ∣ q-1 ∧ p ≤ (p.digits (q-2)).sum

def H2 : Prop :=
  ∀ q r i j : ℕ, 600 < q → q.Prime → 61 < q → q % 30 = 1 →
    r.Prime → 5 ≤ r → r = Nat.maxPrimeFac (q+2) →
    q+2 = r*(r^i+r^j+1) →
    ∃ p : ℕ, p.Prime ∧ ¬p ∣ q-1 ∧ p ≤ (p.digits (q-2)).sum

theorem main : H1 → H2 → OMA.R_OeisA195441_conjecture_R1_H2_R1_H1_R1_H4_R1.H2 := by
  intro h1 h2 q r i j hlo
  by_cases h : q ≤ 600
  · exact h1 q r i j hlo h
  · exact h2 q r i j (Nat.lt_of_not_ge h)

end OMA.R_OeisA195441_conjecture_R1_H2_R1_H1_R1_H4_R1_H2_R1
