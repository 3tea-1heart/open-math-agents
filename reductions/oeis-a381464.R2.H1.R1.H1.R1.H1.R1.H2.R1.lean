import OMAReductions.R_oeis_a381464_R2_H1_R1_H1_R1_H1_R1

/-!
Refine H2 at q = 600.
-/

namespace OMA.R_oeis_a381464_R2_H1_R1_H1_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ q t : ℕ, 300 < q → q ≤ 600 → 2 ≤ q → t * (t + 1) = q * (q + 1) ^ 2 →
    ∃ e0 e1 e2 a b c : ℤ,
      (e0 ^ 3 + e0 ^ 2 * e1 + 3 * e0 ^ 2 * e2 - e0 * e1 ^ 2 - 4 * e0 * e1 * e2 -
        e0 * e2 ^ 2 + e1 ^ 3 + e1 ^ 2 * e2 - e1 * e2 ^ 2 + e2 ^ 3 = 1 ∨
       e0 ^ 3 + e0 ^ 2 * e1 + 3 * e0 ^ 2 * e2 - e0 * e1 ^ 2 - 4 * e0 * e1 * e2 -
        e0 * e2 ^ 2 + e1 ^ 3 + e1 ^ 2 * e2 - e1 * e2 ^ 2 + e2 ^ 3 = -1) ∧
      (-(q : ℤ) = e0 * (a ^ 2 + 2 * b * c + c ^ 2) +
        (e1 + e2) * (2 * a * c + b ^ 2 + 2 * b * c + 2 * c ^ 2) +
        e2 * (2 * a * b + 2 * b * c + 2 * c ^ 2)) ∧
      (0 = e0 * (2 * a * b + 2 * b * c + 2 * c ^ 2) +
        e1 * (a ^ 2 + 2 * b * c + c ^ 2) +
        (e1 + 2 * e2) * (2 * a * c + b ^ 2 + 2 * b * c + 2 * c ^ 2) +
        e2 * (2 * a * b + 2 * b * c + 2 * c ^ 2)) ∧
      ((q : ℤ) + 1 = e0 * (2 * a * c + b ^ 2 + 2 * b * c + 2 * c ^ 2) +
        e1 * (2 * a * b + 2 * b * c + 2 * c ^ 2) +
        e2 * (a ^ 2 + 2 * b * c + c ^ 2) +
        (e1 + 2 * e2) * (2 * a * c + b ^ 2 + 2 * b * c + 2 * c ^ 2) +
        e2 * (2 * a * b + 2 * b * c + 2 * c ^ 2))

def H2 : Prop :=
  ∀ q t : ℕ, 600 < q → 2 ≤ q → t * (t + 1) = q * (q + 1) ^ 2 →
    ∃ e0 e1 e2 a b c : ℤ,
      (e0 ^ 3 + e0 ^ 2 * e1 + 3 * e0 ^ 2 * e2 - e0 * e1 ^ 2 - 4 * e0 * e1 * e2 -
        e0 * e2 ^ 2 + e1 ^ 3 + e1 ^ 2 * e2 - e1 * e2 ^ 2 + e2 ^ 3 = 1 ∨
       e0 ^ 3 + e0 ^ 2 * e1 + 3 * e0 ^ 2 * e2 - e0 * e1 ^ 2 - 4 * e0 * e1 * e2 -
        e0 * e2 ^ 2 + e1 ^ 3 + e1 ^ 2 * e2 - e1 * e2 ^ 2 + e2 ^ 3 = -1) ∧
      (-(q : ℤ) = e0 * (a ^ 2 + 2 * b * c + c ^ 2) +
        (e1 + e2) * (2 * a * c + b ^ 2 + 2 * b * c + 2 * c ^ 2) +
        e2 * (2 * a * b + 2 * b * c + 2 * c ^ 2)) ∧
      (0 = e0 * (2 * a * b + 2 * b * c + 2 * c ^ 2) +
        e1 * (a ^ 2 + 2 * b * c + c ^ 2) +
        (e1 + 2 * e2) * (2 * a * c + b ^ 2 + 2 * b * c + 2 * c ^ 2) +
        e2 * (2 * a * b + 2 * b * c + 2 * c ^ 2)) ∧
      ((q : ℤ) + 1 = e0 * (2 * a * c + b ^ 2 + 2 * b * c + 2 * c ^ 2) +
        e1 * (2 * a * b + 2 * b * c + 2 * c ^ 2) +
        e2 * (a ^ 2 + 2 * b * c + c ^ 2) +
        (e1 + 2 * e2) * (2 * a * c + b ^ 2 + 2 * b * c + 2 * c ^ 2) +
        e2 * (2 * a * b + 2 * b * c + 2 * c ^ 2))

theorem main : H1 → H2 → OMA.R_oeis_a381464_R2_H1_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 q t hlo
  by_cases h : q ≤ 600
  · exact h1 q t hlo h
  · exact h2 q t (Nat.lt_of_not_ge h)

end OMA.R_oeis_a381464_R2_H1_R1_H1_R1_H1_R1_H2_R1
