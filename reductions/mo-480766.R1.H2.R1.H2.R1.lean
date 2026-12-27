import OMAReductions.R_mo_480766_R1_H2_R1

/-!
Split H2 at L = 300.
-/

namespace OMA.R_mo_480766_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ L : ℕ, L ≤ 300 → ∃ U : ℕ, ∀ q u : ℕ, 0 < q → L < u → U < u →
    (∃ a b t : ℕ, a ^ 2 + b ^ 2 + 1 = u ^ 3 ∧ t ^ 2 ≡ a [MOD q]) →
    ∃ v : ℕ, L < v ∧ v < u ∧
      ∃ a b t : ℕ, a ^ 2 + b ^ 2 + 1 = v ^ 3 ∧ t ^ 2 ≡ a [MOD q]

def H2 : Prop :=
  ∀ L : ℕ, 300 < L → ∃ U : ℕ, ∀ q u : ℕ, 0 < q → L < u → U < u →
    (∃ a b t : ℕ, a ^ 2 + b ^ 2 + 1 = u ^ 3 ∧ t ^ 2 ≡ a [MOD q]) →
    ∃ v : ℕ, L < v ∧ v < u ∧
      ∃ a b t : ℕ, a ^ 2 + b ^ 2 + 1 = v ^ 3 ∧ t ^ 2 ≡ a [MOD q]

theorem main : H1 → H2 → OMA.R_mo_480766_R1_H2_R1.H2 := by
  intro h1 h2 L
  by_cases h : L ≤ 300
  · exact h1 L h
  · exact h2 L (Nat.lt_of_not_ge h)

end OMA.R_mo_480766_R1_H2_R1_H2_R1
