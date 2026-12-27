import OMAReductions.R_oeis_a002145_R4_H2_R1

/-!
Split H3 at e = 100300.
-/

namespace OMA.R_oeis_a002145_R4_H2_R1_H3_R1

def H1 : Prop :=
  ∀ e : ℕ, 100000 < e → e ≤ 100300 → e ≤ 100000000 → e % 12 = 10 →
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r % 12 = 5 ∧ s % 12 = 5 ∧ e = r + s

def H2 : Prop :=
  ∀ e : ℕ, 100300 < e → e ≤ 100000000 → e % 12 = 10 →
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ r % 12 = 5 ∧ s % 12 = 5 ∧ e = r + s

theorem main : H1 → H2 → OMA.R_oeis_a002145_R4_H2_R1.H3 := by
  intro h1 h2 e hn
  by_cases h : e ≤ 100300
  · exact h1 e hn h
  · exact h2 e (Nat.lt_of_not_ge h)

end OMA.R_oeis_a002145_R4_H2_R1_H3_R1
