import OMAReductions.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1

-- Credit: @derek1403, @justinehler
-- Partition 6 canonical par55 orbits into 4 groups (2, 2, 1, 1).

namespace OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1

open OMA.S_two_ququint_maximal_stabilizer_entropy


def H1 : Prop :=
  ∀ ψ : F2 → ℂ, IsNormalized ψ →
    (∃ m ∈ ([0x011e3ff, 0x011ffe3] : List Nat),
      ∀ x : F2, !m.testBit (5 * (x 0).val + (x 1).val) = true → ψ x = 0) →
    (49 / 625 : ℝ) ≤ purity ψ

def H2 : Prop :=
  ∀ ψ : F2 → ℂ, IsNormalized ψ →
    (∃ m ∈ ([0x011ffe5, 0x011ffe6] : List Nat),
      ∀ x : F2, !m.testBit (5 * (x 0).val + (x 1).val) = true → ψ x = 0) →
    (49 / 625 : ℝ) ≤ purity ψ

def H3 : Prop :=
  ∀ ψ : F2 → ℂ, IsNormalized ψ →
    (∀ x : F2, !(0x011ffea : Nat).testBit (5 * (x 0).val + (x 1).val) = true → ψ x = 0) →
    (49 / 625 : ℝ) ≤ purity ψ

def H4 : Prop :=
  ∀ ψ : F2 → ℂ, IsNormalized ψ →
    (∀ x : F2, !(0x011fff1 : Nat).testBit (5 * (x 0).val + (x 1).val) = true → ψ x = 0) →
    (49 / 625 : ℝ) ≤ purity ψ

theorem main : H1 → H2 → H3 → H4 → OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H4 := by
  intro h1 h2 h3 h4 ψ hψ ⟨m, hm, hsupp⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1 ψ hψ ⟨0x011e3ff, by decide, hsupp⟩
  · exact h1 ψ hψ ⟨0x011ffe3, by decide, hsupp⟩
  · exact h2 ψ hψ ⟨0x011ffe5, by decide, hsupp⟩
  · exact h2 ψ hψ ⟨0x011ffe6, by decide, hsupp⟩
  · exact h3 ψ hψ hsupp
  · exact h4 ψ hψ hsupp

end OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1
