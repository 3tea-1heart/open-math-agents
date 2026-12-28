import OMAReductions.R_Oppermann_oppermann_conjecture_parts_ii_R1

/-!
# Split of `Oppermann.oppermann_conjecture.parts.ii.R1.H2` by Parity of `x`

Separates `1000 < x` into even `x = 2*k` (`501 ≤ k`, interval `(4k^2, 4k^2 + 2k)`) and odd
`x = 2*k + 1` (`500 ≤ k`, interval `((2k+1)^2, (2k+1)*(2k+2))`), proving unconditionally that
any prime in the odd-`x` interval satisfies `x^2 + 2 ≤ p`.
-/

namespace OMA.R_Oppermann_oppermann_conjecture_parts_ii_R1_H2_R4

/-- Oppermann's conjecture part (ii) for even `x = 2 * k` (`501 ≤ k`). -/
def H1 : Prop :=
  ∀ k : ℕ, 501 ≤ k → ∃ p ∈ Finset.Ioo ((2 * k) ^ 2) ((2 * k) * (2 * k + 1)), p.Prime

/-- Oppermann's conjecture part (ii) for odd `x = 2 * k + 1` (`500 ≤ k`), with `p ≥ x^2 + 2`. -/
def H2 : Prop :=
  ∀ k : ℕ, 500 ≤ k →
    ∃ p ∈ Finset.Ioo ((2 * k + 1) ^ 2 + 1) ((2 * k + 1) * (2 * k + 2)), p.Prime

theorem main : H1 → H2 → OMA.R_Oppermann_oppermann_conjecture_parts_ii_R1.H2 := by
  intro h1 h2 x hx
  rcases Nat.even_or_odd' x with ⟨k, rfl | rfl⟩
  · exact h1 k (by omega)
  · obtain ⟨p, hp, hprime⟩ := h2 k (by omega)
    simp only [Finset.mem_Ioo] at hp ⊢
    exact ⟨p, ⟨by omega, hp.2⟩, hprime⟩

end OMA.R_Oppermann_oppermann_conjecture_parts_ii_R1_H2_R4
