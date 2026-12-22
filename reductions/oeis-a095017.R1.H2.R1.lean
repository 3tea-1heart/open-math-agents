import OMAReductions.R_oeis_a095017_R1

namespace OMA.R_oeis_a095017_R1_H2_R1

/-- Modulo-30 twin-prime wheel sieve: for any `p > 30` with `p % 30 ∈ {11, 17, 29}`, both `p` and `p + 2` are coprime to `30`, so prime trial division starting at `7 ≤ q` up to `√(p + 2)` suffices for `(p.Prime ∧ (p + 2).Prime)`. -/
def H1 : Prop :=
  ∀ p : ℕ, 30 < p → p % 30 ∈ ({11, 17, 29} : Finset ℕ) →
    (∀ q : ℕ, q.Prime → 7 ≤ q → q ^ 2 ≤ p + 2 → ¬ q ∣ p ∧ ¬ q ∣ p + 2) →
    p.Prime ∧ (p + 2).Prime

/-- Existence of a dyadic candidate `2^n < p ≤ 2^(n + 1)` (`n > 24`) in the admissible residue classes `p % 30 ∈ {11, 17, 29}` surviving prime division for `7 ≤ q` with `q^2 ≤ p + 2`. -/
def H2 : Prop :=
  ∀ n : ℕ, 24 < n →
    ∃ p : ℕ, 2 ^ n < p ∧ p ≤ 2 ^ (n + 1) ∧ p % 30 ∈ ({11, 17, 29} : Finset ℕ) ∧
      (∀ q : ℕ, q.Prime → 7 ≤ q → q ^ 2 ≤ p + 2 → ¬ q ∣ p ∧ ¬ q ∣ p + 2)

theorem main : H1 → H2 → OMA.R_oeis_a095017_R1.H2 := by
  intro h1 h2 n hn _
  obtain ⟨p, hlo, hhi, h30, hsieve⟩ := h2 n hn
  have h25 : 30 < 2 ^ n := by
    have : 2 ^ 5 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    omega
  obtain ⟨hp1, hp2⟩ := h1 p (by omega) h30 hsieve
  exact ⟨p, hlo, hhi, hp1, hp2⟩

end OMA.R_oeis_a095017_R1_H2_R1
