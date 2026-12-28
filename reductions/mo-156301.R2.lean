import OMAStatements.S_mo_156301

-- Reduction mo-156301.R2 of Distribution of digits of $pq$-adic idempotents (aka "automorphic numbers")
-- Credit: @adavidzh

namespace OMA.R_mo_156301_R2
open OMA.S_mo_156301
open Filter
open scoped Topology

/-- Even residues. -/
def H1 : Prop :=
  ∀ (p q : ℕ), p % 2 = 0 → p.Prime → q.Prime → p ≠ q →
      let base := p * q
      ∃ residue : ℕ → ℕ,
        (∀ n, residue n < base ^ n ∧
          Nat.ModEq (p ^ n) (residue n) 1 ∧ Nat.ModEq (q ^ n) (residue n) 0) ∧
        let digit (i : ℕ) := (residue (i + 1) / base ^ i) % base
        ∀ (length : ℕ), 0 < length → ∀ word : Fin length → Fin base,
          Tendsto
            (fun N : ℕ =>
              (((Finset.range N).filter
                (fun i => ∀ j : Fin length, digit (i + j.val) = (word j).val)).card : ℝ) / N)
            atTop (𝓝 (1 / (base : ℝ) ^ length))

/-- Odd residues. -/
def H2 : Prop :=
  ∀ (p q : ℕ), p % 2 ≠ 0 → p.Prime → q.Prime → p ≠ q →
      let base := p * q
      ∃ residue : ℕ → ℕ,
        (∀ n, residue n < base ^ n ∧
          Nat.ModEq (p ^ n) (residue n) 1 ∧ Nat.ModEq (q ^ n) (residue n) 0) ∧
        let digit (i : ℕ) := (residue (i + 1) / base ^ i) % base
        ∀ (length : ℕ), 0 < length → ∀ word : Fin length → Fin base,
          Tendsto
            (fun N : ℕ =>
              (((Finset.range N).filter
                (fun i => ∀ j : Fin length, digit (i + j.val) = (word j).val)).card : ℝ) / N)
            atTop (𝓝 (1 / (base : ℝ) ^ length))

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_156301.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro p q
  by_cases hc : p % 2 = 0
  · exact @h1 p q hc
  · exact @h2 p q hc

end OMA.R_mo_156301_R2
