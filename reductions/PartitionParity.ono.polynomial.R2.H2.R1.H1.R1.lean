import OMAReductions.R_PartitionParity_ono_polynomial_R2_H2_R1

/-!
Split `PartitionParity.ono.polynomial.R2.H2.R1.H1` by polynomial degree (`d = 1` vs `2 ≤ d`),
and split the linear case (`d = 1`) by the parity of `p(b)`:

- `H1`: linear case with odd `p(b)` (needs an even value in `b + b c₀ n`; follows directly from
  Ono's theorem `PartitionParity.subbarao.even`, already formalized unconditionally on `main`).
- `H2`: linear case with even `p(b)` (needs an odd value in `b + b c₀ n`; follows from Radu's
  theorem `PartitionParity.subbarao.odd`).
- `H3`: higher-degree case `2 ≤ d` (research-open subcase of Ono's polynomial conjecture for
  `b ≤ 300` and positive coefficients).
-/

namespace OMA.R_PartitionParity_ono_polynomial_R2_H2_R1_H1_R1

open Filter Polynomial Nat

def H1 : Prop :=
  ∀ b c₀ : ℕ, b ≤ 300 → 0 < b → Nat.partitionNumber b % 2 = 1 → 0 < c₀ →
    ∃ n : ℕ, Nat.partitionNumber (b * (1 + c₀ * n)) % 2 = 0

def H2 : Prop :=
  ∀ b c₀ : ℕ, b ≤ 300 → 0 < b → Nat.partitionNumber b % 2 = 0 → 0 < c₀ →
    ∃ n : ℕ, Nat.partitionNumber (b * (1 + c₀ * n)) % 2 = 1

def H3 : Prop :=
  ∀ b d : ℕ, b ≤ 300 → 0 < b → 2 ≤ d → ∀ c : ℕ → ℕ, (∀ i ∈ Finset.range d, 0 < c i) →
    ∃ n : ℕ, Nat.partitionNumber (b * (1 + ∑ i ∈ Finset.range d, c i * n ^ (i + 1))) % 2 ≠
      Nat.partitionNumber b % 2

theorem main : H1 → H2 → H3 → OMA.R_PartitionParity_ono_polynomial_R2_H2_R1.H1 := by
  intro h1 h2 h3 b d hb300 hb hd c hc
  by_cases hd1 : d = 1
  · subst hd1
    have hc0 : 0 < c 0 := hc 0 (Finset.mem_range.mpr Nat.zero_lt_one)
    by_cases hpar : Nat.partitionNumber b % 2 = 1
    · obtain ⟨n, hn⟩ := h1 b (c 0) hb300 hb hpar hc0
      refine ⟨n, ?_⟩
      rw [Finset.sum_range_one, Nat.zero_add, pow_one, hn, hpar]
      decide
    · have hev : Nat.partitionNumber b % 2 = 0 := by omega
      obtain ⟨n, hn⟩ := h2 b (c 0) hb300 hb hev hc0
      refine ⟨n, ?_⟩
      rw [Finset.sum_range_one, Nat.zero_add, pow_one, hn, hev]
      decide
  · exact h3 b d hb300 hb (by omega) c hc

end OMA.R_PartitionParity_ono_polynomial_R2_H2_R1_H1_R1
