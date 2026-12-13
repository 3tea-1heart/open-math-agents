import OMAReductions.R_Erdos32_erdos_32_R2_H2_R1

/-!
# Even/Odd Composite Decoupling via Shell Union for Erdős Problem 32 (`R2.H2.R1.H2`)

Reduces the sparse dyadic covering shell problem `Erdos32.erdos_32.R2.H2.R1.H2` by showing that the
coordinatewise union `B k := B₁ k ∪ B₂ k` of two `o(k^2)` dyadic shell families remains `o(k^2)`
(applying each sparsity bound at `2 * M` and using `|(B₁ j ∪ B₂ j)| ≤ |B₁ j| + |B₂ j|`), thereby
decoupling:
- `H1`: sparse dyadic covering shells for sufficiently large **even** non-prime integers `n`;
- `H2`: sparse dyadic covering shells for sufficiently large **odd** non-prime integers `n`.
-/

namespace OMA.R_Erdos32_erdos_32_R2_H2_R1_H2_R2

open scoped Classical

/-- Sparse dyadic covering shells for sufficiently large even non-primes. -/
def H1 : Prop :=
  ∃ B : ℕ → Finset ℕ,
    (∀ k : ℕ, ∀ a ∈ B k, 2 ^ k ≤ a ∧ a < 2 ^ (k + 1)) ∧
    (∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k → ∀ n : ℕ, 2 ^ k ≤ n → n < 2 ^ (k + 1) → ¬ n.Prime → Even n →
      ∃ p : ℕ, p.Prime ∧ ∃ j ≤ k, ∃ a ∈ B j, n = p + a) ∧
    (∀ M : ℕ, 1 ≤ M → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      M * (∑ j ∈ Finset.range (k + 1), (B j).card) ≤ k ^ 2)

/-- Sparse dyadic covering shells for sufficiently large odd non-primes. -/
def H2 : Prop :=
  ∃ B : ℕ → Finset ℕ,
    (∀ k : ℕ, ∀ a ∈ B k, 2 ^ k ≤ a ∧ a < 2 ^ (k + 1)) ∧
    (∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k → ∀ n : ℕ, 2 ^ k ≤ n → n < 2 ^ (k + 1) → ¬ n.Prime → Odd n →
      ∃ p : ℕ, p.Prime ∧ ∃ j ≤ k, ∃ a ∈ B j, n = p + a) ∧
    (∀ M : ℕ, 1 ≤ M → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      M * (∑ j ∈ Finset.range (k + 1), (B j).card) ≤ k ^ 2)

theorem main : H1 → H2 → OMA.R_Erdos32_erdos_32_R2_H2_R1.H2 := by
  rintro ⟨B₁, hB₁_range, ⟨K₁, hB₁_cov⟩, hB₁_sp⟩ ⟨B₂, hB₂_range, ⟨K₂, hB₂_cov⟩, hB₂_sp⟩
  refine ⟨fun k => B₁ k ∪ B₂ k, ?_, ?_, ?_⟩
  · intro k a ha
    rcases Finset.mem_union.mp ha with ha1 | ha2
    · exact hB₁_range k a ha1
    · exact hB₂_range k a ha2
  · refine ⟨max K₁ K₂, fun k hk n hn1 hn2 hnp => ?_⟩
    rcases Nat.even_or_odd n with hev | hodd
    · obtain ⟨p, hp, j, hjk, a, ha, heq⟩ := hB₁_cov k (le_trans (le_max_left _ _) hk) n hn1 hn2 hnp hev
      exact ⟨p, hp, j, hjk, a, Finset.mem_union_left _ ha, heq⟩
    · obtain ⟨p, hp, j, hjk, a, ha, heq⟩ := hB₂_cov k (le_trans (le_max_right _ _) hk) n hn1 hn2 hnp hodd
      exact ⟨p, hp, j, hjk, a, Finset.mem_union_right _ ha, heq⟩
  · intro M hM
    obtain ⟨K₁', hK₁'⟩ := hB₁_sp (2 * M) (by omega)
    obtain ⟨K₂', hK₂'⟩ := hB₂_sp (2 * M) (by omega)
    refine ⟨max K₁' K₂', fun k hk => ?_⟩
    have h1 := hK₁' k (le_trans (le_max_left _ _) hk)
    have h2 := hK₂' k (le_trans (le_max_right _ _) hk)
    have hsum : ∑ j ∈ Finset.range (k + 1), (B₁ j ∪ B₂ j).card ≤
        (∑ j ∈ Finset.range (k + 1), (B₁ j).card) + (∑ j ∈ Finset.range (k + 1), (B₂ j).card) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun j _ => Finset.card_union_le (B₁ j) (B₂ j)
    have hmul : 2 * (M * ∑ j ∈ Finset.range (k + 1), (B₁ j ∪ B₂ j).card) ≤ 2 * k ^ 2 := by
      calc
        2 * (M * ∑ j ∈ Finset.range (k + 1), (B₁ j ∪ B₂ j).card)
            = (2 * M) * ∑ j ∈ Finset.range (k + 1), (B₁ j ∪ B₂ j).card := by ring
        _ ≤ (2 * M) * ((∑ j ∈ Finset.range (k + 1), (B₁ j).card) +
              (∑ j ∈ Finset.range (k + 1), (B₂ j).card)) := Nat.mul_le_mul_left _ hsum
        _ = (2 * M) * (∑ j ∈ Finset.range (k + 1), (B₁ j).card) +
              (2 * M) * (∑ j ∈ Finset.range (k + 1), (B₂ j).card) := Nat.mul_add _ _ _
        _ ≤ k ^ 2 + k ^ 2 := Nat.add_le_add h1 h2
        _ = 2 * k ^ 2 := by ring
    exact Nat.le_of_mul_le_mul_left hmul (by norm_num)

end OMA.R_Erdos32_erdos_32_R2_H2_R1_H2_R2
