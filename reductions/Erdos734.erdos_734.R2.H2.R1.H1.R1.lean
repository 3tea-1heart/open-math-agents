import OMAReductions.R_Erdos734_erdos_734_R2_H2_R1

/-!
# Parity split of the packing hypothesis for Erdős Problem 734

Splits `Erdos734.erdos_734.R2.H2.R1.H1` into the even and odd residue classes of `n`.
The two cases use the same packing predicate; their constants are combined with `max`.
-/

namespace OMA.R_Erdos734_erdos_734_R2_H2_R1_H1_R1

open Filter Finset

/-- Packing existence for sufficiently large even orders. -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ᶠ n : ℕ in atTop, Even n →
    ∃ (P : Finset (Finset (Fin n))) (d : ℕ),
      (∀ e ∈ P, 3 ≤ e.card ∧ e.card < n) ∧
      (∀ e ∈ P, ∀ f ∈ P, e ≠ f → (e ∩ f).card ≤ 1) ∧
      (∀ t : ℕ, {e ∈ P | e.card = t}.card ≤ d) ∧
      d ^ 2 ≤ C * n ∧ n.choose 2 ≤ (∑ e ∈ P, e.card.choose 2) + d

/-- Packing existence for sufficiently large odd orders. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ᶠ n : ℕ in atTop, Odd n →
    ∃ (P : Finset (Finset (Fin n))) (d : ℕ),
      (∀ e ∈ P, 3 ≤ e.card ∧ e.card < n) ∧
      (∀ e ∈ P, ∀ f ∈ P, e ≠ f → (e ∩ f).card ≤ 1) ∧
      (∀ t : ℕ, {e ∈ P | e.card = t}.card ≤ d) ∧
      d ^ 2 ≤ C * n ∧ n.choose 2 ≤ (∑ e ∈ P, e.card.choose 2) + d

theorem main : H1 → H2 → OMA.R_Erdos734_erdos_734_R2_H2_R1.H1 := by
  rintro ⟨C1, h1⟩ ⟨C2, h2⟩
  refine ⟨max C1 C2, ?_⟩
  filter_upwards [h1, h2] with n hn1 hn2
  rcases Nat.even_or_odd n with he | ho
  · rcases hn1 he with ⟨P, d, hP, hlin, hquota, hbd, hweight⟩
    exact ⟨P, d, hP, hlin, hquota,
      le_trans hbd (Nat.mul_le_mul_right n (le_max_left C1 C2)), hweight⟩
  · rcases hn2 ho with ⟨P, d, hP, hlin, hquota, hbd, hweight⟩
    exact ⟨P, d, hP, hlin, hquota,
      le_trans hbd (Nat.mul_le_mul_right n (le_max_right C1 C2)), hweight⟩

end OMA.R_Erdos734_erdos_734_R2_H2_R1_H1_R1
