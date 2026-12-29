import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R14_H2_R1_H3_R1

/-!
# Full-Set Discharge (`A = range P`), Nonemptiness (`1 ≤ |A|`), and `k = 4` vs. `k ≥ 5` Split for Erdős Problem 142 (`R1.H2.R14.H2.R1.H3.R1.H1`)

Unconditionally establishes two structural simplifications for the cyclic supersaturation leaf
`Erdos142.erdos_142.variants.lower.R1.H2.R14.H2.R1.H3.R1.H1`:
1. For any `P ≥ 1`, the density hypothesis `P ≤ 2 ^ ((m + 1) * i) * A.card` forces `1 ≤ A.card`.
2. When `A = Finset.range P` (full density `A.card = P`), every pair `(a, d) ∈ range P × range P`
   satisfies `(a + t * d) % P ∈ range P` for `P ≥ 1`, so the count is `P ^ 2` and the inequality
   `P ^ 2 ≤ 2 ^ (2 ^ (m * i)) * P ^ 2` holds unconditionally, restricting to proper subsets
   `A.card < P`.
3. Splits the progression length `4 ≤ k` into:
   - `H1`: 4-term arithmetic progressions (`k = 4`);
   - `H2`: longer arithmetic progressions (`5 ≤ k`).
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R14_H2_R1_H3_R1_H1_R1

open Filter

private lemma full_set_count {k P : ℕ} (hP : 0 < P) :
    (((Finset.range P).product (Finset.range P)).filter
      (fun p => ∀ t : Fin k, (p.1 + t.val * p.2) % P ∈ Finset.range P)).card = P ^ 2 := by
  have hfilt : ((Finset.range P).product (Finset.range P)).filter
      (fun p => ∀ t : Fin k, (p.1 + t.val * p.2) % P ∈ Finset.range P) =
      (Finset.range P).product (Finset.range P) := by
    refine Finset.filter_true_of_mem fun p _ t => ?_
    exact Finset.mem_range.mpr (Nat.mod_lt _ hP)
  rw [hfilt]
  simp [sq]

/-- Quantitative cyclic supersaturation for 4-term APs on proper nonempty subsets (`1 ≤ |A| < P`). -/
def H1 : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∀ᶠ i : ℕ in atTop,
    ∀ᶠ P : ℕ in atTop, ∀ A : Finset ℕ, A ⊆ Finset.range P → 1 ≤ A.card → A.card < P →
      P ≤ 2 ^ ((m + 1) * i) * A.card →
      P ^ 2 ≤ 2 ^ (2 ^ (m * i)) *
        (((Finset.range P).product (Finset.range P)).filter
          (fun p => ∀ t : Fin 4, (p.1 + t.val * p.2) % P ∈ A)).card

/-- Quantitative cyclic supersaturation for `k`-term APs (`5 ≤ k`) on proper nonempty subsets
(`1 ≤ |A| < P`). -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ m : ℕ, 0 < m ∧ ∀ᶠ i : ℕ in atTop,
    ∀ᶠ P : ℕ in atTop, ∀ A : Finset ℕ, A ⊆ Finset.range P → 1 ≤ A.card → A.card < P →
      P ≤ 2 ^ ((m + 1) * i) * A.card →
      P ^ 2 ≤ 2 ^ (2 ^ (m * i)) *
        (((Finset.range P).product (Finset.range P)).filter
          (fun p => ∀ t : Fin k, (p.1 + t.val * p.2) % P ∈ A)).card

theorem main :
    H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R14_H2_R1_H3_R1.H1 := by
  intro h1 h2 k hk
  have hbranch : ∃ m : ℕ, 0 < m ∧ ∀ᶠ i : ℕ in atTop,
      ∀ᶠ P : ℕ in atTop, ∀ A : Finset ℕ, A ⊆ Finset.range P → 1 ≤ A.card → A.card < P →
        P ≤ 2 ^ ((m + 1) * i) * A.card →
        P ^ 2 ≤ 2 ^ (2 ^ (m * i)) *
          (((Finset.range P).product (Finset.range P)).filter
            (fun p => ∀ t : Fin k, (p.1 + t.val * p.2) % P ∈ A)).card := by
    by_cases hk4 : k = 4
    · subst hk4; exact h1
    · exact h2 k (by omega)
  obtain ⟨m, hm, hi⟩ := hbranch
  refine ⟨m, hm, ?_⟩
  filter_upwards [hi] with i hPi
  filter_upwards [hPi, eventually_ge_atTop 1] with P hP hP1 A hsub hdens
  have hApos : 1 ≤ A.card := by
    by_contra h0
    have hcard0 : A.card = 0 := by omega
    rw [hcard0, mul_zero] at hdens
    omega
  have hAle : A.card ≤ P := by
    have := Finset.card_le_card hsub
    rwa [Finset.card_range] at this
  by_cases hfull : A.card = P
  · have hAeq : A = Finset.range P :=
      Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_range, hfull])
    rw [hAeq, full_set_count (by omega)]
    have hpow : 1 ≤ 2 ^ (2 ^ (m * i)) := Nat.one_le_two_pow
    nlinarith
  · exact hP A hsub hApos (by omega) hdens

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R14_H2_R1_H3_R1_H1_R1
