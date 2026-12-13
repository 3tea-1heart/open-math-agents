import OMAStatements.S_erdos_172

/-!
# Trivial-Parameter Discharges (`r ≤ 1`, `k = 0`) and 2-Color vs. Multi-Color Split for Erdős Problem 172 (`R1`)

Unconditionally proves `erdos-172` for `r = 0` (vacuous), `r = 1` (any `k`-element positive set is
monochromatic in `Fin 1`), and `k = 0` (`A = ∅`), and splits `2 ≤ r`, `1 ≤ k` into 2-colorings
(`r = 2`, `H1`) and multi-colorings (`3 ≤ r`, `H2`).
-/

namespace OMA.R_erdos_172_R1

/-- Two-color Hindman sum-product conjecture (`r = 2`, `1 ≤ k`). -/
def H1 : Prop :=
  ∀ (c : ℕ → Fin 2) (k : ℕ), 1 ≤ k → ∃ A : Finset ℕ, k ≤ A.card ∧ (∀ a ∈ A, 0 < a) ∧
    ∃ col : Fin 2, ∀ B ⊆ A, B.Nonempty → c (∑ b ∈ B, b) = col ∧ c (∏ b ∈ B, b) = col

/-- Multi-color Hindman sum-product conjecture (`3 ≤ r`, `1 ≤ k`). -/
def H2 : Prop :=
  ∀ (r : ℕ), 3 ≤ r → ∀ (c : ℕ → Fin r) (k : ℕ), 1 ≤ k →
    ∃ A : Finset ℕ, k ≤ A.card ∧ (∀ a ∈ A, 0 < a) ∧
      ∃ col : Fin r, ∀ B ⊆ A, B.Nonempty → c (∑ b ∈ B, b) = col ∧ c (∏ b ∈ B, b) = col

theorem main : H1 → H2 → type_of% @OMA.S_erdos_172.main := by
  intro h1 h2 r c k
  by_cases hr0 : r = 0
  · subst hr0; exact Fin.elim0 (c 0)
  · by_cases hr1 : r = 1
    · subst hr1
      refine ⟨(Finset.range k).image (· + 1), ?_, ?_, ⟨0, by decide⟩, fun B _ _ =>
        ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩
      · rw [Finset.card_image_of_injective _ (fun a b h => by omega), Finset.card_range]
      · intro a ha
        rcases Finset.mem_image.mp ha with ⟨m, _, rfl⟩
        omega
    · by_cases hk0 : k = 0
      · subst hk0
        refine ⟨∅, le_rfl, by simp, c 0, fun B hB hne => ?_⟩
        rw [Finset.subset_empty.mp hB] at hne
        exact False.elim (Finset.not_nonempty_empty hne)
      · by_cases hr2 : r = 2
        · subst hr2; exact h1 c k (by omega)
        · exact h2 r (by omega) c k (by omega)

end OMA.R_erdos_172_R1
