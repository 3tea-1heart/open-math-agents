import OMAReductions.R_Green14_W_3_19_R1_H1_R1

/-!
Split H1 by 1 ∈ S vs 1 ∉ S.
-/

namespace OMA.R_Green14_W_3_19_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ (S : Finset ℕ), 1 ∈ S → S ⊆ Finset.range 348 →
    (∃ c ∈ S, 172 ≤ c ∧ c ≤ 176) →
    (∀ a d : ℕ, 0 < d → a ∈ S → a + d ∈ S → a + 2 * d ∉ S) →
    (∀ a d : ℕ, 0 < d → a + 18 * d < 348 → ∃ t : Fin 19, a + t.val * d ∈ S) →
    (∀ x : ℕ, x < 348 → x ∉ S → ∃ a d : ℕ, 0 < d ∧
      a ∈ insert x S ∧ a + d ∈ insert x S ∧ a + 2 * d ∈ insert x S) →
    6 ≤ (S.filter (fun x => ∃ d : Fin 19, 0 < 348 - x ∧
      348 - x ≤ 18 * (d.val + 1) ∧ (d.val + 1) ∣ (348 - x))).card →
    (∀ a h : ℕ, 0 < h → a + 54 * h = 348 →
      ¬ (∀ u ∈ ([17, 20, 22, 29, 31, 34] : List ℕ), a + u * h ∈ S)) →
    ∃ a d : ℕ, 0 < d ∧ a + 18 * d = 348 ∧ ∀ t : Fin 18, a + t.val * d ∉ S

def H2 : Prop :=
  ∀ (S : Finset ℕ), 1 ∉ S → S ⊆ Finset.range 348 →
    (∃ c ∈ S, 172 ≤ c ∧ c ≤ 176) →
    (∀ a d : ℕ, 0 < d → a ∈ S → a + d ∈ S → a + 2 * d ∉ S) →
    (∀ a d : ℕ, 0 < d → a + 18 * d < 348 → ∃ t : Fin 19, a + t.val * d ∈ S) →
    (∀ x : ℕ, x < 348 → x ∉ S → ∃ a d : ℕ, 0 < d ∧
      a ∈ insert x S ∧ a + d ∈ insert x S ∧ a + 2 * d ∈ insert x S) →
    6 ≤ (S.filter (fun x => ∃ d : Fin 19, 0 < 348 - x ∧
      348 - x ≤ 18 * (d.val + 1) ∧ (d.val + 1) ∣ (348 - x))).card →
    (∀ a h : ℕ, 0 < h → a + 54 * h = 348 →
      ¬ (∀ u ∈ ([17, 20, 22, 29, 31, 34] : List ℕ), a + u * h ∈ S)) →
    ∃ a d : ℕ, 0 < d ∧ a + 18 * d = 348 ∧ ∀ t : Fin 18, a + t.val * d ∉ S

theorem main : H1 → H2 → OMA.R_Green14_W_3_19_R1_H1_R1.H1 := by
  intro h1 h2 S
  by_cases h : 1 ∈ S
  · exact h1 S h
  · exact h2 S (h)

end OMA.R_Green14_W_3_19_R1_H1_R1_H1_R1
