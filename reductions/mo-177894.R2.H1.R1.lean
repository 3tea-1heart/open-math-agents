import OMAReductions.R_mo_177894_R2

/-!
# Structural Invariants of Proper Cyclic Triangle Modules in mo-177894.R2.H1

In an `n`-vertex tournament `e`, any proper cyclic triangle module `A = {a, b, c} ≠ Finset.univ`
with `e a b ∧ e b c ∧ e c a` has pairwise distinct vertices, exact cardinality `A.card = 3`,
ambient order `4 ≤ n`, and uniform exterior orientation `(∀ u ∈ A, e z u) ∨ (∀ u ∈ A, e u z)`
for every `z ∉ A`.
-/

namespace OMA.R_mo_177894_R2_H1_R1

open OMA.S_mo_177894

/-- Cardinality, order lower bound `4 ≤ n`, and uniform exterior orientation of proper cyclic triangle modules. -/
def H1 : Prop :=
  ∀ {n : ℕ} {e : Fin n → Fin n → Prop}, IsTournament e →
    ∀ A : Finset (Fin n), A ≠ Finset.univ →
      (∀ z ∉ A, ∀ u ∈ A, ∀ v ∈ A, e z u ↔ e z v) →
      ∀ a b c : Fin n, A = {a, b, c} → e a b → e b c → e c a →
        a ≠ b ∧ b ≠ c ∧ c ≠ a ∧ A.card = 3 ∧ 4 ≤ n ∧
          ∀ z ∉ A, (∀ u ∈ A, e z u) ∨ (∀ u ∈ A, e u z)

/-- Exclusion of proper cyclic triangle modules with `A.card = 3`, `4 ≤ n`, and uniform exterior orientation. -/
def H2 : Prop :=
  ∃ K N : ℕ, ∀ k n : ℕ, K ≤ k → N ≤ n → 4 ≤ n → ∀ e : Fin n → Fin n → Prop,
    IsTournament e → HasDominationNumber e k → IsMinimumOrder (n := n) k →
    ∀ A : Finset (Fin n), A ≠ Finset.univ → A.card = 3 →
      (∀ z ∉ A, (∀ u ∈ A, e z u) ∨ (∀ u ∈ A, e u z)) →
      ¬ ∃ a b c, a ≠ b ∧ b ≠ c ∧ c ≠ a ∧ A = {a, b, c} ∧ e a b ∧ e b c ∧ e c a

theorem main : H1 → H2 → OMA.R_mo_177894_R2.H1 := by
  rintro h1 ⟨K, N, h2⟩
  refine ⟨K, N, fun k n hk hn e ht hg hm A hprop hmod ⟨a, b, c, hA, hab, hbc, hca⟩ => ?_⟩
  obtain ⟨hab', hbc', hca', hcard, hn4, hunif⟩ := h1 ht A hprop hmod a b c hA hab hbc hca
  exact h2 k n hk hn hn4 e ht hg hm A hprop hcard hunif ⟨a, b, c, hab', hbc', hca', hA, hab, hbc, hca⟩

end OMA.R_mo_177894_R2_H1_R1
