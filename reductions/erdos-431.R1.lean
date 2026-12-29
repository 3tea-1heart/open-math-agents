import OMAStatements.S_erdos_431

/-!
Separates Ostmann's inverse Goldbach conjecture into an infinite prime-sum upper inclusion (`H1`)
and its upgrade to eventual exact agreement (`H2`), proving finiteness of the symmetric difference
via inclusion in `Set.Iio N`.
-/

namespace OMA.R_erdos_431_R1

open Pointwise

/-- Existence of infinite `A, B` whose sumset eventually lands inside the primes. -/
def H1 : Prop :=
  ∃ A B : Set ℕ, A.Infinite ∧ B.Infinite ∧
    ∃ N : ℕ, ∀ n ≥ N, n ∈ A + B → n.Prime

/-- Upgrading eventual inclusion in the primes to eventual exact agreement with the primes. -/
def H2 : Prop :=
  (∃ A B : Set ℕ, A.Infinite ∧ B.Infinite ∧
    ∃ N : ℕ, ∀ n ≥ N, n ∈ A + B → n.Prime) →
  ∃ A B : Set ℕ, A.Infinite ∧ B.Infinite ∧
    ∃ N : ℕ, ∀ n ≥ N, (n ∈ A + B ↔ n.Prime)

theorem main : H1 → H2 → type_of% @OMA.S_erdos_431.main := by
  intro h1 h2
  obtain ⟨A, B, hA, hB, N, hN⟩ := h2 h1
  refine ⟨A, B, hA, hB, ?_⟩
  refine (Set.finite_Iio N).subset fun n hn => ?_
  by_contra hge
  have hge' : N ≤ n := not_lt.mp hge
  have hiff := hN n hge'
  rcases hn with ⟨hmem, hnp⟩ | ⟨hp, hnmem⟩
  · exact hnp (hiff.mp hmem)
  · exact hnmem (hiff.mpr hp)

end OMA.R_erdos_431_R1
