import OMAStatements.S_sort_23_elements
import Mathlib.Data.Nat.Factorial.Basic

/-
Reduction of `sort-23-elements` by symmetry breaking on the first comparison:
- `H1`: (a) Any decision tree of depth `≤ d` that sorts all permutations satisfying `rank 0 < rank 1`
  extends to a full sorting tree of depth `≤ d + 1` by comparing positions `0` and `1` first and
  relabeling the `no` branch by swapping `0` and `1`; (b) the information-theoretic lower bound
  `n! ≤ 2 ^ t.depth` for every sorting tree `t : Tree n`.
- `H2`: the equivalent open sorting record problem restricted to inputs with `rank 0 < rank 1`
  and depth at most 74.
-/

namespace OMA.R_sort_23_elements_R1

open OMA.S_sort_23_elements

def H1 : Prop :=
  (∀ (n d : ℕ) (hn : 2 ≤ n),
    (∃ t : Tree n, t.depth ≤ d ∧
      ∀ rank : Equiv.Perm (Fin n), rank ⟨0, by omega⟩ < rank ⟨1, by omega⟩ → t.run rank = rank.symm) →
    ∃ t : Tree n, t.depth ≤ d + 1 ∧ t.Sorts) ∧
  (∀ (n : ℕ) (t : Tree n), t.Sorts → Nat.factorial n ≤ 2 ^ t.depth)

def H2 : Prop :=
  ∃ t : Tree 23, t.depth ≤ 74 ∧
    ∀ rank : Equiv.Perm (Fin 23), rank ⟨0, by omega⟩ < rank ⟨1, by omega⟩ → t.run rank = rank.symm

theorem main : H1 → H2 → type_of% @OMA.S_sort_23_elements.main := by
  rintro ⟨hsym, -⟩ h2
  exact hsym 23 74 (by omega) h2

end OMA.R_sort_23_elements_R1
