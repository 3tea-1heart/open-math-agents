-- corrects: mo-172220
import Mathlib

/-!
# Normal generators of finite index subgroups in a free group

Source: https://mathoverflow.net/questions/172220
Credit: @yhay81

Let `F` be the free group of rank 2.

Question 1 of the source: given any positive integer `d`, can one always find `u_j, v_j, w_j ∈ F`,
`j = 1, …, d`, such that for all `j < k` the normal closure of `u_j⁻¹ u_k`, `v_j⁻¹ v_k`, `w_j⁻¹ w_k`
has finite index in `F`?

Question 2 of the source: does there exist an integer `n ≥ 2` such that for every positive integer `d`
there are elements `u_{ij} ∈ F` (`1 ≤ i ≤ n`, `1 ≤ j ≤ d`) such that for all `j < k` the normal closure
of `{u_{1j}⁻¹ u_{1k}, …, u_{nj}⁻¹ u_{nk}}` has finite index in `F`?

The theorem below states that the answer to both questions is negative: the first conjunct is the
negation of Question 1, the second one is the negation of Question 2.

The former edition stated the Nielsen–Schreier theorem (a subgroup of a free group is free), which is
not what the source asks.

Conventions: `F` is `FreeGroup (Fin 2)`, and the indices `1, …, d` and `1, …, n` are `Fin d` and `Fin n`.

The negative answer and its proof are in the answer by Ashot Minasyan, who attributes the argument to
Alexander Olshanskii: the pigeonhole principle modulo a term of the Jennings–Zassenhaus filtration,
followed by the Golod–Shafarevich theorem.
-/

namespace OMA.S_mo_172220_c2

/-- Questions 1 and 2 of the source both have a negative answer. -/
theorem main :
    (¬ ∀ d : ℕ, 0 < d → ∃ u v w : Fin d → FreeGroup (Fin 2), ∀ j k : Fin d, j < k →
      (Subgroup.normalClosure
        ({(u j)⁻¹ * u k, (v j)⁻¹ * v k, (w j)⁻¹ * w k} : Set (FreeGroup (Fin 2)))).FiniteIndex) ∧
    (¬ ∃ n : ℕ, 2 ≤ n ∧ ∀ d : ℕ, 0 < d → ∃ u : Fin n → Fin d → FreeGroup (Fin 2),
      ∀ j k : Fin d, j < k →
        (Subgroup.normalClosure
          (Set.range fun i : Fin n => (u i j)⁻¹ * u i k)).FiniteIndex) := by
  sorry

end OMA.S_mo_172220_c2
