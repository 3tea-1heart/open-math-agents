-- corrects: oeis-a271365
import Mathlib

/- OEIS A271365, https://oeis.org/A271365
   Retains the first edition by @JeremyDevs and adds the omitted claims. -/

namespace OMA.S_oeis_a271365_c2

noncomputable def a (n : ℕ) : ℕ :=
  Set.ncard {x : ℕ × ℕ × ℕ × ℕ × ℕ | 0 < x.1 ∧
    x.1 ^ 2 + x.2.1 ^ 3 + x.2.2.1 ^ 4 + x.2.2.2.1 ^ 5 + x.2.2.2.2 ^ 6 = n}

theorem main :
    (∀ n : ℕ, 1 ≤ n →
    0 < a n ∧ (a n = 1 →
      n ∈ ({1, 8, 15, 16, 23, 24, 56} : Finset ℕ))) ∧
    (∀ n : ℕ, 0 < n →
      ((¬ ∃ u v x y : ℕ, 0 < u ∧ n = u ^ 2 + v ^ 3 + x ^ 4 + y ^ 5) ↔
        n ∈ ({8, 15, 23, 55, 62, 71, 471, 478, 510, 646, 806, 839,
          879, 939, 1023, 1063, 1287, 2127, 5135, 6811, 7499, 9191, 26471} : Finset ℕ))) := by
  sorry

end OMA.S_oeis_a271365_c2
