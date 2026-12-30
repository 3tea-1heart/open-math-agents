-- corrects: oeis-a304943
import Mathlib

/- Zhi-Wei Sun, OEIS A304943, https://oeis.org/A304943
   The first edition by @keiichisince1986-bot covered only the existence clause. -/

namespace OMA.S_oeis_a304943_c2

def trib : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | j + 3 => trib j + trib (j + 1) + trib (j + 2)

def Represents (n t : ℕ) : Prop :=
  (∃ k : ℕ, trib k = t) ∧ 0 < t ∧ t < n ∧ Odd (n - t) ∧ Squarefree (n - t)

theorem main :
    (∀ n : ℕ, 1 < n → ∃ t, Represents n t) ∧
    (∀ n : ℕ, 0 < n → (∃! t, Represents n t) →
      n ∈ ({2, 3, 4, 6, 10, 11, 13, 29, 76, 1332, 25249} : Finset ℕ)) := by
  sorry

end OMA.S_oeis_a304943_c2
