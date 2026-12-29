-- corrects: oeis-a267861
import Mathlib.Data.Finset.Basic

/- Zhi-Wei Sun, OEIS A267861, https://oeis.org/A267861
   The existence claim in the first edition by @Interne52105110
   is supplemented by the uniqueness restriction and the unshifted claim. -/

namespace OMA.S_oeis_a267861_c2

def quartic (u v w x y z : ℕ) : ℕ :=
  u ^ 4 + v ^ 4 + 2 * w ^ 4 + 3 * x ^ 4 + 4 * y ^ 4 + 6 * z ^ 4

def Represents (n : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ → Prop
  | (t, u, v, w, x, y, z) =>
      t ≤ 1 ∧ u ≤ v ∧ 0 < v ∧ n = 2 * t + quartic u v w x y z

theorem main :
    (∀ n : ℕ, 1 ≤ n → (∃ r, Represents n r) ∧
      ((∃! r, Represents n r) →
        n ∈ ({1, 2, 111, 127, 143, 158, 221, 223, 240, 460, 463, 480, 545,
          560, 561, 1455, 1695, 1776, 2175} : Finset ℕ))) ∧
    (∀ n : ℕ, 10000 < n → n ∉ ({10543, 17935, 37583, 40383, 78543} : Finset ℕ) →
      ∃ u v w x y z : ℕ, n = quartic u v w x y z) := by
  sorry

end OMA.S_oeis_a267861_c2
