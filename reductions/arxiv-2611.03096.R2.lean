import OMAStatements.S_arxiv_2611_03096
import Mathlib

/-!
# Mod-4 Split of Even-Order Complete-Word Triangle Bound (arxiv-2611.03096)

Splits `triangleCount n word ≤ n * (n - 2) / 3 - n / 6` for even `n` into doubly even
orders (`4 ∣ n`) and singly even orders (`n % 4 = 2`).
-/

namespace OMA.R_arxiv_2611_03096_R2

open OMA.S_arxiv_2611_03096

/-- Doubly even orders `4 ∣ n`. -/
def H1 : Prop :=
  ∀ (n : ℕ) (word : List Crossing), 4 ∣ n → Complete n word →
    triangleCount n word ≤ n * (n - 2) / 3 - n / 6

/-- Singly even orders `n % 4 = 2`. -/
def H2 : Prop :=
  ∀ (n : ℕ) (word : List Crossing), n % 4 = 2 → Complete n word →
    triangleCount n word ≤ n * (n - 2) / 3 - n / 6

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2611_03096.main := by
  intro h1 h2 n word hev hcomp
  rcases hev with ⟨k, rfl⟩
  rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · exact h1 (r + r + (r + r)) word ⟨r, by omega⟩ hcomp
  · exact h2 ((2 * r + 1) + (2 * r + 1)) word (by omega) hcomp

end OMA.R_arxiv_2611_03096_R2
