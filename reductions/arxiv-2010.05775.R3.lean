import OMAStatements.S_arxiv_2010_05775
import Mathlib

/-!
# Zero Discharge, Coefficient Symmetry, and Unit-vs-General Split of arxiv-2010.05775

Unconditionally discharges `r = 0` (`w = x = y = z = 0`) and uses symmetry in `(a, b)` to
reduce all positive coprime pairs `(a, b)` to `a ≤ b`, splitting `r > 0` into `a = 1`
(including `(1, 1)`) and strictly ordered `2 ≤ a < b`.
-/

namespace OMA.R_arxiv_2010_05775_R3

open OMA.S_arxiv_2010_05775

/-- Positive rationals represented with `a = 1` (`w^4 + b * x^4 + y^2 + z^2`). -/
def H1 : Prop :=
  ∀ b : ℕ, 0 < b → ∀ r : ℚ, 0 < r →
    ∃ w x y z : ℚ, r = w ^ 4 + (b : ℚ) * x ^ 4 + y ^ 2 + z ^ 2

/-- Positive rationals represented with coprime `2 ≤ a < b`. -/
def H2 : Prop :=
  ∀ a b : ℕ, 2 ≤ a → a < b → Nat.Coprime a b → ∀ r : ℚ, 0 < r →
    ∃ w x y z : ℚ, r = (a : ℚ) * w ^ 4 + (b : ℚ) * x ^ 4 + y ^ 2 + z ^ 2

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2010_05775.main := by
  intro h1 h2 a b ha hb hcop r hr
  rcases eq_or_lt_of_le hr with rfl | hrpos
  · exact ⟨0, 0, 0, 0, by norm_num⟩
  · rcases lt_trichotomy a b with hab | rfl | hba
    · by_cases ha1 : a = 1
      · subst ha1
        rcases h1 b hb r hrpos with ⟨w, x, y, z, hreq⟩
        exact ⟨w, x, y, z, by simpa using hreq⟩
      · exact h2 a b (by omega) hab hcop r hrpos
    · have ha1 : a = 1 := by simpa [Nat.Coprime] using hcop
      subst ha1
      rcases h1 1 (by decide) r hrpos with ⟨w, x, y, z, hreq⟩
      exact ⟨w, x, y, z, by simpa using hreq⟩
    · by_cases hb1 : b = 1
      · subst hb1
        rcases h1 a ha r hrpos with ⟨w, x, y, z, hreq⟩
        exact ⟨x, w, y, z, by rw [hreq]; push_cast; ring⟩
      · rcases h2 b a (by omega) hba hcop.symm r hrpos with ⟨w, x, y, z, hreq⟩
        exact ⟨x, w, y, z, by rw [hreq]; ring⟩

end OMA.R_arxiv_2010_05775_R3
