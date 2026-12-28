import OMAStatements.S_arxiv_2610_32789
import Mathlib

/-!
# Binary vs Larger-Alphabet Split of Asymptotic Sequence Count (arxiv-2610.32789)

Splits `T q n (2 * h) =Θ[atTop] q ^ n / n ^ h` (`q ≥ 2, h ≥ 1`) into the binary alphabet
case `q = 2` and larger alphabets `3 ≤ q`.
-/

namespace OMA.R_arxiv_2610_32789_R2

open Filter OMA.S_arxiv_2610_32789

/-- Binary alphabet `q = 2` (`h ≥ 1`). -/
def H1 : Prop :=
  ∀ h ≥ 1, (fun n : ℕ => (T 2 n (2 * h) : ℝ)) =Θ[atTop] (fun n : ℕ => (2 : ℝ) ^ n / (n : ℝ) ^ h)

/-- Larger alphabets `3 ≤ q` (`h ≥ 1`). -/
def H2 : Prop :=
  ∀ q ≥ 3, ∀ h ≥ 1,
    (fun n : ℕ => (T q n (2 * h) : ℝ)) =Θ[atTop] (fun n : ℕ => (q : ℝ) ^ n / (n : ℝ) ^ h)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2610_32789.main := by
  intro h1 h2 q hq h hh
  by_cases hq2 : q = 2
  · subst hq2
    simpa using h1 h hh
  · exact h2 q (by omega) h hh

end OMA.R_arxiv_2610_32789_R2
