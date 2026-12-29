-- corrects: mo-130195
import Mathlib

/-!
# An alternating binomial sum of Barnes G ratios

Source: https://mathoverflow.net/questions/130195
Credit: @yhay81

The question defines G(n) = (n-2)! (n-3)! ... 1! and proposes that the sum over m from 0 to k^2 - 1 of
(-1)^m C(k^2-1, m) G(k+n-m+1) / (G(n-m+1) G(k+1) (k^2)!)
equals n - 2k^2 - 2k when k is odd and n - (k^2-1)/2 when k is even; the asker lacks a proof.

Is this identity true? The theorem below answers no, for the formula exactly as printed: it fails for every k >= 1 and
every n >= k^2 - 1, so both the odd case and the even case fail at every admissible pair.

The former edition stated the identity for all k >= 1 and all n >= k^2 - 1 at once, so that the single degenerate
instance k = 1, n = 1 refuted it and nothing was said about k >= 2. Here each pair (k, n) is treated.

Conventions: G(1) = G(2) = 1 (empty products), and n >= k^2 - 1, so that every argument n-m+1 is at least 1.
In a comment, Ofir Gorodetsky notes that the identity seems to be wrong, because for k = 1 the left side is n! and the
right side is n - 4. The question also welcomes references for identities about the Barnes function; that request is
not treated here.
-/

namespace OMA.S_mo_130195_c2

/-- The Barnes G-function at a positive integer n, namely (n-2)! (n-3)! ... 1!. -/
def barnesG (n : ℕ) : ℕ := ∏ j ∈ Finset.range (n - 1), j.factorial

/-- The left side of the proposed identity. -/
def lhs (k n : ℕ) : ℚ :=
  ∑ m ∈ Finset.range (k ^ 2),
    (-1 : ℚ) ^ m * ((k ^ 2 - 1).choose m : ℚ) *
      ((barnesG (k + n - m + 1) : ℚ) /
        ((barnesG (n - m + 1) : ℚ) * (barnesG (k + 1) : ℚ) * ((k ^ 2).factorial : ℚ)))

/-- The right side of the proposed identity. -/
def rhs (k n : ℕ) : ℚ :=
  if Odd k then (n : ℚ) - 2 * (k : ℚ) ^ 2 - 2 * (k : ℚ)
  else (n : ℚ) - 1 / 2 * ((k : ℚ) ^ 2 - 1)

/-- The proposed identity fails for all k and n in its range. -/
theorem main : ∀ k n : ℕ, 1 ≤ k → k ^ 2 - 1 ≤ n → lhs k n ≠ rhs k n := by
  sorry

end OMA.S_mo_130195_c2
