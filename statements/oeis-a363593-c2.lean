-- corrects: oeis-a363593
import Mathlib

/-!
# OEIS A363593: numbers k such that A359804(k) and A359804(k+1) are both odd

Source: https://oeis.org/A363593
Credit: Sudharsan Rajendiran

A359804: b(1) = 1, b(2) = 2; thereafter let p be the smallest prime that does not divide
b(n-2) b(n-1); then b(n) is the smallest multiple of p not yet in the sequence.
A363593 lists the k with b(k) and b(k+1) both odd. The question (David James Sycamore, Jun 2023): is
A363593 infinite?

What changed: the original statement also contained the further conjecture of the page, that 2q
follows two successive odd terms for every prime q > 11. It is left out.

Conventions: terms n is the list b(1), ..., b(n+2); b has offset 1 (b 0 is a junk value and is
not used: all indices in the statement are >= 1). Multiples are required to be positive.
-/

namespace OMA.S_oeis_a363593_c2

/-- The next term after the list l = [b(1), ..., b(m)] (m >= 2). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧
    sInf {p : ℕ | p.Prime ∧ ¬ p ∣ l.getD (l.length - 2) 0 * l.getLastD 0} ∣ m ∧ m ∉ l}

/-- terms n = [b(1), ..., b(n + 2)]. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1, 2]
  | n + 1 => terms n ++ [next (terms n)]

/-- A359804(n), offset 1. -/
noncomputable def b (n : ℕ) : ℕ :=
  (terms n).getD (n - 1) 0

theorem main :
    Set.Infinite {k : ℕ | 1 ≤ k ∧ Odd (b k) ∧ Odd (b (k + 1))} := by
  sorry

end OMA.S_oeis_a363593_c2
