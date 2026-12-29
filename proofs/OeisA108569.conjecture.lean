import FormalConjectures.OEIS.«108569»

open Nat OeisA108569

-- Credit: @saientropy for the original disproof, @c10-glitch for the prior shortening.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/383b53aa66943d03f268b96450923e3e4f43fa3e/proofs/OeisA108569.conjecture.lean
-- Counterexample by Tetif, https://mathworld.wolfram.com/FiroozbakhtsParityConjecture.html
-- Counting the earlier term 1 places the witness strictly after the first term.
theorem OMA.disproof : ¬ (type_of% @OeisA108569.conjecture) := by
  intro h
  have ha : A 5095354107 := by
    simp only [A, totient_eq_div_primeFactors_mul]
    decide +kernel
  have he := h (count A 5095354107)
    (count_strict_mono (by decide : A 1) (by decide : 1 < 5095354107))
  rw [a, nth_count ha] at he
  exact absurd he (by decide)
