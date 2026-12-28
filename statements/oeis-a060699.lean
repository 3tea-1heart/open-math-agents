import Mathlib

/-!
# OEIS A060699. Extending the 1.221 prime sequence
Source: https://oeis.org/A060699
Credit: @Polymath45

The OEIS title fixes the decimal prefix 2.084551112207285611. The offset is 1.
The comments assert indefinite continuation under an explicit nearest-prime
hypothesis. Use precisely the radius (log Y(n))²/2 there, at each continuation
step after the twenty terms obtained from the printed decimal. We require
the shift bound only at candidates A with that prefix and prime earlier terms.
This states the conditional extension, without replacing the explicit bound
by a big-O gap estimate or claiming it follows from such an estimate.
-/
namespace OMA.S_oeis_a060699

noncomputable def C : ℝ := (1221:ℝ)/1000

noncomputable def X (A : ℝ) (n : ℕ) := A ^ (C^n)
noncomputable def Y (A : ℝ) (n : ℕ) := ⌊X A n⌋₊

def Prefix (A : ℝ) : Prop :=
  (2084551112207285611:ℝ)/10^18 ≤ A ∧ A < (2084551112207285612:ℝ)/10^18

def ShiftBound : Prop :=
  ∀ (A : ℝ), Prefix A → ∀ n : ℕ, 21 ≤ n →
    (∀ i : ℕ, 1 ≤ i → i < n → Nat.Prime (Y A i)) →
    ∃ p : ℕ, Nat.Prime p ∧ |(p:ℝ) - (Y A n:ℝ)| ≤ (Real.log (Y A n:ℝ))^2 / 2

def data : List ℕ :=
  [2, 2, 3, 5, 7, 11, 19, 37, 83, 223, 739, 3181, 18911, 166679, 2376391, 60953117, 3202432763,
    403823050201]

theorem main : ShiftBound → ∃ A : ℝ, Prefix A ∧
    (∀ n : ℕ, 1 ≤ n → n ≤ 18 → Y A n = data.getD (n - 1) 0) ∧
    (∀ n : ℕ, 1 ≤ n → Nat.Prime (Y A n)) := by
  sorry

end OMA.S_oeis_a060699
