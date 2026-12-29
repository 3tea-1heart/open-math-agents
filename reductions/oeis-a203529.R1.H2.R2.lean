import OMAReductions.R_oeis_a203529_R1
import Mathlib

-- Reduction oeis-a203529.R1.H2.R2
-- Credit: @TheBeems
-- Separate an exact identity for arbitrary lists from a signed correlation
-- bound for the nonprime prefix. Correlation itself need not be nonnegative:
-- for n = 900 and q = 31 it is -42. The diagonal correction matters.

namespace OMA.R_oeis_a203529_R1_H2_R2
open Finset OMA.S_oeis_a203529

theorem floorSum (n q : ℕ) (hq : 0 < q) :
    2 * (∑ j ∈ range n, j / q) + q * (n / q) * (n / q + 1) = 2 * n * (n / q) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have h0 := Nat.div_add_mod n q
    have h1 := Nat.div_add_mod (n+1) q
    have m0 := Nat.mod_lt n hq
    have m1 := Nat.mod_lt (n+1) hq
    by_cases e : (n+1) / q = n / q
    · rw [e]
      nlinarith only [ih]
    · have gt : n / q < (n+1) / q := by
        by_contra! h
        have le := Nat.mul_le_mul_left q (show (n+1)/q + 1 ≤ n/q by omega)
        rw [Nat.mul_add, Nat.mul_one] at le
        omega
      have le := Nat.mul_le_mul_left q (show n/q + 1 ≤ (n+1)/q by omega)
      rw [Nat.mul_add, Nat.mul_one] at le
      have eq : q * (n/q + 1) = n + 1 := by rw [Nat.mul_add, Nat.mul_one]; omega
      have step : (n+1)/q = n/q + 1 := by
        calc
          _ = (q * (n/q + 1))/q := congrArg (fun x => x / q) eq.symm
          _ = _ := Nat.mul_div_cancel_left _ hq
      rw [step]
      nlinarith only [ih, eq]

-- The term X 0 removes the diagonal of the ordered-pair count for odd q.
def H1 : Prop :=
  ∀ (f : ℕ → ℕ) (n q : ℕ), Odd q →
    let X := fun i => ((Icc 1 n).filter fun j => f j % q = i).card
    let a := n / q
    (∑ i ∈ range q, ((X i : ℤ) - a) * ((X ((q-i)%q) : ℤ) - a)) + 2 * (n : ℤ) * a =
      2 * ((∑ j ∈ Icc 1 n, ∑ i ∈ Ico 1 j, if q ∣ f i + f j then 1 else 0 : ℕ) : ℤ) +
        X 0 + (q : ℤ) * (a : ℤ) ^ 2

-- Only the complementary negative correlation has to be controlled.
def H2 : Prop :=
  ∀ n p r : ℕ, 1 ≤ n → p.Prime → 3 ≤ p → 1 ≤ r → r < n → p ^ r < n →
    let q := p ^ r
    let X := fun i => ((Icc 1 n).filter fun j => c j % q = i).card
    let a := n / q
    (X 0 : ℤ) ≤ (∑ i ∈ range q, ((X i : ℤ) - a) * ((X ((q-i)%q) : ℤ) - a)) +
      (q : ℤ) * a

theorem main : H1 → H2 → OMA.R_oeis_a203529_R1.H2 := by
  intro count bound n p r hn hp hp3 hr hrn
  by_cases h : p ^ r < n
  · have ho : Odd (p ^ r) := (hp.odd_of_ne_two (by omega)).pow
    have hc := count c n (p^r) ho
    have hb := bound n p r hn hp hp3 hr hrn h
    have hf := congrArg (fun x : ℕ => (x : ℤ)) (floorSum n (p^r) (by positivity))
    dsimp only at hc hb hf
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] at hf
    apply Int.ofNat_le.mp
    linarith only [hc, hb, hf]
  · have hz : (∑ j ∈ range n, j / p ^ r) = 0 := by
      apply sum_eq_zero
      intro j hj
      exact Nat.div_eq_of_lt (lt_of_lt_of_le (mem_range.mp hj) (Nat.le_of_not_gt h))
    rw [hz]
    exact Nat.zero_le _

end OMA.R_oeis_a203529_R1_H2_R2
