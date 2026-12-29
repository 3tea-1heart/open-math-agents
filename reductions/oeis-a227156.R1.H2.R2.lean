import OMAReductions.R_oeis_a227156_R1
import Mathlib

-- Reduction oeis-a227156.R1.H2.R2
-- Credit: @TheBeems
-- After sieving small primes, a nonsquare 1 mod 8 can have only
-- one large prime remaining, necessarily 1 mod 8 itself.
namespace OMA.R_oeis_a227156_R1_H2_R2
open Finset OMA.S_oeis_a227156
open scoped Classical

-- The square-root cutoff is taken separately for each residual.
def H1 : Prop :=
  ∀ m : ℕ, m % 8 = 1 →
    (∀ p : ℕ, p.Prime → p * p ≤ m → Even (m.factorization p)) →
    (¬ ∃ p : ℕ, p.Prime ∧ m < p * p ∧ p % 8 = 1 ∧ p ∣ m) →
    IsSquare m

-- Count indices, so even overlapping prime obstructions are charged once.
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    let R := fun k => 8 * (n - s k / 2) + 1
    let A := (Icc 2 (n+1)).filter fun k =>
      s k / 2 ≤ n ∧ ∀ p : ℕ, p.Prime → p * p ≤ R k → Even ((R k).factorization p)
    (A.filter fun k => ∃ p : ℕ, p.Prime ∧ R k < p * p ∧ p % 8 = 1 ∧ p ∣ R k).card < A.card

theorem main : H1 → H2 → OMA.R_oeis_a227156_R1.H2 := by
  intro square count n hn
  classical
  let R := fun k => 8 * (n - s k / 2) + 1
  let A := (Icc 2 (n+1)).filter fun k =>
    s k / 2 ≤ n ∧ ∀ p : ℕ, p.Prime → p * p ≤ R k → Even ((R k).factorization p)
  let bad := fun k => ∃ p : ℕ, p.Prime ∧ R k < p * p ∧ p % 8 = 1 ∧ p ∣ R k
  have hlt : (A.filter bad).card < A.card := count n hn
  have ex : ∃ k ∈ A, ¬ bad k := by
    by_contra! allbad
    have he : A.filter bad = A := filter_eq_self.mpr allbad
    rw [he] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨k, hk, good⟩ := ex
  obtain ⟨hi, hle, hsmall⟩ := mem_filter.mp hk
  obtain ⟨u, hu⟩ := square (R k) (by unfold R; omega) hsmall good
  have huodd : u % 2 = 1 := by
    by_contra h
    have he : u = 2 * (u / 2) := by omega
    have hfour : u * u = 4 * ((u / 2) * (u / 2)) := by
      calc
        _ = (2 * (u / 2)) * (2 * (u / 2)) := congrArg (fun j => j * j) he
        _ = _ := by ring
    unfold R at hu
    omega
  let t := u / 2
  have ht : u = 2 * t + 1 := by unfold t; omega
  have heq : 8 * (n - s k / 2) + 1 = 4 * (t * (t + 1)) + 1 := by
    calc
      _ = u * u := hu
      _ = _ := by rw [ht]; ring
  exact ⟨t, k, (mem_Icc.mp hi).1, by omega⟩

end OMA.R_oeis_a227156_R1_H2_R2
