import OMAReductions.R_oeis_a223893_R1_H2_R2

/-!
Refine H2 at N = 400.
-/

namespace OMA.R_oeis_a223893_R1_H2_R2_H2_R1

open Finset

def H1 : Prop :=
  ∀ N : ℕ, 200 < N → N ≤ 400 → N%2 = 0 →
    let R := (range N).filter fun x => 2 < x ∧ x%2 = 1 ∧ x^2 < x.minFac^5
    let A := fun n : ℕ => ∏ p ∈ n.primeFactors.erase 2, (p-1)
    let D := fun n : ℕ => ∏ p ∈ n.primeFactors.erase 2, (p-2)
    let W := fun x y : ℕ => 2 < x ∧ 2 < y ∧ x%2 = 1 ∧ y%2 = 1 ∧ x ≠ y ∧
      (x+y = N ∨ x+y+2 = N)
    let M := ((range N ×ˢ range N) ×ˢ range N).filter fun z =>
      let p := z.1.1
      let q := z.1.2
      let y := z.2
      W (p*q) y ∧ p.Prime ∧ q.Prime ∧ p ≤ q ∧ q^2 < p^3 ∧ y^2 < y.minFac^5
    N * D N * D (N-2) * (2*M.card) ≤
      R.card^2 * (A N * D (N-2) + A (N-2) * D N)

def H2 : Prop :=
  ∀ N : ℕ, 400 < N → N%2 = 0 →
    let R := (range N).filter fun x => 2 < x ∧ x%2 = 1 ∧ x^2 < x.minFac^5
    let A := fun n : ℕ => ∏ p ∈ n.primeFactors.erase 2, (p-1)
    let D := fun n : ℕ => ∏ p ∈ n.primeFactors.erase 2, (p-2)
    let W := fun x y : ℕ => 2 < x ∧ 2 < y ∧ x%2 = 1 ∧ y%2 = 1 ∧ x ≠ y ∧
      (x+y = N ∨ x+y+2 = N)
    let M := ((range N ×ˢ range N) ×ˢ range N).filter fun z =>
      let p := z.1.1
      let q := z.1.2
      let y := z.2
      W (p*q) y ∧ p.Prime ∧ q.Prime ∧ p ≤ q ∧ q^2 < p^3 ∧ y^2 < y.minFac^5
    N * D N * D (N-2) * (2*M.card) ≤
      R.card^2 * (A N * D (N-2) + A (N-2) * D N)

theorem main : H1 → H2 → OMA.R_oeis_a223893_R1_H2_R2.H2 := by
  intro h1 h2 N hlo
  by_cases h : N ≤ 400
  · exact h1 N hlo h
  · exact h2 N (Nat.lt_of_not_ge h)

end OMA.R_oeis_a223893_R1_H2_R2_H2_R1
