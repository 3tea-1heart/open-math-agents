import OMAReductions.R_oeis_a239428_R1
import Mathlib

/-!
# Local second moments for uniqueness in Sun's A239428
Credit: @Zihanbubu. Source: https://oeis.org/A239428.

Partition the tail into disjoint triples. H1 asks for at least six
representations across the three diagonals combined. H2 bounds the
probability that two representations sampled independently and uniformly
from this pool have the same diagonal. In particular H2 is homogeneous
and allows the all-zero triple. Neither estimate specifies an individual
count. The threshold six is sharp for this argument: (1,2,2) passes H2. Both tail estimates
remain conjectural.
-/

namespace OMA.R_oeis_a239428_R1_H2_R1

open OMA.S_oeis_a239428

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2500000 in
private theorem small_cases :
  ∀ n : ℕ, 1 ≤ n → n ≤ 52 →
    (a n = 1 ↔ n ∈ ([8, 10, 11, 26, 33, 50, 52] : List ℕ)) := by
  have small : ∀ m : Fin 53, 1 ≤ m.val →
      (a m.val = 1 ↔ m.val ∈ ([8,10,11,26,33,50,52] : List ℕ)) := by
    decide +kernel
  intro n hn h
  exact small ⟨n, by omega⟩ hn

def H1 : Prop :=
  ∀ j : ℕ, 6 ≤ a (53+3*j) + a (54+3*j) + a (55+3*j)

def H2 : Prop :=
  ∀ j : ℕ, 8 * (a (53+3*j)^2 + a (54+3*j)^2 + a (55+3*j)^2) ≤
    3 * (a (53+3*j) + a (54+3*j) + a (55+3*j))^2

theorem main : H1 → H2 → OMA.R_oeis_a239428_R1.H2 := by
  intro g f n hn
  by_cases hl : n ≤ 52
  · exact small_cases n hn hl
  have excl (x y : ℕ) (hs : 6 ≤ 1+x+y)
      (hq : 8 * (1^2+x^2+y^2) ≤ 3*(1+x+y)^2) : False := by
    by_cases ht : x+y = 5
    · have hxy : x ≠ y := by omega
      rcases lt_or_gt_of_ne hxy with h|h
      · have hq' : 2*x*y+1 ≤ x^2+y^2 := by
          zify
          nlinarith [sq_nonneg ((y : ℤ) - x - 1)]
        nlinarith [congrArg (fun t : ℕ => t^2) ht]
      · have hq' : 2*x*y+1 ≤ x^2+y^2 := by
          zify
          nlinarith [sq_nonneg ((x : ℤ) - y - 1)]
        nlinarith [congrArg (fun t : ℕ => t^2) ht]
    have hb : 6 ≤ x+y := by omega
    have hsq : 2*x*y ≤ x^2+y^2 := by zify; nlinarith [sq_nonneg ((x : ℤ) - y)]
    nlinarith [Nat.mul_le_mul_right (x+y) hb]
  let j := (n-53)/3
  have cases3 : n = 53+3*j ∨ n = 54+3*j ∨ n = 55+3*j := by dsimp [j]; omega
  have hs := g j
  have hq := f j
  constructor
  · intro e
    exfalso
    rcases cases3 with r|r|r
    · rw [r] at e
      rw [e] at hs hq
      exact excl _ _ hs hq
    · rw [r] at e
      rw [e] at hs hq
      apply excl (a (53+3*j)) (a (55+3*j)) <;> first | omega | nlinarith
    · rw [r] at e
      rw [e] at hs hq
      apply excl (a (53+3*j)) (a (54+3*j)) <;> first | omega | nlinarith
  · intro hm
    have bound : n ≤ 52 := by
      simp at hm
      omega
    exact (hl bound).elim

end OMA.R_oeis_a239428_R1_H2_R1
