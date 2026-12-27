import OMAReductions.R_oeis_a358616_R2
import Mathlib

/-!
# Eventual small columns from a harmonic exceptional set

Credit: @Zihanbubu. Source: https://oeis.org/A358616 and R2 by @micmor624.

Charge row r the weight 1/(r+1) just once if there is a value at least
four anywhere between columns 1 and 2r. Summability allows an infinite
set of exceptions. It ensures a good row in each late interval [n,2n).
Absolute differences then propagate its bound to any fixed column.
No pointwise control of when an individual column settles is assumed.
-/

namespace OMA.R_oeis_a358616_R2_H2_R1

open Finset Filter OMA.S_oeis_a358616
open scoped Topology

def H1 : Prop :=
  ∀ u : ℕ → ℝ, Summable u →
    ∃ B : ℕ, ∀ n ≥ B, ∃ r ∈ Ico n (2*n), u r < 1 / (2*(n : ℝ))

def H2 : Prop :=
  Summable (fun r : ℕ =>
    if ∃ j ∈ Icc 1 (2*r), 4 ≤ row r j then 1 / ((r : ℝ)+1) else 0)

theorem main : H1 → H2 → OMA.R_oeis_a358616_R2.H2 := by
  intro windows weight k hk
  obtain ⟨B, hb⟩ := windows _ weight
  refine ⟨2*(B+k+1), ?_⟩
  intro m hm
  let n := m / 2
  obtain ⟨r, hr, small⟩ := hb n (by unfold n; omega)
  obtain ⟨hn, hn'⟩ := mem_Ico.mp hr
  have good (j : ℕ) (h : 1 ≤ j) (h' : j ≤ 2*r) : row r j < 4 := by
    by_contra! e
    have bad : ∃ i ∈ Icc 1 (2*r), 4 ≤ row r i := ⟨j, mem_Icc.mpr ⟨h,h'⟩, e⟩
    change (if ∃ i ∈ Icc 1 (2*r), 4 ≤ row r i then 1 / ((r : ℝ)+1) else 0) < _ at small
    rw [if_pos bad] at small
    have le : (r : ℝ) + 1 ≤ 2*(n : ℝ) := by exact_mod_cast (show r+1 ≤ 2*n by omega)
    exact (not_lt_of_ge (one_div_le_one_div_of_le (by positivity) le)) small
  have prop (t j : ℕ) (h : 1 ≤ j) (h' : j+t ≤ 2*r) : row (r+t) j < 4 := by
    induction t generalizing j with
    | zero => exact good j h h'
    | succ t ih =>
      have hu := ih (j+1) (by omega) (by omega)
      have hv := ih j h (by omega)
      rw [← Nat.add_assoc, row]
      unfold Nat.dist
      omega
  have nm : 2*n ≤ m ∧ m ≤ 2*n+1 ∧ k < n := by unfold n; omega
  have hmr : r ≤ m := by omega
  have h := prop (m-r) k hk (by omega)
  rwa [Nat.add_sub_of_le hmr] at h

end OMA.R_oeis_a358616_R2_H2_R1
