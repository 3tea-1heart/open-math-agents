import OMAReductions.R_oeis_a004000_R3_H2_R1
import Mathlib

/-!
# RATS via overflows and erased zeros

Credit: @Zihanbubu. Source: https://oeis.org/A004000, the residue-three branch
of R3 and its six-digit cutoff in R3.H2.R1.

An overflow is a reverse-add sum reaching the next power of ten. A zero in
the sum becomes a leading zero under sorting. H1 concerns a single arbitrary
decimal addition and sort. H2 compares two counts on blocks of even length
after a transient. It asks only about local additions: no bound on the size
of any iterate and no collision is assumed. Width and transient can depend
on the seed. The block endpoints suffice for the finite range argument.
-/

namespace OMA.R_oeis_a004000_R3_H2_R1_H2_R1

open Finset OMA.S_oeis_a004000

def H1 : Prop :=
  ∀ x : ℕ, (Nat.digits 10 (rats x)).length + (Nat.digits 10 (x + rev x)).count 0 ≤
    (Nat.digits 10 x).length +
      (if 10 ^ (Nat.digits 10 x).length ≤ x + rev x then 1 else 0)

def H2 : Prop :=
  ∀ m : ℕ, (Nat.digits 10 m).SortedGE → m % 9 = 3 → 6 < (Nat.digits 10 m).length →
    ∃ b w : ℕ, 0 < w ∧ ∀ k : ℕ,
      let x := fun j : ℕ => rats^[2 * (b + w * k) + j] m
      (∑ j ∈ range (2 * w),
        if 10 ^ (Nat.digits 10 (x j)).length ≤ x j + rev (x j) then 1 else (0 : ℕ)) ≤
      ∑ j ∈ range (2 * w), (Nat.digits 10 (x j + rev (x j))).count 0

theorem main : H1 → H2 → OMA.R_oeis_a004000_R3_H2_R1.H2 := by
  intro step blocks m hs hm hl
  obtain ⟨b, w, hw, balance⟩ := blocks m hs hm hl
  let t := fun k : ℕ => b + w * k
  let y := fun k : ℕ => rats^[2 * t k] m
  have bound (k : ℕ) : (Nat.digits 10 (y k)).length ≤ (Nat.digits 10 (y 0)).length := by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      let x := fun j : ℕ => rats^[2 * t k + j] m
      let z := fun j : ℕ => (Nat.digits 10 (x j + rev (x j))).count 0
      let c := fun j : ℕ =>
        if 10 ^ (Nat.digits 10 (x j)).length ≤ x j + rev (x j) then 1 else (0 : ℕ)
      have hb : (∑ j ∈ range (2*w), c j) ≤ ∑ j ∈ range (2*w), z j := balance k
      have account (a : ℕ) : (Nat.digits 10 (x a)).length + ∑ j ∈ range a, z j ≤
          (Nat.digits 10 (y k)).length + ∑ j ∈ range a, c j := by
        induction a with
        | zero => simp [x, y]
        | succ a ha =>
          have hx : x (a + 1) = rats (x a) := by
            simp only [x, ← Nat.add_assoc, Function.iterate_succ_apply']
          have hj : (Nat.digits 10 (rats (x a))).length + z a ≤
              (Nat.digits 10 (x a)).length + c a := step (x a)
          rw [hx, sum_range_succ, sum_range_succ]
          omega
      have hend : y (k+1) = x (2*w) := by
        unfold y x t
        rw [Nat.mul_succ, ← Nat.add_assoc, Nat.mul_add 2 (b + w*k)]
      rw [hend]
      have := account (2*w)
      omega
  let F : ℕ → Fin (10 ^ (Nat.digits 10 (y 0)).length) := fun k =>
    ⟨y k, lt_of_lt_of_le (Nat.lt_base_pow_length_digits (by decide : 1 < 10))
      (Nat.pow_le_pow_right (by decide : 0 < 10) (bound k))⟩
  have hit {k l : ℕ} (h : k < l) (e : F k = F l) :
      ∃ i p : ℕ, 0 < p ∧ (rats^[2])^[i + p] m = (rats^[2])^[i] m := by
    have ht : t k < t l := Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left h hw) b
    refine ⟨t k, t l - t k, Nat.sub_pos_of_lt ht, ?_⟩
    rw [Nat.add_sub_of_le ht.le, ← Function.iterate_mul, ← Function.iterate_mul]
    exact (congrArg Fin.val e).symm
  by_contra h
  apply not_injective_infinite_finite F
  intro k l e
  rcases lt_trichotomy k l with hl' | hl' | hl'
  · exact (h (hit hl' e)).elim
  · exact hl'
  · exact (h (hit hl' e.symm)).elim

end OMA.R_oeis_a004000_R3_H2_R1_H2_R1
