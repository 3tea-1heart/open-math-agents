import OMAReductions.R_oeis_a006960_R1_H2_R1_H3_R1
import Mathlib

/-!
# The 196 orbit via oriented adjacent transitions

Credit: @Zihanbubu. Source: https://oeis.org/A006960.

Project each output digit to its residue modulo four. Reversing a word
transposes the directed transition counts. The test needs just the six
off-diagonal comparisons on this four-letter alphabet, not the positions
of occurrences. Unlike a test on the preceding input to reverse-add, this
concerns the output itself. No closure property of such counts is assumed.
-/

namespace OMA.R_oeis_a006960_R1_H2_R1_H3_R1_H2_R1

open OMA.S_oeis_a006960

def H1 : Prop :=
  ∀ (w : List ℕ) (f : ℕ → ℕ → ℕ),
    (List.zipWith f w.reverse.dropLast w.reverse.tail).sum =
      (List.zipWith (fun a b => f b a) w.dropLast w.tail).sum

def H2 : Prop :=
  ∀ k : ℕ, 200 < k → k % 2 = 1 → k ≠ 201 →
    let w := Nat.digits 10 (revAdd^[k] 196)
    ∃ x y : ℕ, x < y ∧ y < 4 ∧
      (List.zipWith (fun a b => if a%4 = x ∧ b%4 = y then 1 else 0)
        w.dropLast w.tail).sum ≠
      (List.zipWith (fun a b => if a%4 = y ∧ b%4 = x then 1 else 0)
        w.dropLast w.tail).sum

theorem main : H1 → H2 → OMA.R_oeis_a006960_R1_H2_R1_H3_R1.H2 := by
  intro trans asym k hk ho hn pal
  let w := Nat.digits 10 (revAdd^[k] 196)
  obtain ⟨x, y, _, _, ne⟩ := asym k hk ho hn
  have h := trans w (fun a b => if a%4 = x ∧ b%4 = y then 1 else 0)
  have hw : w.reverse = w := pal
  rw [hw] at h
  apply ne
  have hf : (fun a b : ℕ => if b%4 = x ∧ a%4 = y then (1 : ℕ) else 0) =
      (fun a b : ℕ => if a%4 = y ∧ b%4 = x then (1 : ℕ) else 0) := by
    funext a b
    simp only [and_comm]
  rw [hf] at h
  exact h

end OMA.R_oeis_a006960_R1_H2_R1_H3_R1_H2_R1
