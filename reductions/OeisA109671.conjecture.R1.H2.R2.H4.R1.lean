import OMAReductions.R_OeisA109671_conjecture_R1_H2_R2
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_OeisA109671_conjecture_R1_H2_R2_H4_R1
open OeisA109671

def H1 : Prop :=
  ∀ B k : Nat,
    (∀ j, 0 < j → j < 3 * 2 ^ k → a (B + j) = 3 * a j) ↔
    ∃ b, B = b * 2 ^ k ∧ a (b + 2) = 3 ∧ ∀ i ≤ k, a (b * 2 ^ i + 1) = 3

-- The block condition reduces to k + 3 scalar equalities.
-- This permits a pass over the dyadic towers without matching any long blocks.
def H2 : Prop :=
  let walk (n : Nat) : Nat :=
    Nat.rec (motive := fun _ => Nat) 1
      (fun t v => if a (t + 1) ≤ v then v - a (t + 1) else v + a (t + 1)) n
  let mass (n : Nat) : Nat :=
    Nat.rec (motive := fun _ => Nat) 0 (fun t acc => acc + a (t + 1)) n
  ∀ A : Nat, ∃ b k q : Nat,
    (a (b + 2) = 3 ∧ ∀ i ≤ k + 1, a (b * 2 ^ i + 1) = 3) ∧
    walk (b * 2 ^ (k + 1)) = 3 * q + 2 ∧ q + A ≤ mass (6 * 2 ^ k - 1)

theorem main : H1 → H2 → OMA.R_OeisA109671_conjecture_R1_H2_R2.H4 := by
  intro geom supply A
  obtain ⟨b,k,q,h,e,c⟩ := supply A
  refine ⟨b * 2 ^ (k + 1), k, q, ?_, e, c⟩
  have g := (geom _ _).2 ⟨b,rfl,h⟩
  intro j hj hlt
  apply g j hj
  rw [pow_succ]
  omega

end OMA.R_OeisA109671_conjecture_R1_H2_R2_H4_R1
