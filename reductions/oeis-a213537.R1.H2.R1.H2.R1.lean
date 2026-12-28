import OMAReductions.R_oeis_a213537_R1_H2_R1
import Mathlib

-- Reduction oeis-a213537.R1.H2.R1.H2.R1
-- Credit: @TheBeems
-- An odd test index j with j+3 = v+4-m exposes a small divisor p.
-- An odd multiple m of p above 8 keeps this test strictly before the record.

namespace OMA.R_oeis_a213537_R1_H2_R1_H2_R1

open OMA.S_oeis_a213537

theorem run_sum (j k : ℕ) (le : j ≤ k)
    (ones : ∀ i, j ≤ i → i < k → d i = 1) :
    b j + k = b k + j := by
  induction k, le using Nat.le_induction with
  | base => rfl
  | succ k h ih =>
    have prev := ih (fun i hi hi' => ones i hi (by omega))
    have step := ones k h (by omega)
    unfold d at step
    omega

def H1 : Prop :=
  ∀ v : ℕ, 96457 < v → IsRecordDiff v →
    ∃ k : ℕ, k % 2 = 0 ∧ v = k + 7 ∧ b k = k + 7 + v

def H2 : Prop :=
  ∀ v : ℕ, 96457 < v → IsRecordDiff v →
    ∀ k : ℕ, v = k + 7 →
      max 24 (Nat.sqrt (v + 4)) ≤ k ∧
      ∀ i : ℕ, k ≤ i + max 24 (Nat.sqrt (v + 4)) → i < k → d i = 1

theorem main : H1 → H2 → OMA.R_oeis_a213537_R1_H2_R1.H2 := by
  intro locate run v hv recd
  obtain ⟨k, hk, hloc, hb⟩ := locate v hv recd
  obtain ⟨hlen, ones⟩ := run v hv recd k hloc
  refine Nat.prime_def_le_sqrt.mpr ⟨by omega, ?_⟩
  intro p hp hsmall hd
  have oddp : p % 2 = 1 := by
    by_contra hn
    have htwo : 2 ∣ p := by omega
    have hbad : 2 ∣ v + 4 := dvd_trans htwo hd
    omega
  obtain ⟨m, hm, hm', hodd, hpm⟩ :
      ∃ m : ℕ, 8 < m ∧ m ≤ max 24 (Nat.sqrt (v + 4)) ∧ m % 2 = 1 ∧ p ∣ m := by
    by_cases h : 8 < p
    · exact ⟨p, h, by omega, oddp, dvd_refl _⟩
    · exact ⟨3 * p, by omega, by omega, by omega, dvd_mul_left p 3⟩
  let j := k + 8 - m
  have hj : j < k := by dsimp [j]; omega
  have window : k ≤ j + max 24 (Nat.sqrt (v + 4)) := by dsimp [j]; omega
  have parity : (j + 2) % 2 ≠ 0 := by dsimp [j]; omega
  have arg : j + 2 + 1 = v + 4 - m := by dsimp [j]; omega
  have linear := run_sum j k hj.le (fun i hi hi' => ones i (by omega) hi')
  have first : p ∣ j + 2 + 1 := by
    rw [arg]
    exact Nat.dvd_sub hd hpm
  have second : p ∣ b j := by
    rw [show b j = (j + 2 + 1) + (v + 4) by omega]
    exact dvd_add first hd
  have step := ones j window hj
  unfold d at step
  rw [b, if_neg parity, Nat.add_sub_cancel_left] at step
  have hdiv := Nat.dvd_gcd first second
  rw [step] at hdiv
  have := Nat.le_of_dvd (by decide : 0 < 1) hdiv
  omega

end OMA.R_oeis_a213537_R1_H2_R1_H2_R1
