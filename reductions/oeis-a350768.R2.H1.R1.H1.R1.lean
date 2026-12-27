import OMAReductions.R_oeis_a350768_R2_H1_R1
import Mathlib

/-!
# From a global age moment to many first occurrences

Credit: @Zihanbubu. Source: https://oeis.org/A350768.

Give a step age r minus the most recent novelty index at or before r,
using zero when there are none. A gap of length 2l costs at least l^6
in the fifth moment sum. A global bound over whole cubic prefixes can
therefore force many novelties even in short local blocks.
-/

namespace OMA.R_oeis_a350768_R2_H1_R1_H1_R1

open Finset Filter OMA.S_oeis_a350768

def H1 : Prop :=
  ∀ (P : ℕ → Prop) [DecidablePred P] (N u v B l : ℕ),
    u + B * (2*l) ≤ v → v ≤ N →
    (∑ r ∈ range N, (r - ((range (r+1)).filter P).sup id)^5) < l^6 →
    B ≤ ((Ico u v).filter P).card

def H2 : Prop :=
  ∀ᶠ m : ℕ in atTop,
    (∑ r ∈ range (m^3), (r - ((range (r+1)).filter
      fun i => next (terms i) ∉ terms i).sup id)^5) ≤ m^11

theorem main : H1 → H2 → OMA.R_oeis_a350768_R2_H1_R1.H1 := by
  intro pack growth B
  let d := 1024 * (B+1)
  have dp : 0 < d := by unfold d; omega
  obtain ⟨K, hK⟩ := eventually_atTop.1 growth
  filter_upwards [eventually_ge_atTop K, eventually_ge_atTop ((2*d)^6),
    eventually_ge_atTop d] with n nk nb nd
  let m := n+1
  let l := m^2 / d
  have ml : d*l ≤ m^2 := Nat.mul_div_le _ _
  have mh : m^2 ≤ 2*d*l := by
    have hd : d ≤ m^2 := le_trans (show d ≤ m by unfold m; omega)
      (Nat.le_self_pow (by decide : 2 ≠ 0) _)
    have hmod := Nat.mod_lt (m^2) dp
    have he : m^2 % d + d*l = m^2 := Nat.mod_add_div _ _
    have hl : 1 ≤ l := (Nat.le_div_iff_mul_le dp).mpr (by simpa using hd)
    have hd' : d ≤ d*l := by simpa using Nat.mul_le_mul_left d hl
    rw [mul_assoc]
    omega
  have big : m^11 < l^6 := by
    by_contra! h
    have key : m^12 ≤ (2*d)^6 * m^11 := by
      calc
        m^12 = (m^2)^6 := by ring
        _ ≤ (2*d*l)^6 := Nat.pow_le_pow_left mh _
        _ = (2*d)^6 * l^6 := by rw [mul_pow]
        _ ≤ _ := Nat.mul_le_mul_left _ h
    have hm : (2*d)^6 < m := Nat.lt_succ_of_le nb
    have pos : 0 < m := Nat.succ_pos _
    have bad := Nat.mul_lt_mul_of_pos_right hm (pow_pos pos 11)
    rw [show m * m^11 = m^12 by ring] at bad
    omega
  refine pack (fun i => next (terms i) ∉ terms i) (m^3) _ _ B l ?_
    (Nat.div_le_self _ _) ((hK m (by unfold m; omega)).trans_lt big)
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 512)).2
  have h := Nat.div_mul_le_self (n^3) 512
  unfold d m at ml
  nlinarith [Nat.zero_le (n^2), Nat.zero_le l]

end OMA.R_oeis_a350768_R2_H1_R1_H1_R1
