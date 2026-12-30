import OMAStatements.S_oeis_a201051
import Mathlib

-- Reduction oeis-a201051.R2, OEIS A201051 (the explicit end-of-gap formula).
-- Credit: @TheBeems
-- The small-start check follows @Zihanbubu (PR 345101).
-- A prefix coverage test. Place [r,r+L) at every septuplet start r.
-- U is the uncovered part of [11,q). A gap exceeding 2L contributes
-- its entire excess to the overlap of U with its translate by L.
-- We ask for two estimates on the prefix, without selecting a predecessor
-- or assuming there are infinitely many septuplets.

namespace OMA.R_oeis_a201051_R2
open OMA.S_oeis_a201051
open scoped Classical

theorem excess {p q L : ℕ} {U : Finset ℕ}
    (missing : ∀ x : ℕ, p + L ≤ x → x < q → x ∈ U) :
    q ≤ p + 2*L + (U.filter fun x => x + L ∈ U).card := by
  have sub : Finset.Ico (p+L) (q-L) ⊆ U.filter (fun x => x + L ∈ U) := by
    intro x hx
    obtain ⟨lo, hi⟩ := Finset.mem_Ico.mp hx
    exact Finset.mem_filter.mpr ⟨missing x lo (by omega), missing (x+L) (by omega) (by omega)⟩
  have h := Finset.card_le_card sub
  rw [Nat.card_Ico] at h
  omega

-- Bound the size of the uncovered set.
def H1 : Prop := ∀ q : ℕ, IsSeptuplet q →
  let B := ((1 : ℝ) / 50) * (Real.log (q : ℝ)) ^ 8
  let L := ⌊B / 3⌋₊
  let U := (Finset.Ico 11 q).filter fun x =>
    ∀ r : ℕ, IsSeptuplet r → r ≤ x → r + L ≤ x
  8 * (U.card : ℝ)^2 < (q : ℝ) * B

-- Upper bound the excess over the independent overlap prediction.
def H2 : Prop := ∀ q : ℕ, IsSeptuplet q →
  let B := ((1 : ℝ) / 50) * (Real.log (q : ℝ)) ^ 8
  let L := ⌊B / 3⌋₊
  let U := (Finset.Ico 11 q).filter fun x =>
    ∀ r : ℕ, IsSeptuplet r → r ≤ x → r + L ≤ x
  8 * (q : ℝ) * ((U.filter fun x => x + L ∈ U).card : ℝ) ≤
    8 * (U.card : ℝ)^2 + (q : ℝ) * B

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a201051.main := by
  intro size overlap p q pair
  obtain ⟨sp, st, lt, nextStart⟩ := pair
  have hp : 11 ≤ p := by
    by_contra! small
    interval_cases p <;> norm_num [IsSeptuplet] at sp
  let B := ((1 : ℝ) / 50) * (Real.log (q : ℝ)) ^ 8
  let L := ⌊B / 3⌋₊
  let U := (Finset.Ico 11 q).filter fun x =>
    ∀ r : ℕ, IsSeptuplet r → r ≤ x → r + L ≤ x
  let D := (U.filter fun x => x + L ∈ U).card
  have firstBound : 8 * (U.card : ℝ)^2 < (q : ℝ) * B := size q st
  have secondBound : 8 * (q : ℝ) * (D : ℝ) ≤
      8 * (U.card : ℝ)^2 + (q : ℝ) * B := overlap q st
  have hq : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hd : 4 * (D : ℝ) < B := by
    apply (mul_lt_mul_iff_right₀ hq).mp
    linarith only [firstBound, secondBound]
  have hL : (L : ℝ) ≤ B / 3 := Nat.floor_le (by unfold B; positivity)
  have cover : q ≤ p + 2*L + D := by
    apply excess (p := p) (q := q) (L := L) (U := U)
    intro x lo hi
    unfold U
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hi⟩, ?_⟩
    intro r hr hrx
    have hrp : r ≤ p := le_of_not_gt fun h => hi.not_ge ((nextStart r hr h).trans hrx)
    omega
  have cr : (q : ℝ) ≤ (p : ℝ) + 2*(L : ℝ) + (D : ℝ) := by exact_mod_cast cover
  change (q : ℝ) - (p : ℝ) < B
  linarith only [cr, hd, hL, (show (0 : ℝ) ≤ D by positivity)]

end OMA.R_oeis_a201051_R2
