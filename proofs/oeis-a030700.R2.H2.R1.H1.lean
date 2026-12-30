import OMAReductions.R_oeis_a030700_R2_H2_R1
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Tactic.NormNum
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace OMA.A030700Density

def ZeroFree (e : ℕ) : Prop := 0 ∉ Nat.digits 10 (3 ^ e)

instance zeroFreeDecidable (e : ℕ) : Decidable (ZeroFree e) := by
  unfold ZeroFree
  infer_instance

/-- Every one of the lowest `e / 3` displayed decimal positions is nonzero. -/
def Candidate (e : ℕ) : Prop :=
  ∀ i : Fin (e / 3), 3 ^ e / 10 ^ i.val % 10 ≠ 0

instance candidateDecidable (e : ℕ) : Decidable (Candidate e) := by
  unfold Candidate
  infer_instance

theorem decimalSize {d e : ℕ} (he : 3 * d ≤ e) : 10 ^ d ≤ 3 ^ e := calc
  10 ^ d ≤ (3 ^ 3 : ℕ) ^ d := Nat.pow_le_pow_left (by decide) _
  _ = 3 ^ (3 * d) := (pow_mul _ _ _).symm
  _ ≤ 3 ^ e := Nat.pow_le_pow_right (by decide) he

theorem lowDigit_zero_mem {e : ℕ} (i : Fin (e / 3))
    (zero : 3 ^ e / 10 ^ i.val % 10 = 0) : 0 ∈ Nat.digits 10 (3 ^ e) := by
  have size := decimalSize (d := i.val) (by have := i.isLt; omega : 3 * i.val ≤ e)
  have hi := (Nat.lt_digits_length_iff (by decide : 1 < 10) (3 ^ e)).mpr size
  rw [← Nat.getD_digits (3 ^ e) i.val (by decide : 2 ≤ 10), List.getD_eq_getElem _ 0 hi] at zero
  exact zero ▸ List.getElem_mem hi

end OMA.A030700Density

theorem OMA.solution : OMA.R_oeis_a030700_R2_H2_R1.H1 := by
  intro n _ h
  obtain ⟨i, hi⟩ := h
  exact OMA.A030700Density.lowDigit_zero_mem i hi
