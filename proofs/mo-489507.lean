import OMAStatements.S_mo_489507
import Mathlib

-- Induction on the row length: split off the dominant monomial, or use the divided difference rule when the exponents agree.
open OMA.S_mo_489507

theorem OMA.solution : type_of% @OMA.S_mo_489507.main := by
  intro m c r s b q p _ h k
  have g q : (x - y) * row q = x ^ (q + 1) - y ^ (q + 1) := by induction q <;> grind [row]
  have K R S (h : S ≤ R) (k : c 0 ≤ S) : Positive (c 0) (tailMon m c) (x ^ R * y ^ S * row q * tailMon m c) := by
    induction q generalizing R S with
    | zero => simpa [row] using .dom R S h k
    | succ q i =>
      obtain h | rfl := h.lt_or_eq
      · convert (Positive.dom (R + q + 1) S (by omega) k).add (i R (S + 1) h (by omega)) using 1
        rw [row]
        ring
      · exact .diff (S + q + 2) S _ (by omega) k (by linear_combination x ^ S * y ^ S * tailMon m c * g (q + 1))
  convert K (r + p + b) (s + p + b) (by omega) (by omega) using 1
  ring
