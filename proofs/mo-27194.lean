import OMAStatements.S_mo_27194
import Mathlib

private lemma descFact_eq_prod_Icc (n m : ℕ) :
    (n.factorial : ℤ) * (n + m).choose n = ∏ j ∈ Finset.Icc 1 n, ((m : ℤ) + j) := by
  rw [← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose]
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ← ih, add_right_comm, Nat.succ_descFactorial_succ]
    push_cast
    ring

open OMA.S_mo_27194 Finset in
theorem OMA.solution : type_of% @OMA.S_mo_27194.main := by
  refine ⟨fun n d => ?_, ?_, ?_, ?_, fun n k hn => ?_⟩
  · rw [← Nat.card_congr (Sym.equivNatSumOfFintype _ d), Sym.natCard_sym_eq_choose, Nat.card_fin,
      Nat.succ_add_sub_one, symDim, Nat.choose_symm_add]
  iterate 3 · intros; unfold pnH; split_ifs <;> first | omega | (congr 2; omega)
  rw [sum_eq_add_of_mem 0 n (by simp) (by simp) (by omega) fun i _ h => by simp [pnH, h]]
  unfold pnH symDim
  split_ifs <;> try omega
  · simp [descFact_eq_prod_Icc, Int.toNat_of_nonneg (by omega : 0 ≤ k)]
  · trans ∏ j ∈ Icc 1 n, -(((-k - n - 1).toNat : ℤ) + j)
    · rw [prod_neg, ← descFact_eq_prod_Icc]
      simp
      ring
    · refine prod_nbij' (n + 1 - ·) (n + 1 - ·) ?_ ?_ ?_ ?_ ?_ <;> intro j hj <;>
        simp at hj ⊢ <;> omega
  · rw [prod_eq_zero (i := (-k).toNat) (by simp; omega) (by omega)]
    simp
