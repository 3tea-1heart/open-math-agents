import OMAStatements.S_oeis_a397347
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open PowerSeries

namespace OMA.P_oeis_a397347

private def bSeq (a : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => a (n + 1) + ∑ k : Fin n, (2 * ((k.1 + 2 : ℕ) : ℤ)) * bSeq a (k.1 + 2) * a (n - k.1)

lemma prove_main : type_of% @OMA.S_oeis_a397347.main := by
  intro a hEq
  set B : PowerSeries ℚ := mk fun n => if n = 0 then 1 else if n = 1 then 1 else (2 * (n : ℚ) / (2 * (n : ℚ) ^ 2 - 1)) * (a n : ℚ)
  set L : PowerSeries ℚ := mk fun n => if n = 0 then 0 else (a n : ℚ) / (n : ℚ)
  have hderiv : derivative ℚ B = B * derivative ℚ L := by
    have hSub : HasSubst L := HasSubst.of_constantCoeff_zero (show constantCoeff L = 0 by rw [← coeff_zero_eq_constantCoeff]; simp [L])
    conv_lhs => rw [hEq]
    rw [derivative_subst hSub, derivative_exp, ← hEq]
  have hdL : ∀ m : ℕ, coeff m (derivative ℚ L) = (a (m + 1) : ℚ) := fun m => by
    rw [coeff_derivative]; simp only [L, coeff_mk, Nat.succ_ne_zero, ↓reduceIte]
    push_cast; field_simp
  have ha1 : a 1 = 1 := by
    have hc := congrArg (coeff 0) hderiv
    rw [coeff_derivative, coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, hdL 0] at hc
    simp only [B, coeff_mk] at hc; norm_num at hc; exact_mod_cast hc.symm
  have hd (r : ℕ) : 2 * ((r + 2 : ℕ) : ℚ) ^ 2 - 1 ≠ 0 := by
    push_cast; nlinarith [Nat.cast_nonneg (α := ℚ) r]
  have ha_eq : ∀ n : ℕ, 1 ≤ n → a n = (2 * (n : ℤ) ^ 2 - 1) * bSeq a n := fun n => by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn; rcases n with _ | _ | r
      · omega
      · simp [bSeq, ha1]
      · have hc := congrArg (coeff (r + 1)) hderiv
        rw [coeff_derivative, coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y => coeff x B * coeff y (derivative ℚ L))] at hc
        simp_rw [hdL] at hc
        rw [Finset.sum_range_succ', Finset.sum_range_succ'] at hc
        simp only [B, coeff_mk, show r + 1 + 1 ≠ 0 by omega, show r + 1 + 1 ≠ 1 by omega, ↓reduceIte,
          Nat.sub_zero, one_mul, show r + 1 - 1 = r by omega] at hc
        have hmid : ∑ j ∈ Finset.range r, (if j + 1 + 1 = 0 then (1 : ℚ) else if j + 1 + 1 = 1 then 1 else
            2 * ((j + 1 + 1 : ℕ) : ℚ) / (2 * ((j + 1 + 1 : ℕ) : ℚ) ^ 2 - 1) * (a (j + 1 + 1) : ℚ)) *
            (a (r + 1 - (j + 1 + 1) + 1) : ℚ) =
            ((∑ k : Fin r, (2 * ((k.1 + 2 : ℕ) : ℤ)) * bSeq a (k.1 + 2) * a (r - k.1) : ℤ) : ℚ) := by
          rw [Fin.sum_univ_eq_sum_range (fun k => (2 * ((k + 2 : ℕ) : ℤ)) * bSeq a (k + 2) * a (r - k))]
          push_cast; refine Finset.sum_congr rfl fun j hj => ?_
          have hj' := Finset.mem_range.mp hj
          have hihQ : (a (j + 2) : ℚ) = (2 * ((j + 2 : ℕ) : ℚ) ^ 2 - 1) * (bSeq a (j + 2) : ℚ) := by
            exact_mod_cast ih (j + 2) (by omega) (by omega)
          rw [show j + 1 + 1 = j + 2 by omega, show r - (j + 1) + 1 = r - j by omega, hihQ]
          push_cast
          have hden := hd j
          push_cast at hden
          rw [show (j : ℚ) + 1 + 1 = (j : ℚ) + 2 by ring]; field_simp [hden]
        have hden := hd r
        rw [if_neg (by decide : (1 : ℕ) ≠ 0), one_mul, hmid, show r + 1 + 1 = r + 2 by omega,
          show ((r + 1 : ℕ) : ℚ) + 1 = ((r + 2 : ℕ) : ℚ) by push_cast; ring] at hc
        have hstep : (a (r + 2) : ℚ) / (2 * ((r + 2 : ℕ) : ℚ) ^ 2 - 1) = (bSeq a (r + 2) : ℚ) := by
          conv_rhs => unfold bSeq
          have hdiff : 2 * ((r + 2 : ℕ) : ℚ) / (2 * ((r + 2 : ℕ) : ℚ) ^ 2 - 1) * (a (r + 2) : ℚ) * ((r + 2 : ℕ) : ℚ) -
              (a (r + 2) : ℚ) = (a (r + 2) : ℚ) / (2 * ((r + 2 : ℕ) : ℚ) ^ 2 - 1) := by field_simp [hden]; ring
          push_cast at hc hdiff ⊢; linarith
        exact_mod_cast (div_eq_iff hden).mp hstep |>.trans (mul_comm _ _)
  have hsum2 : ∀ r : ℕ, (∑ k : Fin r, ((2 * (k.1 + 2) : ℕ) : ZMod 4)) = if r % 4 = 2 ∨ r % 4 = 3 then 2 else 0 := fun r => by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; rw [ih]
      rw [show (r + 1) % 4 = (r % 4 + 1) % 4 by omega]
      push_cast
      rw [← ZMod.natCast_mod r]
      have h : r % 4 < 4 := by omega
      generalize r % 4 = j at h ⊢
      interval_cases j <;> decide
  have hmod4 : ∀ n : ℕ, 1 ≤ n →
      ((bSeq a n : ℤ) : ZMod 4) = (if n % 4 = 3 then 3 else 1) ∧
      ((a n : ℤ) : ZMod 4) = (if n % 4 = 1 then 1 else 3) := fun n => by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn; rcases n with _ | _ | r
      · omega
      · simp [bSeq, ha1]
      · have hbN : ((bSeq a (r + 2) : ℤ) : ZMod 4) = if (r + 2) % 4 = 3 then 3 else 1 := by
          conv_lhs => unfold bSeq
          push_cast; rw [(ih (r + 1) (by omega) (by omega)).2]
          have hsum : (∑ k : Fin r, 2 * ((k.1 : ZMod 4) + 2) * ((bSeq a (k.1 + 2) : ℤ) : ZMod 4) *
              ((a (r - k.1) : ℤ) : ZMod 4)) = ∑ k : Fin r, ((2 * (k.1 + 2) : ℕ) : ZMod 4) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            have := k.isLt
            rw [(ih (k.1 + 2) (by omega) (by omega)).1, (ih (r - k.1) (by omega) (by omega)).2]
            push_cast
            split_ifs <;> generalize (k.1 : ZMod 4) = z <;> revert z <;> decide
          rw [hsum, hsum2 r, show (r + 1) % 4 = (r % 4 + 1) % 4 by omega,
            show (r + 2) % 4 = (r % 4 + 2) % 4 by omega]
          have h : r % 4 < 4 := by omega
          generalize r % 4 = j at h ⊢
          interval_cases j <;> decide
        refine ⟨hbN, ?_⟩
        rw [ha_eq (r + 2) (by omega), Int.cast_mul, Int.cast_sub, Int.cast_mul, Int.cast_pow,
          Int.cast_natCast, hbN, ← ZMod.natCast_mod (r + 2)]
        have h : (r + 2) % 4 < 4 := by omega
        generalize (r + 2) % 4 = j at h ⊢
        interval_cases j <;> decide
  intro n hn
  have h4 := (hmod4 n hn).2
  split_ifs at h4 ⊢ <;> have h := congrArg (fun x : ZMod 4 => (x.val : ℤ)) h4 <;> rw [ZMod.val_intCast] at h <;> exact h.trans (by decide)

end OMA.P_oeis_a397347

theorem OMA.solution : type_of% @OMA.S_oeis_a397347.main := OMA.P_oeis_a397347.prove_main
