import OMAStatements.S_oeis_a397347
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open PowerSeries

-- Credit: @Volkopat (original proof)
-- Credit: @Carson1903 and @Cameron-Lyons (earlier shortenings)
-- Credit: @StarrySky123123 (simultaneous coefficient and residue induction)
-- Source: https://oeis.org/A397347 (Paul D. Hanna)
-- Source: https://github.com/lefttosolve2/open-math-agents/commit/e1b62f8f6e82e268ae4022e615d5e8766a0b9fe0

def auxB (a : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => a (n + 1) + ∑ k : Fin n, (2 * ((k.1 + 2 : ℕ) : ℤ)) * auxB a (k.1 + 2) * a (n - k.1)

theorem OMA.solution : type_of% @OMA.S_oeis_a397347.main := by
  intro a hEq
  set B : PowerSeries ℚ := mk fun n => if n = 0 then 1 else if n = 1 then 1 else (2 * (n : ℚ) / (2 * (n : ℚ) ^ 2 - 1)) * (a n : ℚ)
  set L : PowerSeries ℚ := mk fun n => if n = 0 then 0 else (a n : ℚ) / (n : ℚ)
  have hderiv : derivative ℚ B = B * derivative ℚ L := by
    have hSub : HasSubst L := .of_constantCoeff_zero' (by rw [← coeff_zero_eq_constantCoeff_apply];simp [L])
    conv_lhs => rw [hEq]
    rw [derivative_subst hSub, derivative_exp, ← hEq]
  have hdL (m) : coeff m (derivative ℚ L) = a (m + 1) := by
    rw [coeff_derivative]; simp only [L, coeff_mk, Nat.succ_ne_zero, ↓reduceIte]
    push_cast; field_simp
  have ha1 : a 1 = 1 := by
    have hc := congrArg (coeff 0) hderiv
    rw [coeff_derivative, coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, hdL 0] at hc
    norm_num [B] at hc; exact_mod_cast hc.symm

  -- The recurrence extracts the integral remainder n B_n - a_n.
  -- Keeping the two coefficient identities together only requires
  -- clearing a denominator at the current index.
  have coeffs (n : ℕ) (hn : 2 ≤ n) :
      coeff n B = 2*n*(auxB a n:ℚ) ∧ a n = (2*(n:ℤ)^2-1)*auxB a n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      obtain _|_|r := n
      · omega
      · omega
      have d := congrArg (coeff (r+1)) hderiv
      rw [coeff_derivative,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => coeff i B * coeff j (derivative ℚ L))] at d
      simp_rw [hdL] at d
      rw [Finset.sum_range_succ',Finset.sum_range_succ',show coeff 0 B=1 by simp [B],
        show coeff 1 B=1 by simp [B]] at d
      have e : (auxB a (r+2):ℚ) = coeff (r+2) B * (r+2) - a (r+2) := by
        rw [auxB,Fin.sum_univ_eq_sum_range
          (fun k => 2*((k+2:ℕ):ℤ)*auxB a (k+2)*a (r-k))]
        have m : ∑ k ∈ Finset.range r, (2*((k+2:ℕ):ℚ)*auxB a (k+2)*(a (r-k):ℚ)) =
            ∑ k ∈ Finset.range r, coeff (k+2) B * (a (r-(k+1)+1):ℚ) := by
          apply Finset.sum_congr rfl
          intro k hk
          have := Finset.mem_range.mp hk
          rw [show r-(k+1)+1=r-k by omega,(ih (k+2) (by omega) (by omega)).1]
        push_cast at m ⊢
        rw [m]
        simp only [Nat.add_sub_add_right,Nat.sub_zero,Nat.add_sub_cancel,one_mul,
          Nat.cast_add,Nat.cast_one] at d
        linear_combination -d
      have h : coeff (r+2) B * (2*((r:ℚ)+2)^2-1) = 2*(r+2)*a (r+2) := by
        have w : 2*((r:ℚ)+2)^2-1 ≠ 0 := by nlinarith [Nat.cast_nonneg (α:=ℚ) r]
        simp [B]
        field_simp
      constructor
      · push_cast; linear_combination -h - 2*(r+2)*e
      · have l : (a (r+2):ℚ) = (2*((r:ℚ)+2)^2-1)*auxB a (r+2) := by
          linear_combination -(r+2)*h - (2*(r+2)^2-1)*e
        exact_mod_cast l
  -- Twice the product of any two odd residues is 2 modulo 4.
  have mod4 (n : ℕ) (p : 1 ≤ n) :
      (auxB a n : ZMod 4) = (if (n:ZMod 4)=3 then 3 else 1) ∧
      (a n : ZMod 4) = (if (n:ZMod 4)=1 then 1 else 3) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      obtain _|_|r := n
      · omega
      · simp [auxB,ha1]
      have s (j : ℕ) : ∑ k : Fin j, 2*((k.val:ZMod 4)+2) = j*(j+3:ZMod 4) := by
        induction j with
        | zero => simp
        | succ j hj => simp [Fin.sum_univ_castSucc,hj];ring
      have v : (auxB a (r+2):ZMod 4) = (if (r:ZMod 4)+1=1 then 1 else 3) + r*(r+3:ZMod 4) := by
        rw [auxB,← s]
        push_cast
        rw [(ih (r+1) (by omega) (by omega)).2]
        push_cast
        congr 1
        apply Finset.sum_congr rfl
        intro k _
        rw [(ih (k.val+2) (by omega) (by omega)).1,(ih (r-k.val) (by omega) (by omega)).2]
        exact (by decide : ∀ x y z : ZMod 4,
          2*(x+2)*(if y=3 then 3 else 1)*(if z=1 then 1 else 3)=2*(x+2)) _ _ _
      rw [(coeffs (r+2) (by omega)).2]
      push_cast
      rw [v]
      exact (by decide : ∀ t : ZMod 4, let b := (if t+1=1 then 1 else 3)+t*(t+3)
        b=(if t+1+1=3 then 3 else 1) ∧ (2*(t+2)^2-1)*b=(if t+1+1=1 then 1 else 3)) _
  intro n hn
  rw [show (4:ℤ)=↑(4:ℕ) by decide,← ZMod.val_intCast (n:=4),(mod4 n hn).2]
  have k : (n:ZMod 4)=1 ↔ n%4=1 := by rw [← ZMod.val_natCast];exact (ZMod.val_injective 4).eq_iff.symm
  rw [if_congr k rfl rfl]
  split <;> decide
