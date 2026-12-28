import OMAStatements.S_oeis_a120069
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open OMA.S_oeis_a120069


lemma ratio (n : ℕ) :
    (n + 2) * catalan (n + 1) = 2 * (2 * n + 1) * catalan n := by
  have h := Nat.succ_mul_centralBinom_succ n
  rw [← succ_mul_catalan_eq_centralBinom (n + 1), ← succ_mul_catalan_eq_centralBinom n] at h
  apply (mul_left_cancel₀ (a := n + 1) (by positivity))
  nlinarith only [h]

lemma catalan_ne (n : ℕ) : catalan n ≠ 0 := by
  exact right_ne_zero_of_mul (a := n+1) (by rw [succ_mul_catalan_eq_centralBinom]; exact (Nat.centralBinom_pos n).ne')

lemma valuation (n : ℕ) :
    padicValNat 2 (catalan n) + padicValNat 2 (n + 1).factorial = n := by
  induction n with
  | zero => simp [catalan_zero]
  | succ n ih =>
    have hr := congrArg (padicValNat 2) (ratio n)
    have hodd : ¬ 2 ∣ 2 * n + 1 := by omega
    rw [padicValNat.mul (by omega) (catalan_ne _),
      padicValNat.mul (by positivity) (catalan_ne _),
      padicValNat.mul (by decide) (by omega),
      padicValNat.eq_zero_of_not_dvd hodd, padicValNat.self (by decide)] at hr
    rw [Nat.factorial_succ (n + 1), padicValNat.mul (by omega) (Nat.factorial_ne_zero _)]
    rw [show n+1+1 = n+2 from rfl]
    omega

lemma step (n : ℕ) (hn : 1 ≤ n) :
    2 * ((n : ℚ) + 2) * term (n + 1) = (2 * (n : ℚ) + 1) * term n := by
  have h := congrArg (fun k : ℕ => (k : ℚ)) (ratio n)
  push_cast at h
  simp only [term, Nat.add_sub_cancel]
  rw [show (4 : ℚ) ^ n = 4 ^ (n - 1) * 4 by rw [← pow_succ]; congr 1; omega]
  field_simp
  linear_combination 2 * h

lemma telescope (n : ℕ) (hn : 1 ≤ n) :
    partialSum n = 4 - (2 * (n : ℚ) + 1) * term n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [partialSum, term, catalan_one]
  | succ n hn ih =>
    rw [partialSum, Finset.sum_range_succ]
    change partialSum n + term (n + 1) = _
    rw [ih]
    push_cast
    linear_combination step n hn

lemma den (m e : ℕ) (hm : Odd m) :
    ((m : ℚ) / 2 ^ e).den = 2 ^ e := by
  apply Int.ofNat_inj.mp
  simpa using Rat.den_div_eq_of_coprime (a := (m : ℤ)) (b := ((2 ^ e : ℕ) : ℤ))
    (by positivity) (by simpa using hm.coprime_two_right.pow_right e)

theorem OMA.solution : type_of% @OMA.S_oeis_a120069.main := by
  intro n hn
  -- Remove the exact power of two, keeping a common odd numerator.
  let k := padicValNat 2 (catalan n)
  obtain ⟨m,hc⟩ := (show 2^k ∣ catalan n from pow_padicValNat_dvd)
  have hm : Odd m := by
    have : ¬ 2 ∣ m := by
      intro hd
      apply pow_succ_padicValNat_not_dvd (p := 2) (catalan_ne n)
      rw [pow_succ]
      exact (Nat.mul_dvd_mul_left (2^k) hd).trans (dvd_of_eq hc.symm)
    exact ⟨m/2, by omega⟩
  have hv := valuation n
  have hp : 1 ≤ padicValNat 2 (n+1).factorial :=
    (padicValNat_dvd_iff_le (Nat.factorial_ne_zero _)).mp
      (by rw [pow_one]; exact Nat.dvd_factorial (by decide) (by omega))
  let e := 2 * (n-1) - k
  have hexp : 2 * (n-1) = k+e := by omega
  have hterm : term n = (m : ℚ) / 2 ^ e := by
    unfold term
    rw [hc]
    push_cast
    rw [show (4 : ℚ) = 2 ^ 2 by norm_num, ← pow_mul, hexp, pow_add]
    field_simp
  rw [telescope n hn, hterm, show (4 : ℚ) = ((4 : ℕ) : ℚ) from rfl, Rat.natCast_sub_den,
    ← mul_div_assoc, show (2*(n:ℚ)+1)*m = (((2*n+1)*m : ℕ) : ℚ) by push_cast <;> rfl,
    den _ _ ((show Odd (2*n+1) from ⟨n,rfl⟩).mul hm), den m e hm, a283208,
    ← padicValNat_factorial (p := 2) (n := n+1) (b := Nat.log 2 (n+1)+1) (by omega)]
  exact ⟨rfl, by congr 1; omega⟩
