import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R3_H2_R3_H3_R2
import Mathlib

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/75400
-- Shortens @cristian-frunze's proof of @proxical's PR #72290.
-- Split one digit as in the Rosette cut. A propagated carry matters only when
-- the required valuation already equals one. Kummer converts the result to a count.

open Nat Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R3_H2_R3_H3_R2.H1 := by
  intro m p i hp hm hip hd
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, rfl⟩ := hd
  have val (x : ℕ) : padicValNat p x.centralBinom + 2 * padicValNat p x.factorial =
      padicValNat p (2*x).factorial := by
    have e := add_choose_mul_factorial_mul_factorial x x
    rw [← two_mul, ← centralBinom_eq_two_mul_choose] at e
    have t := congrArg (padicValNat p) e
    rw [padicValNat.mul (mul_ne_zero (centralBinom_ne_zero _) (factorial_ne_zero _)) (factorial_ne_zero _),
      padicValNat.mul (centralBinom_ne_zero _) (factorial_ne_zero _)] at t
    omega
  have count (x : ℕ) : #{j ∈ Icc 1 (log p (2*x)) | p^j ≤ 2*(x % p^j)} =
      padicValNat p x.centralBinom := by
    rw [centralBinom, two_mul, padicValNat_choose' (Nat.lt_succ_self _)]
    rw [show Ico 1 (log p (x+x)).succ = Icc 1 (log p (x+x)) by ext; simp]
    simp only [two_mul]
  rw [factorization_def _ hp, count]
  have base := val (p*a)
  have shifted := val (p*a+i)
  rw [padicValNat_factorial_mul_add a (show i < p by omega), Nat.mul_add 2,
    mul_left_comm 2 p] at shifted
  rw [mul_left_comm 2 p] at base
  split
  · rw [show p*(2*a)+2*i = p*(2*a+1)+(2*i-p) by rw [Nat.mul_add p, mul_one]; omega,
        padicValNat_factorial_mul_add _ (show 2*i-p < p by omega),
        padicValNat_factorial_mul (2*a+1), factorial_succ,
        padicValNat.mul (by omega : 2*a+1 ≠ 0) (factorial_ne_zero _)] at shifted
    rw [padicValNat_factorial_mul (2*a)] at base
    by_cases pa : p ∣ a
    · have no : ¬ p ∣ 2*a+1 := fun d =>
        hp.not_dvd_one ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_right pa 2)).mpr d)
      rw [padicValNat.eq_zero_of_not_dvd no] at shifted
      omega
    · have ha : a ≠ 0 := by rintro rfl; simp at hm
      rw [padicValNat.mul hp.ne_zero ha, padicValNat.self hp.one_lt, padicValNat.eq_zero_of_not_dvd pa]
      omega
  · rw [padicValNat_factorial_mul_add _ (show 2*i < p by omega)] at shifted
    omega
