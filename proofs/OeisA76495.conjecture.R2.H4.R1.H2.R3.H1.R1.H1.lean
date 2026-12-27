import OMAReductions.R_OeisA76495_conjecture_R2_H4_R1_H2_R3_H1_R1
open ArithmeticFunction (sigma_apply)
open Nat

-- Step OeisA76495.conjecture.R2.H4.R1.H2.R3.H1.R1.H1
-- Credit: @TurtlesMaster1

private abbrev NoCand (n : ℕ) : Prop :=
  n % 4 ≠ 0 ∨ n.primeFactors.card < 3 ∨ (∑ d ∈ n.divisors, d ^ 1) % 2 = 0

theorem ckd1 (ν0 ν1 : _) (h : ∀ k < ν0, NoCand (ν1 + k) := by decide +kernel) :
    ∀ k < ν0, NoCand (ν1 + k) := h

private def nc_0 := ckd1 50 0
private def nc_1 := ckd1 50 50
private def nc_2 := ckd1 50 100
private def nc_3 := ckd1 50 150
private def nc_4 := ckd1 50 200
private def nc_5 := ckd1 51 250

private lemma no_cand_le_300 (n : ℕ) (hn : n ≤ 300) : NoCand n := by
  have castN : ∀ {a b : ℕ}, a = b → NoCand a → NoCand b := fun e h => e ▸ h
  by_cases h0 : n < 50
  · exact castN (show 0 + n = n by omega) (nc_0 n h0)
  · by_cases h1 : n < 100
    · exact castN (show 50 + (n - 50) = n by omega) (nc_1 (n - 50) (by omega))
    · by_cases h2 : n < 150
      · exact castN (show 100 + (n - 100) = n by omega) (nc_2 (n - 100) (by omega))
      · by_cases h3 : n < 200
        · exact castN (show 150 + (n - 150) = n by omega) (nc_3 (n - 150) (by omega))
        · by_cases h4 : n < 250
          · exact castN (show 200 + (n - 200) = n by omega) (nc_4 (n - 200) (by omega))
          · exact castN (show 250 + (n - 250) = n by omega) (nc_5 (n - 250) (by omega))

theorem OMA.solution : OMA.R_OeisA76495_conjecture_R2_H4_R1_H2_R3_H1_R1.H1 := by
  intro n hle _ hcard hodd_sig h4
  exfalso
  rw [sigma_apply] at hodd_sig
  have hm4 : n % 4 = 0 := dvd_iff_mod_eq_zero.1 h4
  have hms : (∑ d ∈ n.divisors, d ^ 1) % 2 = 1 := odd_iff.1 hodd_sig
  rcases no_cand_le_300 n hle with h | h | h <;> omega
