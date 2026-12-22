import OMAReductions.R_Andrica_andrica_conjecture_R1_H1_R1_H2_R1
import Mathlib

private lemma andrica_witness (k p : ℕ) (hp : p.Prime)
    (h1 : k * (k + 1) < p) (h2 : p < (k + 1) ^ 2) (h6 : p % 6 = 1 ∨ p % 6 = 5) :
    ∃ p' : ℕ, k * (k + 1) < p' ∧ p' < (k + 1) ^ 2 ∧
      (p' % 6 = 1 ∨ p' % 6 = 5) ∧
      ∀ q : ℕ, q.Prime → 5 ≤ q → q ≤ k → ¬ q ∣ p' := by
  refine ⟨p, h1, h2, h6, ?_⟩
  intro q hq _ hqk hdvd
  have heq : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp hdvd
  have hkp : k < p := by nlinarith
  omega

theorem OMA.solution :
    OMA.R_Andrica_andrica_conjecture_R1_H1_R1_H2_R1.H1 := by
  intro k hk9 hk40
  set m := k - 9
  have hm : m ≤ 31 := by omega
  have hkm : k = m + 9 := by omega
  rw [hkm]
  interval_cases m
  · exact andrica_witness 9 97 (by norm_num) (by omega) (by omega) (by omega)
  · exact andrica_witness 10 113 (by norm_num) (by omega) (by omega) (by omega)
  · exact andrica_witness 11 137 (by norm_num) (by omega) (by omega) (by omega)
  · exact andrica_witness 12 157 (by norm_num) (by omega) (by omega) (by omega)
  · exact andrica_witness 13 191 (by norm_num) (by omega) (by omega) (by omega)
  · exact andrica_witness 14 211 (by norm_num) (by omega) (by omega) (by omega)
  · exact andrica_witness 15 241 (by norm_num) (by omega) (by omega) (by omega)
  · exact andrica_witness 16 277 (by norm_num) (by omega) (by omega) (by omega)
  · exact andrica_witness 17 307 (by norm_num) (by omega) (by omega) (by omega)
  · exact andrica_witness 18 347 (by norm_num) (by omega) (by omega) (by omega)
  · exact andrica_witness 19 383 (by norm_num) (by omega) (by omega) (by omega)
  · exact andrica_witness 20 421 (by norm_num) (by omega) (by omega) (by omega)
  · exact andrica_witness 21 463 (by norm_num) (by omega) (by omega) (by omega)
  · exact andrica_witness 22 509 (by norm_num) (by omega) (by omega) (by omega)
  · exact andrica_witness 23 557 (by norm_num) (by omega) (by omega) (by omega)
  · exact andrica_witness 24 601 (by norm_num) (by omega) (by omega) (by omega)
  · exact andrica_witness 25 653 (by norm_num) (by omega) (by omega) (by omega)
  · exact andrica_witness 26 709 (by norm_num) (by omega) (by omega) (by omega)
  · exact andrica_witness 27 757 (by norm_num) (by omega) (by omega) (by omega)
  · exact andrica_witness 28 821 (by norm_num) (by omega) (by omega) (by omega)
  · exact andrica_witness 29 877 (by norm_num) (by omega) (by omega) (by omega)
  · exact andrica_witness 30 937 (by norm_num) (by omega) (by omega) (by omega)
  · exact andrica_witness 31 997 (by norm_num) (by omega) (by omega) (by omega)
  · exact andrica_witness 32 1061 (by norm_num) (by omega) (by omega) (by omega)
  · exact andrica_witness 33 1123 (by norm_num) (by omega) (by omega) (by omega)
  · exact andrica_witness 34 1193 (by norm_num) (by omega) (by omega) (by omega)
  · exact andrica_witness 35 1277 (by norm_num) (by omega) (by omega) (by omega)
  · exact andrica_witness 36 1361 (by norm_num) (by omega) (by omega) (by omega)
  · exact andrica_witness 37 1409 (by norm_num) (by omega) (by omega) (by omega)
  · exact andrica_witness 38 1483 (by norm_num) (by omega) (by omega) (by omega)
  · exact andrica_witness 39 1567 (by norm_num) (by omega) (by omega) (by omega)
  · exact andrica_witness 40 1657 (by norm_num) (by omega) (by omega) (by omega)
