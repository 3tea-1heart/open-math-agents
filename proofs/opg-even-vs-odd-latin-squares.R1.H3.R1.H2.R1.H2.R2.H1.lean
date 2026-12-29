import OMAReductions.R_opg_even_vs_odd_latin_squares_R1_H3_R1_H2_R1_H2_R2
import Mathlib

-- Credit: @benfavre

namespace OMA.LatinPP

theorem classify (x k p : ℕ) (hp : p.Prime) (hk : 2 ≤ k) (hx : p ^ k = x)
    (h1 : 300 < x) (h2 : x ≤ 602) (hodd : Odd x) : x = 343 ∨ x = 361 ∨ x = 529 := by
  have hp2 : p ≠ 2 := by
    rintro rfl
    have : 2 ∣ x := by
      rw [← hx]
      exact dvd_pow_self 2 (by omega)
    rcases hodd with ⟨t, ht⟩
    omega
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have hple : p ≤ 24 := by
    by_contra hc
    push_neg at hc
    have : 25 ^ 2 ≤ p ^ k := by
      calc (25 : ℕ) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left (by omega) 2
        _ ≤ p ^ k := Nat.pow_le_pow_right (by omega) hk
    omega
  have hkle : k ≤ 5 := by
    by_contra hc
    push_neg at hc
    have : 3 ^ 6 ≤ p ^ k := by
      calc (3 : ℕ) ^ 6 ≤ p ^ 6 := Nat.pow_le_pow_left hp3 6
        _ ≤ p ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  subst hx
  interval_cases p <;> interval_cases k <;>
    first
      | omega
      | (exfalso; revert hp; decide)
      | norm_num

theorem key : ∀ m : ℕ, 300 < m → m ≤ 600 → Even (m + 1) → ¬ m.Prime → ¬ (m + 2).Prime →
    (¬ ∃ r p : ℕ, 1 ≤ r ∧ p.Prime ∧ Odd p ∧ m + 1 = 2 ^ r * p) →
    (IsPrimePow m ∨ IsPrimePow (m + 2)) → m = 341 ∨ m = 527 ∨ m = 529 := by
  intro m h1 h2 heven hnp hnp2 hnf hpp
  have hmodd : Odd m := Nat.odd_iff.mpr (by have := Nat.even_iff.mp heven; omega)
  rcases hpp with h | h
  · obtain ⟨p, k, hpr, hk0, hpk⟩ := h
    have hpn : p.Prime := Nat.prime_iff.mpr hpr
    have hk2 : 2 ≤ k := by
      rcases Nat.lt_or_ge k 2 with hk | hk
      · exfalso
        interval_cases k
        exact hnp (by rw [← hpk]; simpa using hpn)
      · exact hk
    rcases classify m k p hpn hk2 hpk h1 (by omega) hmodd with rfl | rfl | rfl
    · exact absurd ⟨3, 43, by norm_num, by norm_num, by decide, by norm_num⟩ hnf
    · exact absurd ⟨1, 181, by norm_num, by norm_num, by decide, by norm_num⟩ hnf
    · exact Or.inr (Or.inr rfl)
  · obtain ⟨p, k, hpr, hk0, hpk⟩ := h
    have hpn : p.Prime := Nat.prime_iff.mpr hpr
    have hk2 : 2 ≤ k := by
      rcases Nat.lt_or_ge k 2 with hk | hk
      · exfalso
        interval_cases k
        exact hnp2 (by rw [← hpk]; simpa using hpn)
      · exact hk
    have hodd2 : Odd (m + 2) := Nat.odd_iff.mpr (by have := Nat.odd_iff.mp hmodd; omega)
    rcases classify (m + 2) k p hpn hk2 hpk (by omega) (by omega) hodd2 with he | he | he
    · exact Or.inl (by omega)
    · exfalso
      have hm : m = 359 := by omega
      subst hm
      exact hnp (by norm_num)
    · exact Or.inr (Or.inl (by omega))


end OMA.LatinPP

theorem OMA.solution : OMA.R_opg_even_vs_odd_latin_squares_R1_H3_R1_H2_R1_H2_R2.H1 := OMA.LatinPP.key
