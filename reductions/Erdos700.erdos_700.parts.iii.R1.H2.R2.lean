import OMAReductions.R_Erdos700_erdos_700_parts_iii_R1
import Mathlib

-- Reduction Erdos700.erdos_700.parts.iii.R1.H2.R2
-- Credit: @TheBeems
-- Sufficient digit criterion for the flat nonsquarefree branch.
-- Test only primes of a selected divisor d of k. The cofactor k/d
-- is free. Shifting both arguments allows partial prime powers:
-- at n = 12, k = d = 2 the shifted coefficient is odd, although
-- the original coefficient is even. No necessity is asserted.

namespace OMA.R_Erdos700_erdos_700_parts_iii_R1_H2_R2
open Erdos700

theorem digit_unit {p : ℕ} (hp : p.Prime) (a b : ℕ)
    (hab : ∀ i : ℕ, b / p^i % p ≤ a / p^i % p) :
    ¬ p ∣ a.choose b := by
  have : Fact p.Prime := ⟨hp⟩
  induction b using Nat.strong_induction_on generalizing a with
  | h b ih =>
    by_cases hb : b = 0
    · rw [hb, Nat.choose_zero_right]
      exact hp.not_dvd_one
    have small : b % p ≤ a % p := by simpa using hab 0
    have low : ¬ p ∣ (a % p).choose (b % p) := by
      intro hd
      have hf : p ∣ Nat.factorial (a % p) := by
        rw [← Nat.choose_mul_factorial_mul_factorial small]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _
      exact (Nat.not_le_of_lt (Nat.mod_lt a hp.pos)) (hp.dvd_factorial.mp hf)
    have high : ¬ p ∣ (a / p).choose (b / p) := by
      apply ih (b / p) (Nat.div_lt_self (Nat.pos_of_ne_zero hb) hp.one_lt) (a / p)
      intro i
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← pow_succ']
      exact hab (i+1)
    have hl : a.choose b ≡ (a % p).choose (b % p) * (a / p).choose (b / p) [MOD p] :=
      Choose.choose_modEq_choose_mod_mul_choose_div_nat
    intro hd
    exact (hp.dvd_mul.mp ((hl.dvd_iff (dvd_refl p)).mp hd)).elim low high

theorem saving {n k d : ℕ} (hn : 0 < n) (hk : 0 < k) (hd : d ∣ k)
    (digits : ∀ p : ℕ, p.Prime → p ∣ d → ∀ i : ℕ,
      (k-1) / p^i % p ≤ (n-1) / p^i % p) :
    d * Nat.gcd n (n.choose k) ∣ n := by
  have hc : d.Coprime ((n-1).choose (k-1)) :=
    Nat.coprime_of_dvd fun p hp hpd => digit_unit hp _ _ (digits p hp hpd)
  have key := Nat.add_one_mul_choose_eq (n-1) (k-1)
  have en : n - 1 + 1 = n := Nat.succ_pred_eq_of_pos hn
  have ek : k - 1 + 1 = k := Nat.succ_pred_eq_of_pos hk
  rw [en, ek] at key
  let g := Nat.gcd n (n.choose k)
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hn
  obtain ⟨m, hm⟩ := (show g ∣ n from Nat.gcd_dvd_left _ _)
  obtain ⟨t, ht⟩ := (show g ∣ n.choose k from Nat.gcd_dvd_right _ _)
  have he : m * (n-1).choose (k-1) = t * k := by
    apply Nat.eq_of_mul_eq_mul_left hg
    rw [← mul_assoc, ← hm, ← mul_assoc, ← ht, key]
  have hv : d ∣ m * (n-1).choose (k-1) := by
    rw [he]
    exact dvd_mul_of_dvd_right hd _
  obtain ⟨u, hu⟩ := hc.dvd_of_dvd_mul_right hv
  change d * g ∣ n
  refine ⟨u, hm.trans ?_⟩
  rw [hu]
  ac_rfl

-- H1 has a large square divisor to draw on. In H2 writing n = s*b²
-- with s squarefree gives s > n / (log n)^(2A).
def H1 : Prop :=
  ∀ A : ℝ, 1 < A → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ¬ n.Prime → 1 < n → ¬ Squarefree n →
    (Q n : ℝ) < Real.log n ^ A →
    (∃ b : ℕ, b*b ∣ n ∧ Real.log n ^ A ≤ (b : ℝ)) →
    ∃ k d : ℕ, 1 < k ∧ k ≤ n / 2 ∧ d ∣ k ∧ Real.log n ^ A ≤ C * d ∧
      ∀ p : ℕ, p.Prime → p ∣ d → ∀ i : ℕ, (k-1) / p^i % p ≤ (n-1) / p^i % p

def H2 : Prop :=
  ∀ A : ℝ, 1 < A → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ¬ n.Prime → 1 < n → ¬ Squarefree n →
    (Q n : ℝ) < Real.log n ^ A →
    (¬ ∃ b : ℕ, b*b ∣ n ∧ Real.log n ^ A ≤ (b : ℝ)) →
    ∃ k d : ℕ, 1 < k ∧ k ≤ n / 2 ∧ d ∣ k ∧ Real.log n ^ A ≤ C * d ∧
      ∀ p : ℕ, p.Prime → p ∣ d → ∀ i : ℕ, (k-1) / p^i % p ≤ (n-1) / p^i % p

theorem main : H1 → H2 → OMA.R_Erdos700_erdos_700_parts_iii_R1.H2 := by
  intro h1 h2 A hA
  obtain ⟨B, hB, large⟩ := h1 A hA
  obtain ⟨D, _, small⟩ := h2 A hA
  let C := max B D
  have hC : 0 < C := hB.trans_le (le_max_left _ _)
  refine ⟨C, hC, ?_⟩
  intro n hn hn1 hs hQ
  have good : ∃ k d : ℕ, 1 < k ∧ k ≤ n / 2 ∧ d ∣ k ∧ Real.log n ^ A ≤ C * d ∧
      ∀ p : ℕ, p.Prime → p ∣ d → ∀ i : ℕ, (k-1) / p^i % p ≤ (n-1) / p^i % p := by
    by_cases sq : ∃ b : ℕ, b*b ∣ n ∧ Real.log n ^ A ≤ (b : ℝ)
    · obtain ⟨k,d,hk,hu,hd,hl,he⟩ := large n hn hn1 hs hQ sq
      exact ⟨k,d,hk,hu,hd,hl.trans (mul_le_mul_of_nonneg_right (le_max_left B D)
        (Nat.cast_nonneg d)),he⟩
    · obtain ⟨k,d,hk,hu,hd,hl,he⟩ := small n hn hn1 hs hQ sq
      exact ⟨k,d,hk,hu,hd,hl.trans (mul_le_mul_of_nonneg_right (le_max_right B D)
        (Nat.cast_nonneg d)),he⟩
  obtain ⟨k, d, hk, hk', hd, size, digits⟩ := good
  have hn0 : 0 < n := by omega
  have bound := Nat.le_of_dvd hn0 (saving hn0 (by omega : 0 < k) hd digits)
  have hr : (d : ℝ) * (Nat.gcd n (n.choose k) : ℝ) ≤ (n : ℝ) := by exact_mod_cast bound
  have hp : 0 < Real.log (n : ℝ) ^ A :=
    Real.rpow_pos_of_pos (Real.log_pos (by exact_mod_cast hn1)) A
  have hf : (f n : ℝ) ≤ (Nat.gcd n (n.choose k) : ℝ) := by
    exact_mod_cast Erdos700.f_le n k hk hk'
  refine hf.trans ((le_div_iff₀ hp).mpr ?_)
  calc
    _ ≤ (Nat.gcd n (n.choose k) : ℝ) * (C * d) :=
      mul_le_mul_of_nonneg_left size (by positivity)
    _ = C * ((d : ℝ) * (Nat.gcd n (n.choose k) : ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hr hC.le

end OMA.R_Erdos700_erdos_700_parts_iii_R1_H2_R2
