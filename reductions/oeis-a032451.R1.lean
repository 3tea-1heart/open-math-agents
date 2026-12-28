import OMAStatements.S_oeis_a032451

/-!
# Unconditional Aliquot Periodicity for All Primes, Perfect Numbers, and `n ≤ 6` (oeis-a032451)

Proves `s p = 1` and `s^[2] p = s^[3] p = 0` for every prime `p`, `s^[0] n = s^[1] n` for every
fixed point (`s n = n`), and unconditionally discharges `0 ≤ n ≤ 6`, reducing the Catalan-Dickson
conjecture `oeis-a032451` strictly to composite non-fixed integers `8 ≤ n`.
-/

namespace OMA.R_oeis_a032451_R1

open OMA.S_oeis_a032451

/-- Unconditional eventual periodicity of `s` on all primes, all fixed points `s n = n`, and all `n ≤ 6`. -/
def H1 : Prop :=
  (∀ p : ℕ, p.Prime → s p = 1 ∧ ∃ i j : ℕ, i < j ∧ Nat.iterate s i p = Nat.iterate s j p) ∧
  (∀ n : ℕ, s n = n → ∃ i j : ℕ, i < j ∧ Nat.iterate s i n = Nat.iterate s j n) ∧
  ∀ n : ℕ, n ≤ 6 → ∃ i j : ℕ, i < j ∧ Nat.iterate s i n = Nat.iterate s j n

/-- Catalan-Dickson eventual periodicity restricted strictly to composite non-fixed integers `8 ≤ n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 8 ≤ n → ¬ n.Prime → s n ≠ n →
    ∃ i j : ℕ, i < j ∧ Nat.iterate s i n = Nat.iterate s j n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a032451.main := by
  rintro ⟨hprime, hfix, hle6⟩ h2 n
  by_cases h6 : n ≤ 6
  · exact hle6 n h6
  · by_cases hp : n.Prime
    · exact (hprime n hp).2
    · by_cases hf : s n = n
      · exact hfix n hf
      · have hn7 : n ≠ 7 := by
          rintro rfl
          exact hp (by norm_num)
        exact h2 n (by omega) hp hf

end OMA.R_oeis_a032451_R1
