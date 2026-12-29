import OMAReductions.R_mse_1595838_R1_H2_R2_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Split of the tail `10500 < n + k` (with `2 ≤ k < n`) at `n + k = 12000`.
No pair with `10500 < n + k ≤ 12000` passes the two-sided `99989` size test; `H1` is that window
under the two-sided test only. `H2` is the tail `12000 < n + k` with all hypotheses of the parent.

-/

namespace OMA.R_mse_1595838_R1_H2_R2_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1

/-- The window `10500 < n + k ≤ 12000`. -/
def H1 : Prop :=
  let smallTotient99989 (a : ℕ) : ℚ :=
    (a : ℚ) * ∏ p ∈ a.primeFactors.filter (fun p => p ≤ 99989), (1 - (p : ℚ)⁻¹)
  let sizeCompatible99989 (u v : ℕ) : Prop :=
    let d : ℕ := if v % 2 = 1 then 4 else 2
    let b := Nat.fib v
    let t := (b.primeFactors.filter (fun p => ¬ p ≤ 99989)).card
    (99989 : ℚ) * smallTotient99989 b ^ d ≤ (99989 + (d : ℚ) * t) * smallTotient99989 (Nat.fib u) ^ d
  ∀ n k : ℕ, 8 < n → 2 ≤ k → k < n → 10500 < n + k → n + k ≤ 12000 →
    sizeCompatible99989 n (n + k) → sizeCompatible99989 (n + k) n →
    (Nat.fib n).totient ≠ (Nat.fib (n + k)).totient

/-- The tail `12000 < n + k` with all hypotheses of the parent. -/
def H2 : Prop :=
  let smallTotient (a : ℕ) : ℚ :=
    (a : ℚ) * ∏ p ∈ a.primeFactors.filter (fun p => p ≤ 29), (1 - (p : ℚ)⁻¹)
  let sizeCompatible (n m : ℕ) : Prop :=
    let d : ℕ := if m % 2 = 1 then 4 else 2
    let b := Nat.fib m
    let t := (b.primeFactors.filter (fun p => ¬ p ≤ 29)).card
    (29 : ℚ) * smallTotient b ^ d ≤ (29 + (d : ℚ) * t) * smallTotient (Nat.fib n) ^ d
  let exponent (a p : ℕ) : ℕ :=
    a.factorization p - (if p ∈ a.primeFactors then 1 else 0) +
      ∑ q ∈ a.primeFactors, (q - 1).factorization p
  let valuationCompatible (n m : ℕ) : Prop :=
    ∀ p ∈ ({2, 3, 5, 7} : Finset ℕ), exponent (Nat.fib n) p = exponent (Nat.fib m) p
  let smallTotient99989 (a : ℕ) : ℚ :=
    (a : ℚ) * ∏ p ∈ a.primeFactors.filter (fun p => p ≤ 99989), (1 - (p : ℚ)⁻¹)
  let sizeCompatible99989 (u v : ℕ) : Prop :=
    let d : ℕ := if v % 2 = 1 then 4 else 2
    let b := Nat.fib v
    let t := (b.primeFactors.filter (fun p => ¬ p ≤ 99989)).card
    (99989 : ℚ) * smallTotient99989 b ^ d ≤ (99989 + (d : ℚ) * t) * smallTotient99989 (Nat.fib u) ^ d
  ∀ n k : ℕ, 8 < n → 2 ≤ k → k < n → 12000 < n + k →
    2 ^ (k / 2) < (Nat.fib (n + k)).primeFactors.card + 1 →
    (Nat.fib (n + k)).totient < Nat.fib n →
    sizeCompatible n (n + k) → valuationCompatible n (n + k) →
    sizeCompatible99989 n (n + k) → sizeCompatible99989 (n + k) n →
    (Nat.fib n).totient ≠ (Nat.fib (n + k)).totient

theorem main : H1 → H2 → OMA.R_mse_1595838_R1_H2_R2_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H4_R1.H3 := by
  intro h1 h2
  dsimp only [H1, H2, OMA.R_mse_1595838_R1_H2_R2_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H4_R1.H3] at h1 h2 ⊢
  intro n k hn hk hkn hlo hgap hb hs hv ht1 ht2
  by_cases hle : n + k ≤ 12000
  · exact h1 n k hn hk hkn hlo hle ht1 ht2
  · exact h2 n k hn hk hkn (by omega) hgap hb hs hv ht1 ht2

end OMA.R_mse_1595838_R1_H2_R2_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1
