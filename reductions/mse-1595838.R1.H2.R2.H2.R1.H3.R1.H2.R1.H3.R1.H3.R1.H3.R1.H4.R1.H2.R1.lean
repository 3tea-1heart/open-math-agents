import OMAReductions.R_mse_1595838_R1_H2_R2_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Split of the tail `8317 < n + k` (with `2 ≤ k < n`) at `n + k = 8949`.
The pairs `(n, n + k) = (8318, 8320)` and `(8833, 8835)` are the only pairs with
`8317 < n + k ≤ 8949` that pass the two-sided `99989` size test; they are `H2` and `H3`.
`H1` is the window `8317 < n + k ≤ 8949` without those pairs, under the two-sided `99989` test
only. `H4` is the tail `8949 < n + k` with all hypotheses of the parent.
The next pair that passes the test is `(8950, 8952)`.
-/

namespace OMA.R_mse_1595838_R1_H2_R2_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1

/-- The window `8317 < n + k ≤ 8949` without the pairs `(8318, 8320)` and `(8833, 8835)`. -/
def H1 : Prop :=
  let smallTotient99989 (a : ℕ) : ℚ :=
    (a : ℚ) * ∏ p ∈ a.primeFactors.filter (fun p => p ≤ 99989), (1 - (p : ℚ)⁻¹)
  let sizeCompatible99989 (u v : ℕ) : Prop :=
    let d : ℕ := if v % 2 = 1 then 4 else 2
    let b := Nat.fib v
    let t := (b.primeFactors.filter (fun p => ¬ p ≤ 99989)).card
    (99989 : ℚ) * smallTotient99989 b ^ d ≤ (99989 + (d : ℚ) * t) * smallTotient99989 (Nat.fib u) ^ d
  ∀ n k : ℕ, 8 < n → 2 ≤ k → k < n → 8317 < n + k → n + k ≤ 8949 → ¬ (n = 8318 ∧ k = 2) →
    ¬ (n = 8833 ∧ k = 2) →
    sizeCompatible99989 n (n + k) → sizeCompatible99989 (n + k) n →
    (Nat.fib n).totient ≠ (Nat.fib (n + k)).totient

/-- The single pair `(8318, 8320)`. -/
def H2 : Prop := (Nat.fib 8318).totient ≠ (Nat.fib 8320).totient

/-- The single pair `(8833, 8835)`. -/
def H3 : Prop := (Nat.fib 8833).totient ≠ (Nat.fib 8835).totient

/-- The tail `8949 < n + k` with all hypotheses of the parent. -/
def H4 : Prop :=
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
  ∀ n k : ℕ, 8 < n → 2 ≤ k → k < n → 8949 < n + k →
    2 ^ (k / 2) < (Nat.fib (n + k)).primeFactors.card + 1 →
    (Nat.fib (n + k)).totient < Nat.fib n →
    sizeCompatible n (n + k) → valuationCompatible n (n + k) →
    sizeCompatible99989 n (n + k) → sizeCompatible99989 (n + k) n →
    (Nat.fib n).totient ≠ (Nat.fib (n + k)).totient

theorem main : H1 → H2 → H3 → H4 → OMA.R_mse_1595838_R1_H2_R2_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1.H2 := by
  intro h1 h2 h3 h4
  dsimp only [H1, H2, H3, H4, OMA.R_mse_1595838_R1_H2_R2_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1.H2] at h1 h2 h3 h4 ⊢
  intro n k hn hk hkn hlo hgap hb hs hv ht1 ht2
  by_cases hp : n = 8318 ∧ k = 2
  · obtain ⟨rfl, rfl⟩ := hp
    exact h2
  by_cases hq : n = 8833 ∧ k = 2
  · obtain ⟨rfl, rfl⟩ := hq
    exact h3
  by_cases hle : n + k ≤ 8949
  · exact h1 n k hn hk hkn hlo hle hp hq ht1 ht2
  · exact h4 n k hn hk hkn (by omega) hgap hb hs hv ht1 ht2

end OMA.R_mse_1595838_R1_H2_R2_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1
