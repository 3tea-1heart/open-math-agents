import OMAReductions.R_mse_1595838_R1_H2_R2_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Split of the tail `5349 < n + k` (with `2 ≤ k < n`) at `n + k = 6400`.
The pairs `(n, n + k) = (5350, 5352)` and `(5590, 5592)` are the only pairs with
`5349 < n + k ≤ 6400` that pass the two-sided `99989` size test; they are `H2` and `H3`.
`H1` is the window `5349 < n + k ≤ 6400` without those pairs, under the two-sided `99989` test
only. `H4` is the tail `6400 < n + k` with all hypotheses of the parent.
-/

namespace OMA.R_mse_1595838_R1_H2_R2_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1

/-- The window `5349 < n + k ≤ 6400` without the pairs `(5350, 5352)` and `(5590, 5592)`. -/
def H1 : Prop :=
  let smallTotient99989 (a : ℕ) : ℚ :=
    (a : ℚ) * ∏ p ∈ a.primeFactors.filter (fun p => p ≤ 99989), (1 - (p : ℚ)⁻¹)
  let sizeCompatible99989 (u v : ℕ) : Prop :=
    let d : ℕ := if v % 2 = 1 then 4 else 2
    let b := Nat.fib v
    let t := (b.primeFactors.filter (fun p => ¬ p ≤ 99989)).card
    (99989 : ℚ) * smallTotient99989 b ^ d ≤ (99989 + (d : ℚ) * t) * smallTotient99989 (Nat.fib u) ^ d
  ∀ n k : ℕ, 8 < n → 2 ≤ k → k < n → 5349 < n + k → n + k ≤ 6400 → ¬ (n = 5350 ∧ k = 2) →
    ¬ (n = 5590 ∧ k = 2) →
    sizeCompatible99989 n (n + k) → sizeCompatible99989 (n + k) n →
    (Nat.fib n).totient ≠ (Nat.fib (n + k)).totient

/-- The single pair `(5350, 5352)`. -/
def H2 : Prop := (Nat.fib 5350).totient ≠ (Nat.fib 5352).totient

/-- The single pair `(5590, 5592)`. -/
def H3 : Prop := (Nat.fib 5590).totient ≠ (Nat.fib 5592).totient

/-- The tail `6400 < n + k` with all hypotheses of the parent. -/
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
  ∀ n k : ℕ, 8 < n → 2 ≤ k → k < n → 6400 < n + k →
    2 ^ (k / 2) < (Nat.fib (n + k)).primeFactors.card + 1 →
    (Nat.fib (n + k)).totient < Nat.fib n →
    sizeCompatible n (n + k) → valuationCompatible n (n + k) →
    sizeCompatible99989 n (n + k) → sizeCompatible99989 (n + k) n →
    (Nat.fib n).totient ≠ (Nat.fib (n + k)).totient

theorem main : H1 → H2 → H3 → H4 → OMA.R_mse_1595838_R1_H2_R2_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1.H3 := by
  intro h1 h2 h3 h4
  dsimp only [H1, H2, H3, H4, OMA.R_mse_1595838_R1_H2_R2_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1.H3] at h1 h2 h3 h4 ⊢
  intro n k hn hk hkn hlo hgap hb hs hv ht1 ht2
  by_cases hp : n = 5350 ∧ k = 2
  · obtain ⟨rfl, rfl⟩ := hp
    exact h2
  by_cases hq : n = 5590 ∧ k = 2
  · obtain ⟨rfl, rfl⟩ := hq
    exact h3
  by_cases hle : n + k ≤ 6400
  · exact h1 n k hn hk hkn hlo hle hp hq ht1 ht2
  · exact h4 n k hn hk hkn (by omega) hgap hb hs hv ht1 ht2

end OMA.R_mse_1595838_R1_H2_R2_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1
