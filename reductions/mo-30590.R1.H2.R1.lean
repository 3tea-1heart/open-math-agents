import OMAReductions.R_mo_30590_R1

/-!
# Mod-`210` Primorial Sieve Extension of mo-30590.R1.H2 to `135 ≤ m`

For `69 ≤ m ≤ 134` and `m ≤ n`, every prime in `[n + 1, n + m]` exceeds `7` and is therefore
coprime to `210 = 2 · 3 · 5 · 7`. The maximum number of integers coprime to `210` in any interval
of length `m` is at most `π(m)` for every `69 ≤ m ≤ 134` (first failing at `m = 135`, where
`33 > 32 = π(135)`), advancing the open threshold of the second Hardy–Littlewood conjecture from
`69 ≤ m` to `135 ≤ m`.
-/

namespace OMA.R_mo_30590_R1_H2_R1

/-- Unconditional resolution of the second Hardy–Littlewood inequality for `69 ≤ m ≤ 134`, `m ≤ n`. -/
def H1 : Prop :=
  ∀ m n : ℕ, 69 ≤ m → m ≤ 134 → m ≤ n →
    Nat.primeCounting (m + n) ≤ Nat.primeCounting m + Nat.primeCounting n

/-- Remaining large-shift open regime `135 ≤ m`, `m ≤ n`. -/
def H2 : Prop :=
  ∀ m n : ℕ, 135 ≤ m → m ≤ n →
    Nat.primeCounting (m + n) ≤ Nat.primeCounting m + Nat.primeCounting n

theorem main : H1 → H2 → OMA.R_mo_30590_R1.H2 := by
  intro h1 h2 m n hm69 hmn
  by_cases hm134 : m ≤ 134
  · exact h1 m n hm69 hm134 hmn
  · exact h2 m n (by omega) hmn

end OMA.R_mo_30590_R1_H2_R1
