import OMAReductions.R_LanderParkinSelfridge_lander_parkin_selfridge_R1_H2_R1

/-!
# Exact Discharge of `n = m = 1` and Euler (`n = 1`) vs. Multi-Term (`2 ≤ n ≤ m`) Split for Lander–Parkin–Selfridge (`R1.H2.R1.H2`)

Unconditionally proves that the single-term case `n = 1, m = 1` is impossible in
`LanderParkinSelfridge.lander_parkin_selfridge.R1.H2.R1.H2` (`x 0 ^ k = y 0 ^ k` with `k ≥ 5`
forces `x 0 = y 0`, contradicting `x 0 ≠ y 0`), immediately forcing `2 ≤ m`.

Splits the remaining primitive equations (`5 ≤ k`, `2 ≤ m`, `n + m < k`) into:
- `H1`: Euler's sum-of-powers conjecture (`n = 1`, `2 ≤ m`, `m + 1 < k`: a single `k`-th power
  equals a sum of `m` positive `k`-th powers);
- `H2`: symmetric multi-term Lander–Parkin–Selfridge equations (`2 ≤ n ≤ m`, `n + m < k`).
-/

namespace OMA.R_LanderParkinSelfridge_lander_parkin_selfridge_R1_H2_R1_H2_R1

/-- Euler's sum-of-powers branch (`n = 1`, `2 ≤ m`, `m + 1 < k`, `5 ≤ k`). -/
def H1 : Prop :=
  ∀ (k m : ℕ) (x : ℕ) (y : Fin m → ℕ), 5 ≤ k →
    2 ≤ m → 1 + m < k →
    0 < x → (∀ j, 0 < y j) → (∀ j, x ≠ y j) →
    (∀ p : ℕ, p.Prime → (¬ p ∣ x) ∨ (∃ j, ¬ p ∣ y j)) →
    x ^ k ≠ ∑ j, y j ^ k

/-- Multi-term Lander–Parkin–Selfridge branch (`2 ≤ n ≤ m`, `n + m < k`, `5 ≤ k`). -/
def H2 : Prop :=
  ∀ (k n m : ℕ) (x : Fin n → ℕ) (y : Fin m → ℕ), 5 ≤ k →
    2 ≤ n → n ≤ m → n + m < k →
    (∀ i, 0 < x i) → (∀ j, 0 < y j) → (∀ i j, x i ≠ y j) →
    (∀ p : ℕ, p.Prime → (∃ i, ¬ p ∣ x i) ∨ (∃ j, ¬ p ∣ y j)) →
    ∑ i, x i ^ k ≠ ∑ j, y j ^ k

theorem main :
    H1 → H2 → OMA.R_LanderParkinSelfridge_lander_parkin_selfridge_R1_H2_R1.H2 := by
  intro h1 h2 k n m x y hk hn hnm hlt hx hy hne hprim
  by_cases hn1 : n = 1
  · subst hn1
    by_cases hm1 : m = 1
    · subst hm1
      intro heq
      simp only [Fin.sum_univ_one] at heq
      have hxy : x 0 = y 0 := Nat.pow_left_injective (by omega : k ≠ 0) heq
      exact hne 0 0 hxy
    · have hm2 : 2 ≤ m := by omega
      have hprim1 : ∀ p : ℕ, p.Prime → (¬ p ∣ x 0) ∨ (∃ j, ¬ p ∣ y j) := by
        intro p hp
        rcases hprim p hp with ⟨i, hi⟩ | hj
        · rw [Subsingleton.elim i 0] at hi
          exact Or.inl hi
        · exact Or.inr hj
      have hres := h1 k m (x 0) y hk hm2 hlt (hx 0) hy (fun j => hne 0 j) hprim1
      simpa only [Fin.sum_univ_one] using hres
  · exact h2 k n m x y hk (by omega) hnm hlt hx hy hne hprim

end OMA.R_LanderParkinSelfridge_lander_parkin_selfridge_R1_H2_R1_H2_R1
