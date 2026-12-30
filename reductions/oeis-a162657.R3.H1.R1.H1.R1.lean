import OMAReductions.R_oeis_a162657_R3_H1_R1

/-!
Bisect H1 band (0, 300] at n = 150.
-/

namespace OMA.R_oeis_a162657_R3_H1_R1_H1_R1

open ArithmeticFunction

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 150 → ¬ Nat.Coprime (sigma 1 n) n →
    ¬ (∃ N q : ℕ, q.Prime ∧ ¬ q ∣ N ∧ n = N*q) →
    (∀ N q a : ℕ, 0 < N → q.Prime → 0 < a → ¬ q ∣ N → n = N*q^a →
      ∃ t w : ℕ, 0 < t ∧ sigma 1 (q^a) = t*w ∧ Nat.Coprime w N ∧
        (∀ p : ℕ, p.Prime → p ∣ t → p ∣ N) ∧
        (∃ k u : ℕ, 0 < k ∧ sigma 1 (N*t*k) = k*u ∧ Nat.Coprime u (N*t)) ∧
        ∀ k u : ℕ, 0 < k → sigma 1 (N*t*k) = k*u → Nat.Coprime u (N*t) →
          q ∣ k*u ∧ ∀ v L s : ℕ, Nat.Coprime v N → t*v = L*q+s →
            q < 2*k ∨ q ≤ max L s * N^2 * k) →
    ∃ k u : ℕ, 0 < k ∧ sigma 1 (n*k) = k*u ∧ Nat.Coprime u n

def H2 : Prop :=
  ∀ n : ℕ, 150 < n → n ≤ 300 → ¬ Nat.Coprime (sigma 1 n) n →
    ¬ (∃ N q : ℕ, q.Prime ∧ ¬ q ∣ N ∧ n = N*q) →
    (∀ N q a : ℕ, 0 < N → q.Prime → 0 < a → ¬ q ∣ N → n = N*q^a →
      ∃ t w : ℕ, 0 < t ∧ sigma 1 (q^a) = t*w ∧ Nat.Coprime w N ∧
        (∀ p : ℕ, p.Prime → p ∣ t → p ∣ N) ∧
        (∃ k u : ℕ, 0 < k ∧ sigma 1 (N*t*k) = k*u ∧ Nat.Coprime u (N*t)) ∧
        ∀ k u : ℕ, 0 < k → sigma 1 (N*t*k) = k*u → Nat.Coprime u (N*t) →
          q ∣ k*u ∧ ∀ v L s : ℕ, Nat.Coprime v N → t*v = L*q+s →
            q < 2*k ∨ q ≤ max L s * N^2 * k) →
    ∃ k u : ℕ, 0 < k ∧ sigma 1 (n*k) = k*u ∧ Nat.Coprime u n

theorem main : H1 → H2 → OMA.R_oeis_a162657_R3_H1_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 150
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a162657_R3_H1_R1_H1_R1
