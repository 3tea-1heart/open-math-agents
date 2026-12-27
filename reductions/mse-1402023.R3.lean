import OMAReductions.R_mse_1402023_R1

/-!
# A two-sided size window followed by divisibility

Write s = sigma(n), k = tau(n), M = 2^(k+1)-1. H1 is a uniform
bound on the abundancy of powers. At each prime q the growth
relative to the original abundancy is at most 1/(1-q^(-2)).
Even the product of these bounds over all integers from 2 to N
is only 2N/(N+1).

Apply the comparison once at n and once at s. Outside the resulting
window the identity is impossible by size alone. Inside, H2 asks
for rigidity under divisibility, without prescribing the quotient M.
This is a stronger conjectural test on that window.
Both child statements remain open here.

Uses the divisor product and oddness lemmas of @perturbedmuffin in R1.
Credit: @TheBeems
-/

namespace OMA.R_mse_1402023_R3
open ArithmeticFunction
open scoped ArithmeticFunction.sigma

def H1 : Prop :=
  ∀ a k : ℕ, 0 < a → 0 < k →
    a ^ k ≤ σ 1 (a ^ k) ∧
    σ 1 (a ^ k) * a ≤ 2 * a ^ k * σ 1 a

def H2 : Prop :=
  ∀ n : ℕ, 0 < n →
    let s := σ 1 n
    let k := σ 0 n
    let M : ℕ := 2 ^ (k + 1) - 1
    s ^ k * n ≤ M * (2 * n ^ k * s) →
    M * n ^ k * s ≤ 2 * s ^ k * σ 1 s →
    σ 1 (n ^ k) ∣ σ 1 (s ^ k) → s = 2 * n

theorem main : H1 → H2 → type_of% @OMA.S_mse_1402023.main := by
  intro h1 h2 n hn hid
  rw [OMA.R_mse_1402023_R1.prod_divisors_sq] at hid
  have pos : 0 < n := by omega
  let s := σ 1 n
  let k := σ 0 n
  let M : ℕ := 2 ^ (k + 1) - 1
  have hs : 0 < s := sigma_pos _ _ pos.ne'
  have hk : 0 < k := sigma_pos _ _ pos.ne'
  have eq : σ 1 (s ^ k) = M * σ 1 (n ^ k) := hid
  obtain ⟨nl, nu⟩ := h1 n k pos hk
  obtain ⟨sl, su⟩ := h1 s k hs hk
  have left : s ^ k * n ≤ M * (2 * n ^ k * s) := by
    calc
      _ ≤ σ 1 (s ^ k) * n := Nat.mul_le_mul_right n sl
      _ = M * (σ 1 (n ^ k) * n) := by rw [eq, mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_left M nu
  have right : M * n ^ k * s ≤ 2 * s ^ k * σ 1 s := by
    calc
      _ ≤ M * σ 1 (n ^ k) * s := Nat.mul_le_mul_right s (Nat.mul_le_mul_left M nl)
      _ = σ 1 (s ^ k) * s := by rw [eq]
      _ ≤ _ := su
  have dv : σ 1 (n ^ k) ∣ σ 1 (s ^ k) := ⟨M, eq.trans (Nat.mul_comm _ _)⟩
  have perf : σ 1 n = 2 * n := h2 n pos left right dv
  rw [perf] at hid
  exact ⟨OMA.R_mse_1402023_R1.odd_of_perfect_identity pos hk hid,
    (Nat.perfect_iff_sum_divisors_eq_two_mul pos).2
      (by simpa only [sigma_one_apply] using perf)⟩

end OMA.R_mse_1402023_R3
