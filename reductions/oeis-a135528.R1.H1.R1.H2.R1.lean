import OMAReductions.R_oeis_a135528_R1_H1_R1
import Mathlib

/-!
# Fourth moments for the odd-prime word modulo four
Credit: @Zihanbubu. Source: https://oeis.org/A135528.
Follow the indexing in PR #354316. For background on aperiodic
autocorrelation see K.-U. Schmidt, https://arxiv.org/abs/1602.03722.
No independence assumption or theorem on random words is used.
-/
namespace OMA.R_oeis_a135528_R1_H1_R1_H2_R1
open Finset OMA.S_oeis_a135528

def H1 : Prop :=
  let corr (b : ℕ → ℕ) (n d : ℕ) : ℤ :=
    ∑ j ∈ range (n-d), if b j = b (j+d) then (1:ℤ) else -1
  ∀ (b : ℕ → ℕ) (n d : ℕ), 1 ≤ d → d < n →
    32^4 * (∑ e ∈ Ico 1 n, corr b n e ^ 4) < (31 * ((n-d:ℕ):ℤ))^4 →
    n-d < 64 * ((range (n-d)).filter fun j => b j ≠ b (j+d)).card

def H2 : Prop :=
  let corr (b : ℕ → ℕ) (n d : ℕ) : ℤ :=
    ∑ j ∈ range (n-d), if b j = b (j+d) then (1:ℤ) else -1
  let b := fun j : ℕ => T 0 (j+2) % 4
  ∀ r : ℕ, 2 ≤ r →
    let k : ℕ := 2^(r+2)
    32^4 * (∑ e ∈ Ico 1 (2*k-1), corr b (2*k-1) e ^ 4) <
      (31 * ((k-1:ℕ):ℤ))^4

theorem overlap_bound : H1 := by
  intro b n d hd hdn budget
  let corr (b : ℕ → ℕ) (n d : ℕ) : ℤ :=
    ∑ j ∈ range (n-d), if b j = b (j+d) then (1:ℤ) else -1
  let M := ((range (n-d)).filter fun j => b j ≠ b (j+d)).card
  have eq : corr b n d = ((n-d : ℕ):ℤ) - 2*M := by
    have at_j (j : ℕ) : (if b j = b (j+d) then (1:ℤ) else -1) =
        1 - 2 * (if b j ≠ b (j+d) then (1:ℤ) else 0) := by
      by_cases h : b j = b (j+d) <;> simp [h]
    unfold corr
    simp_rw [at_j]
    rw [sum_sub_distrib,← mul_sum,← sum_filter]
    simp [M]
  have part : corr b n d ^ 4 ≤ ∑ e ∈ Ico 1 n, corr b n e ^ 4 :=
    single_le_sum (f:=fun e => corr b n e ^ 4)
      (fun e _ => by positivity) (mem_Ico.mpr ⟨hd,hdn⟩)
  change n-d < 64*M
  by_contra! small
  have lb : 31 * ((n-d : ℕ):ℤ) ≤ 32 * corr b n d := by omega
  have h := pow_le_pow_left₀ (by positivity) lb 4
  rw [mul_pow 32] at h
  exact (not_le_of_gt budget) (h.trans (mul_le_mul_of_nonneg_left part (by norm_num)))

theorem main : H1 → H2 → OMA.R_oeis_a135528_R1_H1_R1.H2 := by
  intro separation moment r
  let corr (b : ℕ → ℕ) (n d : ℕ) : ℤ :=
    ∑ j ∈ range (n-d), if b j = b (j+d) then (1:ℤ) else -1
  have h2 : T 0 2 = 3 := Nat.nth_prime_one_eq_three
  by_cases rs : r < 2
  · interval_cases r
    · have h6 : T 0 6 = 13 := Nat.nth_count (by decide : Nat.Prime 13)
      refine ⟨2,le_rfl,by decide,?_⟩
      change T 0 2 % 4 ≠ T 0 6 % 4
      rw [h2,h6]
      decide
    · have h10 : T 0 10 = 29 := Nat.nth_count (by decide : Nat.Prime 29)
      refine ⟨2,le_rfl,by decide,?_⟩
      change T 0 2 % 4 ≠ T 0 10 % 4
      rw [h2,h10]
      decide
  let k : ℕ := 2^(r+2)
  let b := fun j : ℕ => T 0 (j+2) % 4
  have hk : 4 ≤ k := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
    (show 2 ≤ r+2 by omega)
  have h := separation b (2*k-1) k (by omega) (by omega)
  rw [show 2*k-1-k=k-1 by omega] at h
  have m := h (moment r (by omega))
  obtain ⟨j,hj⟩ := card_pos.mp
    (show 0 < ((range (k-1)).filter fun j => b j ≠ b (j+k)).card by omega)
  obtain ⟨a,c⟩ := mem_filter.mp hj
  have := mem_range.mp a
  refine ⟨j+2,by omega,show j+2 ≤ k by omega,?_⟩
  change T 0 (j+2) % 4 ≠ T 0 (j+2+k) % 4
  rw [show j+2+k=j+k+2 by omega]
  exact c

end OMA.R_oeis_a135528_R1_H1_R1_H2_R1
