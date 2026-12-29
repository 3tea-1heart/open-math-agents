import OMAReductions.R_oeis_a177356_R5

-- Credit: @Jinxboy
-- Source: https://oeis.org/A177356 (binary rumor sequence)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a177356.R5.lean
-- Related barrier argument for higher bases in reductions/oeis-a177356.R1.H2.R3.lean

/-!
For an odd starting offset n, ask for a binary subset sum within one unit
below 2^k. Only the final sum is constrained. The digits need not be the
successive quotients of the rumor sequence. The lemmas below explain why
an arbitrary word suffices even if its early digits disagree with those
quotients. The other open condition rules out infinitely many returns to 1.
-/
namespace OMA.R_oeis_a177356_R5_H1_R2

open OMA.S_oeis_a177356
open OMA.R_oeis_a177356_R5

/-- At some positive length the indicated weights have a subset summing to
either 2^k or 2^k - 1. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → n % 2 = 1 → ∃ k : ℕ, 0 < k ∧ ∃ s : Finset ℕ,
    let w := ∑ i ∈ Finset.range k, 2 ^ (k - (i+1)) * (if i ∈ s then n+i+1 else 0)
    w ≤ 2^k ∧ 2^k ≤ w + 1

/-- For each odd offset the unit seed visits 1 only finitely often. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n → n % 2 = 1 → ∃ T : ℕ, ∀ j ≥ T, rumorSeq 2 n 1 j ≠ 1

/-- Unless a boundary has been visited, the residual 2^j - w is either
negative, at least n+j+2, or exactly the genuine state. Both outer
regions are invariant under doubling and optionally subtracting n+j+1. -/
lemma advance (m w p z c : ℕ) (hz : z < m) (hc : c = m ∨ c = 0)
    (h : p < w ∨ w + (m+1) ≤ p ∨ w + z = p)
    (hi : 2 ≤ 2*z % m) :
    p*2 < 2*w+c ∨ 2*w+c+(m+2) ≤ p*2 ∨ 2*w+c+2*z%m = p*2 := by
  by_cases hl : 2*z < m
  · rw [Nat.mod_eq_of_lt hl] at hi ⊢
    omega
  · have hr : 2*z % m = 2*z - m := by
      rw [Nat.mod_eq_sub_mod (by omega : m ≤ 2*z), Nat.mod_eq_of_lt (by omega)]
    rw [hr] at hi ⊢
    omega

lemma visit (n k : ℕ) (hn : 3 ≤ n) (hk : 0 < k) (s : Finset ℕ)
    (hit : let w := ∑ i ∈ Finset.range k, 2 ^ (k - (i+1)) * (if i ∈ s then n+i+1 else 0)
           w ≤ 2^k ∧ 2^k ≤ w + 1) :
    ∃ j : ℕ, 0 < j ∧ j ≤ k ∧ rumorSeq 2 n 1 j ≤ 1 := by
  let c (i : ℕ) := if i ∈ s then n+i+1 else 0
  let W (j : ℕ) := ∑ i ∈ Finset.range j, 2 ^ (j - (i+1)) * c i
  have recW (j : ℕ) : W (j+1) = 2 * W j + c j := by
    unfold W
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul, Finset.mul_sum]
    apply congrArg (· + c j)
    refine Finset.sum_congr rfl fun i hi => ?_
    have := Finset.mem_range.mp hi
    rw [show j+1-(i+1) = (j-(i+1))+1 by omega, pow_succ', mul_assoc]
  by_contra no
  have high (j : ℕ) (hj : 0 < j) (hle : j ≤ k) : 2 ≤ rumorSeq 2 n 1 j := by
    by_contra h
    exact no ⟨j, hj, hle, by omega⟩
  have inv (j : ℕ) (hj : j ≤ k) :
      2^j < W j ∨ W j + (n+j+2) ≤ 2^j ∨ W j + rumorSeq 2 n 1 j = 2^j := by
    induction j with
    | zero => exact Or.inr (Or.inr (by simp [W, rumorSeq]))
    | succ j ih =>
      have hz : rumorSeq 2 n 1 j < n+j+1 := by
        by_cases h : j = 0
        · subst j
          rw [rumorSeq_zero]
          omega
        · exact Nat.lt_succ_of_lt (rumorSeq_lt_of_pos (by omega))
      have hc : c j = n+j+1 ∨ c j = 0 := by unfold c; split <;> simp
      have hi := high (j+1) (by omega) hj
      rw [rumorSeq_succ, show j+1+n = n+j+1 by omega] at hi
      rw [recW, pow_succ, rumorSeq_succ, show j+1+n = n+j+1 by omega, ← Nat.add_assoc n j 1]
      exact advance (n+j+1) (W j) (2^j) (rumorSeq 2 n 1 j) (c j) hz hc (ih (by omega)) hi
  change W k ≤ 2^k ∧ 2^k ≤ W k + 1 at hit
  have := inv k le_rfl
  have := high k hk le_rfl
  omega

theorem main : H1 → H2 → OMA.R_oeis_a177356_R5.H1 := by
  intro certificates finiteVisits n hn odd
  obtain ⟨T, last⟩ := finiteVisits n hn odd
  by_contra never
  have later (j : ℕ) (hj : rumorSeq 2 n 1 j = 1) :
      ∃ l : ℕ, j < l ∧ rumorSeq 2 n 1 l = 1 := by
    have parity : (n+j) % 2 = 1 := by
      by_cases h : j = 0
      · simpa [h] using odd
      · by_contra he
        have hd : 2 ∣ n+j := Nat.dvd_of_mod_eq_zero (by omega)
        have hdiv := dvd_rumorSeq_of_dvd (z := 1) (by omega : 0 < j) hd
        rw [hj] at hdiv
        omega
    obtain ⟨k, hk, s, hit⟩ := certificates (n+j) (by omega) parity
    obtain ⟨i, hi, _, h⟩ := visit (n+j) k (by omega) hk s hit
    have he : rumorSeq 2 n 1 (j+i) ≤ 1 := by rw [rumorSeq_shift, hj]; exact h
    have hne : rumorSeq 2 n 1 (j+i) ≠ 0 := fun h0 => never ⟨_, h0⟩
    exact ⟨j+i, by omega, by omega⟩
  have returns (t : ℕ) : ∃ j ≥ t, rumorSeq 2 n 1 j = 1 := by
    induction t with
    | zero => exact ⟨0, le_rfl, rfl⟩
    | succ t ih =>
      obtain ⟨j, hj, hj'⟩ := ih
      obtain ⟨l, hl, hl'⟩ := later j hj'
      exact ⟨l, by omega, hl'⟩
  obtain ⟨j, hj, hj'⟩ := returns T
  exact last j hj hj'

end OMA.R_oeis_a177356_R5_H1_R2
