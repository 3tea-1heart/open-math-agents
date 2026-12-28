import OMAReductions.R_OeisA2426_conjecture_R1_H2_R1_H2_R1_H2_R1

-- Credit: @ErwinTxp
-- Source: Zhi-Wei Sun's comment of 30 Nov 2016 at https://oeis.org/A002426
-- reports numerical verification through 800000. This independently checks
-- the requested finite branch, proving the stronger result for every even
-- index from 4 to 302, including the cases without the extra digit conditions.

namespace TrinomialCheck

-- The kernel can divide factorials directly, avoiding repeated expansion
-- of the Pascal recursion for different binomial coefficients.
private def bin (n k : ℕ) : ℕ :=
  n.factorial / (k.factorial * (n-k).factorial)

private def partialSum (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => partialSum n k + bin n (2*k) * bin (2*k) k

private theorem partial_eq (n j : ℕ) (h : j ≤ n/2+1) :
    partialSum n j =
      ∑ k ∈ Finset.range j, n.choose (2*k) * (2*k).choose k := by
  induction j with
  | zero => simp [partialSum]
  | succ j ih =>
    rw [partialSum, Finset.sum_range_succ, ih (by omega),
      Nat.choose_eq_factorial_div_factorial (by omega : 2*j ≤ n),
      Nat.choose_eq_factorial_div_factorial (by omega : j ≤ 2*j)]
    rfl

private def row (k : ℕ) : Bool :=
  let n := k+k
  decide (partialSum n (n/2+1) % n^2 ≠ 1 % n^2)

set_option maxHeartbeats 2400000 in
private theorem table : (List.range' 2 150).all row = true := by
  decide +kernel

private theorem even_case {n : ℕ} (hn : 3 < n) (hb : n ≤ 303) (he : Even n) :
    ¬ OeisA2426.a n ≡ 1 [MOD n^2] := by
  obtain ⟨k,rfl⟩ := he
  have hk : k ∈ List.range' 2 150 := List.mem_range'_1.mpr (by omega)
  have ht := List.all_eq_true.mp table k hk
  unfold row at ht
  intro hm
  have hl : partialSum (k+k) ((k+k)/2+1) = OeisA2426.a (k+k) :=
    partial_eq _ _ le_rfl
  exact of_decide_eq_true ht (by rw [hl]; exact hm)

end TrinomialCheck

theorem OMA.solution : OMA.R_OeisA2426_conjecture_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hn hb _ he _ _
  exact TrinomialCheck.even_case hn hb he
