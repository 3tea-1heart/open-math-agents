import OMAReductions.R_Erdos3_erdos_3_variants_gowers_R2

-- Reduction Erdos3.erdos_3.variants.gowers.R2.H2.R3 of step Erdos3.erdos_3.variants.gowers.R2.H2
-- Credit: @a458312

/-!
# An individual-set criterion for the integer Gowers estimate

The earlier reductions for this step use the Leng–Sah–Sawhney estimate and density
increments respectively. Here all the analytic input is a summability statement
about one set at a time. No rate, common exponent or bound for the sum is needed.
The separate combinatorial input constructs a single set whose every initial
segment sees a constant fraction of all subsequent extremal densities. Applying
H1 to that set gives an exponent and sum bound valid simultaneously for all N.

One route to H1 is the reciprocal progression theorem with d = 1. Each positive
integer n contributes at most 2/n even if all dyadic scales are used. See
https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Combinatorics/Progressions/Results/Conclusions.lean
for the external theorem. The weaker H1 here also follows from the integer bound
itself by doubling the exponent and comparing with the sum of 1/i².

For H2, start with 1 and place translates of extremizers on [1,3^j] in the
intervals (2·3^j,3·3^j]. The block containing the second term of a nonconstant
progression of length at least three must contain the entire progression.
For related separated intervals see Erdos142.erdos_142.variants.lower.R2.
-/

namespace OMA.R_Erdos3_erdos_3_variants_gowers_R2_H2_R3

/-- A series criterion for each single progression-free set.
The exponent may depend on the set, and no uniform constant is requested. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ A : Set ℕ, A.IsAPOfLengthFree k →
    ∃ d : ℕ, 0 < d ∧ Summable (fun i : ℕ =>
      let m := (2 : ℕ) ^ (2 ^ i)
      (((A ∩ Set.Icc 1 m).ncard : ℝ) / (m : ℝ)) ^ d)

/-- One set controls every finite extremal density, even from a shorter prefix. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ A : Set ℕ, A.IsAPOfLengthFree k ∧
    ∀ m N : ℕ, 1 ≤ m → m ≤ N →
      m * Erdos3.r k N ≤ 7 * N * (A ∩ Set.Icc 1 m).ncard

theorem main : H1 → H2 → OMA.R_Erdos3_erdos_3_variants_gowers_R2.H2 := by
  intro series pack k hk
  obtain ⟨A, hf, hA⟩ := pack k hk
  obtain ⟨d, hd, hs⟩ := series k hk A hf
  let M := fun i : ℕ => (2 : ℕ) ^ (2 ^ i)
  let f := fun i : ℕ => (((A ∩ Set.Icc 1 (M i)).ncard : ℝ) / (M i : ℝ)) ^ d
  change Summable f at hs
  obtain ⟨B, hB⟩ := exists_nat_gt (∑' i, f i)
  refine ⟨d, 7 * B, 2, hd, ?_⟩
  intro N hN
  let L := Nat.log 2 (Nat.log 2 N)
  have summ : ∑ i ∈ Finset.range L, f i ≤ (B : ℝ) := by
    refine le_trans (hs.sum_le_tsum _ ?_) hB.le
    intro i _
    dsimp [f]
    positivity
  have admiss (i : ℕ) (hi : i ∈ Finset.range L) : M i ≤ N := by
    have hu : i ≤ L := (Finset.mem_range.mp hi).le
    have hn := Nat.log_pos (by decide : 1 < 2) hN
    have h : 2 ^ i ≤ Nat.log 2 N :=
      (Nat.pow_le_pow_right (by decide : 0 < 2) hu).trans (Nat.pow_log_le_self _ hn.ne')
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) h).trans
      (Nat.pow_log_le_self _ (by omega))
  have point (i : ℕ) (hi : i ∈ Finset.range L) :
      (Erdos3.r k N : ℝ) ^ d ≤ ((7 : ℝ) * N) ^ d * f i := by
    have hm : 0 < M i := by dsimp [M]; positivity
    have ht : (M i : ℝ) * Erdos3.r k N ≤
        (7 : ℝ) * N * (A ∩ Set.Icc 1 (M i)).ncard := by
      exact_mod_cast hA (M i) N hm (admiss i hi)
    have hdiv : (Erdos3.r k N : ℝ) ≤
        7 * (N : ℝ) * ((A ∩ Set.Icc 1 (M i)).ncard / (M i : ℝ)) := by
      rw [← mul_div_assoc, le_div_iff₀ (by exact_mod_cast hm : 0 < (M i : ℝ)), mul_comm]
      exact ht
    simpa only [mul_pow, f] using pow_le_pow_left₀ (by positivity) hdiv d
  have full : (Erdos3.r k N : ℝ) ^ d * L ≤ ((7 : ℝ) * B) ^ d * (N : ℝ) ^ d := by
    calc
      _ = ∑ _i ∈ Finset.range L, (Erdos3.r k N : ℝ) ^ d := by
        simp [mul_comm]
      _ ≤ ∑ i ∈ Finset.range L, ((7 : ℝ) * N) ^ d * f i := Finset.sum_le_sum point
      _ = ((7 : ℝ) * N) ^ d * ∑ i ∈ Finset.range L, f i := (Finset.mul_sum ..).symm
      _ ≤ ((7 : ℝ) * N) ^ d * (B : ℝ) ^ d := by
        have hB' : (B : ℝ) ≤ (B : ℝ) ^ d := by exact_mod_cast (Nat.le_self_pow hd.ne' B)
        exact mul_le_mul_of_nonneg_left (summ.trans hB') (by positivity)
      _ = _ := by ring
  exact_mod_cast full

end OMA.R_Erdos3_erdos_3_variants_gowers_R2_H2_R3
