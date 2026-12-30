import OMAReductions.R_Erdos244_erdos_244_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_Erdos244_erdos_244_R1_H2_R1_H2_R1

open Finset Real
open scoped Classical

def H1 : Prop :=
  let pairWeight (a b : ℕ) : ℝ :=
    if a ≠ b ∧ Even (max a b - min a b) then
      ∏ p ∈ (max a b - min a b).primeFactors with 2 < p, (1 + 1 / (p : ℝ))
    else 0
  let shiftWeight (N a b : ℕ) : ℝ :=
    if a = b then log N
    else if Even (max a b - min a b) then pairWeight a b else 1
  let primeLayer (N a : ℕ) : Finset ℕ :=
    ((range (N / 2)).filter Nat.Prime).image (fun p => p + a)
  ∃ A : ℝ, 0 < A ∧ ∃ M : ℕ, 2 ≤ M ∧ ∀ N : ℕ, M ≤ N → ∀ a b : ℕ,
    ((primeLayer N a ∩ primeLayer N b).card : ℝ) ≤
      A * ((N : ℝ) / log N ^ 2) * shiftWeight N a b

-- This estimate uses only divisors of nonzero even differences of floors.
-- The prime-pair counts, the logarithmic truncation and equal floors are
-- handled by H1 and H3.
def H2 : Prop :=
  let pairWeight (a b : ℕ) : ℝ :=
    if a ≠ b ∧ Even (max a b - min a b) then
      ∏ p ∈ (max a b - min a b).primeFactors with 2 < p, (1 + 1 / (p : ℝ))
    else 0
  ∀ C : ℝ, 1 < C → ∃ D : ℝ, 0 < D ∧ ∀ K : ℕ,
    (∑ i ∈ range K, ∑ j ∈ range K, pairWeight ⌊C ^ i⌋₊ ⌊C ^ j⌋₊) ≤ D * (K : ℝ) ^ 2

def H3 : Prop :=
  let collision (a b : ℕ) : ℝ := if a = b then 1 else 0
  ∀ C : ℝ, 1 < C → ∃ E : ℝ, 0 < E ∧ ∃ M : ℕ, 2 ≤ M ∧ ∀ N : ℕ, M ≤ N →
    let I := (range N).filter (fun k => ⌊C ^ k⌋₊ ≤ N / 2)
    ∃ K : ℕ, I ⊆ range K ∧ (K : ℝ) ≤ E * log N ∧
      (∑ i ∈ I, ∑ j ∈ I, collision ⌊C ^ i⌋₊ ⌊C ^ j⌋₊) ≤ E * log N

theorem main : H1 → H2 → H3 → OMA.R_Erdos244_erdos_244_R1_H2_R1.H2 := by
  intro hs hw hd C hC
  let pairWeight (a b : ℕ) : ℝ :=
    if a ≠ b ∧ Even (max a b - min a b) then
      ∏ p ∈ (max a b - min a b).primeFactors with 2 < p, (1 + 1 / (p : ℝ))
    else 0
  let shiftWeight (N a b : ℕ) : ℝ :=
    if a = b then log N
    else if Even (max a b - min a b) then pairWeight a b else 1
  let collision (a b : ℕ) : ℝ := if a = b then 1 else 0
  let primeLayer (N a : ℕ) : Finset ℕ :=
    ((range (N / 2)).filter Nat.Prime).image (fun p => p + a)
  have pairWeight_nonneg (a b : ℕ) : 0 ≤ pairWeight a b := by
    dsimp [pairWeight]
    split
    · exact prod_nonneg fun _ _ => by positivity
    · exact le_rfl
  have shiftWeight_le (N a b : ℕ) :
      shiftWeight N a b ≤ log N * collision a b + pairWeight a b + 1 := by
    dsimp [shiftWeight, collision]
    split_ifs with he hv
    · simp [he, pairWeight]
    · simp
    · simp only [mul_zero, zero_add]
      have := pairWeight_nonneg a b
      linarith
  obtain ⟨A, hA, M, hM, hs⟩ := hs
  obtain ⟨D, hD, hw⟩ := hw C hC
  obtain ⟨E, hE, L, _, hd⟩ := hd C hC
  let F := E + (D + 1) * E ^ 2
  obtain ⟨B, hB⟩ := exists_nat_gt (A * F)
  refine ⟨B, max M L, ?_⟩
  intro N hN
  have hNM : M ≤ N := le_trans (le_max_left _ _) hN
  have hNL : L ≤ N := le_trans (le_max_right _ _) hN
  have hlog : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  let I := (range N).filter (fun k => ⌊C ^ k⌋₊ ≤ N / 2)
  obtain ⟨K, hIK, hK, hdiag⟩ := hd N hNL
  have hcount : (I.card : ℝ) ≤ K := by
    exact_mod_cast (show I.card ≤ K from (card_le_card hIK).trans_eq (card_range _))
  have hsquare : (K : ℝ) ^ 2 ≤ E ^ 2 * log N ^ 2 := by
    rw [← mul_pow]
    gcongr
  have hoff : (∑ i ∈ I, ∑ j ∈ I, pairWeight ⌊C ^ i⌋₊ ⌊C ^ j⌋₊) ≤
      D * (K : ℝ) ^ 2 := by
    refine le_trans ?_ (hw K)
    calc
      _ ≤ ∑ i ∈ I, ∑ j ∈ range K, pairWeight ⌊C ^ i⌋₊ ⌊C ^ j⌋₊ :=
        sum_le_sum fun _ _ => sum_le_sum_of_subset_of_nonneg hIK
          fun _ _ _ => pairWeight_nonneg _ _
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hIK fun _ _ _ =>
        sum_nonneg fun _ _ => pairWeight_nonneg _ _
  have hcardSquare : (I.card : ℝ) ^ 2 ≤ (K : ℝ) ^ 2 := by gcongr
  have hweighted : (∑ i ∈ I, ∑ j ∈ I, shiftWeight N ⌊C ^ i⌋₊ ⌊C ^ j⌋₊) ≤
      F * log N ^ 2 := by
    calc
      _ ≤ ∑ i ∈ I, ∑ j ∈ I, (log N * collision ⌊C ^ i⌋₊ ⌊C ^ j⌋₊ +
            pairWeight ⌊C ^ i⌋₊ ⌊C ^ j⌋₊ + 1) :=
        sum_le_sum fun _ _ => sum_le_sum fun _ _ => shiftWeight_le _ _ _
      _ = log N * (∑ i ∈ I, ∑ j ∈ I, collision ⌊C ^ i⌋₊ ⌊C ^ j⌋₊) +
          (∑ i ∈ I, ∑ j ∈ I, pairWeight ⌊C ^ i⌋₊ ⌊C ^ j⌋₊) + (I.card : ℝ) ^ 2 := by
        simp [sum_add_distrib, mul_sum, sq]
      _ ≤ log N * (E * log N) + D * (K : ℝ) ^ 2 + (K : ℝ) ^ 2 := by
        gcongr
      _ ≤ log N * (E * log N) + D * (E ^ 2 * log N ^ 2) + E ^ 2 * log N ^ 2 := by
        gcongr
      _ = _ := by dsimp [F]; ring
  change (∑ i ∈ I, ∑ j ∈ I, (primeLayer N ⌊C ^ i⌋₊ ∩ primeLayer N ⌊C ^ j⌋₊).card) ≤ B * N
  suffices (∑ i ∈ I, ∑ j ∈ I,
      ((primeLayer N ⌊C ^ i⌋₊ ∩ primeLayer N ⌊C ^ j⌋₊).card : ℝ)) ≤ B * (N : ℝ) by
    exact_mod_cast this
  calc
    _ ≤ ∑ i ∈ I, ∑ j ∈ I, A * ((N : ℝ) / log N ^ 2) *
        shiftWeight N ⌊C ^ i⌋₊ ⌊C ^ j⌋₊ :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => hs N hNM _ _
    _ = (A * ((N : ℝ) / log N ^ 2)) *
        (∑ i ∈ I, ∑ j ∈ I, shiftWeight N ⌊C ^ i⌋₊ ⌊C ^ j⌋₊) := by
      simp only [mul_sum]
    _ ≤ (A * ((N : ℝ) / log N ^ 2)) * (F * log N ^ 2) :=
      mul_le_mul_of_nonneg_left hweighted (by positivity)
    _ = A * F * N := by field_simp
    _ ≤ B * (N : ℝ) := mul_le_mul_of_nonneg_right hB.le (by positivity)

end OMA.R_Erdos244_erdos_244_R1_H2_R1_H2_R1
