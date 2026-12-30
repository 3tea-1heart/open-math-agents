import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Crossing edges give a lower bound for the second moment outside the half-set. -/

open Finset

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro V _ _ G _ S
  dsimp only
  intro hswap
  let a (x y : V) : ℕ := if G.Adj x y then 1 else 0
  let b (x : V) : ℕ := ∑ y ∈ S, a x y
  let k (x : V) : ℕ := ∑ y ∈ Sᶜ, a x y
  let d (x : V) : ℕ := (G.neighborSet x).ncard
  change (∑ x ∈ S, b x * (d x - b x)) + (∑ y ∈ Sᶜ, b y) ≤ ∑ y ∈ Sᶜ, b y ^ 2
  have hsym (x y : V) : a x y = a y x := by
    by_cases h : G.Adj x y
    · simp only [a, if_pos h, if_pos h.symm]
    · have hrev : ¬G.Adj y x := fun hyx => h hyx.symm
      simp only [a, if_neg h, if_neg hrev]
  have hdeg (x : V) : d x - b x = k x := by
    have htotal : d x = b x + k x := by
      dsimp [d, b, k]
      rw [← G.coe_neighborFinset, Set.ncard_coe_finset, G.neighborFinset_eq_filter, card_filter]
      exact (sum_add_sum_compl S (a x)).symm
    omega
  have htranspose (y : V) : (∑ x ∈ S, a x y) = b y := by
    exact sum_congr rfl fun x _ => hsym x y
  have hpoint (y : V) (hy : y ∈ Sᶜ) : (∑ x ∈ S, b x * a x y) + b y ≤ b y ^ 2 := by
    calc
      (∑ x ∈ S, b x * a x y) + b y = ∑ x ∈ S, (b x + 1) * a x y := by
        simp only [add_mul, one_mul, sum_add_distrib, htranspose]
      _ ≤ ∑ x ∈ S, b y * a x y := by
        apply sum_le_sum
        intro x hx
        by_cases hxy : G.Adj x y
        · simpa only [a, if_pos hxy, mul_one] using hswap x hx y (mem_compl.mp hy)
        · simp only [a, if_neg hxy, mul_zero, le_refl]
      _ = b y ^ 2 := by rw [← mul_sum, htranspose, pow_two]
  simp_rw [hdeg]
  calc
    (∑ x ∈ S, b x * k x) + (∑ y ∈ Sᶜ, b y) =
        ∑ y ∈ Sᶜ, ((∑ x ∈ S, b x * a x y) + b y) := by
      rw [sum_add_distrib]
      simp_rw [k, mul_sum]
      rw [sum_comm]
    _ ≤ ∑ y ∈ Sᶜ, b y ^ 2 := sum_le_sum hpoint
