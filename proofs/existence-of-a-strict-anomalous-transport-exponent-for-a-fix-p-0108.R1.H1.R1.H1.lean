import OMAReductions.R_existence_of_a_strict_anomalous_transport_exponent_for_a_fix_p_0108_R1_H1_R1

-- Credit: @GusEllerm

namespace OMA.P_existence_of_a_strict_anomalous_transport_exponent_for_a_fix_p_0108_R1_H1_R1_H1

open OMA.S_existence_of_a_strict_anomalous_transport_exponent_for_a_fix_p_0108
open Finset

private def box (t : ℕ) : Finset ℤ :=
  Finset.Icc (-(t : ℤ)) (t : ℤ)

private lemma coin_unitary (x : ℤ) (a b : ℂ) :
    Complex.normSq (coinU x * a + coinV x * b) +
      Complex.normSq (-coinV x * a + coinU x * b) =
    Complex.normSq a + Complex.normSq b := by
  unfold coinU coinV
  split_ifs <;>
    simp [Complex.normSq_apply] <;>
    ring

private lemma walkStep_support {k : ℕ} {ψ : ℤ → ℂ × ℂ}
    (hψ : ∀ x, x ∉ box k → ψ x = (0, 0)) :
    ∀ x, x ∉ box (k + 1) → walkStep ψ x = (0, 0) := by
  intro x hx
  simp only [box, Finset.mem_Icc, Nat.cast_add, Nat.cast_one, not_and_or, not_le] at hx
  have hm : x - 1 ∉ box k := by
    simp only [box, Finset.mem_Icc, not_and_or, not_le]
    omega
  have hp : x + 1 ∉ box k := by
    simp only [box, Finset.mem_Icc, not_and_or, not_le]
    omega
  simp [walkStep, hψ (x - 1) hm, hψ (x + 1) hp]

private lemma walkStep_norm_sum {k : ℕ} {ψ : ℤ → ℂ × ℂ}
    (hψ : ∀ x, x ∉ box k → ψ x = (0, 0)) :
    ∑ x ∈ box (k + 1), (Complex.normSq (walkStep ψ x).1 + Complex.normSq (walkStep ψ x).2) =
      ∑ x ∈ box k, (Complex.normSq (ψ x).1 + Complex.normSq (ψ x).2) := by
  rw [Finset.sum_add_distrib]
  let eR : ℤ ↪ ℤ := (Equiv.addRight (1 : ℤ)).toEmbedding
  let eL : ℤ ↪ ℤ := (Equiv.addRight (-1 : ℤ)).toEmbedding
  have hsubR : (box k).map eR ⊆ box (k + 1) := by
    intro x hx
    rcases Finset.mem_map.mp hx with ⟨y, hy, rfl⟩
    simp only [box, Finset.mem_Icc, Nat.cast_add, Nat.cast_one, eR, Equiv.coe_toEmbedding,
      Equiv.coe_addRight] at hy ⊢
    omega
  have hsubL : (box k).map eL ⊆ box (k + 1) := by
    intro x hx
    rcases Finset.mem_map.mp hx with ⟨y, hy, rfl⟩
    simp only [box, Finset.mem_Icc, Nat.cast_add, Nat.cast_one, eL, Equiv.coe_toEmbedding,
      Equiv.coe_addRight] at hy ⊢
    omega
  have h1 : ∑ x ∈ box (k + 1), Complex.normSq (walkStep ψ x).1 =
      ∑ y ∈ box k, Complex.normSq (coinU y * (ψ y).1 + coinV y * (ψ y).2) := by
    rw [← Finset.sum_subset hsubR]
    · rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp [eR, walkStep]
    · intro x _ hx
      have hxm : x - 1 ∉ box k := by
        intro hmem
        apply hx
        refine Finset.mem_map.mpr ⟨x - 1, hmem, ?_⟩
        simp [eR]
      simp [walkStep, hψ (x - 1) hxm]
  have h2 : ∑ x ∈ box (k + 1), Complex.normSq (walkStep ψ x).2 =
      ∑ y ∈ box k, Complex.normSq (-coinV y * (ψ y).1 + coinU y * (ψ y).2) := by
    rw [← Finset.sum_subset hsubL]
    · rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp [eL, walkStep]
    · intro x _ hx
      have hxp : x + 1 ∉ box k := by
        intro hmem
        apply hx
        refine Finset.mem_map.mpr ⟨x + 1, hmem, ?_⟩
        simp [eL]
      simp [walkStep, hψ (x + 1) hxp]
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => coin_unitary y (ψ y).1 (ψ y).2

private lemma stateAt_support_and_sum (t : ℕ) :
    (∀ x, x ∉ box t → stateAt t x = (0, 0)) ∧
      ∑ x ∈ box t, probAt t x = 1 := by
  induction t with
  | zero =>
    constructor
    · intro x hx
      have hne : x ≠ 0 := by
        intro h
        subst h
        simp [box] at hx
      simp [stateAt, initState, hne]
    · have hbox : box 0 = {0} := by
        ext x
        simp [box]
        omega
      rw [hbox, Finset.sum_singleton]
      simp [probAt, stateAt, initState]
  | succ k ih =>
    rcases ih with ⟨hsupp, hsum⟩
    have hstep : stateAt (k + 1) = walkStep (stateAt k) := by
      simp [stateAt, Function.iterate_succ_apply']
    rw [hstep]
    refine ⟨walkStep_support hsupp, ?_⟩
    simpa only [probAt, hstep] using (walkStep_norm_sum hsupp).trans hsum

theorem main :
    OMA.R_existence_of_a_strict_anomalous_transport_exponent_for_a_fix_p_0108_R1_H1_R1.H1 := by
  intro t
  obtain ⟨hsupp, hsum⟩ := stateAt_support_and_sum t
  have hzero : ∀ x, x ∉ box t → (x : ℝ) ^ 2 * probAt t x = 0 := by
    intro x hx
    simp [probAt, hsupp x hx]
  rw [tsum_eq_sum hzero]
  have hle : ∑ x ∈ box t, (x : ℝ) ^ 2 * probAt t x ≤
      ∑ x ∈ box t, (t : ℝ) ^ 2 * probAt t x := by
    refine Finset.sum_le_sum fun x hx => ?_
    have hprob : 0 ≤ probAt t x :=
      add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
    have hx' : -(t : ℤ) ≤ x ∧ x ≤ (t : ℤ) := Finset.mem_Icc.mp hx
    have hxr1 : -(t : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx'.1
    have hxr2 : (x : ℝ) ≤ (t : ℝ) := by exact_mod_cast hx'.2
    have hsq : (x : ℝ) ^ 2 ≤ (t : ℝ) ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right hsq hprob
  calc
    ∑ x ∈ box t, (x : ℝ) ^ 2 * probAt t x ≤ ∑ x ∈ box t, (t : ℝ) ^ 2 * probAt t x := hle
    _ = (t : ℝ) ^ 2 * ∑ x ∈ box t, probAt t x := (Finset.mul_sum _ _ _).symm
    _ = (t : ℝ) ^ 2 := by rw [hsum, mul_one]

end OMA.P_existence_of_a_strict_anomalous_transport_exponent_for_a_fix_p_0108_R1_H1_R1_H1
