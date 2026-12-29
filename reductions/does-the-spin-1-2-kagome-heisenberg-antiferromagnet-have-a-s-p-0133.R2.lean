import OMAStatements.S_does_the_spin_1_2_kagome_heisenberg_antiferromagnet_have_a_s_p_0133
import Mathlib

namespace OMA.R_does_the_spin_1_2_kagome_heisenberg_antiferromagnet_have_a_s_p_0133_R2
open OMA.S_does_the_spin_1_2_kagome_heisenberg_antiferromagnet_have_a_s_p_0133

-- Each distinct energy contributes once, without multiplicity.
-- The entropy error in log scale is at most 12 k² at inverse temperature k³.
private theorem upper (A : Finset ℝ) (β u a : ℝ) (hβ : 0 ≤ β)
    (hcard : (A.card : ℝ) ≤ Real.exp u) (hmin : ∀ x ∈ A, a ≤ x) :
    (∑ x ∈ A, Real.exp (-β * x)) ≤ Real.exp (u - β * a) := by
  calc
    _ ≤ ∑ _x ∈ A, Real.exp (-β * a) :=
      Finset.sum_le_sum fun x hx => Real.exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left (hmin x hx) (neg_nonpos.mpr hβ))
    _ = (A.card : ℝ) * Real.exp (-β * a) := by simp [nsmul_eq_mul]
    _ ≤ Real.exp u * Real.exp (-β * a) :=
      mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le
    _ = Real.exp (u - β * a) := by rw [← Real.exp_add, neg_mul, sub_eq_add_neg]

def H1 : Prop :=
  let levels := fun (k S : ℕ) (A : Finset ℝ) =>
    ∀ x : ℝ, x ∈ A ↔ ∃ ψ : SpinConfig (2 * k) → ℂ,
      normSqVec ψ = 1 ∧ InTotalSpinSector (2 * k) S ψ ∧
      (kagomeHamiltonian (2 * k)).mulVec ψ = (x : ℂ) • ψ
  ∀ k : ℕ, 1 ≤ k → ∀ S : ℕ, S ≤ 1 → ∃ A : Finset ℝ,
    levels k S A ∧ (A.card : ℝ) ≤ Real.exp (12 * (k : ℝ)^2) ∧
    sectorGroundEnergy (2 * k) S ∈ A ∧ ∀ x ∈ A, sectorGroundEnergy (2 * k) S ≤ x

def H2 : Prop :=
  let levels := fun (k S : ℕ) (A : Finset ℝ) =>
    ∀ x : ℝ, x ∈ A ↔ ∃ ψ : SpinConfig (2 * k) → ℂ,
      normSqVec ψ = 1 ∧ InTotalSpinSector (2 * k) S ψ ∧
      (kagomeHamiltonian (2 * k)).mulVec ψ = (x : ℂ) • ψ
  ∃ d : ℝ, 0 < d ∧ ∃ N : ℕ, ∀ k : ℕ, 1 ≤ k → N ≤ k →
    ∀ A B : Finset ℝ, levels k 0 A → levels k 1 B →
      (∑ x ∈ B, Real.exp (-(k : ℝ)^3 * x)) ≤
        Real.exp (-d * (k : ℝ)^3) * (∑ x ∈ A, Real.exp (-(k : ℝ)^3 * x))

theorem main : H1 → H2 → type_of% @OMA.S_does_the_spin_1_2_kagome_heisenberg_antiferromagnet_have_a_s_p_0133.main := by
  intro h1 h2
  obtain ⟨d, hd, N, h⟩ := h2
  obtain ⟨M,hM⟩ := exists_nat_gt (24 / d)
  refine ⟨d / 2, by positivity, max M N, ?_⟩
  intro k hk hl
  obtain ⟨a,b⟩ := max_le_iff.mp hl
  obtain ⟨A,hA,card,_,low⟩ := h1 k hk 0 (by decide)
  obtain ⟨B,hB,_,mem,_⟩ := h1 k hk 1 le_rfl
  have big : 24 < (k : ℝ) * d :=
    (div_lt_iff₀ hd).mp (hM.trans_le (by exact_mod_cast a))
  have pos : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k from hk)
  have err := mul_le_mul_of_nonneg_left big.le (sq_nonneg (k : ℝ))
  have bound : Real.exp (-(k : ℝ)^3 * sectorGroundEnergy (2 * k) 1) ≤
      Real.exp (-d * (k : ℝ)^3 + (12 * (k : ℝ)^2 -
        (k : ℝ)^3 * sectorGroundEnergy (2 * k) 0)) := by
    rw [Real.exp_add]
    refine le_trans ?_ ((h k hk b A B hA hB).trans
      (mul_le_mul_of_nonneg_left (upper A ((k : ℝ)^3) _ _ (by positivity) card low) (Real.exp_pos _).le))
    exact Finset.single_le_sum (f := fun x => Real.exp (-(k : ℝ)^3 * x))
      (fun x _ => (Real.exp_pos _).le) mem
  have estimate := Real.exp_le_exp.mp bound
  unfold spinGap
  apply le_of_mul_le_mul_left _ (pow_pos pos 3)
  linarith only [estimate, err]

end OMA.R_does_the_spin_1_2_kagome_heisenberg_antiferromagnet_have_a_s_p_0133_R2
