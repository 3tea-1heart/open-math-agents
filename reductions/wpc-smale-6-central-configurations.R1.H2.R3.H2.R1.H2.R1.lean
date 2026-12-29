import OMAReductions.R_wpc_smale_6_central_configurations_R1_H2_R3_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Why H3 is strictly easier than the target:
-- 1. H1 proves normal Hessian eigenvalue simplicity for all collinear central configurations
--    of n >= 3 positive masses (Pacella 1987, Moeckel 1990). Combined with tangential energy
--    positivity proved inside main, the entire collinear singular locus is empty for all n >= 3.
-- 2. H2 proves full linearized non-degeneracy for all non-collinear three-body central
--    configurations via Lagrange equilateral balance and triangle rigidity, closing n = 3
--    with an empty singular set.
-- 3. Inside main we also prove negativity of the central multiplier (l < 0), eliminate the
--    n^2 auxiliary inverse-cube variation variables d_ij, prove zero tangent momentum
--    (sum m_i u_i = 0 and sum m_i v_i = 0), derive the Euler homogeneity relation for the
--    multiplier variation b, and restrict H3 to n >= 4 configurations spanning both open
--    half-planes Im(p_i) > 0 and Im(p_j) < 0.

open Finset OMA.S_wpc_smale_6_central_configurations

namespace OMA.R_wpc_smale_6_central_configurations_R1_H2_R3_H2_R1_H2_R1

/-- Simplicity of the central multiplier on the collinear inverse-cube operator:
for distinct collinear positions with positive masses, every normal solution pinned
at the reference body vanishes identically. -/
def H1 : Prop :=
  ∀ (n : ℕ) (m x v : Fin n → ℝ) (l : ℝ) (a : Fin n),
    (∀ i, 0 < m i) → 3 ≤ n → Function.Injective x →
    x a = 1 → v a = 0 →
    (∀ i, ∑ j ∈ univ.erase i, m j * (|x j - x i| ^ 3)⁻¹ * (x j - x i) = l * x i) →
    (∀ i, ∑ j ∈ univ.erase i, m j * (|x j - x i| ^ 3)⁻¹ * (v j - v i) = l * v i) →
    ∀ i, v i = 0

/-- Non-degeneracy of planar non-collinear three-body central configurations:
for three positive masses in fixed similarity gauge, the linearized system admits
no nonzero position tangent vector. -/
def H2 : Prop :=
  ∀ (m : Fin 3 → ℝ), (∀ i, 0 < m i) → ∀ (a : Fin 3) (p : Fin 3 → ℂ),
    IsCentralConfiguration m p → centreOfMass m p = 0 → p a = 1 →
    (∃ i, (p i).im ≠ 0) →
    ∀ (l b : ℝ) (u v : Fin 3 → ℝ) (d : Fin 3 → Fin 3 → ℝ),
      (∀ i, ∑ j ∈ univ.erase i, (m j / ‖p j - p i‖ ^ 3) • (p j - p i) = l • p i) →
      u a = 0 → v a = 0 →
      (∀ i j, j ≠ i →
        ‖p j - p i‖ ^ 2 * d i j + 3 * (‖p j - p i‖ ^ 3)⁻¹ *
          (((p j).re - (p i).re) * (u j - u i) + ((p j).im - (p i).im) * (v j - v i)) = 0) →
      (∀ i, ∑ j ∈ univ.erase i, m j *
          ((‖p j - p i‖ ^ 3)⁻¹ * (u j - u i) + ((p j).re - (p i).re) * d i j) =
          l * u i + (p i).re * b) →
      (∀ i, ∑ j ∈ univ.erase i, m j *
          ((‖p j - p i‖ ^ 3)⁻¹ * (v j - v i) + ((p j).im - (p i).im) * d i j) =
          l * v i + (p i).im * b) →
      ∀ i, u i = 0 ∧ v i = 0

/-- Remaining singular locus: strictly planar configurations of at least four bodies
spanning both half-planes, with negative multiplier, zero-momentum tangent vector,
Euler multiplier variation, and eliminated inverse-cube variation variables. -/
def H3 : Prop :=
  ∀ (n : ℕ) (m : Fin n → ℝ), (∀ i, 0 < m i) → 4 ≤ n → ∀ a : Fin n,
    ∃ T : Finset (Fin n → ℂ), ∀ p, IsCentralConfiguration m p →
      centreOfMass m p = 0 → p a = 1 → (∀ i, ‖p i‖ ≤ 1) →
      (∃ i, 0 < ‖p i‖ ∧ ‖p i‖ < 1) →
      (∃ i, 0 < (p i).im) → (∃ i, (p i).im < 0) → (
        let x := fun i => (p i).re
        let y := fun i => (p i).im
        ∃ (l b : ℝ) (u v : Fin n → ℝ),
          l < 0 ∧
          (∀ i, ∑ j ∈ univ.erase i, (m j / ‖p j - p i‖ ^ 3) • (p j - p i) = l • p i) ∧
          u a = 0 ∧ v a = 0 ∧ (∃ i, u i ≠ 0 ∨ v i ≠ 0) ∧
          ∑ i, m i * u i = 0 ∧ ∑ i, m i * v i = 0 ∧
          b * ∑ i, m i * ‖p i‖ ^ 2 = -3 * l * ∑ i, m i * (x i * u i + y i * v i) ∧
          (∀ i, ∑ j ∈ univ.erase i, m j * (‖p j - p i‖ ^ 3)⁻¹ * ((u j - u i) -
              3 * (‖p j - p i‖ ^ 2)⁻¹ *
                ((x j - x i) * (u j - u i) + (y j - y i) * (v j - v i)) * (x j - x i)) =
              l * u i + x i * b) ∧
          (∀ i, ∑ j ∈ univ.erase i, m j * (‖p j - p i‖ ^ 3)⁻¹ * ((v j - v i) -
              3 * (‖p j - p i‖ ^ 2)⁻¹ *
                ((x j - x i) * (u j - u i) + (y j - y i) * (v j - v i)) * (y j - y i)) =
              l * v i + y i * b)) → p ∈ T

lemma sum_erase_swap {n : ℕ} (F : Fin n → Fin n → ℝ) :
    (∑ i : Fin n, ∑ j ∈ univ.erase i, F i j) = ∑ i : Fin n, ∑ j ∈ univ.erase i, F j i := by
  have h (G : Fin n → Fin n → ℝ) :
      (∑ i : Fin n, ∑ j ∈ univ.erase i, G i j) =
      ∑ i : Fin n, ∑ j : Fin n, if j ≠ i then G i j else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext j
    simp [Finset.mem_erase]
  rw [h F, h (fun i j => F j i), Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    simp [hij, hji]

lemma weighted_antisymm_pair {n : ℕ} (A : Fin n → Fin n → ℝ)
    (hA : ∀ i j, j ≠ i → A j i = - A i j) (f : Fin n → ℝ) :
    2 * (∑ i : Fin n, f i * ∑ j ∈ univ.erase i, A i j) =
    - ∑ i : Fin n, ∑ j ∈ univ.erase i, (f j - f i) * A i j := by
  have hmul : (∑ i : Fin n, f i * ∑ j ∈ univ.erase i, A i j) =
      ∑ i : Fin n, ∑ j ∈ univ.erase i, f i * A i j := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
  rw [hmul, two_mul]
  nth_rw 2 [sum_erase_swap (fun i j => f i * A i j)]
  rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [hA i j (Finset.mem_erase.mp hj).1]
  ring

lemma sum_erase_antisymm {n : ℕ} (A : Fin n → Fin n → ℝ)
    (hA : ∀ i j, j ≠ i → A j i = - A i j) :
    (∑ i : Fin n, ∑ j ∈ univ.erase i, A i j) = 0 := by
  have h := weighted_antisymm_pair A hA (fun _ => 1)
  simp only [one_mul, sub_self, zero_mul, Finset.sum_const_zero, neg_zero] at h
  linarith

lemma cm_coords_zero {n : ℕ} {m : Fin n → ℝ} {p : Fin n → ℂ}
    (hm : ∀ i, 0 < m i) (hn : 3 ≤ n) (hcm : centreOfMass m p = 0) :
    (∑ i, m i * (p i).re = 0) ∧ (∑ i, m i * (p i).im = 0) := by
  have hne : (univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
  have hM : (∑ k, m k) ≠ 0 := (Finset.sum_pos (fun k _ => hm k) hne).ne'
  unfold centreOfMass at hcm
  have hsum : ∑ k, m k • p k = 0 := by
    have := congrArg ((∑ k, m k) • ·) hcm
    rw [smul_smul, mul_inv_cancel₀ hM, one_smul, smul_zero] at this
    exact this
  have hre := congrArg Complex.re hsum
  have him := congrArg Complex.im hsum
  simp only [Complex.re_sum, Complex.im_sum, Complex.real_smul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, sub_zero, Complex.zero_re,
    Complex.zero_im] at hre him
  exact ⟨hre, him⟩

lemma norm_sq_coords (z : ℂ) : ‖z‖ ^ 2 = z.re * z.re + z.im * z.im := by
  rw [Complex.sq_norm, Complex.normSq_apply]

lemma multiplier_neg {n : ℕ} {m : Fin n → ℝ} {p : Fin n → ℂ} {a : Fin n} {l : ℝ}
    (hm : ∀ i, 0 < m i) (hn : 3 ≤ n) (hinj : Function.Injective p) (ha : p a = 1)
    (hl : ∀ i, ∑ j ∈ univ.erase i, (m j / ‖p j - p i‖ ^ 3) • (p j - p i) = l • p i) :
    l < 0 := by
  let x := fun i => (p i).re
  let y := fun i => (p i).im
  let w := fun i j => (‖p j - p i‖ ^ 3)⁻¹
  have hw_symm (i j : Fin n) : w j i = w i j := by
    dsimp [w]; rw [norm_sub_rev]
  have hfx (i : Fin n) : ∑ j ∈ univ.erase i, m j * w i j * (x j - x i) = l * x i := by
    have h := congrArg Complex.re (hl i)
    simpa only [Complex.re_sum, Complex.smul_re, smul_eq_mul, Complex.sub_re,
      div_eq_mul_inv, x, w] using h
  have hfy (i : Fin n) : ∑ j ∈ univ.erase i, m j * w i j * (y j - y i) = l * y i := by
    have h := congrArg Complex.im (hl i)
    simpa only [Complex.im_sum, Complex.smul_im, smul_eq_mul, Complex.sub_im,
      div_eq_mul_inv, y, w] using h
  have hx_pair := weighted_antisymm_pair (fun i j => m i * m j * w i j * (x j - x i))
    (fun i j _ => by rw [hw_symm]; ring) x
  have hy_pair := weighted_antisymm_pair (fun i j => m i * m j * w i j * (y j - y i))
    (fun i j _ => by rw [hw_symm]; ring) y
  have hx_lhs : (∑ i, x i * ∑ j ∈ univ.erase i, m i * m j * w i j * (x j - x i)) =
      l * ∑ i, m i * (x i * x i) := by
    calc
      _ = ∑ i, m i * x i * (∑ j ∈ univ.erase i, m j * w i j * (x j - x i)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ i, m i * x i * (l * x i) := Finset.sum_congr rfl fun i _ => by rw [hfx i]
      _ = l * ∑ i, m i * (x i * x i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
  have hy_lhs : (∑ i, y i * ∑ j ∈ univ.erase i, m i * m j * w i j * (y j - y i)) =
      l * ∑ i, m i * (y i * y i) := by
    calc
      _ = ∑ i, m i * y i * (∑ j ∈ univ.erase i, m j * w i j * (y j - y i)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ i, m i * y i * (l * y i) := Finset.sum_congr rfl fun i _ => by rw [hfy i]
      _ = l * ∑ i, m i * (y i * y i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
  rw [hx_lhs] at hx_pair
  rw [hy_lhs] at hy_pair
  have hcomb : 2 * l * (∑ i, m i * ‖p i‖ ^ 2) =
      - ∑ i, ∑ j ∈ univ.erase i, m i * m j * w i j * ‖p j - p i‖ ^ 2 := by
    have hI : (∑ i, m i * ‖p i‖ ^ 2) =
        (∑ i, m i * (x i * x i)) + (∑ i, m i * (y i * y i)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [norm_sq_coords]; ring
    have hR : (∑ i, ∑ j ∈ univ.erase i, m i * m j * w i j * ‖p j - p i‖ ^ 2) =
        (∑ i, ∑ j ∈ univ.erase i, (x j - x i) * (m i * m j * w i j * (x j - x i))) +
        (∑ i, ∑ j ∈ univ.erase i, (y j - y i) * (m i * m j * w i j * (y j - y i))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [norm_sq_coords, Complex.sub_re, Complex.sub_im]
      dsimp [x, y]; ring
    rw [hI, hR]
    linarith
  have hI_pos : 0 < ∑ i, m i * ‖p i‖ ^ 2 := by
    have hnonneg : ∀ i ∈ (univ : Finset (Fin n)), 0 ≤ m i * ‖p i‖ ^ 2 :=
      fun i _ => mul_nonneg (hm i).le (sq_nonneg _)
    have ha_pos : 0 < m a * ‖p a‖ ^ 2 := by
      rw [ha, norm_one, one_pow, mul_one]; exact hm a
    exact lt_of_lt_of_le ha_pos (Finset.single_le_sum hnonneg (mem_univ a))
  have hb_ex : ∃ b : Fin n, b ≠ a := by
    by_cases h0 : (⟨0, by omega⟩ : Fin n) = a
    · refine ⟨⟨1, by omega⟩, ?_⟩
      rw [← h0]
      intro h10
      have := congrArg Fin.val h10
      dsimp at this
      omega
    · exact ⟨⟨0, by omega⟩, h0⟩
  obtain ⟨b0, hb0⟩ := hb_ex
  have hR_pos : 0 < ∑ i, ∑ j ∈ univ.erase i, m i * m j * w i j * ‖p j - p i‖ ^ 2 := by
    have houter_nn : ∀ i ∈ (univ : Finset (Fin n)),
        0 ≤ ∑ j ∈ univ.erase i, m i * m j * w i j * ‖p j - p i‖ ^ 2 :=
      fun i _ => Finset.sum_nonneg fun j _ =>
        mul_nonneg (mul_nonneg (mul_nonneg (hm i).le (hm j).le)
          (inv_nonneg.mpr (pow_nonneg (norm_nonneg _) 3))) (sq_nonneg _)
    have hinner_nn : ∀ j ∈ univ.erase a, 0 ≤ m a * m j * w a j * ‖p j - p a‖ ^ 2 :=
      fun j _ => mul_nonneg (mul_nonneg (mul_nonneg (hm a).le (hm j).le)
        (inv_nonneg.mpr (pow_nonneg (norm_nonneg _) 3))) (sq_nonneg _)
    have hdist : 0 < ‖p b0 - p a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hinj.ne hb0))
    have hterm_pos : 0 < m a * m b0 * w a b0 * ‖p b0 - p a‖ ^ 2 :=
      mul_pos (mul_pos (mul_pos (hm a) (hm b0)) (inv_pos.mpr (pow_pos hdist 3))) (pow_pos hdist 2)
    exact lt_of_lt_of_le hterm_pos
      (le_trans (Finset.single_le_sum hinner_nn (Finset.mem_erase.mpr ⟨hb0, mem_univ b0⟩))
        (Finset.single_le_sum houter_nn (mem_univ a)))
  nlinarith

lemma collinear_impossible (h1 : H1) {n : ℕ} {m : Fin n → ℝ} {a : Fin n} {p : Fin n → ℂ}
    (hm : ∀ i, 0 < m i) (hn : 3 ≤ n) (hp : IsCentralConfiguration m p) (ha : p a = 1)
    (hy0 : ∀ i, (p i).im = 0)
    {l b : ℝ} {u v : Fin n → ℝ} {d : Fin n → Fin n → ℝ}
    (hl : ∀ i, ∑ j ∈ univ.erase i, (m j / ‖p j - p i‖ ^ 3) • (p j - p i) = l • p i)
    (hua : u a = 0) (hva : v a = 0) (huv : ∃ i, u i ≠ 0 ∨ v i ≠ 0)
    (hd : ∀ i j, j ≠ i →
      ‖p j - p i‖ ^ 2 * d i j + 3 * (‖p j - p i‖ ^ 3)⁻¹ *
        (((p j).re - (p i).re) * (u j - u i) + ((p j).im - (p i).im) * (v j - v i)) = 0)
    (hfu : ∀ i, ∑ j ∈ univ.erase i, m j *
        ((‖p j - p i‖ ^ 3)⁻¹ * (u j - u i) + ((p j).re - (p i).re) * d i j) =
        l * u i + (p i).re * b)
    (hfv : ∀ i, ∑ j ∈ univ.erase i, m j *
        ((‖p j - p i‖ ^ 3)⁻¹ * (v j - v i) + ((p j).im - (p i).im) * d i j) =
        l * v i + (p i).im * b) : False := by
  let x := fun i => (p i).re
  have hl_neg : l < 0 := multiplier_neg hm hn hp.1 ha hl
  have hl_ne : l ≠ 0 := hl_neg.ne
  have hxa : x a = 1 := by dsimp [x]; rw [ha, Complex.one_re]
  have hx_inj : Function.Injective x := by
    intro i j hij
    exact hp.1 (Complex.ext hij ((hy0 i).trans (hy0 j).symm))
  have hnorm_eq (i j : Fin n) : ‖p j - p i‖ = |x j - x i| := by
    have hsub : p j - p i = ((x j - x i : ℝ) : ℂ) := by
      apply Complex.ext
      · simp [x]
      · simp [hy0 j, hy0 i]
    rw [hsub, Complex.norm_real, Real.norm_eq_abs]
  have hfx (i : Fin n) : ∑ j ∈ univ.erase i, m j * (|x j - x i| ^ 3)⁻¹ * (x j - x i) = l * x i := by
    have h := congrArg Complex.re (hl i)
    simp only [Complex.re_sum, Complex.smul_re, smul_eq_mul, Complex.sub_re,
      div_eq_mul_inv] at h
    rw [← h]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hnorm_eq]
  have hfv_real (i : Fin n) :
      ∑ j ∈ univ.erase i, m j * (|x j - x i| ^ 3)⁻¹ * (v j - v i) = l * v i := by
    calc
      ∑ j ∈ univ.erase i, m j * (|x j - x i| ^ 3)⁻¹ * (v j - v i) =
          ∑ j ∈ univ.erase i, m j *
            ((‖p j - p i‖ ^ 3)⁻¹ * (v j - v i) + ((p j).im - (p i).im) * d i j) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hy0 j, hy0 i, hnorm_eq]
        ring
      _ = l * v i + (p i).im * b := hfv i
      _ = l * v i := by rw [hy0 i]; ring
  have hv_zero : ∀ i, v i = 0 := h1 n m x v l a hm hn hx_inj hxa hva hfx hfv_real
  have hxd (i j : Fin n) (hij : j ≠ i) :
      (x j - x i) * d i j = -3 * (|x j - x i| ^ 3)⁻¹ * (u j - u i) := by
    have h := hd i j hij
    rw [hy0 j, hy0 i, sub_self, zero_mul, add_zero, hnorm_eq] at h
    have hdx_ne : x j - x i ≠ 0 := sub_ne_zero.mpr (hx_inj.ne hij)
    have hsq_ne : (x j - x i) ^ 2 ≠ 0 := pow_ne_zero 2 hdx_ne
    rw [sq_abs] at h
    apply mul_left_cancel₀ hsq_ne
    linear_combination (x j - x i) * h
  let c := b / (3 * l)
  let z := fun i => u i + c * x i
  have hfz (i : Fin n) :
      -2 * (∑ j ∈ univ.erase i, m j * (|x j - x i| ^ 3)⁻¹ * (z j - z i)) = l * z i := by
    have hu_eq : ∑ j ∈ univ.erase i, m j * (-2 * (|x j - x i| ^ 3)⁻¹ * (u j - u i)) =
        l * u i + x i * b := by
      rw [← hfu i]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [hxd i j (Finset.mem_erase.mp hj).1, hnorm_eq]
      ring
    have hlhs : -2 * (∑ j ∈ univ.erase i, m j * (|x j - x i| ^ 3)⁻¹ * (z j - z i)) =
        (∑ j ∈ univ.erase i, m j * (-2 * (|x j - x i| ^ 3)⁻¹ * (u j - u i))) +
        (-2 * c) * (∑ j ∈ univ.erase i, m j * (|x j - x i| ^ 3)⁻¹ * (x j - x i)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp [z]; ring
    rw [hlhs, hu_eq, hfx i]
    dsimp [z, c]
    have h3l : 3 * l ≠ 0 := mul_ne_zero three_ne_zero hl_ne
    field_simp [h3l]
    ring
  have hz_pair := weighted_antisymm_pair
    (fun i j => m i * m j * (|x j - x i| ^ 3)⁻¹ * (z j - z i))
    (fun i j _ => by rw [abs_sub_comm]; ring) z
  have hz_lhs : -2 * (∑ i, z i * ∑ j ∈ univ.erase i, m i * m j * (|x j - x i| ^ 3)⁻¹ * (z j - z i)) =
      l * ∑ i, m i * (z i * z i) := by
    calc
      _ = ∑ i, m i * z i * (-2 * ∑ j ∈ univ.erase i, m j * (|x j - x i| ^ 3)⁻¹ * (z j - z i)) := by
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ i, m i * z i * (l * z i) := Finset.sum_congr rfl fun i _ => by rw [hfz i]
      _ = l * ∑ i, m i * (z i * z i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
  have hz_energy : l * (∑ i, m i * (z i * z i)) =
      ∑ i, ∑ j ∈ univ.erase i, (z j - z i) * (m i * m j * (|x j - x i| ^ 3)⁻¹ * (z j - z i)) := by
    linarith
  have hrhs_nn : 0 ≤ ∑ i, ∑ j ∈ univ.erase i,
      (z j - z i) * (m i * m j * (|x j - x i| ^ 3)⁻¹ * (z j - z i)) := by
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    have : (z j - z i) * (m i * m j * (|x j - x i| ^ 3)⁻¹ * (z j - z i)) =
        m i * m j * (|x j - x i| ^ 3)⁻¹ * (z j - z i) ^ 2 := by ring
    rw [this]
    exact mul_nonneg (mul_nonneg (mul_nonneg (hm i).le (hm j).le)
      (inv_nonneg.mpr (pow_nonneg (abs_nonneg _) 3))) (sq_nonneg _)
  have hlhs_np : l * (∑ i, m i * (z i * z i)) ≤ 0 := by
    have hsum_nn : 0 ≤ ∑ i, m i * (z i * z i) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hm i).le (mul_self_nonneg _)
    nlinarith
  have hsum_zero : ∑ i, m i * (z i * z i) = 0 := by nlinarith
  have hz_zero : ∀ i, z i = 0 := by
    have hall := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => mul_nonneg (hm i).le (mul_self_nonneg (z i)))).mp hsum_zero
    intro i
    have hi := hall i (mem_univ i)
    have hzz : z i * z i = 0 := (mul_eq_zero.mp hi).resolve_left (hm i).ne'
    exact mul_self_eq_zero.mp hzz
  have hc_zero : c = 0 := by
    have hza := hz_zero a
    dsimp [z] at hza
    rw [hua, hxa, zero_add, mul_one] at hza
    exact hza
  have hu_zero : ∀ i, u i = 0 := by
    intro i
    have hzi := hz_zero i
    dsimp [z] at hzi
    rw [hc_zero, zero_mul, add_zero] at hzi
    exact hzi
  obtain ⟨i0, hi0 | hi0⟩ := huv
  · exact hi0 (hu_zero i0)
  · exact hi0 (hv_zero i0)

theorem main : H1 → H2 → H3 → OMA.R_wpc_smale_6_central_configurations_R1_H2_R3_H2_R1.H2 := by
  classical
  intro h1 h2 h3 n m hm hn a
  by_cases hn3 : n = 3
  · subst hn3
    refine ⟨∅, ?_⟩
    intro p hp hcm ha _ _ hsing
    obtain ⟨l, b, u, v, d, hl, hua, hva, huv, hd, hfu, hfv⟩ := hsing
    by_cases him : ∃ i, (p i).im ≠ 0
    · have huv0 := h2 m hm a p hp hcm ha him l b u v d hl hua hva hd hfu hfv
      obtain ⟨i0, hi0 | hi0⟩ := huv
      · exact (hi0 (huv0 i0).1).elim
      · exact (hi0 (huv0 i0).2).elim
    · push Not at him
      exact (collinear_impossible h1 hm hn hp ha him hl hua hva huv hd hfu hfv).elim
  · obtain ⟨T, hT⟩ := h3 n m hm (by omega) a
    refine ⟨T, ?_⟩
    intro p hp hcm ha hmax hinter hsing
    obtain ⟨l, b, u, v, d, hl, hua, hva, huv, hd, hfu, hfv⟩ := hsing
    by_cases him0 : ∀ i, (p i).im = 0
    · exact (collinear_impossible h1 hm hn hp ha him0 hl hua hva huv hd hfu hfv).elim
    · push Not at him0
      obtain ⟨k0, hk0⟩ := him0
      obtain ⟨hcm_x, hcm_y⟩ := cm_coords_zero hm hn hcm
      have him_pos : ∃ i, 0 < (p i).im := by
        by_contra! hle
        have hall := (Finset.sum_eq_zero_iff_of_nonpos
          (fun i _ => mul_nonpos_of_nonneg_of_nonpos (hm i).le (hle i))).mp hcm_y
        have hk := hall k0 (mem_univ k0)
        exact hk0 ((mul_eq_zero.mp hk).resolve_left (hm k0).ne')
      have him_neg : ∃ i, (p i).im < 0 := by
        by_contra! hge
        have hall := (Finset.sum_eq_zero_iff_of_nonneg
          (fun i _ => mul_nonneg (hm i).le (hge i))).mp hcm_y
        have hk := hall k0 (mem_univ k0)
        exact hk0 ((mul_eq_zero.mp hk).resolve_left (hm k0).ne')
      have hl_neg : l < 0 := multiplier_neg hm hn hp.1 ha hl
      have hl_ne : l ≠ 0 := hl_neg.ne
      let x := fun i => (p i).re
      let y := fun i => (p i).im
      let w := fun i j => (‖p j - p i‖ ^ 3)⁻¹
      have hw_symm (i j : Fin n) : w j i = w i j := by
        dsimp [w]; rw [norm_sub_rev]
      have hd_eq (i j : Fin n) (hij : j ≠ i) :
          d i j = -3 * w i j * (‖p j - p i‖ ^ 2)⁻¹ *
            ((x j - x i) * (u j - u i) + (y j - y i) * (v j - v i)) := by
        have h := hd i j hij
        have hnz : ‖p j - p i‖ ^ 2 ≠ 0 :=
          pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hp.1.ne hij)))
        apply mul_left_cancel₀ hnz
        calc
          ‖p j - p i‖ ^ 2 * d i j =
              -3 * w i j * ((x j - x i) * (u j - u i) + (y j - y i) * (v j - v i)) := by
            dsimp [x, y, w] at h ⊢; linarith
          _ = (‖p j - p i‖ ^ 2 * (‖p j - p i‖ ^ 2)⁻¹) *
              (-3 * w i j * ((x j - x i) * (u j - u i) + (y j - y i) * (v j - v i))) := by
            rw [mul_inv_cancel₀ hnz, one_mul]
          _ = ‖p j - p i‖ ^ 2 * (-3 * w i j * (‖p j - p i‖ ^ 2)⁻¹ *
              ((x j - x i) * (u j - u i) + (y j - y i) * (v j - v i))) := by ring
      have hd_symm (i j : Fin n) (hij : j ≠ i) : d j i = d i j := by
        rw [hd_eq i j hij, hd_eq j i hij.symm, hw_symm, norm_sub_rev]
        ring
      let Ax := fun i j => m i * m j * (w i j * (u j - u i) + (x j - x i) * d i j)
      let Ay := fun i j => m i * m j * (w i j * (v j - v i) + (y j - y i) * d i j)
      have hAx_anti (i j : Fin n) (hij : j ≠ i) : Ax j i = - Ax i j := by
        dsimp [Ax]; rw [hw_symm, hd_symm i j hij]; ring
      have hAy_anti (i j : Fin n) (hij : j ≠ i) : Ay j i = - Ay i j := by
        dsimp [Ay]; rw [hw_symm, hd_symm i j hij]; ring
      have hsum_u : ∑ i, m i * u i = 0 := by
        have h0 := sum_erase_antisymm Ax hAx_anti
        have h1' : (∑ i, ∑ j ∈ univ.erase i, Ax i j) =
            l * (∑ i, m i * u i) + (∑ i, m i * x i) * b := by
          calc
            _ = ∑ i, m i * (∑ j ∈ univ.erase i, m j * (w i j * (u j - u i) + (x j - x i) * d i j)) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by dsimp [Ax]; ring
            _ = ∑ i, m i * (l * u i + x i * b) :=
              Finset.sum_congr rfl fun i _ => by rw [hfu i]
            _ = l * (∑ i, m i * u i) + (∑ i, m i * x i) * b := by
              simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
              congr 1 <;> refine Finset.sum_congr rfl fun i _ => by ring
        rw [h1', hcm_x, zero_mul, add_zero] at h0
        exact (mul_eq_zero.mp h0).resolve_left hl_ne
      have hsum_v : ∑ i, m i * v i = 0 := by
        have h0 := sum_erase_antisymm Ay hAy_anti
        have h1' : (∑ i, ∑ j ∈ univ.erase i, Ay i j) =
            l * (∑ i, m i * v i) + (∑ i, m i * y i) * b := by
          calc
            _ = ∑ i, m i * (∑ j ∈ univ.erase i, m j * (w i j * (v j - v i) + (y j - y i) * d i j)) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by dsimp [Ay]; ring
            _ = ∑ i, m i * (l * v i + y i * b) :=
              Finset.sum_congr rfl fun i _ => by rw [hfv i]
            _ = l * (∑ i, m i * v i) + (∑ i, m i * y i) * b := by
              simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
              congr 1 <;> refine Finset.sum_congr rfl fun i _ => by ring
        rw [h1', hcm_y, zero_mul, add_zero] at h0
        exact (mul_eq_zero.mp h0).resolve_left hl_ne
      have heuler : b * ∑ i, m i * ‖p i‖ ^ 2 = -3 * l * ∑ i, m i * (x i * u i + y i * v i) := by
        have hpx := weighted_antisymm_pair Ax hAx_anti x
        have hpy := weighted_antisymm_pair Ay hAy_anti y
        have hlx : (∑ i, x i * ∑ j ∈ univ.erase i, Ax i j) =
            l * (∑ i, m i * (x i * u i)) + b * (∑ i, m i * (x i * x i)) := by
          calc
            _ = ∑ i, x i * m i * (∑ j ∈ univ.erase i, m j * (w i j * (u j - u i) + (x j - x i) * d i j)) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by dsimp [Ax]; ring
            _ = ∑ i, x i * m i * (l * u i + x i * b) :=
              Finset.sum_congr rfl fun i _ => by rw [hfu i]
            _ = _ := by
              simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
              congr 1 <;> refine Finset.sum_congr rfl fun i _ => by ring
        have hly : (∑ i, y i * ∑ j ∈ univ.erase i, Ay i j) =
            l * (∑ i, m i * (y i * v i)) + b * (∑ i, m i * (y i * y i)) := by
          calc
            _ = ∑ i, y i * m i * (∑ j ∈ univ.erase i, m j * (w i j * (v j - v i) + (y j - y i) * d i j)) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by dsimp [Ay]; ring
            _ = ∑ i, y i * m i * (l * v i + y i * b) :=
              Finset.sum_congr rfl fun i _ => by rw [hfv i]
            _ = _ := by
              simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
              congr 1 <;> refine Finset.sum_congr rfl fun i _ => by ring
        rw [hlx] at hpx
        rw [hly] at hpy
        have hfx (i : Fin n) : ∑ j ∈ univ.erase i, m j * w i j * (x j - x i) = l * x i := by
          have h := congrArg Complex.re (hl i)
          simpa only [Complex.re_sum, Complex.smul_re, smul_eq_mul, Complex.sub_re,
            div_eq_mul_inv, x, w] using h
        have hfy (i : Fin n) : ∑ j ∈ univ.erase i, m j * w i j * (y j - y i) = l * y i := by
          have h := congrArg Complex.im (hl i)
          simpa only [Complex.im_sum, Complex.smul_im, smul_eq_mul, Complex.sub_im,
            div_eq_mul_inv, y, w] using h
        have hux := weighted_antisymm_pair (fun i j => m i * m j * w i j * (x j - x i))
          (fun i j _ => by rw [hw_symm]; ring) u
        have hvy := weighted_antisymm_pair (fun i j => m i * m j * w i j * (y j - y i))
          (fun i j _ => by rw [hw_symm]; ring) v
        have hux_l : (∑ i, u i * ∑ j ∈ univ.erase i, m i * m j * w i j * (x j - x i)) =
            l * ∑ i, m i * (x i * u i) := by
          calc
            _ = ∑ i, m i * u i * (∑ j ∈ univ.erase i, m j * w i j * (x j - x i)) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by ring
            _ = ∑ i, m i * u i * (l * x i) := Finset.sum_congr rfl fun i _ => by rw [hfx i]
            _ = _ := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        have hvy_l : (∑ i, v i * ∑ j ∈ univ.erase i, m i * m j * w i j * (y j - y i)) =
            l * ∑ i, m i * (y i * v i) := by
          calc
            _ = ∑ i, m i * v i * (∑ j ∈ univ.erase i, m j * w i j * (y j - y i)) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by ring
            _ = ∑ i, m i * v i * (l * y i) := Finset.sum_congr rfl fun i _ => by rw [hfy i]
            _ = _ := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        rw [hux_l] at hux
        rw [hvy_l] at hvy
        have hbridge :
            (∑ i, ∑ j ∈ univ.erase i, (x j - x i) * Ax i j) +
            (∑ i, ∑ j ∈ univ.erase i, (y j - y i) * Ay i j) =
            -2 * ((∑ i, ∑ j ∈ univ.erase i, (u j - u i) * (m i * m j * w i j * (x j - x i))) +
                  (∑ i, ∑ j ∈ univ.erase i, (v j - v i) * (m i * m j * w i j * (y j - y i)))) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hij := (Finset.mem_erase.mp hj).1
          have hdi := hd i j hij
          have hnsq : ‖p j - p i‖ ^ 2 = (x j - x i) * (x j - x i) + (y j - y i) * (y j - y i) := by
            rw [norm_sq_coords, Complex.sub_re, Complex.sub_im]
          rw [hnsq] at hdi
          dsimp [Ax, Ay]
          linear_combination m i * m j * hdi
        have hI : (∑ i, m i * ‖p i‖ ^ 2) =
            (∑ i, m i * (x i * x i)) + (∑ i, m i * (y i * y i)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => by rw [norm_sq_coords]; ring
        have hdot : (∑ i, m i * (x i * u i + y i * v i)) =
            (∑ i, m i * (x i * u i)) + (∑ i, m i * (y i * v i)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring
        have hGoal :
            b * (∑ i, m i * (x i * x i)) + b * (∑ i, m i * (y i * y i)) =
            -3 * (l * ∑ i, m i * (x i * u i)) - 3 * (l * ∑ i, m i * (y i * v i)) := by
          linarith [hpx, hpy, hbridge, hux, hvy]
        rw [hI, hdot]
        linarith [hGoal]
      apply hT p hp hcm ha hmax hinter him_pos him_neg
      refine ⟨l, b, u, v, hl_neg, hl, hua, hva, huv, hsum_u, hsum_v, heuler, ?_, ?_⟩
      · intro i
        rw [← hfu i]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [hd_eq i j (Finset.mem_erase.mp hj).1]
        dsimp [x, y, w]; ring
      · intro i
        rw [← hfv i]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [hd_eq i j (Finset.mem_erase.mp hj).1]
        dsimp [x, y, w]; ring

end OMA.R_wpc_smale_6_central_configurations_R1_H2_R3_H2_R1_H2_R1
