import OMAReductions.R_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

open Matrix
open scoped BigOperators Classical Matrix.Norms.Frobenius

namespace OMA.R_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4_R1

private def leftMul {ι ρ σ : Type*} [Fintype ρ] (M : Matrix ι ρ ℝ) :
    Matrix ρ σ ℝ →ₗ[ℝ] Matrix ι σ ℝ where
  toFun X := M * X
  map_add' _ _ := Matrix.mul_add _ _ _
  map_smul' _ _ := Matrix.mul_smul _ _ _

private def rightMul {ι ρ σ : Type*} [Fintype ρ] (M : Matrix ρ σ ℝ) :
    Matrix ι ρ ℝ →ₗ[ℝ] Matrix ι σ ℝ where
  toFun X := X * M
  map_add' _ _ := Matrix.add_mul _ _ _
  map_smul' _ _ := Matrix.smul_mul _ _ _

private noncomputable def tangent {ι ρ : Type*} [Fintype ρ] (W : Matrix ι ρ ℝ) :
    Matrix ι ρ ℝ →ₗ[ℝ] Matrix ι ι ℝ :=
  (leftMul W).comp (Matrix.transposeLinearEquiv ι ρ ℝ ℝ).toLinearMap +
    rightMul Wᵀ

private noncomputable def mask {ι : Type*} (A : Matrix ι ι ℝ) :
    Matrix ι ι ℝ →ₗ[ℝ] Matrix ι ι ℝ where
  toFun M := fun i j => A i j * M i j
  map_add' X Y := by ext i j; exact _root_.mul_add _ _ _
  map_smul' c X := by ext i j; exact mul_left_comm _ _ _

private noncomputable def masked {ι ρ : Type*} [Fintype ρ] (A : Matrix ι ι ℝ)
    (W : Matrix ι ρ ℝ) : Matrix ι ρ ℝ →ₗ[ℝ] Matrix ι ι ℝ :=
  (mask A).comp (tangent W)

private noncomputable def error {ι ρ : Type*} [Fintype ι] [Fintype ρ]
    (A : Matrix ι ι ℝ) (W : Matrix ι ρ ℝ) :
    Matrix ι ρ ℝ →ₗ[ℝ] Matrix ι ρ ℝ :=
  (rightMul W).comp (masked A W - tangent W)

private noncomputable def update {ι ρ : Type*} [Fintype ι] [Fintype ρ]
    (A : Matrix ι ι ℝ) (W : Matrix ι ρ ℝ) :
    Matrix ι ρ ℝ →ₗ[ℝ] Matrix ι ρ ℝ :=
  -error A W + (1 / 2 : ℝ) •
    (leftMul (W * Wᵀ)).comp (error A W)

private def quadratic {ι : Type*} [Fintype ι] (Y : Matrix ι ι ℝ) (z : ι → ℝ) : ℝ :=
  z ⬝ᵥ (Y *ᵥ z)

private theorem tangent_apply {ι ρ : Type*} [Fintype ρ]
    (W X : Matrix ι ρ ℝ) : tangent W X = W * Xᵀ + X * Wᵀ := rfl

private theorem masked_transpose {ι ρ : Type*} [Fintype ρ] {A : Matrix ι ι ℝ}
    (hA : Aᵀ = A) (W X : Matrix ι ρ ℝ) : (masked A W X)ᵀ = masked A W X := by
  have hT : (tangent W X)ᵀ = tangent W X := by
    rw [tangent_apply, transpose_add, transpose_mul, transpose_mul,
      transpose_transpose, transpose_transpose, add_comm]
  ext i j
  exact congrArg₂ (· * ·) (congrFun (congrFun hA i) j)
    (congrFun (congrFun hT i) j)

private theorem tangent_update {ι ρ : Type*} [Fintype ι] [Fintype ρ]
    [DecidableEq ρ] {A : Matrix ι ι ℝ} (hA : Aᵀ = A) {W : Matrix ι ρ ℝ}
    (hW : Wᵀ * W = 1) (X : Matrix ι ρ ℝ) :
    tangent W (X - update A W X) * W = masked A W X * W := by
  let B := error A W X
  have hB : B = (masked A W X - tangent W X) * W := rfl
  have hSym : Bᵀ * W = Wᵀ * B := by
    have hT : (tangent W X)ᵀ = tangent W X := by
      rw [tangent_apply, transpose_add, transpose_mul, transpose_mul,
        transpose_transpose, transpose_transpose, add_comm]
    rw [hB, transpose_mul, transpose_sub, masked_transpose hA, hT, Matrix.mul_assoc]
  have hUpdate : update A W X = -B + (1 / 2 : ℝ) • ((W * Wᵀ) * B) := rfl
  have hFormula (Z : Matrix ι ρ ℝ) : tangent W Z * W = W * (Zᵀ * W) + Z := by
    rw [tangent_apply, Matrix.add_mul, Matrix.mul_assoc W, Matrix.mul_assoc Z, hW, Matrix.mul_one]
  have hP : (((W * Wᵀ) * B)ᵀ * W) = Bᵀ * W := by
    rw [transpose_mul, transpose_mul, transpose_transpose, Matrix.mul_assoc Bᵀ,
      Matrix.mul_assoc W, hW, Matrix.mul_one]
  have hU : tangent W (update A W X) * W = -B := by
    rw [hFormula, hUpdate, transpose_add, transpose_neg, transpose_smul, Matrix.add_mul,
      Matrix.neg_mul, Matrix.smul_mul, hP, hSym, Matrix.mul_add, Matrix.mul_neg, Matrix.mul_smul, Matrix.mul_assoc W]
    module
  rw [map_sub, Matrix.sub_mul, hU, sub_neg_eq_add, hB, Matrix.sub_mul, add_sub_cancel]
  
private theorem solve_update {ι ρ : Type*} [Fintype ι] [Fintype ρ]
    (T : Matrix ι ρ ℝ →ₗ[ℝ] Matrix ι ρ ℝ)
    (hT : ∀ X, ‖T X‖ ≤ ‖X‖ / 2) (X₀ R : Matrix ι ρ ℝ) :
    ∃ X, X - T X = R ∧ ‖X - X₀‖ ≤ 2 * ‖R - (X₀ - T X₀)‖ := by
  let L : Matrix ι ρ ℝ →ₗ[ℝ] Matrix ι ρ ℝ := LinearMap.id - T
  have hL (X : Matrix ι ρ ℝ) : L X = X - T X := rfl
  have hBound (X : Matrix ι ρ ℝ) : ‖X‖ ≤ 2 * ‖L X‖ := by
    have hh := norm_add_le (L X) (T X)
    rw [hL, sub_add_cancel] at hh
    rw [hL]
    linarith [hT X]
  have hi : Function.Injective L := by
    apply (LinearMap.ker_eq_bot).mp
    rw [Submodule.eq_bot_iff]
    intro X hX
    have hz : L X = 0 := LinearMap.mem_ker.mp hX
    have hb := hBound X
    rw [hz, norm_zero, mul_zero] at hb
    exact norm_eq_zero.mp (le_antisymm hb (norm_nonneg _))
  obtain ⟨X, hX⟩ := LinearMap.surjective_of_injective hi R
  refine ⟨X, hX, ?_⟩
  simpa only [map_sub, hX, hL X₀] using hBound (X - X₀)

private theorem stress_of_certificate {ι ρ : Type*} [Fintype ι] [Fintype ρ]
    [DecidableEq ι] {Y : Matrix ι ι ℝ} {W : Matrix ι ρ ℝ}
    (hSym : Yᵀ = Y) (hYW : Y * W = W)
    [DecidableEq ρ] (hW : Wᵀ * W = 1)
    (hq : ∀ z, Wᵀ *ᵥ z = 0 → quadratic Y z ≤ (z ⬝ᵥ z) / 2) :
    (1 - Y).PosSemidef ∧
      ∀ z : ι → ℝ, (1 - Y) *ᵥ z = 0 ↔ ∃ a : ρ → ℝ, z = W *ᵥ a := by
  classical
  let M : Matrix ι ι ℝ := 1 - Y
  have hMW : M * W = 0 := by simp [M, Matrix.sub_mul, hYW]
  have hMT : Mᵀ = M := by simp [M, hSym]
  have hMH : M.IsHermitian := by
    simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hMT
  have hMv (a : ρ → ℝ) : M *ᵥ (W *ᵥ a) = 0 := by rw [mulVec_mulVec, hMW, zero_mulVec]
  have hDecomp (v : ι → ℝ) :
      ∃ a : ρ → ℝ, ∃ z : ι → ℝ, Wᵀ *ᵥ z = 0 ∧ v = z + W *ᵥ a := by
    refine ⟨Wᵀ *ᵥ v, v - W *ᵥ (Wᵀ *ᵥ v), ?_, (sub_add_cancel _ _).symm⟩
    rw [mulVec_sub, mulVec_mulVec, hW, one_mulVec, sub_self]
  have hLow (z : ι → ℝ) (hz : Wᵀ *ᵥ z = 0) : (z ⬝ᵥ z) / 2 ≤ z ⬝ᵥ (M *ᵥ z) := by
    have hh := hq z hz
    unfold quadratic at hh
    rw [show M = 1 - Y from rfl, sub_mulVec, one_mulVec, dotProduct_sub]
    linarith
  constructor
  · refine (Matrix.posSemidef_iff_dotProduct_mulVec).2 ⟨hMH, ?_⟩
    intro v
    obtain ⟨a, z, hz, rfl⟩ := hDecomp v
    have hCross : (W *ᵥ a) ⬝ᵥ (M *ᵥ z) = 0 := by
      rw [← Matrix.dotProduct_transpose_mulVec M z (W *ᵥ a), hMT, hMv, dotProduct_zero]
    change 0 ≤ star (z + W *ᵥ a) ⬝ᵥ (M *ᵥ (z + W *ᵥ a))
    simp only [star_trivial, mulVec_add, hMv, add_zero, add_dotProduct, hCross]
    have hNonneg : 0 ≤ z ⬝ᵥ z := by
      unfold dotProduct
      exact Finset.sum_nonneg fun i _ => mul_self_nonneg (z i)
    linarith [hLow z hz]
  · intro v
    constructor
    · intro hv
      change M *ᵥ v = 0 at hv
      obtain ⟨a, z, hz, rfl⟩ := hDecomp v
      have hzM : M *ᵥ z = 0 := by simpa only [mulVec_add, hMv, add_zero] using hv
      have hl := hLow z hz
      rw [hzM, dotProduct_zero] at hl
      have hNonneg : 0 ≤ z ⬝ᵥ z := by
        unfold dotProduct
        exact Finset.sum_nonneg fun i _ => mul_self_nonneg (z i)
      have hz0 : z = 0 := dotProduct_self_eq_zero.mp (by linarith)
      exact ⟨a, by rw [hz0, zero_add]⟩
    · rintro ⟨a, rfl⟩
      exact hMv a

private noncomputable def edge {n : ℕ} (G : SimpleGraph (Fin n)) (i j : Fin n) : ℝ :=
  if G.Adj i j then 1 else 0

private def degreeScale (n : ℕ) (p : ℝ) : ℝ := (n : ℝ) * p

private noncomputable def tolerance (n : ℕ) (p : ℝ) : ℝ :=
  degreeScale n p ^ (-(1 / 16) : ℝ)

private def restrictRows {n r : ℕ} (S : Finset (Fin n)) (U : Matrix (Fin n) (Fin r) ℝ) :
    Matrix S (Fin r) ℝ := fun i a => U i.1 a

private noncomputable def weights {n : ℕ} (G : SimpleGraph (Fin n)) (p : ℝ)
    (S : Finset (Fin n)) : Matrix S S ℝ := fun i j => edge G i.1 j.1 / p

private def Input {n r : ℕ} (G : SimpleGraph (Fin n)) (p : ℝ)
    (U : Matrix (Fin n) (Fin r) ℝ) (S : Finset (Fin n)) : Prop :=
  (∀ i, (G.degree i : ℝ) ≤ 2 * degreeScale n p) ∧
  (∀ z : Fin n → ℝ, (∑ i, (∑ j, (edge G i j - p) * z j) ^ 2) ≤
    degreeScale n p ^ (3 / 2 : ℝ) * ∑ j, z j ^ 2) ∧
  Uᵀ * U = 1 ∧
  (∀ i, (∑ a, U i a ^ 2) ≤ (r : ℝ) / n) ∧
  ((Sᶜ : Finset (Fin n)).card : ℝ) ≤ 2 * (r : ℝ) ^ 3 * n * tolerance n p ^ 6 ∧
  (∀ i ∈ S, ∀ a b, |(∑ j ∈ S, edge G i j * (U j a * U j b)) / p -
    (1 : Matrix (Fin r) (Fin r) ℝ) a b| ≤ (1 + (r : ℝ)) * tolerance n p)

private def LargeInputs (r : ℕ) (κ : ℝ)
    (P : ∀ n : ℕ, ℝ → SimpleGraph (Fin n) → Matrix (Fin n) (Fin r) ℝ →
      Finset (Fin n) → Prop) : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ p : Set.Icc (0 : ℝ) 1,
    (n : ℝ) ^ (-1 + κ) ≤ (p : ℝ) →
    ∀ (G : SimpleGraph (Fin n)) (U : Matrix (Fin n) (Fin r) ℝ) (S : Finset (Fin n)),
      Input G p U S → P n p G U S

private def Frame {ι ρ : Type*} [Fintype ι] [Fintype ρ] [DecidableEq ρ]
    (V B : Matrix ι ρ ℝ) (C : Matrix ρ ρ ℝ) : Prop :=
  B = V * C ∧ Bᵀ * B = 1 ∧ IsUnit C ∧ ∀ a b, |C a b| ≤ 2

-- The removed rows consume at most half of the original column energy.
def H1 : Prop :=
  ∀ (r : ℕ) (κ : ℝ), 0 < κ →
    LargeInputs r κ fun _ _ _ U S =>
      ∀ a : Fin r → ℝ, (a ⬝ᵥ a) / 2 ≤
        quadratic ((restrictRows S U)ᵀ * restrictRows S U) a

-- Normalize the retained columns with a bounded invertible change of basis.
def H2 : Prop :=
  ∀ (n r : ℕ) (S : Finset (Fin n)) (V : Matrix S (Fin r) ℝ),
    (∀ a : Fin r → ℝ, (a ⬝ᵥ a) / 2 ≤ quadratic (Vᵀ * V) a) →
    ∃ (W : Matrix S (Fin r) ℝ) (C : Matrix (Fin r) (Fin r) ℝ), Frame V W C

-- Estimate the update in the Frobenius norm.
def H3 : Prop :=
  ∀ (r : ℕ) (κ : ℝ), 0 < κ →
    LargeInputs r κ fun _ p G U S =>
      ∀ (W : Matrix S (Fin r) ℝ) (C : Matrix (Fin r) (Fin r) ℝ),
        Frame (restrictRows S U) W C →
        ∀ X, ‖update (weights G p S) W X‖ ≤ ‖X‖ / 2

private noncomputable def start {ι ρ : Type*} (W : Matrix ι ρ ℝ) : Matrix ι ρ ℝ :=
  (1 / 2 : ℝ) • W

private noncomputable def prefixIter {ι ρ : Type*} [Fintype ι] [Fintype ρ]
    (A : Matrix ι ι ℝ) (W : Matrix ι ρ ℝ) : ℕ → Matrix ι ρ ℝ
  | 0 => 0
  | k + 1 => start W + update A W (prefixIter A W k)

-- Control a finite prefix on the orthogonal complement, with room for its residual.
def H4 : Prop :=
  ∀ (r : ℕ) (κ : ℝ), 0 < κ →
    LargeInputs r κ fun _ p G U S =>
      ∀ (W : Matrix S (Fin r) ℝ) (C : Matrix (Fin r) (Fin r) ℝ),
        Frame (restrictRows S U) W C →
        let A := weights G p S
        ∃ (k : ℕ) (L : ℝ), 0 ≤ L ∧
          (∀ X z, quadratic (masked A W X) z ≤ L * ‖X‖ * (z ⬝ᵥ z)) ∧
          (∀ z, Wᵀ *ᵥ z = 0 →
            quadratic (masked A W (prefixIter A W k)) z ≤ (z ⬝ᵥ z) / 4) ∧
          2 * L * ‖start W - (prefixIter A W k - update A W (prefixIter A W k))‖ ≤ 1 / 4

private theorem tangent_start {ι ρ : Type*} [Fintype ι] [Fintype ρ]
    [DecidableEq ρ] (W : Matrix ι ρ ℝ) (hW : Wᵀ * W = 1) :
    tangent W (start W) * W = W := by
  simp only [tangent_apply, start, transpose_smul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.add_mul, Matrix.mul_assoc, hW, Matrix.mul_one]
  module

private theorem range_eq_of_frame {ι ρ : Type*} [Fintype ι] [Fintype ρ]
    [DecidableEq ρ] {V W : Matrix ι ρ ℝ} {C : Matrix ρ ρ ℝ}
    (h : Frame V W C) (z : ι → ℝ) :
    (∃ a : ρ → ℝ, z = W *ᵥ a) ↔ (∃ a : ρ → ℝ, z = V *ᵥ a) := by
  obtain ⟨rfl, _, hC, _⟩ := h
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨C *ᵥ a, ha.trans (mulVec_mulVec a V C).symm⟩
  · rintro ⟨a, rfl⟩
    obtain ⟨c, rfl⟩ := hC
    refine ⟨(↑c⁻¹ : Matrix ρ ρ ℝ) *ᵥ a, ?_⟩
    rw [mulVec_mulVec, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]

private theorem quadratic_add {ι : Type*} [Fintype ι] (Y Z : Matrix ι ι ℝ)
    (z : ι → ℝ) : quadratic (Y + Z) z = quadratic Y z + quadratic Z z := by
  simp only [quadratic, add_mulVec, dotProduct_add]

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1.H4 := by
  classical
  intro h1 h2 h3 h4 r κ hκ
  obtain ⟨N₁, hN₁⟩ := h1 r κ hκ
  obtain ⟨N₂, hN₂⟩ := h3 r κ hκ
  obtain ⟨N₃, hN₃⟩ := h4 r κ hκ
  refine ⟨max N₁ (max N₂ N₃), ?_⟩
  dsimp only
  intro n hn p hp G U S hDeg hSpec hGram hRow hRemoved hCov
  let A := weights G (p : ℝ) S
  have hInput : Input G (p : ℝ) U S := ⟨hDeg, hSpec, hGram, hRow, hRemoved, hCov⟩
  obtain ⟨W, C, hFrame⟩ := h2 n r S (restrictRows S U)
    (hN₁ n ((le_max_left _ _).trans hn) p hp G U S hInput)
  have h₂ : N₂ ≤ n := (le_max_left _ _).trans ((le_max_right N₁ _).trans hn)
  have h₃ : N₃ ≤ n := (le_max_right _ _).trans ((le_max_right N₁ _).trans hn)
  have hT := hN₂ n h₂ p hp G U S hInput W C hFrame
  obtain ⟨k, L, hL, hMask, hPrefix, hResidual⟩ := hN₃ n h₃ p hp G U S hInput W C hFrame
  obtain ⟨X, hX, hXbound⟩ := solve_update (update A W) hT (prefixIter A W k) (start W)
  let Y := masked A W X
  have hA : Aᵀ = A := by
    ext i j
    simp only [A, weights, edge, transpose_apply]
    rw [G.adj_comm]
  have hYW : Y * W = W := by
    rw [← tangent_update hA hFrame.2.1 X, hX, tangent_start W hFrame.2.1]
  have hq (z : S → ℝ) (hz : Wᵀ *ᵥ z = 0) : quadratic Y z ≤ (z ⬝ᵥ z) / 2 := by
    let X₀ := prefixIter A W k
    have hY : Y = masked A W X₀ + masked A W (X - X₀) := by
      have hadd : X₀ + (X - X₀) = X := by abel
      change masked A W X = _
      rw [← map_add, hadd]
    have hzNonneg : 0 ≤ z ⬝ᵥ z := by
      unfold dotProduct
      exact Finset.sum_nonneg fun i _ => mul_self_nonneg (z i)
    have hDist : L * ‖X - X₀‖ ≤ 1 / 4 := by
      have hh := mul_le_mul_of_nonneg_left hXbound hL
      calc
        _ ≤ _ := hh
        _ = 2 * L * ‖start W - (X₀ - update A W X₀)‖ := by ring
        _ ≤ _ := hResidual
    calc
      quadratic Y z = quadratic (masked A W X₀) z +
          quadratic (masked A W (X - X₀)) z := by rw [hY, quadratic_add]
      _ ≤ (z ⬝ᵥ z) / 4 + (1 / 4) * (z ⬝ᵥ z) :=
        add_le_add (hPrefix z hz)
          ((hMask (X - X₀) z).trans (mul_le_mul_of_nonneg_right hDist hzNonneg))
      _ = (z ⬝ᵥ z) / 2 := by ring
  obtain ⟨hPSD, hKernel⟩ := stress_of_certificate (masked_transpose hA W X) hYW hFrame.2.1 hq
  refine ⟨1 - Y, hPSD, ?_, fun z => (hKernel z).trans (range_eq_of_frame hFrame z)⟩
  intro i j hij hAdj
  change (1 : Matrix S S ℝ) i j - (A i j * tangent W X i j) = 0
  simp [hij, A, weights, edge, hAdj]

end OMA.R_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4_R1

namespace Child0

-- Credit: @bigdegenenergy

open Filter Matrix
open scoped BigOperators Classical Matrix Topology

namespace OMA.P_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1

open OMA.R_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4_R1

private def quadratic {ι : Type*} [Fintype ι] (Y : Matrix ι ι ℝ) (z : ι → ℝ) : ℝ :=
  z ⬝ᵥ (Y *ᵥ z)

private def degreeScale (n : ℕ) (p : ℝ) : ℝ := (n : ℝ) * p

private noncomputable def tolerance (n : ℕ) (p : ℝ) : ℝ :=
  degreeScale n p ^ (-(1 / 16) : ℝ)

private def restrictRows {n r : ℕ} (S : Finset (Fin n)) (U : Matrix (Fin n) (Fin r) ℝ) :
    Matrix S (Fin r) ℝ := fun i a => U i.1 a

private theorem large_degree (κ b : ℝ) (hκ : 0 < κ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ p : Set.Icc (0 : ℝ) 1,
      (n : ℝ) ^ (-1 + κ) ≤ (p : ℝ) → b < degreeScale n p := by
  have hT : Tendsto (fun n : ℕ => (n : ℝ) ^ κ) atTop atTop :=
    (tendsto_rpow_atTop hκ).comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hT.eventually (eventually_gt_atTop b))
  refine ⟨max 1 N, fun n hn p hp => ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  calc
    b < (n : ℝ) ^ κ := hN n ((le_max_right _ _).trans hn)
    _ = (n : ℝ) * (n : ℝ) ^ (-1 + κ) := by
      conv_lhs => rw [show κ = 1 + (-1 + κ) by ring, Real.rpow_add hn', Real.rpow_one]
    _ ≤ degreeScale n p := mul_le_mul_of_nonneg_left hp hn'.le

private theorem gram_quadratic {ι ρ : Type*} [Fintype ι] [Fintype ρ]
    (V : Matrix ι ρ ℝ) (a : ρ → ℝ) :
    quadratic (Vᵀ * V) a = ∑ i, (V *ᵥ a) i ^ 2 := by
  rw [quadratic, ← mulVec_mulVec, Matrix.dotProduct_transpose_mulVec]
  simp only [dotProduct, pow_two]

private theorem retained_energy {n r : ℕ} {U : Matrix (Fin n) (Fin r) ℝ}
    {S : Finset (Fin n)} (hGram : Uᵀ * U = 1)
    (hRows : ∀ i, (∑ b, U i b ^ 2) ≤ (r : ℝ) / n)
    (hRemoved : ((Sᶜ : Finset (Fin n)).card : ℝ) * ((r : ℝ) / n) ≤ 1 / 2)
    (a : Fin r → ℝ) :
    (a ⬝ᵥ a) / 2 ≤ quadratic ((restrictRows S U)ᵀ * restrictRows S U) a := by
  classical
  let v := U *ᵥ a
  have hAnorm : ∑ b, a b ^ 2 = a ⬝ᵥ a := by simp [dotProduct, pow_two]
  have haNonneg : 0 ≤ a ⬝ᵥ a := by
    rw [← hAnorm]
    exact Finset.sum_nonneg fun b _ => sq_nonneg (a b)
  have hTotal : (∑ i, v i ^ 2) = a ⬝ᵥ a := by
    rw [← gram_quadratic U, hGram, quadratic, one_mulVec]
  have hOne (i : Fin n) : v i ^ 2 ≤ (r : ℝ) / n * (a ⬝ᵥ a) := by
    calc
      v i ^ 2 ≤ (∑ b, U i b ^ 2) * ∑ b, a b ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (U i) a
      _ ≤ (r : ℝ) / n * (a ⬝ᵥ a) := by
        rw [hAnorm]
        exact mul_le_mul_of_nonneg_right (hRows i) haNonneg
  have hLoss : (∑ i ∈ Sᶜ, v i ^ 2) ≤ (a ⬝ᵥ a) / 2 := calc
    _ ≤ ∑ _i ∈ Sᶜ, (r : ℝ) / n * (a ⬝ᵥ a) := Finset.sum_le_sum fun i _ => hOne i
    _ = (((Sᶜ : Finset (Fin n)).card : ℝ) * ((r : ℝ) / n)) * (a ⬝ᵥ a) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    _ ≤ _ := by simpa only [div_eq_mul_inv, one_mul, mul_comm] using
      mul_le_mul_of_nonneg_right hRemoved haNonneg
  have hPart : (∑ i ∈ S, v i ^ 2) + (∑ i ∈ Sᶜ, v i ^ 2) = a ⬝ᵥ a :=
    (Finset.sum_add_sum_compl S _).trans hTotal
  rw [gram_quadratic]
  have hRet : (∑ i : S, ((restrictRows S U) *ᵥ a) i ^ 2) = ∑ i ∈ S, v i ^ 2 := by
    change (∑ i : S, v i.1 ^ 2) = _
    exact (Finset.sum_subtype S (fun _ => Iff.rfl) (fun i : Fin n => v i ^ 2)).symm
  rw [hRet]
  linarith

theorem result : H1 := by
  classical
  intro r κ hκ
  let C : ℝ := max 1 (4 * (r : ℝ) ^ 4)
  have hC : 1 ≤ C := le_max_left _ _
  have hCpos : 0 < C := by linarith
  obtain ⟨N, hN⟩ := large_degree κ (C ^ 16) hκ
  refine ⟨max 1 N, fun n hn p hp G U S h => ?_⟩
  obtain ⟨_, _, hGram, hRows, hRemoved, _⟩ := h
  have hd := hN n ((le_max_right _ _).trans hn) p hp
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hDpos : 0 < degreeScale n p := (pow_pos hCpos _).trans hd
  let t := tolerance n (p : ℝ)
  have ht : 0 ≤ t := Real.rpow_nonneg hDpos.le _
  have htc : t ≤ C⁻¹ := by
    have hh := Real.rpow_le_rpow_of_nonpos (pow_pos hCpos 16) hd.le
      (by norm_num : (-(1 / 16) : ℝ) ≤ 0)
    change t ≤ (C ^ (16 : ℕ)) ^ (-(1 / 16) : ℝ) at hh
    rw [← Real.rpow_natCast, ← Real.rpow_mul hCpos.le] at hh
    norm_num at hh
    simpa only [Real.rpow_neg_one] using hh
  have ht1 : t ≤ 1 := htc.trans (inv_le_one_of_one_le₀ hC)
  have ht6 : t ^ 6 ≤ t := by
    simpa only [pow_succ t 5, one_mul] using
      mul_le_mul_of_nonneg_right (pow_le_one₀ (n := 5) ht ht1) ht
  have hCt : C * t ≤ 1 := calc
    C * t ≤ C * C⁻¹ := mul_le_mul_of_nonneg_left htc hCpos.le
    _ = 1 := mul_inv_cancel₀ hCpos.ne'
  have hRt : 4 * (r : ℝ) ^ 4 * t ^ 6 ≤ 1 := calc
    _ ≤ 4 * (r : ℝ) ^ 4 * t := mul_le_mul_of_nonneg_left ht6 (by positivity)
    _ ≤ C * t := mul_le_mul_of_nonneg_right (le_max_right _ _) ht
    _ ≤ 1 := hCt
  apply retained_energy hGram hRows
  have hLoss := mul_le_mul_of_nonneg_right hRemoved (show 0 ≤ (r : ℝ) / n by positivity)
  change _ ≤ 2 * (r : ℝ) ^ 3 * n * t ^ 6 * ((r : ℝ) / n) at hLoss
  have hCancel : 2 * (r : ℝ) ^ 3 * n * t ^ 6 * ((r : ℝ) / n) =
      (4 * (r : ℝ) ^ 4 * t ^ 6) / 2 := by
    field_simp
    ring
  rw [hCancel] at hLoss
  linarith

end OMA.P_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1

theorem result : OMA.R_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4_R1.H1 :=
  OMA.P_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1.result

end Child0

namespace Child1

-- Credit: @jmillertasirio
open Matrix
open scoped MatrixOrder

theorem result : OMA.R_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4_R1.H2 := by
  intro n r S V h
  let A := Vᵀ * V
  have pos : A.PosDef := by
    apply posDef_iff_dotProduct_mulVec.mpr
    refine ⟨?_, fun a ha => ?_⟩
    · simpa [A, conjTranspose_eq_transpose_of_trivial] using
        (posSemidef_conjTranspose_mul_self V).isHermitian
    · have h0 : 0 ≤ a ⬝ᵥ a := Finset.sum_nonneg fun i _ => mul_self_nonneg (a i)
      have h1 := lt_of_le_of_ne h0 (Ne.symm (mt dotProduct_self_eq_zero.mp ha))
      rw [star_trivial]
      exact lt_of_lt_of_le (half_pos h1) (h a)
  -- Choose C so the inverse Gram matrix is C times its transpose.
  obtain ⟨D, hd⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp pos.inv.posSemidef.nonneg
  let C := Dᵀ
  have hc : C * Cᵀ = A⁻¹ := by
    simpa [C, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using hd.symm
  have hi : Cᵀ * (A * C) = 1 := by
    rw [mul_eq_one_comm, Matrix.mul_assoc, hc]
    exact A.mul_nonsing_inv (A.isUnit_iff_isUnit_det.mp pos.isUnit)
  have hu : IsUnit C := isUnit_of_mul_isUnit_right
    (show IsUnit (Cᵀ * A * C) by rw [Matrix.mul_assoc, hi]; exact isUnit_one)
  refine ⟨V*C, C, rfl, ?_, hu, ?_⟩
  · rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᵀ V C]
    exact hi
  · intro i j
    let x := fun l => C l j
    have q : x ⬝ᵥ (A *ᵥ x) = 1 := by
      change (Cᵀ * (A * C)) j j = 1
      rw [hi, one_apply_eq]
    have t : (x ⬝ᵥ x) / 2 ≤ 1 := (h x).trans q.le
    have u : C i j * C i j ≤ x ⬝ᵥ x := Finset.single_le_sum
      (f := fun l => x l * x l) (fun l _ => mul_self_nonneg _) (Finset.mem_univ i)
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

end Child1

namespace Child2

-- Credit: @bigdegenenergy

open Matrix
open scoped BigOperators Classical Matrix Matrix.Norms.Frobenius

namespace OMA.P_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4_R1_H3

private theorem matrix_norm_sq {ι ρ : Type*} [Fintype ι] [Fintype ρ]
    (X : Matrix ι ρ ℝ) : ‖X‖ ^ 2 = ∑ i, ∑ a, X i a ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt]
  · simp only [Real.norm_eq_abs, Real.rpow_two, sq_abs]
  · positivity

private theorem sum_sq_mul {ι : Type*} [Fintype ι]
    (f : ι → ℝ) : (∑ a, f a) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ a, f a ^ 2 := by
  simpa only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_one] using
    (sq_sum_le_card_mul_sum_sq : (∑ a ∈ (Finset.univ : Finset ι), f a) ^ 2 ≤
      ((Finset.univ : Finset ι).card : ℝ) * ∑ a ∈ (Finset.univ : Finset ι), f a ^ 2)

private theorem contraction_estimate {ι ρ : Type*} [Fintype ι] [Fintype ρ]
    (W X : Matrix ι ρ ℝ) (E : Matrix ι ι ℝ) (w s q : ℝ) (hw : 0 ≤ w) (hs : 0 ≤ s)
    (hW : ∀ i a, W i a ^ 2 ≤ w)
    (hE : ∀ z : ι → ℝ, (∑ i, (E *ᵥ z) i ^ 2) ≤ s * ∑ i, z i ^ 2)
    (hCov : ∀ i a b, (∑ j, E i j * (W j a * W j b)) ^ 2 ≤ q) :
    let L : Matrix ι ρ ℝ := fun i b => ∑ a,
      W i a * (E *ᵥ (fun j => X j a * W j b)) i
    let R : Matrix ι ρ ℝ := fun i b => ∑ a,
      X i a * ∑ j, E i j * (W j a * W j b)
    (∑ i, ∑ b, (L i b + R i b) ^ 2) ≤
      (2 * (Fintype.card ρ : ℝ) ^ 2 * (w ^ 2 * s + q)) * ∑ i, ∑ b, X i b ^ 2 := by
  let r : ℝ := Fintype.card ρ
  have hr : 0 ≤ r := Nat.cast_nonneg _
  dsimp only
  let l (i : ι) (a b : ρ) := W i a * (E *ᵥ (fun j => X j a * W j b)) i
  let c (i : ι) (a b : ρ) := X i a * ∑ j, E i j * (W j a * W j b)
  change (∑ i, ∑ b, ((∑ a, l i a b) + (∑ a, c i a b)) ^ 2) ≤
    2 * r ^ 2 * (w ^ 2 * s + q) * ∑ i, ∑ a, X i a ^ 2
  have hL (a b : ρ) : (∑ i, l i a b ^ 2) ≤ (w ^ 2 * s) * ∑ i, X i a ^ 2 := by
    let z : ι → ℝ := fun j => X j a * W j b
    have hz : (∑ i, z i ^ 2) ≤ w * ∑ i, X i a ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => by
        rw [show z i ^ 2 = X i a ^ 2 * W i b ^ 2 by simp [z, mul_pow],
          mul_comm w]
        exact mul_le_mul_of_nonneg_left (hW i b) (sq_nonneg _)
    calc
      _ ≤ w * ∑ i, (E *ᵥ z) i ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ => by
          change (W i a * (E *ᵥ z) i) ^ 2 ≤ w * (E *ᵥ z) i ^ 2
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right (hW i a) (sq_nonneg _)
      _ ≤ w * (s * (w * ∑ i, X i a ^ 2)) := by
        exact mul_le_mul_of_nonneg_left ((hE z).trans (mul_le_mul_of_nonneg_left hz hs)) hw
      _ = _ := by ring
  have hR (a b : ρ) : (∑ i, c i a b ^ 2) ≤ q * ∑ i, X i a ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      dsimp only [c]
      rw [mul_pow, mul_comm q]
      exact mul_le_mul_of_nonneg_left (hCov i a b) (sq_nonneg _)
  calc
    _ ≤ ∑ i, ∑ b, (2 * r) * ∑ a, (l i a b ^ 2 + c i a b ^ 2) := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun b _ => ?_
      have hAdd (v u : ℝ) : (v + u) ^ 2 ≤ 2 * (v ^ 2 + u ^ 2) := by
        nlinarith [sq_nonneg (v - u)]
      rw [Finset.sum_add_distrib]
      exact (hAdd _ _).trans (by
        rw [mul_assoc, mul_add r]
        exact mul_le_mul_of_nonneg_left
          (add_le_add (sum_sq_mul (fun a => l i a b)) (sum_sq_mul (fun a => c i a b)))
          (by norm_num : (0 : ℝ) ≤ 2))
    _ = (2 * r) * ∑ b, ∑ a, ∑ i, (l i a b ^ 2 + c i a b ^ 2) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
    _ ≤ (2 * r) * ∑ b : ρ, ∑ a : ρ, (w ^ 2 * s + q) * ∑ i, X i a ^ 2 := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ =>
        Finset.sum_le_sum fun a _ => ?_) (mul_nonneg (by norm_num) hr)
      rw [Finset.sum_add_distrib, add_mul]
      exact add_le_add (hL a b) (hR a b)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
      rw [Finset.sum_comm (f := fun (a : ρ) (i : ι) => X i a ^ 2)]
      dsimp [r]
      ring


open OMA.R_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4_R1

private def leftMul {ι ρ σ : Type*} [Fintype ρ] (M : Matrix ι ρ ℝ) :
    Matrix ρ σ ℝ →ₗ[ℝ] Matrix ι σ ℝ where
  toFun X := M * X
  map_add' _ _ := Matrix.mul_add _ _ _
  map_smul' _ _ := Matrix.mul_smul _ _ _

private def rightMul {ι ρ σ : Type*} [Fintype ρ] (M : Matrix ρ σ ℝ) :
    Matrix ι ρ ℝ →ₗ[ℝ] Matrix ι σ ℝ where
  toFun X := X * M
  map_add' _ _ := Matrix.add_mul _ _ _
  map_smul' _ _ := Matrix.smul_mul _ _ _

private noncomputable def tangent {ι ρ : Type*} [Fintype ρ] (W : Matrix ι ρ ℝ) :
    Matrix ι ρ ℝ →ₗ[ℝ] Matrix ι ι ℝ :=
  (leftMul W).comp (Matrix.transposeLinearEquiv ι ρ ℝ ℝ).toLinearMap +
    rightMul Wᵀ

private noncomputable def mask {ι : Type*} (A : Matrix ι ι ℝ) :
    Matrix ι ι ℝ →ₗ[ℝ] Matrix ι ι ℝ where
  toFun M := fun i j => A i j * M i j
  map_add' X Y := by ext i j; exact _root_.mul_add _ _ _
  map_smul' c X := by ext i j; exact mul_left_comm _ _ _

private noncomputable def masked {ι ρ : Type*} [Fintype ρ] (A : Matrix ι ι ℝ)
    (W : Matrix ι ρ ℝ) : Matrix ι ρ ℝ →ₗ[ℝ] Matrix ι ι ℝ :=
  (mask A).comp (tangent W)

private noncomputable def error {ι ρ : Type*} [Fintype ι] [Fintype ρ]
    (A : Matrix ι ι ℝ) (W : Matrix ι ρ ℝ) :
    Matrix ι ρ ℝ →ₗ[ℝ] Matrix ι ρ ℝ :=
  (rightMul W).comp (masked A W - tangent W)

private noncomputable def update {ι ρ : Type*} [Fintype ι] [Fintype ρ]
    (A : Matrix ι ι ℝ) (W : Matrix ι ρ ℝ) :
    Matrix ι ρ ℝ →ₗ[ℝ] Matrix ι ρ ℝ :=
  -error A W + (1 / 2 : ℝ) •
    (leftMul (W * Wᵀ)).comp (error A W)

private noncomputable def edge {n : ℕ} (G : SimpleGraph (Fin n)) (i j : Fin n) : ℝ :=
  if G.Adj i j then 1 else 0

private def degreeScale (n : ℕ) (p : ℝ) : ℝ := (n : ℝ) * p

private noncomputable def tolerance (n : ℕ) (p : ℝ) : ℝ :=
  degreeScale n p ^ (-(1 / 16) : ℝ)

private def restrictRows {n r : ℕ} (S : Finset (Fin n)) (U : Matrix (Fin n) (Fin r) ℝ) :
    Matrix S (Fin r) ℝ := fun i a => U i.1 a

private noncomputable def weights {n : ℕ} (G : SimpleGraph (Fin n)) (p : ℝ)
    (S : Finset (Fin n)) : Matrix S S ℝ := fun i j => edge G i.1 j.1 / p

private def Input {n r : ℕ} (G : SimpleGraph (Fin n)) (p : ℝ)
    (U : Matrix (Fin n) (Fin r) ℝ) (S : Finset (Fin n)) : Prop :=
  (∀ i, (G.degree i : ℝ) ≤ 2 * degreeScale n p) ∧
  (∀ z : Fin n → ℝ, (∑ i, (∑ j, (edge G i j - p) * z j) ^ 2) ≤
    degreeScale n p ^ (3 / 2 : ℝ) * ∑ j, z j ^ 2) ∧
  Uᵀ * U = 1 ∧
  (∀ i, (∑ a, U i a ^ 2) ≤ (r : ℝ) / n) ∧
  ((Sᶜ : Finset (Fin n)).card : ℝ) ≤ 2 * (r : ℝ) ^ 3 * n * tolerance n p ^ 6 ∧
  (∀ i ∈ S, ∀ a b, |(∑ j ∈ S, edge G i j * (U j a * U j b)) / p -
    (1 : Matrix (Fin r) (Fin r) ℝ) a b| ≤ (1 + (r : ℝ)) * tolerance n p)

private theorem error_split {ι ρ : Type*} [Fintype ι] [Fintype ρ]
    (W X : Matrix ι ρ ℝ) (A : Matrix ι ι ℝ) (i : ι) (b : ρ) :
    error A W X i b =
      (∑ a, W i a * ((fun j k => A j k - 1 : Matrix ι ι ℝ) *ᵥ
        (fun j => X j a * W j b)) i) +
      (∑ a, X i a * ∑ j, (A i j - 1) * (W j a * W j b)) := by
  let E : Matrix ι ι ℝ := fun j k => A j k - 1
  have hTan (k : ι) : tangent W X i k =
      ∑ a, (W i a * X k a + X i a * W k a) := by
    change (W * Xᵀ + X * Wᵀ) i k = _
    simp only [Matrix.add_apply, Matrix.mul_apply, transpose_apply, Finset.sum_add_distrib]
  have hEntry (k : ι) :
      (masked A W X - tangent W X) i k =
        ∑ a, E i k * (W i a * X k a + X i a * W k a) := by
    change A i k * tangent W X i k - tangent W X i k = _
    calc
      _ = E i k * tangent W X i k := by dsimp only [E]; ring
      _ = _ := by rw [hTan, Finset.mul_sum]
  change (∑ k, (masked A W X - tangent W X) i k * W k b) =
    (∑ a, W i a * (E *ᵥ (fun j => X j a * W j b)) i) +
      (∑ a, X i a * ∑ j, E i j * (W j a * W j b))
  simp only [hEntry, Finset.sum_mul]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

private theorem upper_update {ι ρ : Type*} [Fintype ι] [Fintype ρ] [DecidableEq ρ]
    (A : Matrix ι ι ℝ) (W X : Matrix ι ρ ℝ) (hGram : Wᵀ * W = 1) :
    ‖update A W X‖ ≤ (1 + (Fintype.card ρ : ℝ) / 2) * ‖error A W X‖ := by
  let B := error A W X
  let P := W * Wᵀ
  have hF : ‖W‖ ^ 2 = (Fintype.card ρ : ℝ) := by
    have hOne (a : ρ) : ∑ i, W i a ^ 2 = 1 := by
      simpa only [Matrix.mul_apply, transpose_apply, Matrix.one_apply_eq, pow_two] using
        congrFun (congrFun hGram a) a
    rw [matrix_norm_sq, Finset.sum_comm]
    simp only [hOne, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hP : ‖P‖ ≤ (Fintype.card ρ : ℝ) := calc
    _ ≤ ‖W‖ * ‖Wᵀ‖ := Matrix.frobenius_norm_mul W Wᵀ
    _ = _ := by rw [Matrix.frobenius_norm_transpose, ← pow_two, hF]
  change ‖-B + (1 / 2 : ℝ) • (P * B)‖ ≤ _
  calc
    _ ≤ ‖-B‖ + ‖(1 / 2 : ℝ) • (P * B)‖ := norm_add_le _ _
    _ = ‖B‖ + (1 / 2) * ‖P * B‖ := by
      rw [norm_neg, norm_smul]
      norm_num
    _ ≤ ‖B‖ + (1 / 2) * ((Fintype.card ρ : ℝ) * ‖B‖) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left
        ((Matrix.frobenius_norm_mul P B).trans (mul_le_mul_of_nonneg_right hP (norm_nonneg _)))
        (by norm_num : (0 : ℝ) ≤ 1 / 2))
    _ = _ := by ring


private theorem spectral_restriction {n : ℕ} (S : Finset (Fin n))
    (K : Matrix (Fin n) (Fin n) ℝ) (p L : ℝ) (hp : 0 < p)
    (hK : ∀ z : Fin n → ℝ, (∑ i, (K *ᵥ z) i ^ 2) ≤ L * ∑ i, z i ^ 2)
    (z : S → ℝ) :
    ∑ i : S, ((fun i j => K i.1 j.1 / p : Matrix S S ℝ) *ᵥ z) i ^ 2 ≤
      L / p ^ 2 * ∑ i : S, z i ^ 2 := by
  classical
  let v : Fin n → ℝ := fun i => if hi : i ∈ S then z ⟨i, hi⟩ else 0
  have hv (i : S) : v i.1 = z i := dif_pos i.2
  have hz (i : Fin n) (hi : i ∉ S) : v i = 0 := dif_neg hi
  have hRestrict (f : Fin n → ℝ) (h : ∀ i, i ∉ S → f i = 0) :
      (∑ i, f i) = ∑ i : S, f i.1 := by
    rw [← Finset.sum_subset (Finset.subset_univ S) (fun j _ hj => h j hj)]
    exact Finset.sum_subtype S (fun _ => Iff.rfl) f
  have hMul (i : S) :
      ((fun i j => K i.1 j.1 / p : Matrix S S ℝ) *ᵥ z) i = (K *ᵥ v) i.1 / p := by
    simp only [Matrix.mulVec, dotProduct]
    rw [hRestrict (fun j => K i.1 j * v j) (fun j hj => by simp [hz j hj]),
      Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by rw [hv j]; ring
  have hNorm : ∑ i, v i ^ 2 = ∑ i : S, z i ^ 2 := by
    rw [hRestrict (fun i => v i ^ 2) (fun i hi => by simp [hz i hi])]
    simp only [hv]
  have hSub : (∑ i : S, (K *ᵥ v) i.1 ^ 2) ≤ ∑ i, (K *ᵥ v) i ^ 2 := by
    rw [← Finset.sum_subtype S (fun _ => Iff.rfl) (fun i => (K *ᵥ v) i ^ 2)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      (fun _ _ _ => sq_nonneg _)
  simp only [hMul, div_pow, ← Finset.sum_div]
  apply (div_le_iff₀ (sq_pos_of_pos hp)).2
  calc
    _ ≤ _ := hSub.trans (hK v)
    _ = (L / p ^ 2 * ∑ i : S, z i ^ 2) * p ^ 2 := by
      rw [hNorm]
      field_simp <;> ring

private theorem transformed_row {n r : ℕ} {S : Finset (Fin n)}
    {U : Matrix (Fin n) (Fin r) ℝ} {W : Matrix S (Fin r) ℝ}
    {C : Matrix (Fin r) (Fin r) ℝ}
    (hW : W = restrictRows S U * C) (hc : ∀ a b, |C a b| ≤ 2)
    (hn : 0 < (n : ℝ)) (hRow : ∀ i, (∑ a, U i a ^ 2) ≤ (r : ℝ) / n)
    (i : S) (a : Fin r) :
    W i a ^ 2 ≤ 4 * (r : ℝ) ^ 2 / n := by
  have hcc : (∑ b, C b a ^ 2) ≤ 4 * (r : ℝ) := calc
    _ ≤ ∑ _b : Fin r, (4 : ℝ) := Finset.sum_le_sum fun b _ => by
      have hh := pow_le_pow_left₀ (abs_nonneg (C b a)) (hc b a) 2
      simpa only [sq_abs, show (2 : ℝ) ^ 2 = 4 by norm_num] using hh
    _ = _ := by simp [nsmul_eq_mul, mul_comm]
  rw [hW]
  change (∑ b, U i.1 b * C b a) ^ 2 ≤ _
  calc
    _ ≤ (∑ b, U i.1 b ^ 2) * ∑ b, C b a ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (U i.1) (fun b => C b a)
    _ ≤ ((r : ℝ) / n) * (4 * (r : ℝ)) :=
      mul_le_mul (hRow i.1) hcc (by positivity) (by positivity)
    _ = _ := by ring

private theorem normalized_moment {ι ρ : Type*} [Fintype ι] [Fintype ρ]
    (E : Matrix ι ι ℝ) (V W : Matrix ι ρ ℝ) (C : Matrix ρ ρ ℝ) (e : ℝ)
    (hW : W = V * C) (hc : ∀ a b, |C a b| ≤ 2) (he : 0 ≤ e)
    (hM : ∀ i a b, |∑ j, E i j * (V j a * V j b)| ≤ e)
    (i : ι) (a b : ρ) :
    |∑ j, E i j * (W j a * W j b)| ≤ 4 * (Fintype.card ρ : ℝ) ^ 2 * e := by
  have hExpansion : (∑ j, E i j * (W j a * W j b)) =
      ∑ c, ∑ d, (C c a * C d b) * ∑ j, E i j * (V j c * V j d) := by
    simp only [hW, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hExpansion]
  calc
    _ ≤ ∑ c, |∑ d, (C c a * C d b) * ∑ j, E i j * (V j c * V j d)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _c : ρ, ∑ _d : ρ, (4 * e) := by
      refine Finset.sum_le_sum fun c _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine Finset.sum_le_sum fun d _ => ?_
      simp only [abs_mul]
      have h4 : |C c a| * |C d b| ≤ 4 := by
        norm_num at ⊢
        exact (mul_le_mul (hc c a) (hc d b) (abs_nonneg _)
          (by norm_num : (0 : ℝ) ≤ 2)).trans (by norm_num)
      exact mul_le_mul h4 (hM i c d) (abs_nonneg _) (by norm_num)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring


private theorem original_moment {n r : ℕ} {S : Finset (Fin n)}
    {U : Matrix (Fin n) (Fin r) ℝ} {G : SimpleGraph (Fin n)} {p : ℝ}
    (h : Input G p U S) (hn : 0 < (n : ℝ)) (hp : 0 < p)
    (i : S) (a b : Fin r) :
    |∑ j : S, (weights G p S i j - 1) * (U j.1 a * U j.1 b)| ≤
      (1 + (r : ℝ)) * tolerance n p + 2 * (r : ℝ) ^ 4 * tolerance n p ^ 6 := by
  classical
  let f : Fin n → ℝ := fun j => U j a * U j b
  have hAll : (∑ j, f j) = (1 : Matrix (Fin r) (Fin r) ℝ) a b := by
    simpa only [f, Matrix.mul_apply, transpose_apply] using
      congrFun (congrFun h.2.2.1 a) b
  have hPart := (Finset.sum_add_sum_compl S f).trans hAll
  have hSum : (∑ j : S, (weights G p S i j - 1) * f j.1) =
      (∑ j ∈ S, edge G i.1 j * f j) / p - ∑ j ∈ S, f j := calc
    _ = ∑ j ∈ S, (edge G i.1 j / p - 1) * f j :=
      (Finset.sum_subtype S (fun _ => Iff.rfl) _).symm
    _ = _ := by
      simp only [sub_mul, one_mul, Finset.sum_sub_distrib, Finset.sum_div]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by ring
  have hf (j : Fin n) : |f j| ≤ (r : ℝ) / n := by
    have ha : U j a ^ 2 ≤ (r : ℝ) / n := (Finset.single_le_sum
        (fun c _ => sq_nonneg (U j c)) (Finset.mem_univ a)).trans (h.2.2.2.1 j)
    have hb : U j b ^ 2 ≤ (r : ℝ) / n := (Finset.single_le_sum
        (fun c _ => sq_nonneg (U j c)) (Finset.mem_univ b)).trans (h.2.2.2.1 j)
    change |U j a * U j b| ≤ _
    rw [abs_mul]
    nlinarith [sq_nonneg (|U j a| - |U j b|), sq_abs (U j a), sq_abs (U j b)]
  have hLoss : |∑ j ∈ Sᶜ, f j| ≤ 2 * (r : ℝ) ^ 4 * tolerance n p ^ 6 := calc
    _ ≤ ∑ j ∈ Sᶜ, |f j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ Sᶜ, (r : ℝ) / n := Finset.sum_le_sum fun j _ => hf j
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      calc
        _ ≤ (2 * (r : ℝ) ^ 3 * n * tolerance n p ^ 6) * ((r : ℝ) / n) :=
          mul_le_mul_of_nonneg_right h.2.2.2.2.1 (by positivity)
        _ = _ := by field_simp <;> ring
  change |∑ j : S, (weights G p S i j - 1) * f j.1| ≤ _
  rw [hSum]
  have hTerm : (∑ j ∈ S, edge G i.1 j * f j) / p - ∑ j ∈ S, f j =
      ((∑ j ∈ S, edge G i.1 j * f j) / p - (1 : Matrix (Fin r) (Fin r) ℝ) a b) +
      ∑ j ∈ Sᶜ, f j := by linarith only [hPart]
  rw [hTerm]
  exact (abs_add_le _ _).trans (add_le_add (h.2.2.2.2.2 i.1 i.2 a b) hLoss)

private theorem scale_tolerance (κ c : ℝ) (hκ : 0 < κ) (hc : 1 ≤ c) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ p : Set.Icc (0 : ℝ) 1,
      (n : ℝ) ^ (-1 + κ) ≤ (p : ℝ) → 0 < (n : ℝ) ∧ 0 < (p : ℝ) ∧
        0 < tolerance n p ∧ c * tolerance n p ≤ 1 := by
  have hT : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ κ) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hκ).comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (hT.eventually (Filter.eventually_gt_atTop (c ^ (16 : ℕ))))
  refine ⟨max 1 N, fun n hn p hp => ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hD : c ^ (16 : ℕ) < degreeScale n p := calc
    _ < (n : ℝ) ^ κ := hN n ((le_max_right _ _).trans hn)
    _ = (n : ℝ) * (n : ℝ) ^ (-1 + κ) := by
      conv_lhs => rw [show κ = 1 + (-1 + κ) by ring, Real.rpow_add hn', Real.rpow_one]
    _ ≤ _ := mul_le_mul_of_nonneg_left hp hn'.le
  have hcpos : 0 < c := by linarith
  have hDpos : 0 < degreeScale n p := (pow_pos hcpos _).trans hD
  have hp' : 0 < (p : ℝ) := by
    by_contra! hp'
    exact hDpos.not_ge (mul_nonpos_of_nonneg_of_nonpos hn'.le hp')
  refine ⟨hn', hp', Real.rpow_pos_of_pos hDpos _, ?_⟩
  have hh := Real.rpow_le_rpow_of_nonpos (pow_pos hcpos 16) hD.le
    (by norm_num : (-(1 / 16) : ℝ) ≤ 0)
  change tolerance n p ≤ (c ^ (16 : ℕ)) ^ (-(1 / 16) : ℝ) at hh
  rw [← Real.rpow_natCast, ← Real.rpow_mul hcpos.le] at hh
  norm_num at hh
  have ht : tolerance n p ≤ c⁻¹ := by simpa only [Real.rpow_neg_one] using hh
  exact (mul_le_mul_of_nonneg_left ht hcpos.le).trans_eq (mul_inv_cancel₀ hcpos.ne')

set_option maxHeartbeats 1000000 in
theorem result : H3 := by
  classical
  intro r κ hκ
  let R : ℝ := r
  let C₀ : ℝ := 4 * R ^ 2 * (1 + R + 2 * R ^ 4)
  let c : ℝ := 1 + 4 * (1 + R / 2) * R * C₀
  have hR : 0 ≤ R := Nat.cast_nonneg _
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀]; positivity
  have hc : 1 ≤ c := le_add_of_nonneg_right (by positivity)
  obtain ⟨N, hN⟩ := scale_tolerance κ c hκ hc
  refine ⟨N, fun n hn p hp G U S h W C hW X => ?_⟩
  obtain ⟨hn', hp', ht, hct⟩ := hN n hn p hp
  let t := tolerance n (p : ℝ)
  let D := degreeScale n (p : ℝ)
  let A := weights G (p : ℝ) S
  let E : Matrix S S ℝ := fun i j => A i j - 1
  let K : Matrix (Fin n) (Fin n) ℝ := fun i j => edge G i j - p
  have hD : 0 < D := mul_pos hn' hp'
  have ht1 : t ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right hc ht.le
    linarith
  have htPow (k : ℕ) : t ^ (k + 1) ≤ t := by
    simpa only [pow_succ, one_mul] using
      mul_le_mul_of_nonneg_right (pow_le_one₀ (n := k) ht.le ht1) ht.le
  have hE : E = fun i j => K i.1 j.1 / p := by
    ext i j
    change edge G i.1 j.1 / (p : ℝ) - 1 = (edge G i.1 j.1 - p) / (p : ℝ)
    field_simp
  have hSpect : ∀ z : S → ℝ, (∑ i, (E *ᵥ z) i ^ 2) ≤
      (D ^ (3 / 2 : ℝ) / (p : ℝ) ^ 2) * ∑ i, z i ^ 2 := by
    rw [hE]
    exact spectral_restriction S K p _ hp' h.2.1
  have hMoment (i : S) (a b : Fin r) :
      (∑ j : S, E i j * (W j a * W j b)) ^ 2 ≤ (C₀ * t) ^ 2 := by
    have hAbs := normalized_moment E (restrictRows S U) W C
      ((1 + R) * t + 2 * R ^ 4 * t ^ 6) hW.1 hW.2.2.2
      (by positivity) (original_moment h hn' hp') i a b
    have hT : (1 + R) * t + 2 * R ^ 4 * t ^ 6 ≤ (1 + R + 2 * R ^ 4) * t := calc
      _ ≤ (1 + R) * t + (2 * R ^ 4) * t := add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (htPow 5) (by positivity))
      _ = _ := by ring
    have hL := hAbs.trans (mul_le_mul_of_nonneg_left hT (by positivity))
    have hL' : |∑ j : S, E i j * (W j a * W j b)| ≤ C₀ * t := by
      exact hL.trans_eq (by simp only [C₀, Fintype.card_fin]; ring)
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hL' 2
  have hSq : (D * t ^ 4) ^ 2 = D ^ (3 / 2 : ℝ) := by
    dsimp [t, tolerance]
    change (D * (D ^ (-(1 / 16) : ℝ)) ^ (4 : ℕ)) ^ (2 : ℕ) = _
    rw [mul_pow, ← pow_mul, ← Real.rpow_mul_natCast hD.le, ← Real.rpow_natCast D,
      ← Real.rpow_add hD]
    congr 1
    norm_num
  have hFactor : (4 * R ^ 2 / n) ^ 2 * (D ^ (3 / 2 : ℝ) / (p : ℝ) ^ 2) ≤
      (C₀ * t) ^ 2 := by
    rw [← hSq]
    have hId : (4 * R ^ 2 / n) ^ 2 * ((D * t ^ 4) ^ 2 / (p : ℝ) ^ 2) =
        (4 * R ^ 2 * t ^ 4) ^ 2 := by
      dsimp [D, degreeScale]
      field_simp <;> ring
    rw [hId]
    have hCbase : 4 * R ^ 2 ≤ C₀ := by
      unfold C₀
      have hFac : (1 : ℝ) ≤ 1 + R + 2 * R ^ 4 := by linarith [pow_nonneg hR 4]
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hFac (show 0 ≤ 4 * R ^ 2 by positivity)
    apply pow_le_pow_left₀ (by positivity) _ 2
    exact (mul_le_mul_of_nonneg_left (htPow 3) (show 0 ≤ 4 * R ^ 2 by positivity)).trans
      (mul_le_mul_of_nonneg_right hCbase ht.le)
  have hEstimate := contraction_estimate W X E (4 * R ^ 2 / n)
    (D ^ (3 / 2 : ℝ) / (p : ℝ) ^ 2) ((C₀ * t) ^ 2) (by positivity) (by positivity)
    (transformed_row hW.1 hW.2.2.2 hn' h.2.2.2.1) hSpect hMoment
  have hError : ‖error A W X‖ ≤ (2 * R * C₀ * t) * ‖X‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    have hPoint (i : S) (b : Fin r) : error A W X i b =
        (∑ a, W i a * (E *ᵥ (fun j => X j a * W j b)) i) +
        (∑ a, X i a * ∑ j, E i j * (W j a * W j b)) := error_split W X A i b
    calc
      _ ≤ (2 * R ^ 2 *
          ((4 * R ^ 2 / n) ^ 2 * (D ^ (3 / 2 : ℝ) / (p : ℝ) ^ 2) + (C₀ * t) ^ 2)) * ‖X‖ ^ 2 := by
        rw [matrix_norm_sq, matrix_norm_sq]
        simpa only [Fintype.card_fin, R, hPoint] using hEstimate
      _ ≤ (2 * R ^ 2 * ((C₀ * t) ^ 2 + (C₀ * t) ^ 2)) * ‖X‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (add_le_add hFactor le_rfl) (by positivity)) (sq_nonneg _)
      _ = _ := by ring
  have hSmall : (1 + R / 2) * (2 * R * C₀ * t) ≤ 1 / 2 := by
    change c * t ≤ 1 at hct
    dsimp [c] at hct
    nlinarith only [hct, ht.le]
  change ‖update A W X‖ ≤ _
  calc
    _ ≤ (1 + R / 2) * ‖error A W X‖ := by
      simpa only [Fintype.card_fin] using upper_update A W X hW.2.1
    _ ≤ ((1 + R / 2) * (2 * R * C₀ * t)) * ‖X‖ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hError (by positivity)
    _ ≤ (1 / 2 : ℝ) * ‖X‖ := mul_le_mul_of_nonneg_right hSmall (norm_nonneg X)
    _ = _ := by ring

end OMA.P_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4_R1_H3

theorem result : OMA.R_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4_R1.H3 :=
  OMA.P_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4_R1_H3.result

end Child2

namespace Child3

-- Credit: @bigdegenenergy

open Matrix Filter
open scoped BigOperators Classical Matrix.Norms.Frobenius Topology

namespace OMA.P_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4

private def energy {ι : Type*} [Fintype ι] (v : ι → ℝ) : ℝ :=
  ∑ i, v i ^ 2

private noncomputable def size {ι : Type*} [Fintype ι] (v : ι → ℝ) : ℝ :=
  Real.sqrt (energy v)

private theorem energy_nonneg {ι : Type*} [Fintype ι] (v : ι → ℝ) : 0 ≤ energy v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem size_nonneg {ι : Type*} [Fintype ι] (v : ι → ℝ) : 0 ≤ size v :=
  Real.sqrt_nonneg _

private theorem size_sq {ι : Type*} [Fintype ι] (v : ι → ℝ) : size v ^ 2 = energy v :=
  Real.sq_sqrt (energy_nonneg v)

private theorem size_le_of_sq {ι : Type*} [Fintype ι] (v : ι → ℝ) {b : ℝ}
    (hb : 0 ≤ b) (h : energy v ≤ b ^ 2) : size v ≤ b := by
  nlinarith only [size_sq v, size_nonneg v, hb, h]

private theorem fnorm_sq {ι ρ : Type*} [Fintype ι] [Fintype ρ] (M : Matrix ι ρ ℝ) :
    ‖M‖ ^ 2 = ∑ a, energy (fun i => M i a) := by
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp_rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  exact Finset.sum_comm

private theorem norm_col {ι ρ : Type*} [Fintype ι] [Fintype ρ] (M : Matrix ι ρ ℝ) (a : ρ) :
    size (fun i => M i a) ≤ ‖M‖ := by
  apply size_le_of_sq _ (norm_nonneg _)
  rw [fnorm_sq]
  exact Finset.single_le_sum (fun b _ => energy_nonneg (fun i => M i b)) (Finset.mem_univ a)

private theorem norm_cols {ι : Type*} [Fintype ι] {r : ℕ} (M : Matrix ι (Fin r) ℝ)
    {b : ℝ} (hb : 0 ≤ b) (h : ∀ a, size (fun i => M i a) ≤ b) :
    ‖M‖ ≤ ((r : ℝ) + 1) * b := by
  have hs : ‖M‖ ^ 2 ≤ (r : ℝ) * b ^ 2 := by
    rw [fnorm_sq]
    calc
      _ ≤ ∑ _a : Fin r, b ^ 2 := Finset.sum_le_sum fun a _ => by
        rw [← size_sq]
        nlinarith only [h a, size_nonneg (fun i => M i a), hb]
      _ = _ := by simp
  have hr : (r : ℝ) ≤ ((r : ℝ) + 1) ^ 2 := by nlinarith [sq_nonneg (r : ℝ)]
  have hs' : ‖M‖ ^ 2 ≤ (((r : ℝ) + 1) * b) ^ 2 := by
    calc
      _ ≤ (r : ℝ) * b ^ 2 := hs
      _ ≤ ((r : ℝ) + 1) ^ 2 * b ^ 2 := mul_le_mul_of_nonneg_right hr (sq_nonneg _)
      _ = _ := by ring
  nlinarith only [hs', norm_nonneg M, (show 0 ≤ ((r : ℝ) + 1) * b by positivity)]

private theorem size_bound {ι : Type*} [Fintype ι] {u v : ι → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ i, |u i| ≤ c * |v i|) : size u ≤ c * size v := by
  apply size_le_of_sq _ (by positivity [size_nonneg v])
  rw [mul_pow, size_sq, energy, energy, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hh := h i
  have hsq := mul_self_le_mul_self (abs_nonneg (u i)) hh
  simpa only [mul_pow, sq_abs, ← pow_two] using hsq

private theorem dot_bound {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    |u ⬝ᵥ v| ≤ size u * size v := by
  change |∑ i, u i * v i| ≤ _
  have hh := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  have hs : |∑ i, u i * v i| ^ 2 ≤ (size u * size v) ^ 2 := by
    rwa [sq_abs, mul_pow, size_sq, size_sq]
  nlinarith only [hs, abs_nonneg (∑ i, u i * v i), mul_nonneg (size_nonneg u) (size_nonneg v)]

private theorem fnorm_bound {ι ρ : Type*} [Fintype ι] [Fintype ρ]
    {M N : Matrix ι ρ ℝ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ i a, |M i a| ≤ c * |N i a|) :
    ‖M‖ ≤ c * ‖N‖ := by
  have hh : ‖M‖ ^ 2 ≤ (c * ‖N‖) ^ 2 := by
    rw [fnorm_sq M, mul_pow, fnorm_sq N, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro a _
    have he := size_bound hc (fun i => h i a)
    have hsq := mul_self_le_mul_self (size_nonneg (fun i => M i a)) he
    simpa only [← pow_two, mul_pow, size_sq] using hsq
  nlinarith only [hh, norm_nonneg M, mul_nonneg hc (norm_nonneg N)]

private theorem abs_sum_bound {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (h : ∀ i ∈ s, |f i| ≤ g i) : |∑ i ∈ s, f i| ≤ ∑ i ∈ s, g i :=
  (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum h)

private theorem norm_W {ι : Type*} [Fintype ι] {r : ℕ} (W : Matrix ι (Fin r) ℝ)
    (hW : Wᵀ * W = 1) : ‖W‖ ≤ (r : ℝ) + 1 := by
  have hcol (a : Fin r) : energy (fun i => W i a) = 1 := by
    have ha := congr_fun (congr_fun hW a) a
    simpa only [Matrix.mul_apply, transpose_apply, Matrix.one_apply_eq, energy, pow_two] using ha
  have hs : ‖W‖ ^ 2 = (r : ℝ) := by rw [fnorm_sq]; simp [hcol]
  nlinarith only [hs, norm_nonneg W, sq_nonneg (r : ℝ)]


private def center {ι : Type*} (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  fun i j => A i j - 1

private def tan {ι ρ : Type*} [Fintype ρ] (W X : Matrix ι ρ ℝ) : Matrix ι ι ℝ :=
  W * Xᵀ + X * Wᵀ

private def mkMask {ι : Type*} (A M : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  fun i j => A i j * M i j

private def qform {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (z : ι → ℝ) : ℝ :=
  z ⬝ᵥ (M *ᵥ z)

private def err {ι ρ : Type*} [Fintype ι] [Fintype ρ]
    (A : Matrix ι ι ℝ) (W X : Matrix ι ρ ℝ) : Matrix ι ρ ℝ :=
  mkMask (center A) (tan W X) * W

private noncomputable def step {ι ρ : Type*} [Fintype ι] [Fintype ρ]
    (A : Matrix ι ι ℝ) (W X : Matrix ι ρ ℝ) : Matrix ι ρ ℝ :=
  -err A W X + (1 / 2 : ℝ) • ((W * Wᵀ) * err A W X)

private theorem abs_product_bound {ι ρ σ : Type*} [Fintype ρ]
    (M : Matrix ι ρ ℝ) (Y : Matrix ρ σ ℝ) {b : ℝ} (_hb : 0 ≤ b)
    (h : ∀ j a, |Y j a| ≤ b) (i : ι) (a : σ) :
    |(M * Y) i a| ≤ (∑ j, |M i j|) * b := by
  rw [Matrix.mul_apply, Finset.sum_mul]
  apply abs_sum_bound
  intro j _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h j a) (abs_nonneg _)

private theorem tan_entry {ι ρ : Type*} [Fintype ρ] (W X : Matrix ι ρ ℝ)
    {w x : ℝ} (hw : 0 ≤ w) (hW : ∀ i a, |W i a| ≤ w)
    (hX : ∀ i a, |X i a| ≤ x) (i j : ι) :
    |tan W X i j| ≤ 2 * (Fintype.card ρ : ℝ) * w * x := by
  classical
  unfold tan
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
  calc
    _ ≤ |∑ a, W i a * X j a| + |∑ a, X i a * W j a| := abs_add_le _ _
    _ ≤ (∑ _a : ρ, w * x) + (∑ _a : ρ, w * x) := by
      apply add_le_add <;> apply abs_sum_bound <;> intro a _
      · rw [abs_mul]
        exact mul_le_mul (hW i a) (hX j a) (abs_nonneg _) hw
      · rw [abs_mul, mul_comm (|X i a|)]
        exact mul_le_mul (hW j a) (hX i a) (abs_nonneg _) hw
    _ = _ := by simp; ring

private theorem err_entries {ι ρ : Type*} [Fintype ι] [Fintype ρ]
    (A : Matrix ι ι ℝ) (W X : Matrix ι ρ ℝ) (i : ι) (a : ρ) :
    err A W X i a =
      (∑ b, (∑ j, center A i j * (W j b * W j a)) * X i b) +
      ∑ b, W i b * ((center A) *ᵥ (fun j => W j a * X j b)) i := by
  change (∑ j, center A i j * ((∑ b, W i b * X j b) + (∑ b, X i b * W j b)) * W j a) = _
  simp only [Matrix.mulVec, dotProduct]
  simp_rw [mul_add, add_mul, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun j b => (center A i j * (W i b * X j b)) * W j a)]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun j b => (center A i j * (X i b * W j b)) * W j a)]
  rw [add_comm]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro b _ <;>
    apply Finset.sum_congr rfl <;> intro j _ <;> ring

private theorem err_norm {ι : Type*} [Fintype ι] {r : ℕ}
    (A : Matrix ι ι ℝ) (W X : Matrix ι (Fin r) ℝ) {w e d : ℝ}
    (hw : 0 ≤ w) (he : 0 ≤ e) (hd : 0 ≤ d)
    (hW : ∀ i a, |W i a| ≤ w)
    (hCov : ∀ i a b, |∑ j, center A i j * (W j b * W j a)| ≤ e)
    (hSpec : ∀ z, size (center A *ᵥ z) ≤ d * size z) :
    ‖err A W X‖ ≤ ((r : ℝ) + 1) ^ 2 * (e + w ^ 2 * d) * ‖X‖ := by
  let F (b : Fin r) : Matrix ι (Fin r) ℝ :=
    fun i a => (∑ j, center A i j * (W j b * W j a)) * X i b
  let J (b : Fin r) : Matrix ι (Fin r) ℝ :=
    fun i a => W i b * ((center A) *ᵥ (fun j => W j a * X j b)) i
  have hErr : err A W X = ∑ b, (F b + J b) := by
    ext i a
    rw [Matrix.sum_apply]
    change err A W X i a = ∑ b, (F b i a + J b i a)
    rw [Finset.sum_add_distrib]
    exact err_entries A W X i a
  have hF (b : Fin r) : ‖F b‖ ≤ ((r : ℝ) + 1) * (e * ‖X‖) := by
    apply norm_cols _ (by positivity)
    intro a
    calc
      _ ≤ e * size (fun i => X i b) := size_bound he fun i => by
        rw [show F b i a = _ from rfl, abs_mul]
        exact mul_le_mul_of_nonneg_right (hCov i a b) (abs_nonneg _)
      _ ≤ e * ‖X‖ := mul_le_mul_of_nonneg_left (norm_col X b) he
  have hJ (b : Fin r) : ‖J b‖ ≤ ((r : ℝ) + 1) * (w ^ 2 * d * ‖X‖) := by
    apply norm_cols _ (by positivity)
    intro a
    let z : ι → ℝ := fun i => W i a * X i b
    have hz : size z ≤ w * ‖X‖ := by
      refine (size_bound hw (v := fun i => X i b) ?_).trans
        (mul_le_mul_of_nonneg_left (norm_col X b) hw)
      intro i
      exact (abs_mul _ _).le.trans (mul_le_mul_of_nonneg_right (hW i a) (abs_nonneg _))
    calc
      _ ≤ w * size (center A *ᵥ z) := size_bound hw fun i => by
        change |W i b * (center A *ᵥ z) i| ≤ _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hW i b) (abs_nonneg _)
      _ ≤ w * (d * size z) := mul_le_mul_of_nonneg_left (hSpec z) hw
      _ ≤ w * (d * (w * ‖X‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz hd) hw
      _ = _ := by ring
  rw [hErr]
  calc
    _ ≤ ∑ b, ‖F b + J b‖ := norm_sum_le _ _
    _ ≤ ∑ _b : Fin r, (((r : ℝ) + 1) * (e * ‖X‖) +
        ((r : ℝ) + 1) * (w ^ 2 * d * ‖X‖)) :=
      Finset.sum_le_sum fun b _ => (norm_add_le _ _).trans (add_le_add (hF b) (hJ b))
    _ ≤ _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hh := mul_le_mul_of_nonneg_right
        (show (r : ℝ) ≤ (r : ℝ) + 1 by linarith) (show 0 ≤ e + w ^ 2 * d by positivity)
      nlinarith only [mul_le_mul_of_nonneg_right hh
        (show 0 ≤ ((r : ℝ) + 1) * ‖X‖ by positivity)]

private theorem step_norm {ι : Type*} [Fintype ι] {r : ℕ}
    (A : Matrix ι ι ℝ) (W X : Matrix ι (Fin r) ℝ) (hW : Wᵀ * W = 1) :
    ‖step A W X‖ ≤ (1 + ((r : ℝ) + 1) ^ 2) * ‖err A W X‖ := by
  have hP := frobenius_norm_mul W Wᵀ
  rw [frobenius_norm_transpose] at hP
  have hWW := mul_le_mul (norm_W W hW) (norm_W W hW) (norm_nonneg _) (by positivity)
  have hQ : ‖W * Wᵀ‖ ≤ ((r : ℝ) + 1) ^ 2 := hP.trans (by simpa only [pow_two] using hWW)
  have hM := (frobenius_norm_mul (W * Wᵀ) (err A W X)).trans
    (mul_le_mul_of_nonneg_right hQ (norm_nonneg _))
  unfold step
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg, norm_smul]
  norm_num
  nlinarith only [hM, norm_nonneg ((W * Wᵀ) * err A W X)]


private theorem step_entry {ι : Type*} [Fintype ι] {r : ℕ}
    (A : Matrix ι ι ℝ) (W X : Matrix ι (Fin r) ℝ)
    {N B s x : ℝ} (_hN : 0 ≤ N) (hB : 0 ≤ B) (hs : 0 ≤ s) (hx : 0 ≤ x)
    (hscale : N * s ^ 2 = 1) (hcard : (Fintype.card ι : ℝ) ≤ N)
    (hA : ∀ i, (∑ j, |center A i j|) ≤ 3 * N)
    (hW : ∀ i a, |W i a| ≤ B * s) (hX : ∀ i a, |X i a| ≤ x * s)
    (i : ι) (a : Fin r) :
    |step A W X i a| ≤ ((1 + (r : ℝ) * B ^ 2) * (6 * (r : ℝ) * B ^ 2)) * x * s := by
  have hTan (i j : ι) : |tan W X i j| ≤ 2 * (r : ℝ) * (B * s) * (x * s) := by
    simpa only [Fintype.card_fin] using tan_entry W X (by positivity) hW hX i j
  have hE (i : ι) (a : Fin r) : |err A W X i a| ≤ (6 * (r : ℝ) * B ^ 2) * x * s := by
    unfold err
    rw [Matrix.mul_apply]
    calc
      _ ≤ ∑ j, |center A i j| * (2 * (r : ℝ) * (B * s) * (x * s) * (B * s)) := by
        apply abs_sum_bound
        intro j _
        simp only [mkMask, abs_mul]
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (hTan i j) (hW j a) (abs_nonneg _) (by positivity)) (abs_nonneg _)
      _ = (∑ j, |center A i j|) * _ := (Finset.sum_mul _ _ _).symm
      _ ≤ (3 * N) * _ := mul_le_mul_of_nonneg_right (hA i) (by positivity)
      _ = _ := by linear_combination (6 * (r : ℝ) * B ^ 2 * x * s) * hscale
  have hP (i j : ι) : |(W * Wᵀ) i j| ≤ (r : ℝ) * (B * s) ^ 2 := by
    rw [Matrix.mul_apply]
    calc
      _ ≤ ∑ _b : Fin r, (B * s) ^ 2 := by
        apply abs_sum_bound
        intro b _
        rw [transpose_apply, abs_mul, pow_two]
        exact mul_le_mul (hW i b) (hW j b) (abs_nonneg _) (by positivity)
      _ = _ := by simp
  have hPsum (i : ι) : (∑ j, |(W * Wᵀ) i j|) ≤ (r : ℝ) * B ^ 2 := by
    calc
      _ ≤ ∑ _j : ι, (r : ℝ) * (B * s) ^ 2 := Finset.sum_le_sum fun j _ => hP i j
      _ = (Fintype.card ι : ℝ) * ((r : ℝ) * (B * s) ^ 2) := by simp
      _ ≤ N * ((r : ℝ) * (B * s) ^ 2) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = _ := by linear_combination ((r : ℝ) * B ^ 2) * hscale
  let b := 6 * (r : ℝ) * B ^ 2 * x * s
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hPE := (abs_product_bound (W * Wᵀ) (err A W X) hb hE i a).trans
    (mul_le_mul_of_nonneg_right (hPsum i) hb)
  change |-(err A W X i a) + (1 / 2 : ℝ) * ((W * Wᵀ) * err A W X) i a| ≤ _
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hh := add_le_add (hE i a) (mul_le_mul_of_nonneg_left hPE (by norm_num : (0 : ℝ) ≤ 1 / 2))
  exact hh.trans (by
    change b + 1 / 2 * ((r : ℝ) * B ^ 2 * b) ≤ _
    nlinarith only [mul_nonneg (show 0 ≤ (r : ℝ) * B ^ 2 by positivity) hb])

private theorem weighted_pair {ι : Type*} [Fintype ι] (E : Matrix ι ι ℝ) {d : ℝ}
    (hd : 0 ≤ d) (hE : ∀ z, size (E *ᵥ z) ≤ d * size z)
    (u v z : ι → ℝ) {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hu : ∀ i, |u i| ≤ b) (hv : ∀ i, |v i| ≤ c) :
    |(fun i => z i * u i) ⬝ᵥ (E *ᵥ (fun i => z i * v i))| ≤ b * c * d * energy z := by
  let f : ι → ℝ := fun i => z i * u i
  let g : ι → ℝ := fun i => z i * v i
  have hf : size f ≤ b * size z := size_bound hb fun i => by
    rw [show f i = z i * u i from rfl, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hu i) (abs_nonneg _)
  have hg : size g ≤ c * size z := size_bound hc fun i => by
    rw [show g i = z i * v i from rfl, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hv i) (abs_nonneg _)
  change |f ⬝ᵥ (E *ᵥ g)| ≤ _
  calc
    _ ≤ size f * size (E *ᵥ g) := dot_bound _ _
    _ ≤ (b * size z) * (d * (c * size z)) :=
      mul_le_mul hf ((hE g).trans (mul_le_mul_of_nonneg_left hg hd)) (size_nonneg _)
        (mul_nonneg hb (size_nonneg _))
    _ = _ := by rw [← size_sq]; ring

private theorem qform_expand {ι ρ : Type*} [Fintype ι] [Fintype ρ]
    (E : Matrix ι ι ℝ) (W X : Matrix ι ρ ℝ) (z : ι → ℝ) :
    qform (mkMask E (tan W X)) z =
      ∑ a, (((fun i => z i * W i a) ⬝ᵥ (E *ᵥ fun j => z j * X j a)) +
        ((fun i => z i * X i a) ⬝ᵥ (E *ᵥ fun j => z j * W j a))) := by
  change (∑ i, z i * ∑ j, (E i j * ((∑ a, W i a * X j a) +
    (∑ a, X i a * W j a))) * z j) = _
  simp only [Matrix.mulVec, dotProduct]
  simp_rw [mul_add, add_mul, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
  simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  have hswap (f : ι → ι → ρ → ℝ) :
      (∑ i, ∑ j, ∑ a, f i j a) = ∑ a, ∑ i, ∑ j, f i j a := by
    calc
      _ = ∑ i, ∑ a, ∑ j, f i j a := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  congr 1 <;> rw [hswap] <;>
    apply Finset.sum_congr rfl <;> intro a _ <;>
    apply Finset.sum_congr rfl <;> intro i _ <;>
    apply Finset.sum_congr rfl <;> intro j _ <;> ring

private theorem qform_center {ι ρ : Type*} [Fintype ι] [Fintype ρ]
    (A : Matrix ι ι ℝ) (W X : Matrix ι ρ ℝ) (z : ι → ℝ) (hz : Wᵀ *ᵥ z = 0) :
    qform (mkMask A (tan W X)) z = qform (mkMask (center A) (tan W X)) z := by
  have hMask : mkMask A (tan W X) = mkMask (center A) (tan W X) + tan W X := by
    ext i j
    simp only [mkMask, center, Matrix.add_apply]
    ring
  have hTan : qform (tan W X) z = 0 := by
    simp only [qform, tan, add_mulVec, ← mulVec_mulVec, hz, mulVec_zero, add_zero]
    rw [← Matrix.dotProduct_transpose_mulVec, hz, dotProduct_zero]
  rw [hMask]
  simp only [qform, add_mulVec, dotProduct_add] at *
  rw [hTan, add_zero]

private theorem prefix_bound {ι : Type*} [Fintype ι] {r : ℕ}
    (A : Matrix ι ι ℝ) (W X : Matrix ι (Fin r) ℝ) {b c d : ℝ}
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hW : ∀ i a, |W i a| ≤ b) (hX : ∀ i a, |X i a| ≤ c)
    (hE : ∀ z, size (center A *ᵥ z) ≤ d * size z)
    (z : ι → ℝ) (hz : Wᵀ *ᵥ z = 0) :
    qform (mkMask A (tan W X)) z ≤ 2 * (r : ℝ) * b * c * d * energy z := by
  rw [qform_center A W X z hz, qform_expand, Finset.sum_add_distrib]
  calc
    _ ≤ (∑ _a : Fin r, b * c * d * energy z) + (∑ _a : Fin r, c * b * d * energy z) := by
      apply add_le_add <;> apply Finset.sum_le_sum <;> intro a _
      · exact (le_abs_self _).trans (weighted_pair _ hd hE _ _ z hb hc (hW · a) (hX · a))
      · exact (le_abs_self _).trans (weighted_pair _ hd hE _ _ z hc hb (hX · a) (hW · a))
    _ = _ := by simp; ring

private theorem matrix_quad {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (z : ι → ℝ) :
    qform M z ≤ ‖M‖ * energy z := by
  have hMv : size (M *ᵥ z) ≤ ‖M‖ * size z := by
    have he : M * replicateCol Unit z = replicateCol Unit (M *ᵥ z) := by
      ext i j
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    have hh := frobenius_norm_mul M (replicateCol Unit z)
    rw [he, frobenius_norm_replicateCol, frobenius_norm_replicateCol] at hh
    simpa [PiLp.norm_eq_of_L2, size, energy, Real.norm_eq_abs, sq_abs] using hh
  calc
    _ ≤ |qform M z| := le_abs_self _
    _ ≤ size z * size (M *ᵥ z) := dot_bound _ _
    _ ≤ size z * (‖M‖ * size z) := mul_le_mul_of_nonneg_left hMv (size_nonneg _)
    _ = _ := by rw [← size_sq]; ring

private theorem masked_quad {ι : Type*} [Fintype ι] {r : ℕ}
    (A : Matrix ι ι ℝ) (W X : Matrix ι (Fin r) ℝ) (hW : Wᵀ * W = 1)
    {N : ℝ} (hN : 0 ≤ N) (hA : ∀ i j, |A i j| ≤ N) (z : ι → ℝ) :
    qform (mkMask A (tan W X)) z ≤ (2 * N * ((r : ℝ) + 1)) * ‖X‖ * energy z := by
  have hMask : ‖mkMask A (tan W X)‖ ≤ N * ‖tan W X‖ :=
    fnorm_bound hN fun i j => by
      change |A i j * tan W X i j| ≤ _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hA i j) (abs_nonneg _)
  have hTan : ‖tan W X‖ ≤ 2 * ((r : ℝ) + 1) * ‖X‖ := by
    have h₁ := frobenius_norm_mul W Xᵀ
    have h₂ := frobenius_norm_mul X Wᵀ
    rw [frobenius_norm_transpose] at h₁ h₂
    have hh := add_le_add (h₁.trans (mul_le_mul_of_nonneg_right (norm_W W hW) (norm_nonneg _)))
      (h₂.trans (mul_le_mul_of_nonneg_left (norm_W W hW) (norm_nonneg _)))
    exact (norm_add_le _ _).trans (hh.trans_eq (by ring))
  exact (matrix_quad _ _).trans (mul_le_mul_of_nonneg_right
    (hMask.trans ((mul_le_mul_of_nonneg_left hTan hN).trans_eq (by ring))) (energy_nonneg z))


private def entryConstant (r : ℕ) : ℝ := 2 * ((r : ℝ) + 1) ^ 2

private def covarianceConstant (r : ℕ) : ℝ :=
  4 * ((r : ℝ) + 1) ^ 2 * (((r : ℝ) + 1) + 2 * ((r : ℝ) + 1) ^ 5)

private def normConstant (r : ℕ) : ℝ :=
  (1 + ((r : ℝ) + 1) ^ 2) * ((r : ℝ) + 1) ^ 2 * (covarianceConstant r + entryConstant r ^ 2)

private def stepConstant (r : ℕ) : ℝ :=
  (1 + (r : ℝ) * entryConstant r ^ 2) * (6 * (r : ℝ) * entryConstant r ^ 2)

private def prefixConstant (r : ℕ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => entryConstant r + stepConstant r * prefixConstant r k

private theorem prefixConstant_nonneg (r k : ℕ) : 0 ≤ prefixConstant r k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [prefixConstant, stepConstant, entryConstant]
    positivity

private theorem residual_bound {ι : Type*} [Fintype ι] {r : ℕ}
    (T : Matrix ι (Fin r) ℝ →ₗ[ℝ] Matrix ι (Fin r) ℝ)
    (P : ℕ → Matrix ι (Fin r) ℝ) (W₀ : Matrix ι (Fin r) ℝ) {c : ℝ}
    (hc : 0 ≤ c) (hT : ∀ X, ‖T X‖ ≤ c * ‖X‖)
    (h0 : P 0 = 0) (hNext : ∀ k, P (k + 1) = W₀ + T (P k)) (k : ℕ) :
    ‖W₀ - (P k - T (P k))‖ ≤ c ^ k * ‖W₀‖ := by
  induction k with
  | zero => simp [h0]
  | succ k ih =>
    have hEq : W₀ - (P (k + 1) - T (P (k + 1))) = T (W₀ - (P k - T (P k))) := by
      rw [hNext, map_add, map_sub, map_sub]
      abel
    rw [hEq]
    exact (hT _).trans ((mul_le_mul_of_nonneg_left ih hc).trans_eq (by ring))

private theorem prefix_certificate {ι : Type*} [Fintype ι] {r : ℕ}
    (A : Matrix ι ι ℝ) (W : Matrix ι (Fin r) ℝ)
    (T : Matrix ι (Fin r) ℝ →ₗ[ℝ] Matrix ι (Fin r) ℝ)
    (P : ℕ → Matrix ι (Fin r) ℝ)
    (hT : ∀ X, T X = step A W X) (h0 : P 0 = 0)
    (hNext : ∀ k, P (k + 1) = (1 / 2 : ℝ) • W + T (P k))
    (hW : Wᵀ * W = 1) {N s t : ℝ} (hN : 0 ≤ N) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hscale : N * s ^ 2 = 1) (hcard : (Fintype.card ι : ℝ) ≤ N)
    (hA : ∀ i j, |A i j| ≤ N)
    (hSum : ∀ i, (∑ j, |center A i j|) ≤ 3 * N)
    (hEntry : ∀ i a, |W i a| ≤ entryConstant r * s)
    (hCov : ∀ i a b, |∑ j, center A i j * (W j b * W j a)| ≤ covarianceConstant r * t)
    (hSpec : ∀ z, size (center A *ᵥ z) ≤ (N * t) * size z)
    (k : ℕ)
    (hSmall : 2 * (r : ℝ) * entryConstant r * prefixConstant r k * t ≤ 1 / 4)
    (hResid : 4 * ((r : ℝ) + 1) ^ 2 * N * (normConstant r * t) ^ k ≤ 1 / 4) :
    ∃ L : ℝ, 0 ≤ L ∧
      (∀ X z, qform (mkMask A (tan W X)) z ≤ L * ‖X‖ * energy z) ∧
      (∀ z, Wᵀ *ᵥ z = 0 → qform (mkMask A (tan W (P k))) z ≤ energy z / 4) ∧
      2 * L * ‖(1 / 2 : ℝ) • W - (P k - T (P k))‖ ≤ 1 / 4 := by
  have hB : 0 ≤ entryConstant r := by unfold entryConstant; positivity
  have hQ : 0 ≤ normConstant r := by unfold normConstant covarianceConstant; positivity
  have hFrob (X : Matrix ι (Fin r) ℝ) : ‖T X‖ ≤ (normConstant r * t) * ‖X‖ := by
    rw [hT]
    have he := err_norm A W X (by positivity) (by unfold covarianceConstant; positivity)
      (by positivity) hEntry hCov hSpec
    refine (step_norm A W X hW).trans ((mul_le_mul_of_nonneg_left he (by positivity)).trans_eq ?_)
    unfold normConstant
    linear_combination
      ((1 + ((r : ℝ) + 1) ^ 2) * ((r : ℝ) + 1) ^ 2 * entryConstant r ^ 2 * t * ‖X‖) * hscale
  have hRow (j : ℕ) : ∀ i a, |P j i a| ≤ prefixConstant r j * s := by
    induction j with
    | zero => simp [h0, prefixConstant]
    | succ j ih =>
      intro i a
      rw [hNext, hT]
      change |(1 / 2 : ℝ) * W i a + step A W (P j) i a| ≤ _
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      have hStart : (1 / 2 : ℝ) * |W i a| ≤ entryConstant r * s :=
        (mul_le_mul_of_nonneg_left (hEntry i a) (by norm_num)).trans
          (by linarith only [mul_nonneg hB hs])
      refine (add_le_add hStart
        (step_entry A W (P j) hN hB hs (prefixConstant_nonneg r j) hscale hcard hSum hEntry ih i a)).trans_eq ?_
      simp only [prefixConstant, stepConstant]
      ring
  refine ⟨2 * N * ((r : ℝ) + 1), by positivity, fun X z => masked_quad A W X hW hN hA z, ?_, ?_⟩
  · intro z hz
    refine (prefix_bound A W (P k) (by positivity) (mul_nonneg (prefixConstant_nonneg r k) hs)
      (by positivity) hEntry (hRow k) hSpec z hz).trans ?_
    have he : 2 * (r : ℝ) * (entryConstant r * s) * (prefixConstant r k * s) * (N * t)
        = 2 * (r : ℝ) * entryConstant r * prefixConstant r k * t := by
      linear_combination (2 * (r : ℝ) * entryConstant r * prefixConstant r k * t) * hscale
    rw [he]
    simpa only [div_eq_mul_inv, one_mul, mul_comm (energy z)] using
      mul_le_mul_of_nonneg_right hSmall (energy_nonneg z)
  · have htq : 0 ≤ normConstant r * t := mul_nonneg hQ ht
    have hRes := residual_bound T P _ htq hFrob h0 hNext k
    have hStart : ‖(1 / 2 : ℝ) • W‖ ≤ (r : ℝ) + 1 := by
      rw [norm_smul]
      norm_num
      linarith [norm_W W hW, norm_nonneg W]
    have hh := hRes.trans (mul_le_mul_of_nonneg_left hStart (pow_nonneg htq k))
    calc
      _ ≤ (2 * (2 * N * ((r : ℝ) + 1))) * ((normConstant r * t) ^ k * ((r : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hh (by positivity)
      _ = _ := by ring
      _ ≤ 1 / 4 := hResid


private noncomputable def edgeVal {n : ℕ} (G : SimpleGraph (Fin n)) (i j : Fin n) : ℝ :=
  if G.Adj i j then 1 else 0

private noncomputable def graphWeights {n : ℕ} (G : SimpleGraph (Fin n)) (p : ℝ)
    (S : Finset (Fin n)) : Matrix S S ℝ := fun i j => edgeVal G i j / p

private def retained {n r : ℕ} (S : Finset (Fin n)) (U : Matrix (Fin n) (Fin r) ℝ) :
    Matrix S (Fin r) ℝ := fun i a => U i a

private theorem sum_retained {α : Type*} (S : Finset α) (f : α → ℝ) :
    (∑ i : S, f i) = ∑ i ∈ S, f i := by
  rw [Finset.univ_eq_attach, Finset.sum_attach]

private theorem graph_row_bounds {n : ℕ} (G : SimpleGraph (Fin n)) (p : ℝ)
    (S : Finset (Fin n)) (hp : 0 < p) (hD : 1 ≤ (n : ℝ) * p)
    (hDeg : ∀ i, (G.degree i : ℝ) ≤ 2 * ((n : ℝ) * p)) :
    (∀ i j, |graphWeights G p S i j| ≤ (n : ℝ)) ∧
      (∀ i, (∑ j, |center (graphWeights G p S) i j|) ≤ 3 * (n : ℝ)) := by
  have hEdge (i j : Fin n) : edgeVal G i j ∈ Set.Icc (0 : ℝ) 1 := by
    unfold edgeVal
    split <;> norm_num
  constructor
  · intro i j
    change |edgeVal G i j / p| ≤ _
    rw [abs_of_nonneg (div_nonneg (hEdge i j).1 hp.le), div_le_iff₀ hp]
    exact (hEdge i j).2.trans hD
  · intro i
    have hsum : (∑ j : Fin n, edgeVal G i j) = (G.degree i : ℝ) := by
      simp [edgeVal, ← G.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
    have hcard : (S.card : ℝ) ≤ n := by
      exact_mod_cast (Finset.card_le_univ S).trans_eq (Fintype.card_fin n)
    change (∑ j : S, |edgeVal G i j / p - 1|) ≤ _
    rw [sum_retained S (fun j => |edgeVal G i j / p - 1|)]
    calc
      _ ≤ ∑ j ∈ S, (edgeVal G i j / p + 1) := Finset.sum_le_sum fun j _ => by
        simpa [abs_of_nonneg (div_nonneg (hEdge i j).1 hp.le)] using
          abs_sub_le (edgeVal G i j / p) (0 : ℝ) (1 : ℝ)
      _ = (∑ j ∈ S, edgeVal G i j) / p + (S.card : ℝ) := by
        simp [Finset.sum_add_distrib, Finset.sum_div]
      _ ≤ 2 * (n : ℝ) + n := by
        apply add_le_add _ hcard
        apply (div_le_iff₀ hp).2
        have hb := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
          (fun j _ _ => (hEdge i j).1)).trans (hsum.le.trans (hDeg i))
        simpa only [mul_assoc] using hb
      _ = _ := by ring

private theorem graph_spectral {n : ℕ} (G : SimpleGraph (Fin n)) (p : ℝ)
    (S : Finset (Fin n)) (hp : 0 < p) {D t : ℝ} (hD : 1 ≤ D)
    (hDp : D = (n : ℝ) * p) (ht : t = D ^ (-(1 / 16) : ℝ))
    (hSpec : ∀ z : Fin n → ℝ,
      (∑ i, (∑ j, (edgeVal G i j - p) * z j) ^ 2) ≤ D ^ (3 / 2 : ℝ) * energy z)
    (z : S → ℝ) :
    size (center (graphWeights G p S) *ᵥ z) ≤ ((n : ℝ) * t) * size z := by
  let u (j : Fin n) : ℝ := if hj : j ∈ S then z ⟨j, hj⟩ else 0
  let f (i : Fin n) : ℝ := ∑ j, (edgeVal G i j - p) * u j
  have hRestrict (g : Fin n → ℝ) :
      (∑ j, g j * u j) = ∑ j : S, g j * z j := by
    calc
      _ = ∑ j ∈ S, g j * u j := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) ?_
        intro j _ hj
        simp [u, hj]
      _ = _ := by
        rw [← sum_retained S (fun j => g j * u j)]
        apply Finset.sum_congr rfl
        intro j _
        simp [u, j.property]
  have hEn : energy u = energy z := by
    unfold energy
    have he (j : Fin n) : u j ^ 2 = u j * u j := pow_two _
    have hz (j : S) : u j = z j := by simp [u, j.property]
    simpa only [he, hz, pow_two] using hRestrict u
  have hF (i : S) : (center (graphWeights G p S) *ᵥ z) i = f i / p := by
    unfold f
    rw [hRestrict, Finset.sum_div]
    change (∑ j : S, (edgeVal G i j / p - 1) * z j) = _
    apply Finset.sum_congr rfl
    intro j _
    field_simp
  have hb : (∑ i : S, f i ^ 2) ≤ D ^ (3 / 2 : ℝ) * energy z := by
    rw [sum_retained S (fun j => f j ^ 2)]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun i _ _ => sq_nonneg (f i))).trans (by simpa only [f, ← hEn] using hSpec u)
  have hCoefficient : D ^ (3 / 2 : ℝ) ≤ (((n : ℝ) * t) * p) ^ 2 := by
    have htD : (D * t) ^ 2 = D ^ (15 / 8 : ℝ) := by
      rw [ht]
      conv_lhs => congr; congr; exact (Real.rpow_one D).symm
      rw [← Real.rpow_add (by linarith : 0 < D)]
      rw [← Real.rpow_mul_natCast (by linarith : 0 ≤ D)]
      -- The outer exponent is integral.
      congr 1
      norm_num
    calc
      _ ≤ D ^ (15 / 8 : ℝ) := Real.rpow_le_rpow_of_exponent_le hD (by norm_num)
      _ = (D * t) ^ 2 := htD.symm
      _ = _ := by rw [hDp]; ring
  apply size_le_of_sq _ (by rw [ht]; positivity [size_nonneg z])
  simp only [energy, hF, div_pow, ← Finset.sum_div]
  apply (div_le_iff₀ (by positivity : 0 < p ^ 2)).2
  calc
    _ ≤ D ^ (3 / 2 : ℝ) * energy z := hb
    _ ≤ (((n : ℝ) * t) * p) ^ 2 * energy z :=
      mul_le_mul_of_nonneg_right hCoefficient (energy_nonneg _)
    _ = _ := by rw [← size_sq]; ring

private theorem reweight_cov {ι ρ : Type*} [Fintype ι] [Fintype ρ] [DecidableEq ι]
    (V : Matrix ι ρ ℝ) (C : Matrix ρ ρ ℝ) (d : ι → ℝ)
    {b : ℝ} (hb : 0 ≤ b) (hC : ∀ a a', |C a a'| ≤ 2)
    (h : ∀ a a', |∑ j, d j * (V j a * V j a')| ≤ b) (a a' : ρ) :
    |∑ j, d j * ((V * C) j a * (V * C) j a')| ≤
      4 * (Fintype.card ρ : ℝ) ^ 2 * b := by
  let K := Vᵀ * (diagonal d * V)
  have hDiag (M : Matrix ι ρ ℝ) (x y : ρ) :
      (Mᵀ * (diagonal d * M)) x y = ∑ j, d j * (M j x * M j y) := by
    simp only [Matrix.mul_apply, transpose_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Matrix.mul_apply, Matrix.diagonal_mul]
    ring
  have hEq : (V * C)ᵀ * (diagonal d * (V * C)) = Cᵀ * (K * C) := by
    simp only [K, transpose_mul, Matrix.mul_assoc]
  have hK (x y : ρ) : |K x y| ≤ b := by
    dsimp [K]
    rw [hDiag]
    exact h x y
  have hKt (x y : ρ) : |(K * C) x y| ≤ (Fintype.card ρ : ℝ) * b * 2 := by
    refine (abs_product_bound K C (by norm_num) hC x y).trans ?_
    have hh : (∑ j, |K x j|) ≤ ∑ _j : ρ, b := Finset.sum_le_sum fun j _ => hK x j
    simpa using mul_le_mul_of_nonneg_right hh (by norm_num : (0 : ℝ) ≤ 2)
  rw [← hDiag, hEq]
  refine (abs_product_bound Cᵀ (K * C) (by positivity) hKt a a').trans ?_
  have hh : (∑ j, |Cᵀ a j|) ≤ ∑ _j : ρ, (2 : ℝ) := Finset.sum_le_sum fun j _ => hC j a
  exact (mul_le_mul_of_nonneg_right hh (by positivity)).trans_eq (by simp; ring)

private theorem graph_frame {n r : ℕ} (G : SimpleGraph (Fin n)) (p : ℝ)
    (S : Finset (Fin n)) (U : Matrix (Fin n) (Fin r) ℝ) (C : Matrix (Fin r) (Fin r) ℝ)
    {s t : ℝ} (hn : 0 < (n : ℝ)) (hs : 0 ≤ s) (hscale : (n : ℝ) * s ^ 2 = 1)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (hC : ∀ a b, |C a b| ≤ 2)
    (hGram : Uᵀ * U = 1) (hRow : ∀ i, (∑ a, U i a ^ 2) ≤ (r : ℝ) / n)
    (hRemoved : ((Sᶜ : Finset (Fin n)).card : ℝ) ≤ 2 * (r : ℝ) ^ 3 * n * t ^ 6)
    (hCov : ∀ i ∈ S, ∀ a b, |(∑ j ∈ S, edgeVal G i j * (U j a * U j b)) / p -
      (1 : Matrix (Fin r) (Fin r) ℝ) a b| ≤ (1 + (r : ℝ)) * t) :
    let W := retained S U * C
    let A := graphWeights G p S
    (∀ i a, |W i a| ≤ entryConstant r * s) ∧
      (∀ i a b, |∑ j, center A i j * (W j b * W j a)| ≤ covarianceConstant r * t) := by
  let R := (r : ℝ) + 1
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hrR : (r : ℝ) ≤ R := by dsimp [R]; linarith
  have hr2 : (r : ℝ) ≤ R ^ 2 := by dsimp [R]; nlinarith [sq_nonneg (r : ℝ)]
  have hs2 : s ^ 2 = 1 / (n : ℝ) := (eq_div_iff hn.ne').2 (by linarith only [hscale, mul_comm (s^2) (n : ℝ)])
  have hU (i : Fin n) (a : Fin r) : |U i a| ≤ R * s := by
    apply abs_le_of_sq_le_sq _ (mul_nonneg hR hs)
    calc
      _ ≤ ∑ b, U i b ^ 2 := Finset.single_le_sum (fun b _ => sq_nonneg _) (Finset.mem_univ a)
      _ ≤ (r : ℝ) / n := hRow i
      _ ≤ R ^ 2 / n := div_le_div_of_nonneg_right hr2 hn.le
      _ = _ := by rw [mul_pow, hs2]; ring
  constructor
  · intro i a
    refine (abs_product_bound (retained S U) C (by norm_num) hC i a).trans ?_
    have hh : (∑ j, |retained S U i j|) ≤ ∑ _j : Fin r, R * s :=
      Finset.sum_le_sum fun j _ => hU i j
    have hh' : (r : ℝ) * (R * s) * 2 ≤ entryConstant r * s := by
      calc
        _ ≤ R * (R * s) * 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hrR (by positivity)) (by norm_num)
        _ = _ := by unfold entryConstant R; ring
    exact (mul_le_mul_of_nonneg_right hh (by norm_num : (0 : ℝ) ≤ 2)).trans (by simpa using hh')
  · intro i a b
    let V := retained S U
    let A := graphWeights G p S
    have hRemovedBound (x y : Fin r) :
        |∑ j ∈ (Sᶜ : Finset (Fin n)), U j x * U j y| ≤ 2 * R ^ 5 * t := by
      calc
        _ ≤ ∑ _j ∈ (Sᶜ : Finset (Fin n)), (R * s) ^ 2 := by
          apply abs_sum_bound
          intro j _
          rw [abs_mul, pow_two]
          exact mul_le_mul (hU j x) (hU j y) (abs_nonneg _) (mul_nonneg hR hs)
        _ = ((Sᶜ : Finset (Fin n)).card : ℝ) * (R * s) ^ 2 := by simp
        _ ≤ (2 * (r : ℝ) ^ 3 * n * t ^ 6) * (R * s) ^ 2 :=
          mul_le_mul_of_nonneg_right hRemoved (sq_nonneg _)
        _ = 2 * (r : ℝ) ^ 3 * R ^ 2 * t ^ 6 := by
          linear_combination (2 * (r : ℝ) ^ 3 * R ^ 2 * t ^ 6) * hscale
        _ ≤ 2 * R ^ 5 * t := by
          have hh : t ^ 6 ≤ t := by
            rw [show (6 : ℕ) = 5 + 1 by norm_num, pow_succ]
            exact (mul_le_mul_of_nonneg_right (pow_le_one₀ ht ht1) ht).trans_eq (one_mul _)
          calc
            _ ≤ 2 * R ^ 3 * R ^ 2 * t := by
              gcongr
            _ = _ := by ring
    have hV (x y : Fin r) :
        |∑ j, center A i j * (V j x * V j y)| ≤ (R + 2 * R ^ 5) * t := by
      have hMass : (∑ j : Fin n, U j x * U j y) = (1 : Matrix (Fin r) (Fin r) ℝ) x y :=
        congr_fun (congr_fun hGram x) y
      have hPart : (∑ j ∈ S, U j x * U j y) +
          (∑ j ∈ (Sᶜ : Finset (Fin n)), U j x * U j y) = ∑ j : Fin n, U j x * U j y := by
        have hc : Finset.univ.filter (fun z => z ∉ S) = Sᶜ := by ext z; simp
        simpa [hc] using (Finset.sum_filter_add_sum_filter_not Finset.univ (fun z => z ∈ S)
          (fun j => U j x * U j y))
      have hEq : (∑ j, center A i j * (V j x * V j y)) =
          ((∑ j ∈ S, edgeVal G i j * (U j x * U j y)) / p -
            (1 : Matrix (Fin r) (Fin r) ℝ) x y) + (∑ j ∈ (Sᶜ : Finset (Fin n)), U j x * U j y) := by
        change (∑ j : S, (edgeVal G i j / p - 1) * (U j x * U j y)) = _
        rw [sum_retained S (fun j => (edgeVal G i j / p - 1) * (U j x * U j y))]
        simp only [sub_mul, one_mul, Finset.sum_sub_distrib, Finset.sum_div]
        simp_rw [div_mul_eq_mul_div]
        linarith only [hPart, hMass]
      rw [hEq]
      exact (abs_add_le _ _).trans ((add_le_add (hCov i i.property x y)
        (hRemovedBound x y)).trans_eq (by dsimp [R]; ring))
    have hh := reweight_cov V C (center A i) (by positivity : 0 ≤ (R + 2 * R ^ 5) * t) hC hV b a
    refine hh.trans ?_
    simp only [Fintype.card_fin, covarianceConstant]
    have hh' : (r : ℝ) ^ 2 ≤ R ^ 2 := by gcongr
    calc
      _ ≤ 4 * R ^ 2 * ((R + 2 * R ^ 5) * t) := by gcongr
      _ = _ := by dsimp only [R]; ring

private theorem prefix_scales (r : ℕ) (κ : ℝ) (hκ : 0 < κ) :
    ∃ k N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ p : ℝ,
      (n : ℝ) ^ (-1 + κ) ≤ p →
      let D := (n : ℝ) * p
      let t := D ^ (-(1 / 16) : ℝ)
      1 ≤ n ∧ 1 ≤ D ∧ 0 ≤ t ∧ t ≤ 1 ∧
      2 * (r : ℝ) * entryConstant r * prefixConstant r k * t ≤ 1 / 4 ∧
      4 * ((r : ℝ) + 1) ^ 2 * (n : ℝ) * (normConstant r * t) ^ k ≤ 1 / 4 := by
  obtain ⟨k, hk⟩ := exists_nat_gt (32 / κ)
  have hk' : 32 < κ * (k : ℝ) := by
    rw [mul_comm]
    exact (div_lt_iff₀ hκ).1 hk
  let a := 2 * (r : ℝ) * entryConstant r * prefixConstant r k
  let b := 4 * ((r : ℝ) + 1) ^ 2 * normConstant r ^ k
  have ha : 0 ≤ a := by
    unfold a entryConstant
    positivity [prefixConstant_nonneg r k]
  have hb : 0 ≤ b := by
    unfold b normConstant covarianceConstant
    positivity
  have hLimit : Tendsto (fun n : ℕ => a * (n : ℝ) ^ (-(κ / 16))) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (by positivity : 0 < κ / 16)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul a
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hLimit (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (4 * b)
  refine ⟨k, max 1 (max N₁ N₂), fun n hn p hp => ?_⟩
  have hn₁ : 1 ≤ n := (le_max_left _ _).trans hn
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn₁
  have hnpos : (0 : ℝ) < n := by linarith
  let D := (n : ℝ) * p
  let t := D ^ (-(1 / 16) : ℝ)
  have hDκ : (n : ℝ) ^ κ ≤ D := by
    calc
      _ = (n : ℝ) * (n : ℝ) ^ (-1 + κ) := by
        conv_lhs => rw [show κ = 1 + (-1 + κ) by ring, Real.rpow_add hnpos, Real.rpow_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left hp hnpos.le
  have hD : 1 ≤ D := (Real.one_le_rpow hnR hκ.le).trans hDκ
  have ht : 0 ≤ t := by unfold t; positivity
  have ht1 : t ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hD (by norm_num)
  have htk : t ≤ (n : ℝ) ^ (-(κ / 16)) := by
    have hh := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hnpos κ) hDκ
      (by norm_num : (-(1 / 16) : ℝ) ≤ 0)
    rwa [← Real.rpow_mul hnpos.le, show κ * (-(1 / 16) : ℝ) = -(κ / 16) by ring] at hh
  refine ⟨hn₁, hD, ht, ht1, ?_, ?_⟩
  · change a * t ≤ _
    have hnN : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
    exact (mul_le_mul_of_nonneg_left htk ha).trans (le_of_lt (hN₁ n hnN))
  · have hpow : t ^ k ≤ ((n : ℝ) ^ 2)⁻¹ := by
      calc
        _ ≤ ((n : ℝ) ^ (-(κ / 16))) ^ k := by gcongr
        _ = (n : ℝ) ^ ((-(κ / 16)) * (k : ℝ)) := (Real.rpow_mul_natCast hnpos.le _ _).symm
        _ ≤ (n : ℝ) ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hnR (by nlinarith only [hk'])
        _ = _ := by rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg hnpos.le, Real.rpow_two]
    have hnN : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
    have hbn : 4 * b ≤ (n : ℝ) := hN₂.le.trans (by exact_mod_cast hnN)
    calc
      _ = b * (n : ℝ) * t ^ k := by rw [mul_pow]; unfold b; ring
      _ ≤ b * (n : ℝ) * (((n : ℝ) ^ 2)⁻¹) := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = b / n := by field_simp
      _ ≤ 1 / 4 := (div_le_iff₀ hnpos).2 (by linarith only [hbn])

end OMA.P_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4
open OMA.P_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4

set_option maxHeartbeats 1500000 in
theorem result : OMA.R_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4_R1.H4 := by
  classical
  intro r κ hκ
  obtain ⟨k, N₀, hThreshold⟩ := prefix_scales r κ hκ
  refine ⟨N₀, ?_⟩
  intro n hn p hp G U S hInput W C hFrame
  let A := graphWeights G (p : ℝ) S
  let D := (n : ℝ) * (p : ℝ)
  let t := D ^ (-(1 / 16) : ℝ)
  let s := Real.sqrt (1 / (n : ℝ))
  obtain ⟨hn₁, hD, ht, ht1, hSmall, hResid⟩ := hThreshold n hn p hp
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hppos : 0 < (p : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hnpos _) hp
  have hscale : (n : ℝ) * s ^ 2 = 1 := by
    unfold s
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  have hcard : (Fintype.card S : ℝ) ≤ (n : ℝ) := by
    rw [show Fintype.card S = S.card by simp]
    exact_mod_cast (Finset.card_le_univ S).trans_eq (Fintype.card_fin n)
  obtain ⟨hDeg, hSpec, hGram, hRow, hRemoved, hCov⟩ := hInput
  obtain ⟨hWC, hW, _, hC⟩ := hFrame
  have hWC' : W = retained S U * C := hWC
  have hD' : 1 ≤ D := hD
  have ht' : 0 ≤ t := ht
  have ht1' : t ≤ 1 := ht1
  obtain ⟨hA, hASum⟩ := graph_row_bounds G (p : ℝ) S hppos hD' hDeg
  obtain ⟨hEntry, hLocal⟩ := graph_frame G (p : ℝ) S U C hnpos (Real.sqrt_nonneg _)
    hscale ht' ht1' hC hGram hRow hRemoved hCov
  rw [← hWC'] at hEntry hLocal
  have hSpec' : ∀ z, size (center A *ᵥ z) ≤ ((n : ℝ) * t) * size z :=
    graph_spectral G (p : ℝ) S hppos hD' rfl rfl hSpec
  have hBridge
      (T : Matrix S (Fin r) ℝ →ₗ[ℝ] Matrix S (Fin r) ℝ)
      (P : ℕ → Matrix S (Fin r) ℝ)
      (hT : ∀ X, T X = step A W X) (h0 : P 0 = 0)
      (hNext : ∀ j, P (j + 1) = (1 / 2 : ℝ) • W + T (P j)) :
      ∃ L : ℝ, 0 ≤ L ∧
        (∀ X z, qform (mkMask A (tan W X)) z ≤ L * ‖X‖ * (z ⬝ᵥ z)) ∧
        (∀ z, Wᵀ *ᵥ z = 0 → qform (mkMask A (tan W (P k))) z ≤ (z ⬝ᵥ z) / 4) ∧
        2 * L * ‖(1 / 2 : ℝ) • W - (P k - T (P k))‖ ≤ 1 / 4 := by
    obtain ⟨L, hL, hBound, hPrefix, hResidual⟩ :=
      prefix_certificate A W T P hT h0 hNext hW hnpos.le (Real.sqrt_nonneg _)
        ht' hscale hcard hA hASum hEntry hLocal hSpec' k hSmall hResid
    refine ⟨L, hL, ?_, ?_, hResidual⟩
    · intro X z
      simpa only [energy, dotProduct, pow_two] using hBound X z
    · intro z hz
      simpa only [energy, dotProduct, pow_two] using hPrefix z hz
  refine ⟨k, hBridge _ _ ?_ ?_ ?_⟩
  · intro X
    have hDiff : mkMask A (tan W X) - tan W X = mkMask (center A) (tan W X) := by
      ext i j
      change A i j * tan W X i j - tan W X i j = (A i j - 1) * tan W X i j
      ring
    change -((mkMask A (tan W X) - tan W X) * W) + (1 / 2 : ℝ) •
      ((W * Wᵀ) * ((mkMask A (tan W X) - tan W X) * W)) = _
    rw [hDiff]
    rfl
  · rfl
  · intro j
    rfl

end Child3

theorem OMA.solution : OMA.R_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1.H4 :=
  OMA.R_mo_485458_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4_R1.main Child0.result Child1.result Child2.result Child3.result
