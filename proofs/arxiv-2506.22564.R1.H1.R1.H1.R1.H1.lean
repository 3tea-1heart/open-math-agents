import OMAReductions.R_arxiv_2506_22564_R1_H1_R1_H1_R1

-- Step arxiv-2506.22564.R1.H1.R1.H1.R1.H1: hypothesis H1 of reduction arxiv-2506.22564.R1.H1.R1.H1.R1
-- Credit: @guiwi

/-!
The base cases n ≤ 5 of Conjecture 1 (part 1) of arXiv:2506.22564, in the form of R1's H1.

For n ≤ 5 the only minimal admissible pairs are (n, c) = (4, 1) and (5, 2) (`main` below checks the
others by computation). For each we give explicit integer points (coordinates in {-1, 0, 1}), weights 1,
and σ = the first c + 1 points, and prove all five conjuncts with exact rational certificates:
* the Hankel determinant, through R1's `det_ne_zero_iff_inj` (the evaluation matrix has a rational inverse);
* E1 injectivity, through R1's `linearPart_eq_zero_iff` with the exact interpolation coefficients `cc`.
  Each row writes a moment variable with ≥ 2 D-variables in terms of ones with fewer, so these are
  eliminated one row at a time; the 21 (resp. 6) moment variables with ≤ 1 D-variable are then
  forced to 0 by the remaining rows (an exact left inverse);
* the σ determinant (c + 1 = 2 or 3, computed);
* the quartic-generation ("slice") system: `cc` and `a` are first computed from their interpolation
  hypotheses, then an exact left inverse kills the 10 (resp. 35) unknowns.
All certificates were generated with exact rational arithmetic (Python fractions) and are checked here
by `linear_combination`.
-/

namespace OMA.P_arxiv_2506_22564_R1_H1_R1_H1_R1_H1

open OMA.S_arxiv_2506_22564 OMA.R_arxiv_2506_22564_R1 Matrix
open scoped BigOperators

/-! ### Case (n, c) = (4, 1): r = 9 explicit integer points, weights 1. -/

theorem c41_br : blockRank 4 1 = 9 := by decide
theorem c41_mb : monomialBasis 4 (blockRank 4 1) = [(![0, 0, 0, 0] : Exponents 4), (![1, 0, 0, 0] : Exponents 4), (![0, 1, 0, 0] : Exponents 4), (![0, 0, 1, 0] : Exponents 4), (![0, 0, 0, 1] : Exponents 4), (![2, 0, 0, 0] : Exponents 4), (![1, 1, 0, 0] : Exponents 4), (![1, 0, 1, 0] : Exponents 4), (![1, 0, 0, 1] : Exponents 4)] := by decide
theorem c41_nd : (monomialBasis 4 (blockRank 4 1)).Nodup := nodup_basis 4 1 (by norm_num)
theorem c41_sum (f : Exponents 4 → ℂ) : ∑ b ∈ (monomialBasis 4 (blockRank 4 1)).toFinset, f b =
    f (![0, 0, 0, 0] : Exponents 4) + f (![1, 0, 0, 0] : Exponents 4) + f (![0, 1, 0, 0] : Exponents 4) + f (![0, 0, 1, 0] : Exponents 4) + f (![0, 0, 0, 1] : Exponents 4) + f (![2, 0, 0, 0] : Exponents 4) + f (![1, 1, 0, 0] : Exponents 4) + f (![1, 0, 1, 0] : Exponents 4) + f (![1, 0, 0, 1] : Exponents 4) := by
  rw [List.sum_toFinset _ c41_nd, c41_mb]; simp [add_assoc]
def c41_Z : Fin 9 → Fin 4 → ℤ := ![![1, -1, 0, 0],
  ![-1, -1, -1, 1],
  ![1, 0, 1, 0],
  ![0, -1, 0, 0],
  ![-1, 1, 0, 1],
  ![1, 1, -1, -1],
  ![1, 1, 1, 1],
  ![0, 1, 1, 1],
  ![-1, 0, 0, -1]]
noncomputable def c41_z : Fin (blockRank 4 1) → Fin 4 → ℂ := fun k i => (c41_Z (Fin.cast c41_br k) i : ℂ)
noncomputable def c41_w : Fin (blockRank 4 1) → ℂ := fun _ => 1
theorem c41_zk (k : Fin 9) (i : Fin 4) : c41_z (Fin.cast c41_br.symm k) i = (c41_Z k i : ℂ) := by simp [c41_z]
theorem c41_det : (basisMatrix (r := blockRank 4 1) (moment c41_z c41_w)).det ≠ 0 := by
  rw [det_ne_zero_iff_inj c41_z c41_w (length_basis 4 1 (by norm_num)) c41_nd (fun _ => one_ne_zero)]
  intro v hv
  have h0 := hv (Fin.cast c41_br.symm 0)
  rw [c41_sum] at h0; simp [c41_zk, c41_Z, Fin.prod_univ_succ] at h0
  have h1 := hv (Fin.cast c41_br.symm 1)
  rw [c41_sum] at h1; simp [c41_zk, c41_Z, Fin.prod_univ_succ] at h1
  have h2 := hv (Fin.cast c41_br.symm 2)
  rw [c41_sum] at h2; simp [c41_zk, c41_Z, Fin.prod_univ_succ] at h2
  have h3 := hv (Fin.cast c41_br.symm 3)
  rw [c41_sum] at h3; simp [c41_zk, c41_Z, Fin.prod_univ_succ] at h3
  have h4 := hv (Fin.cast c41_br.symm 4)
  rw [c41_sum] at h4; simp [c41_zk, c41_Z, Fin.prod_univ_succ] at h4
  have h5 := hv (Fin.cast c41_br.symm 5)
  rw [c41_sum] at h5; simp [c41_zk, c41_Z, Fin.prod_univ_succ] at h5
  have h6 := hv (Fin.cast c41_br.symm 6)
  rw [c41_sum] at h6; simp [c41_zk, c41_Z, Fin.prod_univ_succ] at h6
  have h7 := hv (Fin.cast c41_br.symm 7)
  rw [c41_sum] at h7; simp [c41_zk, c41_Z, Fin.prod_univ_succ] at h7
  have h8 := hv (Fin.cast c41_br.symm 8)
  rw [c41_sum] at h8; simp [c41_zk, c41_Z, Fin.prod_univ_succ] at h8
  intro b hb
  rw [List.mem_toFinset, c41_mb] at hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · linear_combination ((-5 : ℂ) / 4) * h0 + (-1 : ℂ) * h1 + (3 : ℂ) * h3 + ((3 : ℂ) / 2) * h4 + ((1 : ℂ) / 8) * h5 + ((9 : ℂ) / 8) * h6 + (-2 : ℂ) * h7 + ((-1 : ℂ) / 2) * h8
  · linear_combination ((-1 : ℂ) / 4) * h0 + ((-1 : ℂ) / 2) * h1 + (1 : ℂ) * h3 + ((1 : ℂ) / 2) * h4 + ((1 : ℂ) / 8) * h5 + ((5 : ℂ) / 8) * h6 + (-1 : ℂ) * h7 + ((-1 : ℂ) / 2) * h8
  · linear_combination ((-5 : ℂ) / 4) * h0 + (-1 : ℂ) * h1 + (2 : ℂ) * h3 + ((3 : ℂ) / 2) * h4 + ((1 : ℂ) / 8) * h5 + ((9 : ℂ) / 8) * h6 + (-2 : ℂ) * h7 + ((-1 : ℂ) / 2) * h8
  · linear_combination ((7 : ℂ) / 4) * h0 + ((3 : ℂ) / 2) * h1 + ((1 : ℂ) / 2) * h2 + (-4 : ℂ) * h3 + ((-5 : ℂ) / 2) * h4 + ((-1 : ℂ) / 8) * h5 + ((-17 : ℂ) / 8) * h6 + (4 : ℂ) * h7 + (1 : ℂ) * h8
  · linear_combination ((3 : ℂ) / 4) * h0 + ((1 : ℂ) / 2) * h1 + ((-1 : ℂ) / 2) * h2 + (-1 : ℂ) * h3 + ((-1 : ℂ) / 2) * h4 + ((-1 : ℂ) / 8) * h5 + ((-1 : ℂ) / 8) * h6 + (1 : ℂ) * h7
  · linear_combination (2 : ℂ) * h0 + ((3 : ℂ) / 2) * h1 + (-4 : ℂ) * h3 + (-2 : ℂ) * h4 + ((-3 : ℂ) / 2) * h6 + (3 : ℂ) * h7 + (1 : ℂ) * h8
  · linear_combination ((3 : ℂ) / 4) * h0 + (1 : ℂ) * h1 + (-2 : ℂ) * h3 + ((-3 : ℂ) / 2) * h4 + ((1 : ℂ) / 8) * h5 + ((-7 : ℂ) / 8) * h6 + (2 : ℂ) * h7 + ((1 : ℂ) / 2) * h8
  · linear_combination ((-9 : ℂ) / 4) * h0 + ((-3 : ℂ) / 2) * h1 + ((1 : ℂ) / 2) * h2 + (4 : ℂ) * h3 + ((5 : ℂ) / 2) * h4 + ((-1 : ℂ) / 8) * h5 + ((15 : ℂ) / 8) * h6 + (-4 : ℂ) * h7 + (-1 : ℂ) * h8
  · linear_combination ((-1 : ℂ) / 4) * h0 + ((-1 : ℂ) / 2) * h1 + ((-1 : ℂ) / 2) * h2 + (1 : ℂ) * h3 + ((1 : ℂ) / 2) * h4 + ((-1 : ℂ) / 8) * h5 + ((7 : ℂ) / 8) * h6 + (-1 : ℂ) * h7
theorem c41_ve0 : (variableExponent (0 : Fin 4) : Exponents 4) = (![1, 0, 0, 0] : Exponents 4) := by decide
theorem c41_ve1 : (variableExponent (1 : Fin 4) : Exponents 4) = (![0, 1, 0, 0] : Exponents 4) := by decide
theorem c41_ve2 : (variableExponent (2 : Fin 4) : Exponents 4) = (![0, 0, 1, 0] : Exponents 4) := by decide
theorem c41_ve3 : (variableExponent (3 : Fin 4) : Exponents 4) = (![0, 0, 0, 1] : Exponents 4) := by decide
noncomputable def c41_cc11 : Exponents 4 → ℂ := fun b => if b = (![0, 0, 0, 0] : Exponents 4) then ((3 : ℂ) / 2) else if b = (![1, 0, 0, 0] : Exponents 4) then ((1 : ℂ) / 2) else if b = (![0, 1, 0, 0] : Exponents 4) then ((1 : ℂ) / 2) else if b = (![0, 0, 1, 0] : Exponents 4) then ((-3 : ℂ) / 2) else if b = (![0, 0, 0, 1] : Exponents 4) then ((1 : ℂ) / 2) else if b = (![2, 0, 0, 0] : Exponents 4) then (-1 : ℂ) else if b = (![1, 1, 0, 0] : Exponents 4) then ((-1 : ℂ) / 2) else if b = (![1, 0, 1, 0] : Exponents 4) then ((1 : ℂ) / 2) else if b = (![1, 0, 0, 1] : Exponents 4) then ((1 : ℂ) / 2) else 0
theorem c41_hint11 : ∀ kk, ∑ b ∈ (monomialBasis 4 (blockRank 4 1)).toFinset, c41_cc11 b * ∏ i, c41_z kk i ^ b i =
    ∏ i, c41_z kk i ^ (variableExponent (1 : Fin 4) + variableExponent (1 : Fin 4)) i := by
  intro kk
  obtain ⟨k', rfl⟩ : ∃ k', kk = Fin.cast c41_br.symm k' := ⟨Fin.cast c41_br kk, by simp⟩
  rw [c41_sum]
  fin_cases k' <;> simp [c41_cc11, c41_zk, c41_Z, Fin.prod_univ_succ, c41_ve0, c41_ve1, c41_ve2, c41_ve3] <;> norm_num
noncomputable def c41_cc12 : Exponents 4 → ℂ := fun b => if b = (![0, 0, 0, 0] : Exponents 4) then (-2 : ℂ) else if b = (![1, 0, 0, 0] : Exponents 4) then (-1 : ℂ) else if b = (![0, 1, 0, 0] : Exponents 4) then (-2 : ℂ) else if b = (![0, 0, 1, 0] : Exponents 4) then ((7 : ℂ) / 2) else if b = (![0, 0, 0, 1] : Exponents 4) then ((3 : ℂ) / 2) else if b = (![2, 0, 0, 0] : Exponents 4) then (3 : ℂ) else if b = (![1, 1, 0, 0] : Exponents 4) then (2 : ℂ) else if b = (![1, 0, 1, 0] : Exponents 4) then ((-7 : ℂ) / 2) else if b = (![1, 0, 0, 1] : Exponents 4) then ((-1 : ℂ) / 2) else 0
theorem c41_hint12 : ∀ kk, ∑ b ∈ (monomialBasis 4 (blockRank 4 1)).toFinset, c41_cc12 b * ∏ i, c41_z kk i ^ b i =
    ∏ i, c41_z kk i ^ (variableExponent (1 : Fin 4) + variableExponent (2 : Fin 4)) i := by
  intro kk
  obtain ⟨k', rfl⟩ : ∃ k', kk = Fin.cast c41_br.symm k' := ⟨Fin.cast c41_br kk, by simp⟩
  rw [c41_sum]
  fin_cases k' <;> simp [c41_cc12, c41_zk, c41_Z, Fin.prod_univ_succ, c41_ve0, c41_ve1, c41_ve2, c41_ve3] <;> norm_num
noncomputable def c41_cc13 : Exponents 4 → ℂ := fun b => if b = (![0, 0, 0, 0] : Exponents 4) then ((3 : ℂ) / 2) else if b = (![1, 0, 0, 0] : Exponents 4) then ((1 : ℂ) / 2) else if b = (![0, 1, 0, 0] : Exponents 4) then ((3 : ℂ) / 2) else if b = (![0, 0, 1, 0] : Exponents 4) then (-2 : ℂ) else if b = (![2, 0, 0, 0] : Exponents 4) then (-2 : ℂ) else if b = (![1, 1, 0, 0] : Exponents 4) then ((-3 : ℂ) / 2) else if b = (![1, 0, 1, 0] : Exponents 4) then (2 : ℂ) else if b = (![1, 0, 0, 1] : Exponents 4) then (1 : ℂ) else 0
theorem c41_hint13 : ∀ kk, ∑ b ∈ (monomialBasis 4 (blockRank 4 1)).toFinset, c41_cc13 b * ∏ i, c41_z kk i ^ b i =
    ∏ i, c41_z kk i ^ (variableExponent (1 : Fin 4) + variableExponent (3 : Fin 4)) i := by
  intro kk
  obtain ⟨k', rfl⟩ : ∃ k', kk = Fin.cast c41_br.symm k' := ⟨Fin.cast c41_br kk, by simp⟩
  rw [c41_sum]
  fin_cases k' <;> simp [c41_cc13, c41_zk, c41_Z, Fin.prod_univ_succ, c41_ve0, c41_ve1, c41_ve2, c41_ve3] <;> norm_num
noncomputable def c41_cc22 : Exponents 4 → ℂ := fun b => if b = (![0, 0, 0, 0] : Exponents 4) then ((-7 : ℂ) / 4) else if b = (![1, 0, 0, 0] : Exponents 4) then ((-3 : ℂ) / 4) else if b = (![0, 1, 0, 0] : Exponents 4) then ((-7 : ℂ) / 4) else if b = (![0, 0, 1, 0] : Exponents 4) then ((15 : ℂ) / 4) else if b = (![0, 0, 0, 1] : Exponents 4) then ((3 : ℂ) / 4) else if b = (![2, 0, 0, 0] : Exponents 4) then (3 : ℂ) else if b = (![1, 1, 0, 0] : Exponents 4) then ((9 : ℂ) / 4) else if b = (![1, 0, 1, 0] : Exponents 4) then ((-13 : ℂ) / 4) else if b = (![1, 0, 0, 1] : Exponents 4) then ((-5 : ℂ) / 4) else 0
theorem c41_hint22 : ∀ kk, ∑ b ∈ (monomialBasis 4 (blockRank 4 1)).toFinset, c41_cc22 b * ∏ i, c41_z kk i ^ b i =
    ∏ i, c41_z kk i ^ (variableExponent (2 : Fin 4) + variableExponent (2 : Fin 4)) i := by
  intro kk
  obtain ⟨k', rfl⟩ : ∃ k', kk = Fin.cast c41_br.symm k' := ⟨Fin.cast c41_br kk, by simp⟩
  rw [c41_sum]
  fin_cases k' <;> simp [c41_cc22, c41_zk, c41_Z, Fin.prod_univ_succ, c41_ve0, c41_ve1, c41_ve2, c41_ve3] <;> norm_num
noncomputable def c41_cc23 : Exponents 4 → ℂ := fun b => if b = (![0, 0, 0, 0] : Exponents 4) then ((1 : ℂ) / 4) else if b = (![1, 0, 0, 0] : Exponents 4) then ((1 : ℂ) / 4) else if b = (![0, 1, 0, 0] : Exponents 4) then ((1 : ℂ) / 4) else if b = (![0, 0, 1, 0] : Exponents 4) then ((1 : ℂ) / 4) else if b = (![0, 0, 0, 1] : Exponents 4) then ((1 : ℂ) / 4) else if b = (![1, 1, 0, 0] : Exponents 4) then ((1 : ℂ) / 4) else if b = (![1, 0, 1, 0] : Exponents 4) then ((-3 : ℂ) / 4) else if b = (![1, 0, 0, 1] : Exponents 4) then ((1 : ℂ) / 4) else 0
theorem c41_hint23 : ∀ kk, ∑ b ∈ (monomialBasis 4 (blockRank 4 1)).toFinset, c41_cc23 b * ∏ i, c41_z kk i ^ b i =
    ∏ i, c41_z kk i ^ (variableExponent (2 : Fin 4) + variableExponent (3 : Fin 4)) i := by
  intro kk
  obtain ⟨k', rfl⟩ : ∃ k', kk = Fin.cast c41_br.symm k' := ⟨Fin.cast c41_br kk, by simp⟩
  rw [c41_sum]
  fin_cases k' <;> simp [c41_cc23, c41_zk, c41_Z, Fin.prod_univ_succ, c41_ve0, c41_ve1, c41_ve2, c41_ve3] <;> norm_num
noncomputable def c41_cc33 : Exponents 4 → ℂ := fun b => if b = (![0, 0, 0, 0] : Exponents 4) then ((-3 : ℂ) / 4) else if b = (![1, 0, 0, 0] : Exponents 4) then ((-3 : ℂ) / 4) else if b = (![0, 1, 0, 0] : Exponents 4) then ((-3 : ℂ) / 4) else if b = (![0, 0, 1, 0] : Exponents 4) then ((7 : ℂ) / 4) else if b = (![0, 0, 0, 1] : Exponents 4) then ((3 : ℂ) / 4) else if b = (![2, 0, 0, 0] : Exponents 4) then (2 : ℂ) else if b = (![1, 1, 0, 0] : Exponents 4) then ((5 : ℂ) / 4) else if b = (![1, 0, 1, 0] : Exponents 4) then ((-9 : ℂ) / 4) else if b = (![1, 0, 0, 1] : Exponents 4) then ((-1 : ℂ) / 4) else 0
theorem c41_hint33 : ∀ kk, ∑ b ∈ (monomialBasis 4 (blockRank 4 1)).toFinset, c41_cc33 b * ∏ i, c41_z kk i ^ b i =
    ∏ i, c41_z kk i ^ (variableExponent (3 : Fin 4) + variableExponent (3 : Fin 4)) i := by
  intro kk
  obtain ⟨k', rfl⟩ : ∃ k', kk = Fin.cast c41_br.symm k' := ⟨Fin.cast c41_br kk, by simp⟩
  rw [c41_sum]
  fin_cases k' <;> simp [c41_cc33, c41_zk, c41_Z, Fin.prod_univ_succ, c41_ve0, c41_ve1, c41_ve2, c41_ve3] <;> norm_num
theorem c41_mv (γ : Exponents 4) (h : IsMomentVariable (blockRank 4 1) γ) : γ ∈ ([(![2, 0, 0, 3] : Exponents 4), (![2, 0, 1, 2] : Exponents 4), (![2, 0, 2, 1] : Exponents 4), (![2, 0, 3, 0] : Exponents 4), (![2, 1, 0, 2] : Exponents 4), (![2, 1, 1, 1] : Exponents 4), (![2, 1, 2, 0] : Exponents 4), (![2, 2, 0, 1] : Exponents 4), (![2, 2, 1, 0] : Exponents 4), (![2, 3, 0, 0] : Exponents 4), (![3, 0, 0, 2] : Exponents 4), (![3, 0, 1, 1] : Exponents 4), (![3, 0, 2, 0] : Exponents 4), (![3, 1, 0, 1] : Exponents 4), (![3, 1, 1, 0] : Exponents 4), (![3, 2, 0, 0] : Exponents 4), (![4, 0, 0, 1] : Exponents 4), (![4, 0, 1, 0] : Exponents 4), (![4, 1, 0, 0] : Exponents 4), (![5, 0, 0, 0] : Exponents 4)] : List (Exponents 4)) := by
  obtain ⟨α, β, i, ⟨hα, hα2⟩, ⟨hβ, hβ2⟩, rfl⟩ := h
  rw [c41_mb] at hα hβ
  have key : ∀ α ∈ ([(![0, 0, 0, 0] : Exponents 4), (![1, 0, 0, 0] : Exponents 4), (![0, 1, 0, 0] : Exponents 4), (![0, 0, 1, 0] : Exponents 4), (![0, 0, 0, 1] : Exponents 4), (![2, 0, 0, 0] : Exponents 4), (![1, 1, 0, 0] : Exponents 4), (![1, 0, 1, 0] : Exponents 4), (![1, 0, 0, 1] : Exponents 4)] : List (Exponents 4)), ∀ β ∈ ([(![0, 0, 0, 0] : Exponents 4), (![1, 0, 0, 0] : Exponents 4), (![0, 1, 0, 0] : Exponents 4), (![0, 0, 1, 0] : Exponents 4), (![0, 0, 0, 1] : Exponents 4), (![2, 0, 0, 0] : Exponents 4), (![1, 1, 0, 0] : Exponents 4), (![1, 0, 1, 0] : Exponents 4), (![1, 0, 0, 1] : Exponents 4)] : List (Exponents 4)), ∀ i : Fin 4,
      degree α = 2 → degree β = 2 → α + β + variableExponent i ∈ ([(![2, 0, 0, 3] : Exponents 4), (![2, 0, 1, 2] : Exponents 4), (![2, 0, 2, 1] : Exponents 4), (![2, 0, 3, 0] : Exponents 4), (![2, 1, 0, 2] : Exponents 4), (![2, 1, 1, 1] : Exponents 4), (![2, 1, 2, 0] : Exponents 4), (![2, 2, 0, 1] : Exponents 4), (![2, 2, 1, 0] : Exponents 4), (![2, 3, 0, 0] : Exponents 4), (![3, 0, 0, 2] : Exponents 4), (![3, 0, 1, 1] : Exponents 4), (![3, 0, 2, 0] : Exponents 4), (![3, 1, 0, 1] : Exponents 4), (![3, 1, 1, 0] : Exponents 4), (![3, 2, 0, 0] : Exponents 4), (![4, 0, 0, 1] : Exponents 4), (![4, 0, 1, 0] : Exponents 4), (![4, 1, 0, 0] : Exponents 4), (![5, 0, 0, 0] : Exponents 4)] : List (Exponents 4)) := by decide +kernel
  exact key α hα β hβ i hα2 hβ2
set_option maxHeartbeats 4000000 in
theorem c41_e1 : ∀ y : Exponents 4 → ℂ, (∀ γ, ¬ IsMomentVariable (blockRank 4 1) γ → y γ = 0) →
    SatisfiesE1 (blockRank 4 1) (moment c41_z c41_w) y → y = 0 := by
  intro y hy hE
  have e0 := (linearPart_eq_zero_iff c41_z c41_w c41_nd c41_det (basis_degree_le (by norm_num)) y
    ((![2, 0, 0, 0] : Exponents 4) + variableExponent (0 : Fin 4)) (variableExponent (1 : Fin 4) + variableExponent (1 : Fin 4))
    (by decide) (by decide) c41_cc11 c41_hint11).mp
    (hE (![2, 0, 0, 0] : Exponents 4) ⟨by rw [c41_mb]; decide, by decide⟩ 1 (by rw [c41_mb]; decide) 0 1 (by decide) ⟨by rw [c41_mb]; decide, by decide⟩ (fun h => by have h1 := h.1; rw [c41_mb] at h1; revert h1; decide))
  rw [c41_sum] at e0; simp [c41_cc11, c41_ve0, c41_ve1, c41_ve2, c41_ve3, degree, Fin.sum_univ_succ] at e0
  have e1 := (linearPart_eq_zero_iff c41_z c41_w c41_nd c41_det (basis_degree_le (by norm_num)) y
    ((![2, 0, 0, 0] : Exponents 4) + variableExponent (0 : Fin 4)) (variableExponent (1 : Fin 4) + variableExponent (2 : Fin 4))
    (by decide) (by decide) c41_cc12 c41_hint12).mp
    (hE (![2, 0, 0, 0] : Exponents 4) ⟨by rw [c41_mb]; decide, by decide⟩ 1 (by rw [c41_mb]; decide) 0 2 (by decide) ⟨by rw [c41_mb]; decide, by decide⟩ (fun h => by have h1 := h.1; rw [c41_mb] at h1; revert h1; decide))
  rw [c41_sum] at e1; simp [c41_cc12, c41_ve0, c41_ve1, c41_ve2, c41_ve3, degree, Fin.sum_univ_succ] at e1
  have e2 := (linearPart_eq_zero_iff c41_z c41_w c41_nd c41_det (basis_degree_le (by norm_num)) y
    ((![2, 0, 0, 0] : Exponents 4) + variableExponent (0 : Fin 4)) (variableExponent (1 : Fin 4) + variableExponent (3 : Fin 4))
    (by decide) (by decide) c41_cc13 c41_hint13).mp
    (hE (![2, 0, 0, 0] : Exponents 4) ⟨by rw [c41_mb]; decide, by decide⟩ 1 (by rw [c41_mb]; decide) 0 3 (by decide) ⟨by rw [c41_mb]; decide, by decide⟩ (fun h => by have h1 := h.1; rw [c41_mb] at h1; revert h1; decide))
  rw [c41_sum] at e2; simp [c41_cc13, c41_ve0, c41_ve1, c41_ve2, c41_ve3, degree, Fin.sum_univ_succ] at e2
  have e3 := (linearPart_eq_zero_iff c41_z c41_w c41_nd c41_det (basis_degree_le (by norm_num)) y
    ((![2, 0, 0, 0] : Exponents 4) + variableExponent (0 : Fin 4)) (variableExponent (2 : Fin 4) + variableExponent (2 : Fin 4))
    (by decide) (by decide) c41_cc22 c41_hint22).mp
    (hE (![2, 0, 0, 0] : Exponents 4) ⟨by rw [c41_mb]; decide, by decide⟩ 2 (by rw [c41_mb]; decide) 0 2 (by decide) ⟨by rw [c41_mb]; decide, by decide⟩ (fun h => by have h1 := h.1; rw [c41_mb] at h1; revert h1; decide))
  rw [c41_sum] at e3; simp [c41_cc22, c41_ve0, c41_ve1, c41_ve2, c41_ve3, degree, Fin.sum_univ_succ] at e3
  have e4 := (linearPart_eq_zero_iff c41_z c41_w c41_nd c41_det (basis_degree_le (by norm_num)) y
    ((![2, 0, 0, 0] : Exponents 4) + variableExponent (0 : Fin 4)) (variableExponent (2 : Fin 4) + variableExponent (3 : Fin 4))
    (by decide) (by decide) c41_cc23 c41_hint23).mp
    (hE (![2, 0, 0, 0] : Exponents 4) ⟨by rw [c41_mb]; decide, by decide⟩ 2 (by rw [c41_mb]; decide) 0 3 (by decide) ⟨by rw [c41_mb]; decide, by decide⟩ (fun h => by have h1 := h.1; rw [c41_mb] at h1; revert h1; decide))
  rw [c41_sum] at e4; simp [c41_cc23, c41_ve0, c41_ve1, c41_ve2, c41_ve3, degree, Fin.sum_univ_succ] at e4
  have e5 := (linearPart_eq_zero_iff c41_z c41_w c41_nd c41_det (basis_degree_le (by norm_num)) y
    ((![2, 0, 0, 0] : Exponents 4) + variableExponent (0 : Fin 4)) (variableExponent (3 : Fin 4) + variableExponent (3 : Fin 4))
    (by decide) (by decide) c41_cc33 c41_hint33).mp
    (hE (![2, 0, 0, 0] : Exponents 4) ⟨by rw [c41_mb]; decide, by decide⟩ 3 (by rw [c41_mb]; decide) 0 3 (by decide) ⟨by rw [c41_mb]; decide, by decide⟩ (fun h => by have h1 := h.1; rw [c41_mb] at h1; revert h1; decide))
  rw [c41_sum] at e5; simp [c41_cc33, c41_ve0, c41_ve1, c41_ve2, c41_ve3, degree, Fin.sum_univ_succ] at e5
  have e6 := (linearPart_eq_zero_iff c41_z c41_w c41_nd c41_det (basis_degree_le (by norm_num)) y
    ((![1, 1, 0, 0] : Exponents 4) + variableExponent (0 : Fin 4)) (variableExponent (1 : Fin 4) + variableExponent (1 : Fin 4))
    (by decide) (by decide) c41_cc11 c41_hint11).mp
    (hE (![1, 1, 0, 0] : Exponents 4) ⟨by rw [c41_mb]; decide, by decide⟩ 1 (by rw [c41_mb]; decide) 0 1 (by decide) ⟨by rw [c41_mb]; decide, by decide⟩ (fun h => by have h1 := h.1; rw [c41_mb] at h1; revert h1; decide))
  rw [c41_sum] at e6; simp [c41_cc11, c41_ve0, c41_ve1, c41_ve2, c41_ve3, degree, Fin.sum_univ_succ] at e6
  have e7 := (linearPart_eq_zero_iff c41_z c41_w c41_nd c41_det (basis_degree_le (by norm_num)) y
    ((![1, 1, 0, 0] : Exponents 4) + variableExponent (0 : Fin 4)) (variableExponent (1 : Fin 4) + variableExponent (2 : Fin 4))
    (by decide) (by decide) c41_cc12 c41_hint12).mp
    (hE (![1, 1, 0, 0] : Exponents 4) ⟨by rw [c41_mb]; decide, by decide⟩ 1 (by rw [c41_mb]; decide) 0 2 (by decide) ⟨by rw [c41_mb]; decide, by decide⟩ (fun h => by have h1 := h.1; rw [c41_mb] at h1; revert h1; decide))
  rw [c41_sum] at e7; simp [c41_cc12, c41_ve0, c41_ve1, c41_ve2, c41_ve3, degree, Fin.sum_univ_succ] at e7
  have e8 := (linearPart_eq_zero_iff c41_z c41_w c41_nd c41_det (basis_degree_le (by norm_num)) y
    ((![1, 1, 0, 0] : Exponents 4) + variableExponent (0 : Fin 4)) (variableExponent (1 : Fin 4) + variableExponent (3 : Fin 4))
    (by decide) (by decide) c41_cc13 c41_hint13).mp
    (hE (![1, 1, 0, 0] : Exponents 4) ⟨by rw [c41_mb]; decide, by decide⟩ 1 (by rw [c41_mb]; decide) 0 3 (by decide) ⟨by rw [c41_mb]; decide, by decide⟩ (fun h => by have h1 := h.1; rw [c41_mb] at h1; revert h1; decide))
  rw [c41_sum] at e8; simp [c41_cc13, c41_ve0, c41_ve1, c41_ve2, c41_ve3, degree, Fin.sum_univ_succ] at e8
  have e9 := (linearPart_eq_zero_iff c41_z c41_w c41_nd c41_det (basis_degree_le (by norm_num)) y
    ((![1, 1, 0, 0] : Exponents 4) + variableExponent (0 : Fin 4)) (variableExponent (2 : Fin 4) + variableExponent (2 : Fin 4))
    (by decide) (by decide) c41_cc22 c41_hint22).mp
    (hE (![1, 1, 0, 0] : Exponents 4) ⟨by rw [c41_mb]; decide, by decide⟩ 2 (by rw [c41_mb]; decide) 0 2 (by decide) ⟨by rw [c41_mb]; decide, by decide⟩ (fun h => by have h1 := h.1; rw [c41_mb] at h1; revert h1; decide))
  rw [c41_sum] at e9; simp [c41_cc22, c41_ve0, c41_ve1, c41_ve2, c41_ve3, degree, Fin.sum_univ_succ] at e9
  have e10 := (linearPart_eq_zero_iff c41_z c41_w c41_nd c41_det (basis_degree_le (by norm_num)) y
    ((![1, 1, 0, 0] : Exponents 4) + variableExponent (0 : Fin 4)) (variableExponent (2 : Fin 4) + variableExponent (3 : Fin 4))
    (by decide) (by decide) c41_cc23 c41_hint23).mp
    (hE (![1, 1, 0, 0] : Exponents 4) ⟨by rw [c41_mb]; decide, by decide⟩ 2 (by rw [c41_mb]; decide) 0 3 (by decide) ⟨by rw [c41_mb]; decide, by decide⟩ (fun h => by have h1 := h.1; rw [c41_mb] at h1; revert h1; decide))
  rw [c41_sum] at e10; simp [c41_cc23, c41_ve0, c41_ve1, c41_ve2, c41_ve3, degree, Fin.sum_univ_succ] at e10
  have e11 := (linearPart_eq_zero_iff c41_z c41_w c41_nd c41_det (basis_degree_le (by norm_num)) y
    ((![1, 1, 0, 0] : Exponents 4) + variableExponent (0 : Fin 4)) (variableExponent (3 : Fin 4) + variableExponent (3 : Fin 4))
    (by decide) (by decide) c41_cc33 c41_hint33).mp
    (hE (![1, 1, 0, 0] : Exponents 4) ⟨by rw [c41_mb]; decide, by decide⟩ 3 (by rw [c41_mb]; decide) 0 3 (by decide) ⟨by rw [c41_mb]; decide, by decide⟩ (fun h => by have h1 := h.1; rw [c41_mb] at h1; revert h1; decide))
  rw [c41_sum] at e11; simp [c41_cc33, c41_ve0, c41_ve1, c41_ve2, c41_ve3, degree, Fin.sum_univ_succ] at e11
  have e12 := (linearPart_eq_zero_iff c41_z c41_w c41_nd c41_det (basis_degree_le (by norm_num)) y
    ((![1, 0, 1, 0] : Exponents 4) + variableExponent (0 : Fin 4)) (variableExponent (1 : Fin 4) + variableExponent (1 : Fin 4))
    (by decide) (by decide) c41_cc11 c41_hint11).mp
    (hE (![1, 0, 1, 0] : Exponents 4) ⟨by rw [c41_mb]; decide, by decide⟩ 1 (by rw [c41_mb]; decide) 0 1 (by decide) ⟨by rw [c41_mb]; decide, by decide⟩ (fun h => by have h1 := h.1; rw [c41_mb] at h1; revert h1; decide))
  rw [c41_sum] at e12; simp [c41_cc11, c41_ve0, c41_ve1, c41_ve2, c41_ve3, degree, Fin.sum_univ_succ] at e12
  have e13 := (linearPart_eq_zero_iff c41_z c41_w c41_nd c41_det (basis_degree_le (by norm_num)) y
    ((![1, 0, 1, 0] : Exponents 4) + variableExponent (0 : Fin 4)) (variableExponent (1 : Fin 4) + variableExponent (2 : Fin 4))
    (by decide) (by decide) c41_cc12 c41_hint12).mp
    (hE (![1, 0, 1, 0] : Exponents 4) ⟨by rw [c41_mb]; decide, by decide⟩ 1 (by rw [c41_mb]; decide) 0 2 (by decide) ⟨by rw [c41_mb]; decide, by decide⟩ (fun h => by have h1 := h.1; rw [c41_mb] at h1; revert h1; decide))
  rw [c41_sum] at e13; simp [c41_cc12, c41_ve0, c41_ve1, c41_ve2, c41_ve3, degree, Fin.sum_univ_succ] at e13
  have e14 := (linearPart_eq_zero_iff c41_z c41_w c41_nd c41_det (basis_degree_le (by norm_num)) y
    ((![1, 0, 1, 0] : Exponents 4) + variableExponent (0 : Fin 4)) (variableExponent (1 : Fin 4) + variableExponent (3 : Fin 4))
    (by decide) (by decide) c41_cc13 c41_hint13).mp
    (hE (![1, 0, 1, 0] : Exponents 4) ⟨by rw [c41_mb]; decide, by decide⟩ 1 (by rw [c41_mb]; decide) 0 3 (by decide) ⟨by rw [c41_mb]; decide, by decide⟩ (fun h => by have h1 := h.1; rw [c41_mb] at h1; revert h1; decide))
  rw [c41_sum] at e14; simp [c41_cc13, c41_ve0, c41_ve1, c41_ve2, c41_ve3, degree, Fin.sum_univ_succ] at e14
  have e15 := (linearPart_eq_zero_iff c41_z c41_w c41_nd c41_det (basis_degree_le (by norm_num)) y
    ((![1, 0, 1, 0] : Exponents 4) + variableExponent (0 : Fin 4)) (variableExponent (2 : Fin 4) + variableExponent (2 : Fin 4))
    (by decide) (by decide) c41_cc22 c41_hint22).mp
    (hE (![1, 0, 1, 0] : Exponents 4) ⟨by rw [c41_mb]; decide, by decide⟩ 2 (by rw [c41_mb]; decide) 0 2 (by decide) ⟨by rw [c41_mb]; decide, by decide⟩ (fun h => by have h1 := h.1; rw [c41_mb] at h1; revert h1; decide))
  rw [c41_sum] at e15; simp [c41_cc22, c41_ve0, c41_ve1, c41_ve2, c41_ve3, degree, Fin.sum_univ_succ] at e15
  have e16 := (linearPart_eq_zero_iff c41_z c41_w c41_nd c41_det (basis_degree_le (by norm_num)) y
    ((![1, 0, 1, 0] : Exponents 4) + variableExponent (0 : Fin 4)) (variableExponent (2 : Fin 4) + variableExponent (3 : Fin 4))
    (by decide) (by decide) c41_cc23 c41_hint23).mp
    (hE (![1, 0, 1, 0] : Exponents 4) ⟨by rw [c41_mb]; decide, by decide⟩ 2 (by rw [c41_mb]; decide) 0 3 (by decide) ⟨by rw [c41_mb]; decide, by decide⟩ (fun h => by have h1 := h.1; rw [c41_mb] at h1; revert h1; decide))
  rw [c41_sum] at e16; simp [c41_cc23, c41_ve0, c41_ve1, c41_ve2, c41_ve3, degree, Fin.sum_univ_succ] at e16
  have e17 := (linearPart_eq_zero_iff c41_z c41_w c41_nd c41_det (basis_degree_le (by norm_num)) y
    ((![1, 0, 1, 0] : Exponents 4) + variableExponent (0 : Fin 4)) (variableExponent (3 : Fin 4) + variableExponent (3 : Fin 4))
    (by decide) (by decide) c41_cc33 c41_hint33).mp
    (hE (![1, 0, 1, 0] : Exponents 4) ⟨by rw [c41_mb]; decide, by decide⟩ 3 (by rw [c41_mb]; decide) 0 3 (by decide) ⟨by rw [c41_mb]; decide, by decide⟩ (fun h => by have h1 := h.1; rw [c41_mb] at h1; revert h1; decide))
  rw [c41_sum] at e17; simp [c41_cc33, c41_ve0, c41_ve1, c41_ve2, c41_ve3, degree, Fin.sum_univ_succ] at e17
  have e18 := (linearPart_eq_zero_iff c41_z c41_w c41_nd c41_det (basis_degree_le (by norm_num)) y
    ((![1, 0, 0, 1] : Exponents 4) + variableExponent (0 : Fin 4)) (variableExponent (1 : Fin 4) + variableExponent (1 : Fin 4))
    (by decide) (by decide) c41_cc11 c41_hint11).mp
    (hE (![1, 0, 0, 1] : Exponents 4) ⟨by rw [c41_mb]; decide, by decide⟩ 1 (by rw [c41_mb]; decide) 0 1 (by decide) ⟨by rw [c41_mb]; decide, by decide⟩ (fun h => by have h1 := h.1; rw [c41_mb] at h1; revert h1; decide))
  rw [c41_sum] at e18; simp [c41_cc11, c41_ve0, c41_ve1, c41_ve2, c41_ve3, degree, Fin.sum_univ_succ] at e18
  have e23 := (linearPart_eq_zero_iff c41_z c41_w c41_nd c41_det (basis_degree_le (by norm_num)) y
    ((![1, 0, 0, 1] : Exponents 4) + variableExponent (0 : Fin 4)) (variableExponent (3 : Fin 4) + variableExponent (3 : Fin 4))
    (by decide) (by decide) c41_cc33 c41_hint33).mp
    (hE (![1, 0, 0, 1] : Exponents 4) ⟨by rw [c41_mb]; decide, by decide⟩ 3 (by rw [c41_mb]; decide) 0 3 (by decide) ⟨by rw [c41_mb]; decide, by decide⟩ (fun h => by have h1 := h.1; rw [c41_mb] at h1; revert h1; decide))
  rw [c41_sum] at e23; simp [c41_cc33, c41_ve0, c41_ve1, c41_ve2, c41_ve3, degree, Fin.sum_univ_succ] at e23
  have r0 : ((5 : ℂ) / 2) * y (![4, 0, 0, 1] : Exponents 4) + ((27 : ℂ) / 2) * y (![4, 0, 1, 0] : Exponents 4) + ((-9 : ℂ) / 2) * y (![4, 1, 0, 0] : Exponents 4) + ((-23 : ℂ) / 2) * y (![5, 0, 0, 0] : Exponents 4) = 0 := by
    linear_combination (-2 : ℂ) * e0 + (3 : ℂ) * e1 + ((1 : ℂ) / 2) * e2 + ((1 : ℂ) / 2) * e3 + ((1 : ℂ) / 2) * e4 + (-1 : ℂ) * e7 + (1 : ℂ) * e12
  have r1 : ((-7 : ℂ) / 4) * y (![4, 0, 0, 1] : Exponents 4) + ((9 : ℂ) / 4) * y (![4, 0, 1, 0] : Exponents 4) + ((5 : ℂ) / 4) * y (![4, 1, 0, 0] : Exponents 4) + (-5 : ℂ) * y (![5, 0, 0, 0] : Exponents 4) = 0 := by
    linear_combination ((-9 : ℂ) / 4) * e0 + ((21 : ℂ) / 4) * e1 + ((5 : ℂ) / 4) * e2 + ((-7 : ℂ) / 2) * e3 + ((-1 : ℂ) / 2) * e4 + (-1 : ℂ) * e9 + (1 : ℂ) * e13
  have r2 : ((9 : ℂ) / 4) * y (![4, 0, 0, 1] : Exponents 4) + ((29 : ℂ) / 4) * y (![4, 0, 1, 0] : Exponents 4) + ((-15 : ℂ) / 4) * y (![4, 1, 0, 0] : Exponents 4) + ((-9 : ℂ) / 2) * y (![5, 0, 0, 0] : Exponents 4) = 0 := by
    linear_combination ((-1 : ℂ) / 4) * e0 + ((-3 : ℂ) / 4) * e1 + ((-1 : ℂ) / 4) * e2 + (2 : ℂ) * e3 + (1 : ℂ) * e4 + (-1 : ℂ) * e10 + (1 : ℂ) * e14
  have r3 : ((3 : ℂ) / 4) * y (![4, 0, 0, 1] : Exponents 4) + ((-13 : ℂ) / 4) * y (![4, 0, 1, 0] : Exponents 4) + ((-1 : ℂ) / 4) * y (![4, 1, 0, 0] : Exponents 4) + ((7 : ℂ) / 2) * y (![5, 0, 0, 0] : Exponents 4) = 0 := by
    linear_combination ((3 : ℂ) / 2) * e0 + (-2 : ℂ) * e1 + ((-3 : ℂ) / 2) * e2 + ((1 : ℂ) / 2) * e4 + ((1 : ℂ) / 2) * e5 + (-1 : ℂ) * e8 + (1 : ℂ) * e18
  have m16 : y (![4, 0, 0, 1] : Exponents 4) = 0 := by
    linear_combination ((98 : ℂ) / 73) * r0 + ((-68 : ℂ) / 73) * r1 + ((-143 : ℂ) / 73) * r2 + ((41 : ℂ) / 73) * r3
  have m17 : y (![4, 0, 1, 0] : Exponents 4) = 0 := by
    linear_combination ((3 : ℂ) / 146) * r0 + ((-87 : ℂ) / 146) * r1 + ((-23 : ℂ) / 146) * r2 + ((-72 : ℂ) / 73) * r3
  have m18 : y (![4, 1, 0, 0] : Exponents 4) = 0 := by
    linear_combination ((157 : ℂ) / 146) * r0 + ((-173 : ℂ) / 146) * r1 + ((-279 : ℂ) / 146) * r2 + ((-45 : ℂ) / 73) * r3
  have m19 : y (![5, 0, 0, 0] : Exponents 4) = 0 := by
    linear_combination ((-14 : ℂ) / 73) * r0 + ((-32 : ℂ) / 73) * r1 + ((10 : ℂ) / 73) * r2 + ((-58 : ℂ) / 73) * r3
  have m10 : y (![3, 0, 0, 2] : Exponents 4) = 0 := by
    linear_combination e5 + ((-1 : ℂ) / 4) * m16 + ((-9 : ℂ) / 4) * m17 + ((5 : ℂ) / 4) * m18 + (2 : ℂ) * m19
  have m11 : y (![3, 0, 1, 1] : Exponents 4) = 0 := by
    linear_combination e4 + ((1 : ℂ) / 4) * m16 + ((-3 : ℂ) / 4) * m17 + ((1 : ℂ) / 4) * m18
  have m12 : y (![3, 0, 2, 0] : Exponents 4) = 0 := by
    linear_combination e3 + ((-5 : ℂ) / 4) * m16 + ((-13 : ℂ) / 4) * m17 + ((9 : ℂ) / 4) * m18 + (3 : ℂ) * m19
  have m13 : y (![3, 1, 0, 1] : Exponents 4) = 0 := by
    linear_combination e2 + (1 : ℂ) * m16 + (2 : ℂ) * m17 + ((-3 : ℂ) / 2) * m18 + (-2 : ℂ) * m19
  have m14 : y (![3, 1, 1, 0] : Exponents 4) = 0 := by
    linear_combination e1 + ((-1 : ℂ) / 2) * m16 + ((-7 : ℂ) / 2) * m17 + (2 : ℂ) * m18 + (3 : ℂ) * m19
  have m15 : y (![3, 2, 0, 0] : Exponents 4) = 0 := by
    linear_combination e0 + ((1 : ℂ) / 2) * m16 + ((1 : ℂ) / 2) * m17 + ((-1 : ℂ) / 2) * m18 + (-1 : ℂ) * m19
  have m0 : y (![2, 0, 0, 3] : Exponents 4) = 0 := by
    linear_combination e23 + ((-1 : ℂ) / 4) * m10 + ((-9 : ℂ) / 4) * m11 + ((5 : ℂ) / 4) * m13 + (2 : ℂ) * m16
  have m1 : y (![2, 0, 1, 2] : Exponents 4) = 0 := by
    linear_combination e17 + ((-1 : ℂ) / 4) * m11 + ((-9 : ℂ) / 4) * m12 + ((5 : ℂ) / 4) * m14 + (2 : ℂ) * m17
  have m2 : y (![2, 0, 2, 1] : Exponents 4) = 0 := by
    linear_combination e16 + ((1 : ℂ) / 4) * m11 + ((-3 : ℂ) / 4) * m12 + ((1 : ℂ) / 4) * m14
  have m3 : y (![2, 0, 3, 0] : Exponents 4) = 0 := by
    linear_combination e15 + ((-5 : ℂ) / 4) * m11 + ((-13 : ℂ) / 4) * m12 + ((9 : ℂ) / 4) * m14 + (3 : ℂ) * m17
  have m4 : y (![2, 1, 0, 2] : Exponents 4) = 0 := by
    linear_combination e11 + ((-1 : ℂ) / 4) * m13 + ((-9 : ℂ) / 4) * m14 + ((5 : ℂ) / 4) * m15 + (2 : ℂ) * m18
  have m5 : y (![2, 1, 1, 1] : Exponents 4) = 0 := by
    linear_combination e10 + ((1 : ℂ) / 4) * m13 + ((-3 : ℂ) / 4) * m14 + ((1 : ℂ) / 4) * m15
  have m6 : y (![2, 1, 2, 0] : Exponents 4) = 0 := by
    linear_combination e9 + ((-5 : ℂ) / 4) * m13 + ((-13 : ℂ) / 4) * m14 + ((9 : ℂ) / 4) * m15 + (3 : ℂ) * m18
  have m7 : y (![2, 2, 0, 1] : Exponents 4) = 0 := by
    linear_combination e8 + (1 : ℂ) * m13 + (2 : ℂ) * m14 + ((-3 : ℂ) / 2) * m15 + (-2 : ℂ) * m18
  have m8 : y (![2, 2, 1, 0] : Exponents 4) = 0 := by
    linear_combination e7 + ((-1 : ℂ) / 2) * m13 + ((-7 : ℂ) / 2) * m14 + (2 : ℂ) * m15 + (3 : ℂ) * m18
  have m9 : y (![2, 3, 0, 0] : Exponents 4) = 0 := by
    linear_combination e6 + ((1 : ℂ) / 2) * m13 + ((1 : ℂ) / 2) * m14 + ((-1 : ℂ) / 2) * m15 + (-1 : ℂ) * m18
  funext γ
  show y γ = 0
  by_cases hγ : IsMomentVariable (blockRank 4 1) γ
  · have hm := c41_mv γ hγ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact m0
    · exact m1
    · exact m2
    · exact m3
    · exact m4
    · exact m5
    · exact m6
    · exact m7
    · exact m8
    · exact m9
    · exact m10
    · exact m11
    · exact m12
    · exact m13
    · exact m14
    · exact m15
    · exact m16
    · exact m17
    · exact m18
    · exact m19
  · exact hy γ hγ
def c41_p : Fin (1 + 1) → Fin (blockRank 4 1) := ![Fin.cast c41_br.symm 0, Fin.cast c41_br.symm 1]
theorem c41_cons_vec {m : ℕ} (a : ℂ) (f : Fin m → ℂ) : (Fin.cons a f : Fin (m + 1) → ℂ) = Matrix.vecCons a f := rfl
theorem c41_sig (hcn : 1 ≤ 4) : (Matrix.of fun k i : Fin (1 + 1) => (Fin.cons (1 : ℂ) (fun i' : Fin 1 => c41_z (c41_p k) (Fin.castLE hcn i')) : Fin (1 + 1) → ℂ) i).det ≠ 0 := by
  rw [Matrix.det_fin_two]
  simp only [c41_cons_vec]
  simp [c41_p, c41_zk, c41_Z, Fin.prod_univ_succ, Fin.castLE] <;> norm_num
theorem c41_ul (δ : Exponents 4) (h4 : degree δ = 4) (h2 : 2 ≤ (∑ i : Fin 4, if (i : ℕ) < 1 then δ i else 0)) : δ ∈ ([(![2, 0, 0, 2] : Exponents 4), (![2, 0, 1, 1] : Exponents 4), (![2, 0, 2, 0] : Exponents 4), (![2, 1, 0, 1] : Exponents 4), (![2, 1, 1, 0] : Exponents 4), (![2, 2, 0, 0] : Exponents 4), (![3, 0, 0, 1] : Exponents 4), (![3, 0, 1, 0] : Exponents 4), (![3, 1, 0, 0] : Exponents 4), (![4, 0, 0, 0] : Exponents 4)] : List (Exponents 4)) := by
  have key : ∀ a0 a1 a2 a3 : Fin 5, (a0 : ℕ) + (a1 : ℕ) + (a2 : ℕ) + (a3 : ℕ) = 4 → 2 ≤ (a0 : ℕ) → (![(a0 : ℕ), (a1 : ℕ), (a2 : ℕ), (a3 : ℕ)] : Exponents 4) ∈ ([(![2, 0, 0, 2] : Exponents 4), (![2, 0, 1, 1] : Exponents 4), (![2, 0, 2, 0] : Exponents 4), (![2, 1, 0, 1] : Exponents 4), (![2, 1, 1, 0] : Exponents 4), (![2, 2, 0, 0] : Exponents 4), (![3, 0, 0, 1] : Exponents 4), (![3, 0, 1, 0] : Exponents 4), (![3, 1, 0, 0] : Exponents 4), (![4, 0, 0, 0] : Exponents 4)] : List (Exponents 4)) := by decide +kernel
  have hd : δ = ![δ 0, δ 1, δ 2, δ 3] := by funext i; fin_cases i <;> rfl
  simp [degree, Fin.sum_univ_succ] at h4 h2
  rw [hd]; exact key ⟨δ 0, by omega⟩ ⟨δ 1, by omega⟩ ⟨δ 2, by omega⟩ ⟨δ 3, by omega⟩ (by simp only [Fin.val_mk]; omega) (by simp only [Fin.val_mk]; omega)
set_option maxHeartbeats 4000000 in
theorem c41_g (hcn : 1 ≤ 4) : ∀ cc : Exponents 4 → Exponents 4 → ℂ,
      (∀ θ k, ∑ b ∈ (monomialBasis 4 (blockRank 4 1)).toFinset, cc θ b * ∏ i, c41_z k i ^ b i = ∏ i, c41_z k i ^ θ i) →
    ∀ a : Fin 4 → Fin (1 + 1) → ℂ, (∀ j k, c41_z (c41_p k) j = ∑ i, a j i * (Fin.cons (1 : ℂ) (fun i' : Fin 1 => c41_z (c41_p k) (Fin.castLE hcn i')) : Fin (1 + 1) → ℂ) i) →
    ∀ u : Exponents 4 → ℂ,
      (∀ δ, (degree δ = 4 → (∑ i : Fin 4, if (i : ℕ) < 1 then δ i else 0) < 2) → u δ = 0) →
      (∀ η (j : Fin 4), degree η = 3 → 2 ≤ (∑ i : Fin 4, if (i : ℕ) < 1 then η i else 0) → 1 ≤ (j : ℕ) →
        u (η + variableExponent j) = ∑ i : Fin 1, a j i.succ * u (η + variableExponent (Fin.castLE hcn i))) →
      (∀ q θ, degree q = 2 → (∑ i : Fin 4, if (i : ℕ) < 1 then q i else 0) = 2 → degree θ = 2 → (∑ i : Fin 4, if (i : ℕ) < 1 then θ i else 0) = 0 →
        u (q + θ) = ∑ b ∈ (monomialBasis 4 (blockRank 4 1)).toFinset, if degree b = 2 then cc θ b * u (q + b) else 0) →
      u = 0 := by
  intro cc hcc a ha u hu hA hB
  have h11_0 := hcc (![0, 2, 0, 0] : Exponents 4) (Fin.cast c41_br.symm 0)
  rw [c41_sum] at h11_0; simp [c41_zk, c41_Z, Fin.prod_univ_succ] at h11_0
  have h11_1 := hcc (![0, 2, 0, 0] : Exponents 4) (Fin.cast c41_br.symm 1)
  rw [c41_sum] at h11_1; simp [c41_zk, c41_Z, Fin.prod_univ_succ] at h11_1
  have h11_2 := hcc (![0, 2, 0, 0] : Exponents 4) (Fin.cast c41_br.symm 2)
  rw [c41_sum] at h11_2; simp [c41_zk, c41_Z, Fin.prod_univ_succ] at h11_2
  have h11_3 := hcc (![0, 2, 0, 0] : Exponents 4) (Fin.cast c41_br.symm 3)
  rw [c41_sum] at h11_3; simp [c41_zk, c41_Z, Fin.prod_univ_succ] at h11_3
  have h11_4 := hcc (![0, 2, 0, 0] : Exponents 4) (Fin.cast c41_br.symm 4)
  rw [c41_sum] at h11_4; simp [c41_zk, c41_Z, Fin.prod_univ_succ] at h11_4
  have h11_5 := hcc (![0, 2, 0, 0] : Exponents 4) (Fin.cast c41_br.symm 5)
  rw [c41_sum] at h11_5; simp [c41_zk, c41_Z, Fin.prod_univ_succ] at h11_5
  have h11_6 := hcc (![0, 2, 0, 0] : Exponents 4) (Fin.cast c41_br.symm 6)
  rw [c41_sum] at h11_6; simp [c41_zk, c41_Z, Fin.prod_univ_succ] at h11_6
  have h11_7 := hcc (![0, 2, 0, 0] : Exponents 4) (Fin.cast c41_br.symm 7)
  rw [c41_sum] at h11_7; simp [c41_zk, c41_Z, Fin.prod_univ_succ] at h11_7
  have h11_8 := hcc (![0, 2, 0, 0] : Exponents 4) (Fin.cast c41_br.symm 8)
  rw [c41_sum] at h11_8; simp [c41_zk, c41_Z, Fin.prod_univ_succ] at h11_8
  have v11_5 : cc (![0, 2, 0, 0] : Exponents 4) (![2, 0, 0, 0] : Exponents 4) = (-1 : ℂ) := by
    linear_combination (2 : ℂ) * h11_0 + ((3 : ℂ) / 2) * h11_1 + (-4 : ℂ) * h11_3 + (-2 : ℂ) * h11_4 + ((-3 : ℂ) / 2) * h11_6 + (3 : ℂ) * h11_7 + (1 : ℂ) * h11_8
  have v11_6 : cc (![0, 2, 0, 0] : Exponents 4) (![1, 1, 0, 0] : Exponents 4) = ((-1 : ℂ) / 2) := by
    linear_combination ((3 : ℂ) / 4) * h11_0 + (1 : ℂ) * h11_1 + (-2 : ℂ) * h11_3 + ((-3 : ℂ) / 2) * h11_4 + ((1 : ℂ) / 8) * h11_5 + ((-7 : ℂ) / 8) * h11_6 + (2 : ℂ) * h11_7 + ((1 : ℂ) / 2) * h11_8
  have v11_7 : cc (![0, 2, 0, 0] : Exponents 4) (![1, 0, 1, 0] : Exponents 4) = ((1 : ℂ) / 2) := by
    linear_combination ((-9 : ℂ) / 4) * h11_0 + ((-3 : ℂ) / 2) * h11_1 + ((1 : ℂ) / 2) * h11_2 + (4 : ℂ) * h11_3 + ((5 : ℂ) / 2) * h11_4 + ((-1 : ℂ) / 8) * h11_5 + ((15 : ℂ) / 8) * h11_6 + (-4 : ℂ) * h11_7 + (-1 : ℂ) * h11_8
  have v11_8 : cc (![0, 2, 0, 0] : Exponents 4) (![1, 0, 0, 1] : Exponents 4) = ((1 : ℂ) / 2) := by
    linear_combination ((-1 : ℂ) / 4) * h11_0 + ((-1 : ℂ) / 2) * h11_1 + ((-1 : ℂ) / 2) * h11_2 + (1 : ℂ) * h11_3 + ((1 : ℂ) / 2) * h11_4 + ((-1 : ℂ) / 8) * h11_5 + ((7 : ℂ) / 8) * h11_6 + (-1 : ℂ) * h11_7
  have a1_0 := ha 1 0
  simp [Fin.sum_univ_succ, c41_p, c41_zk, c41_Z, Fin.prod_univ_succ, Fin.castLE] at a1_0
  have a1_1 := ha 1 1
  simp [Fin.sum_univ_succ, c41_p, c41_zk, c41_Z, Fin.prod_univ_succ, Fin.castLE] at a1_1
  have av1_1 : a 1 1 = (0 : ℂ) := by
    linear_combination ((-1 : ℂ) / 2) * a1_0 + ((1 : ℂ) / 2) * a1_1
  have a2_0 := ha 2 0
  simp [Fin.sum_univ_succ, c41_p, c41_zk, c41_Z, Fin.prod_univ_succ, Fin.castLE] at a2_0
  have a2_1 := ha 2 1
  simp [Fin.sum_univ_succ, c41_p, c41_zk, c41_Z, Fin.prod_univ_succ, Fin.castLE] at a2_1
  have av2_1 : a 2 1 = ((1 : ℂ) / 2) := by
    linear_combination ((-1 : ℂ) / 2) * a2_0 + ((1 : ℂ) / 2) * a2_1
  have a3_0 := ha 3 0
  simp [Fin.sum_univ_succ, c41_p, c41_zk, c41_Z, Fin.prod_univ_succ, Fin.castLE] at a3_0
  have a3_1 := ha 3 1
  simp [Fin.sum_univ_succ, c41_p, c41_zk, c41_Z, Fin.prod_univ_succ, Fin.castLE] at a3_1
  have av3_1 : a 3 1 = ((-1 : ℂ) / 2) := by
    linear_combination ((-1 : ℂ) / 2) * a3_0 + ((1 : ℂ) / 2) * a3_1
  have g0 := hA (![2, 0, 0, 1] : Exponents 4) 1 (by decide) (by decide) (by decide)
  simp [Fin.sum_univ_succ, c41_ve0, c41_ve1, c41_ve2, c41_ve3, Fin.castLE, av1_1] at g0
  have g1 := hA (![2, 0, 0, 1] : Exponents 4) 2 (by decide) (by decide) (by decide)
  simp [Fin.sum_univ_succ, c41_ve0, c41_ve1, c41_ve2, c41_ve3, Fin.castLE, av2_1] at g1
  have g2 := hA (![2, 0, 0, 1] : Exponents 4) 3 (by decide) (by decide) (by decide)
  simp [Fin.sum_univ_succ, c41_ve0, c41_ve1, c41_ve2, c41_ve3, Fin.castLE, av3_1] at g2
  have g3 := hA (![2, 0, 1, 0] : Exponents 4) 1 (by decide) (by decide) (by decide)
  simp [Fin.sum_univ_succ, c41_ve0, c41_ve1, c41_ve2, c41_ve3, Fin.castLE, av1_1] at g3
  have g4 := hA (![2, 0, 1, 0] : Exponents 4) 2 (by decide) (by decide) (by decide)
  simp [Fin.sum_univ_succ, c41_ve0, c41_ve1, c41_ve2, c41_ve3, Fin.castLE, av2_1] at g4
  have g5 := hA (![2, 0, 1, 0] : Exponents 4) 3 (by decide) (by decide) (by decide)
  simp [Fin.sum_univ_succ, c41_ve0, c41_ve1, c41_ve2, c41_ve3, Fin.castLE, av3_1] at g5
  have g6 := hA (![2, 1, 0, 0] : Exponents 4) 1 (by decide) (by decide) (by decide)
  simp [Fin.sum_univ_succ, c41_ve0, c41_ve1, c41_ve2, c41_ve3, Fin.castLE, av1_1] at g6
  have g7 := hA (![2, 1, 0, 0] : Exponents 4) 2 (by decide) (by decide) (by decide)
  simp [Fin.sum_univ_succ, c41_ve0, c41_ve1, c41_ve2, c41_ve3, Fin.castLE, av2_1] at g7
  have g8 := hA (![3, 0, 0, 0] : Exponents 4) 2 (by decide) (by decide) (by decide)
  simp [Fin.sum_univ_succ, c41_ve0, c41_ve1, c41_ve2, c41_ve3, Fin.castLE, av2_1] at g8
  have g9 := hB (![2, 0, 0, 0] : Exponents 4) (![0, 2, 0, 0] : Exponents 4) (by decide) (by decide) (by decide) (by decide)
  rw [c41_sum] at g9; simp [degree, Fin.sum_univ_succ, v11_5, v11_6, v11_7, v11_8] at g9
  have w0 : u (![2, 0, 0, 2] : Exponents 4) = 0 := by
    linear_combination ((3 : ℂ) / 4) * g1 + (1 : ℂ) * g2 + ((-1 : ℂ) / 4) * g3 + ((-3 : ℂ) / 4) * g5 + ((-1 : ℂ) / 4) * g6 + ((1 : ℂ) / 4) * g7 + ((1 : ℂ) / 2) * g8 + ((1 : ℂ) / 4) * g9
  have w1 : u (![2, 0, 1, 1] : Exponents 4) = 0 := by
    linear_combination ((1 : ℂ) / 4) * g1 + ((1 : ℂ) / 4) * g3 + ((3 : ℂ) / 4) * g5 + ((1 : ℂ) / 4) * g6 + ((-1 : ℂ) / 4) * g7 + ((-1 : ℂ) / 2) * g8 + ((-1 : ℂ) / 4) * g9
  have w2 : u (![2, 0, 2, 0] : Exponents 4) = 0 := by
    linear_combination ((-1 : ℂ) / 4) * g1 + ((-1 : ℂ) / 4) * g3 + (1 : ℂ) * g4 + ((1 : ℂ) / 4) * g5 + ((-1 : ℂ) / 4) * g6 + ((1 : ℂ) / 4) * g7 + ((1 : ℂ) / 2) * g8 + ((1 : ℂ) / 4) * g9
  have w3 : u (![2, 1, 0, 1] : Exponents 4) = 0 := by
    linear_combination (1 : ℂ) * g0
  have w4 : u (![2, 1, 1, 0] : Exponents 4) = 0 := by
    linear_combination (1 : ℂ) * g3
  have w5 : u (![2, 2, 0, 0] : Exponents 4) = 0 := by
    linear_combination (1 : ℂ) * g6
  have w6 : u (![3, 0, 0, 1] : Exponents 4) = 0 := by
    linear_combination ((-3 : ℂ) / 2) * g1 + ((1 : ℂ) / 2) * g3 + ((3 : ℂ) / 2) * g5 + ((1 : ℂ) / 2) * g6 + ((-1 : ℂ) / 2) * g7 + (-1 : ℂ) * g8 + ((-1 : ℂ) / 2) * g9
  have w7 : u (![3, 0, 1, 0] : Exponents 4) = 0 := by
    linear_combination ((-1 : ℂ) / 2) * g1 + ((-1 : ℂ) / 2) * g3 + ((1 : ℂ) / 2) * g5 + ((-1 : ℂ) / 2) * g6 + ((1 : ℂ) / 2) * g7 + (1 : ℂ) * g8 + ((1 : ℂ) / 2) * g9
  have w8 : u (![3, 1, 0, 0] : Exponents 4) = 0 := by
    linear_combination (2 : ℂ) * g3 + (-2 : ℂ) * g7
  have w9 : u (![4, 0, 0, 0] : Exponents 4) = 0 := by
    linear_combination (-1 : ℂ) * g1 + (-1 : ℂ) * g3 + (1 : ℂ) * g5 + (-1 : ℂ) * g6 + (1 : ℂ) * g7 + (1 : ℂ) * g9
  funext δ
  show u δ = 0
  by_cases hδ : δ ∈ ([(![2, 0, 0, 2] : Exponents 4), (![2, 0, 1, 1] : Exponents 4), (![2, 0, 2, 0] : Exponents 4), (![2, 1, 0, 1] : Exponents 4), (![2, 1, 1, 0] : Exponents 4), (![2, 2, 0, 0] : Exponents 4), (![3, 0, 0, 1] : Exponents 4), (![3, 0, 1, 0] : Exponents 4), (![3, 1, 0, 0] : Exponents 4), (![4, 0, 0, 0] : Exponents 4)] : List (Exponents 4))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hδ
    rcases hδ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact w0
    · exact w1
    · exact w2
    · exact w3
    · exact w4
    · exact w5
    · exact w6
    · exact w7
    · exact w8
    · exact w9
  · exact hu δ (fun h4 => by by_contra h2; exact hδ (c41_ul δ h4 (by omega)))

/-! ### Case (n, c) = (5, 2): r = 15 explicit integer points, weights 1. -/

theorem c52_br : blockRank 5 2 = 15 := by decide
theorem c52_mb : monomialBasis 5 (blockRank 5 2) = [(![0, 0, 0, 0, 0] : Exponents 5), (![1, 0, 0, 0, 0] : Exponents 5), (![0, 1, 0, 0, 0] : Exponents 5), (![0, 0, 1, 0, 0] : Exponents 5), (![0, 0, 0, 1, 0] : Exponents 5), (![0, 0, 0, 0, 1] : Exponents 5), (![2, 0, 0, 0, 0] : Exponents 5), (![1, 1, 0, 0, 0] : Exponents 5), (![1, 0, 1, 0, 0] : Exponents 5), (![1, 0, 0, 1, 0] : Exponents 5), (![1, 0, 0, 0, 1] : Exponents 5), (![0, 2, 0, 0, 0] : Exponents 5), (![0, 1, 1, 0, 0] : Exponents 5), (![0, 1, 0, 1, 0] : Exponents 5), (![0, 1, 0, 0, 1] : Exponents 5)] := by decide
theorem c52_nd : (monomialBasis 5 (blockRank 5 2)).Nodup := nodup_basis 5 2 (by norm_num)
theorem c52_sum (f : Exponents 5 → ℂ) : ∑ b ∈ (monomialBasis 5 (blockRank 5 2)).toFinset, f b =
    f (![0, 0, 0, 0, 0] : Exponents 5) + f (![1, 0, 0, 0, 0] : Exponents 5) + f (![0, 1, 0, 0, 0] : Exponents 5) + f (![0, 0, 1, 0, 0] : Exponents 5) + f (![0, 0, 0, 1, 0] : Exponents 5) + f (![0, 0, 0, 0, 1] : Exponents 5) + f (![2, 0, 0, 0, 0] : Exponents 5) + f (![1, 1, 0, 0, 0] : Exponents 5) + f (![1, 0, 1, 0, 0] : Exponents 5) + f (![1, 0, 0, 1, 0] : Exponents 5) + f (![1, 0, 0, 0, 1] : Exponents 5) + f (![0, 2, 0, 0, 0] : Exponents 5) + f (![0, 1, 1, 0, 0] : Exponents 5) + f (![0, 1, 0, 1, 0] : Exponents 5) + f (![0, 1, 0, 0, 1] : Exponents 5) := by
  rw [List.sum_toFinset _ c52_nd, c52_mb]; simp [add_assoc]
def c52_Z : Fin 15 → Fin 5 → ℤ := ![![-1, 0, -1, 1, 0],
  ![0, -1, -1, -1, -1],
  ![0, 1, 0, -1, -1],
  ![1, 1, 0, 0, -1],
  ![-1, 0, -1, -1, 1],
  ![0, 0, -1, -1, 0],
  ![0, 1, 1, 0, -1],
  ![1, 0, 1, 0, 1],
  ![-1, -1, -1, 0, 0],
  ![-1, 1, 0, -1, 0],
  ![1, 1, 0, 1, -1],
  ![0, 0, 1, 0, 0],
  ![0, -1, -1, 0, 0],
  ![-1, -1, -1, 0, 1],
  ![0, 1, 1, 1, 0]]
noncomputable def c52_z : Fin (blockRank 5 2) → Fin 5 → ℂ := fun k i => (c52_Z (Fin.cast c52_br k) i : ℂ)
noncomputable def c52_w : Fin (blockRank 5 2) → ℂ := fun _ => 1
theorem c52_zk (k : Fin 15) (i : Fin 5) : c52_z (Fin.cast c52_br.symm k) i = (c52_Z k i : ℂ) := by simp [c52_z]
theorem c52_det : (basisMatrix (r := blockRank 5 2) (moment c52_z c52_w)).det ≠ 0 := by
  rw [det_ne_zero_iff_inj c52_z c52_w (length_basis 5 2 (by norm_num)) c52_nd (fun _ => one_ne_zero)]
  intro v hv
  have h0 := hv (Fin.cast c52_br.symm 0)
  rw [c52_sum] at h0; simp [c52_zk, c52_Z, Fin.prod_univ_succ] at h0
  have h1 := hv (Fin.cast c52_br.symm 1)
  rw [c52_sum] at h1; simp [c52_zk, c52_Z, Fin.prod_univ_succ] at h1
  have h2 := hv (Fin.cast c52_br.symm 2)
  rw [c52_sum] at h2; simp [c52_zk, c52_Z, Fin.prod_univ_succ] at h2
  have h3 := hv (Fin.cast c52_br.symm 3)
  rw [c52_sum] at h3; simp [c52_zk, c52_Z, Fin.prod_univ_succ] at h3
  have h4 := hv (Fin.cast c52_br.symm 4)
  rw [c52_sum] at h4; simp [c52_zk, c52_Z, Fin.prod_univ_succ] at h4
  have h5 := hv (Fin.cast c52_br.symm 5)
  rw [c52_sum] at h5; simp [c52_zk, c52_Z, Fin.prod_univ_succ] at h5
  have h6 := hv (Fin.cast c52_br.symm 6)
  rw [c52_sum] at h6; simp [c52_zk, c52_Z, Fin.prod_univ_succ] at h6
  have h7 := hv (Fin.cast c52_br.symm 7)
  rw [c52_sum] at h7; simp [c52_zk, c52_Z, Fin.prod_univ_succ] at h7
  have h8 := hv (Fin.cast c52_br.symm 8)
  rw [c52_sum] at h8; simp [c52_zk, c52_Z, Fin.prod_univ_succ] at h8
  have h9 := hv (Fin.cast c52_br.symm 9)
  rw [c52_sum] at h9; simp [c52_zk, c52_Z, Fin.prod_univ_succ] at h9
  have h10 := hv (Fin.cast c52_br.symm 10)
  rw [c52_sum] at h10; simp [c52_zk, c52_Z, Fin.prod_univ_succ] at h10
  have h11 := hv (Fin.cast c52_br.symm 11)
  rw [c52_sum] at h11; simp [c52_zk, c52_Z, Fin.prod_univ_succ] at h11
  have h12 := hv (Fin.cast c52_br.symm 12)
  rw [c52_sum] at h12; simp [c52_zk, c52_Z, Fin.prod_univ_succ] at h12
  have h13 := hv (Fin.cast c52_br.symm 13)
  rw [c52_sum] at h13; simp [c52_zk, c52_Z, Fin.prod_univ_succ] at h13
  have h14 := hv (Fin.cast c52_br.symm 14)
  rw [c52_sum] at h14; simp [c52_zk, c52_Z, Fin.prod_univ_succ] at h14
  intro b hb
  rw [List.mem_toFinset, c52_mb] at hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · linear_combination ((5 : ℂ) / 58) * h0 + ((-19 : ℂ) / 116) * h1 + ((-1 : ℂ) / 58) * h3 + ((2 : ℂ) / 29) * h4 + ((10 : ℂ) / 29) * h5 + ((-5 : ℂ) / 116) * h6 + ((-3 : ℂ) / 58) * h7 + ((2 : ℂ) / 29) * h8 + ((-3 : ℂ) / 58) * h9 + ((2 : ℂ) / 29) * h10 + ((16 : ℂ) / 29) * h11 + ((31 : ℂ) / 116) * h12 + ((-5 : ℂ) / 29) * h13 + ((5 : ℂ) / 116) * h14
  · linear_combination ((-2 : ℂ) / 29) * h0 + ((-2 : ℂ) / 29) * h1 + ((12 : ℂ) / 29) * h3 + ((10 : ℂ) / 29) * h4 + ((-8 : ℂ) / 29) * h5 + ((1 : ℂ) / 29) * h6 + ((7 : ℂ) / 29) * h7 + ((-9 : ℂ) / 58) * h8 + ((-15 : ℂ) / 58) * h9 + ((-9 : ℂ) / 58) * h10 + ((-7 : ℂ) / 29) * h11 + ((17 : ℂ) / 29) * h12 + ((-21 : ℂ) / 58) * h13 + ((-1 : ℂ) / 29) * h14
  · linear_combination ((-3 : ℂ) / 58) * h0 + ((-35 : ℂ) / 116) * h1 + ((9 : ℂ) / 29) * h3 + ((15 : ℂ) / 58) * h4 + ((17 : ℂ) / 58) * h5 + ((3 : ℂ) / 116) * h6 + ((-2 : ℂ) / 29) * h7 + ((15 : ℂ) / 58) * h8 + ((-2 : ℂ) / 29) * h9 + ((-7 : ℂ) / 29) * h10 + ((-25 : ℂ) / 58) * h11 + ((-7 : ℂ) / 116) * h12 + ((-23 : ℂ) / 58) * h13 + ((55 : ℂ) / 116) * h14
  · linear_combination ((-5 : ℂ) / 58) * h0 + ((19 : ℂ) / 116) * h1 + ((1 : ℂ) / 58) * h3 + ((-2 : ℂ) / 29) * h4 + ((-10 : ℂ) / 29) * h5 + ((5 : ℂ) / 116) * h6 + ((3 : ℂ) / 58) * h7 + ((-2 : ℂ) / 29) * h8 + ((3 : ℂ) / 58) * h9 + ((-2 : ℂ) / 29) * h10 + ((13 : ℂ) / 29) * h11 + ((-31 : ℂ) / 116) * h12 + ((5 : ℂ) / 29) * h13 + ((-5 : ℂ) / 116) * h14
  · linear_combination ((5 : ℂ) / 29) * h0 + ((-19 : ℂ) / 58) * h1 + ((-1 : ℂ) / 29) * h3 + ((4 : ℂ) / 29) * h4 + ((-9 : ℂ) / 29) * h5 + ((-5 : ℂ) / 58) * h6 + ((-3 : ℂ) / 29) * h7 + ((4 : ℂ) / 29) * h8 + ((-3 : ℂ) / 29) * h9 + ((4 : ℂ) / 29) * h10 + ((3 : ℂ) / 29) * h11 + ((31 : ℂ) / 58) * h12 + ((-10 : ℂ) / 29) * h13 + ((5 : ℂ) / 58) * h14
  · linear_combination ((-5 : ℂ) / 29) * h0 + ((-5 : ℂ) / 29) * h1 + ((1 : ℂ) / 29) * h3 + ((-4 : ℂ) / 29) * h4 + ((9 : ℂ) / 29) * h5 + ((-12 : ℂ) / 29) * h6 + ((3 : ℂ) / 29) * h7 + ((-4 : ℂ) / 29) * h8 + ((3 : ℂ) / 29) * h9 + ((-4 : ℂ) / 29) * h10 + ((-3 : ℂ) / 29) * h11 + ((-1 : ℂ) / 29) * h12 + ((10 : ℂ) / 29) * h13 + ((12 : ℂ) / 29) * h14
  · linear_combination ((3 : ℂ) / 29) * h0 + ((3 : ℂ) / 29) * h1 + (-1 : ℂ) * h2 + ((11 : ℂ) / 29) * h3 + ((-15 : ℂ) / 29) * h4 + ((12 : ℂ) / 29) * h5 + ((13 : ℂ) / 29) * h6 + ((4 : ℂ) / 29) * h7 + ((-1 : ℂ) / 58) * h8 + ((37 : ℂ) / 58) * h9 + ((-1 : ℂ) / 58) * h10 + ((-4 : ℂ) / 29) * h11 + ((-11 : ℂ) / 29) * h12 + ((17 : ℂ) / 58) * h13 + ((-13 : ℂ) / 29) * h14
  · linear_combination ((-11 : ℂ) / 29) * h0 + ((-11 : ℂ) / 29) * h1 + ((8 : ℂ) / 29) * h3 + ((-3 : ℂ) / 29) * h4 + ((14 : ℂ) / 29) * h5 + ((-9 : ℂ) / 29) * h6 + ((-5 : ℂ) / 29) * h7 + ((26 : ℂ) / 29) * h8 + ((-5 : ℂ) / 29) * h9 + ((-3 : ℂ) / 29) * h10 + ((5 : ℂ) / 29) * h11 + ((-8 : ℂ) / 29) * h12 + ((-7 : ℂ) / 29) * h13 + ((9 : ℂ) / 29) * h14
  · linear_combination ((6 : ℂ) / 29) * h0 + ((6 : ℂ) / 29) * h1 + (1 : ℂ) * h2 + ((-7 : ℂ) / 29) * h3 + ((28 : ℂ) / 29) * h4 + ((-34 : ℂ) / 29) * h5 + ((-3 : ℂ) / 29) * h6 + ((8 : ℂ) / 29) * h7 + ((-1 : ℂ) / 29) * h8 + ((-21 : ℂ) / 29) * h9 + ((-1 : ℂ) / 29) * h10 + ((-8 : ℂ) / 29) * h11 + ((7 : ℂ) / 29) * h12 + ((-12 : ℂ) / 29) * h13 + ((3 : ℂ) / 29) * h14
  · linear_combination ((-8 : ℂ) / 29) * h0 + ((-8 : ℂ) / 29) * h1 + ((-10 : ℂ) / 29) * h3 + ((11 : ℂ) / 29) * h4 + ((-3 : ℂ) / 29) * h5 + ((4 : ℂ) / 29) * h6 + ((-1 : ℂ) / 29) * h7 + ((11 : ℂ) / 29) * h8 + ((-1 : ℂ) / 29) * h9 + ((11 : ℂ) / 29) * h10 + ((1 : ℂ) / 29) * h11 + ((10 : ℂ) / 29) * h12 + ((-13 : ℂ) / 29) * h13 + ((-4 : ℂ) / 29) * h14
  · linear_combination ((-2 : ℂ) / 29) * h0 + ((-2 : ℂ) / 29) * h1 + ((-17 : ℂ) / 29) * h3 + ((-19 : ℂ) / 29) * h4 + ((21 : ℂ) / 29) * h5 + ((1 : ℂ) / 29) * h6 + ((7 : ℂ) / 29) * h7 + ((10 : ℂ) / 29) * h8 + ((7 : ℂ) / 29) * h9 + ((10 : ℂ) / 29) * h10 + ((-7 : ℂ) / 29) * h11 + ((-12 : ℂ) / 29) * h12 + ((4 : ℂ) / 29) * h13 + ((-1 : ℂ) / 29) * h14
  · linear_combination ((-1 : ℂ) / 29) * h0 + ((27 : ℂ) / 58) * h1 + (1 : ℂ) * h2 + ((-17 : ℂ) / 58) * h3 + ((-19 : ℂ) / 58) * h4 + ((-37 : ℂ) / 58) * h5 + ((-57 : ℂ) / 58) * h6 + ((7 : ℂ) / 58) * h7 + ((-19 : ℂ) / 58) * h8 + ((7 : ℂ) / 58) * h9 + ((5 : ℂ) / 29) * h10 + ((-7 : ℂ) / 58) * h11 + ((-6 : ℂ) / 29) * h12 + ((33 : ℂ) / 58) * h13 + ((14 : ℂ) / 29) * h14
  · linear_combination ((-11 : ℂ) / 58) * h0 + ((-51 : ℂ) / 116) * h1 + (-1 : ℂ) * h2 + ((37 : ℂ) / 58) * h3 + ((13 : ℂ) / 29) * h4 + ((7 : ℂ) / 29) * h5 + ((127 : ℂ) / 116) * h6 + ((-5 : ℂ) / 58) * h7 + ((13 : ℂ) / 29) * h8 + ((-5 : ℂ) / 58) * h9 + ((-16 : ℂ) / 29) * h10 + ((-12 : ℂ) / 29) * h11 + ((71 : ℂ) / 116) * h12 + ((-18 : ℂ) / 29) * h13 + ((-11 : ℂ) / 116) * h14
  · linear_combination ((3 : ℂ) / 29) * h0 + ((35 : ℂ) / 58) * h1 + ((-18 : ℂ) / 29) * h3 + ((-15 : ℂ) / 29) * h4 + ((12 : ℂ) / 29) * h5 + ((-3 : ℂ) / 58) * h6 + ((4 : ℂ) / 29) * h7 + ((-15 : ℂ) / 29) * h8 + ((4 : ℂ) / 29) * h9 + ((14 : ℂ) / 29) * h10 + ((-4 : ℂ) / 29) * h11 + ((-51 : ℂ) / 58) * h12 + ((23 : ℂ) / 29) * h13 + ((3 : ℂ) / 58) * h14
  · linear_combination ((-3 : ℂ) / 29) * h0 + ((-3 : ℂ) / 29) * h1 + ((18 : ℂ) / 29) * h3 + ((15 : ℂ) / 29) * h4 + ((-12 : ℂ) / 29) * h5 + ((-13 : ℂ) / 29) * h6 + ((-4 : ℂ) / 29) * h7 + ((15 : ℂ) / 29) * h8 + ((-4 : ℂ) / 29) * h9 + ((-14 : ℂ) / 29) * h10 + ((4 : ℂ) / 29) * h11 + ((11 : ℂ) / 29) * h12 + ((-23 : ℂ) / 29) * h13 + ((13 : ℂ) / 29) * h14
theorem c52_ve0 : (variableExponent (0 : Fin 5) : Exponents 5) = (![1, 0, 0, 0, 0] : Exponents 5) := by decide
theorem c52_ve1 : (variableExponent (1 : Fin 5) : Exponents 5) = (![0, 1, 0, 0, 0] : Exponents 5) := by decide
theorem c52_ve2 : (variableExponent (2 : Fin 5) : Exponents 5) = (![0, 0, 1, 0, 0] : Exponents 5) := by decide
theorem c52_ve3 : (variableExponent (3 : Fin 5) : Exponents 5) = (![0, 0, 0, 1, 0] : Exponents 5) := by decide
theorem c52_ve4 : (variableExponent (4 : Fin 5) : Exponents 5) = (![0, 0, 0, 0, 1] : Exponents 5) := by decide
noncomputable def c52_cc22 : Exponents 5 → ℂ := fun b => if b = (![0, 0, 0, 0, 0] : Exponents 5) then (1 : ℂ) else if b = (![0, 2, 0, 0, 0] : Exponents 5) then (-1 : ℂ) else if b = (![0, 1, 1, 0, 0] : Exponents 5) then (1 : ℂ) else 0
theorem c52_hint22 : ∀ kk, ∑ b ∈ (monomialBasis 5 (blockRank 5 2)).toFinset, c52_cc22 b * ∏ i, c52_z kk i ^ b i =
    ∏ i, c52_z kk i ^ (variableExponent (2 : Fin 5) + variableExponent (2 : Fin 5)) i := by
  intro kk
  obtain ⟨k', rfl⟩ : ∃ k', kk = Fin.cast c52_br.symm k' := ⟨Fin.cast c52_br kk, by simp⟩
  rw [c52_sum]
  fin_cases k' <;> simp [c52_cc22, c52_zk, c52_Z, Fin.prod_univ_succ, c52_ve0, c52_ve1, c52_ve2, c52_ve3, c52_ve4] <;> norm_num
noncomputable def c52_cc23 : Exponents 5 → ℂ := fun b => if b = (![0, 0, 0, 0, 0] : Exponents 5) then ((6 : ℂ) / 29) else if b = (![1, 0, 0, 0, 0] : Exponents 5) then ((1 : ℂ) / 29) else if b = (![0, 1, 0, 0, 0] : Exponents 5) then ((45 : ℂ) / 58) else if b = (![0, 0, 1, 0, 0] : Exponents 5) then ((-6 : ℂ) / 29) else if b = (![0, 0, 0, 1, 0] : Exponents 5) then ((-17 : ℂ) / 29) else if b = (![0, 0, 0, 0, 1] : Exponents 5) then ((17 : ℂ) / 29) else if b = (![2, 0, 0, 0, 0] : Exponents 5) then ((-16 : ℂ) / 29) else if b = (![1, 1, 0, 0, 0] : Exponents 5) then ((20 : ℂ) / 29) else if b = (![1, 0, 1, 0, 0] : Exponents 5) then ((-3 : ℂ) / 29) else if b = (![1, 0, 0, 1, 0] : Exponents 5) then ((4 : ℂ) / 29) else if b = (![1, 0, 0, 0, 1] : Exponents 5) then ((1 : ℂ) / 29) else if b = (![0, 2, 0, 0, 0] : Exponents 5) then ((1 : ℂ) / 58) else if b = (![0, 1, 1, 0, 0] : Exponents 5) then ((10 : ℂ) / 29) else if b = (![0, 1, 0, 1, 0] : Exponents 5) then ((13 : ℂ) / 29) else if b = (![0, 1, 0, 0, 1] : Exponents 5) then ((16 : ℂ) / 29) else 0
theorem c52_hint23 : ∀ kk, ∑ b ∈ (monomialBasis 5 (blockRank 5 2)).toFinset, c52_cc23 b * ∏ i, c52_z kk i ^ b i =
    ∏ i, c52_z kk i ^ (variableExponent (2 : Fin 5) + variableExponent (3 : Fin 5)) i := by
  intro kk
  obtain ⟨k', rfl⟩ : ∃ k', kk = Fin.cast c52_br.symm k' := ⟨Fin.cast c52_br kk, by simp⟩
  rw [c52_sum]
  fin_cases k' <;> simp [c52_cc23, c52_zk, c52_Z, Fin.prod_univ_succ, c52_ve0, c52_ve1, c52_ve2, c52_ve3, c52_ve4] <;> norm_num
noncomputable def c52_cc24 : Exponents 5 → ℂ := fun b => if b = (![0, 0, 0, 0, 0] : Exponents 5) then ((-2 : ℂ) / 29) else if b = (![1, 0, 0, 0, 0] : Exponents 5) then ((9 : ℂ) / 58) else if b = (![0, 1, 0, 0, 0] : Exponents 5) then ((-15 : ℂ) / 58) else if b = (![0, 0, 1, 0, 0] : Exponents 5) then ((2 : ℂ) / 29) else if b = (![0, 0, 0, 1, 0] : Exponents 5) then ((-4 : ℂ) / 29) else if b = (![0, 0, 0, 0, 1] : Exponents 5) then ((4 : ℂ) / 29) else if b = (![2, 0, 0, 0, 0] : Exponents 5) then ((1 : ℂ) / 58) else if b = (![1, 1, 0, 0, 0] : Exponents 5) then ((3 : ℂ) / 29) else if b = (![1, 0, 1, 0, 0] : Exponents 5) then ((1 : ℂ) / 29) else if b = (![1, 0, 0, 1, 0] : Exponents 5) then ((-11 : ℂ) / 29) else if b = (![1, 0, 0, 0, 1] : Exponents 5) then ((19 : ℂ) / 29) else if b = (![0, 2, 0, 0, 0] : Exponents 5) then ((77 : ℂ) / 58) else if b = (![0, 1, 1, 0, 0] : Exponents 5) then ((-42 : ℂ) / 29) else if b = (![0, 1, 0, 1, 0] : Exponents 5) then ((15 : ℂ) / 29) else if b = (![0, 1, 0, 0, 1] : Exponents 5) then ((14 : ℂ) / 29) else 0
theorem c52_hint24 : ∀ kk, ∑ b ∈ (monomialBasis 5 (blockRank 5 2)).toFinset, c52_cc24 b * ∏ i, c52_z kk i ^ b i =
    ∏ i, c52_z kk i ^ (variableExponent (2 : Fin 5) + variableExponent (4 : Fin 5)) i := by
  intro kk
  obtain ⟨k', rfl⟩ : ∃ k', kk = Fin.cast c52_br.symm k' := ⟨Fin.cast c52_br kk, by simp⟩
  rw [c52_sum]
  fin_cases k' <;> simp [c52_cc24, c52_zk, c52_Z, Fin.prod_univ_succ, c52_ve0, c52_ve1, c52_ve2, c52_ve3, c52_ve4] <;> norm_num
noncomputable def c52_cc33 : Exponents 5 → ℂ := fun b => if b = (![0, 0, 0, 0, 0] : Exponents 5) then ((23 : ℂ) / 58) else if b = (![1, 0, 0, 0, 0] : Exponents 5) then ((-15 : ℂ) / 29) else if b = (![0, 1, 0, 0, 0] : Exponents 5) then ((21 : ℂ) / 58) else if b = (![0, 0, 1, 0, 0] : Exponents 5) then ((-23 : ℂ) / 58) else if b = (![0, 0, 0, 1, 0] : Exponents 5) then ((-6 : ℂ) / 29) else if b = (![0, 0, 0, 0, 1] : Exponents 5) then ((6 : ℂ) / 29) else if b = (![2, 0, 0, 0, 0] : Exponents 5) then ((-21 : ℂ) / 29) else if b = (![1, 1, 0, 0, 0] : Exponents 5) then ((-10 : ℂ) / 29) else if b = (![1, 0, 1, 0, 0] : Exponents 5) then ((16 : ℂ) / 29) else if b = (![1, 0, 0, 1, 0] : Exponents 5) then ((-2 : ℂ) / 29) else if b = (![1, 0, 0, 0, 1] : Exponents 5) then ((14 : ℂ) / 29) else if b = (![0, 2, 0, 0, 0] : Exponents 5) then ((36 : ℂ) / 29) else if b = (![0, 1, 1, 0, 0] : Exponents 5) then ((-97 : ℂ) / 58) else if b = (![0, 1, 0, 1, 0] : Exponents 5) then ((37 : ℂ) / 29) else if b = (![0, 1, 0, 0, 1] : Exponents 5) then ((-8 : ℂ) / 29) else 0
theorem c52_hint33 : ∀ kk, ∑ b ∈ (monomialBasis 5 (blockRank 5 2)).toFinset, c52_cc33 b * ∏ i, c52_z kk i ^ b i =
    ∏ i, c52_z kk i ^ (variableExponent (3 : Fin 5) + variableExponent (3 : Fin 5)) i := by
  intro kk
  obtain ⟨k', rfl⟩ : ∃ k', kk = Fin.cast c52_br.symm k' := ⟨Fin.cast c52_br kk, by simp⟩
  rw [c52_sum]
  fin_cases k' <;> simp [c52_cc33, c52_zk, c52_Z, Fin.prod_univ_succ, c52_ve0, c52_ve1, c52_ve2, c52_ve3, c52_ve4] <;> norm_num
noncomputable def c52_cc34 : Exponents 5 → ℂ := fun b => if b = (![0, 0, 0, 0, 0] : Exponents 5) then ((-35 : ℂ) / 116) else if b = (![1, 0, 0, 0, 0] : Exponents 5) then ((-15 : ℂ) / 58) else if b = (![0, 1, 0, 0, 0] : Exponents 5) then ((-37 : ℂ) / 116) else if b = (![0, 0, 1, 0, 0] : Exponents 5) then ((35 : ℂ) / 116) else if b = (![0, 0, 0, 1, 0] : Exponents 5) then ((-35 : ℂ) / 58) else if b = (![0, 0, 0, 0, 1] : Exponents 5) then ((3 : ℂ) / 29) else if b = (![2, 0, 0, 0, 0] : Exponents 5) then ((-21 : ℂ) / 58) else if b = (![1, 1, 0, 0, 0] : Exponents 5) then ((-5 : ℂ) / 29) else if b = (![1, 0, 1, 0, 0] : Exponents 5) then ((8 : ℂ) / 29) else if b = (![1, 0, 0, 1, 0] : Exponents 5) then ((-30 : ℂ) / 29) else if b = (![1, 0, 0, 0, 1] : Exponents 5) then ((7 : ℂ) / 29) else if b = (![0, 2, 0, 0, 0] : Exponents 5) then ((47 : ℂ) / 29) else if b = (![0, 1, 1, 0, 0] : Exponents 5) then ((-155 : ℂ) / 116) else if b = (![0, 1, 0, 1, 0] : Exponents 5) then ((37 : ℂ) / 58) else if b = (![0, 1, 0, 0, 1] : Exponents 5) then ((-4 : ℂ) / 29) else 0
theorem c52_hint34 : ∀ kk, ∑ b ∈ (monomialBasis 5 (blockRank 5 2)).toFinset, c52_cc34 b * ∏ i, c52_z kk i ^ b i =
    ∏ i, c52_z kk i ^ (variableExponent (3 : Fin 5) + variableExponent (4 : Fin 5)) i := by
  intro kk
  obtain ⟨k', rfl⟩ : ∃ k', kk = Fin.cast c52_br.symm k' := ⟨Fin.cast c52_br kk, by simp⟩
  rw [c52_sum]
  fin_cases k' <;> simp [c52_cc34, c52_zk, c52_Z, Fin.prod_univ_succ, c52_ve0, c52_ve1, c52_ve2, c52_ve3, c52_ve4] <;> norm_num
noncomputable def c52_cc44 : Exponents 5 → ℂ := fun b => if b = (![0, 0, 0, 0, 0] : Exponents 5) then ((-9 : ℂ) / 29) else if b = (![1, 0, 0, 0, 0] : Exponents 5) then ((13 : ℂ) / 29) else if b = (![0, 1, 0, 0, 0] : Exponents 5) then ((-12 : ℂ) / 29) else if b = (![0, 0, 1, 0, 0] : Exponents 5) then ((9 : ℂ) / 29) else if b = (![0, 0, 0, 1, 0] : Exponents 5) then ((-18 : ℂ) / 29) else if b = (![0, 0, 0, 0, 1] : Exponents 5) then ((-11 : ℂ) / 29) else if b = (![2, 0, 0, 0, 0] : Exponents 5) then ((-5 : ℂ) / 29) else if b = (![1, 1, 0, 0, 0] : Exponents 5) then ((-30 : ℂ) / 29) else if b = (![1, 0, 1, 0, 0] : Exponents 5) then ((48 : ℂ) / 29) else if b = (![1, 0, 0, 1, 0] : Exponents 5) then ((-6 : ℂ) / 29) else if b = (![1, 0, 0, 0, 1] : Exponents 5) then ((-16 : ℂ) / 29) else if b = (![0, 2, 0, 0, 0] : Exponents 5) then ((21 : ℂ) / 29) else if b = (![0, 1, 1, 0, 0] : Exponents 5) then ((-15 : ℂ) / 29) else if b = (![0, 1, 0, 1, 0] : Exponents 5) then ((24 : ℂ) / 29) else if b = (![0, 1, 0, 0, 1] : Exponents 5) then ((-24 : ℂ) / 29) else 0
theorem c52_hint44 : ∀ kk, ∑ b ∈ (monomialBasis 5 (blockRank 5 2)).toFinset, c52_cc44 b * ∏ i, c52_z kk i ^ b i =
    ∏ i, c52_z kk i ^ (variableExponent (4 : Fin 5) + variableExponent (4 : Fin 5)) i := by
  intro kk
  obtain ⟨k', rfl⟩ : ∃ k', kk = Fin.cast c52_br.symm k' := ⟨Fin.cast c52_br kk, by simp⟩
  rw [c52_sum]
  fin_cases k' <;> simp [c52_cc44, c52_zk, c52_Z, Fin.prod_univ_succ, c52_ve0, c52_ve1, c52_ve2, c52_ve3, c52_ve4] <;> norm_num
theorem c52_mv (γ : Exponents 5) (h : IsMomentVariable (blockRank 5 2) γ) : γ ∈ ([(![0, 2, 0, 0, 3] : Exponents 5), (![0, 2, 0, 1, 2] : Exponents 5), (![0, 2, 0, 2, 1] : Exponents 5), (![0, 2, 0, 3, 0] : Exponents 5), (![0, 2, 1, 0, 2] : Exponents 5), (![0, 2, 1, 1, 1] : Exponents 5), (![0, 2, 1, 2, 0] : Exponents 5), (![0, 2, 2, 0, 1] : Exponents 5), (![0, 2, 2, 1, 0] : Exponents 5), (![0, 2, 3, 0, 0] : Exponents 5), (![0, 3, 0, 0, 2] : Exponents 5), (![0, 3, 0, 1, 1] : Exponents 5), (![0, 3, 0, 2, 0] : Exponents 5), (![0, 3, 1, 0, 1] : Exponents 5), (![0, 3, 1, 1, 0] : Exponents 5), (![0, 3, 2, 0, 0] : Exponents 5), (![0, 4, 0, 0, 1] : Exponents 5), (![0, 4, 0, 1, 0] : Exponents 5), (![0, 4, 1, 0, 0] : Exponents 5), (![0, 5, 0, 0, 0] : Exponents 5), (![1, 1, 0, 0, 3] : Exponents 5), (![1, 1, 0, 1, 2] : Exponents 5), (![1, 1, 0, 2, 1] : Exponents 5), (![1, 1, 0, 3, 0] : Exponents 5), (![1, 1, 1, 0, 2] : Exponents 5), (![1, 1, 1, 1, 1] : Exponents 5), (![1, 1, 1, 2, 0] : Exponents 5), (![1, 1, 2, 0, 1] : Exponents 5), (![1, 1, 2, 1, 0] : Exponents 5), (![1, 1, 3, 0, 0] : Exponents 5), (![1, 2, 0, 0, 2] : Exponents 5), (![1, 2, 0, 1, 1] : Exponents 5), (![1, 2, 0, 2, 0] : Exponents 5), (![1, 2, 1, 0, 1] : Exponents 5), (![1, 2, 1, 1, 0] : Exponents 5), (![1, 2, 2, 0, 0] : Exponents 5), (![1, 3, 0, 0, 1] : Exponents 5), (![1, 3, 0, 1, 0] : Exponents 5), (![1, 3, 1, 0, 0] : Exponents 5), (![1, 4, 0, 0, 0] : Exponents 5), (![2, 0, 0, 0, 3] : Exponents 5), (![2, 0, 0, 1, 2] : Exponents 5), (![2, 0, 0, 2, 1] : Exponents 5), (![2, 0, 0, 3, 0] : Exponents 5), (![2, 0, 1, 0, 2] : Exponents 5), (![2, 0, 1, 1, 1] : Exponents 5), (![2, 0, 1, 2, 0] : Exponents 5), (![2, 0, 2, 0, 1] : Exponents 5), (![2, 0, 2, 1, 0] : Exponents 5), (![2, 0, 3, 0, 0] : Exponents 5), (![2, 1, 0, 0, 2] : Exponents 5), (![2, 1, 0, 1, 1] : Exponents 5), (![2, 1, 0, 2, 0] : Exponents 5), (![2, 1, 1, 0, 1] : Exponents 5), (![2, 1, 1, 1, 0] : Exponents 5), (![2, 1, 2, 0, 0] : Exponents 5), (![2, 2, 0, 0, 1] : Exponents 5), (![2, 2, 0, 1, 0] : Exponents 5), (![2, 2, 1, 0, 0] : Exponents 5), (![2, 3, 0, 0, 0] : Exponents 5), (![3, 0, 0, 0, 2] : Exponents 5), (![3, 0, 0, 1, 1] : Exponents 5), (![3, 0, 0, 2, 0] : Exponents 5), (![3, 0, 1, 0, 1] : Exponents 5), (![3, 0, 1, 1, 0] : Exponents 5), (![3, 0, 2, 0, 0] : Exponents 5), (![3, 1, 0, 0, 1] : Exponents 5), (![3, 1, 0, 1, 0] : Exponents 5), (![3, 1, 1, 0, 0] : Exponents 5), (![3, 2, 0, 0, 0] : Exponents 5), (![4, 0, 0, 0, 1] : Exponents 5), (![4, 0, 0, 1, 0] : Exponents 5), (![4, 0, 1, 0, 0] : Exponents 5), (![4, 1, 0, 0, 0] : Exponents 5), (![5, 0, 0, 0, 0] : Exponents 5)] : List (Exponents 5)) := by
  obtain ⟨α, β, i, ⟨hα, hα2⟩, ⟨hβ, hβ2⟩, rfl⟩ := h
  rw [c52_mb] at hα hβ
  have key : ∀ α ∈ ([(![0, 0, 0, 0, 0] : Exponents 5), (![1, 0, 0, 0, 0] : Exponents 5), (![0, 1, 0, 0, 0] : Exponents 5), (![0, 0, 1, 0, 0] : Exponents 5), (![0, 0, 0, 1, 0] : Exponents 5), (![0, 0, 0, 0, 1] : Exponents 5), (![2, 0, 0, 0, 0] : Exponents 5), (![1, 1, 0, 0, 0] : Exponents 5), (![1, 0, 1, 0, 0] : Exponents 5), (![1, 0, 0, 1, 0] : Exponents 5), (![1, 0, 0, 0, 1] : Exponents 5), (![0, 2, 0, 0, 0] : Exponents 5), (![0, 1, 1, 0, 0] : Exponents 5), (![0, 1, 0, 1, 0] : Exponents 5), (![0, 1, 0, 0, 1] : Exponents 5)] : List (Exponents 5)), ∀ β ∈ ([(![0, 0, 0, 0, 0] : Exponents 5), (![1, 0, 0, 0, 0] : Exponents 5), (![0, 1, 0, 0, 0] : Exponents 5), (![0, 0, 1, 0, 0] : Exponents 5), (![0, 0, 0, 1, 0] : Exponents 5), (![0, 0, 0, 0, 1] : Exponents 5), (![2, 0, 0, 0, 0] : Exponents 5), (![1, 1, 0, 0, 0] : Exponents 5), (![1, 0, 1, 0, 0] : Exponents 5), (![1, 0, 0, 1, 0] : Exponents 5), (![1, 0, 0, 0, 1] : Exponents 5), (![0, 2, 0, 0, 0] : Exponents 5), (![0, 1, 1, 0, 0] : Exponents 5), (![0, 1, 0, 1, 0] : Exponents 5), (![0, 1, 0, 0, 1] : Exponents 5)] : List (Exponents 5)), ∀ i : Fin 5,
      degree α = 2 → degree β = 2 → α + β + variableExponent i ∈ ([(![0, 2, 0, 0, 3] : Exponents 5), (![0, 2, 0, 1, 2] : Exponents 5), (![0, 2, 0, 2, 1] : Exponents 5), (![0, 2, 0, 3, 0] : Exponents 5), (![0, 2, 1, 0, 2] : Exponents 5), (![0, 2, 1, 1, 1] : Exponents 5), (![0, 2, 1, 2, 0] : Exponents 5), (![0, 2, 2, 0, 1] : Exponents 5), (![0, 2, 2, 1, 0] : Exponents 5), (![0, 2, 3, 0, 0] : Exponents 5), (![0, 3, 0, 0, 2] : Exponents 5), (![0, 3, 0, 1, 1] : Exponents 5), (![0, 3, 0, 2, 0] : Exponents 5), (![0, 3, 1, 0, 1] : Exponents 5), (![0, 3, 1, 1, 0] : Exponents 5), (![0, 3, 2, 0, 0] : Exponents 5), (![0, 4, 0, 0, 1] : Exponents 5), (![0, 4, 0, 1, 0] : Exponents 5), (![0, 4, 1, 0, 0] : Exponents 5), (![0, 5, 0, 0, 0] : Exponents 5), (![1, 1, 0, 0, 3] : Exponents 5), (![1, 1, 0, 1, 2] : Exponents 5), (![1, 1, 0, 2, 1] : Exponents 5), (![1, 1, 0, 3, 0] : Exponents 5), (![1, 1, 1, 0, 2] : Exponents 5), (![1, 1, 1, 1, 1] : Exponents 5), (![1, 1, 1, 2, 0] : Exponents 5), (![1, 1, 2, 0, 1] : Exponents 5), (![1, 1, 2, 1, 0] : Exponents 5), (![1, 1, 3, 0, 0] : Exponents 5), (![1, 2, 0, 0, 2] : Exponents 5), (![1, 2, 0, 1, 1] : Exponents 5), (![1, 2, 0, 2, 0] : Exponents 5), (![1, 2, 1, 0, 1] : Exponents 5), (![1, 2, 1, 1, 0] : Exponents 5), (![1, 2, 2, 0, 0] : Exponents 5), (![1, 3, 0, 0, 1] : Exponents 5), (![1, 3, 0, 1, 0] : Exponents 5), (![1, 3, 1, 0, 0] : Exponents 5), (![1, 4, 0, 0, 0] : Exponents 5), (![2, 0, 0, 0, 3] : Exponents 5), (![2, 0, 0, 1, 2] : Exponents 5), (![2, 0, 0, 2, 1] : Exponents 5), (![2, 0, 0, 3, 0] : Exponents 5), (![2, 0, 1, 0, 2] : Exponents 5), (![2, 0, 1, 1, 1] : Exponents 5), (![2, 0, 1, 2, 0] : Exponents 5), (![2, 0, 2, 0, 1] : Exponents 5), (![2, 0, 2, 1, 0] : Exponents 5), (![2, 0, 3, 0, 0] : Exponents 5), (![2, 1, 0, 0, 2] : Exponents 5), (![2, 1, 0, 1, 1] : Exponents 5), (![2, 1, 0, 2, 0] : Exponents 5), (![2, 1, 1, 0, 1] : Exponents 5), (![2, 1, 1, 1, 0] : Exponents 5), (![2, 1, 2, 0, 0] : Exponents 5), (![2, 2, 0, 0, 1] : Exponents 5), (![2, 2, 0, 1, 0] : Exponents 5), (![2, 2, 1, 0, 0] : Exponents 5), (![2, 3, 0, 0, 0] : Exponents 5), (![3, 0, 0, 0, 2] : Exponents 5), (![3, 0, 0, 1, 1] : Exponents 5), (![3, 0, 0, 2, 0] : Exponents 5), (![3, 0, 1, 0, 1] : Exponents 5), (![3, 0, 1, 1, 0] : Exponents 5), (![3, 0, 2, 0, 0] : Exponents 5), (![3, 1, 0, 0, 1] : Exponents 5), (![3, 1, 0, 1, 0] : Exponents 5), (![3, 1, 1, 0, 0] : Exponents 5), (![3, 2, 0, 0, 0] : Exponents 5), (![4, 0, 0, 0, 1] : Exponents 5), (![4, 0, 0, 1, 0] : Exponents 5), (![4, 0, 1, 0, 0] : Exponents 5), (![4, 1, 0, 0, 0] : Exponents 5), (![5, 0, 0, 0, 0] : Exponents 5)] : List (Exponents 5)) := by decide +kernel
  exact key α hα β hβ i hα2 hβ2
set_option maxHeartbeats 4000000 in
theorem c52_e1 : ∀ y : Exponents 5 → ℂ, (∀ γ, ¬ IsMomentVariable (blockRank 5 2) γ → y γ = 0) →
    SatisfiesE1 (blockRank 5 2) (moment c52_z c52_w) y → y = 0 := by
  intro y hy hE
  have e0 := (linearPart_eq_zero_iff c52_z c52_w c52_nd c52_det (basis_degree_le (by norm_num)) y
    ((![2, 0, 0, 0, 0] : Exponents 5) + variableExponent (0 : Fin 5)) (variableExponent (2 : Fin 5) + variableExponent (2 : Fin 5))
    (by decide) (by decide) c52_cc22 c52_hint22).mp
    (hE (![2, 0, 0, 0, 0] : Exponents 5) ⟨by rw [c52_mb]; decide, by decide⟩ 2 (by rw [c52_mb]; decide) 0 2 (by decide) ⟨by rw [c52_mb]; decide, by decide⟩ (fun h => by have h1 := h.1; rw [c52_mb] at h1; revert h1; decide))
  rw [c52_sum] at e0; simp [c52_cc22, c52_ve0, c52_ve1, c52_ve2, c52_ve3, c52_ve4, degree, Fin.sum_univ_succ] at e0
  have e1 := (linearPart_eq_zero_iff c52_z c52_w c52_nd c52_det (basis_degree_le (by norm_num)) y
    ((![2, 0, 0, 0, 0] : Exponents 5) + variableExponent (0 : Fin 5)) (variableExponent (2 : Fin 5) + variableExponent (3 : Fin 5))
    (by decide) (by decide) c52_cc23 c52_hint23).mp
    (hE (![2, 0, 0, 0, 0] : Exponents 5) ⟨by rw [c52_mb]; decide, by decide⟩ 2 (by rw [c52_mb]; decide) 0 3 (by decide) ⟨by rw [c52_mb]; decide, by decide⟩ (fun h => by have h1 := h.1; rw [c52_mb] at h1; revert h1; decide))
  rw [c52_sum] at e1; simp [c52_cc23, c52_ve0, c52_ve1, c52_ve2, c52_ve3, c52_ve4, degree, Fin.sum_univ_succ] at e1
  have e2 := (linearPart_eq_zero_iff c52_z c52_w c52_nd c52_det (basis_degree_le (by norm_num)) y
    ((![2, 0, 0, 0, 0] : Exponents 5) + variableExponent (0 : Fin 5)) (variableExponent (2 : Fin 5) + variableExponent (4 : Fin 5))
    (by decide) (by decide) c52_cc24 c52_hint24).mp
    (hE (![2, 0, 0, 0, 0] : Exponents 5) ⟨by rw [c52_mb]; decide, by decide⟩ 2 (by rw [c52_mb]; decide) 0 4 (by decide) ⟨by rw [c52_mb]; decide, by decide⟩ (fun h => by have h1 := h.1; rw [c52_mb] at h1; revert h1; decide))
  rw [c52_sum] at e2; simp [c52_cc24, c52_ve0, c52_ve1, c52_ve2, c52_ve3, c52_ve4, degree, Fin.sum_univ_succ] at e2
  have e3 := (linearPart_eq_zero_iff c52_z c52_w c52_nd c52_det (basis_degree_le (by norm_num)) y
    ((![2, 0, 0, 0, 0] : Exponents 5) + variableExponent (0 : Fin 5)) (variableExponent (3 : Fin 5) + variableExponent (3 : Fin 5))
    (by decide) (by decide) c52_cc33 c52_hint33).mp
    (hE (![2, 0, 0, 0, 0] : Exponents 5) ⟨by rw [c52_mb]; decide, by decide⟩ 3 (by rw [c52_mb]; decide) 0 3 (by decide) ⟨by rw [c52_mb]; decide, by decide⟩ (fun h => by have h1 := h.1; rw [c52_mb] at h1; revert h1; decide))
  rw [c52_sum] at e3; simp [c52_cc33, c52_ve0, c52_ve1, c52_ve2, c52_ve3, c52_ve4, degree, Fin.sum_univ_succ] at e3
  have e4 := (linearPart_eq_zero_iff c52_z c52_w c52_nd c52_det (basis_degree_le (by norm_num)) y
    ((![2, 0, 0, 0, 0] : Exponents 5) + variableExponent (0 : Fin 5)) (variableExponent (3 : Fin 5) + variableExponent (4 : Fin 5))
    (by decide) (by decide) c52_cc34 c52_hint34).mp
    (hE (![2, 0, 0, 0, 0] : Exponents 5) ⟨by rw [c52_mb]; decide, by decide⟩ 3 (by rw [c52_mb]; decide) 0 4 (by decide) ⟨by rw [c52_mb]; decide, by decide⟩ (fun h => by have h1 := h.1; rw [c52_mb] at h1; revert h1; decide))
  rw [c52_sum] at e4; simp [c52_cc34, c52_ve0, c52_ve1, c52_ve2, c52_ve3, c52_ve4, degree, Fin.sum_univ_succ] at e4
  have e5 := (linearPart_eq_zero_iff c52_z c52_w c52_nd c52_det (basis_degree_le (by norm_num)) y
    ((![2, 0, 0, 0, 0] : Exponents 5) + variableExponent (0 : Fin 5)) (variableExponent (4 : Fin 5) + variableExponent (4 : Fin 5))
    (by decide) (by decide) c52_cc44 c52_hint44).mp
    (hE (![2, 0, 0, 0, 0] : Exponents 5) ⟨by rw [c52_mb]; decide, by decide⟩ 4 (by rw [c52_mb]; decide) 0 4 (by decide) ⟨by rw [c52_mb]; decide, by decide⟩ (fun h => by have h1 := h.1; rw [c52_mb] at h1; revert h1; decide))
  rw [c52_sum] at e5; simp [c52_cc44, c52_ve0, c52_ve1, c52_ve2, c52_ve3, c52_ve4, degree, Fin.sum_univ_succ] at e5
  have e6 := (linearPart_eq_zero_iff c52_z c52_w c52_nd c52_det (basis_degree_le (by norm_num)) y
    ((![2, 0, 0, 0, 0] : Exponents 5) + variableExponent (1 : Fin 5)) (variableExponent (2 : Fin 5) + variableExponent (2 : Fin 5))
    (by decide) (by decide) c52_cc22 c52_hint22).mp
    (hE (![2, 0, 0, 0, 0] : Exponents 5) ⟨by rw [c52_mb]; decide, by decide⟩ 2 (by rw [c52_mb]; decide) 1 2 (by decide) ⟨by rw [c52_mb]; decide, by decide⟩ (fun h => by have h1 := h.1; rw [c52_mb] at h1; revert h1; decide))
  rw [c52_sum] at e6; simp [c52_cc22, c52_ve0, c52_ve1, c52_ve2, c52_ve3, c52_ve4, degree, Fin.sum_univ_succ] at e6
  have e7 := (linearPart_eq_zero_iff c52_z c52_w c52_nd c52_det (basis_degree_le (by norm_num)) y
    ((![2, 0, 0, 0, 0] : Exponents 5) + variableExponent (1 : Fin 5)) (variableExponent (2 : Fin 5) + variableExponent (3 : Fin 5))
    (by decide) (by decide) c52_cc23 c52_hint23).mp
    (hE (![2, 0, 0, 0, 0] : Exponents 5) ⟨by rw [c52_mb]; decide, by decide⟩ 2 (by rw [c52_mb]; decide) 1 3 (by decide) ⟨by rw [c52_mb]; decide, by decide⟩ (fun h => by have h1 := h.1; rw [c52_mb] at h1; revert h1; decide))
  rw [c52_sum] at e7; simp [c52_cc23, c52_ve0, c52_ve1, c52_ve2, c52_ve3, c52_ve4, degree, Fin.sum_univ_succ] at e7
  have e8 := (linearPart_eq_zero_iff c52_z c52_w c52_nd c52_det (basis_degree_le (by norm_num)) y
    ((![2, 0, 0, 0, 0] : Exponents 5) + variableExponent (1 : Fin 5)) (variableExponent (2 : Fin 5) + variableExponent (4 : Fin 5))
    (by decide) (by decide) c52_cc24 c52_hint24).mp
    (hE (![2, 0, 0, 0, 0] : Exponents 5) ⟨by rw [c52_mb]; decide, by decide⟩ 2 (by rw [c52_mb]; decide) 1 4 (by decide) ⟨by rw [c52_mb]; decide, by decide⟩ (fun h => by have h1 := h.1; rw [c52_mb] at h1; revert h1; decide))
  rw [c52_sum] at e8; simp [c52_cc24, c52_ve0, c52_ve1, c52_ve2, c52_ve3, c52_ve4, degree, Fin.sum_univ_succ] at e8
  have e9 := (linearPart_eq_zero_iff c52_z c52_w c52_nd c52_det (basis_degree_le (by norm_num)) y
    ((![2, 0, 0, 0, 0] : Exponents 5) + variableExponent (1 : Fin 5)) (variableExponent (3 : Fin 5) + variableExponent (3 : Fin 5))
    (by decide) (by decide) c52_cc33 c52_hint33).mp
    (hE (![2, 0, 0, 0, 0] : Exponents 5) ⟨by rw [c52_mb]; decide, by decide⟩ 3 (by rw [c52_mb]; decide) 1 3 (by decide) ⟨by rw [c52_mb]; decide, by decide⟩ (fun h => by have h1 := h.1; rw [c52_mb] at h1; revert h1; decide))
  rw [c52_sum] at e9; simp [c52_cc33, c52_ve0, c52_ve1, c52_ve2, c52_ve3, c52_ve4, degree, Fin.sum_univ_succ] at e9
  have e10 := (linearPart_eq_zero_iff c52_z c52_w c52_nd c52_det (basis_degree_le (by norm_num)) y
    ((![2, 0, 0, 0, 0] : Exponents 5) + variableExponent (1 : Fin 5)) (variableExponent (3 : Fin 5) + variableExponent (4 : Fin 5))
    (by decide) (by decide) c52_cc34 c52_hint34).mp
    (hE (![2, 0, 0, 0, 0] : Exponents 5) ⟨by rw [c52_mb]; decide, by decide⟩ 3 (by rw [c52_mb]; decide) 1 4 (by decide) ⟨by rw [c52_mb]; decide, by decide⟩ (fun h => by have h1 := h.1; rw [c52_mb] at h1; revert h1; decide))
  rw [c52_sum] at e10; simp [c52_cc34, c52_ve0, c52_ve1, c52_ve2, c52_ve3, c52_ve4, degree, Fin.sum_univ_succ] at e10
  have e11 := (linearPart_eq_zero_iff c52_z c52_w c52_nd c52_det (basis_degree_le (by norm_num)) y
    ((![2, 0, 0, 0, 0] : Exponents 5) + variableExponent (1 : Fin 5)) (variableExponent (4 : Fin 5) + variableExponent (4 : Fin 5))
    (by decide) (by decide) c52_cc44 c52_hint44).mp
    (hE (![2, 0, 0, 0, 0] : Exponents 5) ⟨by rw [c52_mb]; decide, by decide⟩ 4 (by rw [c52_mb]; decide) 1 4 (by decide) ⟨by rw [c52_mb]; decide, by decide⟩ (fun h => by have h1 := h.1; rw [c52_mb] at h1; revert h1; decide))
  rw [c52_sum] at e11; simp [c52_cc44, c52_ve0, c52_ve1, c52_ve2, c52_ve3, c52_ve4, degree, Fin.sum_univ_succ] at e11
  have e12 := (linearPart_eq_zero_iff c52_z c52_w c52_nd c52_det (basis_degree_le (by norm_num)) y
    ((![1, 1, 0, 0, 0] : Exponents 5) + variableExponent (1 : Fin 5)) (variableExponent (2 : Fin 5) + variableExponent (2 : Fin 5))
    (by decide) (by decide) c52_cc22 c52_hint22).mp
    (hE (![1, 1, 0, 0, 0] : Exponents 5) ⟨by rw [c52_mb]; decide, by decide⟩ 2 (by rw [c52_mb]; decide) 1 2 (by decide) ⟨by rw [c52_mb]; decide, by decide⟩ (fun h => by have h1 := h.1; rw [c52_mb] at h1; revert h1; decide))
  rw [c52_sum] at e12; simp [c52_cc22, c52_ve0, c52_ve1, c52_ve2, c52_ve3, c52_ve4, degree, Fin.sum_univ_succ] at e12
  have e13 := (linearPart_eq_zero_iff c52_z c52_w c52_nd c52_det (basis_degree_le (by norm_num)) y
    ((![1, 1, 0, 0, 0] : Exponents 5) + variableExponent (1 : Fin 5)) (variableExponent (2 : Fin 5) + variableExponent (3 : Fin 5))
    (by decide) (by decide) c52_cc23 c52_hint23).mp
    (hE (![1, 1, 0, 0, 0] : Exponents 5) ⟨by rw [c52_mb]; decide, by decide⟩ 2 (by rw [c52_mb]; decide) 1 3 (by decide) ⟨by rw [c52_mb]; decide, by decide⟩ (fun h => by have h1 := h.1; rw [c52_mb] at h1; revert h1; decide))
  rw [c52_sum] at e13; simp [c52_cc23, c52_ve0, c52_ve1, c52_ve2, c52_ve3, c52_ve4, degree, Fin.sum_univ_succ] at e13
  have e14 := (linearPart_eq_zero_iff c52_z c52_w c52_nd c52_det (basis_degree_le (by norm_num)) y
    ((![1, 1, 0, 0, 0] : Exponents 5) + variableExponent (1 : Fin 5)) (variableExponent (2 : Fin 5) + variableExponent (4 : Fin 5))
    (by decide) (by decide) c52_cc24 c52_hint24).mp
    (hE (![1, 1, 0, 0, 0] : Exponents 5) ⟨by rw [c52_mb]; decide, by decide⟩ 2 (by rw [c52_mb]; decide) 1 4 (by decide) ⟨by rw [c52_mb]; decide, by decide⟩ (fun h => by have h1 := h.1; rw [c52_mb] at h1; revert h1; decide))
  rw [c52_sum] at e14; simp [c52_cc24, c52_ve0, c52_ve1, c52_ve2, c52_ve3, c52_ve4, degree, Fin.sum_univ_succ] at e14
  have e15 := (linearPart_eq_zero_iff c52_z c52_w c52_nd c52_det (basis_degree_le (by norm_num)) y
    ((![1, 1, 0, 0, 0] : Exponents 5) + variableExponent (1 : Fin 5)) (variableExponent (3 : Fin 5) + variableExponent (3 : Fin 5))
    (by decide) (by decide) c52_cc33 c52_hint33).mp
    (hE (![1, 1, 0, 0, 0] : Exponents 5) ⟨by rw [c52_mb]; decide, by decide⟩ 3 (by rw [c52_mb]; decide) 1 3 (by decide) ⟨by rw [c52_mb]; decide, by decide⟩ (fun h => by have h1 := h.1; rw [c52_mb] at h1; revert h1; decide))
  rw [c52_sum] at e15; simp [c52_cc33, c52_ve0, c52_ve1, c52_ve2, c52_ve3, c52_ve4, degree, Fin.sum_univ_succ] at e15
  have e16 := (linearPart_eq_zero_iff c52_z c52_w c52_nd c52_det (basis_degree_le (by norm_num)) y
    ((![1, 1, 0, 0, 0] : Exponents 5) + variableExponent (1 : Fin 5)) (variableExponent (3 : Fin 5) + variableExponent (4 : Fin 5))
    (by decide) (by decide) c52_cc34 c52_hint34).mp
    (hE (![1, 1, 0, 0, 0] : Exponents 5) ⟨by rw [c52_mb]; decide, by decide⟩ 3 (by rw [c52_mb]; decide) 1 4 (by decide) ⟨by rw [c52_mb]; decide, by decide⟩ (fun h => by have h1 := h.1; rw [c52_mb] at h1; revert h1; decide))
  rw [c52_sum] at e16; simp [c52_cc34, c52_ve0, c52_ve1, c52_ve2, c52_ve3, c52_ve4, degree, Fin.sum_univ_succ] at e16
  have e17 := (linearPart_eq_zero_iff c52_z c52_w c52_nd c52_det (basis_degree_le (by norm_num)) y
    ((![1, 1, 0, 0, 0] : Exponents 5) + variableExponent (1 : Fin 5)) (variableExponent (4 : Fin 5) + variableExponent (4 : Fin 5))
    (by decide) (by decide) c52_cc44 c52_hint44).mp
    (hE (![1, 1, 0, 0, 0] : Exponents 5) ⟨by rw [c52_mb]; decide, by decide⟩ 4 (by rw [c52_mb]; decide) 1 4 (by decide) ⟨by rw [c52_mb]; decide, by decide⟩ (fun h => by have h1 := h.1; rw [c52_mb] at h1; revert h1; decide))
  rw [c52_sum] at e17; simp [c52_cc44, c52_ve0, c52_ve1, c52_ve2, c52_ve3, c52_ve4, degree, Fin.sum_univ_succ] at e17
  have e18 := (linearPart_eq_zero_iff c52_z c52_w c52_nd c52_det (basis_degree_le (by norm_num)) y
    ((![1, 0, 1, 0, 0] : Exponents 5) + variableExponent (0 : Fin 5)) (variableExponent (2 : Fin 5) + variableExponent (2 : Fin 5))
    (by decide) (by decide) c52_cc22 c52_hint22).mp
    (hE (![1, 0, 1, 0, 0] : Exponents 5) ⟨by rw [c52_mb]; decide, by decide⟩ 2 (by rw [c52_mb]; decide) 0 2 (by decide) ⟨by rw [c52_mb]; decide, by decide⟩ (fun h => by have h1 := h.1; rw [c52_mb] at h1; revert h1; decide))
  rw [c52_sum] at e18; simp [c52_cc22, c52_ve0, c52_ve1, c52_ve2, c52_ve3, c52_ve4, degree, Fin.sum_univ_succ] at e18
  have e19 := (linearPart_eq_zero_iff c52_z c52_w c52_nd c52_det (basis_degree_le (by norm_num)) y
    ((![1, 0, 1, 0, 0] : Exponents 5) + variableExponent (0 : Fin 5)) (variableExponent (2 : Fin 5) + variableExponent (3 : Fin 5))
    (by decide) (by decide) c52_cc23 c52_hint23).mp
    (hE (![1, 0, 1, 0, 0] : Exponents 5) ⟨by rw [c52_mb]; decide, by decide⟩ 2 (by rw [c52_mb]; decide) 0 3 (by decide) ⟨by rw [c52_mb]; decide, by decide⟩ (fun h => by have h1 := h.1; rw [c52_mb] at h1; revert h1; decide))
  rw [c52_sum] at e19; simp [c52_cc23, c52_ve0, c52_ve1, c52_ve2, c52_ve3, c52_ve4, degree, Fin.sum_univ_succ] at e19
  have e20 := (linearPart_eq_zero_iff c52_z c52_w c52_nd c52_det (basis_degree_le (by norm_num)) y
    ((![1, 0, 1, 0, 0] : Exponents 5) + variableExponent (0 : Fin 5)) (variableExponent (2 : Fin 5) + variableExponent (4 : Fin 5))
    (by decide) (by decide) c52_cc24 c52_hint24).mp
    (hE (![1, 0, 1, 0, 0] : Exponents 5) ⟨by rw [c52_mb]; decide, by decide⟩ 2 (by rw [c52_mb]; decide) 0 4 (by decide) ⟨by rw [c52_mb]; decide, by decide⟩ (fun h => by have h1 := h.1; rw [c52_mb] at h1; revert h1; decide))
  rw [c52_sum] at e20; simp [c52_cc24, c52_ve0, c52_ve1, c52_ve2, c52_ve3, c52_ve4, degree, Fin.sum_univ_succ] at e20
  have e21 := (linearPart_eq_zero_iff c52_z c52_w c52_nd c52_det (basis_degree_le (by norm_num)) y
    ((![1, 0, 1, 0, 0] : Exponents 5) + variableExponent (0 : Fin 5)) (variableExponent (3 : Fin 5) + variableExponent (3 : Fin 5))
    (by decide) (by decide) c52_cc33 c52_hint33).mp
    (hE (![1, 0, 1, 0, 0] : Exponents 5) ⟨by rw [c52_mb]; decide, by decide⟩ 3 (by rw [c52_mb]; decide) 0 3 (by decide) ⟨by rw [c52_mb]; decide, by decide⟩ (fun h => by have h1 := h.1; rw [c52_mb] at h1; revert h1; decide))
  rw [c52_sum] at e21; simp [c52_cc33, c52_ve0, c52_ve1, c52_ve2, c52_ve3, c52_ve4, degree, Fin.sum_univ_succ] at e21
  have e22 := (linearPart_eq_zero_iff c52_z c52_w c52_nd c52_det (basis_degree_le (by norm_num)) y
    ((![1, 0, 1, 0, 0] : Exponents 5) + variableExponent (0 : Fin 5)) (variableExponent (3 : Fin 5) + variableExponent (4 : Fin 5))
    (by decide) (by decide) c52_cc34 c52_hint34).mp
    (hE (![1, 0, 1, 0, 0] : Exponents 5) ⟨by rw [c52_mb]; decide, by decide⟩ 3 (by rw [c52_mb]; decide) 0 4 (by decide) ⟨by rw [c52_mb]; decide, by decide⟩ (fun h => by have h1 := h.1; rw [c52_mb] at h1; revert h1; decide))
  rw [c52_sum] at e22; simp [c52_cc34, c52_ve0, c52_ve1, c52_ve2, c52_ve3, c52_ve4, degree, Fin.sum_univ_succ] at e22
  have e23 := (linearPart_eq_zero_iff c52_z c52_w c52_nd c52_det (basis_degree_le (by norm_num)) y
    ((![1, 0, 1, 0, 0] : Exponents 5) + variableExponent (0 : Fin 5)) (variableExponent (4 : Fin 5) + variableExponent (4 : Fin 5))
    (by decide) (by decide) c52_cc44 c52_hint44).mp
    (hE (![1, 0, 1, 0, 0] : Exponents 5) ⟨by rw [c52_mb]; decide, by decide⟩ 4 (by rw [c52_mb]; decide) 0 4 (by decide) ⟨by rw [c52_mb]; decide, by decide⟩ (fun h => by have h1 := h.1; rw [c52_mb] at h1; revert h1; decide))
  rw [c52_sum] at e23; simp [c52_cc44, c52_ve0, c52_ve1, c52_ve2, c52_ve3, c52_ve4, degree, Fin.sum_univ_succ] at e23
  have e24 := (linearPart_eq_zero_iff c52_z c52_w c52_nd c52_det (basis_degree_le (by norm_num)) y
    ((![1, 0, 1, 0, 0] : Exponents 5) + variableExponent (1 : Fin 5)) (variableExponent (2 : Fin 5) + variableExponent (2 : Fin 5))
    (by decide) (by decide) c52_cc22 c52_hint22).mp
    (hE (![1, 0, 1, 0, 0] : Exponents 5) ⟨by rw [c52_mb]; decide, by decide⟩ 2 (by rw [c52_mb]; decide) 1 2 (by decide) ⟨by rw [c52_mb]; decide, by decide⟩ (fun h => by have h1 := h.1; rw [c52_mb] at h1; revert h1; decide))
  rw [c52_sum] at e24; simp [c52_cc22, c52_ve0, c52_ve1, c52_ve2, c52_ve3, c52_ve4, degree, Fin.sum_univ_succ] at e24
  have e25 := (linearPart_eq_zero_iff c52_z c52_w c52_nd c52_det (basis_degree_le (by norm_num)) y
    ((![1, 0, 1, 0, 0] : Exponents 5) + variableExponent (1 : Fin 5)) (variableExponent (2 : Fin 5) + variableExponent (3 : Fin 5))
    (by decide) (by decide) c52_cc23 c52_hint23).mp
    (hE (![1, 0, 1, 0, 0] : Exponents 5) ⟨by rw [c52_mb]; decide, by decide⟩ 2 (by rw [c52_mb]; decide) 1 3 (by decide) ⟨by rw [c52_mb]; decide, by decide⟩ (fun h => by have h1 := h.1; rw [c52_mb] at h1; revert h1; decide))
  rw [c52_sum] at e25; simp [c52_cc23, c52_ve0, c52_ve1, c52_ve2, c52_ve3, c52_ve4, degree, Fin.sum_univ_succ] at e25
  have e26 := (linearPart_eq_zero_iff c52_z c52_w c52_nd c52_det (basis_degree_le (by norm_num)) y
    ((![1, 0, 1, 0, 0] : Exponents 5) + variableExponent (1 : Fin 5)) (variableExponent (2 : Fin 5) + variableExponent (4 : Fin 5))
    (by decide) (by decide) c52_cc24 c52_hint24).mp
    (hE (![1, 0, 1, 0, 0] : Exponents 5) ⟨by rw [c52_mb]; decide, by decide⟩ 2 (by rw [c52_mb]; decide) 1 4 (by decide) ⟨by rw [c52_mb]; decide, by decide⟩ (fun h => by have h1 := h.1; rw [c52_mb] at h1; revert h1; decide))
  rw [c52_sum] at e26; simp [c52_cc24, c52_ve0, c52_ve1, c52_ve2, c52_ve3, c52_ve4, degree, Fin.sum_univ_succ] at e26
  have e27 := (linearPart_eq_zero_iff c52_z c52_w c52_nd c52_det (basis_degree_le (by norm_num)) y
    ((![1, 0, 1, 0, 0] : Exponents 5) + variableExponent (1 : Fin 5)) (variableExponent (3 : Fin 5) + variableExponent (3 : Fin 5))
    (by decide) (by decide) c52_cc33 c52_hint33).mp
    (hE (![1, 0, 1, 0, 0] : Exponents 5) ⟨by rw [c52_mb]; decide, by decide⟩ 3 (by rw [c52_mb]; decide) 1 3 (by decide) ⟨by rw [c52_mb]; decide, by decide⟩ (fun h => by have h1 := h.1; rw [c52_mb] at h1; revert h1; decide))
  rw [c52_sum] at e27; simp [c52_cc33, c52_ve0, c52_ve1, c52_ve2, c52_ve3, c52_ve4, degree, Fin.sum_univ_succ] at e27
  have e28 := (linearPart_eq_zero_iff c52_z c52_w c52_nd c52_det (basis_degree_le (by norm_num)) y
    ((![1, 0, 1, 0, 0] : Exponents 5) + variableExponent (1 : Fin 5)) (variableExponent (3 : Fin 5) + variableExponent (4 : Fin 5))
    (by decide) (by decide) c52_cc34 c52_hint34).mp
    (hE (![1, 0, 1, 0, 0] : Exponents 5) ⟨by rw [c52_mb]; decide, by decide⟩ 3 (by rw [c52_mb]; decide) 1 4 (by decide) ⟨by rw [c52_mb]; decide, by decide⟩ (fun h => by have h1 := h.1; rw [c52_mb] at h1; revert h1; decide))
  rw [c52_sum] at e28; simp [c52_cc34, c52_ve0, c52_ve1, c52_ve2, c52_ve3, c52_ve4, degree, Fin.sum_univ_succ] at e28
  have e29 := (linearPart_eq_zero_iff c52_z c52_w c52_nd c52_det (basis_degree_le (by norm_num)) y
    ((![1, 0, 1, 0, 0] : Exponents 5) + variableExponent (1 : Fin 5)) (variableExponent (4 : Fin 5) + variableExponent (4 : Fin 5))
    (by decide) (by decide) c52_cc44 c52_hint44).mp
    (hE (![1, 0, 1, 0, 0] : Exponents 5) ⟨by rw [c52_mb]; decide, by decide⟩ 4 (by rw [c52_mb]; decide) 1 4 (by decide) ⟨by rw [c52_mb]; decide, by decide⟩ (fun h => by have h1 := h.1; rw [c52_mb] at h1; revert h1; decide))
  rw [c52_sum] at e29; simp [c52_cc44, c52_ve0, c52_ve1, c52_ve2, c52_ve3, c52_ve4, degree, Fin.sum_univ_succ] at e29
  have e30 := (linearPart_eq_zero_iff c52_z c52_w c52_nd c52_det (basis_degree_le (by norm_num)) y
    ((![1, 0, 0, 1, 0] : Exponents 5) + variableExponent (0 : Fin 5)) (variableExponent (2 : Fin 5) + variableExponent (2 : Fin 5))
    (by decide) (by decide) c52_cc22 c52_hint22).mp
    (hE (![1, 0, 0, 1, 0] : Exponents 5) ⟨by rw [c52_mb]; decide, by decide⟩ 2 (by rw [c52_mb]; decide) 0 2 (by decide) ⟨by rw [c52_mb]; decide, by decide⟩ (fun h => by have h1 := h.1; rw [c52_mb] at h1; revert h1; decide))
  rw [c52_sum] at e30; simp [c52_cc22, c52_ve0, c52_ve1, c52_ve2, c52_ve3, c52_ve4, degree, Fin.sum_univ_succ] at e30
  have e31 := (linearPart_eq_zero_iff c52_z c52_w c52_nd c52_det (basis_degree_le (by norm_num)) y
    ((![1, 0, 0, 1, 0] : Exponents 5) + variableExponent (0 : Fin 5)) (variableExponent (2 : Fin 5) + variableExponent (3 : Fin 5))
    (by decide) (by decide) c52_cc23 c52_hint23).mp
    (hE (![1, 0, 0, 1, 0] : Exponents 5) ⟨by rw [c52_mb]; decide, by decide⟩ 2 (by rw [c52_mb]; decide) 0 3 (by decide) ⟨by rw [c52_mb]; decide, by decide⟩ (fun h => by have h1 := h.1; rw [c52_mb] at h1; revert h1; decide))
  rw [c52_sum] at e31; simp [c52_cc23, c52_ve0, c52_ve1, c52_ve2, c52_ve3, c52_ve4, degree, Fin.sum_univ_succ] at e31
  have e32 := (linearPart_eq_zero_iff c52_z c52_w c52_nd c52_det (basis_degree_le (by norm_num)) y
    ((![1, 0, 0, 1, 0] : Exponents 5) + variableExponent (0 : Fin 5)) (variableExponent (2 : Fin 5) + variableExponent (4 : Fin 5))
    (by decide) (by decide) c52_cc24 c52_hint24).mp
    (hE (![1, 0, 0, 1, 0] : Exponents 5) ⟨by rw [c52_mb]; decide, by decide⟩ 2 (by rw [c52_mb]; decide) 0 4 (by decide) ⟨by rw [c52_mb]; decide, by decide⟩ (fun h => by have h1 := h.1; rw [c52_mb] at h1; revert h1; decide))
  rw [c52_sum] at e32; simp [c52_cc24, c52_ve0, c52_ve1, c52_ve2, c52_ve3, c52_ve4, degree, Fin.sum_univ_succ] at e32
  have e33 := (linearPart_eq_zero_iff c52_z c52_w c52_nd c52_det (basis_degree_le (by norm_num)) y
    ((![1, 0, 0, 1, 0] : Exponents 5) + variableExponent (0 : Fin 5)) (variableExponent (3 : Fin 5) + variableExponent (3 : Fin 5))
    (by decide) (by decide) c52_cc33 c52_hint33).mp
    (hE (![1, 0, 0, 1, 0] : Exponents 5) ⟨by rw [c52_mb]; decide, by decide⟩ 3 (by rw [c52_mb]; decide) 0 3 (by decide) ⟨by rw [c52_mb]; decide, by decide⟩ (fun h => by have h1 := h.1; rw [c52_mb] at h1; revert h1; decide))
  rw [c52_sum] at e33; simp [c52_cc33, c52_ve0, c52_ve1, c52_ve2, c52_ve3, c52_ve4, degree, Fin.sum_univ_succ] at e33
  have e34 := (linearPart_eq_zero_iff c52_z c52_w c52_nd c52_det (basis_degree_le (by norm_num)) y
    ((![1, 0, 0, 1, 0] : Exponents 5) + variableExponent (0 : Fin 5)) (variableExponent (3 : Fin 5) + variableExponent (4 : Fin 5))
    (by decide) (by decide) c52_cc34 c52_hint34).mp
    (hE (![1, 0, 0, 1, 0] : Exponents 5) ⟨by rw [c52_mb]; decide, by decide⟩ 3 (by rw [c52_mb]; decide) 0 4 (by decide) ⟨by rw [c52_mb]; decide, by decide⟩ (fun h => by have h1 := h.1; rw [c52_mb] at h1; revert h1; decide))
  rw [c52_sum] at e34; simp [c52_cc34, c52_ve0, c52_ve1, c52_ve2, c52_ve3, c52_ve4, degree, Fin.sum_univ_succ] at e34
  have e35 := (linearPart_eq_zero_iff c52_z c52_w c52_nd c52_det (basis_degree_le (by norm_num)) y
    ((![1, 0, 0, 1, 0] : Exponents 5) + variableExponent (0 : Fin 5)) (variableExponent (4 : Fin 5) + variableExponent (4 : Fin 5))
    (by decide) (by decide) c52_cc44 c52_hint44).mp
    (hE (![1, 0, 0, 1, 0] : Exponents 5) ⟨by rw [c52_mb]; decide, by decide⟩ 4 (by rw [c52_mb]; decide) 0 4 (by decide) ⟨by rw [c52_mb]; decide, by decide⟩ (fun h => by have h1 := h.1; rw [c52_mb] at h1; revert h1; decide))
  rw [c52_sum] at e35; simp [c52_cc44, c52_ve0, c52_ve1, c52_ve2, c52_ve3, c52_ve4, degree, Fin.sum_univ_succ] at e35
  have e36 := (linearPart_eq_zero_iff c52_z c52_w c52_nd c52_det (basis_degree_le (by norm_num)) y
    ((![1, 0, 0, 1, 0] : Exponents 5) + variableExponent (1 : Fin 5)) (variableExponent (2 : Fin 5) + variableExponent (2 : Fin 5))
    (by decide) (by decide) c52_cc22 c52_hint22).mp
    (hE (![1, 0, 0, 1, 0] : Exponents 5) ⟨by rw [c52_mb]; decide, by decide⟩ 2 (by rw [c52_mb]; decide) 1 2 (by decide) ⟨by rw [c52_mb]; decide, by decide⟩ (fun h => by have h1 := h.1; rw [c52_mb] at h1; revert h1; decide))
  rw [c52_sum] at e36; simp [c52_cc22, c52_ve0, c52_ve1, c52_ve2, c52_ve3, c52_ve4, degree, Fin.sum_univ_succ] at e36
  have e37 := (linearPart_eq_zero_iff c52_z c52_w c52_nd c52_det (basis_degree_le (by norm_num)) y
    ((![1, 0, 0, 1, 0] : Exponents 5) + variableExponent (1 : Fin 5)) (variableExponent (2 : Fin 5) + variableExponent (3 : Fin 5))
    (by decide) (by decide) c52_cc23 c52_hint23).mp
    (hE (![1, 0, 0, 1, 0] : Exponents 5) ⟨by rw [c52_mb]; decide, by decide⟩ 2 (by rw [c52_mb]; decide) 1 3 (by decide) ⟨by rw [c52_mb]; decide, by decide⟩ (fun h => by have h1 := h.1; rw [c52_mb] at h1; revert h1; decide))
  rw [c52_sum] at e37; simp [c52_cc23, c52_ve0, c52_ve1, c52_ve2, c52_ve3, c52_ve4, degree, Fin.sum_univ_succ] at e37
  have e38 := (linearPart_eq_zero_iff c52_z c52_w c52_nd c52_det (basis_degree_le (by norm_num)) y
    ((![1, 0, 0, 1, 0] : Exponents 5) + variableExponent (1 : Fin 5)) (variableExponent (2 : Fin 5) + variableExponent (4 : Fin 5))
    (by decide) (by decide) c52_cc24 c52_hint24).mp
    (hE (![1, 0, 0, 1, 0] : Exponents 5) ⟨by rw [c52_mb]; decide, by decide⟩ 2 (by rw [c52_mb]; decide) 1 4 (by decide) ⟨by rw [c52_mb]; decide, by decide⟩ (fun h => by have h1 := h.1; rw [c52_mb] at h1; revert h1; decide))
  rw [c52_sum] at e38; simp [c52_cc24, c52_ve0, c52_ve1, c52_ve2, c52_ve3, c52_ve4, degree, Fin.sum_univ_succ] at e38
  have e39 := (linearPart_eq_zero_iff c52_z c52_w c52_nd c52_det (basis_degree_le (by norm_num)) y
    ((![1, 0, 0, 1, 0] : Exponents 5) + variableExponent (1 : Fin 5)) (variableExponent (3 : Fin 5) + variableExponent (3 : Fin 5))
    (by decide) (by decide) c52_cc33 c52_hint33).mp
    (hE (![1, 0, 0, 1, 0] : Exponents 5) ⟨by rw [c52_mb]; decide, by decide⟩ 3 (by rw [c52_mb]; decide) 1 3 (by decide) ⟨by rw [c52_mb]; decide, by decide⟩ (fun h => by have h1 := h.1; rw [c52_mb] at h1; revert h1; decide))
  rw [c52_sum] at e39; simp [c52_cc33, c52_ve0, c52_ve1, c52_ve2, c52_ve3, c52_ve4, degree, Fin.sum_univ_succ] at e39
  have e40 := (linearPart_eq_zero_iff c52_z c52_w c52_nd c52_det (basis_degree_le (by norm_num)) y
    ((![1, 0, 0, 1, 0] : Exponents 5) + variableExponent (1 : Fin 5)) (variableExponent (3 : Fin 5) + variableExponent (4 : Fin 5))
    (by decide) (by decide) c52_cc34 c52_hint34).mp
    (hE (![1, 0, 0, 1, 0] : Exponents 5) ⟨by rw [c52_mb]; decide, by decide⟩ 3 (by rw [c52_mb]; decide) 1 4 (by decide) ⟨by rw [c52_mb]; decide, by decide⟩ (fun h => by have h1 := h.1; rw [c52_mb] at h1; revert h1; decide))
  rw [c52_sum] at e40; simp [c52_cc34, c52_ve0, c52_ve1, c52_ve2, c52_ve3, c52_ve4, degree, Fin.sum_univ_succ] at e40
  have e41 := (linearPart_eq_zero_iff c52_z c52_w c52_nd c52_det (basis_degree_le (by norm_num)) y
    ((![1, 0, 0, 1, 0] : Exponents 5) + variableExponent (1 : Fin 5)) (variableExponent (4 : Fin 5) + variableExponent (4 : Fin 5))
    (by decide) (by decide) c52_cc44 c52_hint44).mp
    (hE (![1, 0, 0, 1, 0] : Exponents 5) ⟨by rw [c52_mb]; decide, by decide⟩ 4 (by rw [c52_mb]; decide) 1 4 (by decide) ⟨by rw [c52_mb]; decide, by decide⟩ (fun h => by have h1 := h.1; rw [c52_mb] at h1; revert h1; decide))
  rw [c52_sum] at e41; simp [c52_cc44, c52_ve0, c52_ve1, c52_ve2, c52_ve3, c52_ve4, degree, Fin.sum_univ_succ] at e41
  have e42 := (linearPart_eq_zero_iff c52_z c52_w c52_nd c52_det (basis_degree_le (by norm_num)) y
    ((![1, 0, 0, 0, 1] : Exponents 5) + variableExponent (0 : Fin 5)) (variableExponent (2 : Fin 5) + variableExponent (2 : Fin 5))
    (by decide) (by decide) c52_cc22 c52_hint22).mp
    (hE (![1, 0, 0, 0, 1] : Exponents 5) ⟨by rw [c52_mb]; decide, by decide⟩ 2 (by rw [c52_mb]; decide) 0 2 (by decide) ⟨by rw [c52_mb]; decide, by decide⟩ (fun h => by have h1 := h.1; rw [c52_mb] at h1; revert h1; decide))
  rw [c52_sum] at e42; simp [c52_cc22, c52_ve0, c52_ve1, c52_ve2, c52_ve3, c52_ve4, degree, Fin.sum_univ_succ] at e42
  have e43 := (linearPart_eq_zero_iff c52_z c52_w c52_nd c52_det (basis_degree_le (by norm_num)) y
    ((![1, 0, 0, 0, 1] : Exponents 5) + variableExponent (0 : Fin 5)) (variableExponent (2 : Fin 5) + variableExponent (3 : Fin 5))
    (by decide) (by decide) c52_cc23 c52_hint23).mp
    (hE (![1, 0, 0, 0, 1] : Exponents 5) ⟨by rw [c52_mb]; decide, by decide⟩ 2 (by rw [c52_mb]; decide) 0 3 (by decide) ⟨by rw [c52_mb]; decide, by decide⟩ (fun h => by have h1 := h.1; rw [c52_mb] at h1; revert h1; decide))
  rw [c52_sum] at e43; simp [c52_cc23, c52_ve0, c52_ve1, c52_ve2, c52_ve3, c52_ve4, degree, Fin.sum_univ_succ] at e43
  have e44 := (linearPart_eq_zero_iff c52_z c52_w c52_nd c52_det (basis_degree_le (by norm_num)) y
    ((![1, 0, 0, 0, 1] : Exponents 5) + variableExponent (0 : Fin 5)) (variableExponent (2 : Fin 5) + variableExponent (4 : Fin 5))
    (by decide) (by decide) c52_cc24 c52_hint24).mp
    (hE (![1, 0, 0, 0, 1] : Exponents 5) ⟨by rw [c52_mb]; decide, by decide⟩ 2 (by rw [c52_mb]; decide) 0 4 (by decide) ⟨by rw [c52_mb]; decide, by decide⟩ (fun h => by have h1 := h.1; rw [c52_mb] at h1; revert h1; decide))
  rw [c52_sum] at e44; simp [c52_cc24, c52_ve0, c52_ve1, c52_ve2, c52_ve3, c52_ve4, degree, Fin.sum_univ_succ] at e44
  have e45 := (linearPart_eq_zero_iff c52_z c52_w c52_nd c52_det (basis_degree_le (by norm_num)) y
    ((![1, 0, 0, 0, 1] : Exponents 5) + variableExponent (0 : Fin 5)) (variableExponent (3 : Fin 5) + variableExponent (3 : Fin 5))
    (by decide) (by decide) c52_cc33 c52_hint33).mp
    (hE (![1, 0, 0, 0, 1] : Exponents 5) ⟨by rw [c52_mb]; decide, by decide⟩ 3 (by rw [c52_mb]; decide) 0 3 (by decide) ⟨by rw [c52_mb]; decide, by decide⟩ (fun h => by have h1 := h.1; rw [c52_mb] at h1; revert h1; decide))
  rw [c52_sum] at e45; simp [c52_cc33, c52_ve0, c52_ve1, c52_ve2, c52_ve3, c52_ve4, degree, Fin.sum_univ_succ] at e45
  have e46 := (linearPart_eq_zero_iff c52_z c52_w c52_nd c52_det (basis_degree_le (by norm_num)) y
    ((![1, 0, 0, 0, 1] : Exponents 5) + variableExponent (0 : Fin 5)) (variableExponent (3 : Fin 5) + variableExponent (4 : Fin 5))
    (by decide) (by decide) c52_cc34 c52_hint34).mp
    (hE (![1, 0, 0, 0, 1] : Exponents 5) ⟨by rw [c52_mb]; decide, by decide⟩ 3 (by rw [c52_mb]; decide) 0 4 (by decide) ⟨by rw [c52_mb]; decide, by decide⟩ (fun h => by have h1 := h.1; rw [c52_mb] at h1; revert h1; decide))
  rw [c52_sum] at e46; simp [c52_cc34, c52_ve0, c52_ve1, c52_ve2, c52_ve3, c52_ve4, degree, Fin.sum_univ_succ] at e46
  have e47 := (linearPart_eq_zero_iff c52_z c52_w c52_nd c52_det (basis_degree_le (by norm_num)) y
    ((![1, 0, 0, 0, 1] : Exponents 5) + variableExponent (0 : Fin 5)) (variableExponent (4 : Fin 5) + variableExponent (4 : Fin 5))
    (by decide) (by decide) c52_cc44 c52_hint44).mp
    (hE (![1, 0, 0, 0, 1] : Exponents 5) ⟨by rw [c52_mb]; decide, by decide⟩ 4 (by rw [c52_mb]; decide) 0 4 (by decide) ⟨by rw [c52_mb]; decide, by decide⟩ (fun h => by have h1 := h.1; rw [c52_mb] at h1; revert h1; decide))
  rw [c52_sum] at e47; simp [c52_cc44, c52_ve0, c52_ve1, c52_ve2, c52_ve3, c52_ve4, degree, Fin.sum_univ_succ] at e47
  have e48 := (linearPart_eq_zero_iff c52_z c52_w c52_nd c52_det (basis_degree_le (by norm_num)) y
    ((![1, 0, 0, 0, 1] : Exponents 5) + variableExponent (1 : Fin 5)) (variableExponent (2 : Fin 5) + variableExponent (2 : Fin 5))
    (by decide) (by decide) c52_cc22 c52_hint22).mp
    (hE (![1, 0, 0, 0, 1] : Exponents 5) ⟨by rw [c52_mb]; decide, by decide⟩ 2 (by rw [c52_mb]; decide) 1 2 (by decide) ⟨by rw [c52_mb]; decide, by decide⟩ (fun h => by have h1 := h.1; rw [c52_mb] at h1; revert h1; decide))
  rw [c52_sum] at e48; simp [c52_cc22, c52_ve0, c52_ve1, c52_ve2, c52_ve3, c52_ve4, degree, Fin.sum_univ_succ] at e48
  have e49 := (linearPart_eq_zero_iff c52_z c52_w c52_nd c52_det (basis_degree_le (by norm_num)) y
    ((![1, 0, 0, 0, 1] : Exponents 5) + variableExponent (1 : Fin 5)) (variableExponent (2 : Fin 5) + variableExponent (3 : Fin 5))
    (by decide) (by decide) c52_cc23 c52_hint23).mp
    (hE (![1, 0, 0, 0, 1] : Exponents 5) ⟨by rw [c52_mb]; decide, by decide⟩ 2 (by rw [c52_mb]; decide) 1 3 (by decide) ⟨by rw [c52_mb]; decide, by decide⟩ (fun h => by have h1 := h.1; rw [c52_mb] at h1; revert h1; decide))
  rw [c52_sum] at e49; simp [c52_cc23, c52_ve0, c52_ve1, c52_ve2, c52_ve3, c52_ve4, degree, Fin.sum_univ_succ] at e49
  have e50 := (linearPart_eq_zero_iff c52_z c52_w c52_nd c52_det (basis_degree_le (by norm_num)) y
    ((![1, 0, 0, 0, 1] : Exponents 5) + variableExponent (1 : Fin 5)) (variableExponent (2 : Fin 5) + variableExponent (4 : Fin 5))
    (by decide) (by decide) c52_cc24 c52_hint24).mp
    (hE (![1, 0, 0, 0, 1] : Exponents 5) ⟨by rw [c52_mb]; decide, by decide⟩ 2 (by rw [c52_mb]; decide) 1 4 (by decide) ⟨by rw [c52_mb]; decide, by decide⟩ (fun h => by have h1 := h.1; rw [c52_mb] at h1; revert h1; decide))
  rw [c52_sum] at e50; simp [c52_cc24, c52_ve0, c52_ve1, c52_ve2, c52_ve3, c52_ve4, degree, Fin.sum_univ_succ] at e50
  have e51 := (linearPart_eq_zero_iff c52_z c52_w c52_nd c52_det (basis_degree_le (by norm_num)) y
    ((![1, 0, 0, 0, 1] : Exponents 5) + variableExponent (1 : Fin 5)) (variableExponent (3 : Fin 5) + variableExponent (3 : Fin 5))
    (by decide) (by decide) c52_cc33 c52_hint33).mp
    (hE (![1, 0, 0, 0, 1] : Exponents 5) ⟨by rw [c52_mb]; decide, by decide⟩ 3 (by rw [c52_mb]; decide) 1 3 (by decide) ⟨by rw [c52_mb]; decide, by decide⟩ (fun h => by have h1 := h.1; rw [c52_mb] at h1; revert h1; decide))
  rw [c52_sum] at e51; simp [c52_cc33, c52_ve0, c52_ve1, c52_ve2, c52_ve3, c52_ve4, degree, Fin.sum_univ_succ] at e51
  have e52 := (linearPart_eq_zero_iff c52_z c52_w c52_nd c52_det (basis_degree_le (by norm_num)) y
    ((![1, 0, 0, 0, 1] : Exponents 5) + variableExponent (1 : Fin 5)) (variableExponent (3 : Fin 5) + variableExponent (4 : Fin 5))
    (by decide) (by decide) c52_cc34 c52_hint34).mp
    (hE (![1, 0, 0, 0, 1] : Exponents 5) ⟨by rw [c52_mb]; decide, by decide⟩ 3 (by rw [c52_mb]; decide) 1 4 (by decide) ⟨by rw [c52_mb]; decide, by decide⟩ (fun h => by have h1 := h.1; rw [c52_mb] at h1; revert h1; decide))
  rw [c52_sum] at e52; simp [c52_cc34, c52_ve0, c52_ve1, c52_ve2, c52_ve3, c52_ve4, degree, Fin.sum_univ_succ] at e52
  have e53 := (linearPart_eq_zero_iff c52_z c52_w c52_nd c52_det (basis_degree_le (by norm_num)) y
    ((![1, 0, 0, 0, 1] : Exponents 5) + variableExponent (1 : Fin 5)) (variableExponent (4 : Fin 5) + variableExponent (4 : Fin 5))
    (by decide) (by decide) c52_cc44 c52_hint44).mp
    (hE (![1, 0, 0, 0, 1] : Exponents 5) ⟨by rw [c52_mb]; decide, by decide⟩ 4 (by rw [c52_mb]; decide) 1 4 (by decide) ⟨by rw [c52_mb]; decide, by decide⟩ (fun h => by have h1 := h.1; rw [c52_mb] at h1; revert h1; decide))
  rw [c52_sum] at e53; simp [c52_cc44, c52_ve0, c52_ve1, c52_ve2, c52_ve3, c52_ve4, degree, Fin.sum_univ_succ] at e53
  have e54 := (linearPart_eq_zero_iff c52_z c52_w c52_nd c52_det (basis_degree_le (by norm_num)) y
    ((![0, 2, 0, 0, 0] : Exponents 5) + variableExponent (1 : Fin 5)) (variableExponent (2 : Fin 5) + variableExponent (2 : Fin 5))
    (by decide) (by decide) c52_cc22 c52_hint22).mp
    (hE (![0, 2, 0, 0, 0] : Exponents 5) ⟨by rw [c52_mb]; decide, by decide⟩ 2 (by rw [c52_mb]; decide) 1 2 (by decide) ⟨by rw [c52_mb]; decide, by decide⟩ (fun h => by have h1 := h.1; rw [c52_mb] at h1; revert h1; decide))
  rw [c52_sum] at e54; simp [c52_cc22, c52_ve0, c52_ve1, c52_ve2, c52_ve3, c52_ve4, degree, Fin.sum_univ_succ] at e54
  have e55 := (linearPart_eq_zero_iff c52_z c52_w c52_nd c52_det (basis_degree_le (by norm_num)) y
    ((![0, 2, 0, 0, 0] : Exponents 5) + variableExponent (1 : Fin 5)) (variableExponent (2 : Fin 5) + variableExponent (3 : Fin 5))
    (by decide) (by decide) c52_cc23 c52_hint23).mp
    (hE (![0, 2, 0, 0, 0] : Exponents 5) ⟨by rw [c52_mb]; decide, by decide⟩ 2 (by rw [c52_mb]; decide) 1 3 (by decide) ⟨by rw [c52_mb]; decide, by decide⟩ (fun h => by have h1 := h.1; rw [c52_mb] at h1; revert h1; decide))
  rw [c52_sum] at e55; simp [c52_cc23, c52_ve0, c52_ve1, c52_ve2, c52_ve3, c52_ve4, degree, Fin.sum_univ_succ] at e55
  have e56 := (linearPart_eq_zero_iff c52_z c52_w c52_nd c52_det (basis_degree_le (by norm_num)) y
    ((![0, 2, 0, 0, 0] : Exponents 5) + variableExponent (1 : Fin 5)) (variableExponent (2 : Fin 5) + variableExponent (4 : Fin 5))
    (by decide) (by decide) c52_cc24 c52_hint24).mp
    (hE (![0, 2, 0, 0, 0] : Exponents 5) ⟨by rw [c52_mb]; decide, by decide⟩ 2 (by rw [c52_mb]; decide) 1 4 (by decide) ⟨by rw [c52_mb]; decide, by decide⟩ (fun h => by have h1 := h.1; rw [c52_mb] at h1; revert h1; decide))
  rw [c52_sum] at e56; simp [c52_cc24, c52_ve0, c52_ve1, c52_ve2, c52_ve3, c52_ve4, degree, Fin.sum_univ_succ] at e56
  have e57 := (linearPart_eq_zero_iff c52_z c52_w c52_nd c52_det (basis_degree_le (by norm_num)) y
    ((![0, 2, 0, 0, 0] : Exponents 5) + variableExponent (1 : Fin 5)) (variableExponent (3 : Fin 5) + variableExponent (3 : Fin 5))
    (by decide) (by decide) c52_cc33 c52_hint33).mp
    (hE (![0, 2, 0, 0, 0] : Exponents 5) ⟨by rw [c52_mb]; decide, by decide⟩ 3 (by rw [c52_mb]; decide) 1 3 (by decide) ⟨by rw [c52_mb]; decide, by decide⟩ (fun h => by have h1 := h.1; rw [c52_mb] at h1; revert h1; decide))
  rw [c52_sum] at e57; simp [c52_cc33, c52_ve0, c52_ve1, c52_ve2, c52_ve3, c52_ve4, degree, Fin.sum_univ_succ] at e57
  have e58 := (linearPart_eq_zero_iff c52_z c52_w c52_nd c52_det (basis_degree_le (by norm_num)) y
    ((![0, 2, 0, 0, 0] : Exponents 5) + variableExponent (1 : Fin 5)) (variableExponent (3 : Fin 5) + variableExponent (4 : Fin 5))
    (by decide) (by decide) c52_cc34 c52_hint34).mp
    (hE (![0, 2, 0, 0, 0] : Exponents 5) ⟨by rw [c52_mb]; decide, by decide⟩ 3 (by rw [c52_mb]; decide) 1 4 (by decide) ⟨by rw [c52_mb]; decide, by decide⟩ (fun h => by have h1 := h.1; rw [c52_mb] at h1; revert h1; decide))
  rw [c52_sum] at e58; simp [c52_cc34, c52_ve0, c52_ve1, c52_ve2, c52_ve3, c52_ve4, degree, Fin.sum_univ_succ] at e58
  have e59 := (linearPart_eq_zero_iff c52_z c52_w c52_nd c52_det (basis_degree_le (by norm_num)) y
    ((![0, 2, 0, 0, 0] : Exponents 5) + variableExponent (1 : Fin 5)) (variableExponent (4 : Fin 5) + variableExponent (4 : Fin 5))
    (by decide) (by decide) c52_cc44 c52_hint44).mp
    (hE (![0, 2, 0, 0, 0] : Exponents 5) ⟨by rw [c52_mb]; decide, by decide⟩ 4 (by rw [c52_mb]; decide) 1 4 (by decide) ⟨by rw [c52_mb]; decide, by decide⟩ (fun h => by have h1 := h.1; rw [c52_mb] at h1; revert h1; decide))
  rw [c52_sum] at e59; simp [c52_cc44, c52_ve0, c52_ve1, c52_ve2, c52_ve3, c52_ve4, degree, Fin.sum_univ_succ] at e59
  have e60 := (linearPart_eq_zero_iff c52_z c52_w c52_nd c52_det (basis_degree_le (by norm_num)) y
    ((![0, 1, 1, 0, 0] : Exponents 5) + variableExponent (1 : Fin 5)) (variableExponent (2 : Fin 5) + variableExponent (2 : Fin 5))
    (by decide) (by decide) c52_cc22 c52_hint22).mp
    (hE (![0, 1, 1, 0, 0] : Exponents 5) ⟨by rw [c52_mb]; decide, by decide⟩ 2 (by rw [c52_mb]; decide) 1 2 (by decide) ⟨by rw [c52_mb]; decide, by decide⟩ (fun h => by have h1 := h.1; rw [c52_mb] at h1; revert h1; decide))
  rw [c52_sum] at e60; simp [c52_cc22, c52_ve0, c52_ve1, c52_ve2, c52_ve3, c52_ve4, degree, Fin.sum_univ_succ] at e60
  have e61 := (linearPart_eq_zero_iff c52_z c52_w c52_nd c52_det (basis_degree_le (by norm_num)) y
    ((![0, 1, 1, 0, 0] : Exponents 5) + variableExponent (1 : Fin 5)) (variableExponent (2 : Fin 5) + variableExponent (3 : Fin 5))
    (by decide) (by decide) c52_cc23 c52_hint23).mp
    (hE (![0, 1, 1, 0, 0] : Exponents 5) ⟨by rw [c52_mb]; decide, by decide⟩ 2 (by rw [c52_mb]; decide) 1 3 (by decide) ⟨by rw [c52_mb]; decide, by decide⟩ (fun h => by have h1 := h.1; rw [c52_mb] at h1; revert h1; decide))
  rw [c52_sum] at e61; simp [c52_cc23, c52_ve0, c52_ve1, c52_ve2, c52_ve3, c52_ve4, degree, Fin.sum_univ_succ] at e61
  have e62 := (linearPart_eq_zero_iff c52_z c52_w c52_nd c52_det (basis_degree_le (by norm_num)) y
    ((![0, 1, 1, 0, 0] : Exponents 5) + variableExponent (1 : Fin 5)) (variableExponent (2 : Fin 5) + variableExponent (4 : Fin 5))
    (by decide) (by decide) c52_cc24 c52_hint24).mp
    (hE (![0, 1, 1, 0, 0] : Exponents 5) ⟨by rw [c52_mb]; decide, by decide⟩ 2 (by rw [c52_mb]; decide) 1 4 (by decide) ⟨by rw [c52_mb]; decide, by decide⟩ (fun h => by have h1 := h.1; rw [c52_mb] at h1; revert h1; decide))
  rw [c52_sum] at e62; simp [c52_cc24, c52_ve0, c52_ve1, c52_ve2, c52_ve3, c52_ve4, degree, Fin.sum_univ_succ] at e62
  have e63 := (linearPart_eq_zero_iff c52_z c52_w c52_nd c52_det (basis_degree_le (by norm_num)) y
    ((![0, 1, 1, 0, 0] : Exponents 5) + variableExponent (1 : Fin 5)) (variableExponent (3 : Fin 5) + variableExponent (3 : Fin 5))
    (by decide) (by decide) c52_cc33 c52_hint33).mp
    (hE (![0, 1, 1, 0, 0] : Exponents 5) ⟨by rw [c52_mb]; decide, by decide⟩ 3 (by rw [c52_mb]; decide) 1 3 (by decide) ⟨by rw [c52_mb]; decide, by decide⟩ (fun h => by have h1 := h.1; rw [c52_mb] at h1; revert h1; decide))
  rw [c52_sum] at e63; simp [c52_cc33, c52_ve0, c52_ve1, c52_ve2, c52_ve3, c52_ve4, degree, Fin.sum_univ_succ] at e63
  have e64 := (linearPart_eq_zero_iff c52_z c52_w c52_nd c52_det (basis_degree_le (by norm_num)) y
    ((![0, 1, 1, 0, 0] : Exponents 5) + variableExponent (1 : Fin 5)) (variableExponent (3 : Fin 5) + variableExponent (4 : Fin 5))
    (by decide) (by decide) c52_cc34 c52_hint34).mp
    (hE (![0, 1, 1, 0, 0] : Exponents 5) ⟨by rw [c52_mb]; decide, by decide⟩ 3 (by rw [c52_mb]; decide) 1 4 (by decide) ⟨by rw [c52_mb]; decide, by decide⟩ (fun h => by have h1 := h.1; rw [c52_mb] at h1; revert h1; decide))
  rw [c52_sum] at e64; simp [c52_cc34, c52_ve0, c52_ve1, c52_ve2, c52_ve3, c52_ve4, degree, Fin.sum_univ_succ] at e64
  have e65 := (linearPart_eq_zero_iff c52_z c52_w c52_nd c52_det (basis_degree_le (by norm_num)) y
    ((![0, 1, 1, 0, 0] : Exponents 5) + variableExponent (1 : Fin 5)) (variableExponent (4 : Fin 5) + variableExponent (4 : Fin 5))
    (by decide) (by decide) c52_cc44 c52_hint44).mp
    (hE (![0, 1, 1, 0, 0] : Exponents 5) ⟨by rw [c52_mb]; decide, by decide⟩ 4 (by rw [c52_mb]; decide) 1 4 (by decide) ⟨by rw [c52_mb]; decide, by decide⟩ (fun h => by have h1 := h.1; rw [c52_mb] at h1; revert h1; decide))
  rw [c52_sum] at e65; simp [c52_cc44, c52_ve0, c52_ve1, c52_ve2, c52_ve3, c52_ve4, degree, Fin.sum_univ_succ] at e65
  have e66 := (linearPart_eq_zero_iff c52_z c52_w c52_nd c52_det (basis_degree_le (by norm_num)) y
    ((![0, 1, 0, 1, 0] : Exponents 5) + variableExponent (1 : Fin 5)) (variableExponent (2 : Fin 5) + variableExponent (2 : Fin 5))
    (by decide) (by decide) c52_cc22 c52_hint22).mp
    (hE (![0, 1, 0, 1, 0] : Exponents 5) ⟨by rw [c52_mb]; decide, by decide⟩ 2 (by rw [c52_mb]; decide) 1 2 (by decide) ⟨by rw [c52_mb]; decide, by decide⟩ (fun h => by have h1 := h.1; rw [c52_mb] at h1; revert h1; decide))
  rw [c52_sum] at e66; simp [c52_cc22, c52_ve0, c52_ve1, c52_ve2, c52_ve3, c52_ve4, degree, Fin.sum_univ_succ] at e66
  have e67 := (linearPart_eq_zero_iff c52_z c52_w c52_nd c52_det (basis_degree_le (by norm_num)) y
    ((![0, 1, 0, 1, 0] : Exponents 5) + variableExponent (1 : Fin 5)) (variableExponent (2 : Fin 5) + variableExponent (3 : Fin 5))
    (by decide) (by decide) c52_cc23 c52_hint23).mp
    (hE (![0, 1, 0, 1, 0] : Exponents 5) ⟨by rw [c52_mb]; decide, by decide⟩ 2 (by rw [c52_mb]; decide) 1 3 (by decide) ⟨by rw [c52_mb]; decide, by decide⟩ (fun h => by have h1 := h.1; rw [c52_mb] at h1; revert h1; decide))
  rw [c52_sum] at e67; simp [c52_cc23, c52_ve0, c52_ve1, c52_ve2, c52_ve3, c52_ve4, degree, Fin.sum_univ_succ] at e67
  have e68 := (linearPart_eq_zero_iff c52_z c52_w c52_nd c52_det (basis_degree_le (by norm_num)) y
    ((![0, 1, 0, 1, 0] : Exponents 5) + variableExponent (1 : Fin 5)) (variableExponent (2 : Fin 5) + variableExponent (4 : Fin 5))
    (by decide) (by decide) c52_cc24 c52_hint24).mp
    (hE (![0, 1, 0, 1, 0] : Exponents 5) ⟨by rw [c52_mb]; decide, by decide⟩ 2 (by rw [c52_mb]; decide) 1 4 (by decide) ⟨by rw [c52_mb]; decide, by decide⟩ (fun h => by have h1 := h.1; rw [c52_mb] at h1; revert h1; decide))
  rw [c52_sum] at e68; simp [c52_cc24, c52_ve0, c52_ve1, c52_ve2, c52_ve3, c52_ve4, degree, Fin.sum_univ_succ] at e68
  have e69 := (linearPart_eq_zero_iff c52_z c52_w c52_nd c52_det (basis_degree_le (by norm_num)) y
    ((![0, 1, 0, 1, 0] : Exponents 5) + variableExponent (1 : Fin 5)) (variableExponent (3 : Fin 5) + variableExponent (3 : Fin 5))
    (by decide) (by decide) c52_cc33 c52_hint33).mp
    (hE (![0, 1, 0, 1, 0] : Exponents 5) ⟨by rw [c52_mb]; decide, by decide⟩ 3 (by rw [c52_mb]; decide) 1 3 (by decide) ⟨by rw [c52_mb]; decide, by decide⟩ (fun h => by have h1 := h.1; rw [c52_mb] at h1; revert h1; decide))
  rw [c52_sum] at e69; simp [c52_cc33, c52_ve0, c52_ve1, c52_ve2, c52_ve3, c52_ve4, degree, Fin.sum_univ_succ] at e69
  have e70 := (linearPart_eq_zero_iff c52_z c52_w c52_nd c52_det (basis_degree_le (by norm_num)) y
    ((![0, 1, 0, 1, 0] : Exponents 5) + variableExponent (1 : Fin 5)) (variableExponent (3 : Fin 5) + variableExponent (4 : Fin 5))
    (by decide) (by decide) c52_cc34 c52_hint34).mp
    (hE (![0, 1, 0, 1, 0] : Exponents 5) ⟨by rw [c52_mb]; decide, by decide⟩ 3 (by rw [c52_mb]; decide) 1 4 (by decide) ⟨by rw [c52_mb]; decide, by decide⟩ (fun h => by have h1 := h.1; rw [c52_mb] at h1; revert h1; decide))
  rw [c52_sum] at e70; simp [c52_cc34, c52_ve0, c52_ve1, c52_ve2, c52_ve3, c52_ve4, degree, Fin.sum_univ_succ] at e70
  have e71 := (linearPart_eq_zero_iff c52_z c52_w c52_nd c52_det (basis_degree_le (by norm_num)) y
    ((![0, 1, 0, 1, 0] : Exponents 5) + variableExponent (1 : Fin 5)) (variableExponent (4 : Fin 5) + variableExponent (4 : Fin 5))
    (by decide) (by decide) c52_cc44 c52_hint44).mp
    (hE (![0, 1, 0, 1, 0] : Exponents 5) ⟨by rw [c52_mb]; decide, by decide⟩ 4 (by rw [c52_mb]; decide) 1 4 (by decide) ⟨by rw [c52_mb]; decide, by decide⟩ (fun h => by have h1 := h.1; rw [c52_mb] at h1; revert h1; decide))
  rw [c52_sum] at e71; simp [c52_cc44, c52_ve0, c52_ve1, c52_ve2, c52_ve3, c52_ve4, degree, Fin.sum_univ_succ] at e71
  have e72 := (linearPart_eq_zero_iff c52_z c52_w c52_nd c52_det (basis_degree_le (by norm_num)) y
    ((![0, 1, 0, 0, 1] : Exponents 5) + variableExponent (1 : Fin 5)) (variableExponent (2 : Fin 5) + variableExponent (2 : Fin 5))
    (by decide) (by decide) c52_cc22 c52_hint22).mp
    (hE (![0, 1, 0, 0, 1] : Exponents 5) ⟨by rw [c52_mb]; decide, by decide⟩ 2 (by rw [c52_mb]; decide) 1 2 (by decide) ⟨by rw [c52_mb]; decide, by decide⟩ (fun h => by have h1 := h.1; rw [c52_mb] at h1; revert h1; decide))
  rw [c52_sum] at e72; simp [c52_cc22, c52_ve0, c52_ve1, c52_ve2, c52_ve3, c52_ve4, degree, Fin.sum_univ_succ] at e72
  have e73 := (linearPart_eq_zero_iff c52_z c52_w c52_nd c52_det (basis_degree_le (by norm_num)) y
    ((![0, 1, 0, 0, 1] : Exponents 5) + variableExponent (1 : Fin 5)) (variableExponent (2 : Fin 5) + variableExponent (3 : Fin 5))
    (by decide) (by decide) c52_cc23 c52_hint23).mp
    (hE (![0, 1, 0, 0, 1] : Exponents 5) ⟨by rw [c52_mb]; decide, by decide⟩ 2 (by rw [c52_mb]; decide) 1 3 (by decide) ⟨by rw [c52_mb]; decide, by decide⟩ (fun h => by have h1 := h.1; rw [c52_mb] at h1; revert h1; decide))
  rw [c52_sum] at e73; simp [c52_cc23, c52_ve0, c52_ve1, c52_ve2, c52_ve3, c52_ve4, degree, Fin.sum_univ_succ] at e73
  have e77 := (linearPart_eq_zero_iff c52_z c52_w c52_nd c52_det (basis_degree_le (by norm_num)) y
    ((![0, 1, 0, 0, 1] : Exponents 5) + variableExponent (1 : Fin 5)) (variableExponent (4 : Fin 5) + variableExponent (4 : Fin 5))
    (by decide) (by decide) c52_cc44 c52_hint44).mp
    (hE (![0, 1, 0, 0, 1] : Exponents 5) ⟨by rw [c52_mb]; decide, by decide⟩ 4 (by rw [c52_mb]; decide) 1 4 (by decide) ⟨by rw [c52_mb]; decide, by decide⟩ (fun h => by have h1 := h.1; rw [c52_mb] at h1; revert h1; decide))
  rw [c52_sum] at e77; simp [c52_cc44, c52_ve0, c52_ve1, c52_ve2, c52_ve3, c52_ve4, degree, Fin.sum_univ_succ] at e77
  have r0 : ((-32 : ℂ) / 841) * y (![2, 2, 0, 0, 1] : Exponents 5) + ((873 : ℂ) / 841) * y (![2, 2, 0, 1, 0] : Exponents 5) + ((-1055 : ℂ) / 1682) * y (![2, 2, 1, 0, 0] : Exponents 5) + ((318 : ℂ) / 841) * y (![2, 3, 0, 0, 0] : Exponents 5) + ((366 : ℂ) / 841) * y (![3, 1, 0, 0, 1] : Exponents 5) + ((-173 : ℂ) / 841) * y (![3, 1, 0, 1, 0] : Exponents 5) + ((555 : ℂ) / 841) * y (![3, 1, 1, 0, 0] : Exponents 5) + ((-289 : ℂ) / 1682) * y (![3, 2, 0, 0, 0] : Exponents 5) + ((23 : ℂ) / 841) * y (![4, 0, 0, 0, 1] : Exponents 5) + ((5 : ℂ) / 841) * y (![4, 0, 0, 1, 0] : Exponents 5) + ((-475 : ℂ) / 841) * y (![4, 0, 1, 0, 0] : Exponents 5) + ((347 : ℂ) / 841) * y (![4, 1, 0, 0, 0] : Exponents 5) + ((-127 : ℂ) / 1682) * y (![5, 0, 0, 0, 0] : Exponents 5) = 0 := by
    linear_combination ((3 : ℂ) / 29) * e0 + ((-4 : ℂ) / 29) * e1 + ((-1 : ℂ) / 29) * e2 + ((-10 : ℂ) / 29) * e6 + ((16 : ℂ) / 29) * e7 + ((-16 : ℂ) / 29) * e8 + (-1 : ℂ) * e19 + (1 : ℂ) * e30
  have r1 : ((488 : ℂ) / 841) * y (![2, 2, 0, 0, 1] : Exponents 5) + ((-1121 : ℂ) / 1682) * y (![2, 2, 0, 1, 0] : Exponents 5) + ((1494 : ℂ) / 841) * y (![2, 2, 1, 0, 0] : Exponents 5) + ((-108 : ℂ) / 841) * y (![2, 3, 0, 0, 0] : Exponents 5) + ((-171 : ℂ) / 841) * y (![3, 1, 0, 0, 1] : Exponents 5) + ((357 : ℂ) / 1682) * y (![3, 1, 0, 1, 0] : Exponents 5) + ((-2385 : ℂ) / 3364) * y (![3, 1, 1, 0, 0] : Exponents 5) + ((1221 : ℂ) / 1682) * y (![3, 2, 0, 0, 0] : Exponents 5) + ((204 : ℂ) / 841) * y (![4, 0, 0, 0, 1] : Exponents 5) + ((352 : ℂ) / 841) * y (![4, 0, 0, 1, 0] : Exponents 5) + ((-670 : ℂ) / 841) * y (![4, 0, 1, 0, 0] : Exponents 5) + ((112 : ℂ) / 841) * y (![4, 1, 0, 0, 0] : Exponents 5) + ((171 : ℂ) / 1682) * y (![5, 0, 0, 0, 0] : Exponents 5) = 0 := by
    linear_combination ((-16 : ℂ) / 29) * e0 + ((-1 : ℂ) / 29) * e1 + ((-14 : ℂ) / 29) * e2 + ((4 : ℂ) / 29) * e3 + ((1 : ℂ) / 29) * e4 + ((97 : ℂ) / 58) * e6 + ((-27 : ℂ) / 29) * e7 + ((8 : ℂ) / 29) * e8 + ((13 : ℂ) / 29) * e9 + ((16 : ℂ) / 29) * e10 + (-1 : ℂ) * e21 + (1 : ℂ) * e31
  have r2 : ((1088 : ℂ) / 841) * y (![2, 2, 0, 0, 1] : Exponents 5) + ((-1204 : ℂ) / 841) * y (![2, 2, 0, 1, 0] : Exponents 5) + ((9129 : ℂ) / 3364) * y (![2, 2, 1, 0, 0] : Exponents 5) + ((-198 : ℂ) / 841) * y (![2, 3, 0, 0, 0] : Exponents 5) + ((-1467 : ℂ) / 1682) * y (![3, 1, 0, 0, 1] : Exponents 5) + ((813 : ℂ) / 1682) * y (![3, 1, 0, 1, 0] : Exponents 5) + ((-3407 : ℂ) / 3364) * y (![3, 1, 1, 0, 0] : Exponents 5) + ((943 : ℂ) / 841) * y (![3, 2, 0, 0, 0] : Exponents 5) + ((123 : ℂ) / 841) * y (![4, 0, 0, 0, 1] : Exponents 5) + ((665 : ℂ) / 1682) * y (![4, 0, 0, 1, 0] : Exponents 5) + ((-361 : ℂ) / 1682) * y (![4, 0, 1, 0, 0] : Exponents 5) + ((-1122 : ℂ) / 841) * y (![4, 1, 0, 0, 0] : Exponents 5) + ((468 : ℂ) / 841) * y (![5, 0, 0, 0, 0] : Exponents 5) = 0 := by
    linear_combination ((-8 : ℂ) / 29) * e0 + ((31 : ℂ) / 29) * e1 + ((-7 : ℂ) / 29) * e2 + ((-11 : ℂ) / 29) * e3 + ((19 : ℂ) / 29) * e4 + ((155 : ℂ) / 116) * e6 + ((-121 : ℂ) / 58) * e7 + ((4 : ℂ) / 29) * e8 + ((15 : ℂ) / 29) * e9 + ((14 : ℂ) / 29) * e10 + (-1 : ℂ) * e22 + (1 : ℂ) * e32
  have r3 : ((-32 : ℂ) / 841) * y (![1, 3, 0, 0, 1] : Exponents 5) + ((873 : ℂ) / 841) * y (![1, 3, 0, 1, 0] : Exponents 5) + ((-1055 : ℂ) / 1682) * y (![1, 3, 1, 0, 0] : Exponents 5) + ((318 : ℂ) / 841) * y (![1, 4, 0, 0, 0] : Exponents 5) + ((366 : ℂ) / 841) * y (![2, 2, 0, 0, 1] : Exponents 5) + ((-173 : ℂ) / 841) * y (![2, 2, 0, 1, 0] : Exponents 5) + ((555 : ℂ) / 841) * y (![2, 2, 1, 0, 0] : Exponents 5) + ((-289 : ℂ) / 1682) * y (![2, 3, 0, 0, 0] : Exponents 5) + ((23 : ℂ) / 841) * y (![3, 1, 0, 0, 1] : Exponents 5) + ((5 : ℂ) / 841) * y (![3, 1, 0, 1, 0] : Exponents 5) + ((-475 : ℂ) / 841) * y (![3, 1, 1, 0, 0] : Exponents 5) + ((347 : ℂ) / 841) * y (![3, 2, 0, 0, 0] : Exponents 5) + ((-127 : ℂ) / 1682) * y (![4, 1, 0, 0, 0] : Exponents 5) = 0 := by
    linear_combination ((3 : ℂ) / 29) * e6 + ((-4 : ℂ) / 29) * e7 + ((-1 : ℂ) / 29) * e8 + ((-10 : ℂ) / 29) * e12 + ((16 : ℂ) / 29) * e13 + ((-16 : ℂ) / 29) * e14 + (-1 : ℂ) * e25 + (1 : ℂ) * e36
  have r4 : ((488 : ℂ) / 841) * y (![1, 3, 0, 0, 1] : Exponents 5) + ((-1121 : ℂ) / 1682) * y (![1, 3, 0, 1, 0] : Exponents 5) + ((1494 : ℂ) / 841) * y (![1, 3, 1, 0, 0] : Exponents 5) + ((-108 : ℂ) / 841) * y (![1, 4, 0, 0, 0] : Exponents 5) + ((-171 : ℂ) / 841) * y (![2, 2, 0, 0, 1] : Exponents 5) + ((357 : ℂ) / 1682) * y (![2, 2, 0, 1, 0] : Exponents 5) + ((-2385 : ℂ) / 3364) * y (![2, 2, 1, 0, 0] : Exponents 5) + ((1221 : ℂ) / 1682) * y (![2, 3, 0, 0, 0] : Exponents 5) + ((204 : ℂ) / 841) * y (![3, 1, 0, 0, 1] : Exponents 5) + ((352 : ℂ) / 841) * y (![3, 1, 0, 1, 0] : Exponents 5) + ((-670 : ℂ) / 841) * y (![3, 1, 1, 0, 0] : Exponents 5) + ((112 : ℂ) / 841) * y (![3, 2, 0, 0, 0] : Exponents 5) + ((171 : ℂ) / 1682) * y (![4, 1, 0, 0, 0] : Exponents 5) = 0 := by
    linear_combination ((-16 : ℂ) / 29) * e6 + ((-1 : ℂ) / 29) * e7 + ((-14 : ℂ) / 29) * e8 + ((4 : ℂ) / 29) * e9 + ((1 : ℂ) / 29) * e10 + ((97 : ℂ) / 58) * e12 + ((-27 : ℂ) / 29) * e13 + ((8 : ℂ) / 29) * e14 + ((13 : ℂ) / 29) * e15 + ((16 : ℂ) / 29) * e16 + (-1 : ℂ) * e27 + (1 : ℂ) * e37
  have r5 : ((1088 : ℂ) / 841) * y (![1, 3, 0, 0, 1] : Exponents 5) + ((-1204 : ℂ) / 841) * y (![1, 3, 0, 1, 0] : Exponents 5) + ((9129 : ℂ) / 3364) * y (![1, 3, 1, 0, 0] : Exponents 5) + ((-198 : ℂ) / 841) * y (![1, 4, 0, 0, 0] : Exponents 5) + ((-1467 : ℂ) / 1682) * y (![2, 2, 0, 0, 1] : Exponents 5) + ((813 : ℂ) / 1682) * y (![2, 2, 0, 1, 0] : Exponents 5) + ((-3407 : ℂ) / 3364) * y (![2, 2, 1, 0, 0] : Exponents 5) + ((943 : ℂ) / 841) * y (![2, 3, 0, 0, 0] : Exponents 5) + ((123 : ℂ) / 841) * y (![3, 1, 0, 0, 1] : Exponents 5) + ((665 : ℂ) / 1682) * y (![3, 1, 0, 1, 0] : Exponents 5) + ((-361 : ℂ) / 1682) * y (![3, 1, 1, 0, 0] : Exponents 5) + ((-1122 : ℂ) / 841) * y (![3, 2, 0, 0, 0] : Exponents 5) + ((468 : ℂ) / 841) * y (![4, 1, 0, 0, 0] : Exponents 5) = 0 := by
    linear_combination ((-8 : ℂ) / 29) * e6 + ((31 : ℂ) / 29) * e7 + ((-7 : ℂ) / 29) * e8 + ((-11 : ℂ) / 29) * e9 + ((19 : ℂ) / 29) * e10 + ((155 : ℂ) / 116) * e12 + ((-121 : ℂ) / 58) * e13 + ((4 : ℂ) / 29) * e14 + ((15 : ℂ) / 29) * e15 + ((14 : ℂ) / 29) * e16 + (-1 : ℂ) * e28 + (1 : ℂ) * e38
  have r6 : ((871 : ℂ) / 841) * y (![2, 2, 0, 0, 1] : Exponents 5) + ((-30 : ℂ) / 841) * y (![2, 2, 0, 1, 0] : Exponents 5) + ((1357 : ℂ) / 1682) * y (![2, 2, 1, 0, 0] : Exponents 5) + ((648 : ℂ) / 841) * y (![2, 3, 0, 0, 0] : Exponents 5) + ((-180 : ℂ) / 841) * y (![3, 1, 0, 0, 1] : Exponents 5) + ((367 : ℂ) / 841) * y (![3, 1, 0, 1, 0] : Exponents 5) + ((-852 : ℂ) / 841) * y (![3, 1, 1, 0, 0] : Exponents 5) + ((952 : ℂ) / 841) * y (![3, 2, 0, 0, 0] : Exponents 5) + ((350 : ℂ) / 841) * y (![4, 0, 0, 0, 1] : Exponents 5) + ((-253 : ℂ) / 841) * y (![4, 0, 0, 1, 0] : Exponents 5) + ((133 : ℂ) / 1682) * y (![4, 0, 1, 0, 0] : Exponents 5) + ((-821 : ℂ) / 1682) * y (![4, 1, 0, 0, 0] : Exponents 5) + ((371 : ℂ) / 1682) * y (![5, 0, 0, 0, 0] : Exponents 5) = 0 := by
    linear_combination ((-1 : ℂ) / 29) * e0 + ((11 : ℂ) / 29) * e1 + ((-19 : ℂ) / 29) * e2 + ((42 : ℂ) / 29) * e6 + ((-15 : ℂ) / 29) * e7 + ((15 : ℂ) / 29) * e8 + (-1 : ℂ) * e20 + (1 : ℂ) * e42
  have r7 : ((1043 : ℂ) / 1682) * y (![2, 2, 0, 0, 1] : Exponents 5) + ((-594 : ℂ) / 841) * y (![2, 2, 0, 1, 0] : Exponents 5) + ((1756 : ℂ) / 841) * y (![2, 2, 1, 0, 0] : Exponents 5) + ((-353 : ℂ) / 841) * y (![2, 3, 0, 0, 0] : Exponents 5) + ((-1925 : ℂ) / 1682) * y (![3, 1, 0, 0, 1] : Exponents 5) + ((376 : ℂ) / 841) * y (![3, 1, 0, 1, 0] : Exponents 5) + ((-2809 : ℂ) / 1682) * y (![3, 1, 1, 0, 0] : Exponents 5) + ((802 : ℂ) / 841) * y (![3, 2, 0, 0, 0] : Exponents 5) + ((612 : ℂ) / 841) * y (![4, 0, 0, 0, 1] : Exponents 5) + ((-104 : ℂ) / 841) * y (![4, 0, 0, 1, 0] : Exponents 5) + ((-569 : ℂ) / 1682) * y (![4, 0, 1, 0, 0] : Exponents 5) + ((-1213 : ℂ) / 1682) * y (![4, 1, 0, 0, 0] : Exponents 5) + ((532 : ℂ) / 841) * y (![5, 0, 0, 0, 0] : Exponents 5) = 0 := by
    linear_combination ((-8 : ℂ) / 29) * e0 + ((30 : ℂ) / 29) * e1 + ((-10 : ℂ) / 29) * e2 + ((4 : ℂ) / 29) * e4 + ((1 : ℂ) / 29) * e5 + ((155 : ℂ) / 116) * e6 + ((-37 : ℂ) / 58) * e7 + ((14 : ℂ) / 29) * e8 + ((13 : ℂ) / 29) * e10 + ((16 : ℂ) / 29) * e11 + (-1 : ℂ) * e22 + (1 : ℂ) * e43
  have r8 : ((-169 : ℂ) / 1682) * y (![2, 2, 0, 0, 1] : Exponents 5) + ((-63 : ℂ) / 1682) * y (![2, 2, 0, 1, 0] : Exponents 5) + ((1797 : ℂ) / 3364) * y (![2, 2, 1, 0, 0] : Exponents 5) + ((141 : ℂ) / 841) * y (![2, 3, 0, 0, 0] : Exponents 5) + ((476 : ℂ) / 841) * y (![3, 1, 0, 0, 1] : Exponents 5) + ((-307 : ℂ) / 1682) * y (![3, 1, 0, 1, 0] : Exponents 5) + ((755 : ℂ) / 3364) * y (![3, 1, 1, 0, 0] : Exponents 5) + ((-1805 : ℂ) / 1682) * y (![3, 2, 0, 0, 0] : Exponents 5) + ((75 : ℂ) / 1682) * y (![4, 0, 0, 0, 1] : Exponents 5) + ((-53 : ℂ) / 841) * y (![4, 0, 0, 1, 0] : Exponents 5) + ((-968 : ℂ) / 841) * y (![4, 0, 1, 0, 0] : Exponents 5) + ((393 : ℂ) / 1682) * y (![4, 1, 0, 0, 0] : Exponents 5) + ((67 : ℂ) / 841) * y (![5, 0, 0, 0, 0] : Exponents 5) = 0 := by
    linear_combination ((-48 : ℂ) / 29) * e0 + ((6 : ℂ) / 29) * e1 + ((17 : ℂ) / 29) * e2 + ((-11 : ℂ) / 29) * e4 + ((19 : ℂ) / 29) * e5 + ((15 : ℂ) / 29) * e6 + ((-24 : ℂ) / 29) * e7 + ((-18 : ℂ) / 29) * e8 + ((15 : ℂ) / 29) * e10 + ((14 : ℂ) / 29) * e11 + (-1 : ℂ) * e23 + (1 : ℂ) * e44
  have r9 : ((-1161 : ℂ) / 841) * y (![2, 2, 0, 0, 1] : Exponents 5) + ((6819 : ℂ) / 3364) * y (![2, 2, 0, 1, 0] : Exponents 5) + ((-1853 : ℂ) / 841) * y (![2, 2, 1, 0, 0] : Exponents 5) + ((6039 : ℂ) / 6728) * y (![2, 3, 0, 0, 0] : Exponents 5) + ((5843 : ℂ) / 3364) * y (![3, 1, 0, 0, 1] : Exponents 5) + ((-1104 : ℂ) / 841) * y (![3, 1, 0, 1, 0] : Exponents 5) + ((2585 : ℂ) / 841) * y (![3, 1, 1, 0, 0] : Exponents 5) + ((-4825 : ℂ) / 1682) * y (![3, 2, 0, 0, 0] : Exponents 5) + ((180 : ℂ) / 841) * y (![4, 0, 0, 0, 1] : Exponents 5) + ((-445 : ℂ) / 1682) * y (![4, 0, 0, 1, 0] : Exponents 5) + ((-1120 : ℂ) / 841) * y (![4, 0, 1, 0, 0] : Exponents 5) + ((5733 : ℂ) / 3364) * y (![4, 1, 0, 0, 0] : Exponents 5) + ((939 : ℂ) / 1682) * y (![5, 0, 0, 0, 0] : Exponents 5) = 0 := by
    linear_combination ((-8 : ℂ) / 29) * e1 + ((16 : ℂ) / 29) * e2 + ((30 : ℂ) / 29) * e3 + ((-9 : ℂ) / 29) * e4 + ((14 : ℂ) / 29) * e5 + ((155 : ℂ) / 116) * e7 + ((-97 : ℂ) / 58) * e8 + ((-37 : ℂ) / 58) * e9 + ((41 : ℂ) / 29) * e10 + ((-8 : ℂ) / 29) * e11 + (-1 : ℂ) * e34 + (1 : ℂ) * e45
  have r10 : ((-2357 : ℂ) / 1682) * y (![2, 2, 0, 0, 1] : Exponents 5) + ((1193 : ℂ) / 841) * y (![2, 2, 0, 1, 0] : Exponents 5) + ((-10837 : ℂ) / 6728) * y (![2, 2, 1, 0, 0] : Exponents 5) + ((3479 : ℂ) / 6728) * y (![2, 3, 0, 0, 0] : Exponents 5) + ((6627 : ℂ) / 3364) * y (![3, 1, 0, 0, 1] : Exponents 5) + ((879 : ℂ) / 3364) * y (![3, 1, 0, 1, 0] : Exponents 5) + ((3957 : ℂ) / 3364) * y (![3, 1, 1, 0, 0] : Exponents 5) + ((-1281 : ℂ) / 3364) * y (![3, 2, 0, 0, 0] : Exponents 5) + ((653 : ℂ) / 1682) * y (![4, 0, 0, 0, 1] : Exponents 5) + ((-231 : ℂ) / 841) * y (![4, 0, 0, 1, 0] : Exponents 5) + ((-472 : ℂ) / 841) * y (![4, 0, 1, 0, 0] : Exponents 5) + ((10541 : ℂ) / 6728) * y (![4, 1, 0, 0, 0] : Exponents 5) + ((-758 : ℂ) / 841) * y (![5, 0, 0, 0, 0] : Exponents 5) = 0 := by
    linear_combination ((-48 : ℂ) / 29) * e1 + ((8 : ℂ) / 29) * e2 + ((6 : ℂ) / 29) * e3 + ((-14 : ℂ) / 29) * e4 + ((7 : ℂ) / 29) * e5 + ((15 : ℂ) / 29) * e7 + ((-155 : ℂ) / 116) * e8 + ((-24 : ℂ) / 29) * e9 + ((85 : ℂ) / 58) * e10 + ((-4 : ℂ) / 29) * e11 + (-1 : ℂ) * e35 + (1 : ℂ) * e46
  have r11 : ((871 : ℂ) / 841) * y (![1, 3, 0, 0, 1] : Exponents 5) + ((-30 : ℂ) / 841) * y (![1, 3, 0, 1, 0] : Exponents 5) + ((1357 : ℂ) / 1682) * y (![1, 3, 1, 0, 0] : Exponents 5) + ((648 : ℂ) / 841) * y (![1, 4, 0, 0, 0] : Exponents 5) + ((-180 : ℂ) / 841) * y (![2, 2, 0, 0, 1] : Exponents 5) + ((367 : ℂ) / 841) * y (![2, 2, 0, 1, 0] : Exponents 5) + ((-852 : ℂ) / 841) * y (![2, 2, 1, 0, 0] : Exponents 5) + ((952 : ℂ) / 841) * y (![2, 3, 0, 0, 0] : Exponents 5) + ((350 : ℂ) / 841) * y (![3, 1, 0, 0, 1] : Exponents 5) + ((-253 : ℂ) / 841) * y (![3, 1, 0, 1, 0] : Exponents 5) + ((133 : ℂ) / 1682) * y (![3, 1, 1, 0, 0] : Exponents 5) + ((-821 : ℂ) / 1682) * y (![3, 2, 0, 0, 0] : Exponents 5) + ((371 : ℂ) / 1682) * y (![4, 1, 0, 0, 0] : Exponents 5) = 0 := by
    linear_combination ((-1 : ℂ) / 29) * e6 + ((11 : ℂ) / 29) * e7 + ((-19 : ℂ) / 29) * e8 + ((42 : ℂ) / 29) * e12 + ((-15 : ℂ) / 29) * e13 + ((15 : ℂ) / 29) * e14 + (-1 : ℂ) * e26 + (1 : ℂ) * e48
  have r12 : ((1043 : ℂ) / 1682) * y (![1, 3, 0, 0, 1] : Exponents 5) + ((-594 : ℂ) / 841) * y (![1, 3, 0, 1, 0] : Exponents 5) + ((1756 : ℂ) / 841) * y (![1, 3, 1, 0, 0] : Exponents 5) + ((-353 : ℂ) / 841) * y (![1, 4, 0, 0, 0] : Exponents 5) + ((-1925 : ℂ) / 1682) * y (![2, 2, 0, 0, 1] : Exponents 5) + ((376 : ℂ) / 841) * y (![2, 2, 0, 1, 0] : Exponents 5) + ((-2809 : ℂ) / 1682) * y (![2, 2, 1, 0, 0] : Exponents 5) + ((802 : ℂ) / 841) * y (![2, 3, 0, 0, 0] : Exponents 5) + ((612 : ℂ) / 841) * y (![3, 1, 0, 0, 1] : Exponents 5) + ((-104 : ℂ) / 841) * y (![3, 1, 0, 1, 0] : Exponents 5) + ((-569 : ℂ) / 1682) * y (![3, 1, 1, 0, 0] : Exponents 5) + ((-1213 : ℂ) / 1682) * y (![3, 2, 0, 0, 0] : Exponents 5) + ((532 : ℂ) / 841) * y (![4, 1, 0, 0, 0] : Exponents 5) = 0 := by
    linear_combination ((-8 : ℂ) / 29) * e6 + ((30 : ℂ) / 29) * e7 + ((-10 : ℂ) / 29) * e8 + ((4 : ℂ) / 29) * e10 + ((1 : ℂ) / 29) * e11 + ((155 : ℂ) / 116) * e12 + ((-37 : ℂ) / 58) * e13 + ((14 : ℂ) / 29) * e14 + ((13 : ℂ) / 29) * e16 + ((16 : ℂ) / 29) * e17 + (-1 : ℂ) * e28 + (1 : ℂ) * e49
  have r13 : ((-169 : ℂ) / 1682) * y (![1, 3, 0, 0, 1] : Exponents 5) + ((-63 : ℂ) / 1682) * y (![1, 3, 0, 1, 0] : Exponents 5) + ((1797 : ℂ) / 3364) * y (![1, 3, 1, 0, 0] : Exponents 5) + ((141 : ℂ) / 841) * y (![1, 4, 0, 0, 0] : Exponents 5) + ((476 : ℂ) / 841) * y (![2, 2, 0, 0, 1] : Exponents 5) + ((-307 : ℂ) / 1682) * y (![2, 2, 0, 1, 0] : Exponents 5) + ((755 : ℂ) / 3364) * y (![2, 2, 1, 0, 0] : Exponents 5) + ((-1805 : ℂ) / 1682) * y (![2, 3, 0, 0, 0] : Exponents 5) + ((75 : ℂ) / 1682) * y (![3, 1, 0, 0, 1] : Exponents 5) + ((-53 : ℂ) / 841) * y (![3, 1, 0, 1, 0] : Exponents 5) + ((-968 : ℂ) / 841) * y (![3, 1, 1, 0, 0] : Exponents 5) + ((393 : ℂ) / 1682) * y (![3, 2, 0, 0, 0] : Exponents 5) + ((67 : ℂ) / 841) * y (![4, 1, 0, 0, 0] : Exponents 5) = 0 := by
    linear_combination ((-48 : ℂ) / 29) * e6 + ((6 : ℂ) / 29) * e7 + ((17 : ℂ) / 29) * e8 + ((-11 : ℂ) / 29) * e10 + ((19 : ℂ) / 29) * e11 + ((15 : ℂ) / 29) * e12 + ((-24 : ℂ) / 29) * e13 + ((-18 : ℂ) / 29) * e14 + ((15 : ℂ) / 29) * e16 + ((14 : ℂ) / 29) * e17 + (-1 : ℂ) * e29 + (1 : ℂ) * e50
  have r14 : ((-1161 : ℂ) / 841) * y (![1, 3, 0, 0, 1] : Exponents 5) + ((6819 : ℂ) / 3364) * y (![1, 3, 0, 1, 0] : Exponents 5) + ((-1853 : ℂ) / 841) * y (![1, 3, 1, 0, 0] : Exponents 5) + ((6039 : ℂ) / 6728) * y (![1, 4, 0, 0, 0] : Exponents 5) + ((5843 : ℂ) / 3364) * y (![2, 2, 0, 0, 1] : Exponents 5) + ((-1104 : ℂ) / 841) * y (![2, 2, 0, 1, 0] : Exponents 5) + ((2585 : ℂ) / 841) * y (![2, 2, 1, 0, 0] : Exponents 5) + ((-4825 : ℂ) / 1682) * y (![2, 3, 0, 0, 0] : Exponents 5) + ((180 : ℂ) / 841) * y (![3, 1, 0, 0, 1] : Exponents 5) + ((-445 : ℂ) / 1682) * y (![3, 1, 0, 1, 0] : Exponents 5) + ((-1120 : ℂ) / 841) * y (![3, 1, 1, 0, 0] : Exponents 5) + ((5733 : ℂ) / 3364) * y (![3, 2, 0, 0, 0] : Exponents 5) + ((939 : ℂ) / 1682) * y (![4, 1, 0, 0, 0] : Exponents 5) = 0 := by
    linear_combination ((-8 : ℂ) / 29) * e7 + ((16 : ℂ) / 29) * e8 + ((30 : ℂ) / 29) * e9 + ((-9 : ℂ) / 29) * e10 + ((14 : ℂ) / 29) * e11 + ((155 : ℂ) / 116) * e13 + ((-97 : ℂ) / 58) * e14 + ((-37 : ℂ) / 58) * e15 + ((41 : ℂ) / 29) * e16 + ((-8 : ℂ) / 29) * e17 + (-1 : ℂ) * e40 + (1 : ℂ) * e51
  have r15 : ((-2357 : ℂ) / 1682) * y (![1, 3, 0, 0, 1] : Exponents 5) + ((1193 : ℂ) / 841) * y (![1, 3, 0, 1, 0] : Exponents 5) + ((-10837 : ℂ) / 6728) * y (![1, 3, 1, 0, 0] : Exponents 5) + ((3479 : ℂ) / 6728) * y (![1, 4, 0, 0, 0] : Exponents 5) + ((6627 : ℂ) / 3364) * y (![2, 2, 0, 0, 1] : Exponents 5) + ((879 : ℂ) / 3364) * y (![2, 2, 0, 1, 0] : Exponents 5) + ((3957 : ℂ) / 3364) * y (![2, 2, 1, 0, 0] : Exponents 5) + ((-1281 : ℂ) / 3364) * y (![2, 3, 0, 0, 0] : Exponents 5) + ((653 : ℂ) / 1682) * y (![3, 1, 0, 0, 1] : Exponents 5) + ((-231 : ℂ) / 841) * y (![3, 1, 0, 1, 0] : Exponents 5) + ((-472 : ℂ) / 841) * y (![3, 1, 1, 0, 0] : Exponents 5) + ((10541 : ℂ) / 6728) * y (![3, 2, 0, 0, 0] : Exponents 5) + ((-758 : ℂ) / 841) * y (![4, 1, 0, 0, 0] : Exponents 5) = 0 := by
    linear_combination ((-48 : ℂ) / 29) * e7 + ((8 : ℂ) / 29) * e8 + ((6 : ℂ) / 29) * e9 + ((-14 : ℂ) / 29) * e10 + ((7 : ℂ) / 29) * e11 + ((15 : ℂ) / 29) * e13 + ((-155 : ℂ) / 116) * e14 + ((-24 : ℂ) / 29) * e15 + ((85 : ℂ) / 58) * e16 + ((-4 : ℂ) / 29) * e17 + (-1 : ℂ) * e41 + (1 : ℂ) * e52
  have r16 : ((-32 : ℂ) / 841) * y (![0, 4, 0, 0, 1] : Exponents 5) + ((873 : ℂ) / 841) * y (![0, 4, 0, 1, 0] : Exponents 5) + ((-1055 : ℂ) / 1682) * y (![0, 4, 1, 0, 0] : Exponents 5) + ((318 : ℂ) / 841) * y (![0, 5, 0, 0, 0] : Exponents 5) + ((366 : ℂ) / 841) * y (![1, 3, 0, 0, 1] : Exponents 5) + ((-173 : ℂ) / 841) * y (![1, 3, 0, 1, 0] : Exponents 5) + ((555 : ℂ) / 841) * y (![1, 3, 1, 0, 0] : Exponents 5) + ((-289 : ℂ) / 1682) * y (![1, 4, 0, 0, 0] : Exponents 5) + ((23 : ℂ) / 841) * y (![2, 2, 0, 0, 1] : Exponents 5) + ((5 : ℂ) / 841) * y (![2, 2, 0, 1, 0] : Exponents 5) + ((-475 : ℂ) / 841) * y (![2, 2, 1, 0, 0] : Exponents 5) + ((347 : ℂ) / 841) * y (![2, 3, 0, 0, 0] : Exponents 5) + ((-127 : ℂ) / 1682) * y (![3, 2, 0, 0, 0] : Exponents 5) = 0 := by
    linear_combination ((3 : ℂ) / 29) * e12 + ((-4 : ℂ) / 29) * e13 + ((-1 : ℂ) / 29) * e14 + ((-10 : ℂ) / 29) * e54 + ((16 : ℂ) / 29) * e55 + ((-16 : ℂ) / 29) * e56 + (-1 : ℂ) * e61 + (1 : ℂ) * e66
  have r17 : ((488 : ℂ) / 841) * y (![0, 4, 0, 0, 1] : Exponents 5) + ((-1121 : ℂ) / 1682) * y (![0, 4, 0, 1, 0] : Exponents 5) + ((1494 : ℂ) / 841) * y (![0, 4, 1, 0, 0] : Exponents 5) + ((-108 : ℂ) / 841) * y (![0, 5, 0, 0, 0] : Exponents 5) + ((-171 : ℂ) / 841) * y (![1, 3, 0, 0, 1] : Exponents 5) + ((357 : ℂ) / 1682) * y (![1, 3, 0, 1, 0] : Exponents 5) + ((-2385 : ℂ) / 3364) * y (![1, 3, 1, 0, 0] : Exponents 5) + ((1221 : ℂ) / 1682) * y (![1, 4, 0, 0, 0] : Exponents 5) + ((204 : ℂ) / 841) * y (![2, 2, 0, 0, 1] : Exponents 5) + ((352 : ℂ) / 841) * y (![2, 2, 0, 1, 0] : Exponents 5) + ((-670 : ℂ) / 841) * y (![2, 2, 1, 0, 0] : Exponents 5) + ((112 : ℂ) / 841) * y (![2, 3, 0, 0, 0] : Exponents 5) + ((171 : ℂ) / 1682) * y (![3, 2, 0, 0, 0] : Exponents 5) = 0 := by
    linear_combination ((-16 : ℂ) / 29) * e12 + ((-1 : ℂ) / 29) * e13 + ((-14 : ℂ) / 29) * e14 + ((4 : ℂ) / 29) * e15 + ((1 : ℂ) / 29) * e16 + ((97 : ℂ) / 58) * e54 + ((-27 : ℂ) / 29) * e55 + ((8 : ℂ) / 29) * e56 + ((13 : ℂ) / 29) * e57 + ((16 : ℂ) / 29) * e58 + (-1 : ℂ) * e63 + (1 : ℂ) * e67
  have r18 : ((1088 : ℂ) / 841) * y (![0, 4, 0, 0, 1] : Exponents 5) + ((-1204 : ℂ) / 841) * y (![0, 4, 0, 1, 0] : Exponents 5) + ((9129 : ℂ) / 3364) * y (![0, 4, 1, 0, 0] : Exponents 5) + ((-198 : ℂ) / 841) * y (![0, 5, 0, 0, 0] : Exponents 5) + ((-1467 : ℂ) / 1682) * y (![1, 3, 0, 0, 1] : Exponents 5) + ((813 : ℂ) / 1682) * y (![1, 3, 0, 1, 0] : Exponents 5) + ((-3407 : ℂ) / 3364) * y (![1, 3, 1, 0, 0] : Exponents 5) + ((943 : ℂ) / 841) * y (![1, 4, 0, 0, 0] : Exponents 5) + ((123 : ℂ) / 841) * y (![2, 2, 0, 0, 1] : Exponents 5) + ((665 : ℂ) / 1682) * y (![2, 2, 0, 1, 0] : Exponents 5) + ((-361 : ℂ) / 1682) * y (![2, 2, 1, 0, 0] : Exponents 5) + ((-1122 : ℂ) / 841) * y (![2, 3, 0, 0, 0] : Exponents 5) + ((468 : ℂ) / 841) * y (![3, 2, 0, 0, 0] : Exponents 5) = 0 := by
    linear_combination ((-8 : ℂ) / 29) * e12 + ((31 : ℂ) / 29) * e13 + ((-7 : ℂ) / 29) * e14 + ((-11 : ℂ) / 29) * e15 + ((19 : ℂ) / 29) * e16 + ((155 : ℂ) / 116) * e54 + ((-121 : ℂ) / 58) * e55 + ((4 : ℂ) / 29) * e56 + ((15 : ℂ) / 29) * e57 + ((14 : ℂ) / 29) * e58 + (-1 : ℂ) * e64 + (1 : ℂ) * e68
  have r19 : ((871 : ℂ) / 841) * y (![0, 4, 0, 0, 1] : Exponents 5) + ((-30 : ℂ) / 841) * y (![0, 4, 0, 1, 0] : Exponents 5) + ((1357 : ℂ) / 1682) * y (![0, 4, 1, 0, 0] : Exponents 5) + ((648 : ℂ) / 841) * y (![0, 5, 0, 0, 0] : Exponents 5) + ((-180 : ℂ) / 841) * y (![1, 3, 0, 0, 1] : Exponents 5) + ((367 : ℂ) / 841) * y (![1, 3, 0, 1, 0] : Exponents 5) + ((-852 : ℂ) / 841) * y (![1, 3, 1, 0, 0] : Exponents 5) + ((952 : ℂ) / 841) * y (![1, 4, 0, 0, 0] : Exponents 5) + ((350 : ℂ) / 841) * y (![2, 2, 0, 0, 1] : Exponents 5) + ((-253 : ℂ) / 841) * y (![2, 2, 0, 1, 0] : Exponents 5) + ((133 : ℂ) / 1682) * y (![2, 2, 1, 0, 0] : Exponents 5) + ((-821 : ℂ) / 1682) * y (![2, 3, 0, 0, 0] : Exponents 5) + ((371 : ℂ) / 1682) * y (![3, 2, 0, 0, 0] : Exponents 5) = 0 := by
    linear_combination ((-1 : ℂ) / 29) * e12 + ((11 : ℂ) / 29) * e13 + ((-19 : ℂ) / 29) * e14 + ((42 : ℂ) / 29) * e54 + ((-15 : ℂ) / 29) * e55 + ((15 : ℂ) / 29) * e56 + (-1 : ℂ) * e62 + (1 : ℂ) * e72
  have r20 : ((1043 : ℂ) / 1682) * y (![0, 4, 0, 0, 1] : Exponents 5) + ((-594 : ℂ) / 841) * y (![0, 4, 0, 1, 0] : Exponents 5) + ((1756 : ℂ) / 841) * y (![0, 4, 1, 0, 0] : Exponents 5) + ((-353 : ℂ) / 841) * y (![0, 5, 0, 0, 0] : Exponents 5) + ((-1925 : ℂ) / 1682) * y (![1, 3, 0, 0, 1] : Exponents 5) + ((376 : ℂ) / 841) * y (![1, 3, 0, 1, 0] : Exponents 5) + ((-2809 : ℂ) / 1682) * y (![1, 3, 1, 0, 0] : Exponents 5) + ((802 : ℂ) / 841) * y (![1, 4, 0, 0, 0] : Exponents 5) + ((612 : ℂ) / 841) * y (![2, 2, 0, 0, 1] : Exponents 5) + ((-104 : ℂ) / 841) * y (![2, 2, 0, 1, 0] : Exponents 5) + ((-569 : ℂ) / 1682) * y (![2, 2, 1, 0, 0] : Exponents 5) + ((-1213 : ℂ) / 1682) * y (![2, 3, 0, 0, 0] : Exponents 5) + ((532 : ℂ) / 841) * y (![3, 2, 0, 0, 0] : Exponents 5) = 0 := by
    linear_combination ((-8 : ℂ) / 29) * e12 + ((30 : ℂ) / 29) * e13 + ((-10 : ℂ) / 29) * e14 + ((4 : ℂ) / 29) * e16 + ((1 : ℂ) / 29) * e17 + ((155 : ℂ) / 116) * e54 + ((-37 : ℂ) / 58) * e55 + ((14 : ℂ) / 29) * e56 + ((13 : ℂ) / 29) * e58 + ((16 : ℂ) / 29) * e59 + (-1 : ℂ) * e64 + (1 : ℂ) * e73
  have m16 : y (![0, 4, 0, 0, 1] : Exponents 5) = 0 := by
    linear_combination ((73037312141002626557403310 : ℂ) / 5854344346220676059315829) * r0 + ((-9742415516808046358583646 : ℂ) / 1951448115406892019771943) * r1 + ((10002001755286995673259904 : ℂ) / 1951448115406892019771943) * r2 + ((29949136144597492966978664 : ℂ) / 5854344346220676059315829) * r3 + ((-20178216949359435277947396 : ℂ) / 1951448115406892019771943) * r4 + ((5701115007690586171720598 : ℂ) / 1951448115406892019771943) * r5 + ((14188939669306206733890932 : ℂ) / 5854344346220676059315829) * r6 + ((-1050924308095020397375560 : ℂ) / 1951448115406892019771943) * r7 + ((-887658101812235244604144 : ℂ) / 1951448115406892019771943) * r8 + ((-4930778222496089306257532 : ℂ) / 1951448115406892019771943) * r9 + ((324258694588680286183508 : ℂ) / 1951448115406892019771943) * r10 + ((-3355587169415071607069243 : ℂ) / 5854344346220676059315829) * r11 + ((14890852827612925910589938 : ℂ) / 1951448115406892019771943) * r12 + ((2728131008773540979633288 : ℂ) / 1951448115406892019771943) * r13 + ((-846708403882624266175196 : ℂ) / 1951448115406892019771943) * r14 + ((-5508043655922200735459512 : ℂ) / 1951448115406892019771943) * r15 + ((-12151985007150779094825727 : ℂ) / 5854344346220676059315829) * r16 + ((-15031479790549198516933738 : ℂ) / 1951448115406892019771943) * r17 + ((-2069108705402325128636418 : ℂ) / 1951448115406892019771943) * r18 + ((16404491510512100305073242 : ℂ) / 5854344346220676059315829) * r19 + ((12148280726803413306354526 : ℂ) / 1951448115406892019771943) * r20
  have m17 : y (![0, 4, 0, 1, 0] : Exponents 5) = 0 := by
    linear_combination ((15565035942410037904569070 : ℂ) / 1951448115406892019771943) * r0 + ((-8123432936812458305924644 : ℂ) / 1951448115406892019771943) * r1 + ((6855114864997916646466596 : ℂ) / 1951448115406892019771943) * r2 + ((7149619349164143467291582 : ℂ) / 5854344346220676059315829) * r3 + ((-11350543332279816011872326 : ℂ) / 1951448115406892019771943) * r4 + ((4092898024479073216529840 : ℂ) / 1951448115406892019771943) * r5 + ((-78626206733241344808554 : ℂ) / 1951448115406892019771943) * r6 + ((1456920648252508697366870 : ℂ) / 1951448115406892019771943) * r7 + ((150258427265527252316004 : ℂ) / 1951448115406892019771943) * r8 + ((-3669621378100235182937348 : ℂ) / 1951448115406892019771943) * r9 + ((755853772438747577180672 : ℂ) / 1951448115406892019771943) * r10 + ((-829237193592125751056774 : ℂ) / 5854344346220676059315829) * r11 + ((9263018133432447658279250 : ℂ) / 1951448115406892019771943) * r12 + ((-1104458050085209280299292 : ℂ) / 1951448115406892019771943) * r13 + ((1967112751055949845388172 : ℂ) / 1951448115406892019771943) * r14 + ((-2329401500783760817873040 : ℂ) / 1951448115406892019771943) * r15 + ((-1307612503465877446092041 : ℂ) / 5854344346220676059315829) * r16 + ((-4392655515105216011158120 : ℂ) / 1951448115406892019771943) * r17 + ((-2936603064372519424207604 : ℂ) / 1951448115406892019771943) * r18 + ((6513554693152052954475923 : ℂ) / 5854344346220676059315829) * r19 + ((6584065412834511626286758 : ℂ) / 1951448115406892019771943) * r20
  have m18 : y (![0, 4, 1, 0, 0] : Exponents 5) = 0 := by
    linear_combination ((-25389742154429814882064726 : ℂ) / 5854344346220676059315829) * r0 + ((9139992051459651589635584 : ℂ) / 5854344346220676059315829) * r1 + ((-9030033406748954920889144 : ℂ) / 5854344346220676059315829) * r2 + ((-4367113130555262174488285 : ℂ) / 1951448115406892019771943) * r3 + ((16954978002606934678868524 : ℂ) / 5854344346220676059315829) * r4 + ((-4656853454326819050983080 : ℂ) / 5854344346220676059315829) * r5 + ((-4019662434381902541617534 : ℂ) / 5854344346220676059315829) * r6 + ((706986861848464278164374 : ℂ) / 5854344346220676059315829) * r7 + ((2606211667844010885890240 : ℂ) / 5854344346220676059315829) * r8 + ((1377688023552825401674960 : ℂ) / 1951448115406892019771943) * r9 + ((-38161079730507504364092 : ℂ) / 1951448115406892019771943) * r10 + ((154700045895651800015492 : ℂ) / 1951448115406892019771943) * r11 + ((-12857935218382720971458266 : ℂ) / 5854344346220676059315829) * r12 + ((-5330763421805058733583510 : ℂ) / 5854344346220676059315829) * r13 + ((1045057773877942429983744 : ℂ) / 1951448115406892019771943) * r14 + ((1897123427744241004064120 : ℂ) / 1951448115406892019771943) * r15 + ((8911994577030856731848582 : ℂ) / 5854344346220676059315829) * r16 + ((21525182737316863765373828 : ℂ) / 5854344346220676059315829) * r17 + ((4126110595603557855960676 : ℂ) / 5854344346220676059315829) * r18 + ((-7796127997394720628050006 : ℂ) / 5854344346220676059315829) * r19 + ((-5060969122167792510282476 : ℂ) / 1951448115406892019771943) * r20
  have m19 : y (![0, 5, 0, 0, 0] : Exponents 5) = 0 := by
    linear_combination ((-50711314004265915922014443 : ℂ) / 3902896230813784039543886) * r0 + ((33635551646783822558595842 : ℂ) / 5854344346220676059315829) * r1 + ((-32337633626394003192893474 : ℂ) / 5854344346220676059315829) * r2 + ((-110338707280413308561248301 : ℂ) / 23417377384882704237263316) * r3 + ((59070569678079377338641709 : ℂ) / 5854344346220676059315829) * r4 + ((-18037797588587680884414808 : ℂ) / 5854344346220676059315829) * r5 + ((-6436090657196820645177651 : ℂ) / 3902896230813784039543886) * r6 + ((23043016520768330809781 : ℂ) / 11708688692441352118631658) * r7 + ((2085828243258746776216676 : ℂ) / 5854344346220676059315829) * r8 + ((5290974437207611813150616 : ℂ) / 1951448115406892019771943) * r9 + ((-712640724851047436076713 : ℂ) / 1951448115406892019771943) * r10 + ((-442843449417227170458844 : ℂ) / 5854344346220676059315829) * r11 + ((-87200769595336360658886803 : ℂ) / 11708688692441352118631658) * r12 + ((-11643433180913111000839249 : ℂ) / 11708688692441352118631658) * r13 + ((-69068908169576721457572 : ℂ) / 1951448115406892019771943) * r14 + ((5518529619846159219279864 : ℂ) / 1951448115406892019771943) * r15 + ((12196459273812958087964096 : ℂ) / 5854344346220676059315829) * r16 + ((43576129746334357281219434 : ℂ) / 5854344346220676059315829) * r17 + ((9094608721564881945360841 : ℂ) / 5854344346220676059315829) * r18 + ((-21454703907152403644569045 : ℂ) / 11708688692441352118631658) * r19 + ((-13695286262030598570637909 : ℂ) / 1951448115406892019771943) * r20
  have m36 : y (![1, 3, 0, 0, 1] : Exponents 5) = 0 := by
    linear_combination ((30544063571606788405107053 : ℂ) / 5854344346220676059315829) * r0 + ((-14967736728741311239270094 : ℂ) / 5854344346220676059315829) * r1 + ((16649992879990605724723292 : ℂ) / 5854344346220676059315829) * r2 + ((17079767107509449398444043 : ℂ) / 11708688692441352118631658) * r3 + ((-22861404359441971816682482 : ℂ) / 5854344346220676059315829) * r4 + ((2367922653519494011256242 : ℂ) / 5854344346220676059315829) * r5 + ((5988226335506830172491651 : ℂ) / 5854344346220676059315829) * r6 + ((-2300192089503744685095835 : ℂ) / 5854344346220676059315829) * r7 + ((-900051729410915488469000 : ℂ) / 5854344346220676059315829) * r8 + ((-1959179936786176154394652 : ℂ) / 1951448115406892019771943) * r9 + ((721289589937491063246498 : ℂ) / 1951448115406892019771943) * r10 + ((667596352823488461725609 : ℂ) / 5854344346220676059315829) * r11 + ((15847496872206220875358315 : ℂ) / 5854344346220676059315829) * r12 + ((6411236223915086041358783 : ℂ) / 5854344346220676059315829) * r13 + ((555368984130020200918324 : ℂ) / 1951448115406892019771943) * r14 + ((-3603303764380206220197320 : ℂ) / 1951448115406892019771943) * r15 + ((-1485091674907477185466967 : ℂ) / 1951448115406892019771943) * r16 + ((-5181879664971778367917142 : ℂ) / 5854344346220676059315829) * r17 + ((-4645844053169907634341220 : ℂ) / 5854344346220676059315829) * r18 + ((1339699295651122943193577 : ℂ) / 1951448115406892019771943) * r19 + ((2518525117307500983916374 : ℂ) / 1951448115406892019771943) * r20
  have m37 : y (![1, 3, 0, 1, 0] : Exponents 5) = 0 := by
    linear_combination ((-58108006191977960283539752 : ℂ) / 5854344346220676059315829) * r0 + ((9538022950572732180925236 : ℂ) / 1951448115406892019771943) * r1 + ((-8401692340325452906474436 : ℂ) / 1951448115406892019771943) * r2 + ((-2533171441874901886960322 : ℂ) / 5854344346220676059315829) * r3 + ((12995942593115599769035956 : ℂ) / 1951448115406892019771943) * r4 + ((-3776571813742881751322036 : ℂ) / 1951448115406892019771943) * r5 + ((-2457172388051932051911848 : ℂ) / 5854344346220676059315829) * r6 + ((-1164945019412278694914612 : ℂ) / 1951448115406892019771943) * r7 + ((77581976931948593928456 : ℂ) / 1951448115406892019771943) * r8 + ((4375916237257631570559068 : ℂ) / 1951448115406892019771943) * r9 + ((-789622030443871616745520 : ℂ) / 1951448115406892019771943) * r10 + ((4477694100738558748676 : ℂ) / 5854344346220676059315829) * r11 + ((-11057965884271325486475816 : ℂ) / 1951448115406892019771943) * r12 + ((-327227293136445743300706 : ℂ) / 1951448115406892019771943) * r13 + ((-1966650889662045859968004 : ℂ) / 1951448115406892019771943) * r14 + ((3473179144034310230729720 : ℂ) / 1951448115406892019771943) * r15 + ((4417699819444150244903037 : ℂ) / 1951448115406892019771943) * r16 + ((5138176371447088090071654 : ℂ) / 1951448115406892019771943) * r17 + ((4606661613697584023059140 : ℂ) / 1951448115406892019771943) * r18 + ((-3985201342453248300807747 : ℂ) / 1951448115406892019771943) * r19 + ((-7491852620268759975460914 : ℂ) / 1951448115406892019771943) * r20
  have m38 : y (![1, 3, 1, 0, 0] : Exponents 5) = 0 := by
    linear_combination ((-22388640457957524692045956 : ℂ) / 1951448115406892019771943) * r0 + ((10836866264821046772836968 : ℂ) / 1951448115406892019771943) * r1 + ((-9964149276950245996712288 : ℂ) / 1951448115406892019771943) * r2 + ((-14667614292905321679442336 : ℂ) / 5854344346220676059315829) * r3 + ((15593719188650062206053652 : ℂ) / 1951448115406892019771943) * r4 + ((-3936419324281534250457888 : ℂ) / 1951448115406892019771943) * r5 + ((-1409655921878946502667244 : ℂ) / 1951448115406892019771943) * r6 + ((-820771288989104814518628 : ℂ) / 1951448115406892019771943) * r7 + ((589984522756411624943912 : ℂ) / 1951448115406892019771943) * r8 + ((4667904939893166081771520 : ℂ) / 1951448115406892019771943) * r9 + ((-1031691680523008037921616 : ℂ) / 1951448115406892019771943) * r10 + ((2783815884740151564055744 : ℂ) / 5854344346220676059315829) * r11 + ((-12823945267706604513050132 : ℂ) / 1951448115406892019771943) * r12 + ((-1339183949496034737839268 : ℂ) / 1951448115406892019771943) * r13 + ((-1358564932219652381275776 : ℂ) / 1951448115406892019771943) * r14 + ((4711922427031576176414512 : ℂ) / 1951448115406892019771943) * r15 + ((5229072505574435966046396 : ℂ) / 1951448115406892019771943) * r16 + ((6081874706486235922631432 : ℂ) / 1951448115406892019771943) * r17 + ((5452739790206502575635120 : ℂ) / 1951448115406892019771943) * r18 + ((-4717139602215578742827076 : ℂ) / 1951448115406892019771943) * r19 + ((-8867836691853896254303512 : ℂ) / 1951448115406892019771943) * r20
  have m39 : y (![1, 4, 0, 0, 0] : Exponents 5) = 0 := by
    linear_combination ((-309457981146151097621754 : ℂ) / 1951448115406892019771943) * r0 + ((-459980074611873758907716 : ℂ) / 1951448115406892019771943) * r1 + ((-738068530453027678479600 : ℂ) / 1951448115406892019771943) * r2 + ((-5292994611867922960530353 : ℂ) / 5854344346220676059315829) * r3 + ((2310321308344017717437028 : ℂ) / 1951448115406892019771943) * r4 + ((525955720142381852804916 : ℂ) / 1951448115406892019771943) * r5 + ((-2172687749677127765762174 : ℂ) / 1951448115406892019771943) * r6 + ((1586213381726612432312854 : ℂ) / 1951448115406892019771943) * r7 + ((176184950987759156636784 : ℂ) / 1951448115406892019771943) * r8 + ((-164562119487916251666592 : ℂ) / 1951448115406892019771943) * r9 + ((13562838128630912351812 : ℂ) / 1951448115406892019771943) * r10 + ((4869116638268382750114314 : ℂ) / 5854344346220676059315829) * r11 + ((-1184925412891220449439698 : ℂ) / 1951448115406892019771943) * r12 + ((-1740779135102791778951034 : ℂ) / 1951448115406892019771943) * r13 + ((689525765621684474763336 : ℂ) / 1951448115406892019771943) * r14 + ((1120321724501070458361664 : ℂ) / 1951448115406892019771943) * r15 + ((-483018457272058462436892 : ℂ) / 1951448115406892019771943) * r16 + ((-561793269249423189845064 : ℂ) / 1951448115406892019771943) * r17 + ((-503678990598004963272240 : ℂ) / 1951448115406892019771943) * r18 + ((435730330946864772801252 : ℂ) / 1951448115406892019771943) * r19 + ((819137388833984331307224 : ℂ) / 1951448115406892019771943) * r20
  have m56 : y (![2, 2, 0, 0, 1] : Exponents 5) = 0 := by
    linear_combination ((-35692851531575520609303611 : ℂ) / 5854344346220676059315829) * r0 + ((19811952272713382946654706 : ℂ) / 5854344346220676059315829) * r1 + ((-14607141980357380337450764 : ℂ) / 5854344346220676059315829) * r2 + ((-4164571658457234924739625 : ℂ) / 11708688692441352118631658) * r3 + ((20407948769169188475555434 : ℂ) / 5854344346220676059315829) * r4 + ((-6008826400133614836722582 : ℂ) / 5854344346220676059315829) * r5 + ((4099819936513017749612147 : ℂ) / 5854344346220676059315829) * r6 + ((-6349013942775019363379347 : ℂ) / 5854344346220676059315829) * r7 + ((-941572530652347248459912 : ℂ) / 5854344346220676059315829) * r8 + ((3013106141835469537252860 : ℂ) / 1951448115406892019771943) * r9 + ((-576960700680214656327230 : ℂ) / 1951448115406892019771943) * r10 + ((-458558811239356949883809 : ℂ) / 5854344346220676059315829) * r11 + ((-22294827563733606639809327 : ℂ) / 5854344346220676059315829) * r12 + ((6413915232221866415387783 : ℂ) / 5854344346220676059315829) * r13 + ((-1836014587646382797880460 : ℂ) / 1951448115406892019771943) * r14 + ((1690032020189272799520792 : ℂ) / 1951448115406892019771943) * r15 + ((2411884551492641036966749 : ℂ) / 1951448115406892019771943) * r16 + ((8415706399012666683007474 : ℂ) / 5854344346220676059315829) * r17 + ((7545150033369188976475340 : ℂ) / 5854344346220676059315829) * r18 + ((-2175757961223385763736419 : ℂ) / 1951448115406892019771943) * r19 + ((-4090247037011095178984178 : ℂ) / 1951448115406892019771943) * r20
  have m57 : y (![2, 2, 0, 1, 0] : Exponents 5) = 0 := by
    linear_combination ((55694066767189255673861132 : ℂ) / 5854344346220676059315829) * r0 + ((-8982525468755864209276078 : ℂ) / 1951448115406892019771943) * r1 + ((7474332501638935930918164 : ℂ) / 1951448115406892019771943) * r2 + ((9186882432979637519315854 : ℂ) / 5854344346220676059315829) * r3 + ((-11897947388089219744109994 : ℂ) / 1951448115406892019771943) * r4 + ((4525269953524432809517962 : ℂ) / 1951448115406892019771943) * r5 + ((-388668355424645584942058 : ℂ) / 5854344346220676059315829) * r6 + ((1650726297811570283089254 : ℂ) / 1951448115406892019771943) * r7 + ((-690206578784468154977708 : ℂ) / 1951448115406892019771943) * r8 + ((-3843321746920107005572904 : ℂ) / 1951448115406892019771943) * r9 + ((731654704640287924953100 : ℂ) / 1951448115406892019771943) * r10 + ((-2407986009655031468517859 : ℂ) / 5854344346220676059315829) * r11 + ((9813515190779456278297676 : ℂ) / 1951448115406892019771943) * r12 + ((-207125578531515343216208 : ℂ) / 1951448115406892019771943) * r13 + ((1718169343271072522998800 : ℂ) / 1951448115406892019771943) * r14 + ((-2384569922631398986151852 : ℂ) / 1951448115406892019771943) * r15 + ((-3568288458950552044177323 : ℂ) / 1951448115406892019771943) * r16 + ((-4150235687266315150651466 : ℂ) / 1951448115406892019771943) * r17 + ((-3720917704298859894100060 : ℂ) / 1951448115406892019771943) * r18 + ((3218948443323481472491413 : ℂ) / 1951448115406892019771943) * r19 + ((6051359832870472349655006 : ℂ) / 1951448115406892019771943) * r20
  have m58 : y (![2, 2, 1, 0, 0] : Exponents 5) = 0 := by
    linear_combination ((23683344218423720371179284 : ℂ) / 5854344346220676059315829) * r0 + ((-4143518645056541005225060 : ℂ) / 1951448115406892019771943) * r1 + ((3390510499322008739002512 : ℂ) / 1951448115406892019771943) * r2 + ((-65909113404300794513858 : ℂ) / 1951448115406892019771943) * r3 + ((-6071482340037486912987584 : ℂ) / 1951448115406892019771943) * r4 + ((2652123787472724832235892 : ℂ) / 1951448115406892019771943) * r5 + ((-44528398092573929144696 : ℂ) / 5854344346220676059315829) * r6 + ((844278577408079410910768 : ℂ) / 1951448115406892019771943) * r7 + ((382780503260509679353336 : ℂ) / 1951448115406892019771943) * r8 + ((-2086343905816897882474616 : ℂ) / 1951448115406892019771943) * r9 + ((295120462722328633329456 : ℂ) / 1951448115406892019771943) * r10 + ((32396290506379661760982 : ℂ) / 1951448115406892019771943) * r11 + ((4852073765166262642512244 : ℂ) / 1951448115406892019771943) * r12 + ((-1616634693900530316878040 : ℂ) / 1951448115406892019771943) * r13 + ((1708717403355263994947960 : ℂ) / 1951448115406892019771943) * r14 + ((-730191078101060139556888 : ℂ) / 1951448115406892019771943) * r15 + ((-1250426408815358400795624 : ℂ) / 1951448115406892019771943) * r16 + ((-1454356721959645329519408 : ℂ) / 1951448115406892019771943) * r17 + ((-1303911893897809684469280 : ℂ) / 1951448115406892019771943) * r18 + ((1128008060012770079531544 : ℂ) / 1951448115406892019771943) * r19 + ((2120562906086116298006928 : ℂ) / 1951448115406892019771943) * r20
  have m59 : y (![2, 3, 0, 0, 0] : Exponents 5) = 0 := by
    linear_combination ((5743591380333890555074 : ℂ) / 5854344346220676059315829) * r0 + ((477019539917355945589832 : ℂ) / 1951448115406892019771943) * r1 + ((-662788748362442208651928 : ℂ) / 1951448115406892019771943) * r2 + ((-89781065177245137178633 : ℂ) / 1951448115406892019771943) * r3 + ((-368924492592114694447656 : ℂ) / 1951448115406892019771943) * r4 + ((560737863210800773513280 : ℂ) / 1951448115406892019771943) * r5 + ((829395941830667895190562 : ℂ) / 5854344346220676059315829) * r6 + ((75897197702758819007154 : ℂ) / 1951448115406892019771943) * r7 + ((276328919238185911605600 : ℂ) / 1951448115406892019771943) * r8 + ((-263637979682678510530288 : ℂ) / 1951448115406892019771943) * r9 + ((-373514386823968164955884 : ℂ) / 1951448115406892019771943) * r10 + ((126319197352649848066928 : ℂ) / 1951448115406892019771943) * r11 + ((688058195326454256346186 : ℂ) / 1951448115406892019771943) * r12 + ((-1458819342911552395789538 : ℂ) / 1951448115406892019771943) * r13 + ((95668071502598941145128 : ℂ) / 1951448115406892019771943) * r14 + ((522090048623289742849240 : ℂ) / 1951448115406892019771943) * r15 + ((-249549309951168537171372 : ℂ) / 1951448115406892019771943) * r16 + ((-290247961678698695357224 : ℂ) / 1951448115406892019771943) * r17 + ((-260223481418303739497840 : ℂ) / 1951448115406892019771943) * r18 + ((225118112518294748514132 : ℂ) / 1951448115406892019771943) * r19 + ((423203641726648730129784 : ℂ) / 1951448115406892019771943) * r20
  have m66 : y (![3, 1, 0, 0, 1] : Exponents 5) = 0 := by
    linear_combination ((51727815817423770983783671 : ℂ) / 5854344346220676059315829) * r0 + ((-28706445799872853946918446 : ℂ) / 5854344346220676059315829) * r1 + ((28577707675236409840542100 : ℂ) / 5854344346220676059315829) * r2 + ((6524722923993062179862989 : ℂ) / 3902896230813784039543886) * r3 + ((-36973689200004411722650478 : ℂ) / 5854344346220676059315829) * r4 + ((9358956713233048546530638 : ℂ) / 5854344346220676059315829) * r5 + ((3533565488674721293500941 : ℂ) / 5854344346220676059315829) * r6 + ((479050055643883747549747 : ℂ) / 5854344346220676059315829) * r7 + ((-939448769037227331671332 : ℂ) / 5854344346220676059315829) * r8 + ((-3485825915874888655906060 : ℂ) / 1951448115406892019771943) * r9 + ((1571174990954939923490386 : ℂ) / 1951448115406892019771943) * r10 + ((-537683658289605926291555 : ℂ) / 1951448115406892019771943) * r11 + ((32921913554272141222611737 : ℂ) / 5854344346220676059315829) * r12 + ((3976777272429954644591659 : ℂ) / 5854344346220676059315829) * r13 + ((1548961044831628609068724 : ℂ) / 1951448115406892019771943) * r14 + ((-3417897733648501064253632 : ℂ) / 1951448115406892019771943) * r15 + ((-3883090759285607974125721 : ℂ) / 1951448115406892019771943) * r16 + ((-13549135977774246781556746 : ℂ) / 5854344346220676059315829) * r17 + ((-12147555882750463307184860 : ℂ) / 5854344346220676059315829) * r18 + ((3502931194795374665146151 : ℂ) / 1951448115406892019771943) * r19 + ((6585224181971622973521162 : ℂ) / 1951448115406892019771943) * r20
  have m67 : y (![3, 1, 0, 1, 0] : Exponents 5) = 0 := by
    linear_combination ((4786966762297763556506121 : ℂ) / 1951448115406892019771943) * r0 + ((-8758842080381545533620654 : ℂ) / 5854344346220676059315829) * r1 + ((8804268623997629173370000 : ℂ) / 5854344346220676059315829) * r2 + ((24861609790235203815302543 : ℂ) / 11708688692441352118631658) * r3 + ((-835471968074299216405030 : ℂ) / 5854344346220676059315829) * r4 + ((4849144301598203816380492 : ℂ) / 5854344346220676059315829) * r5 + ((-463157496903780530971025 : ℂ) / 1951448115406892019771943) * r6 + ((535272292116993443680991 : ℂ) / 5854344346220676059315829) * r7 + ((-3066584726825567635386884 : ℂ) / 5854344346220676059315829) * r8 + ((-292386851460422340347504 : ℂ) / 1951448115406892019771943) * r9 + ((822044505426786763896530 : ℂ) / 1951448115406892019771943) * r10 + ((-5656187667323721321941947 : ℂ) / 5854344346220676059315829) * r11 + ((2305648338941107492782283 : ℂ) / 5854344346220676059315829) * r12 + ((1971219813041210892572999 : ℂ) / 5854344346220676059315829) * r13 + ((-441440426155315156643080 : ℂ) / 1951448115406892019771943) * r14 + ((-1382784092351609298176144 : ℂ) / 1951448115406892019771943) * r15 + ((-1951173860731284604325036 : ℂ) / 1951448115406892019771943) * r16 + ((-6808164319133922109058936 : ℂ) / 5854344346220676059315829) * r17 + ((-6103898924720427143367760 : ℂ) / 5854344346220676059315829) * r18 + ((1760151437841329492856916 : ℂ) / 1951448115406892019771943) * r19 + ((3308940760705389219785592 : ℂ) / 1951448115406892019771943) * r20
  have m68 : y (![3, 1, 1, 0, 0] : Exponents 5) = 0 := by
    linear_combination ((-52957411454714986710708230 : ℂ) / 5854344346220676059315829) * r0 + ((8475401393452408242600404 : ℂ) / 1951448115406892019771943) * r1 + ((-7221259893661128847039952 : ℂ) / 1951448115406892019771943) * r2 + ((-11987352023463184923371657 : ℂ) / 5854344346220676059315829) * r3 + ((12285436887385889482094928 : ℂ) / 1951448115406892019771943) * r4 + ((-3689854416626508807594796 : ℂ) / 1951448115406892019771943) * r5 + ((-1685952601943683538975482 : ℂ) / 5854344346220676059315829) * r6 + ((-1276302265387553838676474 : ℂ) / 1951448115406892019771943) * r7 + ((109780699093088686421608 : ℂ) / 1951448115406892019771943) * r8 + ((4012902980215954972996752 : ℂ) / 1951448115406892019771943) * r9 + ((-561739516698542809348308 : ℂ) / 1951448115406892019771943) * r10 + ((2379431349455365814070044 : ℂ) / 5854344346220676059315829) * r11 + ((-10904806892547805066750678 : ℂ) / 1951448115406892019771943) * r12 + ((-870611746908269287422726 : ℂ) / 1951448115406892019771943) * r13 + ((-1176672181851039481314320 : ℂ) / 1951448115406892019771943) * r14 + ((3002696318992822038365192 : ℂ) / 1951448115406892019771943) * r15 + ((4166146827648550132971450 : ℂ) / 1951448115406892019771943) * r16 + ((4845597950223890234285900 : ℂ) / 1951448115406892019771943) * r17 + ((4344348745354849756069000 : ℂ) / 1951448115406892019771943) * r18 + ((-3758275711112345405674950 : ℂ) / 1951448115406892019771943) * r19 + ((-7065250990971675007356900 : ℂ) / 1951448115406892019771943) * r20
  have m69 : y (![3, 2, 0, 0, 0] : Exponents 5) = 0 := by
    linear_combination ((-1098541214142389926463188 : ℂ) / 5854344346220676059315829) * r0 + ((373476190757816585478908 : ℂ) / 1951448115406892019771943) * r1 + ((-461633355796997456099552 : ℂ) / 1951448115406892019771943) * r2 + ((-6158697632766506064289696 : ℂ) / 5854344346220676059315829) * r3 + ((2411032075269270459698672 : ℂ) / 1951448115406892019771943) * r4 + ((-1726237832951556657227956 : ℂ) / 1951448115406892019771943) * r5 + ((51294093832693690334752 : ℂ) / 5854344346220676059315829) * r6 + ((54940831017545699110872 : ℂ) / 1951448115406892019771943) * r7 + ((71967041412418865050608 : ℂ) / 1951448115406892019771943) * r8 + ((-97803394844800338120 : ℂ) / 1951448115406892019771943) * r9 + ((-163171056094695605945928 : ℂ) / 1951448115406892019771943) * r10 + ((2292292180968790876363006 : ℂ) / 5854344346220676059315829) * r11 + ((-600993769884413005254756 : ℂ) / 1951448115406892019771943) * r12 + ((-1171064614336378592092040 : ℂ) / 1951448115406892019771943) * r13 + ((770494788733370151835952 : ℂ) / 1951448115406892019771943) * r14 + ((-230474303404896562150016 : ℂ) / 1951448115406892019771943) * r15 + ((674860813441845803918964 : ℂ) / 1951448115406892019771943) * r16 + ((784922929887697245761688 : ℂ) / 1951448115406892019771943) * r17 + ((703727172721854191224080 : ℂ) / 1951448115406892019771943) * r18 + ((-608791074454653965907084 : ℂ) / 1951448115406892019771943) * r19 + ((-1144477433991238630782408 : ℂ) / 1951448115406892019771943) * r20
  have m70 : y (![4, 0, 0, 0, 1] : Exponents 5) = 0 := by
    linear_combination ((-83228504773235309249537305 : ℂ) / 5854344346220676059315829) * r0 + ((42626965821948091772814130 : ℂ) / 5854344346220676059315829) * r1 + ((-31876080034536116678516572 : ℂ) / 5854344346220676059315829) * r2 + ((-18375240886196525673604249 : ℂ) / 11708688692441352118631658) * r3 + ((38928676203784588830547322 : ℂ) / 5854344346220676059315829) * r4 + ((-13423216019969130189998072 : ℂ) / 5854344346220676059315829) * r5 + ((-115215978484602832570043 : ℂ) / 5854344346220676059315829) * r6 + ((-2613914555141428042999813 : ℂ) / 5854344346220676059315829) * r7 + ((-4432147387586418644425586 : ℂ) / 5854344346220676059315829) * r8 + ((6265304176540266042535680 : ℂ) / 1951448115406892019771943) * r9 + ((495761708469060028932638 : ℂ) / 1951448115406892019771943) * r10 + ((2786330418603455806825580 : ℂ) / 5854344346220676059315829) * r11 + ((-42618081092202794616167579 : ℂ) / 5854344346220676059315829) * r12 + ((8564591806254591049633949 : ℂ) / 5854344346220676059315829) * r13 + ((-4143461636157867106322368 : ℂ) / 1951448115406892019771943) * r14 + ((5070841068796702274145132 : ℂ) / 1951448115406892019771943) * r15 + ((5383858611980922703690081 : ℂ) / 1951448115406892019771943) * r16 + ((18785713994555409908310106 : ℂ) / 5854344346220676059315829) * r17 + ((16842440058212213014102460 : ℂ) / 5854344346220676059315829) * r18 + ((-4856771950327872368649311 : ℂ) / 1951448115406892019771943) * r19 + ((-9130334087389599690485082 : ℂ) / 1951448115406892019771943) * r20
  have m71 : y (![4, 0, 0, 1, 0] : Exponents 5) = 0 := by
    linear_combination ((45698885532175796111619149 : ℂ) / 5854344346220676059315829) * r0 + ((-5150897883524448395692340 : ℂ) / 1951448115406892019771943) * r1 + ((8082027387253889187292770 : ℂ) / 1951448115406892019771943) * r2 + ((38437832960052158195183729 : ℂ) / 11708688692441352118631658) * r3 + ((-12548202597290456064544684 : ℂ) / 1951448115406892019771943) * r4 + ((4365250464793376233026114 : ℂ) / 1951448115406892019771943) * r5 + ((-3505505266247017746828611 : ℂ) / 5854344346220676059315829) * r6 + ((447744294703015962394023 : ℂ) / 1951448115406892019771943) * r7 + ((-3322881794826956708234808 : ℂ) / 1951448115406892019771943) * r8 + ((-2538544351668383492081328 : ℂ) / 1951448115406892019771943) * r9 + ((1295062278214305888024870 : ℂ) / 1951448115406892019771943) * r10 + ((-4420585881424972719023863 : ℂ) / 5854344346220676059315829) * r11 + ((9682708242507828769735557 : ℂ) / 1951448115406892019771943) * r12 + ((2807871995826257868622557 : ℂ) / 1951448115406892019771943) * r13 + ((-853261678934987450228160 : ℂ) / 1951448115406892019771943) * r14 + ((-1988450157410394535015024 : ℂ) / 1951448115406892019771943) * r15 + ((-4414532317516268659414206 : ℂ) / 1951448115406892019771943) * r16 + ((-5134492286011785231712452 : ℂ) / 1951448115406892019771943) * r17 + ((-4603358625685980926383320 : ℂ) / 1951448115406892019771943) * r18 + ((3982343943025687097397186 : ℂ) / 1951448115406892019771943) * r19 + ((7486480943018608594528332 : ℂ) / 1951448115406892019771943) * r20
  have m72 : y (![4, 0, 1, 0, 0] : Exponents 5) = 0 := by
    linear_combination ((25748995989653544884062672 : ℂ) / 5854344346220676059315829) * r0 + ((-14769937337522017996362332 : ℂ) / 5854344346220676059315829) * r1 + ((14035985110164595823791688 : ℂ) / 5854344346220676059315829) * r2 + ((6059638079018756485790933 : ℂ) / 5854344346220676059315829) * r3 + ((-25863285493890652573748596 : ℂ) / 5854344346220676059315829) * r4 + ((10488524965343619214159276 : ℂ) / 5854344346220676059315829) * r5 + ((2110962477085588617932708 : ℂ) / 5854344346220676059315829) * r6 + ((764997135579140351311538 : ℂ) / 5854344346220676059315829) * r7 + ((-4767186856325842175103596 : ℂ) / 5854344346220676059315829) * r8 + ((-1850050809011132359754720 : ℂ) / 1951448115406892019771943) * r9 + ((679117887254778455490476 : ℂ) / 1951448115406892019771943) * r10 + ((-1630958055935401379913704 : ℂ) / 5854344346220676059315829) * r11 + ((18766023125381062748927542 : ℂ) / 5854344346220676059315829) * r12 + ((644716536541440566444066 : ℂ) / 5854344346220676059315829) * r13 + ((942692152254229447999952 : ℂ) / 1951448115406892019771943) * r14 + ((-1161291269806780161665248 : ℂ) / 1951448115406892019771943) * r15 + ((-2152829212059042469049552 : ℂ) / 1951448115406892019771943) * r16 + ((-7511793449937008681944352 : ℂ) / 5854344346220676059315829) * r17 + ((-6734741673747566939312320 : ℂ) / 5854344346220676059315829) * r18 + ((1942064471698251529041712 : ℂ) / 1951448115406892019771943) * r19 + ((3650922387792530357523744 : ℂ) / 1951448115406892019771943) * r20
  have m73 : y (![4, 1, 0, 0, 0] : Exponents 5) = 0 := by
    linear_combination ((-2573093859853108614698 : ℂ) / 10510492542586492027497) * r0 + ((8073222076788547075732 : ℂ) / 10510492542586492027497) * r1 + ((-7195836621743890556896 : ℂ) / 10510492542586492027497) * r2 + ((1913257375604295563975 : ℂ) / 10510492542586492027497) * r3 + ((3922694205284424846752 : ℂ) / 10510492542586492027497) * r4 + ((2542348413203632568392 : ℂ) / 10510492542586492027497) * r5 + ((3886556882663654263226 : ℂ) / 10510492542586492027497) * r6 + ((-2354902880075309211298 : ℂ) / 10510492542586492027497) * r7 + ((-3418160926892068064624 : ℂ) / 10510492542586492027497) * r8 + ((799716424432980273760 : ℂ) / 3503497514195497342499) * r9 + ((-944796754645523345620 : ℂ) / 3503497514195497342499) * r10 + ((-2538739680452271576038 : ℂ) / 10510492542586492027497) * r11 + ((-2677508268678906280034 : ℂ) / 10510492542586492027497) * r12 + ((-2404741726351216468558 : ℂ) / 10510492542586492027497) * r13 + ((741981879361710234824 : ℂ) / 3503497514195497342499) * r14 + ((-658259409154995664384 : ℂ) / 3503497514195497342499) * r15 + ((-266723310395716385162 : ℂ) / 3503497514195497342499) * r16 + ((-930668538290490750212 : ℂ) / 10510492542586492027497) * r17 + ((-834396237202616504920 : ℂ) / 10510492542586492027497) * r18 + ((240610756297680453622 : ℂ) / 3503497514195497342499) * r19 + ((452328545067675580164 : ℂ) / 3503497514195497342499) * r20
  have m74 : y (![5, 0, 0, 0, 0] : Exponents 5) = 0 := by
    linear_combination ((27033657379051363046777304 : ℂ) / 1951448115406892019771943) * r0 + ((-42667694475645705752677180 : ℂ) / 5854344346220676059315829) * r1 + ((39183125107060990769242084 : ℂ) / 5854344346220676059315829) * r2 + ((6037639457289635810752665 : ℂ) / 1951448115406892019771943) * r3 + ((-43858327245200024846692964 : ℂ) / 5854344346220676059315829) * r4 + ((13215640308825632590022432 : ℂ) / 5854344346220676059315829) * r5 + ((711748575457256410518270 : ℂ) / 1951448115406892019771943) * r6 + ((5113307184324611952982702 : ℂ) / 5854344346220676059315829) * r7 + ((-5187599879876473718923060 : ℂ) / 5854344346220676059315829) * r8 + ((-4224126342322182790338384 : ℂ) / 1951448115406892019771943) * r9 + ((631185446678144751071444 : ℂ) / 1951448115406892019771943) * r10 + ((-1652293183130766430565010 : ℂ) / 1951448115406892019771943) * r11 + ((45374168918665288971837338 : ℂ) / 5854344346220676059315829) * r12 + ((937767537279431946498682 : ℂ) / 5854344346220676059315829) * r13 + ((2563031740099040724219016 : ℂ) / 1951448115406892019771943) * r14 + ((-5755375432863425663891848 : ℂ) / 1951448115406892019771943) * r15 + ((-6428645211170657929462204 : ℂ) / 1951448115406892019771943) * r16 + ((-22431252195362847816129304 : ℂ) / 5854344346220676059315829) * r17 + ((-20110868324756530838170640 : ℂ) / 5854344346220676059315829) * r18 + ((5799272601762352460019524 : ℂ) / 1951448115406892019771943) * r19 + ((10902158235854755606865688 : ℂ) / 1951448115406892019771943) * r20
  have m10 : y (![0, 3, 0, 0, 2] : Exponents 5) = 0 := by
    linear_combination e59 + ((-24 : ℂ) / 29) * m16 + ((24 : ℂ) / 29) * m17 + ((-15 : ℂ) / 29) * m18 + ((21 : ℂ) / 29) * m19 + ((-16 : ℂ) / 29) * m36 + ((-6 : ℂ) / 29) * m37 + ((48 : ℂ) / 29) * m38 + ((-30 : ℂ) / 29) * m39 + ((-5 : ℂ) / 29) * m59
  have m11 : y (![0, 3, 0, 1, 1] : Exponents 5) = 0 := by
    linear_combination e58 + ((-4 : ℂ) / 29) * m16 + ((37 : ℂ) / 58) * m17 + ((-155 : ℂ) / 116) * m18 + ((47 : ℂ) / 29) * m19 + ((7 : ℂ) / 29) * m36 + ((-30 : ℂ) / 29) * m37 + ((8 : ℂ) / 29) * m38 + ((-5 : ℂ) / 29) * m39 + ((-21 : ℂ) / 58) * m59
  have m12 : y (![0, 3, 0, 2, 0] : Exponents 5) = 0 := by
    linear_combination e57 + ((-8 : ℂ) / 29) * m16 + ((37 : ℂ) / 29) * m17 + ((-97 : ℂ) / 58) * m18 + ((36 : ℂ) / 29) * m19 + ((14 : ℂ) / 29) * m36 + ((-2 : ℂ) / 29) * m37 + ((16 : ℂ) / 29) * m38 + ((-10 : ℂ) / 29) * m39 + ((-21 : ℂ) / 29) * m59
  have m13 : y (![0, 3, 1, 0, 1] : Exponents 5) = 0 := by
    linear_combination e56 + ((14 : ℂ) / 29) * m16 + ((15 : ℂ) / 29) * m17 + ((-42 : ℂ) / 29) * m18 + ((77 : ℂ) / 58) * m19 + ((19 : ℂ) / 29) * m36 + ((-11 : ℂ) / 29) * m37 + ((1 : ℂ) / 29) * m38 + ((3 : ℂ) / 29) * m39 + ((1 : ℂ) / 58) * m59
  have m14 : y (![0, 3, 1, 1, 0] : Exponents 5) = 0 := by
    linear_combination e55 + ((16 : ℂ) / 29) * m16 + ((13 : ℂ) / 29) * m17 + ((10 : ℂ) / 29) * m18 + ((1 : ℂ) / 58) * m19 + ((1 : ℂ) / 29) * m36 + ((4 : ℂ) / 29) * m37 + ((-3 : ℂ) / 29) * m38 + ((20 : ℂ) / 29) * m39 + ((-16 : ℂ) / 29) * m59
  have m15 : y (![0, 3, 2, 0, 0] : Exponents 5) = 0 := by
    linear_combination e54 + (1 : ℂ) * m18 + (-1 : ℂ) * m19
  have m30 : y (![1, 2, 0, 0, 2] : Exponents 5) = 0 := by
    linear_combination e17 + ((-24 : ℂ) / 29) * m36 + ((24 : ℂ) / 29) * m37 + ((-15 : ℂ) / 29) * m38 + ((21 : ℂ) / 29) * m39 + ((-16 : ℂ) / 29) * m56 + ((-6 : ℂ) / 29) * m57 + ((48 : ℂ) / 29) * m58 + ((-30 : ℂ) / 29) * m59 + ((-5 : ℂ) / 29) * m69
  have m31 : y (![1, 2, 0, 1, 1] : Exponents 5) = 0 := by
    linear_combination e16 + ((-4 : ℂ) / 29) * m36 + ((37 : ℂ) / 58) * m37 + ((-155 : ℂ) / 116) * m38 + ((47 : ℂ) / 29) * m39 + ((7 : ℂ) / 29) * m56 + ((-30 : ℂ) / 29) * m57 + ((8 : ℂ) / 29) * m58 + ((-5 : ℂ) / 29) * m59 + ((-21 : ℂ) / 58) * m69
  have m32 : y (![1, 2, 0, 2, 0] : Exponents 5) = 0 := by
    linear_combination e15 + ((-8 : ℂ) / 29) * m36 + ((37 : ℂ) / 29) * m37 + ((-97 : ℂ) / 58) * m38 + ((36 : ℂ) / 29) * m39 + ((14 : ℂ) / 29) * m56 + ((-2 : ℂ) / 29) * m57 + ((16 : ℂ) / 29) * m58 + ((-10 : ℂ) / 29) * m59 + ((-21 : ℂ) / 29) * m69
  have m33 : y (![1, 2, 1, 0, 1] : Exponents 5) = 0 := by
    linear_combination e14 + ((14 : ℂ) / 29) * m36 + ((15 : ℂ) / 29) * m37 + ((-42 : ℂ) / 29) * m38 + ((77 : ℂ) / 58) * m39 + ((19 : ℂ) / 29) * m56 + ((-11 : ℂ) / 29) * m57 + ((1 : ℂ) / 29) * m58 + ((3 : ℂ) / 29) * m59 + ((1 : ℂ) / 58) * m69
  have m34 : y (![1, 2, 1, 1, 0] : Exponents 5) = 0 := by
    linear_combination e13 + ((16 : ℂ) / 29) * m36 + ((13 : ℂ) / 29) * m37 + ((10 : ℂ) / 29) * m38 + ((1 : ℂ) / 58) * m39 + ((1 : ℂ) / 29) * m56 + ((4 : ℂ) / 29) * m57 + ((-3 : ℂ) / 29) * m58 + ((20 : ℂ) / 29) * m59 + ((-16 : ℂ) / 29) * m69
  have m35 : y (![1, 2, 2, 0, 0] : Exponents 5) = 0 := by
    linear_combination e12 + (1 : ℂ) * m38 + (-1 : ℂ) * m39
  have m50 : y (![2, 1, 0, 0, 2] : Exponents 5) = 0 := by
    linear_combination e11 + ((-24 : ℂ) / 29) * m56 + ((24 : ℂ) / 29) * m57 + ((-15 : ℂ) / 29) * m58 + ((21 : ℂ) / 29) * m59 + ((-16 : ℂ) / 29) * m66 + ((-6 : ℂ) / 29) * m67 + ((48 : ℂ) / 29) * m68 + ((-30 : ℂ) / 29) * m69 + ((-5 : ℂ) / 29) * m73
  have m51 : y (![2, 1, 0, 1, 1] : Exponents 5) = 0 := by
    linear_combination e10 + ((-4 : ℂ) / 29) * m56 + ((37 : ℂ) / 58) * m57 + ((-155 : ℂ) / 116) * m58 + ((47 : ℂ) / 29) * m59 + ((7 : ℂ) / 29) * m66 + ((-30 : ℂ) / 29) * m67 + ((8 : ℂ) / 29) * m68 + ((-5 : ℂ) / 29) * m69 + ((-21 : ℂ) / 58) * m73
  have m52 : y (![2, 1, 0, 2, 0] : Exponents 5) = 0 := by
    linear_combination e9 + ((-8 : ℂ) / 29) * m56 + ((37 : ℂ) / 29) * m57 + ((-97 : ℂ) / 58) * m58 + ((36 : ℂ) / 29) * m59 + ((14 : ℂ) / 29) * m66 + ((-2 : ℂ) / 29) * m67 + ((16 : ℂ) / 29) * m68 + ((-10 : ℂ) / 29) * m69 + ((-21 : ℂ) / 29) * m73
  have m53 : y (![2, 1, 1, 0, 1] : Exponents 5) = 0 := by
    linear_combination e8 + ((14 : ℂ) / 29) * m56 + ((15 : ℂ) / 29) * m57 + ((-42 : ℂ) / 29) * m58 + ((77 : ℂ) / 58) * m59 + ((19 : ℂ) / 29) * m66 + ((-11 : ℂ) / 29) * m67 + ((1 : ℂ) / 29) * m68 + ((3 : ℂ) / 29) * m69 + ((1 : ℂ) / 58) * m73
  have m54 : y (![2, 1, 1, 1, 0] : Exponents 5) = 0 := by
    linear_combination e7 + ((16 : ℂ) / 29) * m56 + ((13 : ℂ) / 29) * m57 + ((10 : ℂ) / 29) * m58 + ((1 : ℂ) / 58) * m59 + ((1 : ℂ) / 29) * m66 + ((4 : ℂ) / 29) * m67 + ((-3 : ℂ) / 29) * m68 + ((20 : ℂ) / 29) * m69 + ((-16 : ℂ) / 29) * m73
  have m55 : y (![2, 1, 2, 0, 0] : Exponents 5) = 0 := by
    linear_combination e6 + (1 : ℂ) * m58 + (-1 : ℂ) * m59
  have m60 : y (![3, 0, 0, 0, 2] : Exponents 5) = 0 := by
    linear_combination e5 + ((-24 : ℂ) / 29) * m66 + ((24 : ℂ) / 29) * m67 + ((-15 : ℂ) / 29) * m68 + ((21 : ℂ) / 29) * m69 + ((-16 : ℂ) / 29) * m70 + ((-6 : ℂ) / 29) * m71 + ((48 : ℂ) / 29) * m72 + ((-30 : ℂ) / 29) * m73 + ((-5 : ℂ) / 29) * m74
  have m61 : y (![3, 0, 0, 1, 1] : Exponents 5) = 0 := by
    linear_combination e4 + ((-4 : ℂ) / 29) * m66 + ((37 : ℂ) / 58) * m67 + ((-155 : ℂ) / 116) * m68 + ((47 : ℂ) / 29) * m69 + ((7 : ℂ) / 29) * m70 + ((-30 : ℂ) / 29) * m71 + ((8 : ℂ) / 29) * m72 + ((-5 : ℂ) / 29) * m73 + ((-21 : ℂ) / 58) * m74
  have m62 : y (![3, 0, 0, 2, 0] : Exponents 5) = 0 := by
    linear_combination e3 + ((-8 : ℂ) / 29) * m66 + ((37 : ℂ) / 29) * m67 + ((-97 : ℂ) / 58) * m68 + ((36 : ℂ) / 29) * m69 + ((14 : ℂ) / 29) * m70 + ((-2 : ℂ) / 29) * m71 + ((16 : ℂ) / 29) * m72 + ((-10 : ℂ) / 29) * m73 + ((-21 : ℂ) / 29) * m74
  have m63 : y (![3, 0, 1, 0, 1] : Exponents 5) = 0 := by
    linear_combination e2 + ((14 : ℂ) / 29) * m66 + ((15 : ℂ) / 29) * m67 + ((-42 : ℂ) / 29) * m68 + ((77 : ℂ) / 58) * m69 + ((19 : ℂ) / 29) * m70 + ((-11 : ℂ) / 29) * m71 + ((1 : ℂ) / 29) * m72 + ((3 : ℂ) / 29) * m73 + ((1 : ℂ) / 58) * m74
  have m64 : y (![3, 0, 1, 1, 0] : Exponents 5) = 0 := by
    linear_combination e1 + ((16 : ℂ) / 29) * m66 + ((13 : ℂ) / 29) * m67 + ((10 : ℂ) / 29) * m68 + ((1 : ℂ) / 58) * m69 + ((1 : ℂ) / 29) * m70 + ((4 : ℂ) / 29) * m71 + ((-3 : ℂ) / 29) * m72 + ((20 : ℂ) / 29) * m73 + ((-16 : ℂ) / 29) * m74
  have m65 : y (![3, 0, 2, 0, 0] : Exponents 5) = 0 := by
    linear_combination e0 + (1 : ℂ) * m68 + (-1 : ℂ) * m69
  have m0 : y (![0, 2, 0, 0, 3] : Exponents 5) = 0 := by
    linear_combination e77 + ((-24 : ℂ) / 29) * m10 + ((24 : ℂ) / 29) * m11 + ((-15 : ℂ) / 29) * m13 + ((21 : ℂ) / 29) * m16 + ((-16 : ℂ) / 29) * m30 + ((-6 : ℂ) / 29) * m31 + ((48 : ℂ) / 29) * m33 + ((-30 : ℂ) / 29) * m36 + ((-5 : ℂ) / 29) * m56
  have m1 : y (![0, 2, 0, 1, 2] : Exponents 5) = 0 := by
    linear_combination e71 + ((-24 : ℂ) / 29) * m11 + ((24 : ℂ) / 29) * m12 + ((-15 : ℂ) / 29) * m14 + ((21 : ℂ) / 29) * m17 + ((-16 : ℂ) / 29) * m31 + ((-6 : ℂ) / 29) * m32 + ((48 : ℂ) / 29) * m34 + ((-30 : ℂ) / 29) * m37 + ((-5 : ℂ) / 29) * m57
  have m2 : y (![0, 2, 0, 2, 1] : Exponents 5) = 0 := by
    linear_combination e70 + ((-4 : ℂ) / 29) * m11 + ((37 : ℂ) / 58) * m12 + ((-155 : ℂ) / 116) * m14 + ((47 : ℂ) / 29) * m17 + ((7 : ℂ) / 29) * m31 + ((-30 : ℂ) / 29) * m32 + ((8 : ℂ) / 29) * m34 + ((-5 : ℂ) / 29) * m37 + ((-21 : ℂ) / 58) * m57
  have m3 : y (![0, 2, 0, 3, 0] : Exponents 5) = 0 := by
    linear_combination e69 + ((-8 : ℂ) / 29) * m11 + ((37 : ℂ) / 29) * m12 + ((-97 : ℂ) / 58) * m14 + ((36 : ℂ) / 29) * m17 + ((14 : ℂ) / 29) * m31 + ((-2 : ℂ) / 29) * m32 + ((16 : ℂ) / 29) * m34 + ((-10 : ℂ) / 29) * m37 + ((-21 : ℂ) / 29) * m57
  have m4 : y (![0, 2, 1, 0, 2] : Exponents 5) = 0 := by
    linear_combination e65 + ((-24 : ℂ) / 29) * m13 + ((24 : ℂ) / 29) * m14 + ((-15 : ℂ) / 29) * m15 + ((21 : ℂ) / 29) * m18 + ((-16 : ℂ) / 29) * m33 + ((-6 : ℂ) / 29) * m34 + ((48 : ℂ) / 29) * m35 + ((-30 : ℂ) / 29) * m38 + ((-5 : ℂ) / 29) * m58
  have m5 : y (![0, 2, 1, 1, 1] : Exponents 5) = 0 := by
    linear_combination e64 + ((-4 : ℂ) / 29) * m13 + ((37 : ℂ) / 58) * m14 + ((-155 : ℂ) / 116) * m15 + ((47 : ℂ) / 29) * m18 + ((7 : ℂ) / 29) * m33 + ((-30 : ℂ) / 29) * m34 + ((8 : ℂ) / 29) * m35 + ((-5 : ℂ) / 29) * m38 + ((-21 : ℂ) / 58) * m58
  have m6 : y (![0, 2, 1, 2, 0] : Exponents 5) = 0 := by
    linear_combination e63 + ((-8 : ℂ) / 29) * m13 + ((37 : ℂ) / 29) * m14 + ((-97 : ℂ) / 58) * m15 + ((36 : ℂ) / 29) * m18 + ((14 : ℂ) / 29) * m33 + ((-2 : ℂ) / 29) * m34 + ((16 : ℂ) / 29) * m35 + ((-10 : ℂ) / 29) * m38 + ((-21 : ℂ) / 29) * m58
  have m7 : y (![0, 2, 2, 0, 1] : Exponents 5) = 0 := by
    linear_combination e62 + ((14 : ℂ) / 29) * m13 + ((15 : ℂ) / 29) * m14 + ((-42 : ℂ) / 29) * m15 + ((77 : ℂ) / 58) * m18 + ((19 : ℂ) / 29) * m33 + ((-11 : ℂ) / 29) * m34 + ((1 : ℂ) / 29) * m35 + ((3 : ℂ) / 29) * m38 + ((1 : ℂ) / 58) * m58
  have m8 : y (![0, 2, 2, 1, 0] : Exponents 5) = 0 := by
    linear_combination e61 + ((16 : ℂ) / 29) * m13 + ((13 : ℂ) / 29) * m14 + ((10 : ℂ) / 29) * m15 + ((1 : ℂ) / 58) * m18 + ((1 : ℂ) / 29) * m33 + ((4 : ℂ) / 29) * m34 + ((-3 : ℂ) / 29) * m35 + ((20 : ℂ) / 29) * m38 + ((-16 : ℂ) / 29) * m58
  have m9 : y (![0, 2, 3, 0, 0] : Exponents 5) = 0 := by
    linear_combination e60 + (1 : ℂ) * m15 + (-1 : ℂ) * m18
  have m20 : y (![1, 1, 0, 0, 3] : Exponents 5) = 0 := by
    linear_combination e53 + ((-24 : ℂ) / 29) * m30 + ((24 : ℂ) / 29) * m31 + ((-15 : ℂ) / 29) * m33 + ((21 : ℂ) / 29) * m36 + ((-16 : ℂ) / 29) * m50 + ((-6 : ℂ) / 29) * m51 + ((48 : ℂ) / 29) * m53 + ((-30 : ℂ) / 29) * m56 + ((-5 : ℂ) / 29) * m66
  have m21 : y (![1, 1, 0, 1, 2] : Exponents 5) = 0 := by
    linear_combination e41 + ((-24 : ℂ) / 29) * m31 + ((24 : ℂ) / 29) * m32 + ((-15 : ℂ) / 29) * m34 + ((21 : ℂ) / 29) * m37 + ((-16 : ℂ) / 29) * m51 + ((-6 : ℂ) / 29) * m52 + ((48 : ℂ) / 29) * m54 + ((-30 : ℂ) / 29) * m57 + ((-5 : ℂ) / 29) * m67
  have m22 : y (![1, 1, 0, 2, 1] : Exponents 5) = 0 := by
    linear_combination e40 + ((-4 : ℂ) / 29) * m31 + ((37 : ℂ) / 58) * m32 + ((-155 : ℂ) / 116) * m34 + ((47 : ℂ) / 29) * m37 + ((7 : ℂ) / 29) * m51 + ((-30 : ℂ) / 29) * m52 + ((8 : ℂ) / 29) * m54 + ((-5 : ℂ) / 29) * m57 + ((-21 : ℂ) / 58) * m67
  have m23 : y (![1, 1, 0, 3, 0] : Exponents 5) = 0 := by
    linear_combination e39 + ((-8 : ℂ) / 29) * m31 + ((37 : ℂ) / 29) * m32 + ((-97 : ℂ) / 58) * m34 + ((36 : ℂ) / 29) * m37 + ((14 : ℂ) / 29) * m51 + ((-2 : ℂ) / 29) * m52 + ((16 : ℂ) / 29) * m54 + ((-10 : ℂ) / 29) * m57 + ((-21 : ℂ) / 29) * m67
  have m24 : y (![1, 1, 1, 0, 2] : Exponents 5) = 0 := by
    linear_combination e29 + ((-24 : ℂ) / 29) * m33 + ((24 : ℂ) / 29) * m34 + ((-15 : ℂ) / 29) * m35 + ((21 : ℂ) / 29) * m38 + ((-16 : ℂ) / 29) * m53 + ((-6 : ℂ) / 29) * m54 + ((48 : ℂ) / 29) * m55 + ((-30 : ℂ) / 29) * m58 + ((-5 : ℂ) / 29) * m68
  have m25 : y (![1, 1, 1, 1, 1] : Exponents 5) = 0 := by
    linear_combination e28 + ((-4 : ℂ) / 29) * m33 + ((37 : ℂ) / 58) * m34 + ((-155 : ℂ) / 116) * m35 + ((47 : ℂ) / 29) * m38 + ((7 : ℂ) / 29) * m53 + ((-30 : ℂ) / 29) * m54 + ((8 : ℂ) / 29) * m55 + ((-5 : ℂ) / 29) * m58 + ((-21 : ℂ) / 58) * m68
  have m26 : y (![1, 1, 1, 2, 0] : Exponents 5) = 0 := by
    linear_combination e27 + ((-8 : ℂ) / 29) * m33 + ((37 : ℂ) / 29) * m34 + ((-97 : ℂ) / 58) * m35 + ((36 : ℂ) / 29) * m38 + ((14 : ℂ) / 29) * m53 + ((-2 : ℂ) / 29) * m54 + ((16 : ℂ) / 29) * m55 + ((-10 : ℂ) / 29) * m58 + ((-21 : ℂ) / 29) * m68
  have m27 : y (![1, 1, 2, 0, 1] : Exponents 5) = 0 := by
    linear_combination e26 + ((14 : ℂ) / 29) * m33 + ((15 : ℂ) / 29) * m34 + ((-42 : ℂ) / 29) * m35 + ((77 : ℂ) / 58) * m38 + ((19 : ℂ) / 29) * m53 + ((-11 : ℂ) / 29) * m54 + ((1 : ℂ) / 29) * m55 + ((3 : ℂ) / 29) * m58 + ((1 : ℂ) / 58) * m68
  have m28 : y (![1, 1, 2, 1, 0] : Exponents 5) = 0 := by
    linear_combination e25 + ((16 : ℂ) / 29) * m33 + ((13 : ℂ) / 29) * m34 + ((10 : ℂ) / 29) * m35 + ((1 : ℂ) / 58) * m38 + ((1 : ℂ) / 29) * m53 + ((4 : ℂ) / 29) * m54 + ((-3 : ℂ) / 29) * m55 + ((20 : ℂ) / 29) * m58 + ((-16 : ℂ) / 29) * m68
  have m29 : y (![1, 1, 3, 0, 0] : Exponents 5) = 0 := by
    linear_combination e24 + (1 : ℂ) * m35 + (-1 : ℂ) * m38
  have m40 : y (![2, 0, 0, 0, 3] : Exponents 5) = 0 := by
    linear_combination e47 + ((-24 : ℂ) / 29) * m50 + ((24 : ℂ) / 29) * m51 + ((-15 : ℂ) / 29) * m53 + ((21 : ℂ) / 29) * m56 + ((-16 : ℂ) / 29) * m60 + ((-6 : ℂ) / 29) * m61 + ((48 : ℂ) / 29) * m63 + ((-30 : ℂ) / 29) * m66 + ((-5 : ℂ) / 29) * m70
  have m41 : y (![2, 0, 0, 1, 2] : Exponents 5) = 0 := by
    linear_combination e35 + ((-24 : ℂ) / 29) * m51 + ((24 : ℂ) / 29) * m52 + ((-15 : ℂ) / 29) * m54 + ((21 : ℂ) / 29) * m57 + ((-16 : ℂ) / 29) * m61 + ((-6 : ℂ) / 29) * m62 + ((48 : ℂ) / 29) * m64 + ((-30 : ℂ) / 29) * m67 + ((-5 : ℂ) / 29) * m71
  have m42 : y (![2, 0, 0, 2, 1] : Exponents 5) = 0 := by
    linear_combination e34 + ((-4 : ℂ) / 29) * m51 + ((37 : ℂ) / 58) * m52 + ((-155 : ℂ) / 116) * m54 + ((47 : ℂ) / 29) * m57 + ((7 : ℂ) / 29) * m61 + ((-30 : ℂ) / 29) * m62 + ((8 : ℂ) / 29) * m64 + ((-5 : ℂ) / 29) * m67 + ((-21 : ℂ) / 58) * m71
  have m43 : y (![2, 0, 0, 3, 0] : Exponents 5) = 0 := by
    linear_combination e33 + ((-8 : ℂ) / 29) * m51 + ((37 : ℂ) / 29) * m52 + ((-97 : ℂ) / 58) * m54 + ((36 : ℂ) / 29) * m57 + ((14 : ℂ) / 29) * m61 + ((-2 : ℂ) / 29) * m62 + ((16 : ℂ) / 29) * m64 + ((-10 : ℂ) / 29) * m67 + ((-21 : ℂ) / 29) * m71
  have m44 : y (![2, 0, 1, 0, 2] : Exponents 5) = 0 := by
    linear_combination e23 + ((-24 : ℂ) / 29) * m53 + ((24 : ℂ) / 29) * m54 + ((-15 : ℂ) / 29) * m55 + ((21 : ℂ) / 29) * m58 + ((-16 : ℂ) / 29) * m63 + ((-6 : ℂ) / 29) * m64 + ((48 : ℂ) / 29) * m65 + ((-30 : ℂ) / 29) * m68 + ((-5 : ℂ) / 29) * m72
  have m45 : y (![2, 0, 1, 1, 1] : Exponents 5) = 0 := by
    linear_combination e22 + ((-4 : ℂ) / 29) * m53 + ((37 : ℂ) / 58) * m54 + ((-155 : ℂ) / 116) * m55 + ((47 : ℂ) / 29) * m58 + ((7 : ℂ) / 29) * m63 + ((-30 : ℂ) / 29) * m64 + ((8 : ℂ) / 29) * m65 + ((-5 : ℂ) / 29) * m68 + ((-21 : ℂ) / 58) * m72
  have m46 : y (![2, 0, 1, 2, 0] : Exponents 5) = 0 := by
    linear_combination e21 + ((-8 : ℂ) / 29) * m53 + ((37 : ℂ) / 29) * m54 + ((-97 : ℂ) / 58) * m55 + ((36 : ℂ) / 29) * m58 + ((14 : ℂ) / 29) * m63 + ((-2 : ℂ) / 29) * m64 + ((16 : ℂ) / 29) * m65 + ((-10 : ℂ) / 29) * m68 + ((-21 : ℂ) / 29) * m72
  have m47 : y (![2, 0, 2, 0, 1] : Exponents 5) = 0 := by
    linear_combination e20 + ((14 : ℂ) / 29) * m53 + ((15 : ℂ) / 29) * m54 + ((-42 : ℂ) / 29) * m55 + ((77 : ℂ) / 58) * m58 + ((19 : ℂ) / 29) * m63 + ((-11 : ℂ) / 29) * m64 + ((1 : ℂ) / 29) * m65 + ((3 : ℂ) / 29) * m68 + ((1 : ℂ) / 58) * m72
  have m48 : y (![2, 0, 2, 1, 0] : Exponents 5) = 0 := by
    linear_combination e19 + ((16 : ℂ) / 29) * m53 + ((13 : ℂ) / 29) * m54 + ((10 : ℂ) / 29) * m55 + ((1 : ℂ) / 58) * m58 + ((1 : ℂ) / 29) * m63 + ((4 : ℂ) / 29) * m64 + ((-3 : ℂ) / 29) * m65 + ((20 : ℂ) / 29) * m68 + ((-16 : ℂ) / 29) * m72
  have m49 : y (![2, 0, 3, 0, 0] : Exponents 5) = 0 := by
    linear_combination e18 + (1 : ℂ) * m55 + (-1 : ℂ) * m58
  funext γ
  show y γ = 0
  by_cases hγ : IsMomentVariable (blockRank 5 2) γ
  · have hm := c52_mv γ hγ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact m0
    · exact m1
    · exact m2
    · exact m3
    · exact m4
    · exact m5
    · exact m6
    · exact m7
    · exact m8
    · exact m9
    · exact m10
    · exact m11
    · exact m12
    · exact m13
    · exact m14
    · exact m15
    · exact m16
    · exact m17
    · exact m18
    · exact m19
    · exact m20
    · exact m21
    · exact m22
    · exact m23
    · exact m24
    · exact m25
    · exact m26
    · exact m27
    · exact m28
    · exact m29
    · exact m30
    · exact m31
    · exact m32
    · exact m33
    · exact m34
    · exact m35
    · exact m36
    · exact m37
    · exact m38
    · exact m39
    · exact m40
    · exact m41
    · exact m42
    · exact m43
    · exact m44
    · exact m45
    · exact m46
    · exact m47
    · exact m48
    · exact m49
    · exact m50
    · exact m51
    · exact m52
    · exact m53
    · exact m54
    · exact m55
    · exact m56
    · exact m57
    · exact m58
    · exact m59
    · exact m60
    · exact m61
    · exact m62
    · exact m63
    · exact m64
    · exact m65
    · exact m66
    · exact m67
    · exact m68
    · exact m69
    · exact m70
    · exact m71
    · exact m72
    · exact m73
    · exact m74
  · exact hy γ hγ
def c52_p : Fin (2 + 1) → Fin (blockRank 5 2) := ![Fin.cast c52_br.symm 0, Fin.cast c52_br.symm 1, Fin.cast c52_br.symm 2]
theorem c52_cons_vec {m : ℕ} (a : ℂ) (f : Fin m → ℂ) : (Fin.cons a f : Fin (m + 1) → ℂ) = Matrix.vecCons a f := rfl
theorem c52_sig (hcn : 2 ≤ 5) : (Matrix.of fun k i : Fin (2 + 1) => (Fin.cons (1 : ℂ) (fun i' : Fin 2 => c52_z (c52_p k) (Fin.castLE hcn i')) : Fin (2 + 1) → ℂ) i).det ≠ 0 := by
  rw [Matrix.det_fin_three]
  simp only [c52_cons_vec]
  simp [c52_p, c52_zk, c52_Z, Fin.prod_univ_succ, Fin.castLE] <;> norm_num
theorem c52_ul (δ : Exponents 5) (h4 : degree δ = 4) (h2 : 2 ≤ (∑ i : Fin 5, if (i : ℕ) < 2 then δ i else 0)) : δ ∈ ([(![0, 2, 0, 0, 2] : Exponents 5), (![0, 2, 0, 1, 1] : Exponents 5), (![0, 2, 0, 2, 0] : Exponents 5), (![0, 2, 1, 0, 1] : Exponents 5), (![0, 2, 1, 1, 0] : Exponents 5), (![0, 2, 2, 0, 0] : Exponents 5), (![0, 3, 0, 0, 1] : Exponents 5), (![0, 3, 0, 1, 0] : Exponents 5), (![0, 3, 1, 0, 0] : Exponents 5), (![0, 4, 0, 0, 0] : Exponents 5), (![1, 1, 0, 0, 2] : Exponents 5), (![1, 1, 0, 1, 1] : Exponents 5), (![1, 1, 0, 2, 0] : Exponents 5), (![1, 1, 1, 0, 1] : Exponents 5), (![1, 1, 1, 1, 0] : Exponents 5), (![1, 1, 2, 0, 0] : Exponents 5), (![1, 2, 0, 0, 1] : Exponents 5), (![1, 2, 0, 1, 0] : Exponents 5), (![1, 2, 1, 0, 0] : Exponents 5), (![1, 3, 0, 0, 0] : Exponents 5), (![2, 0, 0, 0, 2] : Exponents 5), (![2, 0, 0, 1, 1] : Exponents 5), (![2, 0, 0, 2, 0] : Exponents 5), (![2, 0, 1, 0, 1] : Exponents 5), (![2, 0, 1, 1, 0] : Exponents 5), (![2, 0, 2, 0, 0] : Exponents 5), (![2, 1, 0, 0, 1] : Exponents 5), (![2, 1, 0, 1, 0] : Exponents 5), (![2, 1, 1, 0, 0] : Exponents 5), (![2, 2, 0, 0, 0] : Exponents 5), (![3, 0, 0, 0, 1] : Exponents 5), (![3, 0, 0, 1, 0] : Exponents 5), (![3, 0, 1, 0, 0] : Exponents 5), (![3, 1, 0, 0, 0] : Exponents 5), (![4, 0, 0, 0, 0] : Exponents 5)] : List (Exponents 5)) := by
  have key : ∀ a0 a1 a2 a3 a4 : Fin 5, (a0 : ℕ) + (a1 : ℕ) + (a2 : ℕ) + (a3 : ℕ) + (a4 : ℕ) = 4 → 2 ≤ (a0 : ℕ) + (a1 : ℕ) → (![(a0 : ℕ), (a1 : ℕ), (a2 : ℕ), (a3 : ℕ), (a4 : ℕ)] : Exponents 5) ∈ ([(![0, 2, 0, 0, 2] : Exponents 5), (![0, 2, 0, 1, 1] : Exponents 5), (![0, 2, 0, 2, 0] : Exponents 5), (![0, 2, 1, 0, 1] : Exponents 5), (![0, 2, 1, 1, 0] : Exponents 5), (![0, 2, 2, 0, 0] : Exponents 5), (![0, 3, 0, 0, 1] : Exponents 5), (![0, 3, 0, 1, 0] : Exponents 5), (![0, 3, 1, 0, 0] : Exponents 5), (![0, 4, 0, 0, 0] : Exponents 5), (![1, 1, 0, 0, 2] : Exponents 5), (![1, 1, 0, 1, 1] : Exponents 5), (![1, 1, 0, 2, 0] : Exponents 5), (![1, 1, 1, 0, 1] : Exponents 5), (![1, 1, 1, 1, 0] : Exponents 5), (![1, 1, 2, 0, 0] : Exponents 5), (![1, 2, 0, 0, 1] : Exponents 5), (![1, 2, 0, 1, 0] : Exponents 5), (![1, 2, 1, 0, 0] : Exponents 5), (![1, 3, 0, 0, 0] : Exponents 5), (![2, 0, 0, 0, 2] : Exponents 5), (![2, 0, 0, 1, 1] : Exponents 5), (![2, 0, 0, 2, 0] : Exponents 5), (![2, 0, 1, 0, 1] : Exponents 5), (![2, 0, 1, 1, 0] : Exponents 5), (![2, 0, 2, 0, 0] : Exponents 5), (![2, 1, 0, 0, 1] : Exponents 5), (![2, 1, 0, 1, 0] : Exponents 5), (![2, 1, 1, 0, 0] : Exponents 5), (![2, 2, 0, 0, 0] : Exponents 5), (![3, 0, 0, 0, 1] : Exponents 5), (![3, 0, 0, 1, 0] : Exponents 5), (![3, 0, 1, 0, 0] : Exponents 5), (![3, 1, 0, 0, 0] : Exponents 5), (![4, 0, 0, 0, 0] : Exponents 5)] : List (Exponents 5)) := by decide +kernel
  have hd : δ = ![δ 0, δ 1, δ 2, δ 3, δ 4] := by funext i; fin_cases i <;> rfl
  simp [degree, Fin.sum_univ_succ] at h4 h2
  rw [hd]; exact key ⟨δ 0, by omega⟩ ⟨δ 1, by omega⟩ ⟨δ 2, by omega⟩ ⟨δ 3, by omega⟩ ⟨δ 4, by omega⟩ (by simp only [Fin.val_mk]; omega) (by simp only [Fin.val_mk]; omega)
set_option maxHeartbeats 4000000 in
theorem c52_g (hcn : 2 ≤ 5) : ∀ cc : Exponents 5 → Exponents 5 → ℂ,
      (∀ θ k, ∑ b ∈ (monomialBasis 5 (blockRank 5 2)).toFinset, cc θ b * ∏ i, c52_z k i ^ b i = ∏ i, c52_z k i ^ θ i) →
    ∀ a : Fin 5 → Fin (2 + 1) → ℂ, (∀ j k, c52_z (c52_p k) j = ∑ i, a j i * (Fin.cons (1 : ℂ) (fun i' : Fin 2 => c52_z (c52_p k) (Fin.castLE hcn i')) : Fin (2 + 1) → ℂ) i) →
    ∀ u : Exponents 5 → ℂ,
      (∀ δ, (degree δ = 4 → (∑ i : Fin 5, if (i : ℕ) < 2 then δ i else 0) < 2) → u δ = 0) →
      (∀ η (j : Fin 5), degree η = 3 → 2 ≤ (∑ i : Fin 5, if (i : ℕ) < 2 then η i else 0) → 2 ≤ (j : ℕ) →
        u (η + variableExponent j) = ∑ i : Fin 2, a j i.succ * u (η + variableExponent (Fin.castLE hcn i))) →
      (∀ q θ, degree q = 2 → (∑ i : Fin 5, if (i : ℕ) < 2 then q i else 0) = 2 → degree θ = 2 → (∑ i : Fin 5, if (i : ℕ) < 2 then θ i else 0) = 0 →
        u (q + θ) = ∑ b ∈ (monomialBasis 5 (blockRank 5 2)).toFinset, if degree b = 2 then cc θ b * u (q + b) else 0) →
      u = 0 := by
  intro cc hcc a ha u hu hA hB
  have h22_0 := hcc (![0, 0, 2, 0, 0] : Exponents 5) (Fin.cast c52_br.symm 0)
  rw [c52_sum] at h22_0; simp [c52_zk, c52_Z, Fin.prod_univ_succ] at h22_0
  have h22_1 := hcc (![0, 0, 2, 0, 0] : Exponents 5) (Fin.cast c52_br.symm 1)
  rw [c52_sum] at h22_1; simp [c52_zk, c52_Z, Fin.prod_univ_succ] at h22_1
  have h22_2 := hcc (![0, 0, 2, 0, 0] : Exponents 5) (Fin.cast c52_br.symm 2)
  rw [c52_sum] at h22_2; simp [c52_zk, c52_Z, Fin.prod_univ_succ] at h22_2
  have h22_3 := hcc (![0, 0, 2, 0, 0] : Exponents 5) (Fin.cast c52_br.symm 3)
  rw [c52_sum] at h22_3; simp [c52_zk, c52_Z, Fin.prod_univ_succ] at h22_3
  have h22_4 := hcc (![0, 0, 2, 0, 0] : Exponents 5) (Fin.cast c52_br.symm 4)
  rw [c52_sum] at h22_4; simp [c52_zk, c52_Z, Fin.prod_univ_succ] at h22_4
  have h22_5 := hcc (![0, 0, 2, 0, 0] : Exponents 5) (Fin.cast c52_br.symm 5)
  rw [c52_sum] at h22_5; simp [c52_zk, c52_Z, Fin.prod_univ_succ] at h22_5
  have h22_6 := hcc (![0, 0, 2, 0, 0] : Exponents 5) (Fin.cast c52_br.symm 6)
  rw [c52_sum] at h22_6; simp [c52_zk, c52_Z, Fin.prod_univ_succ] at h22_6
  have h22_7 := hcc (![0, 0, 2, 0, 0] : Exponents 5) (Fin.cast c52_br.symm 7)
  rw [c52_sum] at h22_7; simp [c52_zk, c52_Z, Fin.prod_univ_succ] at h22_7
  have h22_8 := hcc (![0, 0, 2, 0, 0] : Exponents 5) (Fin.cast c52_br.symm 8)
  rw [c52_sum] at h22_8; simp [c52_zk, c52_Z, Fin.prod_univ_succ] at h22_8
  have h22_9 := hcc (![0, 0, 2, 0, 0] : Exponents 5) (Fin.cast c52_br.symm 9)
  rw [c52_sum] at h22_9; simp [c52_zk, c52_Z, Fin.prod_univ_succ] at h22_9
  have h22_10 := hcc (![0, 0, 2, 0, 0] : Exponents 5) (Fin.cast c52_br.symm 10)
  rw [c52_sum] at h22_10; simp [c52_zk, c52_Z, Fin.prod_univ_succ] at h22_10
  have h22_11 := hcc (![0, 0, 2, 0, 0] : Exponents 5) (Fin.cast c52_br.symm 11)
  rw [c52_sum] at h22_11; simp [c52_zk, c52_Z, Fin.prod_univ_succ] at h22_11
  have h22_12 := hcc (![0, 0, 2, 0, 0] : Exponents 5) (Fin.cast c52_br.symm 12)
  rw [c52_sum] at h22_12; simp [c52_zk, c52_Z, Fin.prod_univ_succ] at h22_12
  have h22_13 := hcc (![0, 0, 2, 0, 0] : Exponents 5) (Fin.cast c52_br.symm 13)
  rw [c52_sum] at h22_13; simp [c52_zk, c52_Z, Fin.prod_univ_succ] at h22_13
  have h22_14 := hcc (![0, 0, 2, 0, 0] : Exponents 5) (Fin.cast c52_br.symm 14)
  rw [c52_sum] at h22_14; simp [c52_zk, c52_Z, Fin.prod_univ_succ] at h22_14
  have v22_6 : cc (![0, 0, 2, 0, 0] : Exponents 5) (![2, 0, 0, 0, 0] : Exponents 5) = (0 : ℂ) := by
    linear_combination ((3 : ℂ) / 29) * h22_0 + ((3 : ℂ) / 29) * h22_1 + (-1 : ℂ) * h22_2 + ((11 : ℂ) / 29) * h22_3 + ((-15 : ℂ) / 29) * h22_4 + ((12 : ℂ) / 29) * h22_5 + ((13 : ℂ) / 29) * h22_6 + ((4 : ℂ) / 29) * h22_7 + ((-1 : ℂ) / 58) * h22_8 + ((37 : ℂ) / 58) * h22_9 + ((-1 : ℂ) / 58) * h22_10 + ((-4 : ℂ) / 29) * h22_11 + ((-11 : ℂ) / 29) * h22_12 + ((17 : ℂ) / 58) * h22_13 + ((-13 : ℂ) / 29) * h22_14
  have v22_7 : cc (![0, 0, 2, 0, 0] : Exponents 5) (![1, 1, 0, 0, 0] : Exponents 5) = (0 : ℂ) := by
    linear_combination ((-11 : ℂ) / 29) * h22_0 + ((-11 : ℂ) / 29) * h22_1 + ((8 : ℂ) / 29) * h22_3 + ((-3 : ℂ) / 29) * h22_4 + ((14 : ℂ) / 29) * h22_5 + ((-9 : ℂ) / 29) * h22_6 + ((-5 : ℂ) / 29) * h22_7 + ((26 : ℂ) / 29) * h22_8 + ((-5 : ℂ) / 29) * h22_9 + ((-3 : ℂ) / 29) * h22_10 + ((5 : ℂ) / 29) * h22_11 + ((-8 : ℂ) / 29) * h22_12 + ((-7 : ℂ) / 29) * h22_13 + ((9 : ℂ) / 29) * h22_14
  have v22_8 : cc (![0, 0, 2, 0, 0] : Exponents 5) (![1, 0, 1, 0, 0] : Exponents 5) = (0 : ℂ) := by
    linear_combination ((6 : ℂ) / 29) * h22_0 + ((6 : ℂ) / 29) * h22_1 + (1 : ℂ) * h22_2 + ((-7 : ℂ) / 29) * h22_3 + ((28 : ℂ) / 29) * h22_4 + ((-34 : ℂ) / 29) * h22_5 + ((-3 : ℂ) / 29) * h22_6 + ((8 : ℂ) / 29) * h22_7 + ((-1 : ℂ) / 29) * h22_8 + ((-21 : ℂ) / 29) * h22_9 + ((-1 : ℂ) / 29) * h22_10 + ((-8 : ℂ) / 29) * h22_11 + ((7 : ℂ) / 29) * h22_12 + ((-12 : ℂ) / 29) * h22_13 + ((3 : ℂ) / 29) * h22_14
  have v22_9 : cc (![0, 0, 2, 0, 0] : Exponents 5) (![1, 0, 0, 1, 0] : Exponents 5) = (0 : ℂ) := by
    linear_combination ((-8 : ℂ) / 29) * h22_0 + ((-8 : ℂ) / 29) * h22_1 + ((-10 : ℂ) / 29) * h22_3 + ((11 : ℂ) / 29) * h22_4 + ((-3 : ℂ) / 29) * h22_5 + ((4 : ℂ) / 29) * h22_6 + ((-1 : ℂ) / 29) * h22_7 + ((11 : ℂ) / 29) * h22_8 + ((-1 : ℂ) / 29) * h22_9 + ((11 : ℂ) / 29) * h22_10 + ((1 : ℂ) / 29) * h22_11 + ((10 : ℂ) / 29) * h22_12 + ((-13 : ℂ) / 29) * h22_13 + ((-4 : ℂ) / 29) * h22_14
  have v22_10 : cc (![0, 0, 2, 0, 0] : Exponents 5) (![1, 0, 0, 0, 1] : Exponents 5) = (0 : ℂ) := by
    linear_combination ((-2 : ℂ) / 29) * h22_0 + ((-2 : ℂ) / 29) * h22_1 + ((-17 : ℂ) / 29) * h22_3 + ((-19 : ℂ) / 29) * h22_4 + ((21 : ℂ) / 29) * h22_5 + ((1 : ℂ) / 29) * h22_6 + ((7 : ℂ) / 29) * h22_7 + ((10 : ℂ) / 29) * h22_8 + ((7 : ℂ) / 29) * h22_9 + ((10 : ℂ) / 29) * h22_10 + ((-7 : ℂ) / 29) * h22_11 + ((-12 : ℂ) / 29) * h22_12 + ((4 : ℂ) / 29) * h22_13 + ((-1 : ℂ) / 29) * h22_14
  have v22_11 : cc (![0, 0, 2, 0, 0] : Exponents 5) (![0, 2, 0, 0, 0] : Exponents 5) = (-1 : ℂ) := by
    linear_combination ((-1 : ℂ) / 29) * h22_0 + ((27 : ℂ) / 58) * h22_1 + (1 : ℂ) * h22_2 + ((-17 : ℂ) / 58) * h22_3 + ((-19 : ℂ) / 58) * h22_4 + ((-37 : ℂ) / 58) * h22_5 + ((-57 : ℂ) / 58) * h22_6 + ((7 : ℂ) / 58) * h22_7 + ((-19 : ℂ) / 58) * h22_8 + ((7 : ℂ) / 58) * h22_9 + ((5 : ℂ) / 29) * h22_10 + ((-7 : ℂ) / 58) * h22_11 + ((-6 : ℂ) / 29) * h22_12 + ((33 : ℂ) / 58) * h22_13 + ((14 : ℂ) / 29) * h22_14
  have v22_12 : cc (![0, 0, 2, 0, 0] : Exponents 5) (![0, 1, 1, 0, 0] : Exponents 5) = (1 : ℂ) := by
    linear_combination ((-11 : ℂ) / 58) * h22_0 + ((-51 : ℂ) / 116) * h22_1 + (-1 : ℂ) * h22_2 + ((37 : ℂ) / 58) * h22_3 + ((13 : ℂ) / 29) * h22_4 + ((7 : ℂ) / 29) * h22_5 + ((127 : ℂ) / 116) * h22_6 + ((-5 : ℂ) / 58) * h22_7 + ((13 : ℂ) / 29) * h22_8 + ((-5 : ℂ) / 58) * h22_9 + ((-16 : ℂ) / 29) * h22_10 + ((-12 : ℂ) / 29) * h22_11 + ((71 : ℂ) / 116) * h22_12 + ((-18 : ℂ) / 29) * h22_13 + ((-11 : ℂ) / 116) * h22_14
  have v22_13 : cc (![0, 0, 2, 0, 0] : Exponents 5) (![0, 1, 0, 1, 0] : Exponents 5) = (0 : ℂ) := by
    linear_combination ((3 : ℂ) / 29) * h22_0 + ((35 : ℂ) / 58) * h22_1 + ((-18 : ℂ) / 29) * h22_3 + ((-15 : ℂ) / 29) * h22_4 + ((12 : ℂ) / 29) * h22_5 + ((-3 : ℂ) / 58) * h22_6 + ((4 : ℂ) / 29) * h22_7 + ((-15 : ℂ) / 29) * h22_8 + ((4 : ℂ) / 29) * h22_9 + ((14 : ℂ) / 29) * h22_10 + ((-4 : ℂ) / 29) * h22_11 + ((-51 : ℂ) / 58) * h22_12 + ((23 : ℂ) / 29) * h22_13 + ((3 : ℂ) / 58) * h22_14
  have v22_14 : cc (![0, 0, 2, 0, 0] : Exponents 5) (![0, 1, 0, 0, 1] : Exponents 5) = (0 : ℂ) := by
    linear_combination ((-3 : ℂ) / 29) * h22_0 + ((-3 : ℂ) / 29) * h22_1 + ((18 : ℂ) / 29) * h22_3 + ((15 : ℂ) / 29) * h22_4 + ((-12 : ℂ) / 29) * h22_5 + ((-13 : ℂ) / 29) * h22_6 + ((-4 : ℂ) / 29) * h22_7 + ((15 : ℂ) / 29) * h22_8 + ((-4 : ℂ) / 29) * h22_9 + ((-14 : ℂ) / 29) * h22_10 + ((4 : ℂ) / 29) * h22_11 + ((11 : ℂ) / 29) * h22_12 + ((-23 : ℂ) / 29) * h22_13 + ((13 : ℂ) / 29) * h22_14
  have h23_0 := hcc (![0, 0, 1, 1, 0] : Exponents 5) (Fin.cast c52_br.symm 0)
  rw [c52_sum] at h23_0; simp [c52_zk, c52_Z, Fin.prod_univ_succ] at h23_0
  have h23_1 := hcc (![0, 0, 1, 1, 0] : Exponents 5) (Fin.cast c52_br.symm 1)
  rw [c52_sum] at h23_1; simp [c52_zk, c52_Z, Fin.prod_univ_succ] at h23_1
  have h23_2 := hcc (![0, 0, 1, 1, 0] : Exponents 5) (Fin.cast c52_br.symm 2)
  rw [c52_sum] at h23_2; simp [c52_zk, c52_Z, Fin.prod_univ_succ] at h23_2
  have h23_3 := hcc (![0, 0, 1, 1, 0] : Exponents 5) (Fin.cast c52_br.symm 3)
  rw [c52_sum] at h23_3; simp [c52_zk, c52_Z, Fin.prod_univ_succ] at h23_3
  have h23_4 := hcc (![0, 0, 1, 1, 0] : Exponents 5) (Fin.cast c52_br.symm 4)
  rw [c52_sum] at h23_4; simp [c52_zk, c52_Z, Fin.prod_univ_succ] at h23_4
  have h23_5 := hcc (![0, 0, 1, 1, 0] : Exponents 5) (Fin.cast c52_br.symm 5)
  rw [c52_sum] at h23_5; simp [c52_zk, c52_Z, Fin.prod_univ_succ] at h23_5
  have h23_6 := hcc (![0, 0, 1, 1, 0] : Exponents 5) (Fin.cast c52_br.symm 6)
  rw [c52_sum] at h23_6; simp [c52_zk, c52_Z, Fin.prod_univ_succ] at h23_6
  have h23_7 := hcc (![0, 0, 1, 1, 0] : Exponents 5) (Fin.cast c52_br.symm 7)
  rw [c52_sum] at h23_7; simp [c52_zk, c52_Z, Fin.prod_univ_succ] at h23_7
  have h23_8 := hcc (![0, 0, 1, 1, 0] : Exponents 5) (Fin.cast c52_br.symm 8)
  rw [c52_sum] at h23_8; simp [c52_zk, c52_Z, Fin.prod_univ_succ] at h23_8
  have h23_9 := hcc (![0, 0, 1, 1, 0] : Exponents 5) (Fin.cast c52_br.symm 9)
  rw [c52_sum] at h23_9; simp [c52_zk, c52_Z, Fin.prod_univ_succ] at h23_9
  have h23_10 := hcc (![0, 0, 1, 1, 0] : Exponents 5) (Fin.cast c52_br.symm 10)
  rw [c52_sum] at h23_10; simp [c52_zk, c52_Z, Fin.prod_univ_succ] at h23_10
  have h23_11 := hcc (![0, 0, 1, 1, 0] : Exponents 5) (Fin.cast c52_br.symm 11)
  rw [c52_sum] at h23_11; simp [c52_zk, c52_Z, Fin.prod_univ_succ] at h23_11
  have h23_12 := hcc (![0, 0, 1, 1, 0] : Exponents 5) (Fin.cast c52_br.symm 12)
  rw [c52_sum] at h23_12; simp [c52_zk, c52_Z, Fin.prod_univ_succ] at h23_12
  have h23_13 := hcc (![0, 0, 1, 1, 0] : Exponents 5) (Fin.cast c52_br.symm 13)
  rw [c52_sum] at h23_13; simp [c52_zk, c52_Z, Fin.prod_univ_succ] at h23_13
  have h23_14 := hcc (![0, 0, 1, 1, 0] : Exponents 5) (Fin.cast c52_br.symm 14)
  rw [c52_sum] at h23_14; simp [c52_zk, c52_Z, Fin.prod_univ_succ] at h23_14
  have v23_6 : cc (![0, 0, 1, 1, 0] : Exponents 5) (![2, 0, 0, 0, 0] : Exponents 5) = ((-16 : ℂ) / 29) := by
    linear_combination ((3 : ℂ) / 29) * h23_0 + ((3 : ℂ) / 29) * h23_1 + (-1 : ℂ) * h23_2 + ((11 : ℂ) / 29) * h23_3 + ((-15 : ℂ) / 29) * h23_4 + ((12 : ℂ) / 29) * h23_5 + ((13 : ℂ) / 29) * h23_6 + ((4 : ℂ) / 29) * h23_7 + ((-1 : ℂ) / 58) * h23_8 + ((37 : ℂ) / 58) * h23_9 + ((-1 : ℂ) / 58) * h23_10 + ((-4 : ℂ) / 29) * h23_11 + ((-11 : ℂ) / 29) * h23_12 + ((17 : ℂ) / 58) * h23_13 + ((-13 : ℂ) / 29) * h23_14
  have v23_7 : cc (![0, 0, 1, 1, 0] : Exponents 5) (![1, 1, 0, 0, 0] : Exponents 5) = ((20 : ℂ) / 29) := by
    linear_combination ((-11 : ℂ) / 29) * h23_0 + ((-11 : ℂ) / 29) * h23_1 + ((8 : ℂ) / 29) * h23_3 + ((-3 : ℂ) / 29) * h23_4 + ((14 : ℂ) / 29) * h23_5 + ((-9 : ℂ) / 29) * h23_6 + ((-5 : ℂ) / 29) * h23_7 + ((26 : ℂ) / 29) * h23_8 + ((-5 : ℂ) / 29) * h23_9 + ((-3 : ℂ) / 29) * h23_10 + ((5 : ℂ) / 29) * h23_11 + ((-8 : ℂ) / 29) * h23_12 + ((-7 : ℂ) / 29) * h23_13 + ((9 : ℂ) / 29) * h23_14
  have v23_8 : cc (![0, 0, 1, 1, 0] : Exponents 5) (![1, 0, 1, 0, 0] : Exponents 5) = ((-3 : ℂ) / 29) := by
    linear_combination ((6 : ℂ) / 29) * h23_0 + ((6 : ℂ) / 29) * h23_1 + (1 : ℂ) * h23_2 + ((-7 : ℂ) / 29) * h23_3 + ((28 : ℂ) / 29) * h23_4 + ((-34 : ℂ) / 29) * h23_5 + ((-3 : ℂ) / 29) * h23_6 + ((8 : ℂ) / 29) * h23_7 + ((-1 : ℂ) / 29) * h23_8 + ((-21 : ℂ) / 29) * h23_9 + ((-1 : ℂ) / 29) * h23_10 + ((-8 : ℂ) / 29) * h23_11 + ((7 : ℂ) / 29) * h23_12 + ((-12 : ℂ) / 29) * h23_13 + ((3 : ℂ) / 29) * h23_14
  have v23_9 : cc (![0, 0, 1, 1, 0] : Exponents 5) (![1, 0, 0, 1, 0] : Exponents 5) = ((4 : ℂ) / 29) := by
    linear_combination ((-8 : ℂ) / 29) * h23_0 + ((-8 : ℂ) / 29) * h23_1 + ((-10 : ℂ) / 29) * h23_3 + ((11 : ℂ) / 29) * h23_4 + ((-3 : ℂ) / 29) * h23_5 + ((4 : ℂ) / 29) * h23_6 + ((-1 : ℂ) / 29) * h23_7 + ((11 : ℂ) / 29) * h23_8 + ((-1 : ℂ) / 29) * h23_9 + ((11 : ℂ) / 29) * h23_10 + ((1 : ℂ) / 29) * h23_11 + ((10 : ℂ) / 29) * h23_12 + ((-13 : ℂ) / 29) * h23_13 + ((-4 : ℂ) / 29) * h23_14
  have v23_10 : cc (![0, 0, 1, 1, 0] : Exponents 5) (![1, 0, 0, 0, 1] : Exponents 5) = ((1 : ℂ) / 29) := by
    linear_combination ((-2 : ℂ) / 29) * h23_0 + ((-2 : ℂ) / 29) * h23_1 + ((-17 : ℂ) / 29) * h23_3 + ((-19 : ℂ) / 29) * h23_4 + ((21 : ℂ) / 29) * h23_5 + ((1 : ℂ) / 29) * h23_6 + ((7 : ℂ) / 29) * h23_7 + ((10 : ℂ) / 29) * h23_8 + ((7 : ℂ) / 29) * h23_9 + ((10 : ℂ) / 29) * h23_10 + ((-7 : ℂ) / 29) * h23_11 + ((-12 : ℂ) / 29) * h23_12 + ((4 : ℂ) / 29) * h23_13 + ((-1 : ℂ) / 29) * h23_14
  have v23_11 : cc (![0, 0, 1, 1, 0] : Exponents 5) (![0, 2, 0, 0, 0] : Exponents 5) = ((1 : ℂ) / 58) := by
    linear_combination ((-1 : ℂ) / 29) * h23_0 + ((27 : ℂ) / 58) * h23_1 + (1 : ℂ) * h23_2 + ((-17 : ℂ) / 58) * h23_3 + ((-19 : ℂ) / 58) * h23_4 + ((-37 : ℂ) / 58) * h23_5 + ((-57 : ℂ) / 58) * h23_6 + ((7 : ℂ) / 58) * h23_7 + ((-19 : ℂ) / 58) * h23_8 + ((7 : ℂ) / 58) * h23_9 + ((5 : ℂ) / 29) * h23_10 + ((-7 : ℂ) / 58) * h23_11 + ((-6 : ℂ) / 29) * h23_12 + ((33 : ℂ) / 58) * h23_13 + ((14 : ℂ) / 29) * h23_14
  have v23_12 : cc (![0, 0, 1, 1, 0] : Exponents 5) (![0, 1, 1, 0, 0] : Exponents 5) = ((10 : ℂ) / 29) := by
    linear_combination ((-11 : ℂ) / 58) * h23_0 + ((-51 : ℂ) / 116) * h23_1 + (-1 : ℂ) * h23_2 + ((37 : ℂ) / 58) * h23_3 + ((13 : ℂ) / 29) * h23_4 + ((7 : ℂ) / 29) * h23_5 + ((127 : ℂ) / 116) * h23_6 + ((-5 : ℂ) / 58) * h23_7 + ((13 : ℂ) / 29) * h23_8 + ((-5 : ℂ) / 58) * h23_9 + ((-16 : ℂ) / 29) * h23_10 + ((-12 : ℂ) / 29) * h23_11 + ((71 : ℂ) / 116) * h23_12 + ((-18 : ℂ) / 29) * h23_13 + ((-11 : ℂ) / 116) * h23_14
  have v23_13 : cc (![0, 0, 1, 1, 0] : Exponents 5) (![0, 1, 0, 1, 0] : Exponents 5) = ((13 : ℂ) / 29) := by
    linear_combination ((3 : ℂ) / 29) * h23_0 + ((35 : ℂ) / 58) * h23_1 + ((-18 : ℂ) / 29) * h23_3 + ((-15 : ℂ) / 29) * h23_4 + ((12 : ℂ) / 29) * h23_5 + ((-3 : ℂ) / 58) * h23_6 + ((4 : ℂ) / 29) * h23_7 + ((-15 : ℂ) / 29) * h23_8 + ((4 : ℂ) / 29) * h23_9 + ((14 : ℂ) / 29) * h23_10 + ((-4 : ℂ) / 29) * h23_11 + ((-51 : ℂ) / 58) * h23_12 + ((23 : ℂ) / 29) * h23_13 + ((3 : ℂ) / 58) * h23_14
  have v23_14 : cc (![0, 0, 1, 1, 0] : Exponents 5) (![0, 1, 0, 0, 1] : Exponents 5) = ((16 : ℂ) / 29) := by
    linear_combination ((-3 : ℂ) / 29) * h23_0 + ((-3 : ℂ) / 29) * h23_1 + ((18 : ℂ) / 29) * h23_3 + ((15 : ℂ) / 29) * h23_4 + ((-12 : ℂ) / 29) * h23_5 + ((-13 : ℂ) / 29) * h23_6 + ((-4 : ℂ) / 29) * h23_7 + ((15 : ℂ) / 29) * h23_8 + ((-4 : ℂ) / 29) * h23_9 + ((-14 : ℂ) / 29) * h23_10 + ((4 : ℂ) / 29) * h23_11 + ((11 : ℂ) / 29) * h23_12 + ((-23 : ℂ) / 29) * h23_13 + ((13 : ℂ) / 29) * h23_14
  have h24_0 := hcc (![0, 0, 1, 0, 1] : Exponents 5) (Fin.cast c52_br.symm 0)
  rw [c52_sum] at h24_0; simp [c52_zk, c52_Z, Fin.prod_univ_succ] at h24_0
  have h24_1 := hcc (![0, 0, 1, 0, 1] : Exponents 5) (Fin.cast c52_br.symm 1)
  rw [c52_sum] at h24_1; simp [c52_zk, c52_Z, Fin.prod_univ_succ] at h24_1
  have h24_2 := hcc (![0, 0, 1, 0, 1] : Exponents 5) (Fin.cast c52_br.symm 2)
  rw [c52_sum] at h24_2; simp [c52_zk, c52_Z, Fin.prod_univ_succ] at h24_2
  have h24_3 := hcc (![0, 0, 1, 0, 1] : Exponents 5) (Fin.cast c52_br.symm 3)
  rw [c52_sum] at h24_3; simp [c52_zk, c52_Z, Fin.prod_univ_succ] at h24_3
  have h24_4 := hcc (![0, 0, 1, 0, 1] : Exponents 5) (Fin.cast c52_br.symm 4)
  rw [c52_sum] at h24_4; simp [c52_zk, c52_Z, Fin.prod_univ_succ] at h24_4
  have h24_5 := hcc (![0, 0, 1, 0, 1] : Exponents 5) (Fin.cast c52_br.symm 5)
  rw [c52_sum] at h24_5; simp [c52_zk, c52_Z, Fin.prod_univ_succ] at h24_5
  have h24_6 := hcc (![0, 0, 1, 0, 1] : Exponents 5) (Fin.cast c52_br.symm 6)
  rw [c52_sum] at h24_6; simp [c52_zk, c52_Z, Fin.prod_univ_succ] at h24_6
  have h24_7 := hcc (![0, 0, 1, 0, 1] : Exponents 5) (Fin.cast c52_br.symm 7)
  rw [c52_sum] at h24_7; simp [c52_zk, c52_Z, Fin.prod_univ_succ] at h24_7
  have h24_8 := hcc (![0, 0, 1, 0, 1] : Exponents 5) (Fin.cast c52_br.symm 8)
  rw [c52_sum] at h24_8; simp [c52_zk, c52_Z, Fin.prod_univ_succ] at h24_8
  have h24_9 := hcc (![0, 0, 1, 0, 1] : Exponents 5) (Fin.cast c52_br.symm 9)
  rw [c52_sum] at h24_9; simp [c52_zk, c52_Z, Fin.prod_univ_succ] at h24_9
  have h24_10 := hcc (![0, 0, 1, 0, 1] : Exponents 5) (Fin.cast c52_br.symm 10)
  rw [c52_sum] at h24_10; simp [c52_zk, c52_Z, Fin.prod_univ_succ] at h24_10
  have h24_11 := hcc (![0, 0, 1, 0, 1] : Exponents 5) (Fin.cast c52_br.symm 11)
  rw [c52_sum] at h24_11; simp [c52_zk, c52_Z, Fin.prod_univ_succ] at h24_11
  have h24_12 := hcc (![0, 0, 1, 0, 1] : Exponents 5) (Fin.cast c52_br.symm 12)
  rw [c52_sum] at h24_12; simp [c52_zk, c52_Z, Fin.prod_univ_succ] at h24_12
  have h24_13 := hcc (![0, 0, 1, 0, 1] : Exponents 5) (Fin.cast c52_br.symm 13)
  rw [c52_sum] at h24_13; simp [c52_zk, c52_Z, Fin.prod_univ_succ] at h24_13
  have h24_14 := hcc (![0, 0, 1, 0, 1] : Exponents 5) (Fin.cast c52_br.symm 14)
  rw [c52_sum] at h24_14; simp [c52_zk, c52_Z, Fin.prod_univ_succ] at h24_14
  have v24_6 : cc (![0, 0, 1, 0, 1] : Exponents 5) (![2, 0, 0, 0, 0] : Exponents 5) = ((1 : ℂ) / 58) := by
    linear_combination ((3 : ℂ) / 29) * h24_0 + ((3 : ℂ) / 29) * h24_1 + (-1 : ℂ) * h24_2 + ((11 : ℂ) / 29) * h24_3 + ((-15 : ℂ) / 29) * h24_4 + ((12 : ℂ) / 29) * h24_5 + ((13 : ℂ) / 29) * h24_6 + ((4 : ℂ) / 29) * h24_7 + ((-1 : ℂ) / 58) * h24_8 + ((37 : ℂ) / 58) * h24_9 + ((-1 : ℂ) / 58) * h24_10 + ((-4 : ℂ) / 29) * h24_11 + ((-11 : ℂ) / 29) * h24_12 + ((17 : ℂ) / 58) * h24_13 + ((-13 : ℂ) / 29) * h24_14
  have v24_7 : cc (![0, 0, 1, 0, 1] : Exponents 5) (![1, 1, 0, 0, 0] : Exponents 5) = ((3 : ℂ) / 29) := by
    linear_combination ((-11 : ℂ) / 29) * h24_0 + ((-11 : ℂ) / 29) * h24_1 + ((8 : ℂ) / 29) * h24_3 + ((-3 : ℂ) / 29) * h24_4 + ((14 : ℂ) / 29) * h24_5 + ((-9 : ℂ) / 29) * h24_6 + ((-5 : ℂ) / 29) * h24_7 + ((26 : ℂ) / 29) * h24_8 + ((-5 : ℂ) / 29) * h24_9 + ((-3 : ℂ) / 29) * h24_10 + ((5 : ℂ) / 29) * h24_11 + ((-8 : ℂ) / 29) * h24_12 + ((-7 : ℂ) / 29) * h24_13 + ((9 : ℂ) / 29) * h24_14
  have v24_8 : cc (![0, 0, 1, 0, 1] : Exponents 5) (![1, 0, 1, 0, 0] : Exponents 5) = ((1 : ℂ) / 29) := by
    linear_combination ((6 : ℂ) / 29) * h24_0 + ((6 : ℂ) / 29) * h24_1 + (1 : ℂ) * h24_2 + ((-7 : ℂ) / 29) * h24_3 + ((28 : ℂ) / 29) * h24_4 + ((-34 : ℂ) / 29) * h24_5 + ((-3 : ℂ) / 29) * h24_6 + ((8 : ℂ) / 29) * h24_7 + ((-1 : ℂ) / 29) * h24_8 + ((-21 : ℂ) / 29) * h24_9 + ((-1 : ℂ) / 29) * h24_10 + ((-8 : ℂ) / 29) * h24_11 + ((7 : ℂ) / 29) * h24_12 + ((-12 : ℂ) / 29) * h24_13 + ((3 : ℂ) / 29) * h24_14
  have v24_9 : cc (![0, 0, 1, 0, 1] : Exponents 5) (![1, 0, 0, 1, 0] : Exponents 5) = ((-11 : ℂ) / 29) := by
    linear_combination ((-8 : ℂ) / 29) * h24_0 + ((-8 : ℂ) / 29) * h24_1 + ((-10 : ℂ) / 29) * h24_3 + ((11 : ℂ) / 29) * h24_4 + ((-3 : ℂ) / 29) * h24_5 + ((4 : ℂ) / 29) * h24_6 + ((-1 : ℂ) / 29) * h24_7 + ((11 : ℂ) / 29) * h24_8 + ((-1 : ℂ) / 29) * h24_9 + ((11 : ℂ) / 29) * h24_10 + ((1 : ℂ) / 29) * h24_11 + ((10 : ℂ) / 29) * h24_12 + ((-13 : ℂ) / 29) * h24_13 + ((-4 : ℂ) / 29) * h24_14
  have v24_10 : cc (![0, 0, 1, 0, 1] : Exponents 5) (![1, 0, 0, 0, 1] : Exponents 5) = ((19 : ℂ) / 29) := by
    linear_combination ((-2 : ℂ) / 29) * h24_0 + ((-2 : ℂ) / 29) * h24_1 + ((-17 : ℂ) / 29) * h24_3 + ((-19 : ℂ) / 29) * h24_4 + ((21 : ℂ) / 29) * h24_5 + ((1 : ℂ) / 29) * h24_6 + ((7 : ℂ) / 29) * h24_7 + ((10 : ℂ) / 29) * h24_8 + ((7 : ℂ) / 29) * h24_9 + ((10 : ℂ) / 29) * h24_10 + ((-7 : ℂ) / 29) * h24_11 + ((-12 : ℂ) / 29) * h24_12 + ((4 : ℂ) / 29) * h24_13 + ((-1 : ℂ) / 29) * h24_14
  have v24_11 : cc (![0, 0, 1, 0, 1] : Exponents 5) (![0, 2, 0, 0, 0] : Exponents 5) = ((77 : ℂ) / 58) := by
    linear_combination ((-1 : ℂ) / 29) * h24_0 + ((27 : ℂ) / 58) * h24_1 + (1 : ℂ) * h24_2 + ((-17 : ℂ) / 58) * h24_3 + ((-19 : ℂ) / 58) * h24_4 + ((-37 : ℂ) / 58) * h24_5 + ((-57 : ℂ) / 58) * h24_6 + ((7 : ℂ) / 58) * h24_7 + ((-19 : ℂ) / 58) * h24_8 + ((7 : ℂ) / 58) * h24_9 + ((5 : ℂ) / 29) * h24_10 + ((-7 : ℂ) / 58) * h24_11 + ((-6 : ℂ) / 29) * h24_12 + ((33 : ℂ) / 58) * h24_13 + ((14 : ℂ) / 29) * h24_14
  have v24_12 : cc (![0, 0, 1, 0, 1] : Exponents 5) (![0, 1, 1, 0, 0] : Exponents 5) = ((-42 : ℂ) / 29) := by
    linear_combination ((-11 : ℂ) / 58) * h24_0 + ((-51 : ℂ) / 116) * h24_1 + (-1 : ℂ) * h24_2 + ((37 : ℂ) / 58) * h24_3 + ((13 : ℂ) / 29) * h24_4 + ((7 : ℂ) / 29) * h24_5 + ((127 : ℂ) / 116) * h24_6 + ((-5 : ℂ) / 58) * h24_7 + ((13 : ℂ) / 29) * h24_8 + ((-5 : ℂ) / 58) * h24_9 + ((-16 : ℂ) / 29) * h24_10 + ((-12 : ℂ) / 29) * h24_11 + ((71 : ℂ) / 116) * h24_12 + ((-18 : ℂ) / 29) * h24_13 + ((-11 : ℂ) / 116) * h24_14
  have v24_13 : cc (![0, 0, 1, 0, 1] : Exponents 5) (![0, 1, 0, 1, 0] : Exponents 5) = ((15 : ℂ) / 29) := by
    linear_combination ((3 : ℂ) / 29) * h24_0 + ((35 : ℂ) / 58) * h24_1 + ((-18 : ℂ) / 29) * h24_3 + ((-15 : ℂ) / 29) * h24_4 + ((12 : ℂ) / 29) * h24_5 + ((-3 : ℂ) / 58) * h24_6 + ((4 : ℂ) / 29) * h24_7 + ((-15 : ℂ) / 29) * h24_8 + ((4 : ℂ) / 29) * h24_9 + ((14 : ℂ) / 29) * h24_10 + ((-4 : ℂ) / 29) * h24_11 + ((-51 : ℂ) / 58) * h24_12 + ((23 : ℂ) / 29) * h24_13 + ((3 : ℂ) / 58) * h24_14
  have v24_14 : cc (![0, 0, 1, 0, 1] : Exponents 5) (![0, 1, 0, 0, 1] : Exponents 5) = ((14 : ℂ) / 29) := by
    linear_combination ((-3 : ℂ) / 29) * h24_0 + ((-3 : ℂ) / 29) * h24_1 + ((18 : ℂ) / 29) * h24_3 + ((15 : ℂ) / 29) * h24_4 + ((-12 : ℂ) / 29) * h24_5 + ((-13 : ℂ) / 29) * h24_6 + ((-4 : ℂ) / 29) * h24_7 + ((15 : ℂ) / 29) * h24_8 + ((-4 : ℂ) / 29) * h24_9 + ((-14 : ℂ) / 29) * h24_10 + ((4 : ℂ) / 29) * h24_11 + ((11 : ℂ) / 29) * h24_12 + ((-23 : ℂ) / 29) * h24_13 + ((13 : ℂ) / 29) * h24_14
  have a2_0 := ha 2 0
  simp [Fin.sum_univ_succ, c52_p, c52_zk, c52_Z, Fin.prod_univ_succ, Fin.castLE] at a2_0
  have a2_1 := ha 2 1
  simp [Fin.sum_univ_succ, c52_p, c52_zk, c52_Z, Fin.prod_univ_succ, Fin.castLE] at a2_1
  have a2_2 := ha 2 2
  simp [Fin.sum_univ_succ, c52_p, c52_zk, c52_Z, Fin.prod_univ_succ, Fin.castLE] at a2_2
  have av2_1 : a 2 1 = ((1 : ℂ) / 2) := by
    linear_combination (1 : ℂ) * a2_0 + ((-1 : ℂ) / 2) * a2_1 + ((-1 : ℂ) / 2) * a2_2
  have av2_2 : a 2 2 = ((1 : ℂ) / 2) := by
    linear_combination ((1 : ℂ) / 2) * a2_1 + ((-1 : ℂ) / 2) * a2_2
  have a3_0 := ha 3 0
  simp [Fin.sum_univ_succ, c52_p, c52_zk, c52_Z, Fin.prod_univ_succ, Fin.castLE] at a3_0
  have a3_1 := ha 3 1
  simp [Fin.sum_univ_succ, c52_p, c52_zk, c52_Z, Fin.prod_univ_succ, Fin.castLE] at a3_1
  have a3_2 := ha 3 2
  simp [Fin.sum_univ_succ, c52_p, c52_zk, c52_Z, Fin.prod_univ_succ, Fin.castLE] at a3_2
  have av3_1 : a 3 1 = (-2 : ℂ) := by
    linear_combination (1 : ℂ) * a3_0 + ((-1 : ℂ) / 2) * a3_1 + ((-1 : ℂ) / 2) * a3_2
  have av3_2 : a 3 2 = (0 : ℂ) := by
    linear_combination ((1 : ℂ) / 2) * a3_1 + ((-1 : ℂ) / 2) * a3_2
  have a4_0 := ha 4 0
  simp [Fin.sum_univ_succ, c52_p, c52_zk, c52_Z, Fin.prod_univ_succ, Fin.castLE] at a4_0
  have a4_1 := ha 4 1
  simp [Fin.sum_univ_succ, c52_p, c52_zk, c52_Z, Fin.prod_univ_succ, Fin.castLE] at a4_1
  have a4_2 := ha 4 2
  simp [Fin.sum_univ_succ, c52_p, c52_zk, c52_Z, Fin.prod_univ_succ, Fin.castLE] at a4_2
  have av4_1 : a 4 1 = (-1 : ℂ) := by
    linear_combination (1 : ℂ) * a4_0 + ((-1 : ℂ) / 2) * a4_1 + ((-1 : ℂ) / 2) * a4_2
  have av4_2 : a 4 2 = (0 : ℂ) := by
    linear_combination ((1 : ℂ) / 2) * a4_1 + ((-1 : ℂ) / 2) * a4_2
  have g0 := hA (![0, 2, 0, 0, 1] : Exponents 5) 2 (by decide) (by decide) (by decide)
  simp [Fin.sum_univ_succ, c52_ve0, c52_ve1, c52_ve2, c52_ve3, c52_ve4, Fin.castLE, av2_1, av2_2] at g0
  have g1 := hA (![0, 2, 0, 0, 1] : Exponents 5) 3 (by decide) (by decide) (by decide)
  simp [Fin.sum_univ_succ, c52_ve0, c52_ve1, c52_ve2, c52_ve3, c52_ve4, Fin.castLE, av3_1, av3_2] at g1
  have g2 := hA (![0, 2, 0, 0, 1] : Exponents 5) 4 (by decide) (by decide) (by decide)
  simp [Fin.sum_univ_succ, c52_ve0, c52_ve1, c52_ve2, c52_ve3, c52_ve4, Fin.castLE, av4_1, av4_2] at g2
  have g3 := hA (![0, 2, 0, 1, 0] : Exponents 5) 2 (by decide) (by decide) (by decide)
  simp [Fin.sum_univ_succ, c52_ve0, c52_ve1, c52_ve2, c52_ve3, c52_ve4, Fin.castLE, av2_1, av2_2] at g3
  have g4 := hA (![0, 2, 0, 1, 0] : Exponents 5) 3 (by decide) (by decide) (by decide)
  simp [Fin.sum_univ_succ, c52_ve0, c52_ve1, c52_ve2, c52_ve3, c52_ve4, Fin.castLE, av3_1, av3_2] at g4
  have g5 := hA (![0, 2, 0, 1, 0] : Exponents 5) 4 (by decide) (by decide) (by decide)
  simp [Fin.sum_univ_succ, c52_ve0, c52_ve1, c52_ve2, c52_ve3, c52_ve4, Fin.castLE, av4_1, av4_2] at g5
  have g6 := hA (![0, 2, 1, 0, 0] : Exponents 5) 2 (by decide) (by decide) (by decide)
  simp [Fin.sum_univ_succ, c52_ve0, c52_ve1, c52_ve2, c52_ve3, c52_ve4, Fin.castLE, av2_1, av2_2] at g6
  have g7 := hA (![0, 2, 1, 0, 0] : Exponents 5) 3 (by decide) (by decide) (by decide)
  simp [Fin.sum_univ_succ, c52_ve0, c52_ve1, c52_ve2, c52_ve3, c52_ve4, Fin.castLE, av3_1, av3_2] at g7
  have g8 := hA (![0, 2, 1, 0, 0] : Exponents 5) 4 (by decide) (by decide) (by decide)
  simp [Fin.sum_univ_succ, c52_ve0, c52_ve1, c52_ve2, c52_ve3, c52_ve4, Fin.castLE, av4_1, av4_2] at g8
  have g9 := hA (![0, 3, 0, 0, 0] : Exponents 5) 2 (by decide) (by decide) (by decide)
  simp [Fin.sum_univ_succ, c52_ve0, c52_ve1, c52_ve2, c52_ve3, c52_ve4, Fin.castLE, av2_1, av2_2] at g9
  have g10 := hA (![0, 3, 0, 0, 0] : Exponents 5) 3 (by decide) (by decide) (by decide)
  simp [Fin.sum_univ_succ, c52_ve0, c52_ve1, c52_ve2, c52_ve3, c52_ve4, Fin.castLE, av3_1, av3_2] at g10
  have g11 := hA (![1, 1, 0, 0, 1] : Exponents 5) 2 (by decide) (by decide) (by decide)
  simp [Fin.sum_univ_succ, c52_ve0, c52_ve1, c52_ve2, c52_ve3, c52_ve4, Fin.castLE, av2_1, av2_2] at g11
  have g12 := hA (![1, 1, 0, 0, 1] : Exponents 5) 3 (by decide) (by decide) (by decide)
  simp [Fin.sum_univ_succ, c52_ve0, c52_ve1, c52_ve2, c52_ve3, c52_ve4, Fin.castLE, av3_1, av3_2] at g12
  have g13 := hA (![1, 1, 0, 0, 1] : Exponents 5) 4 (by decide) (by decide) (by decide)
  simp [Fin.sum_univ_succ, c52_ve0, c52_ve1, c52_ve2, c52_ve3, c52_ve4, Fin.castLE, av4_1, av4_2] at g13
  have g14 := hA (![1, 1, 0, 1, 0] : Exponents 5) 2 (by decide) (by decide) (by decide)
  simp [Fin.sum_univ_succ, c52_ve0, c52_ve1, c52_ve2, c52_ve3, c52_ve4, Fin.castLE, av2_1, av2_2] at g14
  have g15 := hA (![1, 1, 0, 1, 0] : Exponents 5) 3 (by decide) (by decide) (by decide)
  simp [Fin.sum_univ_succ, c52_ve0, c52_ve1, c52_ve2, c52_ve3, c52_ve4, Fin.castLE, av3_1, av3_2] at g15
  have g16 := hA (![1, 1, 0, 1, 0] : Exponents 5) 4 (by decide) (by decide) (by decide)
  simp [Fin.sum_univ_succ, c52_ve0, c52_ve1, c52_ve2, c52_ve3, c52_ve4, Fin.castLE, av4_1, av4_2] at g16
  have g17 := hA (![1, 1, 1, 0, 0] : Exponents 5) 2 (by decide) (by decide) (by decide)
  simp [Fin.sum_univ_succ, c52_ve0, c52_ve1, c52_ve2, c52_ve3, c52_ve4, Fin.castLE, av2_1, av2_2] at g17
  have g18 := hA (![1, 1, 1, 0, 0] : Exponents 5) 3 (by decide) (by decide) (by decide)
  simp [Fin.sum_univ_succ, c52_ve0, c52_ve1, c52_ve2, c52_ve3, c52_ve4, Fin.castLE, av3_1, av3_2] at g18
  have g19 := hA (![1, 2, 0, 0, 0] : Exponents 5) 2 (by decide) (by decide) (by decide)
  simp [Fin.sum_univ_succ, c52_ve0, c52_ve1, c52_ve2, c52_ve3, c52_ve4, Fin.castLE, av2_1, av2_2] at g19
  have g20 := hA (![2, 0, 0, 0, 1] : Exponents 5) 2 (by decide) (by decide) (by decide)
  simp [Fin.sum_univ_succ, c52_ve0, c52_ve1, c52_ve2, c52_ve3, c52_ve4, Fin.castLE, av2_1, av2_2] at g20
  have g21 := hA (![2, 0, 0, 0, 1] : Exponents 5) 3 (by decide) (by decide) (by decide)
  simp [Fin.sum_univ_succ, c52_ve0, c52_ve1, c52_ve2, c52_ve3, c52_ve4, Fin.castLE, av3_1, av3_2] at g21
  have g22 := hA (![2, 0, 0, 0, 1] : Exponents 5) 4 (by decide) (by decide) (by decide)
  simp [Fin.sum_univ_succ, c52_ve0, c52_ve1, c52_ve2, c52_ve3, c52_ve4, Fin.castLE, av4_1, av4_2] at g22
  have g23 := hA (![2, 0, 0, 1, 0] : Exponents 5) 2 (by decide) (by decide) (by decide)
  simp [Fin.sum_univ_succ, c52_ve0, c52_ve1, c52_ve2, c52_ve3, c52_ve4, Fin.castLE, av2_1, av2_2] at g23
  have g24 := hA (![2, 0, 0, 1, 0] : Exponents 5) 3 (by decide) (by decide) (by decide)
  simp [Fin.sum_univ_succ, c52_ve0, c52_ve1, c52_ve2, c52_ve3, c52_ve4, Fin.castLE, av3_1, av3_2] at g24
  have g25 := hA (![2, 0, 0, 1, 0] : Exponents 5) 4 (by decide) (by decide) (by decide)
  simp [Fin.sum_univ_succ, c52_ve0, c52_ve1, c52_ve2, c52_ve3, c52_ve4, Fin.castLE, av4_1, av4_2] at g25
  have g26 := hA (![2, 0, 1, 0, 0] : Exponents 5) 2 (by decide) (by decide) (by decide)
  simp [Fin.sum_univ_succ, c52_ve0, c52_ve1, c52_ve2, c52_ve3, c52_ve4, Fin.castLE, av2_1, av2_2] at g26
  have g27 := hA (![2, 0, 1, 0, 0] : Exponents 5) 3 (by decide) (by decide) (by decide)
  simp [Fin.sum_univ_succ, c52_ve0, c52_ve1, c52_ve2, c52_ve3, c52_ve4, Fin.castLE, av3_1, av3_2] at g27
  have g28 := hA (![2, 1, 0, 0, 0] : Exponents 5) 2 (by decide) (by decide) (by decide)
  simp [Fin.sum_univ_succ, c52_ve0, c52_ve1, c52_ve2, c52_ve3, c52_ve4, Fin.castLE, av2_1, av2_2] at g28
  have g29 := hA (![3, 0, 0, 0, 0] : Exponents 5) 2 (by decide) (by decide) (by decide)
  simp [Fin.sum_univ_succ, c52_ve0, c52_ve1, c52_ve2, c52_ve3, c52_ve4, Fin.castLE, av2_1, av2_2] at g29
  have g30 := hB (![0, 2, 0, 0, 0] : Exponents 5) (![0, 0, 2, 0, 0] : Exponents 5) (by decide) (by decide) (by decide) (by decide)
  rw [c52_sum] at g30; simp [degree, Fin.sum_univ_succ, v22_6, v22_7, v22_8, v22_9, v22_10, v22_11, v22_12, v22_13, v22_14] at g30
  have g31 := hB (![0, 2, 0, 0, 0] : Exponents 5) (![0, 0, 1, 1, 0] : Exponents 5) (by decide) (by decide) (by decide) (by decide)
  rw [c52_sum] at g31; simp [degree, Fin.sum_univ_succ, v23_6, v23_7, v23_8, v23_9, v23_10, v23_11, v23_12, v23_13, v23_14] at g31
  have g32 := hB (![0, 2, 0, 0, 0] : Exponents 5) (![0, 0, 1, 0, 1] : Exponents 5) (by decide) (by decide) (by decide) (by decide)
  rw [c52_sum] at g32; simp [degree, Fin.sum_univ_succ, v24_6, v24_7, v24_8, v24_9, v24_10, v24_11, v24_12, v24_13, v24_14] at g32
  have g33 := hB (![1, 1, 0, 0, 0] : Exponents 5) (![0, 0, 2, 0, 0] : Exponents 5) (by decide) (by decide) (by decide) (by decide)
  rw [c52_sum] at g33; simp [degree, Fin.sum_univ_succ, v22_6, v22_7, v22_8, v22_9, v22_10, v22_11, v22_12, v22_13, v22_14] at g33
  have g34 := hB (![2, 0, 0, 0, 0] : Exponents 5) (![0, 0, 2, 0, 0] : Exponents 5) (by decide) (by decide) (by decide) (by decide)
  rw [c52_sum] at g34; simp [degree, Fin.sum_univ_succ, v22_6, v22_7, v22_8, v22_9, v22_10, v22_11, v22_12, v22_13, v22_14] at g34
  have w0 : u (![0, 2, 0, 0, 2] : Exponents 5) = 0 := by
    linear_combination ((186 : ℂ) / 17) * g0 + ((101 : ℂ) / 68) * g1 + (1 : ℂ) * g2 + ((-71 : ℂ) / 34) * g3 + ((-101 : ℂ) / 68) * g5 + ((61 : ℂ) / 17) * g6 + ((353 : ℂ) / 34) * g7 + ((-309 : ℂ) / 34) * g8 + ((-67 : ℂ) / 34) * g9 + ((-389 : ℂ) / 68) * g10 + ((-309 : ℂ) / 34) * g19 + ((-61 : ℂ) / 17) * g30 + ((-141 : ℂ) / 17) * g31 + ((-63 : ℂ) / 34) * g32
  have w1 : u (![0, 2, 0, 1, 1] : Exponents 5) = 0 := by
    linear_combination ((372 : ℂ) / 17) * g0 + ((135 : ℂ) / 34) * g1 + ((-71 : ℂ) / 17) * g3 + ((-101 : ℂ) / 34) * g5 + ((122 : ℂ) / 17) * g6 + ((353 : ℂ) / 17) * g7 + ((-309 : ℂ) / 17) * g8 + ((-67 : ℂ) / 17) * g9 + ((-389 : ℂ) / 34) * g10 + ((-309 : ℂ) / 17) * g19 + ((-122 : ℂ) / 17) * g30 + ((-282 : ℂ) / 17) * g31 + ((-63 : ℂ) / 17) * g32
  have w2 : u (![0, 2, 0, 2, 0] : Exponents 5) = 0 := by
    linear_combination ((744 : ℂ) / 17) * g0 + ((135 : ℂ) / 17) * g1 + ((-142 : ℂ) / 17) * g3 + (1 : ℂ) * g4 + ((-135 : ℂ) / 17) * g5 + ((244 : ℂ) / 17) * g6 + ((706 : ℂ) / 17) * g7 + ((-618 : ℂ) / 17) * g8 + ((-134 : ℂ) / 17) * g9 + ((-389 : ℂ) / 17) * g10 + ((-618 : ℂ) / 17) * g19 + ((-244 : ℂ) / 17) * g30 + ((-564 : ℂ) / 17) * g31 + ((-126 : ℂ) / 17) * g32
  have w3 : u (![0, 2, 1, 0, 1] : Exponents 5) = 0 := by
    linear_combination ((-113 : ℂ) / 17) * g0 + ((-175 : ℂ) / 136) * g1 + ((121 : ℂ) / 68) * g3 + ((175 : ℂ) / 136) * g5 + ((-69 : ℂ) / 34) * g6 + ((-479 : ℂ) / 68) * g7 + ((461 : ℂ) / 68) * g8 + ((107 : ℂ) / 68) * g9 + ((503 : ℂ) / 136) * g10 + ((393 : ℂ) / 68) * g19 + ((69 : ℂ) / 34) * g30 + ((179 : ℂ) / 34) * g31 + ((59 : ℂ) / 68) * g32
  have w4 : u (![0, 2, 1, 1, 0] : Exponents 5) = 0 := by
    linear_combination ((-226 : ℂ) / 17) * g0 + ((-175 : ℂ) / 68) * g1 + ((121 : ℂ) / 34) * g3 + ((175 : ℂ) / 68) * g5 + ((-69 : ℂ) / 17) * g6 + ((-445 : ℂ) / 34) * g7 + ((393 : ℂ) / 34) * g8 + ((107 : ℂ) / 34) * g9 + ((503 : ℂ) / 68) * g10 + ((393 : ℂ) / 34) * g19 + ((69 : ℂ) / 17) * g30 + ((179 : ℂ) / 17) * g31 + ((59 : ℂ) / 34) * g32
  have w5 : u (![0, 2, 2, 0, 0] : Exponents 5) = 0 := by
    linear_combination (3 : ℂ) * g0 + ((5 : ℂ) / 8) * g1 + ((-3 : ℂ) / 4) * g3 + ((-5 : ℂ) / 8) * g5 + ((3 : ℂ) / 2) * g6 + ((13 : ℂ) / 4) * g7 + ((-11 : ℂ) / 4) * g8 + ((-1 : ℂ) / 4) * g9 + ((-13 : ℂ) / 8) * g10 + ((-11 : ℂ) / 4) * g19 + ((-1 : ℂ) / 2) * g30 + ((-5 : ℂ) / 2) * g31 + ((-1 : ℂ) / 4) * g32
  have w6 : u (![0, 3, 0, 0, 1] : Exponents 5) = 0 := by
    linear_combination ((-74 : ℂ) / 17) * g0 + ((-37 : ℂ) / 34) * g1 + ((25 : ℂ) / 17) * g3 + ((37 : ℂ) / 34) * g5 + ((-8 : ℂ) / 17) * g6 + ((-63 : ℂ) / 17) * g7 + ((76 : ℂ) / 17) * g8 + ((20 : ℂ) / 17) * g9 + ((57 : ℂ) / 34) * g10 + ((42 : ℂ) / 17) * g19 + ((8 : ℂ) / 17) * g30 + ((38 : ℂ) / 17) * g31 + ((-2 : ℂ) / 17) * g32
  have w7 : u (![0, 3, 0, 1, 0] : Exponents 5) = 0 := by
    linear_combination ((-80 : ℂ) / 17) * g0 + ((-20 : ℂ) / 17) * g1 + ((16 : ℂ) / 17) * g3 + ((20 : ℂ) / 17) * g5 + ((-16 : ℂ) / 17) * g6 + ((-92 : ℂ) / 17) * g7 + ((84 : ℂ) / 17) * g8 + ((40 : ℂ) / 17) * g9 + ((57 : ℂ) / 17) * g10 + ((84 : ℂ) / 17) * g19 + ((16 : ℂ) / 17) * g30 + ((76 : ℂ) / 17) * g31 + ((-4 : ℂ) / 17) * g32
  have w8 : u (![0, 3, 1, 0, 0] : Exponents 5) = 0 := by
    linear_combination ((-11 : ℂ) / 17) * g0 + ((-5 : ℂ) / 136) * g1 + ((19 : ℂ) / 68) * g3 + ((5 : ℂ) / 136) * g5 + ((-35 : ℂ) / 34) * g6 + ((-37 : ℂ) / 68) * g7 + ((19 : ℂ) / 68) * g8 + ((73 : ℂ) / 68) * g9 + ((61 : ℂ) / 136) * g10 + ((19 : ℂ) / 68) * g19 + ((35 : ℂ) / 34) * g30 + ((9 : ℂ) / 34) * g31 + ((25 : ℂ) / 68) * g32
  have w9 : u (![0, 4, 0, 0, 0] : Exponents 5) = 0 := by
    linear_combination ((-62 : ℂ) / 17) * g0 + ((-45 : ℂ) / 68) * g1 + ((35 : ℂ) / 34) * g3 + ((45 : ℂ) / 68) * g5 + ((-43 : ℂ) / 17) * g6 + ((-129 : ℂ) / 34) * g7 + ((103 : ℂ) / 34) * g8 + ((45 : ℂ) / 34) * g9 + ((141 : ℂ) / 68) * g10 + ((103 : ℂ) / 34) * g19 + ((43 : ℂ) / 17) * g30 + ((47 : ℂ) / 17) * g31 + ((21 : ℂ) / 34) * g32
  have w10 : u (![1, 1, 0, 0, 2] : Exponents 5) = 0 := by
    linear_combination ((-120 : ℂ) / 17) * g0 + ((-30 : ℂ) / 17) * g1 + ((7 : ℂ) / 17) * g3 + ((30 : ℂ) / 17) * g5 + ((-24 : ℂ) / 17) * g6 + ((-121 : ℂ) / 17) * g7 + ((126 : ℂ) / 17) * g8 + ((60 : ℂ) / 17) * g9 + ((103 : ℂ) / 34) * g10 + ((-1 : ℂ) / 2) * g12 + (1 : ℂ) * g13 + (1 : ℂ) * g14 + ((1 : ℂ) / 2) * g16 + (-4 : ℂ) * g17 + (-1 : ℂ) * g18 + ((126 : ℂ) / 17) * g19 + ((24 : ℂ) / 17) * g30 + ((114 : ℂ) / 17) * g31 + ((-6 : ℂ) / 17) * g32 + (4 : ℂ) * g33
  have w11 : u (![1, 1, 0, 1, 1] : Exponents 5) = 0 := by
    linear_combination ((-240 : ℂ) / 17) * g0 + ((-60 : ℂ) / 17) * g1 + ((14 : ℂ) / 17) * g3 + ((60 : ℂ) / 17) * g5 + ((-48 : ℂ) / 17) * g6 + ((-242 : ℂ) / 17) * g7 + ((252 : ℂ) / 17) * g8 + ((120 : ℂ) / 17) * g9 + ((103 : ℂ) / 17) * g10 + (2 : ℂ) * g14 + (1 : ℂ) * g16 + (-8 : ℂ) * g17 + (-2 : ℂ) * g18 + ((252 : ℂ) / 17) * g19 + ((48 : ℂ) / 17) * g30 + ((228 : ℂ) / 17) * g31 + ((-12 : ℂ) / 17) * g32 + (8 : ℂ) * g33
  have w12 : u (![1, 1, 0, 2, 0] : Exponents 5) = 0 := by
    linear_combination ((-480 : ℂ) / 17) * g0 + ((-120 : ℂ) / 17) * g1 + ((28 : ℂ) / 17) * g3 + ((120 : ℂ) / 17) * g5 + ((-96 : ℂ) / 17) * g6 + ((-484 : ℂ) / 17) * g7 + ((504 : ℂ) / 17) * g8 + ((240 : ℂ) / 17) * g9 + ((206 : ℂ) / 17) * g10 + (4 : ℂ) * g14 + (1 : ℂ) * g15 + (-16 : ℂ) * g17 + (-4 : ℂ) * g18 + ((504 : ℂ) / 17) * g19 + ((96 : ℂ) / 17) * g30 + ((456 : ℂ) / 17) * g31 + ((-24 : ℂ) / 17) * g32 + (16 : ℂ) * g33
  have w13 : u (![1, 1, 1, 0, 1] : Exponents 5) = 0 := by
    linear_combination ((-33 : ℂ) / 17) * g0 + ((19 : ℂ) / 136) * g1 + ((57 : ℂ) / 68) * g3 + ((-19 : ℂ) / 136) * g5 + ((-37 : ℂ) / 34) * g6 + ((-111 : ℂ) / 68) * g7 + ((57 : ℂ) / 68) * g8 + ((-53 : ℂ) / 68) * g9 + ((183 : ℂ) / 136) * g10 + (1 : ℂ) * g11 + ((1 : ℂ) / 4) * g12 + ((-1 : ℂ) / 2) * g14 + ((-1 : ℂ) / 4) * g16 + (2 : ℂ) * g17 + ((1 : ℂ) / 2) * g18 + ((57 : ℂ) / 68) * g19 + ((37 : ℂ) / 34) * g30 + ((27 : ℂ) / 34) * g31 + ((75 : ℂ) / 68) * g32 + (-2 : ℂ) * g33
  have w14 : u (![1, 1, 1, 1, 0] : Exponents 5) = 0 := by
    linear_combination ((-66 : ℂ) / 17) * g0 + ((-15 : ℂ) / 68) * g1 + ((57 : ℂ) / 34) * g3 + ((15 : ℂ) / 68) * g5 + ((-37 : ℂ) / 17) * g6 + ((-111 : ℂ) / 34) * g7 + ((57 : ℂ) / 34) * g8 + ((-53 : ℂ) / 34) * g9 + ((183 : ℂ) / 68) * g10 + (4 : ℂ) * g17 + (1 : ℂ) * g18 + ((57 : ℂ) / 34) * g19 + ((37 : ℂ) / 17) * g30 + ((27 : ℂ) / 17) * g31 + ((75 : ℂ) / 34) * g32 + (-4 : ℂ) * g33
  have w15 : u (![1, 1, 2, 0, 0] : Exponents 5) = 0 := by
    linear_combination ((73 : ℂ) / 17) * g0 + ((95 : ℂ) / 136) * g1 + ((-89 : ℂ) / 68) * g3 + ((-95 : ℂ) / 136) * g5 + ((53 : ℂ) / 34) * g6 + ((295 : ℂ) / 68) * g7 + ((-225 : ℂ) / 68) * g8 + ((-27 : ℂ) / 68) * g9 + ((-343 : ℂ) / 136) * g10 + ((-225 : ℂ) / 68) * g19 + ((-53 : ℂ) / 34) * g30 + ((-103 : ℂ) / 34) * g31 + ((-67 : ℂ) / 68) * g32 + (1 : ℂ) * g33
  have w16 : u (![1, 2, 0, 0, 1] : Exponents 5) = 0 := by
    linear_combination ((-186 : ℂ) / 17) * g0 + ((-101 : ℂ) / 68) * g1 + ((71 : ℂ) / 34) * g3 + ((101 : ℂ) / 68) * g5 + ((-61 : ℂ) / 17) * g6 + ((-353 : ℂ) / 34) * g7 + ((309 : ℂ) / 34) * g8 + ((67 : ℂ) / 34) * g9 + ((389 : ℂ) / 68) * g10 + ((309 : ℂ) / 34) * g19 + ((61 : ℂ) / 17) * g30 + ((141 : ℂ) / 17) * g31 + ((63 : ℂ) / 34) * g32
  have w17 : u (![1, 2, 0, 1, 0] : Exponents 5) = 0 := by
    linear_combination ((-372 : ℂ) / 17) * g0 + ((-135 : ℂ) / 34) * g1 + ((71 : ℂ) / 17) * g3 + ((135 : ℂ) / 34) * g5 + ((-122 : ℂ) / 17) * g6 + ((-353 : ℂ) / 17) * g7 + ((309 : ℂ) / 17) * g8 + ((67 : ℂ) / 17) * g9 + ((389 : ℂ) / 34) * g10 + ((309 : ℂ) / 17) * g19 + ((122 : ℂ) / 17) * g30 + ((282 : ℂ) / 17) * g31 + ((63 : ℂ) / 17) * g32
  have w18 : u (![1, 2, 1, 0, 0] : Exponents 5) = 0 := by
    linear_combination ((113 : ℂ) / 17) * g0 + ((175 : ℂ) / 136) * g1 + ((-121 : ℂ) / 68) * g3 + ((-175 : ℂ) / 136) * g5 + ((69 : ℂ) / 34) * g6 + ((479 : ℂ) / 68) * g7 + ((-393 : ℂ) / 68) * g8 + ((-107 : ℂ) / 68) * g9 + ((-503 : ℂ) / 136) * g10 + ((-393 : ℂ) / 68) * g19 + ((-69 : ℂ) / 34) * g30 + ((-179 : ℂ) / 34) * g31 + ((-59 : ℂ) / 68) * g32
  have w19 : u (![1, 3, 0, 0, 0] : Exponents 5) = 0 := by
    linear_combination ((40 : ℂ) / 17) * g0 + ((10 : ℂ) / 17) * g1 + ((-8 : ℂ) / 17) * g3 + ((-10 : ℂ) / 17) * g5 + ((8 : ℂ) / 17) * g6 + ((46 : ℂ) / 17) * g7 + ((-42 : ℂ) / 17) * g8 + ((-20 : ℂ) / 17) * g9 + ((-20 : ℂ) / 17) * g10 + ((-42 : ℂ) / 17) * g19 + ((-8 : ℂ) / 17) * g30 + ((-38 : ℂ) / 17) * g31 + ((2 : ℂ) / 17) * g32
  have w20 : u (![2, 0, 0, 0, 2] : Exponents 5) = 0 := by
    linear_combination ((-558 : ℂ) / 17) * g0 + ((-405 : ℂ) / 68) * g1 + ((349 : ℂ) / 34) * g3 + ((405 : ℂ) / 68) * g5 + ((-183 : ℂ) / 17) * g6 + ((-1195 : ℂ) / 34) * g7 + ((927 : ℂ) / 34) * g8 + ((201 : ℂ) / 34) * g9 + ((1303 : ℂ) / 68) * g10 + (-1 : ℂ) * g14 + (1 : ℂ) * g18 + ((1199 : ℂ) / 34) * g19 + ((-1 : ℂ) / 2) * g21 + (1 : ℂ) * g22 + (1 : ℂ) * g23 + ((1 : ℂ) / 2) * g25 + (-4 : ℂ) * g26 + (-1 : ℂ) * g27 + ((183 : ℂ) / 17) * g30 + ((423 : ℂ) / 17) * g31 + ((189 : ℂ) / 34) * g32 + (4 : ℂ) * g34
  have w21 : u (![2, 0, 0, 1, 1] : Exponents 5) = 0 := by
    linear_combination ((-1116 : ℂ) / 17) * g0 + ((-405 : ℂ) / 34) * g1 + ((349 : ℂ) / 17) * g3 + ((405 : ℂ) / 34) * g5 + ((-366 : ℂ) / 17) * g6 + ((-1195 : ℂ) / 17) * g7 + ((927 : ℂ) / 17) * g8 + ((201 : ℂ) / 17) * g9 + ((1303 : ℂ) / 34) * g10 + (-2 : ℂ) * g14 + (2 : ℂ) * g18 + ((1199 : ℂ) / 17) * g19 + (2 : ℂ) * g23 + (1 : ℂ) * g25 + (-8 : ℂ) * g26 + (-2 : ℂ) * g27 + ((366 : ℂ) / 17) * g30 + ((846 : ℂ) / 17) * g31 + ((189 : ℂ) / 17) * g32 + (8 : ℂ) * g34
  have w22 : u (![2, 0, 0, 2, 0] : Exponents 5) = 0 := by
    linear_combination ((-2232 : ℂ) / 17) * g0 + ((-405 : ℂ) / 17) * g1 + ((698 : ℂ) / 17) * g3 + ((405 : ℂ) / 17) * g5 + ((-732 : ℂ) / 17) * g6 + ((-2390 : ℂ) / 17) * g7 + ((1854 : ℂ) / 17) * g8 + ((402 : ℂ) / 17) * g9 + ((1303 : ℂ) / 17) * g10 + (-4 : ℂ) * g14 + (4 : ℂ) * g18 + ((2398 : ℂ) / 17) * g19 + (4 : ℂ) * g23 + (1 : ℂ) * g24 + (-16 : ℂ) * g26 + (-4 : ℂ) * g27 + ((732 : ℂ) / 17) * g30 + ((1692 : ℂ) / 17) * g31 + ((378 : ℂ) / 17) * g32 + (16 : ℂ) * g34
  have w23 : u (![2, 0, 1, 0, 1] : Exponents 5) = 0 := by
    linear_combination ((339 : ℂ) / 17) * g0 + ((525 : ℂ) / 136) * g1 + ((-363 : ℂ) / 68) * g3 + ((-525 : ℂ) / 136) * g5 + ((207 : ℂ) / 34) * g6 + ((1437 : ℂ) / 68) * g7 + ((-1179 : ℂ) / 68) * g8 + ((-321 : ℂ) / 68) * g9 + ((-1509 : ℂ) / 136) * g10 + ((1 : ℂ) / 4) * g12 + ((-1 : ℂ) / 4) * g16 + (2 : ℂ) * g17 + ((-1451 : ℂ) / 68) * g19 + (1 : ℂ) * g20 + ((1 : ℂ) / 4) * g21 + ((-1 : ℂ) / 2) * g23 + ((-1 : ℂ) / 4) * g25 + (2 : ℂ) * g26 + ((1 : ℂ) / 2) * g27 + ((-207 : ℂ) / 34) * g30 + ((-537 : ℂ) / 34) * g31 + ((-177 : ℂ) / 68) * g32 + (-2 : ℂ) * g33 + (-2 : ℂ) * g34
  have w24 : u (![2, 0, 1, 1, 0] : Exponents 5) = 0 := by
    linear_combination ((678 : ℂ) / 17) * g0 + ((525 : ℂ) / 68) * g1 + ((-363 : ℂ) / 34) * g3 + ((-525 : ℂ) / 68) * g5 + ((207 : ℂ) / 17) * g6 + ((1437 : ℂ) / 34) * g7 + ((-1179 : ℂ) / 34) * g8 + ((-321 : ℂ) / 34) * g9 + ((-1509 : ℂ) / 68) * g10 + (4 : ℂ) * g17 + ((-1451 : ℂ) / 34) * g19 + (4 : ℂ) * g26 + (1 : ℂ) * g27 + ((-207 : ℂ) / 17) * g30 + ((-537 : ℂ) / 17) * g31 + ((-177 : ℂ) / 34) * g32 + (-4 : ℂ) * g33 + (-4 : ℂ) * g34
  have w25 : u (![2, 0, 2, 0, 0] : Exponents 5) = 0 := by
    linear_combination (-9 : ℂ) * g0 + ((-15 : ℂ) / 8) * g1 + ((9 : ℂ) / 4) * g3 + ((15 : ℂ) / 8) * g5 + ((-5 : ℂ) / 2) * g6 + ((-39 : ℂ) / 4) * g7 + ((33 : ℂ) / 4) * g8 + ((11 : ℂ) / 4) * g9 + ((39 : ℂ) / 8) * g10 + (-2 : ℂ) * g17 + ((41 : ℂ) / 4) * g19 + ((5 : ℂ) / 2) * g30 + ((15 : ℂ) / 2) * g31 + ((3 : ℂ) / 4) * g32 + (2 : ℂ) * g33 + (1 : ℂ) * g34
  have w26 : u (![2, 1, 0, 0, 1] : Exponents 5) = 0 := by
    linear_combination ((120 : ℂ) / 17) * g0 + ((30 : ℂ) / 17) * g1 + ((-7 : ℂ) / 17) * g3 + ((-30 : ℂ) / 17) * g5 + ((24 : ℂ) / 17) * g6 + ((121 : ℂ) / 17) * g7 + ((-126 : ℂ) / 17) * g8 + ((-60 : ℂ) / 17) * g9 + ((-103 : ℂ) / 34) * g10 + ((1 : ℂ) / 2) * g12 + (-1 : ℂ) * g14 + ((-1 : ℂ) / 2) * g16 + (4 : ℂ) * g17 + (1 : ℂ) * g18 + ((-126 : ℂ) / 17) * g19 + ((-24 : ℂ) / 17) * g30 + ((-114 : ℂ) / 17) * g31 + ((6 : ℂ) / 17) * g32 + (-4 : ℂ) * g33
  have w27 : u (![2, 1, 0, 1, 0] : Exponents 5) = 0 := by
    linear_combination ((240 : ℂ) / 17) * g0 + ((60 : ℂ) / 17) * g1 + ((-14 : ℂ) / 17) * g3 + ((-60 : ℂ) / 17) * g5 + ((48 : ℂ) / 17) * g6 + ((242 : ℂ) / 17) * g7 + ((-252 : ℂ) / 17) * g8 + ((-120 : ℂ) / 17) * g9 + ((-103 : ℂ) / 17) * g10 + (-2 : ℂ) * g14 + (8 : ℂ) * g17 + (2 : ℂ) * g18 + ((-252 : ℂ) / 17) * g19 + ((-48 : ℂ) / 17) * g30 + ((-228 : ℂ) / 17) * g31 + ((12 : ℂ) / 17) * g32 + (-8 : ℂ) * g33
  have w28 : u (![2, 1, 1, 0, 0] : Exponents 5) = 0 := by
    linear_combination ((33 : ℂ) / 17) * g0 + ((15 : ℂ) / 136) * g1 + ((-57 : ℂ) / 68) * g3 + ((-15 : ℂ) / 136) * g5 + ((37 : ℂ) / 34) * g6 + ((111 : ℂ) / 68) * g7 + ((-57 : ℂ) / 68) * g8 + ((53 : ℂ) / 68) * g9 + ((-183 : ℂ) / 136) * g10 + (-2 : ℂ) * g17 + ((-57 : ℂ) / 68) * g19 + ((-37 : ℂ) / 34) * g30 + ((-27 : ℂ) / 34) * g31 + ((-75 : ℂ) / 68) * g32 + (2 : ℂ) * g33
  have w29 : u (![2, 2, 0, 0, 0] : Exponents 5) = 0 := by
    linear_combination ((186 : ℂ) / 17) * g0 + ((135 : ℂ) / 68) * g1 + ((-105 : ℂ) / 34) * g3 + ((-135 : ℂ) / 68) * g5 + ((61 : ℂ) / 17) * g6 + ((387 : ℂ) / 34) * g7 + ((-309 : ℂ) / 34) * g8 + ((-67 : ℂ) / 34) * g9 + ((-423 : ℂ) / 68) * g10 + ((-377 : ℂ) / 34) * g19 + ((-61 : ℂ) / 17) * g30 + ((-141 : ℂ) / 17) * g31 + ((-63 : ℂ) / 34) * g32
  have w30 : u (![3, 0, 0, 0, 1] : Exponents 5) = 0 := by
    linear_combination ((558 : ℂ) / 17) * g0 + ((405 : ℂ) / 68) * g1 + ((-349 : ℂ) / 34) * g3 + ((-405 : ℂ) / 68) * g5 + ((183 : ℂ) / 17) * g6 + ((1195 : ℂ) / 34) * g7 + ((-927 : ℂ) / 34) * g8 + ((-201 : ℂ) / 34) * g9 + ((-1303 : ℂ) / 68) * g10 + (1 : ℂ) * g14 + (-1 : ℂ) * g18 + ((-1199 : ℂ) / 34) * g19 + ((1 : ℂ) / 2) * g21 + (-1 : ℂ) * g23 + ((-1 : ℂ) / 2) * g25 + (4 : ℂ) * g26 + (1 : ℂ) * g27 + ((-183 : ℂ) / 17) * g30 + ((-423 : ℂ) / 17) * g31 + ((-189 : ℂ) / 34) * g32 + (-4 : ℂ) * g34
  have w31 : u (![3, 0, 0, 1, 0] : Exponents 5) = 0 := by
    linear_combination ((1116 : ℂ) / 17) * g0 + ((405 : ℂ) / 34) * g1 + ((-349 : ℂ) / 17) * g3 + ((-405 : ℂ) / 34) * g5 + ((366 : ℂ) / 17) * g6 + ((1195 : ℂ) / 17) * g7 + ((-927 : ℂ) / 17) * g8 + ((-201 : ℂ) / 17) * g9 + ((-1303 : ℂ) / 34) * g10 + (2 : ℂ) * g14 + (-2 : ℂ) * g18 + ((-1199 : ℂ) / 17) * g19 + (-2 : ℂ) * g23 + (8 : ℂ) * g26 + (2 : ℂ) * g27 + ((-366 : ℂ) / 17) * g30 + ((-846 : ℂ) / 17) * g31 + ((-189 : ℂ) / 17) * g32 + (-8 : ℂ) * g34
  have w32 : u (![3, 0, 1, 0, 0] : Exponents 5) = 0 := by
    linear_combination ((-339 : ℂ) / 17) * g0 + ((-525 : ℂ) / 136) * g1 + ((363 : ℂ) / 68) * g3 + ((525 : ℂ) / 136) * g5 + ((-207 : ℂ) / 34) * g6 + ((-1437 : ℂ) / 68) * g7 + ((1179 : ℂ) / 68) * g8 + ((321 : ℂ) / 68) * g9 + ((1509 : ℂ) / 136) * g10 + (-2 : ℂ) * g17 + ((1451 : ℂ) / 68) * g19 + (-2 : ℂ) * g26 + ((207 : ℂ) / 34) * g30 + ((537 : ℂ) / 34) * g31 + ((177 : ℂ) / 68) * g32 + (2 : ℂ) * g33 + (2 : ℂ) * g34
  have w33 : u (![3, 1, 0, 0, 0] : Exponents 5) = 0 := by
    linear_combination ((-120 : ℂ) / 17) * g0 + ((-30 : ℂ) / 17) * g1 + ((24 : ℂ) / 17) * g3 + ((30 : ℂ) / 17) * g5 + ((-24 : ℂ) / 17) * g6 + ((-138 : ℂ) / 17) * g7 + ((126 : ℂ) / 17) * g8 + ((60 : ℂ) / 17) * g9 + ((60 : ℂ) / 17) * g10 + (-4 : ℂ) * g17 + ((160 : ℂ) / 17) * g19 + (-2 : ℂ) * g28 + ((24 : ℂ) / 17) * g30 + ((114 : ℂ) / 17) * g31 + ((-6 : ℂ) / 17) * g32 + (4 : ℂ) * g33
  have w34 : u (![4, 0, 0, 0, 0] : Exponents 5) = 0 := by
    linear_combination ((-558 : ℂ) / 17) * g0 + ((-405 : ℂ) / 68) * g1 + ((315 : ℂ) / 34) * g3 + ((405 : ℂ) / 68) * g5 + ((-183 : ℂ) / 17) * g6 + ((-1161 : ℂ) / 34) * g7 + ((927 : ℂ) / 34) * g8 + ((201 : ℂ) / 34) * g9 + ((1269 : ℂ) / 68) * g10 + ((1131 : ℂ) / 34) * g19 + (-4 : ℂ) * g26 + (2 : ℂ) * g28 + (-2 : ℂ) * g29 + ((183 : ℂ) / 17) * g30 + ((423 : ℂ) / 17) * g31 + ((189 : ℂ) / 34) * g32 + (4 : ℂ) * g34
  funext δ
  show u δ = 0
  by_cases hδ : δ ∈ ([(![0, 2, 0, 0, 2] : Exponents 5), (![0, 2, 0, 1, 1] : Exponents 5), (![0, 2, 0, 2, 0] : Exponents 5), (![0, 2, 1, 0, 1] : Exponents 5), (![0, 2, 1, 1, 0] : Exponents 5), (![0, 2, 2, 0, 0] : Exponents 5), (![0, 3, 0, 0, 1] : Exponents 5), (![0, 3, 0, 1, 0] : Exponents 5), (![0, 3, 1, 0, 0] : Exponents 5), (![0, 4, 0, 0, 0] : Exponents 5), (![1, 1, 0, 0, 2] : Exponents 5), (![1, 1, 0, 1, 1] : Exponents 5), (![1, 1, 0, 2, 0] : Exponents 5), (![1, 1, 1, 0, 1] : Exponents 5), (![1, 1, 1, 1, 0] : Exponents 5), (![1, 1, 2, 0, 0] : Exponents 5), (![1, 2, 0, 0, 1] : Exponents 5), (![1, 2, 0, 1, 0] : Exponents 5), (![1, 2, 1, 0, 0] : Exponents 5), (![1, 3, 0, 0, 0] : Exponents 5), (![2, 0, 0, 0, 2] : Exponents 5), (![2, 0, 0, 1, 1] : Exponents 5), (![2, 0, 0, 2, 0] : Exponents 5), (![2, 0, 1, 0, 1] : Exponents 5), (![2, 0, 1, 1, 0] : Exponents 5), (![2, 0, 2, 0, 0] : Exponents 5), (![2, 1, 0, 0, 1] : Exponents 5), (![2, 1, 0, 1, 0] : Exponents 5), (![2, 1, 1, 0, 0] : Exponents 5), (![2, 2, 0, 0, 0] : Exponents 5), (![3, 0, 0, 0, 1] : Exponents 5), (![3, 0, 0, 1, 0] : Exponents 5), (![3, 0, 1, 0, 0] : Exponents 5), (![3, 1, 0, 0, 0] : Exponents 5), (![4, 0, 0, 0, 0] : Exponents 5)] : List (Exponents 5))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hδ
    rcases hδ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact w0
    · exact w1
    · exact w2
    · exact w3
    · exact w4
    · exact w5
    · exact w6
    · exact w7
    · exact w8
    · exact w9
    · exact w10
    · exact w11
    · exact w12
    · exact w13
    · exact w14
    · exact w15
    · exact w16
    · exact w17
    · exact w18
    · exact w19
    · exact w20
    · exact w21
    · exact w22
    · exact w23
    · exact w24
    · exact w25
    · exact w26
    · exact w27
    · exact w28
    · exact w29
    · exact w30
    · exact w31
    · exact w32
    · exact w33
    · exact w34
  · exact hu δ (fun h4 => by by_contra h2; exact hδ (c52_ul δ h4 (by omega)))

theorem H1_holds : OMA.R_arxiv_2506_22564_R1_H1_R1_H1_R1.H1 := by
  intro n c hn hc hcn hmc hmin
  interval_cases n <;> interval_cases c
  · exact absurd hmc (by decide)  -- (n, c) = (1, 1) is not admissible
  · exact absurd hmc (by decide)  -- (n, c) = (2, 1) is not admissible
  · exact absurd hmc (by decide)  -- (n, c) = (2, 2) is not admissible
  · exact absurd hmc (by decide)  -- (n, c) = (3, 1) is not admissible
  · exact absurd hmc (by decide)  -- (n, c) = (3, 2) is not admissible
  · exact absurd hmc (by decide)  -- (n, c) = (3, 3) is not admissible
  · exact ⟨c41_z, c41_w, c41_p, fun _ => one_ne_zero, c41_det, c41_e1, c41_sig hcn, c41_g hcn⟩
  · exact absurd hmc (by decide)  -- (n, c) = (4, 2) is not admissible
  · exact absurd hmc (by decide)  -- (n, c) = (4, 3) is not admissible
  · exact absurd hmc (by decide)  -- (n, c) = (4, 4) is not admissible
  · exact absurd (hmin 4 (by norm_num) (by norm_num)) (by decide)
  · exact ⟨c52_z, c52_w, c52_p, fun _ => one_ne_zero, c52_det, c52_e1, c52_sig hcn, c52_g hcn⟩
  · exact absurd hmc (by decide)  -- (n, c) = (5, 3) is not admissible
  · exact absurd hmc (by decide)  -- (n, c) = (5, 4) is not admissible
  · exact absurd hmc (by decide)  -- (n, c) = (5, 5) is not admissible

end OMA.P_arxiv_2506_22564_R1_H1_R1_H1_R1_H1

theorem OMA.solution : OMA.R_arxiv_2506_22564_R1_H1_R1_H1_R1.H1 :=
  OMA.P_arxiv_2506_22564_R1_H1_R1_H1_R1_H1.H1_holds
