import OMAReductions.R_mo_483282_R2_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_483282_R2_H2_R1_H2_R1_H3

open OMA.S_mo_483282 (Point Coefficients partialAt christoffel IndexOne)
open Set Filter
open scoped ContDiff BigOperators Topology Matrix

noncomputable def ricci {n : ℕ} (g : Coefficients n) (x : Point n) (i j : Fin n) : ℝ :=
  ∑ k, (partialAt (fun y => christoffel g y k i j) x k -
    partialAt (fun y => christoffel g y k k j) x i +
    ∑ l, (christoffel g x k k l * christoffel g x l i j -
      christoffel g x k i l * christoffel g x l k j))


def flat5 : Matrix (Fin 5) (Fin 5) ℝ :=
  !![0, 1, 0, 0, 0;
     1, 0, 0, 0, 0;
     0, 0, 1, 0, 0;
     0, 0, 0, 1, 0;
     0, 0, 0, 0, 1]

noncomputable def boostedProfile (a t u : ℝ) : ℝ :=
  a * Real.exp (u / (1 + t * u))

noncomputable def boostedQ (a t : ℝ) (p : Point 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  let f₀ : ℝ → ℝ := boostedProfile a t
  let f₁ : ℝ → ℝ := deriv f₀
  let f₂ : ℝ → ℝ := deriv f₁
  let f₃ : ℝ → ℝ := deriv f₂
  !![f₀ (p 1), 0, -p 2 * f₁ (p 1), 0;
     0, 0, 0, -(p 2)^2 * p 3 * f₃ (p 1) / 2;
     -p 2 * f₁ (p 1), 0, 0, 0;
     0, -(p 2)^2 * p 3 * f₃ (p 1) / 2, 0, -(p 2)^2 * f₂ (p 1) / 2]

noncomputable def targetQ (p : Point 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  let f₀ : ℝ → ℝ := expNegInvGlue
  let f₁ : ℝ → ℝ := deriv f₀
  let f₂ : ℝ → ℝ := deriv f₁
  let f₃ : ℝ → ℝ := deriv f₂
  !![f₀ (p 1), 0, -p 2 * f₁ (p 1), 0;
     0, 0, 0, -(p 2)^2 * p 3 * f₃ (p 1) / 2;
     -p 2 * f₁ (p 1), 0, 0, 0;
     0, -(p 2)^2 * p 3 * f₃ (p 1) / 2, 0, -(p 2)^2 * f₂ (p 1) / 2]

-- Part 1: Sylvester / LDLT perturbation of `flat5` gives `IndexOne 4`

lemma diag_perturbation_congruence :
    ∀ (n : ℕ) (s : Fin n → ℝ), (∀ i, s i = 1 ∨ s i = -1) →
      ∃ δ : ℝ, 0 < δ ∧ ∀ M : Matrix (Fin n) (Fin n) ℝ,
        M.IsSymm →
        (∀ i j, |M i j - (if i = j then s i else 0)| < δ) →
        ∃ B : Point n ≃ₗ[ℝ] Point n, ∀ v w,
          (∑ i, ∑ j, M i j * v i * w j) = ∑ i, s i * B v i * B w i := by
  intro n
  induction n with
  | zero =>
    intro s _
    refine ⟨1, one_pos, fun M _ _ => ⟨LinearEquiv.refl ℝ _, fun v w => by simp⟩⟩
  | succ n ih =>
    intro s hs
    obtain ⟨δ', hδ', hih⟩ := ih (fun i => s i.succ) (fun i => hs i.succ)
    let δ : ℝ := min (1 / 2) (min (δ' / 2) (Real.sqrt (δ' / 4)))
    have hδ : 0 < δ := lt_min (by norm_num) (lt_min (by linarith) (Real.sqrt_pos.mpr (by linarith)))
    refine ⟨δ, hδ, fun M hMsym hM => ?_⟩
    have h00_bound : |M 0 0 - s 0| < 1 / 2 := (hM 0 0).trans_le (min_le_left _ _)
    have hs0_sq : s 0 * s 0 = 1 := by rcases hs 0 with h | h <;> simp [h]
    have hpos : 0 < s 0 * M 0 0 := by
      have h1 : |s 0 * M 0 0 - 1| < 1 / 2 := by
        have : s 0 * M 0 0 - 1 = s 0 * (M 0 0 - s 0) := by nlinarith
        rw [this, abs_mul]
        have hs0_abs : |s 0| = 1 := by rcases hs 0 with h | h <;> simp [h]
        simpa [hs0_abs] using h00_bound
      linarith [(abs_lt.mp h1).1]
    have hM00_ne : M 0 0 ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hpos; exact lt_irrefl 0 hpos
    have hM00_abs : 1 / 2 < |M 0 0| := by
      have : |s 0 * M 0 0| = |M 0 0| := by
        rw [abs_mul]; rcases hs 0 with h | h <;> simp [h]
      rw [← this, abs_of_pos hpos]
      have h1 : |s 0 * M 0 0 - 1| < 1 / 2 := by
        have : s 0 * M 0 0 - 1 = s 0 * (M 0 0 - s 0) := by nlinarith
        rw [this, abs_mul]
        rcases hs 0 with h | h <;> simpa [h] using h00_bound
      linarith [(abs_lt.mp h1).1]
    let S : Matrix (Fin n) (Fin n) ℝ :=
      fun i j => M i.succ j.succ - M 0 i.succ * M 0 j.succ / M 0 0
    have hSsym : S.IsSymm := by
      ext i j
      change S j i = S i j
      simp only [S]
      rw [hMsym.apply j.succ i.succ]; ring
    have hSnear : ∀ i j, |S i j - (if i = j then s i.succ else 0)| < δ' := by
      intro i j
      have h1 : |M i.succ j.succ - (if i = j then s i.succ else 0)| < δ' / 2 := by
        have h := (hM i.succ j.succ).trans_le ((min_le_right _ _).trans (min_le_left _ _))
        simpa [Fin.succ_inj] using h
      have hi : |M 0 i.succ| < Real.sqrt (δ' / 4) := by
        have h := (hM 0 i.succ).trans_le ((min_le_right _ _).trans (min_le_right _ _))
        simpa [(Fin.succ_ne_zero i).symm] using h
      have hj : |M 0 j.succ| < Real.sqrt (δ' / 4) := by
        have h := (hM 0 j.succ).trans_le ((min_le_right _ _).trans (min_le_right _ _))
        simpa [(Fin.succ_ne_zero j).symm] using h
      have hprod : |M 0 i.succ * M 0 j.succ / M 0 0| < δ' / 2 := by
        rw [abs_div, abs_mul]
        have hnum : |M 0 i.succ| * |M 0 j.succ| < δ' / 4 := by
          have := mul_lt_mul'' hi hj (abs_nonneg _) (abs_nonneg _)
          rwa [Real.mul_self_sqrt (by linarith)] at this
        rw [div_lt_iff₀ (by linarith)]
        nlinarith [abs_nonneg (M 0 i.succ * M 0 j.succ)]
      have htri : S i j - (if i = j then s i.succ else 0) =
          (M i.succ j.succ - (if i = j then s i.succ else 0)) - M 0 i.succ * M 0 j.succ / M 0 0 := by
        simp only [S]; ring
      rw [htri]
      calc |(M i.succ j.succ - if i = j then s i.succ else 0) - M 0 i.succ * M 0 j.succ / M 0 0|
          ≤ |M i.succ j.succ - if i = j then s i.succ else 0| + |M 0 i.succ * M 0 j.succ / M 0 0| :=
            abs_sub _ _
        _ < δ' / 2 + δ' / 2 := add_lt_add h1 hprod
        _ = δ' := by ring
    obtain ⟨B', hB'⟩ := hih S hSsym hSnear
    let c : ℝ := Real.sqrt (s 0 * M 0 0)
    have hc_pos : 0 < c := Real.sqrt_pos.mpr hpos
    have hc_sq : s 0 * c * c = M 0 0 := by
      have : c * c = s 0 * M 0 0 := Real.mul_self_sqrt (le_of_lt hpos)
      calc s 0 * c * c = s 0 * (c * c) := by ring
        _ = s 0 * (s 0 * M 0 0) := by rw [this]
        _ = (s 0 * s 0) * M 0 0 := by ring
        _ = M 0 0 := by rw [hs0_sq, one_mul]
    let toF : Point (n + 1) →ₗ[ℝ] Point (n + 1) :=
      { toFun := fun v => Fin.cons
          (c * (v 0 + ∑ j : Fin n, (M 0 j.succ / M 0 0) * v j.succ))
          (B' (fun j => v j.succ))
        map_add' := fun v w => by
          ext k; refine Fin.cases ?_ (fun i => ?_) k
          · simp only [Fin.cons_zero, Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring
          · simp only [Fin.cons_succ, Pi.add_apply]
            change B' ((fun j => v j.succ) + (fun j => w j.succ)) i = _
            rw [map_add]; rfl
        map_smul' := fun r v => by
          ext k; refine Fin.cases ?_ (fun i => ?_) k
          · simp only [Fin.cons_zero, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
            have : ∑ j : Fin n, M 0 j.succ / M 0 0 * (r * v j.succ) =
                r * ∑ j : Fin n, M 0 j.succ / M 0 0 * v j.succ := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
            rw [this]; ring
          · simp only [Fin.cons_succ, Pi.smul_apply, RingHom.id_apply]
            change B' (r • fun j => v j.succ) i = _
            rw [map_smul]; rfl }
    let invF : Point (n + 1) →ₗ[ℝ] Point (n + 1) :=
      { toFun := fun u => Fin.cons
          (c⁻¹ * u 0 - ∑ j : Fin n, (M 0 j.succ / M 0 0) * B'.symm (fun k => u k.succ) j)
          (B'.symm (fun k => u k.succ))
        map_add' := fun u w => by
          ext k; refine Fin.cases ?_ (fun i => ?_) k
          · simp only [Fin.cons_zero, Pi.add_apply]
            have hba : ∀ j, B'.symm (fun k => u k.succ + w k.succ) j =
                B'.symm (fun k => u k.succ) j + B'.symm (fun k => w k.succ) j := by
              intro j
              change B'.symm ((fun k => u k.succ) + (fun k => w k.succ)) j = _
              rw [map_add]; rfl
            simp_rw [hba, mul_add, Finset.sum_add_distrib]; ring
          · simp only [Fin.cons_succ, Pi.add_apply]
            change B'.symm ((fun k => u k.succ) + (fun k => w k.succ)) i = _
            rw [map_add]; rfl
        map_smul' := fun r u => by
          ext k; refine Fin.cases ?_ (fun i => ?_) k
          · simp only [Fin.cons_zero, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
            have hbs : ∀ j, B'.symm (fun k => r * u k.succ) j =
                r * B'.symm (fun k => u k.succ) j := by
              intro j
              change B'.symm (r • fun k => u k.succ) j = _
              rw [map_smul]; rfl
            simp_rw [hbs]
            have : ∑ j : Fin n, M 0 j.succ / M 0 0 * (r * B'.symm (fun k => u k.succ) j) =
                r * ∑ j : Fin n, M 0 j.succ / M 0 0 * B'.symm (fun k => u k.succ) j := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
            rw [this]; ring
          · simp only [Fin.cons_succ, Pi.smul_apply, RingHom.id_apply]
            change B'.symm (r • fun k => u k.succ) i = _
            rw [map_smul]; rfl }
    have hleft : Function.LeftInverse invF toF := by
      intro v
      ext k; refine Fin.cases ?_ (fun i => ?_) k
      · simp only [invF, toF, LinearMap.coe_mk, AddHom.coe_mk, Fin.cons_zero, Fin.cons_succ,
          LinearEquiv.symm_apply_apply]
        rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hc_pos), one_mul]
        ring
      · simp [invF, toF]
    have hright : Function.RightInverse invF toF := by
      intro u
      ext k; refine Fin.cases ?_ (fun i => ?_) k
      · simp only [invF, toF, LinearMap.coe_mk, AddHom.coe_mk, Fin.cons_zero, Fin.cons_succ,
          LinearEquiv.apply_symm_apply]
        have hcancel : c⁻¹ * u 0 - ∑ j : Fin n, M 0 j.succ / M 0 0 * B'.symm (fun k => u k.succ) j +
            ∑ j : Fin n, M 0 j.succ / M 0 0 * B'.symm (fun k => u k.succ) j = c⁻¹ * u 0 := by ring
        rw [hcancel, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hc_pos), one_mul]
      · simp [invF, toF]
    refine ⟨LinearEquiv.ofLinear toF invF (LinearMap.ext hright) (LinearMap.ext hleft), ?_⟩
    intro v w
    rw [Fin.sum_univ_succ]
    simp_rw [Fin.sum_univ_succ]
    simp only [LinearEquiv.ofLinear_apply, toF, LinearMap.coe_mk, AddHom.coe_mk,
      Fin.cons_zero, Fin.cons_succ]
    rw [← hB' (fun j => v j.succ) (fun j => w j.succ)]
    have hSexp : ∑ i : Fin n, ∑ j : Fin n, S i j * v i.succ * w j.succ =
        (∑ i : Fin n, ∑ j : Fin n, M i.succ j.succ * v i.succ * w j.succ) -
        (M 0 0 * (∑ i : Fin n, (M 0 i.succ / M 0 0) * v i.succ) *
          (∑ j : Fin n, (M 0 j.succ / M 0 0) * w j.succ)) := by
      simp only [S, sub_mul, Finset.sum_sub_distrib]
      congr 1
      trans ∑ i : Fin n, (M 0 0 * (M 0 i.succ / M 0 0 * v i.succ)) *
          ∑ j : Fin n, (M 0 j.succ / M 0 0 * w j.succ)
      · apply Finset.sum_congr rfl; intro i _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _
        field_simp [hM00_ne]
      · rw [← Finset.sum_mul, ← Finset.mul_sum]
    rw [hSexp]
    have h0term : s 0 * (c * (v 0 + ∑ j : Fin n, M 0 j.succ / M 0 0 * v j.succ)) *
        (c * (w 0 + ∑ j : Fin n, M 0 j.succ / M 0 0 * w j.succ)) =
        M 0 0 * v 0 * w 0 +
        (∑ j : Fin n, M 0 j.succ * v 0 * w j.succ) +
        (∑ i : Fin n, M i.succ 0 * v i.succ * w 0) +
        M 0 0 * (∑ i : Fin n, M 0 i.succ / M 0 0 * v i.succ) *
          (∑ j : Fin n, M 0 j.succ / M 0 0 * w j.succ) := by
      have hc1 : s 0 * (c * (v 0 + ∑ j : Fin n, M 0 j.succ / M 0 0 * v j.succ)) *
          (c * (w 0 + ∑ j : Fin n, M 0 j.succ / M 0 0 * w j.succ)) =
          (s 0 * c * c) * ((v 0 + ∑ j : Fin n, M 0 j.succ / M 0 0 * v j.succ) *
            (w 0 + ∑ j : Fin n, M 0 j.succ / M 0 0 * w j.succ)) := by ring
      rw [hc1, hc_sq]
      have hvw : M 0 0 * v 0 * ∑ j : Fin n, M 0 j.succ / M 0 0 * w j.succ =
          ∑ j : Fin n, M 0 j.succ * v 0 * w j.succ := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _
        field_simp [hM00_ne]
      have hwv : M 0 0 * (∑ i : Fin n, M 0 i.succ / M 0 0 * v i.succ) * w 0 =
          ∑ i : Fin n, M i.succ 0 * v i.succ * w 0 := by
        rw [Finset.mul_sum, Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _
        rw [hMsym.apply i.succ 0]; field_simp [hM00_ne]
      linarith
    rw [h0term]
    rw [Finset.sum_add_distrib]
    ring

lemma indexOne_near_flat5 :
    ∃ δ : ℝ, 0 < δ ∧ ∀ M : Matrix (Fin 5) (Fin 5) ℝ,
      M.IsSymm → (∀ i j, |M i j - flat5 i j| < δ) → IndexOne 4 M := by
  let s : Fin 5 → ℝ := ![-1, 1, 1, 1, 1]
  have hs : ∀ i, s i = 1 ∨ s i = -1 := by
    intro i; fin_cases i <;> simp [s]
  obtain ⟨δ₀, hδ₀, hcong⟩ := diag_perturbation_congruence 5 s hs
  let P : Matrix (Fin 5) (Fin 5) ℝ :=
    !![-1, 1, 0, 0, 0;
       1/2, 1/2, 0, 0, 0;
       0, 0, 1, 0, 0;
       0, 0, 0, 1, 0;
       0, 0, 0, 0, 1]
  let Pinv : Matrix (Fin 5) (Fin 5) ℝ :=
    !![-1/2, 1, 0, 0, 0;
       1/2, 1, 0, 0, 0;
       0, 0, 1, 0, 0;
       0, 0, 0, 1, 0;
       0, 0, 0, 0, 1]
  have hP_flat : Pᵀ * flat5 * P = Matrix.diagonal s := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [P, flat5, s, Matrix.mul_apply, Fin.sum_univ_five] <;> norm_num
  have hP_inv : P * Pinv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [P, Pinv, Matrix.mul_apply, Fin.sum_univ_five] <;> norm_num
  have hinv_P : Pinv * P = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [P, Pinv, Matrix.mul_apply, Fin.sum_univ_five] <;> norm_num
  refine ⟨δ₀ / 25, by linarith, fun M hMsym hM => ?_⟩
  let N : Matrix (Fin 5) (Fin 5) ℝ := Pᵀ * M * P
  have hNsym : N.IsSymm := by
    change (Pᵀ * M * P)ᵀ = Pᵀ * M * P
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hMsym.eq, Matrix.mul_assoc]
  have hNnear : ∀ i j, |N i j - (if i = j then s i else 0)| < δ₀ := by
    intro i j
    have hdiff : N i j - (if i = j then s i else 0) = (Pᵀ * (M - flat5) * P) i j := by
      have : Matrix.diagonal s i j = if i = j then s i else 0 := by simp [Matrix.diagonal]
      rw [← this, ← hP_flat]
      simp [N, Matrix.mul_sub, Matrix.sub_mul]
    rw [hdiff]
    have hP_le : ∀ a b : Fin 5, |P a b| ≤ 1 := by
      intro a b; fin_cases a <;> fin_cases b <;> simp [P] <;> norm_num
    have hexp : (Pᵀ * (M - flat5) * P) i j =
        ∑ a : Fin 5, ∑ b : Fin 5, P a i * (M a b - flat5 a b) * P b j := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.sub_apply]
      trans ∑ b : Fin 5, ∑ a : Fin 5, P a i * (M a b - flat5 a b) * P b j
      · apply Finset.sum_congr rfl; intro b _
        rw [Finset.sum_mul]
      · rw [Finset.sum_comm]
    rw [hexp]
    calc |∑ a : Fin 5, ∑ b : Fin 5, P a i * (M a b - flat5 a b) * P b j|
        ≤ ∑ a : Fin 5, |∑ b : Fin 5, P a i * (M a b - flat5 a b) * P b j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a : Fin 5, ∑ b : Fin 5, |P a i * (M a b - flat5 a b) * P b j| :=
          Finset.sum_le_sum (fun a _ => Finset.abs_sum_le_sum_abs _ _)
      _ < ∑ _a : Fin 5, ∑ _b : Fin 5, (δ₀ / 25) := by
          apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
          intro a _
          apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
          intro b _
          rw [abs_mul, abs_mul]
          calc |P a i| * |M a b - flat5 a b| * |P b j|
              ≤ 1 * |M a b - flat5 a b| * |P b j| := by
                gcongr; exact hP_le a i
            _ ≤ 1 * |M a b - flat5 a b| * 1 := by
                gcongr; exact hP_le b j
            _ = |M a b - flat5 a b| := by ring
            _ < δ₀ / 25 := hM a b
      _ = δ₀ := by simp; ring
  obtain ⟨B₀, hB₀⟩ := hcong N hNsym hNnear
  let Pequiv : Point 5 ≃ₗ[ℝ] Point 5 :=
    LinearEquiv.ofLinear (Matrix.toLin' Pinv) (Matrix.toLin' P)
      (by rw [← Matrix.toLin'_mul, hinv_P, Matrix.toLin'_one])
      (by rw [← Matrix.toLin'_mul, hP_inv, Matrix.toLin'_one])
  refine ⟨Pequiv.trans B₀, fun v w => ?_⟩
  have hMv : ∑ i, ∑ j, M i j * v i * w j =
      ∑ i, ∑ j, N i j * (Pequiv v i) * (Pequiv w j) := by
    have hv : v = P.mulVec (Pequiv v) := by
      change v = Matrix.toLin' P (Matrix.toLin' Pinv v)
      rw [← LinearMap.comp_apply, ← Matrix.toLin'_mul, hP_inv, Matrix.toLin'_one]; rfl
    have hw : w = P.mulVec (Pequiv w) := by
      change w = Matrix.toLin' P (Matrix.toLin' Pinv w)
      rw [← LinearMap.comp_apply, ← Matrix.toLin'_mul, hP_inv, Matrix.toLin'_one]; rfl
    have hquad : ∀ u z : Point 5,
        ∑ i, ∑ j, M i j * (P.mulVec u i) * (P.mulVec z j) =
        ∑ k, ∑ l, (Pᵀ * M * P) k l * u k * z l := by
      intro u z
      have hl : ∑ i, ∑ j, M i j * (P.mulVec u i) * (P.mulVec z j) =
          dotProduct (P.mulVec u) (M.mulVec (P.mulVec z)) := by
        change ∑ i, ∑ j, M i j * (P.mulVec u i) * (P.mulVec z j) =
          ∑ i, P.mulVec u i * ∑ j, M i j * P.mulVec z j
        apply Finset.sum_congr rfl; intro i _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _; ring
      have hr : ∑ k, ∑ l, (Pᵀ * M * P) k l * u k * z l =
          dotProduct u ((Pᵀ * M * P).mulVec z) := by
        change ∑ k, ∑ l, (Pᵀ * M * P) k l * u k * z l =
          ∑ k, u k * ∑ l, (Pᵀ * M * P) k l * z l
        apply Finset.sum_congr rfl; intro k _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro l _; ring
      rw [hl, hr, Matrix.mulVec_mulVec, ← Matrix.vecMul_transpose, Matrix.dotProduct_mulVec,
          Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec, Matrix.mul_assoc]
    conv_lhs => rw [hv, hw]
    exact hquad (Pequiv v) (Pequiv w)
  rw [hMv, hB₀ (Pequiv v) (Pequiv w), Fin.sum_univ_succ]
  simp only [LinearEquiv.trans_apply, s, Matrix.cons_val_zero, neg_one_mul]
  congr 1
  apply Finset.sum_congr rfl; intro i _
  fin_cases i <;> simp

-- Part 2: Hadamard division lemma for `AnalyticOnNhd`

lemma analytic_div_fst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ε : ℝ} (hε : 0 < ε) {f : ℝ × E → ℝ}
    (hf : AnalyticOnNhd ℝ f (Metric.ball 0 ε))
    (hzero : ∀ x ∈ Metric.ball (0 : E) ε, f (0, x) = 0) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧ ∃ H : ℝ × E → ℝ,
      AnalyticOnNhd ℝ H (Metric.ball 0 δ) ∧
      ∀ a x, (a, x) ∈ Metric.ball (0 : ℝ × E) δ → f (a, x) = a * H (a, x) := by
  obtain ⟨p, r, hp⟩ := hf 0 (Metric.mem_ball_self hε)
  have hr : 0 < r := hp.r_pos
  -- Pick real δ > 0 with δ < ε and ENNReal.ofReal δ < r
  have hmin : 0 < min (ENNReal.ofReal ε) r := lt_min (ENNReal.ofReal_pos.mpr hε) hr
  obtain ⟨r₀, hr₀_pos, hr₀_lt⟩ := exists_between hmin
  have hr₀_ne_top : r₀ ≠ ⊤ := ne_top_of_lt (hr₀_lt.trans_le (min_le_left _ _))
  let δ : ℝ := r₀.toReal / 2
  have hδ_pos : 0 < δ := half_pos (ENNReal.toReal_pos (ne_of_gt hr₀_pos) hr₀_ne_top)
  have hδ_lt_r₀ : ENNReal.ofReal δ < r₀ := by
    rw [ENNReal.ofReal_lt_iff_lt_toReal (le_of_lt hδ_pos) hr₀_ne_top]
    exact half_lt_self (ENNReal.toReal_pos (ne_of_gt hr₀_pos) hr₀_ne_top)
  have hδ_le_ε : δ ≤ ε := by
    have h1 : ENNReal.ofReal δ < ENNReal.ofReal ε := hδ_lt_r₀.trans (hr₀_lt.trans_le (min_le_left _ _))
    exact le_of_lt ((ENNReal.ofReal_lt_ofReal_iff hε).mp h1)
  have hδ_lt_r : ENNReal.ofReal δ < r := hδ_lt_r₀.trans (hr₀_lt.trans_le (min_le_right _ _))
  let insertSlot {m : ℕ} (k : Fin (m + 1)) (v : Fin m → ℝ × E) : Fin (m + 1) → ℝ × E :=
    k.insertNth (1, (0 : E)) (fun i : Fin m => if i.castSucc < k then ((0 : ℝ), (v i).2) else v i)
  have hinsert_norm : ∀ {m : ℕ} (k : Fin (m + 1)) (v : Fin m → ℝ × E),
      ‖p (m + 1) (insertSlot k v)‖ ≤ ‖p (m + 1)‖ * ∏ i : Fin m, ‖v i‖ := by
    intro m k v
    have hprod : ∏ j : Fin (m + 1), ‖insertSlot k v j‖ ≤ ∏ i : Fin m, ‖v i‖ := by
      rw [Fin.prod_univ_succAbove _ k]
      simp only [insertSlot, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
      have h1 : ‖((1 : ℝ), (0 : E))‖ = 1 := by simp [Prod.norm_def]
      rw [h1, one_mul]
      apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
      intro i _
      split_ifs
      · simp [Prod.norm_def]
      · exact le_rfl
    calc ‖p (m + 1) (insertSlot k v)‖
        ≤ ‖p (m + 1)‖ * ∏ j : Fin (m + 1), ‖insertSlot k v j‖ := (p (m + 1)).le_opNorm _
      _ ≤ ‖p (m + 1)‖ * ∏ i : Fin m, ‖v i‖ := by gcongr
  let Qterm (m : ℕ) (k : Fin (m + 1)) : ContinuousMultilinearMap ℝ (fun _ : Fin m => ℝ × E) ℝ :=
    MultilinearMap.mkContinuous
      { toFun := fun v => p (m + 1) (insertSlot k v)
        map_update_add' := fun v i x y => by
          classical
          have hupd : insertSlot k (Function.update v i (x + y)) =
              Function.update (insertSlot k v) (k.succAbove i)
                (if i.castSucc < k then ((0 : ℝ), x.2) + ((0 : ℝ), y.2) else x + y) := by
            ext j
            · by_cases hjk : j = k
              · subst j
                simp [insertSlot, Function.update_of_ne (Fin.succAbove_ne k i).symm]
              · obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hjk
                simp only [insertSlot, Fin.insertNth_apply_succAbove]
                by_cases hii' : i' = i
                · subst i'
                  simp only [Function.update_self]
                  split_ifs <;> simp
                · simp [Function.update_of_ne hii',
                    Function.update_of_ne (Fin.succAbove_right_injective.ne hii')]
            · by_cases hjk : j = k
              · subst j
                simp [insertSlot, Function.update_of_ne (Fin.succAbove_ne k i).symm]
              · obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hjk
                simp only [insertSlot, Fin.insertNth_apply_succAbove]
                by_cases hii' : i' = i
                · subst i'
                  simp only [Function.update_self]
                  split_ifs <;> simp
                · simp [Function.update_of_ne hii',
                    Function.update_of_ne (Fin.succAbove_right_injective.ne hii')]
          have hupd_x : insertSlot k (Function.update v i x) =
              Function.update (insertSlot k v) (k.succAbove i)
                (if i.castSucc < k then ((0 : ℝ), x.2) else x) := by
            funext j
            by_cases hjk : j = k
            · subst j
              simp [insertSlot, Function.update_of_ne (Fin.succAbove_ne k i).symm]
            · obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hjk
              simp only [insertSlot, Fin.insertNth_apply_succAbove]
              by_cases hii' : i' = i
              · subst i'; simp
              · simp [Function.update_of_ne hii',
                  Function.update_of_ne (Fin.succAbove_right_injective.ne hii')]
          have hupd_y : insertSlot k (Function.update v i y) =
              Function.update (insertSlot k v) (k.succAbove i)
                (if i.castSucc < k then ((0 : ℝ), y.2) else y) := by
            funext j
            by_cases hjk : j = k
            · subst j
              simp [insertSlot, Function.update_of_ne (Fin.succAbove_ne k i).symm]
            · obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hjk
              simp only [insertSlot, Fin.insertNth_apply_succAbove]
              by_cases hii' : i' = i
              · subst i'; simp
              · simp [Function.update_of_ne hii',
                  Function.update_of_ne (Fin.succAbove_right_injective.ne hii')]
          rw [hupd, hupd_x, hupd_y]
          split_ifs with hlt
          · exact (p (m + 1)).map_update_add _ _ _ _
          · exact (p (m + 1)).map_update_add _ _ _ _
        map_update_smul' := fun v i c x => by
          classical
          have hupd : insertSlot k (Function.update v i (c • x)) =
              Function.update (insertSlot k v) (k.succAbove i)
                (c • if i.castSucc < k then ((0 : ℝ), x.2) else x) := by
            funext j
            by_cases hjk : j = k
            · subst j
              simp [insertSlot, Function.update_of_ne (Fin.succAbove_ne k i).symm]
            · obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hjk
              simp only [insertSlot, Fin.insertNth_apply_succAbove]
              by_cases hii' : i' = i
              · subst i'
                simp only [Function.update_self]
                split_ifs <;> simp [Prod.smul_mk]
              · simp [Function.update_of_ne hii',
                  Function.update_of_ne (Fin.succAbove_right_injective.ne hii')]
          have hupd_x : insertSlot k (Function.update v i x) =
              Function.update (insertSlot k v) (k.succAbove i)
                (if i.castSucc < k then ((0 : ℝ), x.2) else x) := by
            funext j
            by_cases hjk : j = k
            · subst j
              simp [insertSlot, Function.update_of_ne (Fin.succAbove_ne k i).symm]
            · obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hjk
              simp only [insertSlot, Fin.insertNth_apply_succAbove]
              by_cases hii' : i' = i
              · subst i'; simp
              · simp [Function.update_of_ne hii',
                  Function.update_of_ne (Fin.succAbove_right_injective.ne hii')]
          rw [hupd, hupd_x]
          exact (p (m + 1)).map_update_smul _ _ _ _ }
      ‖p (m + 1)‖ (hinsert_norm k)
  let Q : FormalMultilinearSeries ℝ (ℝ × E) ℝ := fun m => ∑ k : Fin (m + 1), Qterm m k
  have hQ_norm : ∀ m, ‖Q m‖ ≤ ((m : ℝ) + 1) * ‖p (m + 1)‖ := by
    intro m
    calc ‖∑ k : Fin (m + 1), Qterm m k‖
        ≤ ∑ k : Fin (m + 1), ‖Qterm m k‖ := norm_sum_le _ _
      _ ≤ ∑ _k : Fin (m + 1), ‖p (m + 1)‖ :=
          Finset.sum_le_sum (fun k _ => MultilinearMap.mkContinuous_norm_le _ (norm_nonneg _) _)
      _ = ((m : ℝ) + 1) * ‖p (m + 1)‖ := by simp [Nat.cast_add]
  have hQ_rad : ENNReal.ofReal δ ≤ Q.radius := by
    let r₀_nn : NNReal := r₀.toNNReal
    have hr₀_coe : (r₀_nn : ENNReal) = r₀ := ENNReal.coe_toNNReal hr₀_ne_top
    have hr₀_lt_p : (r₀_nn : ENNReal) < p.radius := by
      rw [hr₀_coe]; exact (hr₀_lt.trans_le (min_le_right _ _)).trans_le hp.r_le
    obtain ⟨C, hC_pos, hC⟩ := p.norm_mul_pow_le_of_lt_radius hr₀_lt_p
    have hhalf_bound : ∀ m : ℕ, ((m : ℝ) + 1) * (1 / 2 : ℝ) ^ m ≤ 2 := by
      intro m
      induction m with
      | zero => norm_num
      | succ m ih =>
        have h1 : ((m : ℝ) + 2) ≤ 2 * ((m : ℝ) + 1) := by linarith
        calc (((m + 1 : ℕ) : ℝ) + 1) * (1 / 2 : ℝ) ^ (m + 1)
            = ((m : ℝ) + 2) * ((1 / 2 : ℝ) ^ m * (1 / 2)) := by push_cast; ring
          _ ≤ (2 * ((m : ℝ) + 1)) * ((1 / 2 : ℝ) ^ m * (1 / 2)) := by gcongr
          _ = ((m : ℝ) + 1) * (1 / 2 : ℝ) ^ m := by ring
          _ ≤ 2 := ih
    let δ_nn : NNReal := ⟨δ, le_of_lt hδ_pos⟩
    have hδ_coe : (δ_nn : ENNReal) = ENNReal.ofReal δ := (ENNReal.ofReal_eq_coe_nnreal (le_of_lt hδ_pos)).symm
    rw [← hδ_coe]
    apply FormalMultilinearSeries.le_radius_of_bound Q (2 * C / r₀.toReal)
    intro m
    have hr₀_pos_real : 0 < r₀.toReal := ENNReal.toReal_pos (ne_of_gt hr₀_pos) hr₀_ne_top
    have hr₀_val : (r₀_nn : ℝ) = r₀.toReal := rfl
    have hp_m : ‖p (m + 1)‖ * r₀.toReal ^ (m + 1) ≤ C := by
      simpa [hr₀_val] using hC (m + 1)
    calc ‖Q m‖ * (δ_nn : ℝ) ^ m
        = ‖Q m‖ * δ ^ m := rfl
      _ ≤ (((m : ℝ) + 1) * ‖p (m + 1)‖) * δ ^ m := by gcongr; exact hQ_norm m
      _ = (((m : ℝ) + 1) * (1 / 2 : ℝ) ^ m) * (‖p (m + 1)‖ * r₀.toReal ^ (m + 1)) / r₀.toReal := by
          have : δ = r₀.toReal * (1 / 2) := by simp [δ, div_eq_mul_inv]
          rw [this, mul_pow, pow_succ]
          field_simp [ne_of_gt hr₀_pos_real]
      _ ≤ 2 * C / r₀.toReal :=
          div_le_div_of_nonneg_right
            (mul_le_mul (hhalf_bound m) hp_m (by positivity) (by norm_num))
            (le_of_lt hr₀_pos_real)
  -- Telescoping identity for each m
  have htele : ∀ (m : ℕ) (a : ℝ) (x : E),
      a * Q m (fun _ => (a, x)) =
        p (m + 1) (fun _ => (a, x)) - p (m + 1) (fun _ => (0, x)) := by
    intro m a x
    let step : Fin (m + 2) → Fin (m + 1) → ℝ × E :=
      fun k j => if j.1 < k.1 then (0, x) else (a, x)
    have hstep_diff : ∀ k : Fin (m + 1),
        a * Qterm m k (fun _ => (a, x)) =
          p (m + 1) (step k.castSucc) - p (m + 1) (step k.succ) := by
      intro k
      have hsc : step k.castSucc = Function.update (step k.castSucc) k (a, x) := by
        funext j; by_cases hjk : j = k
        · subst j
          have : step k.castSucc k = (a, x) := by
            show (if k.1 < k.1 then (0, x) else (a, x)) = (a, x); simp
          rw [this, Function.update_self]
        · simp [Function.update_of_ne hjk]
      have hss : step k.succ = Function.update (step k.castSucc) k (0, x) := by
        funext j; by_cases hjk : j = k
        · subst j
          have : step k.succ k = (0, x) := by
            show (if k.1 < k.1 + 1 then (0, x) else (a, x)) = (0, x); simp
          rw [this, Function.update_self]
        · simp only [Function.update_of_ne hjk, step, Fin.val_castSucc, Fin.val_succ]
          have : j.1 < k.1 + 1 ↔ j.1 < k.1 := by
            have hne : j.1 ≠ k.1 := fun h => hjk (Fin.ext h)
            omega
          simp [this]
      have hins : insertSlot k (fun _ : Fin m => (a, x)) =
          Function.update (step k.castSucc) k (1, (0 : E)) := by
        funext j; by_cases hjk : j = k
        · subst j; simp [insertSlot]
        · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hjk
          simp only [insertSlot, Fin.insertNth_apply_succAbove, Function.update_of_ne hjk, step,
            Fin.val_castSucc]
          have hiff : i.castSucc < k ↔ (k.succAbove i).1 < k.1 := by
            by_cases hlt : i.castSucc < k
            · rw [Fin.succAbove_of_castSucc_lt _ _ hlt]
              have hlt' : i.1 < k.1 := hlt
              simp [hlt, hlt']
            · have hge : k ≤ i.castSucc := le_of_not_gt hlt
              rw [Fin.succAbove_of_le_castSucc _ _ hge]
              have hge' : k.1 ≤ i.1 := hge
              simp only [Fin.val_succ]
              constructor
              · intro h; exact absurd h hlt
              · intro h; omega
          simp [hiff]
      have hsub_vec : (a, x) - (0, x) = a • ((1 : ℝ), (0 : E)) := by ext <;> simp
      have hQval : Qterm m k (fun _ => (a, x)) = p (m + 1) (Function.update (step k.castSucc) k (1, 0)) := by
        change p (m + 1) (insertSlot k (fun _ => (a, x))) = _
        rw [hins]
      rw [hQval]
      conv_rhs => rw [hsc, hss]
      rw [← (p (m + 1)).map_update_sub, hsub_vec, (p (m + 1)).map_update_smul, smul_eq_mul]
    simp only [Q, ContinuousMultilinearMap.sum_apply, Finset.mul_sum, hstep_diff]
    have htel : ∀ (N : ℕ) (F : Fin (N + 1) → ℝ),
        ∑ k : Fin N, (F k.castSucc - F k.succ) = F 0 - F (Fin.last N) := by
      intro N
      induction N with
      | zero => intro F; simp
      | succ N ih =>
        intro F
        rw [Fin.sum_univ_castSucc]
        have hsucc : ∀ i : Fin N, F i.castSucc.succ = F i.succ.castSucc := fun i => rfl
        simp_rw [hsucc]
        rw [ih (fun i => F i.castSucc)]
        have hlast : (Fin.last N).succ = Fin.last (N + 1) := rfl
        have hzero : (0 : Fin (N + 1)).castSucc = (0 : Fin (N + 2)) := rfl
        rw [hlast, hzero]; ring
    rw [htel (m + 1) (fun k => p (m + 1) (step k))]
    have h0 : step 0 = fun _ => (a, x) := by funext j; simp [step]
    have hlast : step (Fin.last (m + 1)) = fun _ => (0, x) := by
      funext j; simp [step, j.isLt]
    rw [h0, hlast]
  let H : ℝ × E → ℝ := fun z => Q.sum z
  have hH_fps : HasFPowerSeriesOnBall H Q 0 (ENNReal.ofReal δ) :=
    (Q.hasFPowerSeriesOnBall (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hδ_pos) hQ_rad)).mono
      (ENNReal.ofReal_pos.mpr hδ_pos) hQ_rad
  have hball_eq : Metric.eball (0 : ℝ × E) (ENNReal.ofReal δ) = Metric.ball 0 δ := by
    ext z
    simp [Metric.mem_eball, Metric.mem_ball, edist_dist, ENNReal.ofReal_lt_ofReal_iff hδ_pos]
  refine ⟨δ, hδ_pos, hδ_le_ε, H, hball_eq ▸ hH_fps.analyticOnNhd, fun a x hax => ?_⟩
  have hax_mem : (a, x) ∈ Metric.eball (0 : ℝ × E) (ENNReal.ofReal δ) := hball_eq.symm ▸ hax
  have h0x_mem : ((0 : ℝ), x) ∈ Metric.eball (0 : ℝ × E) (ENNReal.ofReal δ) := by
    rw [hball_eq, Metric.mem_ball, dist_zero_right]
    rw [Metric.mem_ball, dist_zero_right] at hax
    calc ‖((0 : ℝ), x)‖ = ‖x‖ := by simp [Prod.norm_def]
      _ ≤ ‖(a, x)‖ := le_max_right _ _
      _ < δ := hax
  have hsum_H : HasSum (fun m => Q m (fun _ => (a, x))) (H (a, x)) := by
    simpa [H] using hH_fps.hasSum hax_mem
  have hsum_f : HasSum (fun m => p m (fun _ => (a, x))) (f (a, x)) := by
    simpa using hp.hasSum (Metric.eball_subset_eball (le_of_lt hδ_lt_r) hax_mem)
  have hsum_f0 : HasSum (fun m => p m (fun _ => (0, x))) (f (0, x)) := by
    simpa using hp.hasSum (Metric.eball_subset_eball (le_of_lt hδ_lt_r) h0x_mem)
  have hf0_eq : f (0, x) = 0 := by
    apply hzero
    rw [Metric.mem_ball, dist_zero_right] at hax ⊢
    exact (le_max_right _ _).trans_lt (hax.trans_le hδ_le_ε)
  have hsum_sub : HasSum (fun m => p (m + 1) (fun _ => (a, x)) - p (m + 1) (fun _ => (0, x)))
      (f (a, x) - f (0, x)) := by
    have h1 := (hasSum_nat_add_iff' 1).mpr hsum_f
    have h2 := (hasSum_nat_add_iff' 1).mpr hsum_f0
    have hsub := h1.sub h2
    have h0eq : p 0 (fun _ => (a, x)) = p 0 (fun _ => (0, x)) := by
      congr 1; funext i; exact Fin.elim0 i
    simpa [Finset.sum_range_one, h0eq] using hsub
  have hsum_aH : HasSum (fun m => a * Q m (fun _ => (a, x))) (a * H (a, x)) :=
    hsum_H.mul_left a
  simp_rw [htele] at hsum_aH
  have heq := hsum_sub.unique hsum_aH
  rw [hf0_eq, sub_zero] at heq
  exact heq

-- Part 3: Diagonal affine invariance of `christoffel` and `ricci`

def diagMap {n : ℕ} (c : Fin n → ℝ) (x₀ : Point n) (x : Point n) : Point n :=
  fun i => c i * (x i - x₀ i)

def diagMetric {n : ℕ} (c : Fin n → ℝ) (x₀ : Point n) (g : Coefficients n) : Coefficients n :=
  fun x i j => c i * c j * g (diagMap c x₀ x) i j

lemma hasFDerivAt_diagMap {n : ℕ} (c : Fin n → ℝ) (x₀ x : Point n) :
    HasFDerivAt (diagMap c x₀)
      (ContinuousLinearMap.pi fun i => c i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i) x := by
  rw [hasFDerivAt_pi]
  intro i
  have h1 : HasFDerivAt (fun y : Point n => y i - x₀ i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).hasFDerivAt.sub_const (x₀ i)
  simpa [diagMap] using h1.const_mul (c i)

lemma partialAt_diagMap {n : ℕ} (c : Fin n → ℝ) (x₀ x : Point n) {f : Point n → ℝ}
    (hf : DifferentiableAt ℝ f (diagMap c x₀ x)) (k : Fin n) :
    partialAt (fun y => f (diagMap c x₀ y)) x k = c k * partialAt f (diagMap c x₀ x) k := by
  unfold partialAt
  have hcomp := (hf.hasFDerivAt.comp x (hasFDerivAt_diagMap c x₀ x)).fderiv
  change fderiv ℝ (f ∘ diagMap c x₀) x (Pi.single k 1) = _
  rw [hcomp]
  have hv : (ContinuousLinearMap.pi fun i => c i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i)
      (Pi.single k 1) = c k • Pi.single k (1 : ℝ) := by
    ext i
    simp only [ContinuousLinearMap.pi_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, Pi.single_apply]
    by_cases hik : i = k
    · subst hik; simp
    · simp [hik]
  simp only [ContinuousLinearMap.comp_apply, hv, map_smul, smul_eq_mul]

lemma diagMetric_det_isUnit {n : ℕ} {c : Fin n → ℝ} (hc : ∀ i, c i ≠ 0) (x₀ : Point n)
    {g : Coefficients n} {x : Point n} (hdet : IsUnit (g (diagMap c x₀ x)).det) :
    IsUnit (diagMetric c x₀ g x).det := by
  have hfac : diagMetric c x₀ g x =
      Matrix.diagonal c * g (diagMap c x₀ x) * Matrix.diagonal c := by
    ext i j
    simp [diagMetric, Matrix.mul_apply, Matrix.diagonal]
    ring
  rw [hfac, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
  refine (IsUnit.mul (IsUnit.mul ?_ hdet) ?_)
  · exact IsUnit.mk0 _ (Finset.prod_ne_zero_iff.mpr (fun i _ => hc i))
  · exact IsUnit.mk0 _ (Finset.prod_ne_zero_iff.mpr (fun i _ => hc i))

lemma diagMetric_inv {n : ℕ} {c : Fin n → ℝ} (hc : ∀ i, c i ≠ 0) (x₀ : Point n)
    {g : Coefficients n} {x : Point n} (hdet : IsUnit (g (diagMap c x₀ x)).det) (i j : Fin n) :
    (diagMetric c x₀ g x)⁻¹ i j = (c i)⁻¹ * (c j)⁻¹ * (g (diagMap c x₀ x))⁻¹ i j := by
  let M : Matrix (Fin n) (Fin n) ℝ := fun a b => (c a)⁻¹ * (c b)⁻¹ * (g (diagMap c x₀ x))⁻¹ a b
  have hmul : diagMetric c x₀ g x * M = 1 := by
    ext a b
    change ∑ k, diagMetric c x₀ g x a k * M k b = (1 : Matrix (Fin n) (Fin n) ℝ) a b
    simp only [diagMetric, M, Matrix.one_apply]
    have h1 : ∀ k : Fin n,
        c a * c k * g (diagMap c x₀ x) a k * ((c k)⁻¹ * (c b)⁻¹ * (g (diagMap c x₀ x))⁻¹ k b) =
        c a * (c b)⁻¹ * (g (diagMap c x₀ x) a k * (g (diagMap c x₀ x))⁻¹ k b) := by
      intro k
      have hck : c k * (c k)⁻¹ = 1 := mul_inv_cancel₀ (hc k)
      calc c a * c k * g (diagMap c x₀ x) a k * ((c k)⁻¹ * (c b)⁻¹ * (g (diagMap c x₀ x))⁻¹ k b)
          = c a * (c b)⁻¹ * (c k * (c k)⁻¹) * (g (diagMap c x₀ x) a k * (g (diagMap c x₀ x))⁻¹ k b) := by ring
        _ = c a * (c b)⁻¹ * (g (diagMap c x₀ x) a k * (g (diagMap c x₀ x))⁻¹ k b) := by rw [hck, mul_one]
    simp_rw [h1, ← Finset.mul_sum]
    have hinv := congrFun (congrFun (Matrix.mul_nonsing_inv (g (diagMap c x₀ x)) hdet) a) b
    simp only [Matrix.mul_apply, Matrix.one_apply] at hinv
    rw [hinv]
    by_cases hab : a = b
    · subst hab; simp [mul_inv_cancel₀ (hc a)]
    · simp [hab]
  have hinv_eq : (diagMetric c x₀ g x)⁻¹ = M := Matrix.inv_eq_right_inv hmul
  rw [hinv_eq]

lemma christoffel_diagMetric {n : ℕ} {c : Fin n → ℝ} (hc : ∀ i, c i ≠ 0) (x₀ : Point n)
    {g : Coefficients n} {x : Point n}
    (hdiff : ∀ i j, DifferentiableAt ℝ (fun y => g y i j) (diagMap c x₀ x))
    (hdet : IsUnit (g (diagMap c x₀ x)).det) (l i j : Fin n) :
    christoffel (diagMetric c x₀ g) x l i j =
      (c l)⁻¹ * c i * c j * christoffel g (diagMap c x₀ x) l i j := by
  have hp : ∀ a b k, partialAt (fun y => diagMetric c x₀ g y a b) x k =
      c a * c b * c k * partialAt (fun z => g z a b) (diagMap c x₀ x) k := by
    intro a b k
    have hmul_const : (fun y => diagMetric c x₀ g y a b) =
        fun y => (c a * c b) * g (diagMap c x₀ y) a b := rfl
    rw [hmul_const]
    have hd : DifferentiableAt ℝ (fun y => g (diagMap c x₀ y) a b) x :=
      (hdiff a b).comp x (hasFDerivAt_diagMap c x₀ x).differentiableAt
    have hcm : partialAt (fun y => (c a * c b) * g (diagMap c x₀ y) a b) x k =
        (c a * c b) * partialAt (fun y => g (diagMap c x₀ y) a b) x k := by
      unfold partialAt
      have h := (hd.hasFDerivAt.const_mul (c a * c b)).fderiv
      change fderiv ℝ (fun y => (c a * c b) * g (diagMap c x₀ y) a b) x (Pi.single k 1) = _
      rw [h]; simp [smul_eq_mul]
    rw [hcm, partialAt_diagMap c x₀ x (hdiff a b) k]
    ring
  unfold christoffel
  simp_rw [diagMetric_inv hc x₀ hdet, hp]
  rw [mul_div_assoc', Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl; intro k _
  have hck : (c k)⁻¹ * c k = 1 := inv_mul_cancel₀ (hc k)
  calc (c l)⁻¹ * (c k)⁻¹ * (g (diagMap c x₀ x))⁻¹ l k *
        (c j * c k * c i * partialAt (fun z => g z j k) (diagMap c x₀ x) i +
          c i * c k * c j * partialAt (fun z => g z i k) (diagMap c x₀ x) j -
          c i * c j * c k * partialAt (fun z => g z i j) (diagMap c x₀ x) k)
      = (c l)⁻¹ * c i * c j * ((c k)⁻¹ * c k) * ((g (diagMap c x₀ x))⁻¹ l k *
        (partialAt (fun z => g z j k) (diagMap c x₀ x) i +
          partialAt (fun z => g z i k) (diagMap c x₀ x) j -
          partialAt (fun z => g z i j) (diagMap c x₀ x) k)) := by ring
    _ = (c l)⁻¹ * c i * c j * ((g (diagMap c x₀ x))⁻¹ l k *
        (partialAt (fun z => g z j k) (diagMap c x₀ x) i +
          partialAt (fun z => g z i k) (diagMap c x₀ x) j -
          partialAt (fun z => g z i j) (diagMap c x₀ x) k)) := by rw [hck, mul_one]

lemma ricci_diagMetric {n : ℕ} {c : Fin n → ℝ} (hc : ∀ i, c i ≠ 0) (x₀ : Point n)
    {Ω : Set (Point n)} (hΩ : IsOpen Ω) {g : Coefficients n}
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun y => g y i j) Ω)
    (hdet : ∀ y ∈ Ω, IsUnit (g y).det)
    {x : Point n} (hx : diagMap c x₀ x ∈ Ω) (i j : Fin n) :
    ricci (diagMetric c x₀ g) x i j = c i * c j * ricci g (diagMap c x₀ x) i j := by
  have hcont_map : Continuous (diagMap c x₀) := by
    apply continuous_pi; intro k
    exact continuous_const.mul ((continuous_apply k).sub continuous_const)
  have hmem : ∀ᶠ y in 𝓝 x, diagMap c x₀ y ∈ Ω :=
    hcont_map.continuousAt.preimage_mem_nhds (hΩ.mem_nhds hx)
  have hΓ_smooth : ∀ l a b, ContDiffAt ℝ ∞ (fun z => christoffel g z l a b) (diagMap c x₀ x) := by
    intro l a b
    have hdet_cd : ContDiffOn ℝ ∞ (fun z => (g z).det) Ω := by
      have hd : (fun z => (g z).det) = fun z => ∑ σ : Equiv.Perm (Fin n),
          (Equiv.Perm.sign σ : ℝ) * ∏ r, g z (σ r) r := by
        ext z; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
      rw [hd]; apply ContDiffOn.sum; intro σ _; refine contDiffOn_const.mul ?_
      have : ∀ (s : Finset (Fin n)), ContDiffOn ℝ ∞ (fun z => ∏ r ∈ s, g z (σ r) r) Ω := by
        intro s; classical induction s using Finset.induction with
        | empty => simpa using contDiffOn_const
        | @insert a s ha ih => simp_rw [Finset.prod_insert ha]; exact (hg (σ a) a).mul ih
      exact this Finset.univ
    have hadj_cd : ∀ p q, ContDiffOn ℝ ∞ (fun z => (g z).adjugate p q) Ω := by
      intro p q
      have ha : (fun z => (g z).adjugate p q) = fun z => ((g z).updateRow q (Pi.single p 1)).det := by
        ext z; rw [Matrix.adjugate_apply]
      rw [ha]
      have hd : (fun z => ((g z).updateRow q (Pi.single p 1)).det) =
          fun z => ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) *
            ∏ r, (g z).updateRow q (Pi.single p 1) (σ r) r := by
        ext z; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
      rw [hd]; apply ContDiffOn.sum; intro σ _; refine contDiffOn_const.mul ?_
      have : ∀ (s : Finset (Fin n)), ContDiffOn ℝ ∞ (fun z => ∏ r ∈ s,
          (g z).updateRow q (Pi.single p 1) (σ r) r) Ω := by
        intro s; classical induction s using Finset.induction with
        | empty => simpa using contDiffOn_const
        | @insert u s hu ih =>
          simp_rw [Finset.prod_insert hu]
          refine (?_ : ContDiffOn ℝ ∞ _ Ω).mul ih
          by_cases hq : σ u = q
          · simp [hq, Matrix.updateRow_self]; exact contDiffOn_const
          · simp [Matrix.updateRow_ne hq]; exact hg (σ u) u
      exact this Finset.univ
    have hinv_cd : ∀ p q, ContDiffOn ℝ ∞ (fun z => (g z)⁻¹ p q) Ω := fun p q =>
      ((hdet_cd.inv (fun z hz => (hdet z hz).ne_zero)).mul (hadj_cd p q)).congr
        (fun z _ => by simp [Matrix.inv_def, Ring.inverse_eq_inv'])
    have hp_cd : ∀ p q r, ContDiffOn ℝ ∞ (fun z => partialAt (fun w => g w p q) z r) Ω := by
      intro p q r z hz
      unfold partialAt
      have h1 := ((hg p q).contDiffAt (hΩ.mem_nhds hz)).fderiv_right (m := ∞) (by simp)
      exact ((ContinuousLinearMap.apply ℝ ℝ (Pi.single r (1 : ℝ))).contDiff.contDiffAt.comp z h1).contDiffWithinAt
    refine (((ContDiffOn.sum fun k _ => (hinv_cd l k).mul
      (((hp_cd b k a).add (hp_cd a k b)).sub (hp_cd a b k))).div_const 2).contDiffAt
      (hΩ.mem_nhds hx))
  have hpΓ : ∀ l a b d,
      partialAt (fun y => christoffel (diagMetric c x₀ g) y l a b) x d =
      (c l)⁻¹ * c a * c b * c d * partialAt (fun z => christoffel g z l a b) (diagMap c x₀ x) d := by
    intro l a b d
    have hcongr : (fun y => christoffel (diagMetric c x₀ g) y l a b) =ᶠ[𝓝 x]
        fun y => ((c l)⁻¹ * c a * c b) * christoffel g (diagMap c x₀ y) l a b := by
      filter_upwards [hmem] with y hy
      exact christoffel_diagMetric hc x₀
        (fun p q => ((hg p q).contDiffAt (hΩ.mem_nhds hy)).differentiableAt (by simp))
        (hdet _ hy) l a b
    have hcongr_p : partialAt (fun y => christoffel (diagMetric c x₀ g) y l a b) x d =
        partialAt (fun y => ((c l)⁻¹ * c a * c b) * christoffel g (diagMap c x₀ y) l a b) x d := by
      unfold partialAt; rw [hcongr.fderiv_eq]
    rw [hcongr_p]
    have hd_z : DifferentiableAt ℝ (fun z => christoffel g z l a b) (diagMap c x₀ x) :=
      (hΓ_smooth l a b).differentiableAt (by simp)
    have hd_y : DifferentiableAt ℝ (fun y => christoffel g (diagMap c x₀ y) l a b) x :=
      hd_z.comp x (hasFDerivAt_diagMap c x₀ x).differentiableAt
    have hcm : partialAt (fun y => ((c l)⁻¹ * c a * c b) * christoffel g (diagMap c x₀ y) l a b) x d =
        ((c l)⁻¹ * c a * c b) * partialAt (fun y => christoffel g (diagMap c x₀ y) l a b) x d := by
      unfold partialAt
      have h := (hd_y.hasFDerivAt.const_mul ((c l)⁻¹ * c a * c b)).fderiv
      change fderiv ℝ (fun y => ((c l)⁻¹ * c a * c b) * christoffel g (diagMap c x₀ y) l a b) x
        (Pi.single d 1) = _
      rw [h]; simp [smul_eq_mul]
    rw [hcm, partialAt_diagMap c x₀ x hd_z d]
    ring
  have hΓ_at : ∀ l a b, christoffel (diagMetric c x₀ g) x l a b =
      (c l)⁻¹ * c a * c b * christoffel g (diagMap c x₀ x) l a b :=
    fun l a b => christoffel_diagMetric hc x₀
      (fun p q => ((hg p q).contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp))
      (hdet _ hx) l a b
  unfold ricci
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro k _
  rw [hpΓ k i j k, hpΓ k k j i]
  have hck : (c k)⁻¹ * c k = 1 := inv_mul_cancel₀ (hc k)
  have hsum : ∑ l, (christoffel (diagMetric c x₀ g) x k k l * christoffel (diagMetric c x₀ g) x l i j -
        christoffel (diagMetric c x₀ g) x k i l * christoffel (diagMetric c x₀ g) x l k j) =
      c i * c j * ∑ l, (christoffel g (diagMap c x₀ x) k k l * christoffel g (diagMap c x₀ x) l i j -
        christoffel g (diagMap c x₀ x) k i l * christoffel g (diagMap c x₀ x) l k j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro l _
    rw [hΓ_at k k l, hΓ_at l i j, hΓ_at k i l, hΓ_at l k j]
    have hcl : (c l)⁻¹ * c l = 1 := inv_mul_cancel₀ (hc l)
    calc (c k)⁻¹ * c k * c l * christoffel g (diagMap c x₀ x) k k l *
          ((c l)⁻¹ * c i * c j * christoffel g (diagMap c x₀ x) l i j) -
          (c k)⁻¹ * c i * c l * christoffel g (diagMap c x₀ x) k i l *
          ((c l)⁻¹ * c k * c j * christoffel g (diagMap c x₀ x) l k j)
        = c i * c j * ((c k)⁻¹ * c k) * ((c l)⁻¹ * c l) *
          (christoffel g (diagMap c x₀ x) k k l * christoffel g (diagMap c x₀ x) l i j -
            christoffel g (diagMap c x₀ x) k i l * christoffel g (diagMap c x₀ x) l k j) := by ring
      _ = c i * c j * (christoffel g (diagMap c x₀ x) k k l * christoffel g (diagMap c x₀ x) l i j -
            christoffel g (diagMap c x₀ x) k i l * christoffel g (diagMap c x₀ x) l k j) := by
          rw [hck, hcl, mul_one, mul_one]
  rw [hsum]
  calc (c k)⁻¹ * c i * c j * c k * partialAt (fun z => christoffel g z k i j) (diagMap c x₀ x) k -
        (c k)⁻¹ * c k * c j * c i * partialAt (fun z => christoffel g z k k j) (diagMap c x₀ x) i +
        c i * c j * ∑ l, (christoffel g (diagMap c x₀ x) k k l * christoffel g (diagMap c x₀ x) l i j -
          christoffel g (diagMap c x₀ x) k i l * christoffel g (diagMap c x₀ x) l k j)
      = c i * c j * (((c k)⁻¹ * c k) * partialAt (fun z => christoffel g z k i j) (diagMap c x₀ x) k -
          ((c k)⁻¹ * c k) * partialAt (fun z => christoffel g z k k j) (diagMap c x₀ x) i +
          ∑ l, (christoffel g (diagMap c x₀ x) k k l * christoffel g (diagMap c x₀ x) l i j -
            christoffel g (diagMap c x₀ x) k i l * christoffel g (diagMap c x₀ x) l k j)) := by ring
    _ = c i * c j * (partialAt (fun z => christoffel g z k i j) (diagMap c x₀ x) k -
          partialAt (fun z => christoffel g z k k j) (diagMap c x₀ x) i +
          ∑ l, (christoffel g (diagMap c x₀ x) k k l * christoffel g (diagMap c x₀ x) l i j -
            christoffel g (diagMap c x₀ x) k i l * christoffel g (diagMap c x₀ x) l k j)) := by
        rw [hck, one_mul, one_mul]

-- Part 4: Analytic uniqueness of Gaussian-normal Ricci-flat metrics

def snoc5 (y : Point 4) (w : ℝ) : Point 5 :=
  fun i => Fin.lastCases w y i

lemma snoc5_castSucc (y : Point 4) (w : ℝ) (i : Fin 4) :
    snoc5 y w i.castSucc = y i := by simp [snoc5]

lemma snoc5_last (y : Point 4) (w : ℝ) :
    snoc5 y w 4 = w := by
  change Fin.lastCases w y (Fin.last 4) = w
  exact Fin.lastCases_last

lemma snoc5_last' (y : Point 4) (w : ℝ) :
    snoc5 y w (Fin.last 4) = w := Fin.lastCases_last

def cylinder (U : Set (Point 4)) (ε : ℝ) : Set (Point 5) :=
  {x : Point 5 | (fun i : Fin 4 => x i.castSucc) ∈ U ∧ |x 4| < ε}

lemma isOpen_cylinder {U : Set (Point 4)} {ε : ℝ} (hU : IsOpen U) : IsOpen (cylinder U ε) := by
  have h1 : Continuous (fun x : Point 5 => fun i : Fin 4 => x i.castSucc) :=
    continuous_pi fun i => continuous_apply i.castSucc
  have h2 : Continuous (fun x : Point 5 => |x 4|) := (continuous_apply 4).abs
  exact (hU.preimage h1).inter (isOpen_lt h2 continuous_const)

lemma snoc_mem_cylinder {U : Set (Point 4)} {ε : ℝ} {y : Point 4} {w : ℝ}
    (hy : y ∈ U) (hw : |w| < ε) : snoc5 y w ∈ cylinder U ε := by
  refine ⟨?_, ?_⟩
  · have : (fun i : Fin 4 => snoc5 y w i.castSucc) = y := by ext i; exact snoc5_castSucc y w i
    rwa [this]
  · simpa [snoc5_last] using hw

lemma hasDerivAt_snoc (y : Point 4) (w : ℝ) :
    HasDerivAt (fun t : ℝ => snoc5 y t) (Pi.single (M := fun _ : Fin 5 => ℝ) (4 : Fin 5) (1 : ℝ)) w := by
  rw [hasDerivAt_pi]
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · have heq : (fun t : ℝ => snoc5 y t (Fin.last 4)) = id := by ext t; exact snoc5_last y t
    have hs : (Pi.single (M := fun _ : Fin 5 => ℝ) (4 : Fin 5) (1 : ℝ)) (Fin.last 4) = 1 := by
      simp [Pi.single_apply]
    rw [heq, hs]; exact hasDerivAt_id w
  · have heq : (fun t : ℝ => snoc5 y t j.castSucc) = fun _ => y j := by ext t; exact snoc5_castSucc y t j
    have hne : j.castSucc ≠ (4 : Fin 5) := Fin.castSucc_ne_last j
    have hs : (Pi.single (M := fun _ : Fin 5 => ℝ) (4 : Fin 5) (1 : ℝ)) j.castSucc = 0 := by
      simp [Pi.single_apply, hne]
    rw [heq, hs]; exact hasDerivAt_const w (y j)

lemma partialAt_four_eq_deriv {f : Point 5 → ℝ} {y : Point 4} {w : ℝ}
    (hf : DifferentiableAt ℝ f (snoc5 y w)) :
    partialAt f (snoc5 y w) 4 = deriv (fun t => f (snoc5 y t)) w := by
  unfold partialAt
  have hc := hf.hasFDerivAt.comp_hasDerivAt w (hasDerivAt_snoc y w)
  exact hc.deriv.symm

lemma hasFDerivAt_snoc_left (w : ℝ) (y : Point 4) :
    HasFDerivAt (fun z : Point 4 => snoc5 z w)
      (ContinuousLinearMap.pi fun i => Fin.lastCases (0 : Point 4 →L[ℝ] ℝ)
        (fun j => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) j) i) y := by
  rw [hasFDerivAt_pi]
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · have heq : (fun z : Point 4 => snoc5 z w (Fin.last 4)) = fun _ => w := by ext z; exact snoc5_last z w
    rw [heq, Fin.lastCases_last]; exact hasFDerivAt_const w y
  · have heq : (fun z : Point 4 => snoc5 z w j.castSucc) = fun z => z j := by ext z; exact snoc5_castSucc z w j
    rw [heq, Fin.lastCases_castSucc]
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) j).hasFDerivAt

lemma partialAt_castSucc_eq_snoc {f : Point 5 → ℝ} {y : Point 4} {w : ℝ}
    (hf : DifferentiableAt ℝ f (snoc5 y w)) (c : Fin 4) :
    partialAt f (snoc5 y w) c.castSucc = partialAt (fun z => f (snoc5 z w)) y c := by
  unfold partialAt
  have hcomp := (hf.hasFDerivAt.comp y (hasFDerivAt_snoc_left w y)).fderiv
  change _ = fderiv ℝ (f ∘ fun z => snoc5 z w) y (Pi.single c 1)
  rw [hcomp]
  have hv : (ContinuousLinearMap.pi fun i => Fin.lastCases (0 : Point 4 →L[ℝ] ℝ)
        (fun j => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) j) i)
      (Pi.single (M := fun _ : Fin 4 => ℝ) c 1) = Pi.single (M := fun _ : Fin 5 => ℝ) c.castSucc (1 : ℝ) := by
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [ContinuousLinearMap.pi_apply, Fin.lastCases_last, ContinuousLinearMap.zero_apply,
          Pi.single_eq_of_ne (Fin.castSucc_ne_last c).symm]
    · simp only [ContinuousLinearMap.pi_apply, Fin.lastCases_castSucc,
        ContinuousLinearMap.proj_apply, Pi.single_apply, Fin.castSucc_inj]
  simp [hv]

lemma partialAt_comm_aux {n : ℕ} {f : Point n → ℝ} {x : Point n} {i j : Fin n}
    (hf : ContDiffAt ℝ ∞ f x) :
    partialAt (fun y => partialAt f y j) x i = partialAt (fun y => partialAt f y i) x j := by
  have hsymm : IsSymmSndFDerivAt ℝ f x :=
    hf.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr le_top)
  have h1 : ∀ a b : Fin n, partialAt (fun y => partialAt f y b) x a =
      fderiv ℝ (fderiv ℝ f) x (Pi.single a 1) (Pi.single b 1) := by
    intro a b
    unfold partialAt
    let ev : (Point n →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (Pi.single b (1 : ℝ))
    have hdf : DifferentiableAt ℝ (fderiv ℝ f) x :=
      (hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
    have hcomp := (ev.hasFDerivAt.comp x hdf.hasFDerivAt).fderiv
    change fderiv ℝ (ev ∘ fderiv ℝ f) x (Pi.single a 1) = _
    rw [hcomp]; rfl
  rw [h1 i j, h1 j i]
  exact hsymm.eq (Pi.single i 1) (Pi.single j 1)

lemma contDiffOn_partialAt_aux {n : ℕ} {Ω : Set (Point n)} {f : Point n → ℝ} {i : Fin n}
    (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ ∞ f Ω) :
    ContDiffOn ℝ ∞ (fun y => partialAt f y i) Ω := by
  intro x hx
  unfold partialAt
  have h1 := (hf.contDiffAt (hΩ.mem_nhds hx)).fderiv_right (m := ∞) (by simp)
  exact ((ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))).contDiff.contDiffAt.comp x h1).contDiffWithinAt

lemma contDiffOn_slice {U : Set (Point 4)} {ε : ℝ} {f : Point 5 → ℝ}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f (cylinder U ε)) {y : Point 4} (hy : y ∈ U) :
    ContDiffOn ℝ ∞ (fun w => f (snoc5 y w)) (Metric.ball 0 ε) := by
  have hsnoc : ContDiff ℝ ∞ (fun w : ℝ => snoc5 y w) := by
    apply contDiff_pi.mpr; intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have : (fun w : ℝ => snoc5 y w (Fin.last 4)) = id := by ext w; exact snoc5_last y w
      rw [this]; exact contDiff_id
    · have : (fun w : ℝ => snoc5 y w j.castSucc) = fun _ => y j := by ext w; exact snoc5_castSucc y w j
      rw [this]; exact contDiff_const
  exact hf.comp hsnoc.contDiffOn (fun w hw => snoc_mem_cylinder hy (by simpa [Metric.mem_ball] using hw))

lemma iteratedDeriv_partialAt_four {U : Set (Point 4)} {ε : ℝ} (hε : 0 < ε) (hU : IsOpen U)
    {f : Point 5 → ℝ} (hf : ContDiffOn ℝ ∞ f (cylinder U ε)) {y : Point 4} (hy : y ∈ U) (k : ℕ) :
    iteratedDeriv k (fun w => partialAt f (snoc5 y w) 4) 0 =
      iteratedDeriv (k + 1) (fun w => f (snoc5 y w)) 0 := by
  have hev : (fun w => partialAt f (snoc5 y w) 4) =ᶠ[𝓝 (0 : ℝ)]
      deriv (fun w => f (snoc5 y w)) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε)] with w hw
    have hmem : snoc5 y w ∈ cylinder U ε := snoc_mem_cylinder hy (by simpa [Metric.mem_ball] using hw)
    exact partialAt_four_eq_deriv ((hf.contDiffAt ((isOpen_cylinder hU).mem_nhds hmem)).differentiableAt (by simp))
  rw [hev.iteratedDeriv_eq k, ← iteratedDeriv_succ']

lemma iteratedDeriv_partialAt_tangential {U : Set (Point 4)} {ε : ℝ} (hε : 0 < ε) (hU : IsOpen U)
    (c : Fin 4) : ∀ (k : ℕ) {f : Point 5 → ℝ}, ContDiffOn ℝ ∞ f (cylinder U ε) →
      ∀ y ∈ U,
        iteratedDeriv k (fun w => partialAt f (snoc5 y w) c.castSucc) 0 =
        partialAt (fun z => iteratedDeriv k (fun w => f (snoc5 z w)) 0) y c := by
  intro k
  induction k with
  | zero =>
    intro f hf y hy
    simp only [iteratedDeriv_zero]
    have hmem : snoc5 y 0 ∈ cylinder U ε := snoc_mem_cylinder hy (by simpa using hε)
    exact partialAt_castSucc_eq_snoc
      ((hf.contDiffAt ((isOpen_cylinder hU).mem_nhds hmem)).differentiableAt (by simp)) c
  | succ k ih =>
    intro f hf y hy
    have hfc : ContDiffOn ℝ ∞ (fun x => partialAt f x c.castSucc) (cylinder U ε) :=
      contDiffOn_partialAt_aux (isOpen_cylinder hU) hf
    have hf4 : ContDiffOn ℝ ∞ (fun x => partialAt f x 4) (cylinder U ε) :=
      contDiffOn_partialAt_aux (isOpen_cylinder hU) hf
    rw [← iteratedDeriv_partialAt_four hε hU hfc hy k]
    have hcomm_ev : (fun w => partialAt (fun x => partialAt f x c.castSucc) (snoc5 y w) 4) =ᶠ[𝓝 (0 : ℝ)]
        (fun w => partialAt (fun x => partialAt f x 4) (snoc5 y w) c.castSucc) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε)] with w hw
      have hmem : snoc5 y w ∈ cylinder U ε := snoc_mem_cylinder hy (by simpa [Metric.mem_ball] using hw)
      exact partialAt_comm_aux (hf.contDiffAt ((isOpen_cylinder hU).mem_nhds hmem))
    rw [hcomm_ev.iteratedDeriv_eq k, ih hf4 y hy]
    have hcongr : (fun z => iteratedDeriv k (fun w => partialAt f (snoc5 z w) 4) 0) =ᶠ[𝓝 y]
        (fun z => iteratedDeriv (k + 1) (fun w => f (snoc5 z w)) 0) := by
      filter_upwards [hU.mem_nhds hy] with z hz
      exact iteratedDeriv_partialAt_four hε hU hf hz k
    change fderiv ℝ (fun z => iteratedDeriv k (fun w => partialAt f (snoc5 z w) 4) 0) y (Pi.single c 1) =
      fderiv ℝ (fun z => iteratedDeriv (k + 1) (fun w => f (snoc5 z w)) 0) y (Pi.single c 1)
    rw [hcongr.fderiv_eq]

def AgreesToOrder (U : Set (Point 4)) (N : ℕ) (f₁ f₂ : Point 5 → ℝ) : Prop :=
  ∀ k ≤ N, ∀ y ∈ U,
    iteratedDeriv k (fun w => f₁ (snoc5 y w)) 0 =
    iteratedDeriv k (fun w => f₂ (snoc5 y w)) 0

lemma contDiffAt_of_infty {f : ℝ → ℝ} {w : ℝ} (hf : ContDiffAt ℝ ∞ f w) (k : ℕ) :
    ContDiffAt ℝ k f w :=
  hf.of_le (WithTop.coe_le_coe.mpr (le_top : (k : ℕ∞) ≤ ⊤))

lemma agreesToOrder_mono {U : Set (Point 4)} {N M : ℕ} {f₁ f₂ : Point 5 → ℝ}
    (h : AgreesToOrder U N f₁ f₂) (hMN : M ≤ N) : AgreesToOrder U M f₁ f₂ :=
  fun k hk => h k (hk.trans hMN)

lemma agreesToOrder_add {U : Set (Point 4)} {ε : ℝ} (hε : 0 < ε) (hU : IsOpen U) {N : ℕ}
    {f₁ f₂ g₁ g₂ : Point 5 → ℝ}
    (hf₁ : ContDiffOn ℝ ∞ f₁ (cylinder U ε)) (hf₂ : ContDiffOn ℝ ∞ f₂ (cylinder U ε))
    (hg₁ : ContDiffOn ℝ ∞ g₁ (cylinder U ε)) (hg₂ : ContDiffOn ℝ ∞ g₂ (cylinder U ε))
    (hf : AgreesToOrder U N f₁ f₂) (hg : AgreesToOrder U N g₁ g₂) :
    AgreesToOrder U N (fun x => f₁ x + g₁ x) (fun x => f₂ x + g₂ x) := by
  intro k hk y hy
  have h1 := contDiffAt_of_infty ((contDiffOn_slice hU hf₁ hy).contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε))) k
  have h2 := contDiffAt_of_infty ((contDiffOn_slice hU hg₁ hy).contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε))) k
  have h3 := contDiffAt_of_infty ((contDiffOn_slice hU hf₂ hy).contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε))) k
  have h4 := contDiffAt_of_infty ((contDiffOn_slice hU hg₂ hy).contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε))) k
  rw [iteratedDeriv_fun_add h1 h2, iteratedDeriv_fun_add h3 h4, hf k hk y hy, hg k hk y hy]

lemma agreesToOrder_sub {U : Set (Point 4)} {ε : ℝ} (hε : 0 < ε) (hU : IsOpen U) {N : ℕ}
    {f₁ f₂ g₁ g₂ : Point 5 → ℝ}
    (hf₁ : ContDiffOn ℝ ∞ f₁ (cylinder U ε)) (hf₂ : ContDiffOn ℝ ∞ f₂ (cylinder U ε))
    (hg₁ : ContDiffOn ℝ ∞ g₁ (cylinder U ε)) (hg₂ : ContDiffOn ℝ ∞ g₂ (cylinder U ε))
    (hf : AgreesToOrder U N f₁ f₂) (hg : AgreesToOrder U N g₁ g₂) :
    AgreesToOrder U N (fun x => f₁ x - g₁ x) (fun x => f₂ x - g₂ x) := by
  intro k hk y hy
  have h1 := contDiffAt_of_infty ((contDiffOn_slice hU hf₁ hy).contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε))) k
  have h2 := contDiffAt_of_infty ((contDiffOn_slice hU hg₁ hy).contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε))) k
  have h3 := contDiffAt_of_infty ((contDiffOn_slice hU hf₂ hy).contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε))) k
  have h4 := contDiffAt_of_infty ((contDiffOn_slice hU hg₂ hy).contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε))) k
  rw [iteratedDeriv_fun_sub h1 h2, iteratedDeriv_fun_sub h3 h4, hf k hk y hy, hg k hk y hy]

lemma agreesToOrder_mul {U : Set (Point 4)} {ε : ℝ} (hε : 0 < ε) (hU : IsOpen U) {N : ℕ}
    {f₁ f₂ g₁ g₂ : Point 5 → ℝ}
    (hf₁ : ContDiffOn ℝ ∞ f₁ (cylinder U ε)) (hf₂ : ContDiffOn ℝ ∞ f₂ (cylinder U ε))
    (hg₁ : ContDiffOn ℝ ∞ g₁ (cylinder U ε)) (hg₂ : ContDiffOn ℝ ∞ g₂ (cylinder U ε))
    (hf : AgreesToOrder U N f₁ f₂) (hg : AgreesToOrder U N g₁ g₂) :
    AgreesToOrder U N (fun x => f₁ x * g₁ x) (fun x => f₂ x * g₂ x) := by
  intro k hk y hy
  have h1 := contDiffAt_of_infty ((contDiffOn_slice hU hf₁ hy).contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε))) k
  have h2 := contDiffAt_of_infty ((contDiffOn_slice hU hg₁ hy).contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε))) k
  have h3 := contDiffAt_of_infty ((contDiffOn_slice hU hf₂ hy).contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε))) k
  have h4 := contDiffAt_of_infty ((contDiffOn_slice hU hg₂ hy).contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε))) k
  change iteratedDeriv k ((fun w => f₁ (snoc5 y w)) * (fun w => g₁ (snoc5 y w))) 0 =
    iteratedDeriv k ((fun w => f₂ (snoc5 y w)) * (fun w => g₂ (snoc5 y w))) 0
  rw [iteratedDeriv_mul h1 h2, iteratedDeriv_mul h3 h4]
  apply Finset.sum_congr rfl; intro i hi
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [hf i (hik.trans hk) y hy, hg (k - i) ((Nat.sub_le k i).trans hk) y hy]

lemma agreesToOrder_sum {U : Set (Point 4)} {ε : ℝ} (hε : 0 < ε) (hU : IsOpen U) {N : ℕ}
    {ι : Type*} (s : Finset ι) (f₁ f₂ : ι → Point 5 → ℝ)
    (hf₁ : ∀ a ∈ s, ContDiffOn ℝ ∞ (f₁ a) (cylinder U ε))
    (hf₂ : ∀ a ∈ s, ContDiffOn ℝ ∞ (f₂ a) (cylinder U ε))
    (hf : ∀ a ∈ s, AgreesToOrder U N (f₁ a) (f₂ a)) :
    AgreesToOrder U N (fun x => ∑ a ∈ s, f₁ a x) (fun x => ∑ a ∈ s, f₂ a x) := by
  classical
  induction s using Finset.induction with
  | empty => intro k _ y _; simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    refine agreesToOrder_add hε hU (hf₁ a (Finset.mem_insert_self _ _))
      (hf₂ a (Finset.mem_insert_self _ _))
      (ContDiffOn.sum fun b hb => hf₁ b (Finset.mem_insert_of_mem hb))
      (ContDiffOn.sum fun b hb => hf₂ b (Finset.mem_insert_of_mem hb))
      (hf a (Finset.mem_insert_self _ _))
      (ih (fun b hb => hf₁ b (Finset.mem_insert_of_mem hb))
        (fun b hb => hf₂ b (Finset.mem_insert_of_mem hb))
        (fun b hb => hf b (Finset.mem_insert_of_mem hb)))

lemma contDiffOn_finset_prod_aux {Ω : Set (Point 5)} {ι : Type*} (s : Finset ι)
    (g : ι → Point 5 → ℝ) (hg : ∀ b ∈ s, ContDiffOn ℝ ∞ (g b) Ω) :
    ContDiffOn ℝ ∞ (fun x => ∏ b ∈ s, g b x) Ω := by
  classical
  induction s using Finset.induction with
  | empty => simpa using contDiffOn_const
  | @insert c t hc ih =>
    simp_rw [Finset.prod_insert hc]
    exact (hg c (Finset.mem_insert_self _ _)).mul (ih (fun b hb => hg b (Finset.mem_insert_of_mem hb)))

lemma agreesToOrder_prod {U : Set (Point 4)} {ε : ℝ} (hε : 0 < ε) (hU : IsOpen U) {N : ℕ}
    {ι : Type*} (s : Finset ι) (f₁ f₂ : ι → Point 5 → ℝ)
    (hf₁ : ∀ a ∈ s, ContDiffOn ℝ ∞ (f₁ a) (cylinder U ε))
    (hf₂ : ∀ a ∈ s, ContDiffOn ℝ ∞ (f₂ a) (cylinder U ε))
    (hf : ∀ a ∈ s, AgreesToOrder U N (f₁ a) (f₂ a)) :
    AgreesToOrder U N (fun x => ∏ a ∈ s, f₁ a x) (fun x => ∏ a ∈ s, f₂ a x) := by
  classical
  induction s using Finset.induction with
  | empty => intro k _ y _; simp
  | @insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    refine agreesToOrder_mul hε hU (hf₁ a (Finset.mem_insert_self _ _))
      (hf₂ a (Finset.mem_insert_self _ _))
      (contDiffOn_finset_prod_aux s f₁ (fun b hb => hf₁ b (Finset.mem_insert_of_mem hb)))
      (contDiffOn_finset_prod_aux s f₂ (fun b hb => hf₂ b (Finset.mem_insert_of_mem hb)))
      (hf a (Finset.mem_insert_self _ _))
      (ih (fun b hb => hf₁ b (Finset.mem_insert_of_mem hb))
        (fun b hb => hf₂ b (Finset.mem_insert_of_mem hb))
        (fun b hb => hf b (Finset.mem_insert_of_mem hb)))

lemma agreesToOrder_inv {U : Set (Point 4)} {ε : ℝ} (hε : 0 < ε) (hU : IsOpen U) {N : ℕ}
    {f₁ f₂ : Point 5 → ℝ}
    (hf₁ : ContDiffOn ℝ ∞ f₁ (cylinder U ε)) (hf₂ : ContDiffOn ℝ ∞ f₂ (cylinder U ε))
    (hne₁ : ∀ x ∈ cylinder U ε, f₁ x ≠ 0) (hne₂ : ∀ x ∈ cylinder U ε, f₂ x ≠ 0)
    (hf : AgreesToOrder U N f₁ f₂) :
    AgreesToOrder U N (fun x => (f₁ x)⁻¹) (fun x => (f₂ x)⁻¹) := by
  intro k hk y hy
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero =>
      simp only [iteratedDeriv_zero]
      have h0 := hf 0 (Nat.zero_le N) y hy
      simp only [iteratedDeriv_zero] at h0
      rw [h0]
    | succ k =>
      have hcd₁ := contDiffAt_of_infty ((contDiffOn_slice hU hf₁ hy).contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε))) (k + 1)
      have hcd₂ := contDiffAt_of_infty ((contDiffOn_slice hU hf₂ hy).contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε))) (k + 1)
      have hcd₁' : ContDiffAt ℝ (k + 1 : ℕ) (fun w => (f₁ (snoc5 y w))⁻¹) 0 :=
        contDiffAt_of_infty ((contDiffOn_slice hU (hf₁.inv hne₁) hy).contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε))) (k + 1)
      have hcd₂' : ContDiffAt ℝ (k + 1 : ℕ) (fun w => (f₂ (snoc5 y w))⁻¹) 0 :=
        contDiffAt_of_infty ((contDiffOn_slice hU (hf₂.inv hne₂) hy).contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε))) (k + 1)
      have hprod_eq : ∀ (f : Point 5 → ℝ) (hne : ∀ x ∈ cylinder U ε, f x ≠ 0),
          iteratedDeriv (k + 1) ((fun w => f (snoc5 y w)) * (fun w => (f (snoc5 y w))⁻¹)) 0 = 0 := by
        intro f hne
        have hev : ((fun w => f (snoc5 y w)) * (fun w => (f (snoc5 y w))⁻¹)) =ᶠ[𝓝 (0 : ℝ)]
            fun _ => (1 : ℝ) := by
          filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε)] with w hw
          have hmem := snoc_mem_cylinder hy (by simpa [Metric.mem_ball] using hw)
          exact mul_inv_cancel₀ (hne _ hmem)
        rw [hev.iteratedDeriv_eq (k + 1), iteratedDeriv_const]
        simp
      have he1 := hprod_eq f₁ hne₁
      have he2 := hprod_eq f₂ hne₂
      rw [iteratedDeriv_mul hcd₁ hcd₁'] at he1
      rw [iteratedDeriv_mul hcd₂ hcd₂'] at he2
      rw [Finset.sum_range_succ'] at he1 he2
      have htail : ∑ i ∈ Finset.range (k + 1),
            ↑((k + 1).choose (i + 1)) * iteratedDeriv (i + 1) (fun w => f₁ (snoc5 y w)) 0 *
              iteratedDeriv (k + 1 - (i + 1)) (fun w => (f₁ (snoc5 y w))⁻¹) 0 =
          ∑ i ∈ Finset.range (k + 1),
            ↑((k + 1).choose (i + 1)) * iteratedDeriv (i + 1) (fun w => f₂ (snoc5 y w)) 0 *
              iteratedDeriv (k + 1 - (i + 1)) (fun w => (f₂ (snoc5 y w))⁻¹) 0 := by
        apply Finset.sum_congr rfl; intro i hi
        have hi_lt : i < k + 1 := Finset.mem_range.mp hi
        have hsub_lt : k + 1 - (i + 1) < k + 1 := by omega
        rw [hf (i + 1) (by omega) y hy, ih (k + 1 - (i + 1)) hsub_lt (by omega)]
      have h0 : f₁ (snoc5 y 0) = f₂ (snoc5 y 0) := by
        simpa [iteratedDeriv_zero] using hf 0 (Nat.zero_le N) y hy
      have hne0 : f₁ (snoc5 y 0) ≠ 0 := hne₁ _ (snoc_mem_cylinder hy (by simpa using hε))
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, iteratedDeriv_zero] at he1 he2
      rw [← h0, ← htail] at he2
      have hmul : f₁ (snoc5 y 0) * (iteratedDeriv (k + 1) (fun w => (f₁ (snoc5 y w))⁻¹) 0 -
          iteratedDeriv (k + 1) (fun w => (f₂ (snoc5 y w))⁻¹) 0) = 0 := by linarith
      rcases mul_eq_zero.mp hmul with h | h
      · exact absurd h hne0
      · linarith

lemma agreesToOrder_tangential {U : Set (Point 4)} {ε : ℝ} (hε : 0 < ε) (hU : IsOpen U) {N : ℕ}
    {f₁ f₂ : Point 5 → ℝ}
    (hf₁ : ContDiffOn ℝ ∞ f₁ (cylinder U ε)) (hf₂ : ContDiffOn ℝ ∞ f₂ (cylinder U ε))
    (hf : AgreesToOrder U N f₁ f₂) (c : Fin 4) :
    AgreesToOrder U N (fun x => partialAt f₁ x c.castSucc) (fun x => partialAt f₂ x c.castSucc) := by
  intro k hk y hy
  rw [iteratedDeriv_partialAt_tangential hε hU c k hf₁ y hy,
      iteratedDeriv_partialAt_tangential hε hU c k hf₂ y hy]
  unfold partialAt
  have hcongr : (fun z => iteratedDeriv k (fun w => f₁ (snoc5 z w)) 0) =ᶠ[𝓝 y]
      (fun z => iteratedDeriv k (fun w => f₂ (snoc5 z w)) 0) := by
    filter_upwards [hU.mem_nhds hy] with z hz
    exact hf k hk z hz
  rw [hcongr.fderiv_eq]

lemma agreesToOrder_normal {U : Set (Point 4)} {ε : ℝ} (hε : 0 < ε) (hU : IsOpen U) {N : ℕ}
    {f₁ f₂ : Point 5 → ℝ}
    (hf₁ : ContDiffOn ℝ ∞ f₁ (cylinder U ε)) (hf₂ : ContDiffOn ℝ ∞ f₂ (cylinder U ε))
    (hf : AgreesToOrder U (N + 1) f₁ f₂) :
    AgreesToOrder U N (fun x => partialAt f₁ x 4) (fun x => partialAt f₂ x 4) := by
  intro k hk y hy
  rw [iteratedDeriv_partialAt_four hε hU hf₁ hy k, iteratedDeriv_partialAt_four hε hU hf₂ hy k]
  exact hf (k + 1) (Nat.add_le_add_right hk 1) y hy

lemma gn_inv_last {M : Matrix (Fin 5) (Fin 5) ℝ} (hsym : M.IsSymm) (hdet : IsUnit M.det)
    (h44 : M 4 4 = 1) (h4i : ∀ i : Fin 4, M i.castSucc 4 = 0) :
    M⁻¹ 4 4 = 1 ∧ (∀ i : Fin 4, M⁻¹ 4 i.castSucc = 0) ∧ (∀ i : Fin 4, M⁻¹ i.castSucc 4 = 0) := by
  have hrow : ∀ i : Fin 4, M 4 i.castSucc = 0 := by
    intro i; rw [← hsym.apply 4 i.castSucc]; exact h4i i
  have hmul := Matrix.mul_nonsing_inv M hdet
  have h4 : ∀ j : Fin 5, M⁻¹ 4 j = if 4 = j then 1 else 0 := by
    intro j
    have h := congrFun (congrFun hmul 4) j
    simp only [Matrix.mul_apply, Matrix.one_apply] at h
    rw [Fin.sum_univ_castSucc] at h
    have hsum0 : ∑ i : Fin 4, M 4 i.castSucc * M⁻¹ i.castSucc j = 0 := by
      apply Finset.sum_eq_zero; intro i _; simp [hrow i]
    rw [hsum0, zero_add] at h
    change M 4 4 * M⁻¹ 4 j = _ at h
    rw [h44, one_mul] at h
    exact h
  have hsym_inv : (M⁻¹).IsSymm := by
    change (M⁻¹)ᵀ = M⁻¹; rw [Matrix.transpose_nonsing_inv, hsym.eq]
  refine ⟨by simpa using h4 4, fun i => ?_, fun i => ?_⟩
  · have hne : (4 : Fin 5) ≠ i.castSucc := (Fin.castSucc_ne_last i).symm
    simpa [hne] using h4 i.castSucc
  · rw [← hsym_inv.apply i.castSucc 4]
    have hne : (4 : Fin 5) ≠ i.castSucc := (Fin.castSucc_ne_last i).symm
    simpa [hne] using h4 i.castSucc

lemma gn_ricci_d2 {U : Set (Point 4)} {ε : ℝ} (hU : IsOpen U) {g : Coefficients 5}
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun x => g x i j) (cylinder U ε))
    (hsym : ∀ x ∈ cylinder U ε, (g x).IsSymm)
    (hdet : ∀ x ∈ cylinder U ε, IsUnit (g x).det)
    (hgn : ∀ x ∈ cylinder U ε, g x 4 4 = 1 ∧ ∀ i : Fin 4, g x i.castSucc 4 = 0)
    (hric : ∀ x ∈ cylinder U ε, ∀ i j : Fin 4, ricci g x i.castSucc j.castSucc = 0)
    {x : Point 5} (hx : x ∈ cylinder U ε) (i j : Fin 4) :
    partialAt (fun y => partialAt (fun z => g z i.castSucc j.castSucc) y 4) x 4 =
      2 * ((∑ k : Fin 4, (partialAt (fun y => christoffel g y k.castSucc i.castSucc j.castSucc) x k.castSucc -
        partialAt (fun y => christoffel g y k.castSucc k.castSucc j.castSucc) x i.castSucc)) +
        ∑ k : Fin 5, ∑ l : Fin 5, (christoffel g x k k l * christoffel g x l i.castSucc j.castSucc -
          christoffel g x k i.castSucc l * christoffel g x l k j.castSucc)) := by
  have hΓ4_eq : ∀ y ∈ cylinder U ε, ∀ a b : Fin 4,
      christoffel g y 4 a.castSucc b.castSucc =
        -partialAt (fun z => g z a.castSucc b.castSucc) y 4 / 2 := by
    intro y hy a b
    have hinv := gn_inv_last (hsym y hy) (hdet y hy) (hgn y hy).1 (hgn y hy).2
    unfold christoffel
    rw [Fin.sum_univ_castSucc]
    have h0 : ∑ k : Fin 4, (g y)⁻¹ 4 k.castSucc *
        (partialAt (fun z => g z b.castSucc k.castSucc) y a.castSucc +
          partialAt (fun z => g z a.castSucc k.castSucc) y b.castSucc -
          partialAt (fun z => g z a.castSucc b.castSucc) y k.castSucc) = 0 := by
      apply Finset.sum_eq_zero; intro k _; simp [hinv.2.1 k]
    rw [h0, zero_add]
    change ((g y)⁻¹ 4 4 * (partialAt (fun z => g z b.castSucc 4) y a.castSucc +
      partialAt (fun z => g z a.castSucc 4) y b.castSucc -
      partialAt (fun z => g z a.castSucc b.castSucc) y 4)) / 2 = _
    have hp1 : partialAt (fun z => g z b.castSucc 4) y a.castSucc = 0 := by
      have hc : (fun z => g z b.castSucc 4) =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
        filter_upwards [(isOpen_cylinder hU).mem_nhds hy] with z hz; exact (hgn z hz).2 b
      unfold partialAt; rw [hc.fderiv_eq]; simp
    have hp2 : partialAt (fun z => g z a.castSucc 4) y b.castSucc = 0 := by
      have hc : (fun z => g z a.castSucc 4) =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
        filter_upwards [(isOpen_cylinder hU).mem_nhds hy] with z hz; exact (hgn z hz).2 a
      unfold partialAt; rw [hc.fderiv_eq]; simp
    rw [hinv.1, hp1, hp2]; ring
  have hΓ44_eq : ∀ y ∈ cylinder U ε, christoffel g y 4 4 j.castSucc = 0 := by
    intro y hy
    have hinv := gn_inv_last (hsym y hy) (hdet y hy) (hgn y hy).1 (hgn y hy).2
    unfold christoffel
    rw [Fin.sum_univ_castSucc]
    have h0 : ∑ k : Fin 4, (g y)⁻¹ 4 k.castSucc *
        (partialAt (fun z => g z j.castSucc k.castSucc) y 4 +
          partialAt (fun z => g z 4 k.castSucc) y j.castSucc -
          partialAt (fun z => g z 4 j.castSucc) y k.castSucc) = 0 := by
      apply Finset.sum_eq_zero; intro k _; simp [hinv.2.1 k]
    rw [h0, zero_add]
    change ((g y)⁻¹ 4 4 * (partialAt (fun z => g z j.castSucc 4) y 4 +
      partialAt (fun z => g z 4 4) y j.castSucc -
      partialAt (fun z => g z 4 j.castSucc) y 4)) / 2 = 0
    have hp1 : partialAt (fun z => g z j.castSucc 4) y 4 = 0 := by
      have hc : (fun z => g z j.castSucc 4) =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
        filter_upwards [(isOpen_cylinder hU).mem_nhds hy] with z hz; exact (hgn z hz).2 j
      unfold partialAt; rw [hc.fderiv_eq]; simp
    have hp2 : partialAt (fun z => g z 4 4) y j.castSucc = 0 := by
      have hc : (fun z => g z 4 4) =ᶠ[𝓝 y] fun _ => (1 : ℝ) := by
        filter_upwards [(isOpen_cylinder hU).mem_nhds hy] with z hz; exact (hgn z hz).1
      unfold partialAt; rw [hc.fderiv_eq]; simp
    have hp3 : partialAt (fun z => g z 4 j.castSucc) y 4 = 0 := by
      have hc : (fun z => g z 4 j.castSucc) =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
        filter_upwards [(isOpen_cylinder hU).mem_nhds hy] with z hz
        rw [← (hsym z hz).apply 4 j.castSucc]; exact (hgn z hz).2 j
      unfold partialAt; rw [hc.fderiv_eq]; simp
    rw [hp1, hp2, hp3]; ring
  have hdΓ4 : partialAt (fun y => christoffel g y 4 i.castSucc j.castSucc) x 4 =
      -partialAt (fun y => partialAt (fun z => g z i.castSucc j.castSucc) y 4) x 4 / 2 := by
    have hc : (fun y => christoffel g y 4 i.castSucc j.castSucc) =ᶠ[𝓝 x]
        fun y => (-1 / 2 : ℝ) * partialAt (fun z => g z i.castSucc j.castSucc) y 4 := by
      filter_upwards [(isOpen_cylinder hU).mem_nhds hx] with y hy
      rw [hΓ4_eq y hy i j]; ring
    unfold partialAt at hc ⊢
    rw [hc.fderiv_eq]
    have hd : DifferentiableAt ℝ (fun y => fderiv ℝ (fun z => g z i.castSucc j.castSucc) y (Pi.single 4 1)) x :=
      ((contDiffOn_partialAt_aux (isOpen_cylinder hU) (hg i.castSucc j.castSucc)).contDiffAt
        ((isOpen_cylinder hU).mem_nhds hx)).differentiableAt (by simp)
    have hcm := (hd.hasFDerivAt.const_mul (-1 / 2 : ℝ)).fderiv
    change fderiv ℝ (fun y => (-1 / 2 : ℝ) * fderiv ℝ (fun z => g z i.castSucc j.castSucc) y (Pi.single 4 1)) x
      (Pi.single 4 1) = _
    rw [hcm]; simp [smul_eq_mul]; ring
  have hdΓ44 : partialAt (fun y => christoffel g y 4 4 j.castSucc) x i.castSucc = 0 := by
    have hc : (fun y => christoffel g y 4 4 j.castSucc) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [(isOpen_cylinder hU).mem_nhds hx] with y hy; exact hΓ44_eq y hy
    unfold partialAt; rw [hc.fderiv_eq]; simp
  have hR := hric x hx i j
  unfold ricci at hR
  rw [Finset.sum_add_distrib, Fin.sum_univ_castSucc] at hR
  change (∑ k : Fin 4, (partialAt (fun y => christoffel g y k.castSucc i.castSucc j.castSucc) x k.castSucc -
      partialAt (fun y => christoffel g y k.castSucc k.castSucc j.castSucc) x i.castSucc)) +
    (partialAt (fun y => christoffel g y 4 i.castSucc j.castSucc) x 4 -
      partialAt (fun y => christoffel g y 4 4 j.castSucc) x i.castSucc) +
    ∑ k : Fin 5, ∑ l : Fin 5, (christoffel g x k k l * christoffel g x l i.castSucc j.castSucc -
      christoffel g x k i.castSucc l * christoffel g x l k j.castSucc) = 0 at hR
  rw [hdΓ4, hdΓ44] at hR
  linarith

lemma gaussian_normal_analytic_unique {U : Set (Point 4)} {ε : ℝ} (hε : 0 < ε) (hU : IsOpen U)
    {g₁ g₂ : Coefficients 5}
    (han₁ : ∀ i j, AnalyticOnNhd ℝ (fun x => g₁ x i j) (cylinder U ε))
    (han₂ : ∀ i j, AnalyticOnNhd ℝ (fun x => g₂ x i j) (cylinder U ε))
    (hsym₁ : ∀ x ∈ cylinder U ε, (g₁ x).IsSymm)
    (hsym₂ : ∀ x ∈ cylinder U ε, (g₂ x).IsSymm)
    (hdet₁ : ∀ x ∈ cylinder U ε, IsUnit (g₁ x).det)
    (hdet₂ : ∀ x ∈ cylinder U ε, IsUnit (g₂ x).det)
    (hgn₁ : ∀ x ∈ cylinder U ε, g₁ x 4 4 = 1 ∧ ∀ i : Fin 4, g₁ x i.castSucc 4 = 0)
    (hgn₂ : ∀ x ∈ cylinder U ε, g₂ x 4 4 = 1 ∧ ∀ i : Fin 4, g₂ x i.castSucc 4 = 0)
    (hric₁ : ∀ x ∈ cylinder U ε, ∀ i j : Fin 4, ricci g₁ x i.castSucc j.castSucc = 0)
    (hric₂ : ∀ x ∈ cylinder U ε, ∀ i j : Fin 4, ricci g₂ x i.castSucc j.castSucc = 0)
    (hinit0 : ∀ y ∈ U, g₁ (snoc5 y 0) = g₂ (snoc5 y 0))
    (hinit1 : ∀ y ∈ U, ∀ i j : Fin 4,
      partialAt (fun z => g₁ z i.castSucc j.castSucc) (snoc5 y 0) 4 =
      partialAt (fun z => g₂ z i.castSucc j.castSucc) (snoc5 y 0) 4) :
    ∀ x ∈ cylinder U ε, g₁ x = g₂ x := by
  have hcd₁ : ∀ i j, ContDiffOn ℝ ∞ (fun x => g₁ x i j) (cylinder U ε) := fun i j =>
    ((han₁ i j).contDiffOn (isOpen_cylinder hU).uniqueDiffOn).of_le (WithTop.coe_le_coe.mpr le_top)
  have hcd₂ : ∀ i j, ContDiffOn ℝ ∞ (fun x => g₂ x i j) (cylinder U ε) := fun i j =>
    ((han₂ i j).contDiffOn (isOpen_cylinder hU).uniqueDiffOn).of_le (WithTop.coe_le_coe.mpr le_top)
  -- Helper: smoothness of inv and christoffel
  have hinv_cd : ∀ (g : Coefficients 5),
      (∀ i j, ContDiffOn ℝ ∞ (fun x => g x i j) (cylinder U ε)) →
      (∀ x ∈ cylinder U ε, IsUnit (g x).det) →
      ∀ i j, ContDiffOn ℝ ∞ (fun x => (g x)⁻¹ i j) (cylinder U ε) := by
    intro g hg hd i j
    have hdet_cd : ContDiffOn ℝ ∞ (fun x => (g x).det) (cylinder U ε) := by
      have h : (fun x => (g x).det) = fun x => ∑ σ : Equiv.Perm (Fin 5),
          (Equiv.Perm.sign σ : ℝ) * ∏ r, g x (σ r) r := by
        ext x; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
      rw [h]; apply ContDiffOn.sum; intro σ _; refine contDiffOn_const.mul ?_
      have : ∀ (s : Finset (Fin 5)), ContDiffOn ℝ ∞ (fun x => ∏ r ∈ s, g x (σ r) r) (cylinder U ε) := by
        intro s; classical induction s using Finset.induction with
        | empty => simpa using contDiffOn_const
        | @insert a s ha ih => simp_rw [Finset.prod_insert ha]; exact (hg (σ a) a).mul ih
      exact this Finset.univ
    have hadj_cd : ContDiffOn ℝ ∞ (fun x => (g x).adjugate i j) (cylinder U ε) := by
      have h : (fun x => (g x).adjugate i j) = fun x => ∑ σ : Equiv.Perm (Fin 5),
          (Equiv.Perm.sign σ : ℝ) * ∏ r, (g x).updateRow j (Pi.single i 1) (σ r) r := by
        ext x; rw [Matrix.adjugate_apply]; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
      rw [h]; apply ContDiffOn.sum; intro σ _; refine contDiffOn_const.mul ?_
      have : ∀ (s : Finset (Fin 5)), ContDiffOn ℝ ∞ (fun x => ∏ r ∈ s,
          (g x).updateRow j (Pi.single i 1) (σ r) r) (cylinder U ε) := by
        intro s; classical induction s using Finset.induction with
        | empty => simpa using contDiffOn_const
        | @insert a s ha ih =>
          simp_rw [Finset.prod_insert ha]
          refine (?_ : ContDiffOn ℝ ∞ _ _).mul ih
          by_cases hj : σ a = j
          · simp [hj, Matrix.updateRow_self]; exact contDiffOn_const
          · simp [Matrix.updateRow_ne hj]; exact hg (σ a) a
      exact this Finset.univ
    exact ((hdet_cd.inv (fun x hx => (hd x hx).ne_zero)).mul hadj_cd).congr
      (fun x _ => by simp [Matrix.inv_def, Ring.inverse_eq_inv'])
  have hΓ_cd : ∀ (g : Coefficients 5),
      (∀ i j, ContDiffOn ℝ ∞ (fun x => g x i j) (cylinder U ε)) →
      (∀ x ∈ cylinder U ε, IsUnit (g x).det) →
      ∀ l i j, ContDiffOn ℝ ∞ (fun x => christoffel g x l i j) (cylinder U ε) := by
    intro g hg hd l i j
    unfold christoffel
    refine (ContDiffOn.sum fun k _ => (hinv_cd g hg hd l k).mul
      (((contDiffOn_partialAt_aux (isOpen_cylinder hU) (hg j k)).add
        (contDiffOn_partialAt_aux (isOpen_cylinder hU) (hg i k))).sub
        (contDiffOn_partialAt_aux (isOpen_cylinder hU) (hg i j)))).div_const 2
  -- Prove by induction on N that AgreesToOrder U (N + 1) (g₁ · i j) (g₂ · i j) for all i, j
  have hall : ∀ N : ℕ, ∀ i j : Fin 5, AgreesToOrder U (N + 1) (fun x => g₁ x i j) (fun x => g₂ x i j) := by
    intro N
    induction N with
    | zero =>
      intro i j k hk y hy
      have hk1 : k = 0 ∨ k = 1 := by omega
      rcases hk1 with rfl | rfl
      · simp only [iteratedDeriv_zero]
        exact congrFun (congrFun (hinit0 y hy) i) j
      · rw [← iteratedDeriv_partialAt_four hε hU (hcd₁ i j) hy 0,
            ← iteratedDeriv_partialAt_four hε hU (hcd₂ i j) hy 0]
        simp only [iteratedDeriv_zero]
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · refine Fin.lastCases ?_ (fun j' => ?_) j
          · change partialAt (fun z => g₁ z 4 4) (snoc5 y 0) 4 = partialAt (fun z => g₂ z 4 4) (snoc5 y 0) 4
            have h1 : (fun z => g₁ z 4 4) =ᶠ[𝓝 (snoc5 y 0)] fun _ => (1 : ℝ) := by
              filter_upwards [(isOpen_cylinder hU).mem_nhds (snoc_mem_cylinder hy (by simpa using hε))] with z hz
              exact (hgn₁ z hz).1
            have h2 : (fun z => g₂ z 4 4) =ᶠ[𝓝 (snoc5 y 0)] fun _ => (1 : ℝ) := by
              filter_upwards [(isOpen_cylinder hU).mem_nhds (snoc_mem_cylinder hy (by simpa using hε))] with z hz
              exact (hgn₂ z hz).1
            unfold partialAt; rw [h1.fderiv_eq, h2.fderiv_eq]
          · change partialAt (fun z => g₁ z 4 j'.castSucc) (snoc5 y 0) 4 =
              partialAt (fun z => g₂ z 4 j'.castSucc) (snoc5 y 0) 4
            have h1 : (fun z => g₁ z 4 j'.castSucc) =ᶠ[𝓝 (snoc5 y 0)] fun _ => (0 : ℝ) := by
              filter_upwards [(isOpen_cylinder hU).mem_nhds (snoc_mem_cylinder hy (by simpa using hε))] with z hz
              rw [← (hsym₁ z hz).apply 4 j'.castSucc]; exact (hgn₁ z hz).2 j'
            have h2 : (fun z => g₂ z 4 j'.castSucc) =ᶠ[𝓝 (snoc5 y 0)] fun _ => (0 : ℝ) := by
              filter_upwards [(isOpen_cylinder hU).mem_nhds (snoc_mem_cylinder hy (by simpa using hε))] with z hz
              rw [← (hsym₂ z hz).apply 4 j'.castSucc]; exact (hgn₂ z hz).2 j'
            unfold partialAt; rw [h1.fderiv_eq, h2.fderiv_eq]
        · refine Fin.lastCases ?_ (fun j' => ?_) j
          · change partialAt (fun z => g₁ z i'.castSucc 4) (snoc5 y 0) 4 =
              partialAt (fun z => g₂ z i'.castSucc 4) (snoc5 y 0) 4
            have h1 : (fun z => g₁ z i'.castSucc 4) =ᶠ[𝓝 (snoc5 y 0)] fun _ => (0 : ℝ) := by
              filter_upwards [(isOpen_cylinder hU).mem_nhds (snoc_mem_cylinder hy (by simpa using hε))] with z hz
              exact (hgn₁ z hz).2 i'
            have h2 : (fun z => g₂ z i'.castSucc 4) =ᶠ[𝓝 (snoc5 y 0)] fun _ => (0 : ℝ) := by
              filter_upwards [(isOpen_cylinder hU).mem_nhds (snoc_mem_cylinder hy (by simpa using hε))] with z hz
              exact (hgn₂ z hz).2 i'
            unfold partialAt; rw [h1.fderiv_eq, h2.fderiv_eq]
          · exact hinit1 y hy i' j'
    | succ N ih =>
      -- From ih (order N + 1), deduce inv agrees to N + 1, tangential Γ agrees to N + 1, all Γ agree to N
      have hdet_ag : AgreesToOrder U (N + 1) (fun x => (g₁ x).det) (fun x => (g₂ x).det) := by
        have hd : ∀ (g : Coefficients 5), (fun x => (g x).det) =
            fun x => ∑ σ : Equiv.Perm (Fin 5), (Equiv.Perm.sign σ : ℝ) * ∏ r, g x (σ r) r := by
          intro g; ext x; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
        rw [hd g₁, hd g₂]
        apply agreesToOrder_sum hε hU
        · intro σ _; refine contDiffOn_const.mul ?_
          have : ∀ (s : Finset (Fin 5)), ContDiffOn ℝ ∞ (fun x => ∏ r ∈ s, g₁ x (σ r) r) (cylinder U ε) := by
            intro s; classical induction s using Finset.induction with
            | empty => simpa using contDiffOn_const
            | @insert a s ha ihs => simp_rw [Finset.prod_insert ha]; exact (hcd₁ (σ a) a).mul ihs
          exact this Finset.univ
        · intro σ _; refine contDiffOn_const.mul ?_
          have : ∀ (s : Finset (Fin 5)), ContDiffOn ℝ ∞ (fun x => ∏ r ∈ s, g₂ x (σ r) r) (cylinder U ε) := by
            intro s; classical induction s using Finset.induction with
            | empty => simpa using contDiffOn_const
            | @insert a s ha ihs => simp_rw [Finset.prod_insert ha]; exact (hcd₂ (σ a) a).mul ihs
          exact this Finset.univ
        · intro σ _
          refine agreesToOrder_mul hε hU contDiffOn_const contDiffOn_const ?_ ?_ (fun _ _ _ _ => rfl) ?_
          · have : ∀ (s : Finset (Fin 5)), ContDiffOn ℝ ∞ (fun x => ∏ r ∈ s, g₁ x (σ r) r) (cylinder U ε) := by
              intro s; classical induction s using Finset.induction with
              | empty => simpa using contDiffOn_const
              | @insert a s ha ihs => simp_rw [Finset.prod_insert ha]; exact (hcd₁ (σ a) a).mul ihs
            exact this Finset.univ
          · have : ∀ (s : Finset (Fin 5)), ContDiffOn ℝ ∞ (fun x => ∏ r ∈ s, g₂ x (σ r) r) (cylinder U ε) := by
              intro s; classical induction s using Finset.induction with
              | empty => simpa using contDiffOn_const
              | @insert a s ha ihs => simp_rw [Finset.prod_insert ha]; exact (hcd₂ (σ a) a).mul ihs
            exact this Finset.univ
          · exact agreesToOrder_prod hε hU Finset.univ _ _ (fun r _ => hcd₁ (σ r) r)
              (fun r _ => hcd₂ (σ r) r) (fun r _ => ih (σ r) r)
      have hdet_cd1 : ContDiffOn ℝ ∞ (fun x => (g₁ x).det) (cylinder U ε) := by
        have h : (fun x => (g₁ x).det) = fun x => ∑ σ : Equiv.Perm (Fin 5),
            (Equiv.Perm.sign σ : ℝ) * ∏ r, g₁ x (σ r) r := by
          ext x; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
        rw [h]; apply ContDiffOn.sum; intro σ _; refine contDiffOn_const.mul ?_
        have : ∀ (s : Finset (Fin 5)), ContDiffOn ℝ ∞ (fun x => ∏ r ∈ s, g₁ x (σ r) r) (cylinder U ε) := by
          intro s; classical induction s using Finset.induction with
          | empty => simpa using contDiffOn_const
          | @insert a s ha ihs => simp_rw [Finset.prod_insert ha]; exact (hcd₁ (σ a) a).mul ihs
        exact this Finset.univ
      have hdet_cd2 : ContDiffOn ℝ ∞ (fun x => (g₂ x).det) (cylinder U ε) := by
        have h : (fun x => (g₂ x).det) = fun x => ∑ σ : Equiv.Perm (Fin 5),
            (Equiv.Perm.sign σ : ℝ) * ∏ r, g₂ x (σ r) r := by
          ext x; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
        rw [h]; apply ContDiffOn.sum; intro σ _; refine contDiffOn_const.mul ?_
        have : ∀ (s : Finset (Fin 5)), ContDiffOn ℝ ∞ (fun x => ∏ r ∈ s, g₂ x (σ r) r) (cylinder U ε) := by
          intro s; classical induction s using Finset.induction with
          | empty => simpa using contDiffOn_const
          | @insert a s ha ihs => simp_rw [Finset.prod_insert ha]; exact (hcd₂ (σ a) a).mul ihs
        exact this Finset.univ
      have hinv_ag : ∀ a b, AgreesToOrder U (N + 1) (fun x => (g₁ x)⁻¹ a b) (fun x => (g₂ x)⁻¹ a b) := by
        intro a b
        have hadj_ag : AgreesToOrder U (N + 1) (fun x => (g₁ x).adjugate a b) (fun x => (g₂ x).adjugate a b) := by
          have ha : ∀ (g : Coefficients 5), (fun x => (g x).adjugate a b) =
              fun x => ∑ σ : Equiv.Perm (Fin 5), (Equiv.Perm.sign σ : ℝ) *
                ∏ r, (g x).updateRow b (Pi.single a 1) (σ r) r := by
            intro g; ext x; rw [Matrix.adjugate_apply]; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
          rw [ha g₁, ha g₂]
          have hupd_cd : ∀ (g : Coefficients 5), (∀ p q, ContDiffOn ℝ ∞ (fun x => g x p q) (cylinder U ε)) →
              ∀ p q, ContDiffOn ℝ ∞ (fun x => (g x).updateRow b (Pi.single a 1) p q) (cylinder U ε) := by
            intro g hg p q; by_cases hp : p = b
            · subst hp; simp [Matrix.updateRow_self]; exact contDiffOn_const
            · simp [Matrix.updateRow_ne hp]; exact hg p q
          apply agreesToOrder_sum hε hU
          · intro σ _; refine contDiffOn_const.mul ?_
            have : ∀ (s : Finset (Fin 5)), ContDiffOn ℝ ∞ (fun x => ∏ r ∈ s,
                (g₁ x).updateRow b (Pi.single a 1) (σ r) r) (cylinder U ε) := by
              intro s; classical induction s using Finset.induction with
              | empty => simpa using contDiffOn_const
              | @insert u s hu ihs => simp_rw [Finset.prod_insert hu]; exact (hupd_cd g₁ hcd₁ (σ u) u).mul ihs
            exact this Finset.univ
          · intro σ _; refine contDiffOn_const.mul ?_
            have : ∀ (s : Finset (Fin 5)), ContDiffOn ℝ ∞ (fun x => ∏ r ∈ s,
                (g₂ x).updateRow b (Pi.single a 1) (σ r) r) (cylinder U ε) := by
              intro s; classical induction s using Finset.induction with
              | empty => simpa using contDiffOn_const
              | @insert u s hu ihs => simp_rw [Finset.prod_insert hu]; exact (hupd_cd g₂ hcd₂ (σ u) u).mul ihs
            exact this Finset.univ
          · intro σ _
            refine agreesToOrder_mul hε hU contDiffOn_const contDiffOn_const ?_ ?_ (fun _ _ _ _ => rfl) ?_
            · have : ∀ (s : Finset (Fin 5)), ContDiffOn ℝ ∞ (fun x => ∏ r ∈ s,
                  (g₁ x).updateRow b (Pi.single a 1) (σ r) r) (cylinder U ε) := by
                intro s; classical induction s using Finset.induction with
                | empty => simpa using contDiffOn_const
                | @insert u s hu ihs => simp_rw [Finset.prod_insert hu]; exact (hupd_cd g₁ hcd₁ (σ u) u).mul ihs
              exact this Finset.univ
            · have : ∀ (s : Finset (Fin 5)), ContDiffOn ℝ ∞ (fun x => ∏ r ∈ s,
                  (g₂ x).updateRow b (Pi.single a 1) (σ r) r) (cylinder U ε) := by
                intro s; classical induction s using Finset.induction with
                | empty => simpa using contDiffOn_const
                | @insert u s hu ihs => simp_rw [Finset.prod_insert hu]; exact (hupd_cd g₂ hcd₂ (σ u) u).mul ihs
              exact this Finset.univ
            · apply agreesToOrder_prod hε hU Finset.univ _ _
                (fun r _ => hupd_cd g₁ hcd₁ (σ r) r) (fun r _ => hupd_cd g₂ hcd₂ (σ r) r)
              intro r _
              by_cases hr : σ r = b
              · simp [hr, Matrix.updateRow_self]; exact fun _ _ _ _ => rfl
              · simp [Matrix.updateRow_ne hr]; exact ih (σ r) r
        have hadj_cd1 : ContDiffOn ℝ ∞ (fun x => (g₁ x).adjugate a b) (cylinder U ε) := by
          have h : (fun x => (g₁ x).adjugate a b) = fun x => ∑ σ : Equiv.Perm (Fin 5),
              (Equiv.Perm.sign σ : ℝ) * ∏ r, (g₁ x).updateRow b (Pi.single a 1) (σ r) r := by
            ext x; rw [Matrix.adjugate_apply]; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
          rw [h]; apply ContDiffOn.sum; intro σ _; refine contDiffOn_const.mul ?_
          have : ∀ (s : Finset (Fin 5)), ContDiffOn ℝ ∞ (fun x => ∏ r ∈ s,
              (g₁ x).updateRow b (Pi.single a 1) (σ r) r) (cylinder U ε) := by
            intro s; classical induction s using Finset.induction with
            | empty => simpa using contDiffOn_const
            | @insert u s hu ihs =>
              simp_rw [Finset.prod_insert hu]
              refine (?_ : ContDiffOn ℝ ∞ _ _).mul ihs
              by_cases hr : σ u = b
              · simp [hr, Matrix.updateRow_self]; exact contDiffOn_const
              · simp [Matrix.updateRow_ne hr]; exact hcd₁ (σ u) u
          exact this Finset.univ
        have hadj_cd2 : ContDiffOn ℝ ∞ (fun x => (g₂ x).adjugate a b) (cylinder U ε) := by
          have h : (fun x => (g₂ x).adjugate a b) = fun x => ∑ σ : Equiv.Perm (Fin 5),
              (Equiv.Perm.sign σ : ℝ) * ∏ r, (g₂ x).updateRow b (Pi.single a 1) (σ r) r := by
            ext x; rw [Matrix.adjugate_apply]; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
          rw [h]; apply ContDiffOn.sum; intro σ _; refine contDiffOn_const.mul ?_
          have : ∀ (s : Finset (Fin 5)), ContDiffOn ℝ ∞ (fun x => ∏ r ∈ s,
              (g₂ x).updateRow b (Pi.single a 1) (σ r) r) (cylinder U ε) := by
            intro s; classical induction s using Finset.induction with
            | empty => simpa using contDiffOn_const
            | @insert u s hu ihs =>
              simp_rw [Finset.prod_insert hu]
              refine (?_ : ContDiffOn ℝ ∞ _ _).mul ihs
              by_cases hr : σ u = b
              · simp [hr, Matrix.updateRow_self]; exact contDiffOn_const
              · simp [Matrix.updateRow_ne hr]; exact hcd₂ (σ u) u
          exact this Finset.univ
        have hmul_ag := agreesToOrder_mul hε hU
          (hdet_cd1.inv (fun x hx => (hdet₁ x hx).ne_zero))
          (hdet_cd2.inv (fun x hx => (hdet₂ x hx).ne_zero))
          hadj_cd1 hadj_cd2
          (agreesToOrder_inv hε hU hdet_cd1 hdet_cd2
            (fun x hx => (hdet₁ x hx).ne_zero) (fun x hx => (hdet₂ x hx).ne_zero) hdet_ag)
          hadj_ag
        intro k hk y hy
        have h1 : (fun w => (g₁ (snoc5 y w))⁻¹ a b) =
            fun w => ((g₁ (snoc5 y w)).det)⁻¹ * (g₁ (snoc5 y w)).adjugate a b := by
          ext w; simp [Matrix.inv_def, Ring.inverse_eq_inv']
        have h2 : (fun w => (g₂ (snoc5 y w))⁻¹ a b) =
            fun w => ((g₂ (snoc5 y w)).det)⁻¹ * (g₂ (snoc5 y w)).adjugate a b := by
          ext w; simp [Matrix.inv_def, Ring.inverse_eq_inv']
        rw [h1, h2]
        exact hmul_ag k hk y hy
      have hΓ_tang_ag : ∀ l i j : Fin 4,
          AgreesToOrder U (N + 1)
            (fun x => christoffel g₁ x l.castSucc i.castSucc j.castSucc)
            (fun x => christoffel g₂ x l.castSucc i.castSucc j.castSucc) := by
        intro l i j
        have hcongr : ∀ (g : Coefficients 5),
            (∀ x ∈ cylinder U ε, (g x).IsSymm) →
            (∀ x ∈ cylinder U ε, IsUnit (g x).det) →
            (∀ x ∈ cylinder U ε, g x 4 4 = 1 ∧ ∀ a : Fin 4, g x a.castSucc 4 = 0) →
            ∀ x ∈ cylinder U ε,
              christoffel g x l.castSucc i.castSucc j.castSucc =
              (1 / 2 : ℝ) * ∑ k : Fin 4, (g x)⁻¹ l.castSucc k.castSucc *
                (partialAt (fun z => g z j.castSucc k.castSucc) x i.castSucc +
                  partialAt (fun z => g z i.castSucc k.castSucc) x j.castSucc -
                  partialAt (fun z => g z i.castSucc j.castSucc) x k.castSucc) := by
          intro g hs hd hg x hx
          unfold christoffel
          rw [Fin.sum_univ_castSucc]
          have hlast : (g x)⁻¹ l.castSucc 4 = 0 := (gn_inv_last (hs x hx) (hd x hx) (hg x hx).1 (hg x hx).2).2.2 l
          change ((∑ k : Fin 4, _) + (g x)⁻¹ l.castSucc 4 * _) / 2 = _
          rw [hlast, zero_mul, add_zero]; ring
        have hsum_ag : AgreesToOrder U (N + 1)
            (fun x => (1 / 2 : ℝ) * ∑ k : Fin 4, (g₁ x)⁻¹ l.castSucc k.castSucc *
              (partialAt (fun z => g₁ z j.castSucc k.castSucc) x i.castSucc +
                partialAt (fun z => g₁ z i.castSucc k.castSucc) x j.castSucc -
                partialAt (fun z => g₁ z i.castSucc j.castSucc) x k.castSucc))
            (fun x => (1 / 2 : ℝ) * ∑ k : Fin 4, (g₂ x)⁻¹ l.castSucc k.castSucc *
              (partialAt (fun z => g₂ z j.castSucc k.castSucc) x i.castSucc +
                partialAt (fun z => g₂ z i.castSucc k.castSucc) x j.castSucc -
                partialAt (fun z => g₂ z i.castSucc j.castSucc) x k.castSucc)) := by
          refine agreesToOrder_mul hε hU contDiffOn_const contDiffOn_const
            (ContDiffOn.sum fun k _ => (hinv_cd g₁ hcd₁ hdet₁ l.castSucc k.castSucc).mul
              (((contDiffOn_partialAt_aux (isOpen_cylinder hU) (hcd₁ j.castSucc k.castSucc)).add
                (contDiffOn_partialAt_aux (isOpen_cylinder hU) (hcd₁ i.castSucc k.castSucc))).sub
                (contDiffOn_partialAt_aux (isOpen_cylinder hU) (hcd₁ i.castSucc j.castSucc))))
            (ContDiffOn.sum fun k _ => (hinv_cd g₂ hcd₂ hdet₂ l.castSucc k.castSucc).mul
              (((contDiffOn_partialAt_aux (isOpen_cylinder hU) (hcd₂ j.castSucc k.castSucc)).add
                (contDiffOn_partialAt_aux (isOpen_cylinder hU) (hcd₂ i.castSucc k.castSucc))).sub
                (contDiffOn_partialAt_aux (isOpen_cylinder hU) (hcd₂ i.castSucc j.castSucc))))
            (fun _ _ _ _ => rfl) ?_
          apply agreesToOrder_sum hε hU
          · intro k _
            exact (hinv_cd g₁ hcd₁ hdet₁ l.castSucc k.castSucc).mul
              (((contDiffOn_partialAt_aux (isOpen_cylinder hU) (hcd₁ j.castSucc k.castSucc)).add
                (contDiffOn_partialAt_aux (isOpen_cylinder hU) (hcd₁ i.castSucc k.castSucc))).sub
                (contDiffOn_partialAt_aux (isOpen_cylinder hU) (hcd₁ i.castSucc j.castSucc)))
          · intro k _
            exact (hinv_cd g₂ hcd₂ hdet₂ l.castSucc k.castSucc).mul
              (((contDiffOn_partialAt_aux (isOpen_cylinder hU) (hcd₂ j.castSucc k.castSucc)).add
                (contDiffOn_partialAt_aux (isOpen_cylinder hU) (hcd₂ i.castSucc k.castSucc))).sub
                (contDiffOn_partialAt_aux (isOpen_cylinder hU) (hcd₂ i.castSucc j.castSucc)))
          · intro k _
            refine agreesToOrder_mul hε hU
              (hinv_cd g₁ hcd₁ hdet₁ l.castSucc k.castSucc)
              (hinv_cd g₂ hcd₂ hdet₂ l.castSucc k.castSucc)
              (((contDiffOn_partialAt_aux (isOpen_cylinder hU) (hcd₁ j.castSucc k.castSucc)).add
                (contDiffOn_partialAt_aux (isOpen_cylinder hU) (hcd₁ i.castSucc k.castSucc))).sub
                (contDiffOn_partialAt_aux (isOpen_cylinder hU) (hcd₁ i.castSucc j.castSucc)))
              (((contDiffOn_partialAt_aux (isOpen_cylinder hU) (hcd₂ j.castSucc k.castSucc)).add
                (contDiffOn_partialAt_aux (isOpen_cylinder hU) (hcd₂ i.castSucc k.castSucc))).sub
                (contDiffOn_partialAt_aux (isOpen_cylinder hU) (hcd₂ i.castSucc j.castSucc)))
              (hinv_ag l.castSucc k.castSucc) ?_
            refine agreesToOrder_sub hε hU
              ((contDiffOn_partialAt_aux (isOpen_cylinder hU) (hcd₁ j.castSucc k.castSucc)).add
                (contDiffOn_partialAt_aux (isOpen_cylinder hU) (hcd₁ i.castSucc k.castSucc)))
              ((contDiffOn_partialAt_aux (isOpen_cylinder hU) (hcd₂ j.castSucc k.castSucc)).add
                (contDiffOn_partialAt_aux (isOpen_cylinder hU) (hcd₂ i.castSucc k.castSucc)))
              (contDiffOn_partialAt_aux (isOpen_cylinder hU) (hcd₁ i.castSucc j.castSucc))
              (contDiffOn_partialAt_aux (isOpen_cylinder hU) (hcd₂ i.castSucc j.castSucc))
              (agreesToOrder_add hε hU
                (contDiffOn_partialAt_aux (isOpen_cylinder hU) (hcd₁ j.castSucc k.castSucc))
                (contDiffOn_partialAt_aux (isOpen_cylinder hU) (hcd₂ j.castSucc k.castSucc))
                (contDiffOn_partialAt_aux (isOpen_cylinder hU) (hcd₁ i.castSucc k.castSucc))
                (contDiffOn_partialAt_aux (isOpen_cylinder hU) (hcd₂ i.castSucc k.castSucc))
                (agreesToOrder_tangential hε hU (hcd₁ j.castSucc k.castSucc) (hcd₂ j.castSucc k.castSucc) (ih j.castSucc k.castSucc) i)
                (agreesToOrder_tangential hε hU (hcd₁ i.castSucc k.castSucc) (hcd₂ i.castSucc k.castSucc) (ih i.castSucc k.castSucc) j))
              (agreesToOrder_tangential hε hU (hcd₁ i.castSucc j.castSucc) (hcd₂ i.castSucc j.castSucc) (ih i.castSucc j.castSucc) k)
        intro k hk y hy
        have hev1 : (fun w => christoffel g₁ (snoc5 y w) l.castSucc i.castSucc j.castSucc) =ᶠ[𝓝 (0 : ℝ)]
            fun w => (1 / 2 : ℝ) * ∑ r : Fin 4, (g₁ (snoc5 y w))⁻¹ l.castSucc r.castSucc *
              (partialAt (fun z => g₁ z j.castSucc r.castSucc) (snoc5 y w) i.castSucc +
                partialAt (fun z => g₁ z i.castSucc r.castSucc) (snoc5 y w) j.castSucc -
                partialAt (fun z => g₁ z i.castSucc j.castSucc) (snoc5 y w) r.castSucc) := by
          filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε)] with w hw
          exact hcongr g₁ hsym₁ hdet₁ hgn₁ _ (snoc_mem_cylinder hy (by simpa [Metric.mem_ball] using hw))
        have hev2 : (fun w => christoffel g₂ (snoc5 y w) l.castSucc i.castSucc j.castSucc) =ᶠ[𝓝 (0 : ℝ)]
            fun w => (1 / 2 : ℝ) * ∑ r : Fin 4, (g₂ (snoc5 y w))⁻¹ l.castSucc r.castSucc *
              (partialAt (fun z => g₂ z j.castSucc r.castSucc) (snoc5 y w) i.castSucc +
                partialAt (fun z => g₂ z i.castSucc r.castSucc) (snoc5 y w) j.castSucc -
                partialAt (fun z => g₂ z i.castSucc j.castSucc) (snoc5 y w) r.castSucc) := by
          filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε)] with w hw
          exact hcongr g₂ hsym₂ hdet₂ hgn₂ _ (snoc_mem_cylinder hy (by simpa [Metric.mem_ball] using hw))
        rw [hev1.iteratedDeriv_eq k, hev2.iteratedDeriv_eq k]
        exact hsum_ag k hk y hy
      have hpartial_all : ∀ a b d : Fin 5,
          AgreesToOrder U N (fun x => partialAt (fun z => g₁ z a b) x d)
            (fun x => partialAt (fun z => g₂ z a b) x d) := by
        intro a b d
        refine Fin.lastCases ?_ (fun d' => ?_) d
        · exact agreesToOrder_normal hε hU (hcd₁ a b) (hcd₂ a b) (ih a b)
        · exact agreesToOrder_mono
            (agreesToOrder_tangential hε hU (hcd₁ a b) (hcd₂ a b) (ih a b) d') (Nat.le_succ N)
      have hΓ_all_ag : ∀ l a b : Fin 5,
          AgreesToOrder U N (fun x => christoffel g₁ x l a b) (fun x => christoffel g₂ x l a b) := by
        intro l a b
        have heq_mul : ∀ (g : Coefficients 5), (fun x => christoffel g x l a b) =
            fun x => (1 / 2 : ℝ) * ∑ k : Fin 5, (g x)⁻¹ l k *
              (partialAt (fun z => g z b k) x a + partialAt (fun z => g z a k) x b -
                partialAt (fun z => g z a b) x k) := by
          intro g; ext x; unfold christoffel; ring
        rw [heq_mul g₁, heq_mul g₂]
        refine agreesToOrder_mul hε hU contDiffOn_const contDiffOn_const
          (ContDiffOn.sum fun k _ => (hinv_cd g₁ hcd₁ hdet₁ l k).mul
            (((contDiffOn_partialAt_aux (isOpen_cylinder hU) (hcd₁ b k)).add
              (contDiffOn_partialAt_aux (isOpen_cylinder hU) (hcd₁ a k))).sub
              (contDiffOn_partialAt_aux (isOpen_cylinder hU) (hcd₁ a b))))
          (ContDiffOn.sum fun k _ => (hinv_cd g₂ hcd₂ hdet₂ l k).mul
            (((contDiffOn_partialAt_aux (isOpen_cylinder hU) (hcd₂ b k)).add
              (contDiffOn_partialAt_aux (isOpen_cylinder hU) (hcd₂ a k))).sub
              (contDiffOn_partialAt_aux (isOpen_cylinder hU) (hcd₂ a b))))
          (fun _ _ _ _ => rfl) ?_
        apply agreesToOrder_sum hε hU
        · intro k _; exact (hinv_cd g₁ hcd₁ hdet₁ l k).mul
            (((contDiffOn_partialAt_aux (isOpen_cylinder hU) (hcd₁ b k)).add
              (contDiffOn_partialAt_aux (isOpen_cylinder hU) (hcd₁ a k))).sub
              (contDiffOn_partialAt_aux (isOpen_cylinder hU) (hcd₁ a b)))
        · intro k _; exact (hinv_cd g₂ hcd₂ hdet₂ l k).mul
            (((contDiffOn_partialAt_aux (isOpen_cylinder hU) (hcd₂ b k)).add
              (contDiffOn_partialAt_aux (isOpen_cylinder hU) (hcd₂ a k))).sub
              (contDiffOn_partialAt_aux (isOpen_cylinder hU) (hcd₂ a b)))
        · intro k _
          refine agreesToOrder_mul hε hU (hinv_cd g₁ hcd₁ hdet₁ l k) (hinv_cd g₂ hcd₂ hdet₂ l k)
            (((contDiffOn_partialAt_aux (isOpen_cylinder hU) (hcd₁ b k)).add
              (contDiffOn_partialAt_aux (isOpen_cylinder hU) (hcd₁ a k))).sub
              (contDiffOn_partialAt_aux (isOpen_cylinder hU) (hcd₁ a b)))
            (((contDiffOn_partialAt_aux (isOpen_cylinder hU) (hcd₂ b k)).add
              (contDiffOn_partialAt_aux (isOpen_cylinder hU) (hcd₂ a k))).sub
              (contDiffOn_partialAt_aux (isOpen_cylinder hU) (hcd₂ a b)))
            (agreesToOrder_mono (hinv_ag l k) (Nat.le_succ N)) ?_
          exact agreesToOrder_sub hε hU
            ((contDiffOn_partialAt_aux (isOpen_cylinder hU) (hcd₁ b k)).add
              (contDiffOn_partialAt_aux (isOpen_cylinder hU) (hcd₁ a k)))
            ((contDiffOn_partialAt_aux (isOpen_cylinder hU) (hcd₂ b k)).add
              (contDiffOn_partialAt_aux (isOpen_cylinder hU) (hcd₂ a k)))
            (contDiffOn_partialAt_aux (isOpen_cylinder hU) (hcd₁ a b))
            (contDiffOn_partialAt_aux (isOpen_cylinder hU) (hcd₂ a b))
            (agreesToOrder_add hε hU
              (contDiffOn_partialAt_aux (isOpen_cylinder hU) (hcd₁ b k))
              (contDiffOn_partialAt_aux (isOpen_cylinder hU) (hcd₂ b k))
              (contDiffOn_partialAt_aux (isOpen_cylinder hU) (hcd₁ a k))
              (contDiffOn_partialAt_aux (isOpen_cylinder hU) (hcd₂ a k))
              (hpartial_all b k a) (hpartial_all a k b))
            (hpartial_all a b k)
      -- Now prove AgreesToOrder U (N + 2) for all i, j
      intro i j k hk y hy
      by_cases hkle : k ≤ N + 1
      · exact ih i j k hkle y hy
      · have hkeq : k = N + 2 := by omega
        subst hkeq
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · refine Fin.lastCases ?_ (fun j' => ?_) j
          · change iteratedDeriv (N + 2) (fun w => g₁ (snoc5 y w) 4 4) 0 =
              iteratedDeriv (N + 2) (fun w => g₂ (snoc5 y w) 4 4) 0
            have h1 : (fun w => g₁ (snoc5 y w) 4 4) =ᶠ[𝓝 (0 : ℝ)] fun _ => (1 : ℝ) := by
              filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε)] with w hw
              exact (hgn₁ _ (snoc_mem_cylinder hy (by simpa [Metric.mem_ball] using hw))).1
            have h2 : (fun w => g₂ (snoc5 y w) 4 4) =ᶠ[𝓝 (0 : ℝ)] fun _ => (1 : ℝ) := by
              filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε)] with w hw
              exact (hgn₂ _ (snoc_mem_cylinder hy (by simpa [Metric.mem_ball] using hw))).1
            rw [h1.iteratedDeriv_eq, h2.iteratedDeriv_eq]
          · change iteratedDeriv (N + 2) (fun w => g₁ (snoc5 y w) 4 j'.castSucc) 0 =
              iteratedDeriv (N + 2) (fun w => g₂ (snoc5 y w) 4 j'.castSucc) 0
            have h1 : (fun w => g₁ (snoc5 y w) 4 j'.castSucc) =ᶠ[𝓝 (0 : ℝ)] fun _ => (0 : ℝ) := by
              filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε)] with w hw
              have hm := snoc_mem_cylinder hy (by simpa [Metric.mem_ball] using hw)
              rw [← (hsym₁ _ hm).apply 4 j'.castSucc]; exact (hgn₁ _ hm).2 j'
            have h2 : (fun w => g₂ (snoc5 y w) 4 j'.castSucc) =ᶠ[𝓝 (0 : ℝ)] fun _ => (0 : ℝ) := by
              filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε)] with w hw
              have hm := snoc_mem_cylinder hy (by simpa [Metric.mem_ball] using hw)
              rw [← (hsym₂ _ hm).apply 4 j'.castSucc]; exact (hgn₂ _ hm).2 j'
            rw [h1.iteratedDeriv_eq, h2.iteratedDeriv_eq]
        · refine Fin.lastCases ?_ (fun j' => ?_) j
          · change iteratedDeriv (N + 2) (fun w => g₁ (snoc5 y w) i'.castSucc 4) 0 =
              iteratedDeriv (N + 2) (fun w => g₂ (snoc5 y w) i'.castSucc 4) 0
            have h1 : (fun w => g₁ (snoc5 y w) i'.castSucc 4) =ᶠ[𝓝 (0 : ℝ)] fun _ => (0 : ℝ) := by
              filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε)] with w hw
              exact (hgn₁ _ (snoc_mem_cylinder hy (by simpa [Metric.mem_ball] using hw))).2 i'
            have h2 : (fun w => g₂ (snoc5 y w) i'.castSucc 4) =ᶠ[𝓝 (0 : ℝ)] fun _ => (0 : ℝ) := by
              filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε)] with w hw
              exact (hgn₂ _ (snoc_mem_cylinder hy (by simpa [Metric.mem_ball] using hw))).2 i'
            rw [h1.iteratedDeriv_eq, h2.iteratedDeriv_eq]
          · -- Tangential entry (i', j'): use gn_ricci_d2!
            rw [← iteratedDeriv_partialAt_four hε hU (hcd₁ i'.castSucc j'.castSucc) hy (N + 1),
                ← iteratedDeriv_partialAt_four hε hU (hcd₂ i'.castSucc j'.castSucc) hy (N + 1),
                ← iteratedDeriv_partialAt_four hε hU
                  (contDiffOn_partialAt_aux (isOpen_cylinder hU) (hcd₁ i'.castSucc j'.castSucc)) hy N,
                ← iteratedDeriv_partialAt_four hε hU
                  (contDiffOn_partialAt_aux (isOpen_cylinder hU) (hcd₂ i'.castSucc j'.castSucc)) hy N]
            let rhs (g : Coefficients 5) (x : Point 5) : ℝ :=
              2 * ((∑ k : Fin 4, (partialAt (fun z => christoffel g z k.castSucc i'.castSucc j'.castSucc) x k.castSucc -
                partialAt (fun z => christoffel g z k.castSucc k.castSucc j'.castSucc) x i'.castSucc)) +
                ∑ k : Fin 5, ∑ l : Fin 5, (christoffel g x k k l * christoffel g x l i'.castSucc j'.castSucc -
                  christoffel g x k i'.castSucc l * christoffel g x l k j'.castSucc))
            have hev1 : (fun w => partialAt (fun z => partialAt (fun u => g₁ u i'.castSucc j'.castSucc) z 4) (snoc5 y w) 4) =ᶠ[𝓝 (0 : ℝ)]
                fun w => rhs g₁ (snoc5 y w) := by
              filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε)] with w hw
              exact gn_ricci_d2 hU hcd₁ hsym₁ hdet₁ hgn₁ hric₁
                (snoc_mem_cylinder hy (by simpa [Metric.mem_ball] using hw)) i' j'
            have hev2 : (fun w => partialAt (fun z => partialAt (fun u => g₂ u i'.castSucc j'.castSucc) z 4) (snoc5 y w) 4) =ᶠ[𝓝 (0 : ℝ)]
                fun w => rhs g₂ (snoc5 y w) := by
              filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε)] with w hw
              exact gn_ricci_d2 hU hcd₂ hsym₂ hdet₂ hgn₂ hric₂
                (snoc_mem_cylinder hy (by simpa [Metric.mem_ball] using hw)) i' j'
            rw [hev1.iteratedDeriv_eq N, hev2.iteratedDeriv_eq N]
            have hrhs_ag : AgreesToOrder U N (rhs g₁) (rhs g₂) := by
              refine agreesToOrder_mul hε hU contDiffOn_const contDiffOn_const ?_ ?_ (fun _ _ _ _ => rfl) ?_
              · exact (ContDiffOn.sum fun k _ =>
                  (contDiffOn_partialAt_aux (isOpen_cylinder hU) (hΓ_cd g₁ hcd₁ hdet₁ k.castSucc i'.castSucc j'.castSucc)).sub
                  (contDiffOn_partialAt_aux (isOpen_cylinder hU) (hΓ_cd g₁ hcd₁ hdet₁ k.castSucc k.castSucc j'.castSucc))).add
                  (ContDiffOn.sum fun k _ => ContDiffOn.sum fun l _ =>
                    ((hΓ_cd g₁ hcd₁ hdet₁ k k l).mul (hΓ_cd g₁ hcd₁ hdet₁ l i'.castSucc j'.castSucc)).sub
                    ((hΓ_cd g₁ hcd₁ hdet₁ k i'.castSucc l).mul (hΓ_cd g₁ hcd₁ hdet₁ l k j'.castSucc)))
              · exact (ContDiffOn.sum fun k _ =>
                  (contDiffOn_partialAt_aux (isOpen_cylinder hU) (hΓ_cd g₂ hcd₂ hdet₂ k.castSucc i'.castSucc j'.castSucc)).sub
                  (contDiffOn_partialAt_aux (isOpen_cylinder hU) (hΓ_cd g₂ hcd₂ hdet₂ k.castSucc k.castSucc j'.castSucc))).add
                  (ContDiffOn.sum fun k _ => ContDiffOn.sum fun l _ =>
                    ((hΓ_cd g₂ hcd₂ hdet₂ k k l).mul (hΓ_cd g₂ hcd₂ hdet₂ l i'.castSucc j'.castSucc)).sub
                    ((hΓ_cd g₂ hcd₂ hdet₂ k i'.castSucc l).mul (hΓ_cd g₂ hcd₂ hdet₂ l k j'.castSucc)))
              · refine agreesToOrder_add hε hU
                  (ContDiffOn.sum fun k _ =>
                    (contDiffOn_partialAt_aux (isOpen_cylinder hU) (hΓ_cd g₁ hcd₁ hdet₁ k.castSucc i'.castSucc j'.castSucc)).sub
                    (contDiffOn_partialAt_aux (isOpen_cylinder hU) (hΓ_cd g₁ hcd₁ hdet₁ k.castSucc k.castSucc j'.castSucc)))
                  (ContDiffOn.sum fun k _ =>
                    (contDiffOn_partialAt_aux (isOpen_cylinder hU) (hΓ_cd g₂ hcd₂ hdet₂ k.castSucc i'.castSucc j'.castSucc)).sub
                    (contDiffOn_partialAt_aux (isOpen_cylinder hU) (hΓ_cd g₂ hcd₂ hdet₂ k.castSucc k.castSucc j'.castSucc)))
                  (ContDiffOn.sum fun k _ => ContDiffOn.sum fun l _ =>
                    ((hΓ_cd g₁ hcd₁ hdet₁ k k l).mul (hΓ_cd g₁ hcd₁ hdet₁ l i'.castSucc j'.castSucc)).sub
                    ((hΓ_cd g₁ hcd₁ hdet₁ k i'.castSucc l).mul (hΓ_cd g₁ hcd₁ hdet₁ l k j'.castSucc)))
                  (ContDiffOn.sum fun k _ => ContDiffOn.sum fun l _ =>
                    ((hΓ_cd g₂ hcd₂ hdet₂ k k l).mul (hΓ_cd g₂ hcd₂ hdet₂ l i'.castSucc j'.castSucc)).sub
                    ((hΓ_cd g₂ hcd₂ hdet₂ k i'.castSucc l).mul (hΓ_cd g₂ hcd₂ hdet₂ l k j'.castSucc)))
                  ?_ ?_
                · apply agreesToOrder_sum hε hU
                  · intro k _; exact (contDiffOn_partialAt_aux (isOpen_cylinder hU) (hΓ_cd g₁ hcd₁ hdet₁ k.castSucc i'.castSucc j'.castSucc)).sub
                      (contDiffOn_partialAt_aux (isOpen_cylinder hU) (hΓ_cd g₁ hcd₁ hdet₁ k.castSucc k.castSucc j'.castSucc))
                  · intro k _; exact (contDiffOn_partialAt_aux (isOpen_cylinder hU) (hΓ_cd g₂ hcd₂ hdet₂ k.castSucc i'.castSucc j'.castSucc)).sub
                      (contDiffOn_partialAt_aux (isOpen_cylinder hU) (hΓ_cd g₂ hcd₂ hdet₂ k.castSucc k.castSucc j'.castSucc))
                  · intro k _
                    exact agreesToOrder_sub hε hU
                      (contDiffOn_partialAt_aux (isOpen_cylinder hU) (hΓ_cd g₁ hcd₁ hdet₁ k.castSucc i'.castSucc j'.castSucc))
                      (contDiffOn_partialAt_aux (isOpen_cylinder hU) (hΓ_cd g₂ hcd₂ hdet₂ k.castSucc i'.castSucc j'.castSucc))
                      (contDiffOn_partialAt_aux (isOpen_cylinder hU) (hΓ_cd g₁ hcd₁ hdet₁ k.castSucc k.castSucc j'.castSucc))
                      (contDiffOn_partialAt_aux (isOpen_cylinder hU) (hΓ_cd g₂ hcd₂ hdet₂ k.castSucc k.castSucc j'.castSucc))
                      (agreesToOrder_mono (agreesToOrder_tangential hε hU
                        (hΓ_cd g₁ hcd₁ hdet₁ k.castSucc i'.castSucc j'.castSucc)
                        (hΓ_cd g₂ hcd₂ hdet₂ k.castSucc i'.castSucc j'.castSucc)
                        (hΓ_tang_ag k i' j') k) (Nat.le_succ N))
                      (agreesToOrder_mono (agreesToOrder_tangential hε hU
                        (hΓ_cd g₁ hcd₁ hdet₁ k.castSucc k.castSucc j'.castSucc)
                        (hΓ_cd g₂ hcd₂ hdet₂ k.castSucc k.castSucc j'.castSucc)
                        (hΓ_tang_ag k k j') i') (Nat.le_succ N))
                · apply agreesToOrder_sum hε hU
                  · intro k _; exact ContDiffOn.sum fun l _ =>
                      ((hΓ_cd g₁ hcd₁ hdet₁ k k l).mul (hΓ_cd g₁ hcd₁ hdet₁ l i'.castSucc j'.castSucc)).sub
                      ((hΓ_cd g₁ hcd₁ hdet₁ k i'.castSucc l).mul (hΓ_cd g₁ hcd₁ hdet₁ l k j'.castSucc))
                  · intro k _; exact ContDiffOn.sum fun l _ =>
                      ((hΓ_cd g₂ hcd₂ hdet₂ k k l).mul (hΓ_cd g₂ hcd₂ hdet₂ l i'.castSucc j'.castSucc)).sub
                      ((hΓ_cd g₂ hcd₂ hdet₂ k i'.castSucc l).mul (hΓ_cd g₂ hcd₂ hdet₂ l k j'.castSucc))
                  · intro k _
                    apply agreesToOrder_sum hε hU
                    · intro l _; exact ((hΓ_cd g₁ hcd₁ hdet₁ k k l).mul (hΓ_cd g₁ hcd₁ hdet₁ l i'.castSucc j'.castSucc)).sub
                        ((hΓ_cd g₁ hcd₁ hdet₁ k i'.castSucc l).mul (hΓ_cd g₁ hcd₁ hdet₁ l k j'.castSucc))
                    · intro l _; exact ((hΓ_cd g₂ hcd₂ hdet₂ k k l).mul (hΓ_cd g₂ hcd₂ hdet₂ l i'.castSucc j'.castSucc)).sub
                        ((hΓ_cd g₂ hcd₂ hdet₂ k i'.castSucc l).mul (hΓ_cd g₂ hcd₂ hdet₂ l k j'.castSucc))
                    · intro l _
                      exact agreesToOrder_sub hε hU
                        ((hΓ_cd g₁ hcd₁ hdet₁ k k l).mul (hΓ_cd g₁ hcd₁ hdet₁ l i'.castSucc j'.castSucc))
                        ((hΓ_cd g₂ hcd₂ hdet₂ k k l).mul (hΓ_cd g₂ hcd₂ hdet₂ l i'.castSucc j'.castSucc))
                        ((hΓ_cd g₁ hcd₁ hdet₁ k i'.castSucc l).mul (hΓ_cd g₁ hcd₁ hdet₁ l k j'.castSucc))
                        ((hΓ_cd g₂ hcd₂ hdet₂ k i'.castSucc l).mul (hΓ_cd g₂ hcd₂ hdet₂ l k j'.castSucc))
                        (agreesToOrder_mul hε hU (hΓ_cd g₁ hcd₁ hdet₁ k k l) (hΓ_cd g₂ hcd₂ hdet₂ k k l)
                          (hΓ_cd g₁ hcd₁ hdet₁ l i'.castSucc j'.castSucc) (hΓ_cd g₂ hcd₂ hdet₂ l i'.castSucc j'.castSucc)
                          (hΓ_all_ag k k l) (hΓ_all_ag l i'.castSucc j'.castSucc))
                        (agreesToOrder_mul hε hU (hΓ_cd g₁ hcd₁ hdet₁ k i'.castSucc l) (hΓ_cd g₂ hcd₂ hdet₂ k i'.castSucc l)
                          (hΓ_cd g₁ hcd₁ hdet₁ l k j'.castSucc) (hΓ_cd g₂ hcd₂ hdet₂ l k j'.castSucc)
                          (hΓ_all_ag k i'.castSucc l) (hΓ_all_ag l k j'.castSucc))
            exact hrhs_ag N le_rfl y hy
  -- Apply 1D analytic identity theorem on ball 0 ε for each y ∈ U, i, j
  intro x hx
  let y : Point 4 := fun i => x i.castSucc
  have hy : y ∈ U := hx.1
  have hw : x 4 ∈ Metric.ball (0 : ℝ) ε := by simpa [Metric.mem_ball] using hx.2
  have hsnoc_eq : snoc5 y (x 4) = x := by
    ext k; refine Fin.lastCases ?_ (fun j => ?_) k
    · exact snoc5_last y (x 4)
    · exact snoc5_castSucc y (x 4) j
  rw [← hsnoc_eq]
  ext i j
  let d : ℝ → ℝ := fun w => g₁ (snoc5 y w) i j - g₂ (snoc5 y w) i j
  have hsnoc_an : AnalyticOnNhd ℝ (fun w : ℝ => snoc5 y w) (Metric.ball 0 ε) := by
    intro w _
    let L : ℝ →L[ℝ] Point 5 := ContinuousLinearMap.pi fun k =>
      Fin.lastCases (ContinuousLinearMap.id ℝ ℝ) (fun _ => 0) k
    have heq : (fun t : ℝ => snoc5 y t) = fun t => L t + snoc5 y 0 := by
      ext t k; refine Fin.lastCases ?_ (fun r => ?_) k
      · simp only [L, Pi.add_apply, ContinuousLinearMap.pi_apply, Fin.lastCases_last,
          ContinuousLinearMap.id_apply, snoc5_last', add_zero]
      · simp only [L, Pi.add_apply, ContinuousLinearMap.pi_apply, Fin.lastCases_castSucc,
          ContinuousLinearMap.zero_apply, snoc5_castSucc, zero_add]
    rw [heq]; exact (L.analyticAt w).add analyticAt_const
  have hd_an : AnalyticOnNhd ℝ d (Metric.ball 0 ε) := by
    intro w hw'
    have hm := snoc_mem_cylinder hy (by simpa [Metric.mem_ball] using hw')
    exact ((han₁ i j _ hm).comp (hsnoc_an w hw')).sub ((han₂ i j _ hm).comp (hsnoc_an w hw'))
  have hd_zero_deriv : ∀ k : ℕ, iteratedDeriv k d 0 = 0 := by
    intro k
    have h1 := contDiffAt_of_infty ((contDiffOn_slice hU (hcd₁ i j) hy).contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε))) k
    have h2 := contDiffAt_of_infty ((contDiffOn_slice hU (hcd₂ i j) hy).contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε))) k
    rw [iteratedDeriv_fun_sub h1 h2, hall k i j k (Nat.le_succ k) y hy, sub_self]
  have hord : analyticOrderAt d 0 = ⊤ := by
    by_contra hne
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne
    have hle : ((n + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt d 0 :=
      (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hd_an 0 (Metric.mem_ball_self hε))).mpr
        (fun k _ => hd_zero_deriv k)
    rw [← hn] at hle
    exact absurd (Nat.cast_le.mp hle) (by omega)
  have hev0 : d =ᶠ[𝓝 0] 0 := analyticOrderAt_eq_top.mp hord
  have hdx := hd_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball (0 : ℝ) ε).isPreconnected (Metric.mem_ball_self hε) hev0 hw
  exact sub_eq_zero.mp hdx

-- Part 5: Boosted profile, `expNegInvGlue` gluing, and `H3`

noncomputable def psiGlue (k : ℕ) (u : ℝ) : ℝ := u⁻¹ ^ k * expNegInvGlue u

lemma contDiff_psiGlue (k : ℕ) : ContDiff ℝ ∞ (psiGlue k) := by
  have h := expNegInvGlue.contDiff_polynomial_eval_inv_mul (n := ⊤) (Polynomial.X ^ k)
  have heq : (fun x : ℝ => Polynomial.eval x⁻¹ (Polynomial.X ^ k) * expNegInvGlue x) = psiGlue k := by
    ext x; simp [psiGlue]
  rw [← heq]
  exact h.of_le le_rfl

lemma psiGlue_zero_of_nonpos (k : ℕ) {u : ℝ} (hu : u ≤ 0) : psiGlue k u = 0 := by
  simp [psiGlue, expNegInvGlue.zero_of_nonpos hu]

lemma expNegInvGlue_deriv_zero_of_nonpos :
    ∀ k : ℕ, ∀ u ≤ 0, iteratedDeriv k expNegInvGlue u = 0 := by
  intro k
  have hcont : Continuous (iteratedDeriv k expNegInvGlue) :=
    (expNegInvGlue.contDiff (n := (k : ℕ))).continuous_iteratedDeriv' k
  have hlt : ∀ u < 0, iteratedDeriv k expNegInvGlue u = 0 := by
    intro u hu
    have hev : expNegInvGlue =ᶠ[𝓝 u] fun _ => (0 : ℝ) := by
      filter_upwards [isOpen_Iio.mem_nhds hu] with v hv
      exact expNegInvGlue.zero_of_nonpos (le_of_lt hv)
    rw [hev.iteratedDeriv_eq k, iteratedDeriv_const]
    cases k <;> simp
  intro u hu
  rcases lt_or_eq_of_le hu with h | rfl
  · exact hlt u h
  · have hlim : Tendsto (fun n : ℕ => iteratedDeriv k expNegInvGlue (-(1 / ((n : ℝ) + 1)))) atTop (𝓝 (iteratedDeriv k expNegInvGlue 0)) := by
      refine hcont.continuousAt.tendsto.comp ?_
      have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using h0.neg
    have hconst : (fun n : ℕ => iteratedDeriv k expNegInvGlue (-(1 / ((n : ℝ) + 1)))) = fun _ => 0 := by
      ext n
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      exact hlt _ (by linarith)
    rw [hconst] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds

lemma targetQ_eq_zero_of_nonpos {p : Point 4} (hp : p 1 ≤ 0) : targetQ p = 0 := by
  have h0 : expNegInvGlue (p 1) = 0 := expNegInvGlue.zero_of_nonpos hp
  have h1 : deriv expNegInvGlue (p 1) = 0 := by
    simpa [iteratedDeriv_one] using expNegInvGlue_deriv_zero_of_nonpos 1 (p 1) hp
  have h2 : deriv (deriv expNegInvGlue) (p 1) = 0 := by
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using expNegInvGlue_deriv_zero_of_nonpos 2 (p 1) hp
  have h3 : deriv (deriv (deriv expNegInvGlue)) (p 1) = 0 := by
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using expNegInvGlue_deriv_zero_of_nonpos 3 (p 1) hp
  ext i j
  fin_cases i <;> fin_cases j <;> simp [targetQ, h0, h1, h2, h3]

lemma boostedProfile_eq_glue {t u : ℝ} (ht : 0 < t) (hu : 0 < u) :
    boostedProfile (psiGlue 4 t) t ((u - t) / t ^ 2) = t⁻¹ ^ 4 * expNegInvGlue u := by
  unfold boostedProfile psiGlue expNegInvGlue
  rw [if_neg (not_le_of_gt ht), if_neg (not_le_of_gt hu)]
  have ht_ne : t ≠ 0 := ne_of_gt ht
  have hu_ne : u ≠ 0 := ne_of_gt hu
  have hexp : ((u - t) / t ^ 2) / (1 + t * ((u - t) / t ^ 2)) = t⁻¹ - u⁻¹ := by
    have hden : 1 + t * ((u - t) / t ^ 2) = u / t := by field_simp [ht_ne]; ring
    rw [hden]; field_simp [ht_ne, hu_ne]
  rw [hexp, mul_assoc, ← Real.exp_add]
  congr 2; ring

lemma boostedProfile_derivs_eq_glue {t u : ℝ} (ht : 0 < t) (hu : 0 < u) :
    let a := psiGlue 4 t
    let U := (u - t) / t ^ 2
    deriv (boostedProfile a t) U = t ^ 2 * (t⁻¹ ^ 4 * deriv expNegInvGlue u) ∧
    deriv (deriv (boostedProfile a t)) U = t ^ 4 * (t⁻¹ ^ 4 * deriv (deriv expNegInvGlue) u) ∧
    deriv (deriv (deriv (boostedProfile a t))) U =
      t ^ 6 * (t⁻¹ ^ 4 * deriv (deriv (deriv expNegInvGlue)) u) := by
  have ht_ne : t ≠ 0 := ne_of_gt ht
  let a := psiGlue 4 t
  let φ : ℝ → ℝ := fun v => (v - t) / t ^ 2
  have hφ_deriv : ∀ v, HasDerivAt φ (t ^ 2)⁻¹ v := fun v => by
    have h1 : HasDerivAt (fun w => w - t) 1 v := (hasDerivAt_id v).sub_const t
    simpa [φ, div_eq_mul_inv] using h1.mul_const (t ^ 2)⁻¹
  have hbp_smooth : ∀ v > 0, ContDiffAt ℝ ∞ (boostedProfile a t) (φ v) := by
    intro v hv
    have hden : 1 + t * φ v ≠ 0 := by
      have : 1 + t * φ v = v / t := by simp only [φ]; field_simp [ht_ne]; ring
      rw [this]; exact div_ne_zero (ne_of_gt hv) ht_ne
    have h1 : ContDiffAt ℝ ∞ (fun w => w / (1 + t * w)) (φ v) :=
      contDiffAt_id.div (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)) hden
    exact contDiffAt_const.mul h1.exp
  have h0_eq : ∀ v > 0, boostedProfile a t (φ v) = t⁻¹ ^ 4 * expNegInvGlue v :=
    fun v hv => boostedProfile_eq_glue ht hv
  have h1_eq : ∀ v > 0, deriv (boostedProfile a t) (φ v) = t ^ 2 * (t⁻¹ ^ 4 * deriv expNegInvGlue v) := by
    intro v hv
    have hev : (fun w => boostedProfile a t (φ w)) =ᶠ[𝓝 v] fun w => t⁻¹ ^ 4 * expNegInvGlue w := by
      filter_upwards [isOpen_Ioi.mem_nhds hv] with w hw; exact h0_eq w hw
    have hdL : HasDerivAt (fun w => boostedProfile a t (φ w))
        (deriv (boostedProfile a t) (φ v) * (t ^ 2)⁻¹) v :=
      ((hbp_smooth v hv).differentiableAt (by simp)).hasDerivAt.comp v (hφ_deriv v)
    have hdR : HasDerivAt (fun w => t⁻¹ ^ 4 * expNegInvGlue w)
        (t⁻¹ ^ 4 * deriv expNegInvGlue v) v :=
      (((expNegInvGlue.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp)) v).hasDerivAt.const_mul (t⁻¹ ^ 4)
    have heq : deriv (boostedProfile a t) (φ v) * (t ^ 2)⁻¹ = t⁻¹ ^ 4 * deriv expNegInvGlue v := by
      rw [← hdL.deriv, hev.deriv_eq, hdR.deriv]
    calc deriv (boostedProfile a t) (φ v)
        = (deriv (boostedProfile a t) (φ v) * (t ^ 2)⁻¹) * t ^ 2 := by field_simp [ht_ne]
      _ = t ^ 2 * (t⁻¹ ^ 4 * deriv expNegInvGlue v) := by rw [heq]; ring
  have h2_eq : ∀ v > 0, deriv (deriv (boostedProfile a t)) (φ v) =
      t ^ 4 * (t⁻¹ ^ 4 * deriv (deriv expNegInvGlue) v) := by
    intro v hv
    have hev : (fun w => deriv (boostedProfile a t) (φ w)) =ᶠ[𝓝 v]
        fun w => t ^ 2 * (t⁻¹ ^ 4 * deriv expNegInvGlue w) := by
      filter_upwards [isOpen_Ioi.mem_nhds hv] with w hw; exact h1_eq w hw
    have hcd1 : ContDiffAt ℝ 2 (deriv (boostedProfile a t)) (φ v) := by
      have : ContDiffOn ℝ 3 (boostedProfile a t) {w | 1 + t * w ≠ 0} := by
        intro w hw
        exact (contDiffAt_const.mul (contDiffAt_id.div
          (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)) hw).exp).contDiffWithinAt
      have hopen : IsOpen {w : ℝ | 1 + t * w ≠ 0} :=
        isOpen_ne.preimage (continuous_const.add (continuous_const.mul continuous_id))
      have hmem : φ v ∈ {w : ℝ | 1 + t * w ≠ 0} := by
        have : 1 + t * φ v = v / t := by simp only [φ]; field_simp [ht_ne]; ring
        simp [this, div_ne_zero (ne_of_gt hv) ht_ne]
      exact (this.deriv_of_isOpen hopen (by norm_num)).contDiffAt (hopen.mem_nhds hmem)
    have hdL : HasDerivAt (fun w => deriv (boostedProfile a t) (φ w))
        (deriv (deriv (boostedProfile a t)) (φ v) * (t ^ 2)⁻¹) v :=
      (hcd1.differentiableAt (by norm_num)).hasDerivAt.comp v (hφ_deriv v)
    have hcd_g1 : ContDiff ℝ ∞ (deriv expNegInvGlue) := (contDiff_infty_iff_deriv.mp (expNegInvGlue.contDiff (n := ⊤))).2
    have hdR : HasDerivAt (fun w => t ^ 2 * (t⁻¹ ^ 4 * deriv expNegInvGlue w))
        (t ^ 2 * (t⁻¹ ^ 4 * deriv (deriv expNegInvGlue) v)) v :=
      (((hcd_g1.differentiable (by simp)) v).hasDerivAt.const_mul (t⁻¹ ^ 4)).const_mul (t ^ 2)
    have heq : deriv (deriv (boostedProfile a t)) (φ v) * (t ^ 2)⁻¹ =
        t ^ 2 * (t⁻¹ ^ 4 * deriv (deriv expNegInvGlue) v) := by
      rw [← hdL.deriv, hev.deriv_eq, hdR.deriv]
    calc deriv (deriv (boostedProfile a t)) (φ v)
        = (deriv (deriv (boostedProfile a t)) (φ v) * (t ^ 2)⁻¹) * t ^ 2 := by field_simp [ht_ne]
      _ = t ^ 4 * (t⁻¹ ^ 4 * deriv (deriv expNegInvGlue) v) := by rw [heq]; ring
  have h3_eq : deriv (deriv (deriv (boostedProfile a t))) (φ u) =
      t ^ 6 * (t⁻¹ ^ 4 * deriv (deriv (deriv expNegInvGlue)) u) := by
    have hev : (fun w => deriv (deriv (boostedProfile a t)) (φ w)) =ᶠ[𝓝 u]
        fun w => t ^ 4 * (t⁻¹ ^ 4 * deriv (deriv expNegInvGlue) w) := by
      filter_upwards [isOpen_Ioi.mem_nhds hu] with w hw; exact h2_eq w hw
    have hcd2 : ContDiffAt ℝ 1 (deriv (deriv (boostedProfile a t))) (φ u) := by
      have : ContDiffOn ℝ 3 (boostedProfile a t) {w | 1 + t * w ≠ 0} := by
        intro w hw
        exact (contDiffAt_const.mul (contDiffAt_id.div
          (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)) hw).exp).contDiffWithinAt
      have hopen : IsOpen {w : ℝ | 1 + t * w ≠ 0} :=
        isOpen_ne.preimage (continuous_const.add (continuous_const.mul continuous_id))
      have hmem : φ u ∈ {w : ℝ | 1 + t * w ≠ 0} := by
        have : 1 + t * φ u = u / t := by simp only [φ]; field_simp [ht_ne]; ring
        simp [this, div_ne_zero (ne_of_gt hu) ht_ne]
      exact (((this.deriv_of_isOpen hopen (m := 2) (by norm_num)).deriv_of_isOpen hopen (m := 1) (by norm_num)).contDiffAt
        (hopen.mem_nhds hmem))
    have hdL : HasDerivAt (fun w => deriv (deriv (boostedProfile a t)) (φ w))
        (deriv (deriv (deriv (boostedProfile a t))) (φ u) * (t ^ 2)⁻¹) u :=
      (hcd2.differentiableAt (by norm_num)).hasDerivAt.comp u (hφ_deriv u)
    have hcd_g2 : ContDiff ℝ ∞ (deriv (deriv expNegInvGlue)) :=
      (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp (expNegInvGlue.contDiff (n := ⊤))).2).2
    have hdR : HasDerivAt (fun w => t ^ 4 * (t⁻¹ ^ 4 * deriv (deriv expNegInvGlue) w))
        (t ^ 4 * (t⁻¹ ^ 4 * deriv (deriv (deriv expNegInvGlue)) u)) u :=
      (((hcd_g2.differentiable (by simp)) u).hasDerivAt.const_mul (t⁻¹ ^ 4)).const_mul (t ^ 4)
    have heq : deriv (deriv (deriv (boostedProfile a t))) (φ u) * (t ^ 2)⁻¹ =
        t ^ 4 * (t⁻¹ ^ 4 * deriv (deriv (deriv expNegInvGlue)) u) := by
      rw [← hdL.deriv, hev.deriv_eq, hdR.deriv]
    calc deriv (deriv (deriv (boostedProfile a t))) (φ u)
        = (deriv (deriv (deriv (boostedProfile a t))) (φ u) * (t ^ 2)⁻¹) * t ^ 2 := by field_simp [ht_ne]
      _ = t ^ 6 * (t⁻¹ ^ 4 * deriv (deriv (deriv expNegInvGlue)) u) := by rw [heq]; ring
  exact ⟨h1_eq u hu, h2_eq u hu, h3_eq⟩

noncomputable def boostScale (t : ℝ) : Fin 5 → ℝ := ![t ^ 2, (t ^ 2)⁻¹, 1, 1, 1]
def boostOrigin (t : ℝ) : Point 5 := ![0, t, 0, 0, 0]

lemma boostScale_ne_zero {t : ℝ} (ht : 0 < t) (i : Fin 5) : boostScale t i ≠ 0 := by
  have ht_ne : t ≠ 0 := ne_of_gt ht
  fin_cases i <;> simp [boostScale, ht_ne]

lemma boostScale_flat5 {t : ℝ} (ht : 0 < t) (i j : Fin 5) :
    boostScale t i * boostScale t j * flat5 i j = flat5 i j := by
  have ht_ne : t ≠ 0 := ne_of_gt ht
  fin_cases i <;> fin_cases j <;> simp [boostScale, flat5] <;> field_simp [ht_ne]

lemma boostScale_Q {t : ℝ} (ht : 0 < t) {x : Point 5} (hx1 : 0 < x 1) (i j : Fin 4) :
    boostScale t i.castSucc * boostScale t j.castSucc *
      boostedQ (psiGlue 4 t) t (fun k => diagMap (boostScale t) (boostOrigin t) x k.castSucc) i j =
    targetQ (fun k => x k.castSucc) i j := by
  have ht_ne : t ≠ 0 := ne_of_gt ht
  have hdm : (fun k : Fin 4 => diagMap (boostScale t) (boostOrigin t) x k.castSucc) =
      ![t ^ 2 * x 0, (x 1 - t) / t ^ 2, x 2, x 3] := by
    ext k; fin_cases k <;> simp [diagMap, boostScale, boostOrigin, div_eq_mul_inv, mul_comm]
  have hx4 : (fun k : Fin 4 => x k.castSucc) = ![x 0, x 1, x 2, x 3] := by
    ext k; fin_cases k <;> rfl
  rw [hdm, hx4]
  have h0 := boostedProfile_eq_glue ht hx1
  obtain ⟨hd1, hd2, hd3⟩ := boostedProfile_derivs_eq_glue ht hx1
  fin_cases i <;> fin_cases j <;>
    simp [boostedQ, targetQ, boostScale, h0, hd1, hd2, hd3, inv_pow] <;>
    (try field_simp [ht_ne]) <;>
    (try ring) <;>
    (try exact Or.inl trivial)

lemma zero_coord_const {ε : ℝ} {f : Point 5 → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Metric.ball 0 ε))
    (h0 : ∀ x ∈ Metric.ball (0 : Point 5) ε, partialAt f x 0 = 0)
    {x : Point 5} (hx : x ∈ Metric.ball (0 : Point 5) ε) :
    f x = f ![0, x 1, x 2, x 3, x 4] := by
  let γ : ℝ → Point 5 := fun s => ![s, x 1, x 2, x 3, x 4]
  have hγ_mem : ∀ s ∈ Metric.ball (0 : ℝ) ε, γ s ∈ Metric.ball (0 : Point 5) ε := by
    intro s hs
    rw [Metric.mem_ball, dist_zero_right] at hx hs ⊢
    rw [pi_norm_lt_iff (lt_of_le_of_lt (norm_nonneg _) hs)] at hx ⊢
    intro i
    fin_cases i
    · simpa [γ] using hs
    · simpa [γ] using hx 1
    · simpa [γ] using hx 2
    · simpa [γ] using hx 3
    · simpa [γ] using hx 4
  have hγ_deriv : ∀ s, HasDerivAt γ (Pi.single (M := fun _ : Fin 5 => ℝ) (0 : Fin 5) (1 : ℝ)) s := by
    intro s
    rw [hasDerivAt_pi]
    intro i; fin_cases i
    · change HasDerivAt (fun t : ℝ => t) ((Pi.single (M := fun _ : Fin 5 => ℝ) (0 : Fin 5) (1 : ℝ)) 0) s
      simpa [Pi.single_apply] using hasDerivAt_id' s
    · change HasDerivAt (fun _ : ℝ => x 1) ((Pi.single (M := fun _ : Fin 5 => ℝ) (0 : Fin 5) (1 : ℝ)) 1) s
      simpa [Pi.single_apply] using hasDerivAt_const s (x 1)
    · change HasDerivAt (fun _ : ℝ => x 2) ((Pi.single (M := fun _ : Fin 5 => ℝ) (0 : Fin 5) (1 : ℝ)) 2) s
      simpa [Pi.single_apply] using hasDerivAt_const s (x 2)
    · change HasDerivAt (fun _ : ℝ => x 3) ((Pi.single (M := fun _ : Fin 5 => ℝ) (0 : Fin 5) (1 : ℝ)) 3) s
      simpa [Pi.single_apply] using hasDerivAt_const s (x 3)
    · change HasDerivAt (fun _ : ℝ => x 4) ((Pi.single (M := fun _ : Fin 5 => ℝ) (0 : Fin 5) (1 : ℝ)) 4) s
      simpa [Pi.single_apply] using hasDerivAt_const s (x 4)
  have hderiv0 : ∀ s ∈ Metric.ball (0 : ℝ) ε, deriv (fun t => f (γ t)) s = 0 := by
    intro s hs
    have hd : DifferentiableAt ℝ f (γ s) :=
      (hf.contDiffAt (Metric.isOpen_ball.mem_nhds (hγ_mem s hs))).differentiableAt (by simp)
    have hc := hd.hasFDerivAt.comp_hasDerivAt s (hγ_deriv s)
    change deriv (f ∘ γ) s = 0
    rw [hc.deriv]
    exact h0 (γ s) (hγ_mem s hs)
  have hx0 : x 0 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, dist_zero_right] at hx ⊢
    exact (norm_le_pi_norm x 0).trans_lt hx
  have h00 : (0 : ℝ) ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, dist_zero_right] at hx ⊢
    simpa using lt_of_le_of_lt (norm_nonneg x) hx
  have hconst := Convex.is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) (convex_ball (0 : ℝ) ε)
    (fun s hs => ((hf.contDiffAt (Metric.isOpen_ball.mem_nhds (hγ_mem s hs))).differentiableAt (by simp)).comp s
      (hγ_deriv s).differentiableAt |>.differentiableWithinAt)
    (fun s hs => by
      rw [fderivWithin_of_isOpen Metric.isOpen_ball hs]
      apply ContinuousLinearMap.ext_ring
      simp only [ContinuousLinearMap.zero_apply]
      change deriv (fun t => f (γ t)) s = 0
      exact hderiv0 s hs)
    hx0 h00
  have hγx : γ (x 0) = x := by ext i; fin_cases i <;> rfl
  simpa [hγx] using hconst

def expDeg (i j : Fin 5) : ℕ :=
  let p : Fin 5 → ℤ := ![2, -2, 0, 0, 0]
  (4 - p i - p j).toNat

lemma boostScale_mul_psiGlue4 {t : ℝ} (ht : 0 < t) (i j : Fin 5) :
    boostScale t i * boostScale t j * psiGlue 4 t = psiGlue (expDeg i j) t := by
  have ht_ne : t ≠ 0 := ne_of_gt ht
  fin_cases i <;> fin_cases j <;> simp [boostScale, psiGlue, expDeg] <;> field_simp [ht_ne]

theorem prove_H3 :
    (∃ (ε : ℝ) (_ : 0 < ε) (G : ℝ → ℝ → Coefficients 5),
      (∀ i j, AnalyticOnNhd ℝ (fun p : (ℝ × ℝ) × Point 5 => G p.1.1 p.1.2 p.2 i j)
        ((Metric.ball 0 ε ×ˢ Metric.ball 0 ε) ×ˢ Metric.ball 0 ε)) ∧
      (∀ a ∈ Metric.ball (0 : ℝ) ε, ∀ t ∈ Metric.ball (0 : ℝ) ε,
        (∀ x ∈ Metric.ball (0 : Point 5) ε, (G a t x).IsSymm) ∧
        (∀ x ∈ Metric.ball (0 : Point 5) ε, G a t x 4 4 = 1 ∧ ∀ i : Fin 4, G a t x i.castSucc 4 = 0) ∧
        (∀ x ∈ Metric.ball (0 : Point 5) ε, ∀ i j, partialAt (fun y => G a t y i j) x 0 = 0) ∧
        (∀ x ∈ Metric.ball (0 : Point 5) ε, ∀ i j, ricci (G a t) x i j = 0) ∧
        (∀ x ∈ Metric.ball (0 : Point 5) ε, x 4 = 0 →
          G a t x = flat5 ∧
          ∀ i j : Fin 4,
            partialAt (fun y => G a t y i.castSucc j.castSucc) x 4 =
              2 * boostedQ a t (fun k => x k.castSucc) i j))) →
    ∃ (r : ℝ) (_ : 0 < r) (g : Coefficients 5),
      let B := Metric.ball (0 : Point 5) r
      (∀ i j, ContDiffOn ℝ ∞ (fun x => g x i j) B) ∧
      (∀ x ∈ B, IndexOne 4 (g x)) ∧
      (∀ x ∈ B, ∀ i j, partialAt (fun y => g y i j) x 0 = 0) ∧
      (∀ x ∈ B, ∀ i j, ricci g x i j = 0) ∧
      (∀ x ∈ B, x 1 < 0 → g x = flat5) ∧
      ∀ x ∈ B, x 4 = 0 →
        g x = flat5 ∧
        ∀ i j : Fin 4,
          partialAt (fun y => g y i.castSucc j.castSucc) x 4 =
            2 * targetQ (fun k => x k.castSucc) i j := by
  rintro ⟨ε, hε, G, hGan, hGprop⟩
  -- Step 1: Shrink ε to ε₁ so (G a t x).det ≠ 0 on ball 0 ε₁
  have hdet_flat5 : flat5.det = -1 := by
    have hperm : flat5 = (Equiv.swap (0 : Fin 5) 1).permMatrix ℝ := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [flat5, Equiv.Perm.permMatrix, Equiv.swap_apply_def]
    rw [hperm, Matrix.det_permutation, Equiv.Perm.sign_swap (by decide)]
    norm_num
  have hG_det_cont : ContinuousAt (fun p : (ℝ × ℝ) × Point 5 => (G p.1.1 p.1.2 p.2).det) 0 := by
    have hdet_eq : (fun p : (ℝ × ℝ) × Point 5 => (G p.1.1 p.1.2 p.2).det) =
        fun p => ∑ σ : Equiv.Perm (Fin 5), (Equiv.Perm.sign σ : ℝ) * ∏ i, G p.1.1 p.1.2 p.2 (σ i) i := by
      ext p; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
    rw [hdet_eq]
    exact tendsto_finset_sum _ fun σ _ => tendsto_const_nhds.mul
      (tendsto_finset_prod _ fun i _ =>
        (hGan (σ i) i 0 ⟨⟨Metric.mem_ball_self hε, Metric.mem_ball_self hε⟩, Metric.mem_ball_self hε⟩).continuousAt)
  have hG00 : G 0 0 0 = flat5 :=
    ((hGprop 0 (Metric.mem_ball_self hε) 0 (Metric.mem_ball_self hε)).2.2.2.2 0 (Metric.mem_ball_self hε) rfl).1
  have hdet0 : (G 0 0 0).det ≠ 0 := by rw [hG00, hdet_flat5]; norm_num
  have hdet_nhds : ∀ᶠ p : (ℝ × ℝ) × Point 5 in 𝓝 0, (G p.1.1 p.1.2 p.2).det ≠ 0 :=
    hG_det_cont.eventually_ne hdet0
  obtain ⟨ε₀, hε₀_pos, hε₀_det⟩ := Metric.eventually_nhds_iff.mp hdet_nhds
  let ε₁ : ℝ := min ε ε₀
  have hε₁_pos : 0 < ε₁ := lt_min hε hε₀_pos
  have hball_prod : ∀ {ρ : ℝ} {a t : ℝ} {x : Point 5},
      ((a, t), x) ∈ Metric.ball (0 : (ℝ × ℝ) × Point 5) ρ ↔
      a ∈ Metric.ball (0 : ℝ) ρ ∧ t ∈ Metric.ball (0 : ℝ) ρ ∧ x ∈ Metric.ball (0 : Point 5) ρ := by
    intro ρ a t x
    simp [Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff, and_assoc]
  have hdet_G : ∀ a ∈ Metric.ball (0 : ℝ) ε₁, ∀ t ∈ Metric.ball (0 : ℝ) ε₁,
      ∀ x ∈ Metric.ball (0 : Point 5) ε₁, IsUnit (G a t x).det := by
    intro a ha t ht x hx
    have hm : ((a, t), x) ∈ Metric.ball (0 : (ℝ × ℝ) × Point 5) ε₁ := hball_prod.mpr ⟨ha, ht, hx⟩
    exact IsUnit.mk0 _ (hε₀_det (Metric.mem_ball.mp (Metric.ball_subset_ball (min_le_right ε ε₀) hm)))
  -- Step 2: Prove G 0 t x = flat5 on ball 0 ε₁ by gaussian_normal_analytic_unique
  have hball_cyl : ∀ {ρ : ℝ}, cylinder (Metric.ball (0 : Point 4) ρ) ρ = Metric.ball (0 : Point 5) ρ := by
    intro ρ
    ext x
    simp only [cylinder, Set.mem_setOf_eq, Metric.mem_ball, dist_zero_right]
    constructor
    · rintro ⟨h1, h2⟩
      have hρ : 0 < ρ := lt_of_le_of_lt (abs_nonneg _) h2
      rw [pi_norm_lt_iff hρ] at h1 ⊢
      intro i; refine Fin.lastCases ?_ (fun j => h1 j) i
      simpa using h2
    · intro hx
      have hρ : 0 < ρ := lt_of_le_of_lt (norm_nonneg _) hx
      rw [pi_norm_lt_iff hρ] at hx
      refine ⟨(pi_norm_lt_iff hρ).mpr (fun j => hx j.castSucc), by simpa using hx 4⟩
  have hG_zero_flat : ∀ t ∈ Metric.ball (0 : ℝ) ε₁, ∀ x ∈ Metric.ball (0 : Point 5) ε₁,
      G 0 t x = flat5 := by
    intro t ht x hx
    have ht' : t ∈ Metric.ball (0 : ℝ) ε := Metric.ball_subset_ball (min_le_left _ _) ht
    have h0' : (0 : ℝ) ∈ Metric.ball (0 : ℝ) ε := Metric.mem_ball_self hε
    have hp := hGprop 0 h0' t ht'
    have hflat_ric : ∀ y : Point 5, ∀ i j : Fin 5, ricci (fun _ => flat5) y i j = 0 := by
      intro y i j
      have hΓ0 : ∀ z l a b, christoffel (fun _ => flat5) z l a b = 0 := by
        intro z l a b; simp [christoffel, partialAt]
      simp [ricci, hΓ0, partialAt]
    have hflat_sym : flat5.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
    have hflat_det : IsUnit flat5.det := IsUnit.mk0 _ (by rw [hdet_flat5]; norm_num)
    have hflat_gn : flat5 4 4 = 1 ∧ ∀ i : Fin 4, flat5 i.castSucc 4 = 0 := by
      refine ⟨rfl, fun i => ?_⟩; fin_cases i <;> rfl
    have hq0 : ∀ p, boostedQ 0 t p = 0 := by
      intro p
      have hf0 : boostedProfile 0 t = 0 := by ext u; simp [boostedProfile]
      ext i j; fin_cases i <;> fin_cases j <;> simp [boostedQ, hf0]
    have huniq := gaussian_normal_analytic_unique (U := Metric.ball (0 : Point 4) ε₁) (ε := ε₁)
      hε₁_pos Metric.isOpen_ball (g₁ := G 0 t) (g₂ := fun _ => flat5)
      (fun i j y hy => by
        rw [hball_cyl] at hy
        have hy' := Metric.ball_subset_ball (min_le_left _ _) hy
        exact (hGan i j ((0, t), y) ⟨⟨h0', ht'⟩, hy'⟩).comp
          ((analyticAt_const (v := (0, t))).prod analyticAt_id))
      (fun i j _ _ => analyticAt_const)
      (fun y hy => hp.1 y (Metric.ball_subset_ball (min_le_left _ _) (hball_cyl ▸ hy)))
      (fun _ _ => hflat_sym)
      (fun y hy => hdet_G 0 (Metric.mem_ball_self hε₁_pos) t ht y (hball_cyl ▸ hy))
      (fun _ _ => hflat_det)
      (fun y hy => hp.2.1 y (Metric.ball_subset_ball (min_le_left _ _) (hball_cyl ▸ hy)))
      (fun _ _ => hflat_gn)
      (fun y hy i j => hp.2.2.2.1 y (Metric.ball_subset_ball (min_le_left _ _) (hball_cyl ▸ hy)) i.castSucc j.castSucc)
      (fun y _ i j => hflat_ric y i.castSucc j.castSucc)
      (fun y hy => (hp.2.2.2.2 (snoc5 y 0)
        (Metric.ball_subset_ball (min_le_left _ _) (hball_cyl ▸ snoc_mem_cylinder hy (by simpa using hε₁_pos)))
        (snoc5_last y 0)).1)
      (fun y hy i j => by
        have h1 := (hp.2.2.2.2 (snoc5 y 0)
          (Metric.ball_subset_ball (min_le_left _ _) (hball_cyl ▸ snoc_mem_cylinder hy (by simpa using hε₁_pos)))
          (snoc5_last y 0)).2 i j
        have h2 : boostedQ 0 t (fun k => snoc5 y 0 k.castSucc) i j = 0 := by rw [hq0]; rfl
        rw [h1, h2, mul_zero]
        simp [partialAt])
    exact huniq x (hball_cyl.symm ▸ hx)
  -- Step 3: Apply Hadamard division `analytic_div_fst` to G a t x i j - flat5 i j for each (i, j)
  have hH_ex : ∀ p : Fin 5 × Fin 5,
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε₁ ∧ ∃ H : ℝ × (ℝ × Point 5) → ℝ,
        AnalyticOnNhd ℝ H (Metric.ball 0 δ) ∧
        ∀ a t x, (a, (t, x)) ∈ Metric.ball (0 : ℝ × (ℝ × Point 5)) δ →
          G a t x p.1 p.2 - flat5 p.1 p.2 = a * H (a, (t, x)) := by
    intro ⟨i, j⟩
    have hf_an : AnalyticOnNhd ℝ (fun z : ℝ × (ℝ × Point 5) => G z.1 z.2.1 z.2.2 i j - flat5 i j)
        (Metric.ball 0 ε₁) := by
      intro z hz
      have hz_mem : ((z.1, z.2.1), z.2.2) ∈ (Metric.ball 0 ε ×ˢ Metric.ball 0 ε) ×ˢ Metric.ball 0 ε := by
        simp only [Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff] at hz
        have h1 := hz.1.trans_le (min_le_left _ _)
        have h2 := hz.2.1.trans_le (min_le_left _ _)
        have h3 := hz.2.2.trans_le (min_le_left _ _)
        exact ⟨⟨by simpa [Metric.mem_ball], by simpa [Metric.mem_ball]⟩, by simpa [Metric.mem_ball]⟩
      have hreassoc : AnalyticAt ℝ (fun w : ℝ × (ℝ × Point 5) => ((w.1, w.2.1), w.2.2)) z := by
        let L : ℝ × (ℝ × Point 5) →L[ℝ] (ℝ × ℝ) × Point 5 :=
          ((ContinuousLinearMap.fst ℝ ℝ (ℝ × Point 5)).prod
            ((ContinuousLinearMap.fst ℝ ℝ (Point 5)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × Point 5)))).prod
            ((ContinuousLinearMap.snd ℝ ℝ (Point 5)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × Point 5)))
        exact L.analyticAt z
      have hG_at : AnalyticAt ℝ (fun p : (ℝ × ℝ) × Point 5 => G p.1.1 p.1.2 p.2 i j) ((z.1, z.2.1), z.2.2) :=
        hGan i j _ hz_mem
      have hcomp : AnalyticAt ℝ (fun w : ℝ × (ℝ × Point 5) => G w.1 w.2.1 w.2.2 i j) z :=
        AnalyticAt.comp (g := fun p : (ℝ × ℝ) × Point 5 => G p.1.1 p.1.2 p.2 i j)
          (f := fun w : ℝ × (ℝ × Point 5) => ((w.1, w.2.1), w.2.2)) hG_at hreassoc
      exact hcomp.sub analyticAt_const
    have hf_zero : ∀ tx ∈ Metric.ball (0 : ℝ × Point 5) ε₁,
        G 0 tx.1 tx.2 i j - flat5 i j = 0 := by
      intro tx htx
      simp only [Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff] at htx
      rw [hG_zero_flat tx.1 (by simpa [Metric.mem_ball] using htx.1) tx.2
        (by simpa [Metric.mem_ball] using htx.2), sub_self]
    obtain ⟨δ, hδ_pos, hδ_le, H, hH_an, hH_eq⟩ := analytic_div_fst hε₁_pos hf_an hf_zero
    exact ⟨δ, hδ_pos, hδ_le, H, hH_an, fun a t x h => hH_eq a (t, x) h⟩
  choose δij hδij_pos hδij_le Hij hHij_an hHij_eq using hH_ex
  let δ : ℝ := (Finset.univ : Finset (Fin 5 × Fin 5)).inf' Finset.univ_nonempty δij
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff _).mpr (fun p _ => hδij_pos p)
  have hδ_le_ij : ∀ p, δ ≤ δij p := fun p => Finset.inf'_le δij (Finset.mem_univ p)
  have hδ_le_ε₁ : δ ≤ ε₁ := (hδ_le_ij (0, 0)).trans (hδij_le (0, 0))
  -- Step 4: Define glued smooth metric g
  let g : Coefficients 5 := fun x i j =>
    flat5 i j + psiGlue (expDeg i j) (x 1) * Hij (i, j) (psiGlue 4 (x 1), (x 1, ![0, 0, x 2, x 3, x 4]))
  -- Choose r > 0 small enough: r < δ, |psiGlue 4 (x 1)| < δ, |g x i j - flat5 i j| < δ_idx
  obtain ⟨δ_idx, hδ_idx_pos, hidx_near⟩ := indexOne_near_flat5
  have hpsi4_0 : ContinuousAt (psiGlue 4) 0 := (contDiff_psiGlue 4).continuous.continuousAt
  have hpsi4_val : psiGlue 4 0 = 0 := psiGlue_zero_of_nonpos 4 le_rfl
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.continuousAt_iff.mp hpsi4_0 δ hδ_pos
  let r₀ : ℝ := min δ r₁
  have hr₀_pos : 0 < r₀ := lt_min hδ_pos hr₁_pos
  have hg_in_ball : ∀ x ∈ Metric.ball (0 : Point 5) r₀,
      (psiGlue 4 (x 1), (x 1, (![0, 0, x 2, x 3, x 4] : Point 5))) ∈
        Metric.ball (0 : ℝ × (ℝ × Point 5)) δ := by
    intro x hx
    rw [Metric.mem_ball, dist_zero_right] at hx ⊢
    have hlt_r₀ : ∀ k : Fin 5, |x k| < r₀ := fun k => (norm_le_pi_norm x k).trans_lt hx
    have hpsi_lt : |psiGlue 4 (x 1)| < δ := by
      have h := hr₁ (by simpa [dist_zero_right] using (hlt_r₀ 1).trans_le (min_le_right _ _))
      simpa [hpsi4_val, dist_zero_right] using h
    have hx1_lt : |x 1| < δ := (hlt_r₀ 1).trans_le (min_le_left _ _)
    have hvec_lt : ‖(![0, 0, x 2, x 3, x 4] : Point 5)‖ < δ := by
      rw [pi_norm_lt_iff hδ_pos]
      intro k; fin_cases k
      · simpa using hδ_pos
      · simpa using hδ_pos
      · simpa using (hlt_r₀ 2).trans_le (min_le_left _ _)
      · simpa using (hlt_r₀ 3).trans_le (min_le_left _ _)
      · simpa using (hlt_r₀ 4).trans_le (min_le_left _ _)
    simp only [Prod.norm_def, Real.norm_eq_abs, max_lt_iff]
    exact ⟨hpsi_lt, hx1_lt, hvec_lt⟩
  have hg_smooth_r₀ : ∀ i j, ContDiffOn ℝ ∞ (fun x => g x i j) (Metric.ball 0 r₀) := by
    intro i j
    have hcomp_cd : ContDiffOn ℝ ∞
        (fun x : Point 5 => (psiGlue 4 (x 1), (x 1, (![0, 0, x 2, x 3, x 4] : Point 5))))
        (Metric.ball 0 r₀) := by
      have h1 : ContDiff ℝ ∞ (fun x : Point 5 => psiGlue 4 (x 1)) :=
        (contDiff_psiGlue 4).comp (contDiff_apply ℝ ℝ 1)
      have h2 : ContDiff ℝ ∞ (fun x : Point 5 => x 1) := contDiff_apply ℝ ℝ 1
      have h3 : ContDiff ℝ ∞ (fun x : Point 5 => (![0, 0, x 2, x 3, x 4] : Point 5)) := by
        apply contDiff_pi.mpr; intro k; fin_cases k
        · exact contDiff_const
        · exact contDiff_const
        · exact contDiff_apply ℝ ℝ 2
        · exact contDiff_apply ℝ ℝ 3
        · exact contDiff_apply ℝ ℝ 4
      exact (h1.prodMk (h2.prodMk h3)).contDiffOn
    have hH_cd : ContDiffOn ℝ ∞ (Hij (i, j)) (Metric.ball 0 δ) :=
      (((hHij_an (i, j)).mono (Metric.ball_subset_ball (hδ_le_ij (i, j)))).contDiffOn
        Metric.isOpen_ball.uniqueDiffOn).of_le (WithTop.coe_le_coe.mpr le_top)
    exact contDiffOn_const.add
      (((contDiff_psiGlue (expDeg i j)).comp (contDiff_apply ℝ ℝ 1)).contDiffOn.mul
        (hH_cd.comp hcomp_cd hg_in_ball))
  have hg_at_zero : g 0 = flat5 := by
    ext i j; simp [g, psiGlue_zero_of_nonpos _ le_rfl]
  have hg_near_nhds : ∀ᶠ x in 𝓝 (0 : Point 5), ∀ i j, |g x i j - flat5 i j| < δ_idx := by
    rw [eventually_all]; intro i; rw [eventually_all]; intro j
    have hc : ContinuousAt (fun x => |g x i j - flat5 i j|) 0 :=
      ((((hg_smooth_r₀ i j).contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₀_pos))).continuousAt).sub
        continuousAt_const).abs
    have h0 : |g 0 i j - flat5 i j| < δ_idx := by simpa [hg_at_zero] using hδ_idx_pos
    exact hc.eventually (gt_mem_nhds h0)
  have hg_det_nhds : ∀ᶠ x in 𝓝 (0 : Point 5), (g x).det ≠ 0 := by
    have hcd_det : ContinuousAt (fun x => (g x).det) 0 := by
      have hd : (fun x => (g x).det) = fun x => ∑ σ : Equiv.Perm (Fin 5),
          (Equiv.Perm.sign σ : ℝ) * ∏ i, g x (σ i) i := by
        ext x; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
      rw [hd]
      exact tendsto_finset_sum _ fun σ _ => tendsto_const_nhds.mul
        (tendsto_finset_prod _ fun i _ =>
          ((hg_smooth_r₀ (σ i) i).contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₀_pos))).continuousAt)
    exact hcd_det.eventually_ne (by rw [hg_at_zero, hdet_flat5]; norm_num)
  obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.eventually_nhds_iff.mp (hg_near_nhds.and hg_det_nhds)
  let r : ℝ := min 1 (min r₀ r₂)
  have hr_pos : 0 < r := lt_min one_pos (lt_min hr₀_pos hr₂_pos)
  have hr_le_1 : r ≤ 1 := min_le_left _ _
  have hr_le_r₀ : r ≤ r₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hr_le_r₂ : r ≤ r₂ := (min_le_right _ _).trans (min_le_right _ _)
  have hr_le_δ : r ≤ δ := hr_le_r₀.trans (min_le_left _ _)
  have hG_s_indep : ∀ a ∈ Metric.ball (0 : ℝ) ε, ∀ t ∈ Metric.ball (0 : ℝ) ε,
      ∀ x ∈ Metric.ball (0 : Point 5) ε, G a t x = G a t ![0, x 1, x 2, x 3, x 4] := by
    intro a ha t ht x hx
    ext i j
    have han : AnalyticOnNhd ℝ (fun y => G a t y i j) (Metric.ball 0 ε) := by
      intro y hy
      have hpair : AnalyticAt ℝ (fun w : Point 5 => ((a, t), w)) y := by
        have heq : (fun w : Point 5 => ((a, t), w)) = fun w => ContinuousLinearMap.inr ℝ (ℝ × ℝ) (Point 5) w + ((a, t), 0) := by
          ext w <;> simp
        rw [heq]; exact ((ContinuousLinearMap.inr ℝ (ℝ × ℝ) (Point 5)).analyticAt y).add analyticAt_const
      exact (hGan i j ((a, t), y) ⟨⟨ha, ht⟩, hy⟩).comp hpair
    have hcd : ContDiffOn ℝ ∞ (fun y => G a t y i j) (Metric.ball 0 ε) :=
      (han.contDiffOn Metric.isOpen_ball.uniqueDiffOn).of_le (WithTop.coe_le_coe.mpr le_top)
    exact zero_coord_const hcd (fun y hy => (hGprop a ha t ht).2.2.1 y hy i j) hx
  -- Helper: for x ∈ ball 0 r with x 1 > 0, g x = diagMetric (boostScale (x 1)) (boostOrigin (x 1)) (G (psiGlue 4 (x 1)) (x 1)) x
  have hg_pos_eq : ∀ x ∈ Metric.ball (0 : Point 5) r, 0 < x 1 →
      g x = diagMetric (boostScale (x 1)) (boostOrigin (x 1)) (G (psiGlue 4 (x 1)) (x 1)) x := by
    intro x hx hx1
    have hx_r₀ : x ∈ Metric.ball (0 : Point 5) r₀ := Metric.ball_subset_ball hr_le_r₀ hx
    have hmem_δ := hg_in_ball x hx_r₀
    have ha_mem : psiGlue 4 (x 1) ∈ Metric.ball (0 : ℝ) ε := by
      simp only [Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff] at hmem_δ
      exact Metric.mem_ball.mpr (by simpa [dist_zero_right] using hmem_δ.1.trans_le (hδ_le_ε₁.trans (min_le_left _ _)))
    have ht_mem : x 1 ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, dist_zero_right] at hx ⊢
      exact ((norm_le_pi_norm x 1).trans_lt hx).trans_le (hr_le_δ.trans (hδ_le_ε₁.trans (min_le_left _ _)))
    have hdm_eq : diagMap (boostScale (x 1)) (boostOrigin (x 1)) x =
        ![(x 1) ^ 2 * x 0, 0, x 2, x 3, x 4] := by
      ext k; fin_cases k <;> simp [diagMap, boostScale, boostOrigin]
    have hdm_mem : diagMap (boostScale (x 1)) (boostOrigin (x 1)) x ∈ Metric.ball (0 : Point 5) ε := by
      rw [hdm_eq, Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hε]
      rw [Metric.mem_ball, dist_zero_right] at hx
      have hlt_r : ∀ k : Fin 5, |x k| < r := fun k => (norm_le_pi_norm x k).trans_lt hx
      have hr_le_ε : r ≤ ε := hr_le_δ.trans (hδ_le_ε₁.trans (min_le_left _ _))
      intro k; fin_cases k
      · change |(x 1) ^ 2 * x 0| < ε
        rw [abs_mul, abs_pow]
        have h1 : |x 1| ≤ 1 := (le_of_lt (hlt_r 1)).trans hr_le_1
        have h2 : |x 1| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (x 1)]
        calc |x 1| ^ 2 * |x 0| ≤ 1 * |x 0| := mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
          _ = |x 0| := one_mul _
          _ < r := hlt_r 0
          _ ≤ ε := hr_le_ε
      · simpa using hε
      · simpa using (hlt_r 2).trans_le hr_le_ε
      · simpa using (hlt_r 3).trans_le hr_le_ε
      · simpa using (hlt_r 4).trans_le hr_le_ε
    have hG_eq : G (psiGlue 4 (x 1)) (x 1) (diagMap (boostScale (x 1)) (boostOrigin (x 1)) x) =
        G (psiGlue 4 (x 1)) (x 1) ![0, 0, x 2, x 3, x 4] := by
      have hs := hG_s_indep (psiGlue 4 (x 1)) ha_mem (x 1) ht_mem _ hdm_mem
      rw [hs, hdm_eq]
      congr 1
    ext i j
    simp only [g, diagMetric, hG_eq]
    have hdiv := hHij_eq (i, j) (psiGlue 4 (x 1)) (x 1) ![0, 0, x 2, x 3, x 4]
      (Metric.ball_subset_ball (hδ_le_ij (i, j)) hmem_δ)
    have hmul := boostScale_mul_psiGlue4 hx1 i j
    have hfl := boostScale_flat5 hx1 i j
    have hG_split : G (psiGlue 4 (x 1)) (x 1) ![0, 0, x 2, x 3, x 4] i j =
        flat5 i j + psiGlue 4 (x 1) * Hij (i, j) (psiGlue 4 (x 1), (x 1, ![0, 0, x 2, x 3, x 4])) := by
      linarith
    rw [hG_split, mul_add, hfl, ← mul_assoc, hmul]
  -- Local agreement for x₀ ∈ ball 0 r with x₀ 1 > 0: g =ᶠ[𝓝 x₀] diagMetric ... (G (psiGlue 4 (x₀ 1)) (x₀ 1))
  have hg_local_pos : ∀ x₀ ∈ Metric.ball (0 : Point 5) r, 0 < x₀ 1 →
      g =ᶠ[𝓝 x₀] diagMetric (boostScale (x₀ 1)) (boostOrigin (x₀ 1)) (G (psiGlue 4 (x₀ 1)) (x₀ 1)) := by
    intro x₀ hx₀ hx₀1
    let t₀ := x₀ 1
    have ht₀_pos : 0 < t₀ := hx₀1
    have ht₀_lt_r : t₀ < r := by
      rw [Metric.mem_ball, dist_zero_right] at hx₀
      exact (le_abs_self t₀).trans_lt ((norm_le_pi_norm x₀ 1).trans_lt hx₀)
    have ht₀_lt_ε₁ : t₀ < ε₁ := ht₀_lt_r.trans_le (hr_le_δ.trans hδ_le_ε₁)
    -- Open neighborhood W of x₀ where: x ∈ ball 0 r, x 1 > 0, and |x 1 - t₀| < ε₁ * t₀^2 / 4, |x 1 - t₀| < t₀ / 2
    let η : ℝ := min (t₀ / 2) (min (ε₁ * t₀ ^ 2 / 4) (r / 2))
    have hη_pos : 0 < η := lt_min (half_pos ht₀_pos) (lt_min (by positivity) (half_pos hr_pos))
    let W : Set (Point 5) := Metric.ball 0 r ∩ {x | |x 1 - t₀| < η}
    have hW_open : IsOpen W := Metric.isOpen_ball.inter
      (isOpen_lt ((continuous_apply 1).sub continuous_const).abs continuous_const)
    have hx₀_W : x₀ ∈ W := ⟨hx₀, by simp [t₀, hη_pos]⟩
    filter_upwards [hW_open.mem_nhds hx₀_W] with x hxW
    have hx_r : x ∈ Metric.ball (0 : Point 5) r := hxW.1
    have hxt₀ : |x 1 - t₀| < η := hxW.2
    have hx1_pos : 0 < x 1 := by
      have h1 : |x 1 - t₀| < t₀ / 2 := hxt₀.trans_le (min_le_left _ _)
      linarith [(abs_lt.mp h1).1]
    -- Show diagMetric_t x = diagMetric_{t₀} x via gaussian_normal_analytic_unique!
    rw [hg_pos_eq x hx_r hx1_pos]
    let t := x 1
    have ht_lt_r : t < r := by
      rw [Metric.mem_ball, dist_zero_right] at hx_r
      exact (le_abs_self t).trans_lt ((norm_le_pi_norm x 1).trans_lt hx_r)
    have ht_lt_ε₁ : t < ε₁ := ht_lt_r.trans_le (hr_le_δ.trans hδ_le_ε₁)
    have ha_t : psiGlue 4 t ∈ Metric.ball (0 : ℝ) ε₁ := by
      have hm := hg_in_ball x (Metric.ball_subset_ball hr_le_r₀ hx_r)
      simp only [Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff] at hm
      exact Metric.mem_ball.mpr (by simpa [dist_zero_right] using hm.1.trans_le hδ_le_ε₁)
    have ha_t₀ : psiGlue 4 t₀ ∈ Metric.ball (0 : ℝ) ε₁ := by
      have hm := hg_in_ball x₀ (Metric.ball_subset_ball hr_le_r₀ hx₀)
      simp only [Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff] at hm
      exact Metric.mem_ball.mpr (by simpa [dist_zero_right] using hm.1.trans_le hδ_le_ε₁)
    have ht_ball : t ∈ Metric.ball (0 : ℝ) ε₁ :=
      Metric.mem_ball.mpr (by rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos hx1_pos]; exact ht_lt_ε₁)
    have ht₀_ball : t₀ ∈ Metric.ball (0 : ℝ) ε₁ :=
      Metric.mem_ball.mpr (by rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos ht₀_pos]; exact ht₀_lt_ε₁)
    -- Define open U ⊆ Point 4 containing (x 0, x 1, x 2, x 3) where BOTH diagMap_t and diagMap_{t₀} map cylinder U r into ball 0 ε₁!
    let U : Set (Point 4) := {y : Point 4 |
      |y 0| < r ∧ 0 < y 1 ∧ |y 1 - t| < ε₁ * t ^ 2 / 2 ∧ |y 1 - t₀| < ε₁ * t₀ ^ 2 / 2 ∧
      |y 2| < r ∧ |y 3| < r}
    have hU_open : IsOpen U := by
      have o0 : IsOpen {y : Point 4 | |y 0| < r} := isOpen_lt (continuous_apply 0).abs continuous_const
      have o1 : IsOpen {y : Point 4 | 0 < y 1} := isOpen_lt continuous_const (continuous_apply 1)
      have o2 : IsOpen {y : Point 4 | |y 1 - t| < ε₁ * t ^ 2 / 2} :=
        isOpen_lt ((continuous_apply 1).sub continuous_const).abs continuous_const
      have o3 : IsOpen {y : Point 4 | |y 1 - t₀| < ε₁ * t₀ ^ 2 / 2} :=
        isOpen_lt ((continuous_apply 1).sub continuous_const).abs continuous_const
      have o4 : IsOpen {y : Point 4 | |y 2| < r} := isOpen_lt (continuous_apply 2).abs continuous_const
      have o5 : IsOpen {y : Point 4 | |y 3| < r} := isOpen_lt (continuous_apply 3).abs continuous_const
      exact o0.inter (o1.inter (o2.inter (o3.inter (o4.inter o5))))
    have hx_cyl : x ∈ cylinder U r := by
      rw [Metric.mem_ball, dist_zero_right] at hx_r
      have hlt_r : ∀ k : Fin 5, |x k| < r := fun k => (norm_le_pi_norm x k).trans_lt hx_r
      refine ⟨⟨hlt_r 0, hx1_pos, ?_, ?_, hlt_r 2, hlt_r 3⟩, hlt_r 4⟩
      · change |x 1 - t| < ε₁ * t ^ 2 / 2
        simp only [t, sub_self, abs_zero]
        exact div_pos (mul_pos hε₁_pos (sq_pos_of_pos hx1_pos)) two_pos
      · change |x 1 - t₀| < ε₁ * t₀ ^ 2 / 2
        have h1 : |x 1 - t₀| < ε₁ * t₀ ^ 2 / 4 := hxt₀.trans_le ((min_le_right _ _).trans (min_le_left _ _))
        have hpos : 0 < ε₁ * t₀ ^ 2 := mul_pos hε₁_pos (sq_pos_of_pos ht₀_pos)
        linarith
    have hmap_mem : ∀ (s : ℝ), 0 < s → s < r →
        ∀ z ∈ cylinder U r, |z 1 - s| < ε₁ * s ^ 2 / 2 →
        diagMap (boostScale s) (boostOrigin s) z ∈ Metric.ball (0 : Point 5) ε₁ := by
      intro s hs_pos hs_lt z hz hzs
      rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hε₁_pos]
      have hr_le_ε₁ : r ≤ ε₁ := hr_le_δ.trans hδ_le_ε₁
      intro k; fin_cases k
      · change |s ^ 2 * (z 0 - 0)| < ε₁
        rw [sub_zero, abs_mul, abs_pow]
        have hs1 : |s| ≤ 1 := by rw [abs_of_pos hs_pos]; exact (le_of_lt hs_lt).trans hr_le_1
        have hs2 : |s| ^ 2 ≤ 1 := by nlinarith [abs_nonneg s]
        calc |s| ^ 2 * |z 0| ≤ 1 * |z 0| := mul_le_mul_of_nonneg_right hs2 (abs_nonneg _)
          _ = |z 0| := one_mul _
          _ < r := hz.1.1
          _ ≤ ε₁ := hr_le_ε₁
      · change |(s ^ 2)⁻¹ * (z 1 - s)| < ε₁
        rw [abs_mul, abs_inv, abs_pow, abs_of_pos hs_pos]
        have hs2_pos : 0 < (s ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_pos hs_pos)
        calc (s ^ 2)⁻¹ * |z 1 - s| < (s ^ 2)⁻¹ * (ε₁ * s ^ 2 / 2) := mul_lt_mul_of_pos_left hzs hs2_pos
          _ = ε₁ / 2 := by field_simp [ne_of_gt hs_pos]
          _ < ε₁ := half_lt_self hε₁_pos
      · simpa [diagMap, boostScale, boostOrigin] using hz.1.2.2.2.2.1.trans_le hr_le_ε₁
      · simpa [diagMap, boostScale, boostOrigin] using hz.1.2.2.2.2.2.trans_le hr_le_ε₁
      · simpa [diagMap, boostScale, boostOrigin] using hz.2.trans_le hr_le_ε₁
    have hdiag_props : ∀ (s : ℝ) (hs_pos : 0 < s) (hs_lt : s < r)
        (has : psiGlue 4 s ∈ Metric.ball (0 : ℝ) ε₁) (hs_ball : s ∈ Metric.ball (0 : ℝ) ε₁)
        (hU_s : ∀ z ∈ cylinder U r, |z 1 - s| < ε₁ * s ^ 2 / 2),
        let gs := diagMetric (boostScale s) (boostOrigin s) (G (psiGlue 4 s) s)
        (∀ i j, AnalyticOnNhd ℝ (fun z => gs z i j) (cylinder U r)) ∧
        (∀ z ∈ cylinder U r, (gs z).IsSymm) ∧
        (∀ z ∈ cylinder U r, IsUnit (gs z).det) ∧
        (∀ z ∈ cylinder U r, gs z 4 4 = 1 ∧ ∀ i : Fin 4, gs z i.castSucc 4 = 0) ∧
        (∀ z ∈ cylinder U r, ∀ i j : Fin 4, ricci gs z i.castSucc j.castSucc = 0) ∧
        (∀ y ∈ U, gs (snoc5 y 0) = flat5) ∧
        (∀ y ∈ U, ∀ i j : Fin 4,
          partialAt (fun z => gs z i.castSucc j.castSucc) (snoc5 y 0) 4 =
          2 * targetQ y i j) := by
      intro s hs_pos hs_lt has hs_ball hU_s
      have has' : psiGlue 4 s ∈ Metric.ball (0 : ℝ) ε := Metric.ball_subset_ball (min_le_left _ _) has
      have hs' : s ∈ Metric.ball (0 : ℝ) ε := Metric.ball_subset_ball (min_le_left _ _) hs_ball
      have hGp := hGprop (psiGlue 4 s) has' s hs'
      have hmap_an : ∀ z : Point 5, AnalyticAt ℝ (diagMap (boostScale s) (boostOrigin s)) z := by
        intro z
        let L : Point 5 →L[ℝ] Point 5 :=
          ContinuousLinearMap.pi fun k => boostScale s k • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 => ℝ) k
        have heq : diagMap (boostScale s) (boostOrigin s) = fun y => L y - L (boostOrigin s) := by
          ext y k; simp [diagMap, L, mul_sub]
        rw [heq]
        exact (L.analyticAt z).sub analyticAt_const
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro i j z hz
        have hmz := hmap_mem s hs_pos hs_lt z hz (hU_s z hz)
        have hmz' := Metric.ball_subset_ball (min_le_left _ _) hmz
        have hG_an_z : AnalyticAt ℝ (fun w => G (psiGlue 4 s) s w i j) (diagMap (boostScale s) (boostOrigin s) z) :=
          (hGan i j ((psiGlue 4 s, s), diagMap (boostScale s) (boostOrigin s) z) ⟨⟨has', hs'⟩, hmz'⟩).comp
            ((analyticAt_const (v := (psiGlue 4 s, s))).prod analyticAt_id)
        exact analyticAt_const.mul (hG_an_z.comp (hmap_an z))
      · intro z hz
        have hmz := Metric.ball_subset_ball (min_le_left _ _) (hmap_mem s hs_pos hs_lt z hz (hU_s z hz))
        ext i j; change boostScale s j * boostScale s i * G (psiGlue 4 s) s _ j i =
          boostScale s i * boostScale s j * G (psiGlue 4 s) s _ i j
        rw [(hGp.1 _ hmz).apply i j]; ring
      · intro z hz
        exact diagMetric_det_isUnit (boostScale_ne_zero hs_pos) (boostOrigin s)
          (hdet_G (psiGlue 4 s) has s hs_ball _ (hmap_mem s hs_pos hs_lt z hz (hU_s z hz)))
      · intro z hz
        have hmz := Metric.ball_subset_ball (min_le_left _ _) (hmap_mem s hs_pos hs_lt z hz (hU_s z hz))
        refine ⟨?_, fun i => ?_⟩
        · change boostScale s 4 * boostScale s 4 * G (psiGlue 4 s) s _ 4 4 = 1
          rw [(hGp.2.1 _ hmz).1]; simp [boostScale]
        · change boostScale s i.castSucc * boostScale s 4 * G (psiGlue 4 s) s _ i.castSucc 4 = 0
          rw [(hGp.2.1 _ hmz).2 i]; ring
      · intro z hz i j
        have hmz := hmap_mem s hs_pos hs_lt z hz (hU_s z hz)
        have hG_an : ∀ a b, AnalyticOnNhd ℝ (fun w => G (psiGlue 4 s) s w a b) (Metric.ball 0 ε₁) := by
          intro a b w hw
          have hpair : AnalyticAt ℝ (fun u : Point 5 => ((psiGlue 4 s, s), u)) w := by
            have heq : (fun u : Point 5 => ((psiGlue 4 s, s), u)) = fun u => ContinuousLinearMap.inr ℝ (ℝ × ℝ) (Point 5) u + ((psiGlue 4 s, s), 0) := by
              ext u <;> simp
            rw [heq]; exact ((ContinuousLinearMap.inr ℝ (ℝ × ℝ) (Point 5)).analyticAt w).add analyticAt_const
          exact (hGan a b ((psiGlue 4 s, s), w)
            ⟨⟨has', hs'⟩, Metric.ball_subset_ball (min_le_left _ _) hw⟩).comp hpair
        have hG_cd : ∀ a b, ContDiffOn ℝ ∞ (fun w => G (psiGlue 4 s) s w a b) (Metric.ball 0 ε₁) := fun a b =>
          ((hG_an a b).contDiffOn Metric.isOpen_ball.uniqueDiffOn).of_le (WithTop.coe_le_coe.mpr le_top)
        rw [ricci_diagMetric (boostScale_ne_zero hs_pos) (boostOrigin s) Metric.isOpen_ball hG_cd
          (fun w hw => hdet_G (psiGlue 4 s) has s hs_ball w hw) hmz,
          hGp.2.2.2.1 _ (Metric.ball_subset_ball (min_le_left _ _) hmz), mul_zero]
      · intro y hy
        have hmz := Metric.ball_subset_ball (min_le_left _ _)
          (hmap_mem s hs_pos hs_lt (snoc5 y 0) (snoc_mem_cylinder hy (by simpa using hr_pos))
            (hU_s _ (snoc_mem_cylinder hy (by simpa using hr_pos))))
        have hdm4 : diagMap (boostScale s) (boostOrigin s) (snoc5 y 0) 4 = 0 := by
          simp [diagMap, boostScale, boostOrigin, snoc5_last]
        ext i j
        change boostScale s i * boostScale s j * G (psiGlue 4 s) s _ i j = flat5 i j
        rw [(hGp.2.2.2.2 _ hmz hdm4).1]
        exact boostScale_flat5 hs_pos i j
      · intro y hy i j
        have hmz := Metric.ball_subset_ball (min_le_left _ _)
          (hmap_mem s hs_pos hs_lt (snoc5 y 0) (snoc_mem_cylinder hy (by simpa using hr_pos))
            (hU_s _ (snoc_mem_cylinder hy (by simpa using hr_pos))))
        have hdm4 : diagMap (boostScale s) (boostOrigin s) (snoc5 y 0) 4 = 0 := by
          simp [diagMap, boostScale, boostOrigin, snoc5_last]
        have hdiff_G : DifferentiableAt ℝ (fun w => G (psiGlue 4 s) s w i.castSucc j.castSucc)
            (diagMap (boostScale s) (boostOrigin s) (snoc5 y 0)) :=
          ((hGan i.castSucc j.castSucc ((psiGlue 4 s, s), _) ⟨⟨has', hs'⟩, hmz⟩).comp
            ((analyticAt_const (v := (psiGlue 4 s, s))).prod analyticAt_id)).differentiableAt
        have hdiff_comp : DifferentiableAt ℝ
            (fun z => G (psiGlue 4 s) s (diagMap (boostScale s) (boostOrigin s) z) i.castSucc j.castSucc)
            (snoc5 y 0) :=
          hdiff_G.comp (snoc5 y 0) (hasFDerivAt_diagMap (boostScale s) (boostOrigin s) (snoc5 y 0)).differentiableAt
        have hcm : partialAt (fun z => boostScale s i.castSucc * boostScale s j.castSucc *
            G (psiGlue 4 s) s (diagMap (boostScale s) (boostOrigin s) z) i.castSucc j.castSucc) (snoc5 y 0) 4 =
            boostScale s i.castSucc * boostScale s j.castSucc *
            partialAt (fun z => G (psiGlue 4 s) s (diagMap (boostScale s) (boostOrigin s) z) i.castSucc j.castSucc) (snoc5 y 0) 4 := by
          unfold partialAt
          have h := (hdiff_comp.hasFDerivAt.const_mul (boostScale s i.castSucc * boostScale s j.castSucc)).fderiv
          change fderiv ℝ (fun z => (boostScale s i.castSucc * boostScale s j.castSucc) *
            G (psiGlue 4 s) s (diagMap (boostScale s) (boostOrigin s) z) i.castSucc j.castSucc) (snoc5 y 0)
            (Pi.single 4 1) = _
          rw [h]; simp [smul_eq_mul]
        change partialAt (fun z => boostScale s i.castSucc * boostScale s j.castSucc *
            G (psiGlue 4 s) s (diagMap (boostScale s) (boostOrigin s) z) i.castSucc j.castSucc) (snoc5 y 0) 4 = _
        rw [hcm, partialAt_diagMap (boostScale s) (boostOrigin s) (snoc5 y 0) hdiff_G 4]
        have hbs4 : boostScale s 4 = 1 := rfl
        rw [hbs4, one_mul, (hGp.2.2.2.2 _ hmz hdm4).2 i j]
        have hy1_pos : 0 < snoc5 y 0 1 := by
          change 0 < snoc5 y 0 (1 : Fin 4).castSucc
          rw [snoc5_castSucc]; exact hy.2.1
        have hq := boostScale_Q hs_pos (x := snoc5 y 0) hy1_pos i j
        have hy_eq : (fun k : Fin 4 => snoc5 y 0 k.castSucc) = y := by ext k; exact snoc5_castSucc y 0 k
        rw [hy_eq] at hq
        linarith
    obtain ⟨han1, hsym1, hdet1, hgn1, hric1, hi01, hi11⟩ :=
      hdiag_props t hx1_pos ht_lt_r ha_t ht_ball (fun z hz => hz.1.2.2.1)
    obtain ⟨han2, hsym2, hdet2, hgn2, hric2, hi02, hi12⟩ :=
      hdiag_props t₀ ht₀_pos ht₀_lt_r ha_t₀ ht₀_ball (fun z hz => hz.1.2.2.2.1)
    exact gaussian_normal_analytic_unique hr_pos hU_open han1 han2 hsym1 hsym2 hdet1 hdet2
      hgn1 hgn2 hric1 hric2 (fun y hy => (hi01 y hy).trans (hi02 y hy).symm)
      (fun y hy i j => (hi11 y hy i j).trans (hi12 y hy i j).symm) x hx_cyl
  -- Finally assemble all 6 properties on B = Metric.ball 0 r!
  refine ⟨r, hr_pos, g, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. Smoothness
    intro i j; exact (hg_smooth_r₀ i j).mono (Metric.ball_subset_ball hr_le_r₀)
  · -- 2. IndexOne 4 (g x)
    intro x hx
    have hsym_x : (g x).IsSymm := by
      by_cases hx1 : 0 < x 1
      · rw [hg_pos_eq x hx hx1]
        have hx_r₀ := Metric.ball_subset_ball hr_le_r₀ hx
        have hm := hg_in_ball x hx_r₀
        simp only [Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff] at hm
        have ha' : psiGlue 4 (x 1) ∈ Metric.ball (0 : ℝ) ε := Metric.mem_ball.mpr
          (by simpa [dist_zero_right] using hm.1.trans_le (hδ_le_ε₁.trans (min_le_left _ _)))
        have ht' : x 1 ∈ Metric.ball (0 : ℝ) ε := Metric.mem_ball.mpr
          (by simpa [dist_zero_right] using hm.2.1.trans_le (hδ_le_ε₁.trans (min_le_left _ _)))
        have hdm_mem : diagMap (boostScale (x 1)) (boostOrigin (x 1)) x ∈ Metric.ball (0 : Point 5) ε := by
          rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hε]
          rw [Metric.mem_ball, dist_zero_right] at hx
          have hlt_r : ∀ k : Fin 5, |x k| < r := fun k => (norm_le_pi_norm x k).trans_lt hx
          have hr_le_ε : r ≤ ε := hr_le_δ.trans (hδ_le_ε₁.trans (min_le_left _ _))
          intro k; fin_cases k
          · change |(x 1) ^ 2 * (x 0 - 0)| < ε
            rw [sub_zero, abs_mul, abs_pow]
            have h1 : |x 1| ≤ 1 := (le_of_lt (hlt_r 1)).trans hr_le_1
            have h2 : |x 1| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (x 1)]
            calc |x 1| ^ 2 * |x 0| ≤ 1 * |x 0| := mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
              _ = |x 0| := one_mul _
              _ < r := hlt_r 0
              _ ≤ ε := hr_le_ε
          · simpa [diagMap, boostScale, boostOrigin] using hε
          · simpa [diagMap, boostScale, boostOrigin] using (hlt_r 2).trans_le hr_le_ε
          · simpa [diagMap, boostScale, boostOrigin] using (hlt_r 3).trans_le hr_le_ε
          · simpa [diagMap, boostScale, boostOrigin] using (hlt_r 4).trans_le hr_le_ε
        ext i j; change boostScale (x 1) j * boostScale (x 1) i * G _ _ _ j i =
          boostScale (x 1) i * boostScale (x 1) j * G _ _ _ i j
        rw [((hGprop _ ha' _ ht').1 _ hdm_mem).apply i j]; ring
      · have hle : x 1 ≤ 0 := le_of_not_gt hx1
        have hgf : g x = flat5 := by ext i j; simp [g, psiGlue_zero_of_nonpos _ hle]
        rw [hgf]; ext i j; fin_cases i <;> fin_cases j <;> rfl
    exact hidx_near (g x) hsym_x (hr₂ (Metric.ball_subset_ball hr_le_r₂ hx)).1
  · -- 3. ∂_0 g = 0
    intro x _ i j
    have hconst : (fun t : ℝ => g (x + t • Pi.single (0 : Fin 5) (1 : ℝ)) i j) = fun _ => g x i j := by
      ext t; simp [g, Pi.single_apply]
    have hd : DifferentiableAt ℝ (fun y => g y i j) x :=
      (((hg_smooth_r₀ i j).mono (Metric.ball_subset_ball hr_le_r₀)).contDiffAt
        (Metric.isOpen_ball.mem_nhds ‹x ∈ Metric.ball 0 r›)).differentiableAt (by simp)
    have hline : HasDerivAt (fun t : ℝ => x + t • Pi.single (M := fun _ : Fin 5 => ℝ) (0 : Fin 5) (1 : ℝ))
        (Pi.single (M := fun _ : Fin 5 => ℝ) (0 : Fin 5) (1 : ℝ)) 0 := by
      have h : HasDerivAt (fun t : ℝ => x + t • Pi.single (M := fun _ : Fin 5 => ℝ) (0 : Fin 5) (1 : ℝ))
          (0 + (1 : ℝ) • Pi.single (M := fun _ : Fin 5 => ℝ) (0 : Fin 5) (1 : ℝ)) 0 :=
        (hasDerivAt_const (0 : ℝ) x).add
          ((hasDerivAt_id' (0 : ℝ)).smul_const (Pi.single (M := fun _ : Fin 5 => ℝ) (0 : Fin 5) (1 : ℝ)))
      simpa only [zero_add, one_smul] using h
    have hx0 : x + (0 : ℝ) • Pi.single (M := fun _ : Fin 5 => ℝ) (0 : Fin 5) (1 : ℝ) = x := by simp
    have hd' : HasFDerivAt (fun y => g y i j) (fderiv ℝ (fun y => g y i j) x)
        (x + (0 : ℝ) • Pi.single (M := fun _ : Fin 5 => ℝ) (0 : Fin 5) (1 : ℝ)) := by
      rw [hx0]; exact hd.hasFDerivAt
    have hc := hd'.comp_hasDerivAt 0 hline
    have hd0 : deriv (fun t : ℝ => g (x + t • Pi.single (M := fun _ : Fin 5 => ℝ) (0 : Fin 5) (1 : ℝ)) i j) 0 = 0 := by
      rw [hconst, deriv_const]
    exact hc.deriv.symm.trans hd0
  · -- 4. Ricci flat on B
    have hric_neg : ∀ x ∈ Metric.ball (0 : Point 5) r, x 1 < 0 → ∀ i j, ricci g x i j = 0 := by
      intro x hx hx1 i j
      have hopen_neg : IsOpen {y : Point 5 | y 1 < 0} := isOpen_lt (continuous_apply 1) continuous_const
      have hev : g =ᶠ[𝓝 x] fun _ => flat5 := by
        filter_upwards [hopen_neg.mem_nhds hx1] with y hy
        ext a b; simp [g, psiGlue_zero_of_nonpos _ (le_of_lt hy)]
      have hΓ_ev : ∀ l a b : Fin 5, christoffel g =ᶠ[𝓝 x] christoffel (fun _ => flat5) := by
        intro _ _ _
        filter_upwards [hopen_neg.mem_nhds hx1] with y hy
        ext l a b
        have hev_y : ∀ p q, (fun z => g z p q) =ᶠ[𝓝 y] fun _ => flat5 p q := fun p q => by
          filter_upwards [hopen_neg.mem_nhds hy] with z hz
          simp [g, psiGlue_zero_of_nonpos _ (le_of_lt hz)]
        unfold christoffel
        have hg_y : g y = flat5 := by ext p q; simp [g, psiGlue_zero_of_nonpos _ (le_of_lt hy)]
        rw [hg_y]
        congr 1; apply Finset.sum_congr rfl; intro k _
        unfold partialAt
        rw [(hev_y b k).fderiv_eq, (hev_y a k).fderiv_eq, (hev_y a b).fderiv_eq]
      have hΓ0 : ∀ y l a b, christoffel (fun _ => flat5) y l a b = 0 := fun y l a b => by
        simp [christoffel, partialAt]
      unfold ricci
      apply Finset.sum_eq_zero; intro k _
      have hev1 : (fun y => christoffel g y k i j) =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
        (hΓ_ev k i j).mono fun y hy => by dsimp only; rw [hy, hΓ0]
      have hev2 : (fun y => christoffel g y k k j) =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
        (hΓ_ev k k j).mono fun y hy => by dsimp only; rw [hy, hΓ0]
      have hΓx : ∀ l a b, christoffel g x l a b = 0 := fun l a b => by
        have := (hΓ_ev l a b).self_of_nhds; rw [this, hΓ0]
      unfold partialAt
      rw [hev1.fderiv_eq, hev2.fderiv_eq]
      simp [hΓx]
    have hric_cont : ∀ i j, ContinuousOn (fun x => ricci g x i j) (Metric.ball 0 r) := by
      intro i j
      have hgm := fun a b => (hg_smooth_r₀ a b).mono (Metric.ball_subset_ball hr_le_r₀)
      have hdet_g : ∀ x ∈ Metric.ball (0 : Point 5) r, IsUnit (g x).det := fun x hx =>
        IsUnit.mk0 _ (hr₂ (Metric.ball_subset_ball hr_le_r₂ hx)).2
      have hdet_cd : ContDiffOn ℝ ∞ (fun x => (g x).det) (Metric.ball 0 r) := by
        have h : (fun x => (g x).det) = fun x => ∑ σ : Equiv.Perm (Fin 5),
            (Equiv.Perm.sign σ : ℝ) * ∏ a, g x (σ a) a := by
          ext x; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
        rw [h]; apply ContDiffOn.sum; intro σ _; refine contDiffOn_const.mul ?_
        exact contDiffOn_finset_prod_aux Finset.univ _ (fun a _ => hgm (σ a) a)
      have hinv_cd : ∀ a b, ContDiffOn ℝ ∞ (fun x => (g x)⁻¹ a b) (Metric.ball 0 r) := by
        intro a b
        have hadj_cd : ContDiffOn ℝ ∞ (fun x => (g x).adjugate a b) (Metric.ball 0 r) := by
          have h : (fun x => (g x).adjugate a b) = fun x => ∑ σ : Equiv.Perm (Fin 5),
              (Equiv.Perm.sign σ : ℝ) * ∏ c, (g x).updateRow b (Pi.single a 1) (σ c) c := by
            ext x; rw [Matrix.adjugate_apply]; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
          rw [h]; apply ContDiffOn.sum; intro σ _; refine contDiffOn_const.mul ?_
          refine contDiffOn_finset_prod_aux Finset.univ _ (fun c _ => ?_)
          by_cases hc : σ c = b
          · simp [hc, Matrix.updateRow_self]; exact contDiffOn_const
          · simp [Matrix.updateRow_ne hc]; exact hgm (σ c) c
        exact ((hdet_cd.inv (fun x hx => (hdet_g x hx).ne_zero)).mul hadj_cd).congr
          (fun x _ => by simp [Matrix.inv_def, Ring.inverse_eq_inv'])
      have hΓ_cd : ∀ l a b, ContDiffOn ℝ ∞ (fun x => christoffel g x l a b) (Metric.ball 0 r) := by
        intro l a b; unfold christoffel
        refine (ContDiffOn.sum fun k _ => (hinv_cd l k).mul
          (((contDiffOn_partialAt_aux Metric.isOpen_ball (hgm b k)).add
            (contDiffOn_partialAt_aux Metric.isOpen_ball (hgm a k))).sub
            (contDiffOn_partialAt_aux Metric.isOpen_ball (hgm a b)))).div_const 2
      have hric_cd : ContDiffOn ℝ ∞ (fun x => ricci g x i j) (Metric.ball 0 r) := by
        unfold ricci
        apply ContDiffOn.sum; intro k _
        refine ((contDiffOn_partialAt_aux Metric.isOpen_ball (hΓ_cd k i j)).sub
          (contDiffOn_partialAt_aux Metric.isOpen_ball (hΓ_cd k k j))).add ?_
        apply ContDiffOn.sum; intro l _
        exact ((hΓ_cd k k l).mul (hΓ_cd l i j)).sub ((hΓ_cd k i l).mul (hΓ_cd l k j))
      exact hric_cd.continuousOn
    intro x hx i j
    rcases lt_trichotomy (x 1) 0 with hlt | heq | hgt
    · exact hric_neg x hx hlt i j
    · -- x 1 = 0: limit from x 1 < 0 by continuity of ricci g · i j on B!
      have hlim_pt : ∀ᶠ n : ℕ in atTop, x - (1 / ((n : ℝ) + 1)) • Pi.single (1 : Fin 5) (1 : ℝ) ∈ Metric.ball (0 : Point 5) r := by
        have htend : Tendsto (fun n : ℕ => x - (1 / ((n : ℝ) + 1)) • Pi.single (1 : Fin 5) (1 : ℝ)) atTop (𝓝 x) := by
          have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat
          simpa using tendsto_const_nhds.sub (h0.smul_const (Pi.single (1 : Fin 5) (1 : ℝ)))
        exact htend.eventually (Metric.isOpen_ball.mem_nhds hx)
      have hcont_x : ContinuousAt (fun y => ricci g y i j) x :=
        (hric_cont i j).continuousAt (Metric.isOpen_ball.mem_nhds hx)
      have htend_ric : Tendsto (fun n : ℕ => ricci g (x - (1 / ((n : ℝ) + 1)) • Pi.single (1 : Fin 5) (1 : ℝ)) i j)
          atTop (𝓝 (ricci g x i j)) := by
        refine hcont_x.tendsto.comp ?_
        have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        simpa using tendsto_const_nhds.sub (h0.smul_const (Pi.single (1 : Fin 5) (1 : ℝ)))
      have hev0 : (fun n : ℕ => ricci g (x - (1 / ((n : ℝ) + 1)) • Pi.single (1 : Fin 5) (1 : ℝ)) i j) =ᶠ[atTop]
          fun _ => (0 : ℝ) := by
        filter_upwards [hlim_pt] with n hn
        refine hric_neg _ hn ?_ i j
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one, heq, zero_sub]
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
      exact tendsto_nhds_unique htend_ric (tendsto_const_nhds.congr' hev0.symm)
    · -- x 1 > 0: local equality with diagMetric
      have hloc := hg_local_pos x hx hgt
      let gs := diagMetric (boostScale (x 1)) (boostOrigin (x 1)) (G (psiGlue 4 (x 1)) (x 1))
      have hΓ_loc : christoffel g =ᶠ[𝓝 x] christoffel gs := by
        obtain ⟨V, hV_eq, hV_open, hxV⟩ := eventually_nhds_iff.mp hloc
        filter_upwards [hV_open.mem_nhds hxV] with y hy
        ext l a b
        have hev_y : ∀ p q, (fun z => g z p q) =ᶠ[𝓝 y] fun z => gs z p q := fun p q => by
          filter_upwards [hV_open.mem_nhds hy] with z hz
          exact congrFun (congrFun (hV_eq z hz) p) q
        unfold christoffel
        rw [hV_eq y hy]
        congr 1; apply Finset.sum_congr rfl; intro k _
        unfold partialAt
        rw [(hev_y b k).fderiv_eq, (hev_y a k).fderiv_eq, (hev_y a b).fderiv_eq]
      have hric_eq : ricci g x i j = ricci gs x i j := by
        unfold ricci
        apply Finset.sum_congr rfl; intro k _
        have h1 : (fun y => christoffel g y k i j) =ᶠ[𝓝 x] fun y => christoffel gs y k i j :=
          hΓ_loc.mono fun y hy => congrFun (congrFun (congrFun hy k) i) j
        have h2 : (fun y => christoffel g y k k j) =ᶠ[𝓝 x] fun y => christoffel gs y k k j :=
          hΓ_loc.mono fun y hy => congrFun (congrFun (congrFun hy k) k) j
        unfold partialAt
        rw [h1.fderiv_eq, h2.fderiv_eq, hΓ_loc.self_of_nhds]
      rw [hric_eq]
      have hx_r₀ := Metric.ball_subset_ball hr_le_r₀ hx
      have hm := hg_in_ball x hx_r₀
      simp only [Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff] at hm
      have ha₁ : psiGlue 4 (x 1) ∈ Metric.ball (0 : ℝ) ε₁ := Metric.mem_ball.mpr (by simpa [dist_zero_right] using hm.1.trans_le hδ_le_ε₁)
      have ht₁ : x 1 ∈ Metric.ball (0 : ℝ) ε₁ := Metric.mem_ball.mpr (by simpa [dist_zero_right] using hm.2.1.trans_le hδ_le_ε₁)
      have ha' := Metric.ball_subset_ball (min_le_left _ _) ha₁
      have ht' := Metric.ball_subset_ball (min_le_left _ _) ht₁
      have hdm_mem : diagMap (boostScale (x 1)) (boostOrigin (x 1)) x ∈ Metric.ball (0 : Point 5) ε₁ := by
        rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hε₁_pos]
        rw [Metric.mem_ball, dist_zero_right] at hx
        have hlt_r : ∀ k : Fin 5, |x k| < r := fun k => (norm_le_pi_norm x k).trans_lt hx
        have hr_le_ε₁ : r ≤ ε₁ := hr_le_δ.trans hδ_le_ε₁
        intro k; fin_cases k
        · change |(x 1) ^ 2 * (x 0 - 0)| < ε₁
          rw [sub_zero, abs_mul, abs_pow]
          have h1 : |x 1| ≤ 1 := (le_of_lt (hlt_r 1)).trans hr_le_1
          have h2 : |x 1| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (x 1)]
          calc |x 1| ^ 2 * |x 0| ≤ 1 * |x 0| := mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
            _ = |x 0| := one_mul _
            _ < r := hlt_r 0
            _ ≤ ε₁ := hr_le_ε₁
        · simpa [diagMap, boostScale, boostOrigin] using hε₁_pos
        · simpa [diagMap, boostScale, boostOrigin] using (hlt_r 2).trans_le hr_le_ε₁
        · simpa [diagMap, boostScale, boostOrigin] using (hlt_r 3).trans_le hr_le_ε₁
        · simpa [diagMap, boostScale, boostOrigin] using (hlt_r 4).trans_le hr_le_ε₁
      have hG_an : ∀ a b, AnalyticOnNhd ℝ (fun w => G (psiGlue 4 (x 1)) (x 1) w a b) (Metric.ball 0 ε₁) := by
        intro a b w hw
        have hpair : AnalyticAt ℝ (fun u : Point 5 => ((psiGlue 4 (x 1), x 1), u)) w := by
          have heq : (fun u : Point 5 => ((psiGlue 4 (x 1), x 1), u)) = fun u => ContinuousLinearMap.inr ℝ (ℝ × ℝ) (Point 5) u + ((psiGlue 4 (x 1), x 1), 0) := by
            ext u <;> simp
          rw [heq]; exact ((ContinuousLinearMap.inr ℝ (ℝ × ℝ) (Point 5)).analyticAt w).add analyticAt_const
        exact (hGan a b ((psiGlue 4 (x 1), x 1), w)
          ⟨⟨ha', ht'⟩, Metric.ball_subset_ball (min_le_left _ _) hw⟩).comp hpair
      have hG_cd : ∀ a b, ContDiffOn ℝ ∞ (fun w => G (psiGlue 4 (x 1)) (x 1) w a b) (Metric.ball 0 ε₁) := fun a b =>
        ((hG_an a b).contDiffOn Metric.isOpen_ball.uniqueDiffOn).of_le (WithTop.coe_le_coe.mpr le_top)
      rw [ricci_diagMetric (boostScale_ne_zero hgt) (boostOrigin (x 1)) Metric.isOpen_ball hG_cd
        (fun w hw => hdet_G _ ha₁ _ ht₁ w hw) hdm_mem,
        (hGprop _ ha' _ ht').2.2.2.1 _ (Metric.ball_subset_ball (min_le_left _ _) hdm_mem), mul_zero]
  · -- 5. g x = flat5 for x 1 < 0
    intro x _ hx1
    ext i j; simp [g, psiGlue_zero_of_nonpos _ (le_of_lt hx1)]
  · -- 6. Initial data on x 4 = 0
    intro x hx hx4
    by_cases hx1 : 0 < x 1
    · have hloc := hg_local_pos x hx hx1
      let gs := diagMetric (boostScale (x 1)) (boostOrigin (x 1)) (G (psiGlue 4 (x 1)) (x 1))
      have hx_r₀ := Metric.ball_subset_ball hr_le_r₀ hx
      have hm := hg_in_ball x hx_r₀
      simp only [Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff] at hm
      have ha' : psiGlue 4 (x 1) ∈ Metric.ball (0 : ℝ) ε := Metric.mem_ball.mpr
        (by simpa [dist_zero_right] using hm.1.trans_le (hδ_le_ε₁.trans (min_le_left _ _)))
      have ht' : x 1 ∈ Metric.ball (0 : ℝ) ε := Metric.mem_ball.mpr
        (by simpa [dist_zero_right] using hm.2.1.trans_le (hδ_le_ε₁.trans (min_le_left _ _)))
      have hdm_mem : diagMap (boostScale (x 1)) (boostOrigin (x 1)) x ∈ Metric.ball (0 : Point 5) ε := by
        rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hε]
        rw [Metric.mem_ball, dist_zero_right] at hx
        have hlt_r : ∀ k : Fin 5, |x k| < r := fun k => (norm_le_pi_norm x k).trans_lt hx
        have hr_le_ε : r ≤ ε := hr_le_δ.trans (hδ_le_ε₁.trans (min_le_left _ _))
        intro k; fin_cases k
        · change |(x 1) ^ 2 * (x 0 - 0)| < ε
          rw [sub_zero, abs_mul, abs_pow]
          have h1 : |x 1| ≤ 1 := (le_of_lt (hlt_r 1)).trans hr_le_1
          have h2 : |x 1| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (x 1)]
          calc |x 1| ^ 2 * |x 0| ≤ 1 * |x 0| := mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
            _ = |x 0| := one_mul _
            _ < r := hlt_r 0
            _ ≤ ε := hr_le_ε
        · simpa [diagMap, boostScale, boostOrigin] using hε
        · simpa [diagMap, boostScale, boostOrigin] using (hlt_r 2).trans_le hr_le_ε
        · simpa [diagMap, boostScale, boostOrigin] using (hlt_r 3).trans_le hr_le_ε
        · simpa [diagMap, boostScale, boostOrigin] using (hlt_r 4).trans_le hr_le_ε
      have hdm4 : diagMap (boostScale (x 1)) (boostOrigin (x 1)) x 4 = 0 := by
        simp [diagMap, boostScale, boostOrigin, hx4]
      refine ⟨?_, fun i j => ?_⟩
      · rw [hg_pos_eq x hx hx1]
        ext i j; change boostScale (x 1) i * boostScale (x 1) j * G _ _ _ i j = flat5 i j
        rw [((hGprop _ ha' _ ht').2.2.2.2 _ hdm_mem hdm4).1]
        exact boostScale_flat5 hx1 i j
      · have hev_ij : (fun y => g y i.castSucc j.castSucc) =ᶠ[𝓝 x] fun y => gs y i.castSucc j.castSucc :=
          hloc.mono fun y hy => congrFun (congrFun hy i.castSucc) j.castSucc
        have hpeq : partialAt (fun y => g y i.castSucc j.castSucc) x 4 =
            partialAt (fun y => gs y i.castSucc j.castSucc) x 4 := by
          unfold partialAt; rw [hev_ij.fderiv_eq]
        rw [hpeq]
        have hdiff_G : DifferentiableAt ℝ (fun w => G (psiGlue 4 (x 1)) (x 1) w i.castSucc j.castSucc)
            (diagMap (boostScale (x 1)) (boostOrigin (x 1)) x) :=
          ((hGan i.castSucc j.castSucc ((psiGlue 4 (x 1), x 1), _) ⟨⟨ha', ht'⟩, hdm_mem⟩).comp
            ((analyticAt_const (v := (psiGlue 4 (x 1), x 1))).prod analyticAt_id)).differentiableAt
        have hdiff_comp : DifferentiableAt ℝ
            (fun y => G (psiGlue 4 (x 1)) (x 1) (diagMap (boostScale (x 1)) (boostOrigin (x 1)) y) i.castSucc j.castSucc) x :=
          hdiff_G.comp x (hasFDerivAt_diagMap (boostScale (x 1)) (boostOrigin (x 1)) x).differentiableAt
        have hcm : partialAt (fun y => gs y i.castSucc j.castSucc) x 4 =
            boostScale (x 1) i.castSucc * boostScale (x 1) j.castSucc *
            partialAt (fun y => G (psiGlue 4 (x 1)) (x 1) (diagMap (boostScale (x 1)) (boostOrigin (x 1)) y) i.castSucc j.castSucc) x 4 := by
          unfold partialAt
          have h := (hdiff_comp.hasFDerivAt.const_mul (boostScale (x 1) i.castSucc * boostScale (x 1) j.castSucc)).fderiv
          change fderiv ℝ (fun y => (boostScale (x 1) i.castSucc * boostScale (x 1) j.castSucc) *
            G (psiGlue 4 (x 1)) (x 1) (diagMap (boostScale (x 1)) (boostOrigin (x 1)) y) i.castSucc j.castSucc) x
            (Pi.single 4 1) = _
          rw [h]; simp [smul_eq_mul]
        rw [hcm, partialAt_diagMap (boostScale (x 1)) (boostOrigin (x 1)) x hdiff_G 4]
        have hbs4 : boostScale (x 1) 4 = 1 := rfl
        rw [hbs4, one_mul, ((hGprop _ ha' _ ht').2.2.2.2 _ hdm_mem hdm4).2 i j]
        have hq := boostScale_Q hx1 hx1 i j
        linarith
    · have hle : x 1 ≤ 0 := le_of_not_gt hx1
      refine ⟨by ext i j; simp [g, psiGlue_zero_of_nonpos _ hle], fun i j => ?_⟩
      have hq0 : targetQ (fun k => x k.castSucc) i j = 0 := by
        rw [targetQ_eq_zero_of_nonpos (by simpa using hle)]; rfl
      rw [hq0, mul_zero]
      have hconst : (fun t : ℝ => g (x + t • Pi.single (M := fun _ : Fin 5 => ℝ) (4 : Fin 5) (1 : ℝ)) i.castSucc j.castSucc) =
          fun _ => flat5 i.castSucc j.castSucc := by
        ext t
        have h1 : (x + t • Pi.single (M := fun _ : Fin 5 => ℝ) (4 : Fin 5) (1 : ℝ)) 1 = x 1 := by
          simp [Pi.single_apply]
        simp [g, h1, psiGlue_zero_of_nonpos _ hle]
      have hd : DifferentiableAt ℝ (fun y => g y i.castSucc j.castSucc) x :=
        (((hg_smooth_r₀ i.castSucc j.castSucc).mono (Metric.ball_subset_ball hr_le_r₀)).contDiffAt
          (Metric.isOpen_ball.mem_nhds hx)).differentiableAt (by simp)
      have hline : HasDerivAt (fun t : ℝ => x + t • Pi.single (M := fun _ : Fin 5 => ℝ) (4 : Fin 5) (1 : ℝ))
          (Pi.single (M := fun _ : Fin 5 => ℝ) (4 : Fin 5) (1 : ℝ)) 0 := by
        have h : HasDerivAt (fun t : ℝ => x + t • Pi.single (M := fun _ : Fin 5 => ℝ) (4 : Fin 5) (1 : ℝ))
            (0 + (1 : ℝ) • Pi.single (M := fun _ : Fin 5 => ℝ) (4 : Fin 5) (1 : ℝ)) 0 :=
          (hasDerivAt_const (0 : ℝ) x).add
            ((hasDerivAt_id' (0 : ℝ)).smul_const (Pi.single (M := fun _ : Fin 5 => ℝ) (4 : Fin 5) (1 : ℝ)))
        simpa only [zero_add, one_smul] using h
      have hx0 : x + (0 : ℝ) • Pi.single (M := fun _ : Fin 5 => ℝ) (4 : Fin 5) (1 : ℝ) = x := by simp
      have hd' : HasFDerivAt (fun y => g y i.castSucc j.castSucc) (fderiv ℝ (fun y => g y i.castSucc j.castSucc) x)
          (x + (0 : ℝ) • Pi.single (M := fun _ : Fin 5 => ℝ) (4 : Fin 5) (1 : ℝ)) := by
        rw [hx0]; exact hd.hasFDerivAt
      have hc := hd'.comp_hasDerivAt 0 hline
      have hd0 : deriv (fun t : ℝ => g (x + t • Pi.single (M := fun _ : Fin 5 => ℝ) (4 : Fin 5) (1 : ℝ)) i.castSucc j.castSucc) 0 = 0 := by
        rw [hconst, deriv_const]
      exact hc.deriv.symm.trans hd0


end OMA.P_mo_483282_R2_H2_R1_H2_R1_H3

theorem OMA.solution : OMA.R_mo_483282_R2_H2_R1_H2_R1.H3 :=
  OMA.P_mo_483282_R2_H2_R1_H2_R1_H3.prove_H3
