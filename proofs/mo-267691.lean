import OMAStatements.S_mo_267691
import Mathlib

namespace OMA_Helpers
open Matrix Module

lemma diag {n : ℕ} {ι : Type} (H : ι → Matrix (Fin n) (Fin n) ℂ)
    (hH : ∀ i, (H i).IsHermitian) (hc : ∀ i j, H i * H j = H j * H i) :
    ∃ U ∈ Matrix.unitaryGroup (Fin n) ℂ, ∃ d : ι → Fin n → ℂ,
      ∀ i, H i * U = U * diagonal (d i) := by
  classical
  let T : ι → Module.End ℂ (EuclideanSpace ℂ (Fin n)) := fun i => Matrix.toLpLin 2 2 (H i)
  have hT : ∀ i, (T i).IsSymmetric := fun i => Matrix.isSymmetric_toEuclideanLin_iff.mpr (hH i)
  have hC : Pairwise (Function.onFun Commute T) := by
    intro i j _
    change T i * T j = T j * T i
    simp only [T, Module.End.mul_eq_comp, ← Matrix.toLpLin_mul_same, hc i j]
  have hI := LinearMap.IsSymmetric.directSum_isInternal_of_pairwise_commute hT hC
  have hO := LinearMap.IsSymmetric.orthogonalFamily_iInf_eigenspaces hT
  let v := fun α : ι → ℂ =>
    stdOrthonormalBasis ℂ (⨅ j, End.eigenspace (T j) (α j) : Submodule ℂ (EuclideanSpace ℂ (Fin n)))
  let B := hI.collectedBasis fun α => (v α).toBasis
  have hB : Orthonormal ℂ B := DirectSum.IsInternal.collectedBasis_orthonormal hO hI
    (fun α => by simpa using (v α).orthonormal)
  have := Module.Finite.finite_basis B
  have := Fintype.ofFinite (Σ α : ι → ℂ, Fin (finrank ℂ (⨅ j, End.eigenspace (T j) (α j) : Submodule ℂ (EuclideanSpace ℂ (Fin n)))))
  have hcard := Module.finrank_eq_card_basis B
  rw [finrank_euclideanSpace_fin] at hcard
  let e := Fintype.equivFinOfCardEq hcard.symm
  let b := fun k => B (e.symm k)
  have hb : Orthonormal ℂ b := hB.comp _ e.symm.injective
  refine ⟨Matrix.of fun i k => b k i, ?_, fun i k => (e.symm k).1 i, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff']
    ext j k
    have := orthonormal_iff_ite.mp hb j k
    rw [Matrix.one_apply, ← this]
    simp [Matrix.mul_apply, PiLp.inner_apply, mul_comm]
  · intro i
    ext j k
    have h1 : b k ∈ _ := hI.collectedBasis_mem (fun α => (v α).toBasis) (e.symm k)
    have h2 := End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp h1 i)
    have h3 := congrArg (fun x : EuclideanSpace ℂ (Fin n) => x j) h2
    rw [Matrix.mul_diagonal]
    exact h3.trans (mul_comm _ _)

lemma sum_of_comm {G : Type} [Group G] {n : ℕ} (ρ : G →* Matrix.unitaryGroup (Fin n) ℂ)
    (h : ∀ g h, ρ g * ρ h = ρ h * ρ g) : OMA.S_mo_267691.IsSumOfLines ρ := by
  let M : G → Matrix (Fin n) (Fin n) ℂ := fun g => (ρ g : Matrix (Fin n) (Fin n) ℂ)
  have hs : ∀ g, star (M g) = M g⁻¹ := fun g => by simp [M]
  have hM : ∀ g k, M g * M k = M k * M g := fun g k => congrArg Subtype.val (h g k)
  let H : G × Bool → Matrix (Fin n) (Fin n) ℂ := fun p =>
    if p.2 then M p.1 + M p.1⁻¹ else Complex.I • (M p.1 - M p.1⁻¹)
  obtain ⟨U, hU, d, hd⟩ := diag H (by
    rintro ⟨g, b⟩
    have h1 := hs g
    have h2 := hs g⁻¹
    rw [inv_inv] at h2
    rw [Matrix.star_eq_conjTranspose] at h1 h2
    cases b
    · simp only [H, Matrix.IsHermitian, Bool.false_eq_true, if_false, conjTranspose_smul,
        conjTranspose_sub, h1, h2]
      ext i j
      simp
      ring
    · simp only [H, Matrix.IsHermitian, if_true, conjTranspose_add, h1, h2]
      exact add_comm _ _) (by
    have hc : ∀ g k, Commute (M g) (M k) := hM
    rintro ⟨g, b⟩ ⟨k, c⟩
    change Commute _ _
    cases b <;> cases c <;> simp only [H, Bool.false_eq_true, if_false, if_true] <;>
    first
    | exact ((((hc _ _).sub_left (hc _ _)).sub_right ((hc _ _).sub_left (hc _ _))).smul_left _).smul_right _
    | exact (((hc _ _).sub_left (hc _ _)).add_right ((hc _ _).sub_left (hc _ _))).smul_left _
    | exact (((hc _ _).add_left (hc _ _)).sub_right ((hc _ _).add_left (hc _ _))).smul_right _
    | exact ((hc _ _).add_left (hc _ _)).add_right ((hc _ _).add_left (hc _ _)))
  have hU1 : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hU2 : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  let D : G → Fin n → ℂ := fun g k => (1/2) * d (g, true) k + (-Complex.I/2) * d (g, false) k
  have hD : ∀ g, star U * M g * U = diagonal (D g) := by
    intro g
    have e1 : M g = (1/2 : ℂ) • H (g, true) + (-Complex.I/2) • H (g, false) := by
      ext i j
      simp [H]
      linear_combination (M g i j / 2 - M g⁻¹ i j / 2) * Complex.I_sq
    have e2 : diagonal (D g) = (1/2 : ℂ) • diagonal (d (g, true)) + (-Complex.I/2) • diagonal (d (g, false)) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [D]
      · simp [hij]
    rw [e1, e2, Matrix.mul_assoc, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, hd, hd,
      ← Matrix.mul_smul, ← Matrix.mul_smul, ← Matrix.mul_add, ← Matrix.mul_assoc, hU1,
      Matrix.one_mul]
  have hD1 : ∀ k, D 1 k = 1 := by
    intro k
    have := hD 1
    simp only [M, map_one, OneMemClass.coe_one, Matrix.mul_one, hU1] at this
    simpa using (congrFun (congrFun this k) k).symm
  have hDm : ∀ g k i, D (g * k) i = D g i * D k i := by
    intro g k i
    have h1 : star U * M (g * k) * U = (star U * M g * U) * (star U * M k * U) := by
      have : M (g * k) = M g * M k := by simp [M]
      rw [this]
      calc _ = star U * M g * 1 * M k * U := by simp only [Matrix.mul_assoc, Matrix.one_mul]
        _ = _ := by rw [← hU2]; simp only [Matrix.mul_assoc]
    rw [hD, hD, hD, diagonal_mul_diagonal] at h1
    simpa using congrFun (congrFun h1 i) i
  have hDs : ∀ g i, star (D g i) = D g⁻¹ i := by
    intro g i
    have h1 : star (star U * M g * U) = star U * M g⁻¹ * U := by
      rw [← hs]; simp only [star_mul, star_star, Matrix.mul_assoc]
    rw [hD, hD] at h1
    simpa [Matrix.star_eq_conjTranspose] using congrFun (congrFun h1 i) i
  refine ⟨U, hU, fun k => 
    { toFun := fun g => ⟨D g k, by
        rw [Unitary.mem_iff, hDs, ← hDm, ← hDm]; simp [hD1]⟩
      map_one' := Subtype.ext (hD1 k)
      map_mul' := fun g h => Subtype.ext (hDm g h k) }, fun g => hD g⟩

lemma comm_of_sum {G : Type} [Group G] {n : ℕ} (ρ : G →* Matrix.unitaryGroup (Fin n) ℂ)
    (h : OMA.S_mo_267691.IsSumOfLines ρ) (g k : G) : ρ g * ρ k = ρ k * ρ g := by
  obtain ⟨U, hU, χ, hχ⟩ := h
  have hU2 : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have key : ∀ g, (ρ g : Matrix (Fin n) (Fin n) ℂ) =
      U * diagonal (fun k => (χ k g : ℂ)) * star U := by
    intro g
    rw [← hχ g]
    calc _ = (1 : Matrix (Fin n) (Fin n) ℂ) * ρ g * 1 := by simp
      _ = _ := by rw [← hU2]; simp only [Matrix.mul_assoc]
  have hh : ρ (g * k) = ρ (k * g) := by
    apply Subtype.ext
    rw [key, key]
    congr 3
    ext i
    simp [mul_comm]
  simpa using hh

def z : ZMod 4 → ℂ := ![1, Complex.I, -1, -Complex.I]

def q : QuaternionGroup 2 → Matrix (Fin 2) (Fin 2) ℂ
  | .a i => !![z i, 0; 0, z (-i)]
  | .xa i => !![0, -z (-i); z i, 0]

lemma z_add (i j : ZMod 4) : z (i + j) = z i * z j := by
  have h : ∀ i : ZMod 4, z i = Complex.I ^ i.val := by
    intro i
    change Fin 4 at i
    fin_cases i
    · exact (pow_zero _).symm
    · exact (pow_one _).symm
    · exact Complex.I_sq.symm
    · exact Complex.I_pow_three.symm
  rw [h, h, h, ← pow_add, ZMod.val_add, ← Complex.I_pow_eq_pow_mod]

lemma z_two : z 2 = -1 := rfl
lemma z_zero : z 0 = 1 := rfl
lemma z_one : z 1 = Complex.I := rfl
lemma z_neg_one : z (-1) = -Complex.I := rfl
lemma z_neg_two : z (-2) = -1 := rfl

lemma q_one : q 1 = 1 := by
  change q (.a 0) = 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [q, z_zero]

lemma q_mul (g h : QuaternionGroup 2) : q (g * h) = q g * q h := by
  have e2 : (((2 : ℕ) : ZMod (2 * 2))) = (2 : ZMod 4) := rfl
  rcases g with i | i <;> rcases h with j | j <;> ext k l <;> fin_cases k <;> fin_cases l <;>
    simp [q, Matrix.mul_apply, sub_eq_add_neg, z_add, z_two, z_neg_two, mul_comm]

lemma z_star (i : ZMod 4) : star (z i) = z (-i) := by
  change Fin 4 at i
  fin_cases i
  · change star (1 : ℂ) = 1; simp
  · change star Complex.I = -Complex.I; simp
  · change star (-1 : ℂ) = -1; simp
  · change star (-Complex.I) = Complex.I; simp

lemma z_mul_neg (i : ZMod 4) : z i * z (-i) = 1 := by
  rw [← z_add, add_neg_cancel, z_zero]

lemma q_mem (g : QuaternionGroup 2) : q g ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have hz := z_star
  simp only [Complex.star_def] at hz
  rcases g with i | i <;> ext k l <;> fin_cases k <;> fin_cases l <;>
    simp [q, Matrix.mul_apply, hz, z_mul_neg, mul_comm]

def r : QuaternionGroup 2 →* Matrix.unitaryGroup (Fin 2) ℂ where
  toFun g := ⟨q g, q_mem g⟩
  map_one' := Subtype.ext q_one
  map_mul' g h := Subtype.ext (q_mul g h)

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_267691.main := by
  refine ⟨fun G _ n ρ => ⟨comm_of_sum ρ, sum_of_comm ρ⟩, fun G _ n ρ => sum_of_comm ρ
    fun g h => by rw [← map_mul, mul_comm, map_mul], r, fun hs => ?_, fun A hA => ?_⟩
  · have h1 := congrArg Subtype.val (comm_of_sum r hs (.a 1) (.xa 0))
    change q (.a 1) * q (.xa 0) = q (.xa 0) * q (.a 1) at h1
    have h2 := congrFun (congrFun h1 1) 0
    simp [q, Matrix.mul_apply, z_zero, z_one, z_neg_one] at h2
    have h3 := congrArg Complex.im h2
    norm_num at h3
  · have h1 : A * q (.a 1) = q (.a 1) * A := hA (.a 1)
    have h2 : A * q (.xa 0) = q (.xa 0) * A := hA (.xa 0)
    have a1 := congrFun (congrFun h1 0) 1
    have a2 := congrFun (congrFun h1 1) 0
    have a3 := congrFun (congrFun h2 1) 0
    simp [q, Matrix.mul_apply, z_zero, z_one, z_neg_one] at a1 a2 a3
    have b1 : A 0 1 = 0 := by
      linear_combination (Complex.I / 2) * a1 + A 0 1 * Complex.I_sq
    have b2 : A 1 0 = 0 := by
      linear_combination (-Complex.I / 2) * a2 + A 1 0 * Complex.I_sq
    refine ⟨A 0 0, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [b1, b2, a3]
