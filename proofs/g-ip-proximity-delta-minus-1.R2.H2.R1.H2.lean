import OMAReductions.R_g_ip_proximity_delta_minus_1_R2_H2_R1
import Mathlib.Tactic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Rat.Floor
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Data.Int.GCD

/-!
# Proof of `g-ip-proximity-delta-minus-1.R2.H2.R1.H2`

Author: Xavier Butler (with AI research assistance)

Proximity bound `c ⬝ᵥ a ≤ |minor [c; B] E|` for any Hilbert-basis atom `a` of `B`
with `s ≤ r + 3`:
- Support-restricted Gale duality (`build_atom_gale`) reduces `s ≤ r + 3` to kernel
  dimension `k ≤ 3`.
- For `k ≤ 2`, `kernel_dim_le_two` gives an elementary 1D/2D proof.
- For `k = 3`, we complete the primitive atom vector `t_a ∈ ℤ³` to a unimodular basis
  (`unimodular_complete_3`), reducing to the pure 3D Gale theorem (`pure_3d_gale_bound`):
  projecting rows to `q_j ∈ ℚ²`, the atom condition implies `q` is slab-free.
  - If `conv(q)` contains a strict interior lattice point `z ∈ ℤ²`, 2D Steinitz extracts
    a strict CCW 3- or 4-cycle around `z`, and weighted-Pick averaging gives the bound.
  - If `conv(q)` is hollow, elementary 2D Lovász facet reduction (`hollow_facet_reduce`)
    and a terminating Euclidean shear descent (`box_descent_has_triangle`) extract a
    slab-free triangle, after which 3D Hermite normal form pigeonhole
    (`simplicial_3d_pigeonhole`) and `weighted_pick_3` conclude.
-/

namespace OMA.IPProximityR2H2R1H2

open OMA.S_g_ip_proximity_delta_minus_1
open OMA.R_g_ip_proximity_delta_minus_1_R2_H2_R1
open Matrix

/-! ### Section 1: Core Matrix and PID Splitting Helpers -/

private def augment {r s : ℕ} (c : Fin s → ℤ) (B : Matrix (Fin r) (Fin s) ℤ) :
    Matrix (Fin (r + 1)) (Fin s) ℤ :=
  Matrix.of (Fin.cons c (fun i => B i))

private lemma minor_inj {r s : ℕ} {B : Matrix (Fin r) (Fin s) ℤ} {e : Fin r → Fin s}
    (he : minor B e ≠ 0) : Function.Injective e := by
  intro i j h
  by_contra hh
  apply he
  unfold minor
  apply Matrix.det_zero_of_column_eq hh
  intro k
  simp [h]

private lemma pid_saturated_split {m : ℕ} (K : Submodule ℤ (Fin m → ℤ))
    (hsat : ∀ (n : ℤ) (x : Fin m → ℤ), n ≠ 0 → n • x ∈ K → x ∈ K) :
    ∃ (k : ℕ) (_ : k ≤ m) (U : Matrix (Fin m) (Fin m) ℤ),
      |U.det| = 1 ∧
      (∀ (j : Fin m), j.val < k → (fun i => U i j) ∈ K) ∧
      (∀ (x : Fin m → ℤ), x ∈ K ↔ ∀ j : Fin m, k ≤ j.val → (U⁻¹ *ᵥ x) j = 0) := by
  classical
  let std : Module.Basis (Fin m) ℤ (Fin m → ℤ) := Pi.basisFun ℤ (Fin m)
  obtain ⟨k, o, hko, bO, bN, a, hsnf⟩ :=
    Submodule.exists_smith_normal_form_of_le std K ⊤ le_top
  -- Convert `bO` into a basis of `Fin m → ℤ` and show `o = m`
  let bO_full : Module.Basis (Fin o) ℤ (Fin m → ℤ) := bO.map (LinearEquiv.ofTop ⊤ rfl)
  have hom : o = m := by
    have h1 := Module.finrank_eq_card_basis bO_full
    have h2 := Module.finrank_eq_card_basis std
    simp only [Fintype.card_fin] at h1 h2
    omega
  subst o
  -- Build unimodular matrix `U` with columns `bO_full j`
  let U : Matrix (Fin m) (Fin m) ℤ := Matrix.of fun i j => bO_full j i
  have hU_eq : U = std.toMatrix bO_full := by
    ext i j
    simp [U, std, Module.Basis.toMatrix_apply, Pi.basisFun_repr]
  have hU_unit : IsUnit U.det := by
    let V : Matrix (Fin m) (Fin m) ℤ := bO_full.toMatrix std
    have hUV : U * V = 1 := by
      rw [hU_eq]
      exact std.toMatrix_mul_toMatrix_flip bO_full
    exact isUnit_iff_exists_inv.mpr ⟨V.det, by rw [← Matrix.det_mul, hUV, Matrix.det_one]⟩
  have hU_abs_det : |U.det| = 1 := by
    rcases Int.isUnit_iff.mp hU_unit with h | h <;> simp [h]
  have hU_mul_inv : U * U⁻¹ = 1 := Matrix.mul_nonsing_inv U hU_unit
  have hU_inv_mul : U⁻¹ * U = 1 := Matrix.nonsing_inv_mul U hU_unit
  have hU_mulVec : ∀ c : Fin m → ℤ, U *ᵥ c = ∑ j : Fin m, c j • bO_full j := by
    intro c
    ext i
    simp [U, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  -- Every column `j < k` lies in `K` by saturation
  have hcol_inK : ∀ j : Fin m, j.val < k → (fun i => U i j) ∈ K := by
    intro j hj
    let idx : Fin k := ⟨j.val, hj⟩
    have h1 : (bN idx : Fin m → ℤ) = a idx • bO_full j := by
      have hcast : Fin.castLE hko idx = j := Fin.ext rfl
      simpa [bO_full, hcast] using hsnf idx
    have ha_ne : a idx ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at h1
      have hbn0 : bN idx = 0 := Subtype.ext h1
      exact bN.ne_zero idx hbn0
    have hmem : a idx • bO_full j ∈ K := h1 ▸ (bN idx).2
    have hmem' : bO_full j ∈ K := hsat (a idx) (bO_full j) ha_ne hmem
    simpa [U] using hmem'
  refine ⟨k, hko, U, hU_abs_det, hcol_inK, fun x => ?_⟩
  have hx_eq : U *ᵥ (U⁻¹ *ᵥ x) = x := by
    rw [Matrix.mulVec_mulVec, hU_mul_inv, Matrix.one_mulVec]
  constructor
  · intro hxK
    -- Express `⟨x, hxK⟩` in basis `bN`: `x = ∑ idx : Fin k, (bN.repr ⟨x, hxK⟩ idx * a idx) • bO_full (castLE idx)`
    let d : Fin k → ℤ := fun idx => bN.repr ⟨x, hxK⟩ idx
    have hx_sum : x = ∑ idx : Fin k, (d idx * a idx) • bO_full (Fin.castLE hko idx) := by
      have hcoe : (∑ idx : Fin k, d idx • (bN idx : Fin m → ℤ)) = x := by
        have h1 := congrArg Subtype.val (bN.sum_repr ⟨x, hxK⟩)
        rw [AddSubmonoidClass.coe_finsetSum] at h1
        exact h1
      rw [← hcoe]
      apply Finset.sum_congr rfl
      intro idx _
      have h1 : (bN idx : Fin m → ℤ) = a idx • bO_full (Fin.castLE hko idx) := by
        simpa [bO_full] using hsnf idx
      rw [h1, smul_smul]
    let c : Fin m → ℤ := fun j => if hj : j.val < k then d ⟨j.val, hj⟩ * a ⟨j.val, hj⟩ else 0
    have hUc : U *ᵥ c = x := by
      rw [hU_mulVec, hx_sum]
      symm
      have hfilt : ∑ j : Fin m, c j • bO_full j =
          ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.val < k), c j • bO_full j := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro j _ hj
        have hnot : ¬ j.val < k := fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
        simp [c, hnot]
      rw [hfilt]
      refine Finset.sum_nbij (fun idx : Fin k => Fin.castLE hko idx)
        (fun idx _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, idx.isLt⟩)
        (fun a₁ _ a₂ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun j hj => ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun idx _ => by simp [c, idx.isLt])
    have hinv_eq : U⁻¹ *ᵥ x = c := by
      rw [← hUc, Matrix.mulVec_mulVec, hU_inv_mul, Matrix.one_mulVec]
    intro j hj
    rw [hinv_eq]
    simp [c, not_lt.mpr hj]
  · intro hzero
    rw [← hx_eq, hU_mulVec]
    apply Submodule.sum_mem
    intro j _
    by_cases hj : j.val < k
    · exact Submodule.smul_mem K _ (by simpa [U] using hcol_inK j hj)
    · rw [hzero j (not_lt.mp hj), zero_smul]
      exact Submodule.zero_mem K


/-! ### Section 2: Support-Restricted Gale Duality and Low-Kernel Bound (`k ≤ 2`) -/

/-- Gale-duality block-determinant identity for `B`:
    `|C_B.det| * |(A.submatrix I id).det| = |minor B combB|`. -/
private lemma gale_pair_B {r s m r' k : ℕ}
    (hr'_le : r' ≤ r) (hk_eq : k = m - r') (hr'_le_m : r' ≤ m)
    (B : Matrix (Fin r) (Fin s) ℤ) (emb : Fin m → Fin s) (e_out : Fin (r - r') → Fin s)
    (U : Matrix (Fin m) (Fin m) ℤ) (hU_det : |U.det| = 1)
    (hU_colK : ∀ (j : Fin m), j.val < k → ∀ i : Fin r, ∑ a : Fin m, B i (emb a) * U a j = 0)
    (I : Fin k → Fin m) (fS : Fin r' → Fin m)
    (hI_inj : Function.Injective I) (hfS_inj : Function.Injective fS)
    (hdisj : Disjoint (Finset.univ.image I) (Finset.univ.image fS)) :
    let BS : Matrix (Fin r) (Fin m) ℤ := B.submatrix id emb
    let A : Matrix (Fin m) (Fin k) ℤ := Matrix.of fun a j => U a ⟨j.val, by omega⟩
    let W : Matrix (Fin m) (Fin r') ℤ := Matrix.of fun a j => U a ⟨k + j.val, by omega⟩
    let C_B : Matrix (Fin r) (Fin r) ℤ := Matrix.of fun i j =>
      if h : j.val < r' then (BS * W) i ⟨j.val, h⟩ else B i (e_out ⟨j.val - r', by omega⟩)
    let combB : Fin r → Fin s := fun l =>
      if h : l.val < r' then emb (fS ⟨l.val, h⟩) else e_out ⟨l.val - r', by omega⟩
    |C_B.det| * |(A.submatrix I id).det| = |minor B combB| := by
  classical
  intro BS A W C_B combB
  have hIF_inj : Function.Injective (Sum.elim I fS) := by
    intro x y hxy
    cases x with
    | inl a₁ =>
      cases y with
      | inl a₂ => exact congrArg Sum.inl (hI_inj hxy)
      | inr b₂ =>
        exfalso
        change I a₁ = fS b₂ at hxy
        have h1 : I a₁ ∈ Finset.univ.image I := Finset.mem_image_of_mem _ (Finset.mem_univ _)
        have h2 : I a₁ ∈ Finset.univ.image fS := by
          rw [hxy]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
        exact Finset.disjoint_left.mp hdisj h1 h2
    | inr b₁ =>
      cases y with
      | inl a₂ =>
        exfalso
        change fS b₁ = I a₂ at hxy
        have h1 : I a₂ ∈ Finset.univ.image I := Finset.mem_image_of_mem _ (Finset.mem_univ _)
        have h2 : I a₂ ∈ Finset.univ.image fS := by
          rw [← hxy]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
        exact Finset.disjoint_left.mp hdisj h1 h2
      | inr b₂ => exact congrArg Sum.inr (hfS_inj hxy)
  have hcard_eq : Fintype.card (Fin k ⊕ Fin r') = Fintype.card (Fin m) := by simp; omega
  let e_IF : Fin k ⊕ Fin r' ≃ Fin m :=
    Equiv.ofBijective (Sum.elim I fS)
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hIF_inj, hcard_eq⟩)
  let e_mid : Fin r ⊕ Fin k ≃ Fin m ⊕ Fin (r - r') :=
    { toFun := fun x => match x with
        | Sum.inl l => if h : l.val < r' then Sum.inl ⟨k + l.val, by omega⟩ else Sum.inr ⟨l.val - r', by omega⟩
        | Sum.inr a => Sum.inl ⟨a.val, by omega⟩
      invFun := fun y => match y with
        | Sum.inl j => if h : j.val < k then Sum.inr ⟨j.val, h⟩ else Sum.inl ⟨j.val - k, by omega⟩
        | Sum.inr b => Sum.inl ⟨r' + b.val, by omega⟩
      left_inv := fun x => by
        cases x with
        | inl l =>
          by_cases h : l.val < r'
          · simp only [dif_pos h]
            have hnot : ¬ k + l.val < k := by omega
            simp only [dif_neg hnot]
            exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
          · simp only [dif_neg h]
            exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
        | inr a => simp [a.isLt]
      right_inv := fun y => by
        cases y with
        | inl j =>
          by_cases h : j.val < k
          · simp [h]
          · simp only [dif_neg h]
            have hlt : j.val - k < r' := by omega
            simp only [dif_pos hlt]
            exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
        | inr b =>
          have hnot : ¬ r' + b.val < r' := by omega
          simp only [dif_neg hnot]
          exact congrArg Sum.inr (Fin.ext (by dsimp; omega)) }
  let L : Matrix (Fin r ⊕ Fin k) (Fin m ⊕ Fin (r - r')) ℤ :=
    Matrix.fromBlocks BS (B.submatrix id e_out)
      (Matrix.of fun a j => if I a = j then 1 else 0) 0
  let R_raw : Matrix (Fin m ⊕ Fin (r - r')) (Fin m ⊕ Fin (r - r')) ℤ := Matrix.fromBlocks U 0 0 1
  let R : Matrix (Fin m ⊕ Fin (r - r')) (Fin r ⊕ Fin k) ℤ := R_raw.submatrix id e_mid
  have hLR : L * R = Matrix.fromBlocks C_B 0 (Matrix.of fun a l =>
      if h : l.val < r' then W (I a) ⟨l.val, h⟩ else 0) (A.submatrix I id) := by
    ext row col
    cases row with
    | inl i =>
      cases col with
      | inl l =>
        simp only [Matrix.mul_apply, Fintype.sum_sum_type, L, R, R_raw, Matrix.fromBlocks_apply₁₁,
          Matrix.fromBlocks_apply₁₂, Matrix.submatrix_apply, id]
        by_cases hl : l.val < r'
        · simp only [e_mid, Equiv.coe_fn_mk, dif_pos hl, Matrix.fromBlocks_apply₁₁,
            Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, mul_zero, Finset.sum_const_zero, add_zero,
            C_B, Matrix.of_apply, Matrix.mul_apply, W]
        · simp only [e_mid, Equiv.coe_fn_mk, dif_neg hl, Matrix.fromBlocks_apply₁₂,
            Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero, Finset.sum_const_zero, zero_add,
            C_B, Matrix.of_apply, Matrix.one_apply, mul_ite, mul_one]
          simp
      | inr b =>
        simp only [Matrix.mul_apply, Fintype.sum_sum_type, L, R, R_raw, e_mid, Equiv.coe_fn_mk,
          Matrix.submatrix_apply, id, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
        exact hU_colK ⟨b.val, by omega⟩ b.isLt i
    | inr a =>
      cases col with
      | inl l =>
        simp only [Matrix.mul_apply, Fintype.sum_sum_type, L, R, R_raw, Matrix.submatrix_apply, id,
          Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul,
          Finset.sum_const_zero, add_zero, Matrix.of_apply]
        by_cases hl : l.val < r'
        · simp only [e_mid, Equiv.coe_fn_mk, dif_pos hl, Matrix.fromBlocks_apply₁₁,
            ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, W,
            Matrix.of_apply]
        · simp only [e_mid, Equiv.coe_fn_mk, dif_neg hl, Matrix.fromBlocks_apply₁₂,
            Matrix.zero_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
            ↓reduceIte]
      | inr b =>
        simp only [Matrix.mul_apply, Fintype.sum_sum_type, L, R, R_raw, e_mid, Equiv.coe_fn_mk,
          Matrix.submatrix_apply, id, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
          Matrix.fromBlocks_apply₁₁, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
          Matrix.of_apply, A]
        simp
  have hdet1 : |(L * R).det| = |C_B.det| * |(A.submatrix I id).det| := by
    rw [hLR, Matrix.det_fromBlocks_zero₁₂, abs_mul]
  let L_sq : Matrix (Fin r ⊕ Fin k) (Fin r ⊕ Fin k) ℤ := L.submatrix id e_mid
  let R_sq : Matrix (Fin r ⊕ Fin k) (Fin r ⊕ Fin k) ℤ := R_raw.submatrix e_mid e_mid
  have hmul_sq : L * R = L_sq * R_sq := by
    ext x y
    simp only [Matrix.mul_apply, L_sq, R_sq, R, Matrix.submatrix_apply, id]
    exact (Equiv.sum_comp e_mid (fun z => L x z * R_raw z (e_mid y))).symm
  have hdet_Rsq : |R_sq.det| = 1 := by
    rw [show R_sq.det = R_raw.det from Matrix.det_submatrix_equiv_self e_mid R_raw,
      Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]
    exact hU_det
  let e_IF_full : Fin r ⊕ Fin k ≃ Fin m ⊕ Fin (r - r') :=
    { toFun := fun x => match x with
        | Sum.inl l => if h : l.val < r' then Sum.inl (fS ⟨l.val, h⟩) else Sum.inr ⟨l.val - r', by omega⟩
        | Sum.inr a => Sum.inl (I a)
      invFun := fun y => match y with
        | Sum.inl j => match e_IF.symm j with
          | Sum.inl a => Sum.inr a
          | Sum.inr b => Sum.inl ⟨b.val, by omega⟩
        | Sum.inr b => Sum.inl ⟨r' + b.val, by omega⟩
      left_inv := fun x => by
        cases x with
        | inl l =>
          by_cases h : l.val < r'
          · simp only [dif_pos h]
            have he : e_IF.symm (fS ⟨l.val, h⟩) = Sum.inr ⟨l.val, h⟩ := by
              apply e_IF.injective; simp [e_IF]
            rw [he]
          · simp only [dif_neg h]
            exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
        | inr a =>
          have he : e_IF.symm (I a) = Sum.inl a := by apply e_IF.injective; simp [e_IF]
          simp [he]
      right_inv := fun y => by
        cases y with
        | inl j =>
          cases he : e_IF.symm j with
          | inl a =>
            have hj : I a = j := by have := e_IF.apply_symm_apply j; rw [he] at this; simpa [e_IF] using this
            simp only [he, hj]
          | inr b =>
            have hj : fS b = j := by have := e_IF.apply_symm_apply j; rw [he] at this; simpa [e_IF] using this
            simp only [he, dif_pos b.isLt, Fin.eta, hj]
        | inr b =>
          have hnot : ¬ r' + b.val < r' := by omega
          simp only [dif_neg hnot]
          exact congrArg Sum.inr (Fin.ext (by dsimp; omega)) }
  let σ_col : Equiv.Perm (Fin r ⊕ Fin k) := e_IF_full.trans e_mid.symm
  have hL_perm : L_sq.submatrix id σ_col =
      Matrix.fromBlocks (B.submatrix id combB) (B.submatrix id (emb ∘ I)) 0 1 := by
    ext row col
    have he_eq : e_mid (σ_col col) = e_IF_full col := e_mid.apply_symm_apply (e_IF_full col)
    simp only [L_sq, Matrix.submatrix_apply, id, he_eq]
    cases row with
    | inl i =>
      cases col with
      | inl l =>
        by_cases hl : l.val < r'
        · simp only [L, e_IF_full, Equiv.coe_fn_mk, dif_pos hl, Matrix.fromBlocks_apply₁₁,
            combB, BS, Matrix.submatrix_apply, id]
        · simp only [L, e_IF_full, Equiv.coe_fn_mk, dif_neg hl, Matrix.fromBlocks_apply₁₁,
            Matrix.fromBlocks_apply₁₂, combB, Matrix.submatrix_apply, id]
      | inr a =>
        simp only [L, e_IF_full, Equiv.coe_fn_mk, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          BS, Matrix.submatrix_apply, id, Function.comp_apply]
    | inr a =>
      cases col with
      | inl l =>
        by_cases hl : l.val < r'
        · simp only [L, e_IF_full, Equiv.coe_fn_mk, dif_pos hl, Matrix.fromBlocks_apply₂₁,
            Matrix.of_apply, Matrix.zero_apply, ite_eq_right_iff]
          intro heq
          exfalso
          have h1 : I a ∈ Finset.univ.image I := Finset.mem_image_of_mem _ (Finset.mem_univ _)
          have h2 : I a ∈ Finset.univ.image fS := by
            rw [heq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
          exact Finset.disjoint_left.mp hdisj h1 h2
        · simp only [L, e_IF_full, Equiv.coe_fn_mk, dif_neg hl, Matrix.fromBlocks_apply₂₂,
            Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      | inr b =>
        simp only [L, e_IF_full, Equiv.coe_fn_mk, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
          Matrix.of_apply, hI_inj.eq_iff, Matrix.one_apply]
  have hdet_Lsq : |L_sq.det| = |minor B combB| := by
    have h1 : |(L_sq.submatrix id σ_col).det| = |L_sq.det| := by
      rw [Matrix.det_permute', abs_mul]
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ_col) with h | h <;> simp [h]
    rw [← h1, hL_perm, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
    rfl
  rw [← hdet1, hmul_sq, Matrix.det_mul, abs_mul, hdet_Lsq, hdet_Rsq, mul_one]

/-- Gale-duality block-determinant identity for `M = [c; B]`:
    `|C_B.det| * |[γ; A_J].det| = |minor (augment c B) combM|`. -/
private lemma gale_pair_M {r s m r' k' : ℕ}
    (hr'_le : r' ≤ r) (hk_eq : k' + 1 = m - r') (hr'_le_m : r' ≤ m)
    (B : Matrix (Fin r) (Fin s) ℤ) (c : Fin s → ℤ)
    (emb : Fin m → Fin s) (e_out : Fin (r - r') → Fin s)
    (U : Matrix (Fin m) (Fin m) ℤ) (hU_det : |U.det| = 1)
    (hU_colK : ∀ (j : Fin m), j.val < k' + 1 → ∀ i : Fin r, ∑ a : Fin m, B i (emb a) * U a j = 0)
    (J : Fin k' → Fin m) (fS : Fin (r' + 1) → Fin m)
    (hJ_inj : Function.Injective J) (hfS_inj : Function.Injective fS)
    (hdisj : Disjoint (Finset.univ.image J) (Finset.univ.image fS)) :
    let BS : Matrix (Fin r) (Fin m) ℤ := B.submatrix id emb
    let A : Matrix (Fin m) (Fin (k' + 1)) ℤ := Matrix.of fun a j => U a ⟨j.val, by omega⟩
    let W : Matrix (Fin m) (Fin r') ℤ := Matrix.of fun a j => U a ⟨(k' + 1) + j.val, by omega⟩
    let C_B : Matrix (Fin r) (Fin r) ℤ := Matrix.of fun i j =>
      if h : j.val < r' then (BS * W) i ⟨j.val, h⟩ else B i (e_out ⟨j.val - r', by omega⟩)
    let γ : Fin (k' + 1) → ℤ := fun j => ∑ a : Fin m, c (emb a) * A a j
    let G : Matrix (Fin (k' + 1)) (Fin (k' + 1)) ℤ := Matrix.of (Fin.cons γ (fun b => A (J b)))
    let combM : Fin (r + 1) → Fin s := fun l =>
      if h : l.val < r' + 1 then emb (fS ⟨l.val, h⟩) else e_out ⟨l.val - (r' + 1), by omega⟩
    |C_B.det| * |G.det| = |minor (augment c B) combM| := by
  classical
  intro BS A W C_B γ G combM
  let M : Matrix (Fin (r + 1)) (Fin s) ℤ := augment c B
  have hJF_inj : Function.Injective (Sum.elim J fS) := by
    intro x y hxy
    cases x with
    | inl a₁ =>
      cases y with
      | inl a₂ => exact congrArg Sum.inl (hJ_inj hxy)
      | inr b₂ =>
        exfalso
        change J a₁ = fS b₂ at hxy
        have h1 : J a₁ ∈ Finset.univ.image J := Finset.mem_image_of_mem _ (Finset.mem_univ _)
        have h2 : J a₁ ∈ Finset.univ.image fS := by
          rw [hxy]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
        exact Finset.disjoint_left.mp hdisj h1 h2
    | inr b₁ =>
      cases y with
      | inl a₂ =>
        exfalso
        change fS b₁ = J a₂ at hxy
        have h1 : J a₂ ∈ Finset.univ.image J := Finset.mem_image_of_mem _ (Finset.mem_univ _)
        have h2 : J a₂ ∈ Finset.univ.image fS := by
          rw [← hxy]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
        exact Finset.disjoint_left.mp hdisj h1 h2
      | inr b₂ => exact congrArg Sum.inr (hfS_inj hxy)
  have hcard_eq : Fintype.card (Fin k' ⊕ Fin (r' + 1)) = Fintype.card (Fin m) := by simp; omega
  let e_JF : Fin k' ⊕ Fin (r' + 1) ≃ Fin m :=
    Equiv.ofBijective (Sum.elim J fS)
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hJF_inj, hcard_eq⟩)
  let e_mid : Fin r ⊕ Fin (k' + 1) ≃ Fin m ⊕ Fin (r - r') :=
    { toFun := fun x => match x with
        | Sum.inl l => if h : l.val < r' then Sum.inl ⟨(k' + 1) + l.val, by omega⟩ else Sum.inr ⟨l.val - r', by omega⟩
        | Sum.inr a => Sum.inl ⟨a.val, by omega⟩
      invFun := fun y => match y with
        | Sum.inl j => if h : j.val < k' + 1 then Sum.inr ⟨j.val, h⟩ else Sum.inl ⟨j.val - (k' + 1), by omega⟩
        | Sum.inr b => Sum.inl ⟨r' + b.val, by omega⟩
      left_inv := fun x => by
        cases x with
        | inl l =>
          by_cases h : l.val < r'
          · simp only [dif_pos h]
            have hnot : ¬ (k' + 1) + l.val < k' + 1 := by omega
            simp only [dif_neg hnot]
            exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
          · simp only [dif_neg h]
            exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
        | inr a => simp [a.isLt]
      right_inv := fun y => by
        cases y with
        | inl j =>
          by_cases h : j.val < k' + 1
          · simp [h]
          · simp only [dif_neg h]
            have hlt : j.val - (k' + 1) < r' := by omega
            simp only [dif_pos hlt]
            exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
        | inr b =>
          have hnot : ¬ r' + b.val < r' := by omega
          simp only [dif_neg hnot]
          exact congrArg Sum.inr (Fin.ext (by dsimp; omega)) }
  let L_bl : Matrix (Fin (k' + 1)) (Fin m) ℤ :=
    Matrix.of (Fin.cons (fun j => c (emb j)) (fun b j => if J b = j then 1 else 0))
  let L_br : Matrix (Fin (k' + 1)) (Fin (r - r')) ℤ :=
    Matrix.of (Fin.cons (fun b => c (e_out b)) (fun _ _ => 0))
  let L : Matrix (Fin r ⊕ Fin (k' + 1)) (Fin m ⊕ Fin (r - r')) ℤ :=
    Matrix.fromBlocks BS (B.submatrix id e_out) L_bl L_br
  let R_raw : Matrix (Fin m ⊕ Fin (r - r')) (Fin m ⊕ Fin (r - r')) ℤ := Matrix.fromBlocks U 0 0 1
  let R : Matrix (Fin m ⊕ Fin (r - r')) (Fin r ⊕ Fin (k' + 1)) ℤ := R_raw.submatrix id e_mid
  let LR_bl : Matrix (Fin (k' + 1)) (Fin r) ℤ := Matrix.of fun a l => (L * R) (Sum.inr a) (Sum.inl l)
  have hLR : L * R = Matrix.fromBlocks C_B 0 LR_bl G := by
    ext row col
    cases row with
    | inl i =>
      cases col with
      | inl l =>
        simp only [Matrix.mul_apply, Fintype.sum_sum_type, L, R, R_raw, Matrix.fromBlocks_apply₁₁,
          Matrix.fromBlocks_apply₁₂, Matrix.submatrix_apply, id]
        by_cases hl : l.val < r'
        · simp only [e_mid, Equiv.coe_fn_mk, dif_pos hl, Matrix.fromBlocks_apply₁₁,
            Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, mul_zero, Finset.sum_const_zero, add_zero,
            C_B, Matrix.of_apply, Matrix.mul_apply, W]
        · simp only [e_mid, Equiv.coe_fn_mk, dif_neg hl, Matrix.fromBlocks_apply₁₂,
            Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero, Finset.sum_const_zero, zero_add,
            C_B, Matrix.of_apply, Matrix.one_apply, mul_ite, mul_one]
          simp
      | inr b =>
        simp only [Matrix.mul_apply, Fintype.sum_sum_type, L, R, R_raw, e_mid, Equiv.coe_fn_mk,
          Matrix.submatrix_apply, id, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
        exact hU_colK ⟨b.val, by omega⟩ b.isLt i
    | inr a =>
      cases col with
      | inl l => simp [LR_bl]
      | inr b =>
        simp only [Matrix.mul_apply, Fintype.sum_sum_type, L, R, R_raw, e_mid, Equiv.coe_fn_mk,
          Matrix.submatrix_apply, id, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
          Matrix.fromBlocks_apply₁₁, Matrix.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
        refine Fin.cases ?_ (fun a' => ?_) a
        · simp [L_bl, G, γ, A]
        · simp [L_bl, G, A]
  have hdet1 : |(L * R).det| = |C_B.det| * |G.det| := by
    rw [hLR, Matrix.det_fromBlocks_zero₁₂, abs_mul]
  let L_sq : Matrix (Fin r ⊕ Fin (k' + 1)) (Fin r ⊕ Fin (k' + 1)) ℤ := L.submatrix id e_mid
  let R_sq : Matrix (Fin r ⊕ Fin (k' + 1)) (Fin r ⊕ Fin (k' + 1)) ℤ := R_raw.submatrix e_mid e_mid
  have hmul_sq : L * R = L_sq * R_sq := by
    ext x y
    simp only [Matrix.mul_apply, L_sq, R_sq, R, Matrix.submatrix_apply, id]
    exact (Equiv.sum_comp e_mid (fun z => L x z * R_raw z (e_mid y))).symm
  have hdet_Rsq : |R_sq.det| = 1 := by
    rw [show R_sq.det = R_raw.det from Matrix.det_submatrix_equiv_self e_mid R_raw,
      Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]
    exact hU_det
  let e_row : Fin (r + 1) ⊕ Fin k' ≃ Fin r ⊕ Fin (k' + 1) :=
    { toFun := fun x => match x with
        | Sum.inl i => Fin.cases (Sum.inr 0) (fun i' => Sum.inl i') i
        | Sum.inr b => Sum.inr b.succ
      invFun := fun y => match y with
        | Sum.inl i' => Sum.inl i'.succ
        | Sum.inr a => Fin.cases (Sum.inl 0) (fun b => Sum.inr b) a
      left_inv := fun x => by
        cases x with
        | inl i => refine Fin.cases ?_ (fun i' => ?_) i <;> simp
        | inr b => simp
      right_inv := fun y => by
        cases y with
        | inl i' => simp
        | inr a => refine Fin.cases ?_ (fun b => ?_) a <;> simp }
  let e_col_M : Fin (r + 1) ⊕ Fin k' ≃ Fin m ⊕ Fin (r - r') :=
    { toFun := fun x => match x with
        | Sum.inl l => if h : l.val < r' + 1 then Sum.inl (fS ⟨l.val, h⟩) else Sum.inr ⟨l.val - (r' + 1), by omega⟩
        | Sum.inr b => Sum.inl (J b)
      invFun := fun y => match y with
        | Sum.inl j => match e_JF.symm j with
          | Sum.inl b => Sum.inr b
          | Sum.inr a => Sum.inl ⟨a.val, by omega⟩
        | Sum.inr b => Sum.inl ⟨(r' + 1) + b.val, by omega⟩
      left_inv := fun x => by
        cases x with
        | inl l =>
          by_cases h : l.val < r' + 1
          · simp only [dif_pos h]
            have he : e_JF.symm (fS ⟨l.val, h⟩) = Sum.inr ⟨l.val, h⟩ := by
              apply e_JF.injective; simp [e_JF]
            rw [he]
          · simp only [dif_neg h]
            exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
        | inr b =>
          have he : e_JF.symm (J b) = Sum.inl b := by apply e_JF.injective; simp [e_JF]
          simp [he]
      right_inv := fun y => by
        cases y with
        | inl j =>
          cases he : e_JF.symm j with
          | inl b =>
            have hj : J b = j := by have := e_JF.apply_symm_apply j; rw [he] at this; simpa [e_JF] using this
            simp only [he, hj]
          | inr a =>
            have hj : fS a = j := by have := e_JF.apply_symm_apply j; rw [he] at this; simpa [e_JF] using this
            simp only [he, dif_pos a.isLt, Fin.eta, hj]
        | inr b =>
          have hnot : ¬ (r' + 1) + b.val < r' + 1 := by omega
          simp only [dif_neg hnot]
          exact congrArg Sum.inr (Fin.ext (by dsimp; omega)) }
  let σ_col : Equiv.Perm (Fin (r + 1) ⊕ Fin k') := (e_col_M.trans e_mid.symm).trans e_row.symm
  have hL_perm : (L_sq.submatrix e_row e_row).submatrix id σ_col =
      Matrix.fromBlocks (M.submatrix id combM) (M.submatrix id (emb ∘ J)) 0 1 := by
    ext row col
    have he_eq : e_mid (e_row (σ_col col)) = e_col_M col := by
      simp [σ_col]
    simp only [L_sq, Matrix.submatrix_apply, id, he_eq]
    cases row with
    | inl i =>
      refine Fin.cases ?_ (fun i' => ?_) i
      · cases col with
        | inl l =>
          by_cases hl : l.val < r' + 1
          · simp only [e_row, e_col_M, Equiv.coe_fn_mk, Fin.cases_zero, dif_pos hl, L, L_bl,
              Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₁₁, Matrix.of_apply, Fin.cons_zero,
              M, augment, combM, Matrix.submatrix_apply, id]
          · simp only [e_row, e_col_M, Equiv.coe_fn_mk, Fin.cases_zero, dif_neg hl, L, L_br,
              Matrix.fromBlocks_apply₂₂, Matrix.fromBlocks_apply₁₁, Matrix.of_apply, Fin.cons_zero,
              M, augment, combM, Matrix.submatrix_apply, id]
        | inr b =>
          simp only [e_row, e_col_M, Equiv.coe_fn_mk, Fin.cases_zero, L, L_bl,
            Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₁₂, Matrix.of_apply, Fin.cons_zero,
            M, augment, Matrix.submatrix_apply, id, Function.comp_apply]
      · cases col with
        | inl l =>
          by_cases hl : l.val < r' + 1
          · simp only [e_row, e_col_M, Equiv.coe_fn_mk, Fin.cases_succ, dif_pos hl, L, BS,
              Matrix.fromBlocks_apply₁₁, M, augment, combM, Matrix.submatrix_apply, id,
              Matrix.of_apply, Fin.cons_succ]
          · simp only [e_row, e_col_M, Equiv.coe_fn_mk, Fin.cases_succ, dif_neg hl, L,
              Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₁₁, M, augment, combM,
              Matrix.submatrix_apply, id, Matrix.of_apply, Fin.cons_succ]
        | inr b =>
          simp only [e_row, e_col_M, Equiv.coe_fn_mk, Fin.cases_succ, L, BS,
            Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, M, augment,
            Matrix.submatrix_apply, id, Matrix.of_apply, Fin.cons_succ, Function.comp_apply]
    | inr a =>
      cases col with
      | inl l =>
        by_cases hl : l.val < r' + 1
        · simp only [e_row, e_col_M, Equiv.coe_fn_mk, dif_pos hl, L, L_bl,
            Matrix.fromBlocks_apply₂₁, Matrix.of_apply, Fin.cons_succ, Matrix.zero_apply,
            ite_eq_right_iff]
          intro heq
          exfalso
          have h1 : J a ∈ Finset.univ.image J := Finset.mem_image_of_mem _ (Finset.mem_univ _)
          have h2 : J a ∈ Finset.univ.image fS := by
            rw [heq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
          exact Finset.disjoint_left.mp hdisj h1 h2
        · simp only [e_row, e_col_M, Equiv.coe_fn_mk, dif_neg hl, L, L_br,
            Matrix.fromBlocks_apply₂₂, Matrix.fromBlocks_apply₂₁, Matrix.of_apply, Fin.cons_succ,
            Matrix.zero_apply]
      | inr b =>
        simp only [e_row, e_col_M, Equiv.coe_fn_mk, L, L_bl, Matrix.fromBlocks_apply₂₁,
          Matrix.fromBlocks_apply₂₂, Matrix.of_apply, Fin.cons_succ, hJ_inj.eq_iff, Matrix.one_apply]
  have hdet_Lsq : |L_sq.det| = |minor M combM| := by
    have h0 : (L_sq.submatrix e_row e_row).det = L_sq.det := Matrix.det_submatrix_equiv_self e_row L_sq
    have h1 : |((L_sq.submatrix e_row e_row).submatrix id σ_col).det| = |(L_sq.submatrix e_row e_row).det| := by
      rw [Matrix.det_permute', abs_mul]
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ_col) with h | h <;> simp [h]
    rw [← h0, ← h1, hL_perm, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
    rfl
  rw [← hdet1, hmul_sq, Matrix.det_mul, abs_mul, hdet_Lsq, hdet_Rsq, mul_one]

/-- Support-restricted Gale-duality package for any atom `a` of `B`. -/
private structure AtomGale {r s : ℕ} (B : Matrix (Fin r) (Fin s) ℤ) (c a : Fin s → ℤ) where
  S : Finset (Fin s)
  m : ℕ
  r' : ℕ
  k : ℕ
  hm_pos : 0 < m
  hr'_le : r' ≤ r
  hr'_le_m : r' ≤ m
  hk_eq : k = m - r'
  hk_pos : 1 ≤ k
  hk_le_sr : k ≤ s - r
  emb : Fin m → Fin s
  hemb_mem : ∀ j, emb j ∈ S
  hemb_inj : Function.Injective emb
  hemb_surj : ∀ j ∈ S, ∃ l : Fin m, emb l = j
  haS_pos : ∀ j, 0 < a (emb j)
  ha_zero_out : ∀ j, j ∉ S → a j = 0
  e_out : Fin (r - r') → Fin s
  U : Matrix (Fin m) (Fin m) ℤ
  hU_det : |U.det| = 1
  hU_colK : ∀ (j : Fin m), j.val < k → ∀ i : Fin r, ∑ x : Fin m, B i (emb x) * U x j = 0
  hU_memK : ∀ (x : Fin m → ℤ), (∀ i : Fin r, ∑ l : Fin m, B i (emb l) * x l = 0) ↔
    ∀ j : Fin m, k ≤ j.val → (U⁻¹ *ᵥ x) j = 0
  C_B_det : ℤ
  hCB_ne : C_B_det ≠ 0
  t_a : Fin k → ℤ
  hta_ne : t_a ≠ 0
  ha_eq : ∀ j : Fin m, a (emb j) = ∑ l : Fin k, U j ⟨l.val, by omega⟩ * t_a l
  hgale_B : ∀ I : Fin k → Fin m,
    (Matrix.of fun (x : Fin k) (l : Fin k) => U (I x) ⟨l.val, by omega⟩).det = 0 ∨
    ∃ e : Fin r → Fin s,
      |C_B_det| * |(Matrix.of fun (x : Fin k) (l : Fin k) => U (I x) ⟨l.val, by omega⟩).det| = |minor B e|
  hgale_M : ∀ (k' : ℕ) (hk' : k = k' + 1) (J : Fin k' → Fin m), Function.Injective J →
    ∃ E : Fin (r + 1) → Fin s,
      |C_B_det| * |(Matrix.of (Fin.cons (fun l : Fin (k' + 1) => ∑ x : Fin m, c (emb x) * U x ⟨l.val, by omega⟩)
        (fun b (l : Fin (k' + 1)) => U (J b) ⟨l.val, by omega⟩))).det| = |minor (augment c B) E|
  hker_rangeA : ∀ x : Fin m → ℝ, (∀ i : Fin r, ∑ l : Fin m, (B i (emb l) : ℝ) * x l = 0) →
    ∃ t : Fin k → ℝ, ∀ j : Fin m, x j = ∑ l : Fin k, (U j ⟨l.val, by omega⟩ : ℝ) * t l

private noncomputable def extZ {r s : ℕ} {B : Matrix (Fin r) (Fin s) ℤ} {c a : Fin s → ℤ}
    (ag : AtomGale B c a) (w : Fin ag.m → ℤ) : Fin s → ℤ := fun j =>
  if hj : j ∈ ag.S then w (ag.hemb_surj j hj).choose else 0

private lemma extZ_emb {r s : ℕ} {B : Matrix (Fin r) (Fin s) ℤ} {c a : Fin s → ℤ}
    (ag : AtomGale B c a) (w : Fin ag.m → ℤ) (l : Fin ag.m) :
    extZ ag w (ag.emb l) = w l := by
  have hm := ag.hemb_mem l
  have hch : (ag.hemb_surj (ag.emb l) hm).choose = l :=
    ag.hemb_inj (ag.hemb_surj (ag.emb l) hm).choose_spec
  simp only [extZ, dif_pos hm, hch]

private lemma extZ_sum {r s : ℕ} {B : Matrix (Fin r) (Fin s) ℤ} {c a : Fin s → ℤ}
    (ag : AtomGale B c a) (row : Fin s → ℤ) (w : Fin ag.m → ℤ) :
    ∑ j : Fin s, row j * extZ ag w j = ∑ l : Fin ag.m, row (ag.emb l) * w l := by
  classical
  have h1 : ∑ j : Fin s, row j * extZ ag w j = ∑ j ∈ ag.S, row j * extZ ag w j := by
    symm; apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj; simp only [extZ, dif_neg hj, mul_zero]
  rw [h1]; symm
  refine Finset.sum_nbij ag.emb (fun l _ => ag.hemb_mem l) (fun x _ y _ h => ag.hemb_inj h)
    (fun j hj => ⟨(ag.hemb_surj j hj).choose, Finset.mem_coe.mpr (Finset.mem_univ _),
      (ag.hemb_surj j hj).choose_spec⟩)
    (fun l _ => by rw [extZ_emb])

private noncomputable def extR {r s : ℕ} {B : Matrix (Fin r) (Fin s) ℤ} {c a : Fin s → ℤ}
    (ag : AtomGale B c a) (w : Fin ag.m → ℝ) : Fin s → ℝ := fun j =>
  if hj : j ∈ ag.S then w (ag.hemb_surj j hj).choose else 0

private lemma extR_emb {r s : ℕ} {B : Matrix (Fin r) (Fin s) ℤ} {c a : Fin s → ℤ}
    (ag : AtomGale B c a) (w : Fin ag.m → ℝ) (l : Fin ag.m) :
    extR ag w (ag.emb l) = w l := by
  have hm := ag.hemb_mem l
  have hch : (ag.hemb_surj (ag.emb l) hm).choose = l :=
    ag.hemb_inj (ag.hemb_surj (ag.emb l) hm).choose_spec
  simp only [extR, dif_pos hm, hch]

private lemma extR_sum {r s : ℕ} {B : Matrix (Fin r) (Fin s) ℤ} {c a : Fin s → ℤ}
    (ag : AtomGale B c a) (row : Fin s → ℝ) (w : Fin ag.m → ℝ) :
    ∑ j : Fin s, row j * extR ag w j = ∑ l : Fin ag.m, row (ag.emb l) * w l := by
  classical
  have h1 : ∑ j : Fin s, row j * extR ag w j = ∑ j ∈ ag.S, row j * extR ag w j := by
    symm; apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj; simp only [extR, dif_neg hj, mul_zero]
  rw [h1]; symm
  refine Finset.sum_nbij ag.emb (fun l _ => ag.hemb_mem l) (fun x _ y _ h => ag.hemb_inj h)
    (fun j hj => ⟨(ag.hemb_surj j hj).choose, Finset.mem_coe.mpr (Finset.mem_univ _),
      (ag.hemb_surj j hj).choose_spec⟩)
    (fun l _ => by rw [extR_emb])

private lemma build_atom_gale {r s : ℕ} (B : Matrix (Fin r) (Fin s) ℤ) (c a : Fin s → ℤ)
    (hr : ∃ e, minor B e ≠ 0)
    (ha_ker : ∀ i, ∑ j, B i j * a j = 0) (ha_nn : ∀ j, 0 ≤ a j) (ha_nz : a ≠ 0) :
    Nonempty (AtomGale B c a) := by
  classical
  let S : Finset (Fin s) := Finset.univ.filter fun j => 0 < a j
  have hS_ne : S.Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
    apply ha_nz; funext j
    have hnot : ¬ 0 < a j := fun hp => by
      have : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hp⟩
      rw [h] at this; exact Finset.notMem_empty j this
    have := ha_nn j; change a j = 0; omega
  have ha_zero_out : ∀ j, j ∉ S → a j = 0 := fun j hj => by
    have hnot : ¬ 0 < a j := fun hp => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hp⟩)
    have := ha_nn j; omega
  let m : ℕ := S.card
  have hm_pos : 0 < m := Finset.card_pos.mpr hS_ne
  let ι : Fin m ≃ S := S.equivFin.symm
  let emb : Fin m → Fin s := fun j => (ι j).1
  have hemb_mem : ∀ j, emb j ∈ S := fun j => (ι j).2
  have hemb_inj : Function.Injective emb := fun x y h => ι.injective (Subtype.ext h)
  have haS_pos : ∀ j, 0 < a (emb j) := fun j => (Finset.mem_filter.mp (hemb_mem j)).2
  let BS : Matrix (Fin r) (Fin m) ℤ := B.submatrix id emb
  -- Pick basis `e_init` maximizing `|(image e) ∩ S|`
  let goodB : Finset (Fin r → Fin s) := Finset.univ.filter fun e => minor B e ≠ 0
  have hgoodB_ne : goodB.Nonempty := by
    obtain ⟨e, he⟩ := hr; exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩⟩
  obtain ⟨e_init, he_init_mem, hmax_inter⟩ :=
    Finset.exists_max_image goodB (fun e => (Finset.univ.image e ∩ S).card) hgoodB_ne
  have he_init : minor B e_init ≠ 0 := (Finset.mem_filter.mp he_init_mem).2
  let r' : ℕ := (Finset.univ.image e_init ∩ S).card
  let E_out : Finset (Fin s) := Finset.univ.image e_init \ S
  have hr'_le : r' ≤ r :=
    (Finset.card_le_card Finset.inter_subset_left).trans (by rw [Finset.card_image_of_injective _ (minor_inj he_init)]; simp)
  have hE_out_card : E_out.card = r - r' := by
    have hcard_e : (Finset.univ.image e_init).card = r := by
      rw [Finset.card_image_of_injective _ (minor_inj he_init)]; simp
    have hunion := Finset.card_sdiff_add_card_inter (Finset.univ.image e_init) S
    dsimp only [E_out, r']; omega
  have hB_dep : ∀ f : Fin r → Fin s, r' < (Finset.univ.image f ∩ S).card → minor B f = 0 := by
    intro f hlt; by_contra hnz
    have := hmax_inter f (Finset.mem_filter.mpr ⟨Finset.mem_univ f, hnz⟩)
    omega
  let ι_out : Fin (r - r') ≃ E_out := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hE_out_card])).symm
  let e_out : Fin (r - r') → Fin s := fun j => (ι_out j).1
  have he_out_mem : ∀ j, e_out j ∈ E_out := fun j => (ι_out j).2
  have he_out_notS : ∀ j, e_out j ∉ S := fun j => (Finset.mem_sdiff.mp (he_out_mem j)).2
  have he_out_inj : Function.Injective e_out := fun x y h => ι_out.injective (Subtype.ext h)
  -- `fS_star : Fin r' → Fin m` enumerating `image e_init ∩ S`
  let eS_set : Finset (Fin s) := Finset.univ.image e_init ∩ S
  let ι_eS : Fin r' ≃ eS_set := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe])).symm
  let fS_star : Fin r' → Fin m := fun j => ι.symm ⟨(ι_eS j).1, (Finset.mem_inter.mp (ι_eS j).2).2⟩
  have hfS_star_inj : Function.Injective fS_star := fun x y h =>
    ι_eS.injective (Subtype.ext (congrArg (fun z : S => z.1) (ι.symm.injective h)))
  have hr'_le_m : r' ≤ m := by
    have := Fintype.card_le_of_injective fS_star hfS_star_inj; simpa using this
  let combB : (Fin r' → Fin m) → Fin r → Fin s := fun fS l =>
    if h : l.val < r' then emb (fS ⟨l.val, h⟩) else e_out ⟨l.val - r', by omega⟩
  have hfS_star_nz : minor B (combB fS_star) ≠ 0 := by
    have hinj_c : Function.Injective (combB fS_star) := by
      intro x y hxy; dsimp only [combB] at hxy; split_ifs at hxy with h1 h2 h2
      · have hval := hfS_star_inj (hemb_inj hxy)
        exact Fin.ext (congrArg (fun z : Fin r' => z.val) hval)
      · exfalso; exact he_out_notS _ (hxy ▸ hemb_mem _)
      · exfalso; exact he_out_notS _ (hxy.symm ▸ hemb_mem _)
      · have hval := he_out_inj hxy
        exact Fin.ext (by have := congrArg (fun z : Fin (r - r') => z.val) hval; dsimp at this; omega)
    have himg : Finset.univ.image (combB fS_star) = Finset.univ.image e_init := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx; obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hx
        dsimp only [combB]; split_ifs with hl
        · have hval : emb (fS_star ⟨l.val, hl⟩) = (ι_eS ⟨l.val, hl⟩).1 :=
            congrArg Subtype.val (ι.apply_symm_apply _)
          rw [hval]; exact (Finset.mem_inter.mp (ι_eS ⟨l.val, hl⟩).2).1
        · exact (Finset.mem_sdiff.mp (he_out_mem _)).1
      · rw [Finset.card_image_of_injective _ hinj_c, Finset.card_image_of_injective _ (minor_inj he_init)]
    have hex_σ : ∀ l : Fin r, ∃ l' : Fin r, combB fS_star l' = e_init l := fun l => by
      have hm : e_init l ∈ Finset.univ.image (combB fS_star) := by
        rw [himg]; exact Finset.mem_image_of_mem _ (Finset.mem_univ l)
      obtain ⟨l', _, hl'⟩ := Finset.mem_image.mp hm; exact ⟨l', hl'⟩
    choose σf hσf using hex_σ
    have hσ_inj : Function.Injective σf := fun x y h => minor_inj he_init (by rw [← hσf x, ← hσf y, h])
    let σ : Equiv.Perm (Fin r) := Equiv.ofBijective σf (Finite.injective_iff_bijective.mp hσ_inj)
    have hcomp : e_init = combB fS_star ∘ σ := funext fun l => (hσf l).symm
    intro h0; apply he_init; rw [hcomp]; unfold minor
    have hsub : B.submatrix id (combB fS_star ∘ σ) = (B.submatrix id (combB fS_star)).submatrix id σ := rfl
    rw [hsub, Matrix.det_permute']; change _ * minor B (combB fS_star) = 0; rw [h0, mul_zero]
  -- PID splitting of `K = ker_ℤ(BS)`
  let K : Submodule ℤ (Fin m → ℤ) :=
    { carrier := {x | ∀ i : Fin r, ∑ j : Fin m, BS i j * x j = 0}
      add_mem' := fun hx hy i => by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hx i, hy i, add_zero]
      zero_mem' := fun i => by simp
      smul_mem' := fun c' x hx i => by
        simp only [Pi.smul_apply, smul_eq_mul]
        calc ∑ j, BS i j * (c' * x j) = c' * ∑ j, BS i j * x j := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
          _ = 0 := by rw [hx i, mul_zero] }
  have hK_sat : ∀ (n : ℤ) (x : Fin m → ℤ), n ≠ 0 → n • x ∈ K → x ∈ K := by
    intro n x hn hx i
    have h1 : n * ∑ j, BS i j * x j = 0 := by
      rw [Finset.mul_sum]; have := hx i; simpa only [Pi.smul_apply, smul_eq_mul, mul_left_comm] using this
    exact (mul_eq_zero.mp h1).resolve_left hn
  obtain ⟨k, hk_le_m, U, hU_det, hU_colK, hU_memK⟩ := pid_saturated_split K hK_sat
  have hU_unit : IsUnit U.det := Int.isUnit_iff.mpr (abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hU_det)
  have hU_mul_inv : U * U⁻¹ = 1 := Matrix.mul_nonsing_inv U hU_unit
  have hU_inv_mul : U⁻¹ * U = 1 := Matrix.nonsing_inv_mul U hU_unit
  have hUR_mul : (U.map (Int.castRingHom ℝ)) * (U⁻¹.map (Int.castRingHom ℝ)) = 1 := by
    change (Int.castRingHom ℝ).mapMatrix U * (Int.castRingHom ℝ).mapMatrix U⁻¹ = 1
    rw [← map_mul, hU_mul_inv, map_one]
  have hUR_inv : (U⁻¹.map (Int.castRingHom ℝ)) * (U.map (Int.castRingHom ℝ)) = 1 := by
    change (Int.castRingHom ℝ).mapMatrix U⁻¹ * (Int.castRingHom ℝ).mapMatrix U = 1
    rw [← map_mul, hU_inv_mul, map_one]
  -- Show `k = m - r'` (same rank proof as `case2_bimodular_M`)
  have hk_le : k ≤ m - r' := by
    let Out : Finset (Fin m) := Finset.univ \ Finset.univ.image fS_star
    have hOut_card : Out.card = m - r' := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_image_of_injective _ hfS_star_inj]; simp
    let φ : (Fin k → ℝ) →ₗ[ℝ] (Out → ℝ) :=
      { toFun := fun t j => ∑ l : Fin k, (U j.1 ⟨l.val, by omega⟩ : ℝ) * t l
        map_add' := fun x y => by ext j; simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun c' x => by
          ext j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro l _; ring }
    have hφ_inj : Function.Injective φ := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro t ht; rw [LinearMap.mem_ker] at ht
      let x : Fin m → ℝ := fun j => ∑ l : Fin k, (U j ⟨l.val, by omega⟩ : ℝ) * t l
      have hx_ker : ∀ i : Fin r, ∑ j : Fin m, (BS i j : ℝ) * x j = 0 := by
        intro i; simp_rw [x, Finset.mul_sum]; rw [Finset.sum_comm]
        apply Finset.sum_eq_zero; intro l _
        have hcol : ∑ j : Fin m, (BS i j : ℝ) * (U j ⟨l.val, by omega⟩ : ℝ) = 0 := by
          exact_mod_cast hU_colK ⟨l.val, by omega⟩ l.isLt i
        calc ∑ j : Fin m, (BS i j : ℝ) * ((U j ⟨l.val, by omega⟩ : ℝ) * t l)
            = (∑ j : Fin m, (BS i j : ℝ) * (U j ⟨l.val, by omega⟩ : ℝ)) * t l := by
              rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro j _; ring
          _ = 0 := by rw [hcol, zero_mul]
      have hx_out0 : ∀ j ∈ Out, x j = 0 := fun j hj => congrFun ht ⟨j, hj⟩
      let y : Fin r → ℝ := fun l => if h : l.val < r' then x (fS_star ⟨l.val, h⟩) else 0
      have hy_ker : ((B.submatrix id (combB fS_star)).map (Int.castRingHom ℝ)) *ᵥ y = 0 := by
        funext i
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.submatrix_apply, id,
          Int.coe_castRingHom, Pi.zero_apply]
        have hsum_y : ∑ l : Fin r, (B i (combB fS_star l) : ℝ) * y l =
            ∑ b : Fin r', (BS i (fS_star b) : ℝ) * x (fS_star b) := by
          have hfilt : ∑ l : Fin r, (B i (combB fS_star l) : ℝ) * y l =
              ∑ l ∈ Finset.univ.filter (fun l : Fin r => l.val < r'), (B i (combB fS_star l) : ℝ) * y l := by
            symm; apply Finset.sum_subset (Finset.filter_subset _ _)
            intro l _ hl
            have hnot : ¬ l.val < r' := fun h => hl (Finset.mem_filter.mpr ⟨Finset.mem_univ l, h⟩)
            simp only [y, dif_neg hnot, mul_zero]
          rw [hfilt]; symm
          refine Finset.sum_nbij (fun b : Fin r' => (⟨b.val, by omega⟩ : Fin r))
            (fun b _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.isLt⟩)
            (fun b₁ _ b₂ _ h => Fin.ext (congrArg (fun z : Fin r => z.val) h))
            (fun l hl => ⟨⟨l.val, (Finset.mem_filter.mp (Finset.mem_coe.mp hl)).2⟩,
              Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩)
            (fun b _ => by simp only [combB, y, dif_pos b.isLt, BS, Matrix.submatrix_apply, id])
        rw [hsum_y]
        have himg_sum : ∑ b : Fin r', (BS i (fS_star b) : ℝ) * x (fS_star b) =
            ∑ j : Fin m, (BS i j : ℝ) * x j := by
          rw [← Finset.sum_image (f := fun j => (BS i j : ℝ) * x j) (fun a₁ _ a₂ _ h => hfS_star_inj h)]
          apply Finset.sum_subset (Finset.subset_univ _)
          intro j _ hj; rw [hx_out0 j (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩), mul_zero]
        rw [himg_sum, hx_ker i]
      have hy0 : y = 0 := by
        have hdetR : ((B.submatrix id (combB fS_star)).map (Int.castRingHom ℝ)).det ≠ 0 := by
          have : ((B.submatrix id (combB fS_star)).map (Int.castRingHom ℝ)).det =
              (minor B (combB fS_star) : ℝ) := by
            simpa [minor] using (RingHom.map_det (Int.castRingHom ℝ) (B.submatrix id (combB fS_star))).symm
          rw [this]; exact_mod_cast hfS_star_nz
        by_contra hne; exact hdetR (Matrix.exists_mulVec_eq_zero_iff.mp ⟨y, hne, hy_ker⟩)
      have hx0 : x = 0 := by
        funext j
        by_cases hj : j ∈ Finset.univ.image fS_star
        · obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hj
          have h1 : y ⟨b.val, by omega⟩ = 0 := congrFun hy0 ⟨b.val, by omega⟩
          simp only [y, dif_pos b.isLt] at h1; exact h1
        · exact hx_out0 j (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩)
      let t_pad : Fin m → ℝ := fun j => if hj : j.val < k then t ⟨j.val, hj⟩ else 0
      have hUt : (U.map (Int.castRingHom ℝ)) *ᵥ t_pad = 0 := by
        funext j
        change ((U.map (Int.castRingHom ℝ)) *ᵥ t_pad) j = 0
        have hxj : x j = 0 := congrFun hx0 j
        rw [← hxj]
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Int.coe_castRingHom, x]
        have hfilt : ∑ l : Fin m, (U j l : ℝ) * t_pad l =
            ∑ l ∈ Finset.univ.filter (fun l : Fin m => l.val < k), (U j l : ℝ) * t_pad l := by
          symm; apply Finset.sum_subset (Finset.filter_subset _ _)
          intro l _ hl; have hnot : ¬ l.val < k := fun h => hl (Finset.mem_filter.mpr ⟨Finset.mem_univ l, h⟩)
          simp only [t_pad, dif_neg hnot, mul_zero]
        rw [hfilt]; symm
        refine Finset.sum_nbij (fun l : Fin k => (⟨l.val, by omega⟩ : Fin m))
          (fun l _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.isLt⟩)
          (fun l₁ _ l₂ _ h => Fin.ext (congrArg (fun z : Fin m => z.val) h))
          (fun l hl => ⟨⟨l.val, (Finset.mem_filter.mp (Finset.mem_coe.mp hl)).2⟩,
            Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩)
          (fun l _ => by simp only [t_pad, dif_pos l.isLt])
      have ht_pad0 : t_pad = 0 := by
        have := congrArg ((U⁻¹.map (Int.castRingHom ℝ)) *ᵥ ·) hUt
        rw [Matrix.mulVec_mulVec, hUR_inv, Matrix.one_mulVec, Matrix.mulVec_zero] at this
        exact this
      funext l
      have h1 : t_pad ⟨l.val, by omega⟩ = 0 := congrFun ht_pad0 ⟨l.val, by omega⟩
      simpa [t_pad, l.isLt] using h1
    have hle_rank := LinearMap.finrank_le_finrank_of_injective hφ_inj
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Fintype.card_fin, hOut_card] at hle_rank
    exact hle_rank
  have hk_ge : m - r' ≤ k := by
    let Out : Finset (Fin m) := Finset.univ \ Finset.univ.image fS_star
    have hOut_card : Out.card = m - r' := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_image_of_injective _ hfS_star_inj]; simp
    let Bf : Matrix (Fin r) (Fin r) ℤ := B.submatrix id (combB fS_star)
    let w_vec (j₀ : Fin m) : Fin m → ℤ := fun b =>
      if b = j₀ then Bf.det
      else if hb : b ∈ Finset.univ.image fS_star then
        -(∑ i : Fin r, Bf.adjugate ⟨(Finset.mem_image.mp hb).choose.val, by omega⟩ i * BS i j₀)
      else 0
    have hw_inK : ∀ j₀ ∈ Out, w_vec j₀ ∈ K := by
      intro j₀ hj₀
      let col_j : Fin r → ℤ := fun i => BS i j₀
      let y_full : Fin r → ℤ := -(Bf.adjugate *ᵥ col_j)
      have hy_out0 : ∀ l : Fin r, r' ≤ l.val → y_full l = 0 := by
        intro l hl
        dsimp [y_full]; rw [neg_eq_zero]
        have hcr : (Bf.adjugate *ᵥ col_j) l = (Bf.updateCol l col_j).det := by
          rw [← Matrix.cramer_eq_adjugate_mulVec, Matrix.cramer_apply]
        rw [hcr]
        have hupd : Bf.updateCol l col_j = B.submatrix id (Function.update (combB fS_star) l (emb j₀)) := by
          ext i j; by_cases hjl : j = l <;> simp [Bf, col_j, BS, hjl]
        rw [hupd]
        apply hB_dep
        have hss : insert (emb j₀) (Finset.univ.image (emb ∘ fS_star)) ⊆
            Finset.univ.image (Function.update (combB fS_star) l (emb j₀)) ∩ S := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨l, Finset.mem_univ _, by simp⟩, hemb_mem j₀⟩
          · obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hx'
            have hne_l : (⟨b.val, by omega⟩ : Fin r) ≠ l := fun h => by
              have := congrArg (fun z : Fin r => z.val) h; dsimp at this; omega
            refine Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨⟨b.val, by omega⟩, Finset.mem_univ _, ?_⟩, hemb_mem _⟩
            simp only [Function.update_of_ne hne_l, combB, dif_pos b.isLt, Fin.eta, Function.comp_apply]
        have hj₀_not : emb j₀ ∉ Finset.univ.image (emb ∘ fS_star) := by
          intro hmem; obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hmem
          exact (Finset.mem_sdiff.mp hj₀).2 (Finset.mem_image.mpr ⟨b, Finset.mem_univ _, hemb_inj hb⟩)
        have hcard_img : (Finset.univ.image (emb ∘ fS_star)).card = r' := by
          rw [Finset.card_image_of_injective _ (hemb_inj.comp hfS_star_inj), Finset.card_fin]
        have hlt : r' < (insert (emb j₀) (Finset.univ.image (emb ∘ fS_star))).card := by
          rw [Finset.card_insert_of_notMem hj₀_not, hcard_img]; omega
        exact lt_of_lt_of_le hlt (Finset.card_le_card hss)
      intro i
      have hBf_mul : ∑ l : Fin r, Bf i l * y_full l = - Bf.det * col_j i := by
        have hmul := congrFun (congrArg (· *ᵥ col_j) (Matrix.mul_adjugate Bf)) i
        rw [← Matrix.mulVec_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul] at hmul
        have hneg : (Bf *ᵥ y_full) i = -(Bf *ᵥ (Bf.adjugate *ᵥ col_j)) i := by simp [y_full, Matrix.mulVec_neg]
        rw [hmul] at hneg
        simpa [Matrix.mulVec, dotProduct] using hneg
      have hsum_w : ∑ b : Fin m, BS i b * w_vec j₀ b =
          BS i j₀ * Bf.det + ∑ l : Fin r, Bf i l * y_full l := by
        have hj₀_not_img : j₀ ∉ Finset.univ.image fS_star := (Finset.mem_sdiff.mp hj₀).2
        have hsupp : ∑ b : Fin m, BS i b * w_vec j₀ b =
            ∑ b ∈ insert j₀ (Finset.univ.image fS_star), BS i b * w_vec j₀ b := by
          symm; apply Finset.sum_subset (Finset.subset_univ _)
          intro b _ hb
          have hne_a : b ≠ j₀ := fun h => hb (h ▸ Finset.mem_insert_self _ _)
          have hnot_img : b ∉ Finset.univ.image fS_star := fun h => hb (Finset.mem_insert_of_mem h)
          simp only [w_vec, if_neg hne_a, dif_neg hnot_img, mul_zero]
        rw [hsupp, Finset.sum_insert hj₀_not_img]
        have hwa : w_vec j₀ j₀ = Bf.det := by simp [w_vec]
        rw [hwa]; congr 1
        rw [Finset.sum_image (f := fun b => BS i b * w_vec j₀ b) (fun b₁ _ b₂ _ h => hfS_star_inj h)]
        have hfilt : ∑ l : Fin r, Bf i l * y_full l =
            ∑ l ∈ Finset.univ.filter (fun l : Fin r => l.val < r'), Bf i l * y_full l := by
          symm; apply Finset.sum_subset (Finset.filter_subset _ _)
          intro l _ hl
          have hge : r' ≤ l.val := not_lt.mp fun h => hl (Finset.mem_filter.mpr ⟨Finset.mem_univ l, h⟩)
          rw [hy_out0 l hge, mul_zero]
        rw [hfilt]
        refine Finset.sum_nbij (fun idx : Fin r' => (⟨idx.val, by omega⟩ : Fin r))
          (fun idx _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, idx.isLt⟩)
          (fun a₁ _ a₂ _ h => Fin.ext (congrArg (fun z : Fin r => z.val) h))
          (fun l hl => ⟨⟨l.val, (Finset.mem_filter.mp (Finset.mem_coe.mp hl)).2⟩,
            Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩) ?_
        intro idx _
        have hne_a : fS_star idx ≠ j₀ := fun h => hj₀_not_img (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ idx))
        have hmem_img : fS_star idx ∈ Finset.univ.image fS_star := Finset.mem_image_of_mem _ (Finset.mem_univ idx)
        have hch : (Finset.mem_image.mp hmem_img).choose = idx :=
          hfS_star_inj (Finset.mem_image.mp hmem_img).choose_spec.2
        simp only [w_vec, if_neg hne_a, dif_pos hmem_img, hch]
        have hBf_eq : Bf i ⟨idx.val, by omega⟩ = BS i (fS_star idx) := by
          simp only [Bf, BS, Matrix.submatrix_apply, id, combB, dif_pos idx.isLt]
        rw [hBf_eq]; rfl
      rw [hsum_w, hBf_mul]; dsimp [col_j]; ring
    let ψ : (Out → ℝ) →ₗ[ℝ] (Fin k → ℝ) :=
      { toFun := fun c' j => ∑ x : Out, c' x * ((U⁻¹ *ᵥ w_vec x.1) ⟨j.val, by omega⟩ : ℝ)
        map_add' := fun x y => by ext j; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun r' x => by
          ext j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro a _; ring }
    have hψ_inj : Function.Injective ψ := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro c' hc'; rw [LinearMap.mem_ker] at hc'
      have hcomb_inv : ∀ j : Fin m, ∑ x : Out, c' x * ((U⁻¹ *ᵥ w_vec x.1) j : ℝ) = 0 := by
        intro j
        by_cases hj : j.val < k
        · exact congrFun hc' ⟨j.val, hj⟩
        · apply Finset.sum_eq_zero; intro x _
          rw [(hU_memK (w_vec x.1)).mp (hw_inK x.1 x.2) j (not_lt.mp hj), Int.cast_zero, mul_zero]
      have hcomb_w : ∀ b : Fin m, ∑ x : Out, c' x * (w_vec x.1 b : ℝ) = 0 := by
        intro b
        have h1 : ∀ x : Out, (w_vec x.1 b : ℝ) = ∑ j : Fin m, (U b j : ℝ) * ((U⁻¹ *ᵥ w_vec x.1) j : ℝ) := by
          intro x
          have heqZ : w_vec x.1 b = (U *ᵥ (U⁻¹ *ᵥ w_vec x.1)) b := by
            rw [Matrix.mulVec_mulVec, hU_mul_inv, Matrix.one_mulVec]
          rw [heqZ]; simp [Matrix.mulVec, dotProduct]
        simp_rw [h1, Finset.mul_sum]; rw [Finset.sum_comm]
        apply Finset.sum_eq_zero; intro j _
        calc ∑ x : Out, c' x * ((U b j : ℝ) * ((U⁻¹ *ᵥ w_vec x.1) j : ℝ))
            = (U b j : ℝ) * ∑ x : Out, c' x * ((U⁻¹ *ᵥ w_vec x.1) j : ℝ) := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro x _; ring
          _ = 0 := by rw [hcomb_inv j, mul_zero]
      funext x
      have h0 := hcomb_w x.1
      rw [Finset.sum_eq_single x] at h0
      · have hwa : w_vec x.1 x.1 = Bf.det := by simp [w_vec]
        rw [hwa] at h0
        have hne : (Bf.det : ℝ) ≠ 0 := by exact_mod_cast hfS_star_nz
        exact (mul_eq_zero.mp h0).resolve_right hne
      · intro x' _ hne
        have hne_val : x.1 ≠ x'.1 := fun h => hne (Subtype.ext h.symm)
        have hx_not_img : x.1 ∉ Finset.univ.image fS_star := (Finset.mem_sdiff.mp x.2).2
        simp only [w_vec, if_neg hne_val, dif_neg hx_not_img, Int.cast_zero, mul_zero]
      · intro h; exact (h (Finset.mem_univ x)).elim
    have hle_rank := LinearMap.finrank_le_finrank_of_injective hψ_inj
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Fintype.card_fin, hOut_card] at hle_rank
    exact hle_rank
  have hk_eq : k = m - r' := le_antisymm hk_le hk_ge
  -- `a_S ∈ K` and `a_S ≠ 0`, so `1 ≤ k` and `t_a = (U⁻¹ *ᵥ a_S)_{<k}`
  let aS : Fin m → ℤ := fun j => a (emb j)
  have haS_inK : aS ∈ K := by
    intro i
    have h1 : ∑ j : Fin s, B i j * a j = ∑ j ∈ S, B i j * a j := by
      symm; apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ hj; rw [ha_zero_out j hj, mul_zero]
    have h2 : ∑ j ∈ S, B i j * a j = ∑ l : Fin m, BS i l * aS l := by
      symm
      refine Finset.sum_nbij emb (fun l _ => hemb_mem l) (fun x _ y _ h => hemb_inj h)
        (fun j hj => ⟨ι.symm ⟨j, hj⟩, Finset.mem_coe.mpr (Finset.mem_univ _),
          congrArg Subtype.val (ι.apply_symm_apply ⟨j, hj⟩)⟩)
        (fun l _ => rfl)
    rw [← h2, ← h1]; exact ha_ker i
  have hUa : ∀ j : Fin m, k ≤ j.val → (U⁻¹ *ᵥ aS) j = 0 := (hU_memK aS).mp haS_inK
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have hk_z : k = 0 := by omega
    have h0 : U⁻¹ *ᵥ aS = 0 := funext fun j => hUa j (by omega)
    have ha0 : aS = 0 := by
      have := congrArg (U *ᵥ ·) h0
      rw [Matrix.mulVec_mulVec, hU_mul_inv, Matrix.one_mulVec, Matrix.mulVec_zero] at this
      exact this
    have hpos := haS_pos ⟨0, hm_pos⟩
    have hz : aS ⟨0, hm_pos⟩ = 0 := congrFun ha0 ⟨0, hm_pos⟩
    dsimp [aS] at hz; omega
  let t_a : Fin k → ℤ := fun l => (U⁻¹ *ᵥ aS) ⟨l.val, by omega⟩
  have ha_eq : ∀ j : Fin m, a (emb j) = ∑ l : Fin k, U j ⟨l.val, by omega⟩ * t_a l := by
    intro j
    have h1 : aS j = (U *ᵥ (U⁻¹ *ᵥ aS)) j := by rw [Matrix.mulVec_mulVec, hU_mul_inv, Matrix.one_mulVec]
    change aS j = _
    rw [h1]
    change ∑ l : Fin m, U j l * (U⁻¹ *ᵥ aS) l = _
    have hfilt : ∑ l : Fin m, U j l * (U⁻¹ *ᵥ aS) l =
        ∑ l ∈ Finset.univ.filter (fun l : Fin m => l.val < k), U j l * (U⁻¹ *ᵥ aS) l := by
      symm; apply Finset.sum_subset (Finset.filter_subset _ _)
      intro l _ hl
      have hge : k ≤ l.val := not_lt.mp fun h => hl (Finset.mem_filter.mpr ⟨Finset.mem_univ l, h⟩)
      rw [hUa l hge, mul_zero]
    rw [hfilt]; symm
    refine Finset.sum_nbij (fun l : Fin k => (⟨l.val, by omega⟩ : Fin m))
      (fun l _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.isLt⟩)
      (fun l₁ _ l₂ _ h => Fin.ext (congrArg (fun z : Fin m => z.val) h))
      (fun l hl => ⟨⟨l.val, (Finset.mem_filter.mp (Finset.mem_coe.mp hl)).2⟩,
        Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩)
      (fun l _ => rfl)
  have hta_ne : t_a ≠ 0 := by
    intro h0
    have h1 := ha_eq ⟨0, hm_pos⟩
    simp [h0] at h1
    have := haS_pos ⟨0, hm_pos⟩; omega
  let A : Matrix (Fin m) (Fin k) ℤ := Matrix.of fun x l => U x ⟨l.val, by omega⟩
  let W : Matrix (Fin m) (Fin r') ℤ := Matrix.of fun x l => U x ⟨k + l.val, by omega⟩
  let C_B : Matrix (Fin r) (Fin r) ℤ := Matrix.of fun i j =>
    if h : j.val < r' then (BS * W) i ⟨j.val, h⟩ else B i (e_out ⟨j.val - r', by omega⟩)
  have hCB_ne : C_B.det ≠ 0 := by
    let Comp : Finset (Fin m) := Finset.univ \ Finset.univ.image fS_star
    have hComp_card : Comp.card = k := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_image_of_injective _ hfS_star_inj]; simp; omega
    let eqC : Fin k ≃ Comp := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hComp_card])).symm
    let I0 : Fin k → Fin m := fun x => (eqC x).1
    have hI0_inj : Function.Injective I0 := fun x y h => eqC.injective (Subtype.ext h)
    have hdisj : Disjoint (Finset.univ.image I0) (Finset.univ.image fS_star) := by
      rw [Finset.disjoint_left]; intro x hxI hxfS
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hxI
      exact (Finset.mem_sdiff.mp (eqC j).2).2 hxfS
    have hg := gale_pair_B hr'_le hk_eq hr'_le_m B emb e_out U hU_det hU_colK I0 fS_star hI0_inj hfS_star_inj hdisj
    dsimp only at hg
    intro h0; rw [h0, abs_zero, zero_mul] at hg
    exact hfS_star_nz (abs_eq_zero.mp hg.symm)
  have hker_rangeA : ∀ x : Fin m → ℝ, (∀ i : Fin r, ∑ l : Fin m, (B i (emb l) : ℝ) * x l = 0) →
      ∃ t : Fin k → ℝ, ∀ j : Fin m, x j = ∑ l : Fin k, (U j ⟨l.val, by omega⟩ : ℝ) * t l := by
    intro x hx
    let y : Fin m → ℝ := (U⁻¹.map (Int.castRingHom ℝ)) *ᵥ x
    have hx_eq : ∀ j : Fin m, x j = ∑ l : Fin m, (U j l : ℝ) * y l := fun j => by
      have h1 : x j = ((U.map (Int.castRingHom ℝ)) *ᵥ y) j := by
        rw [show y = (U⁻¹.map (Int.castRingHom ℝ)) *ᵥ x from rfl,
          Matrix.mulVec_mulVec, hUR_mul, Matrix.one_mulVec]
      simpa [Matrix.mulVec, dotProduct] using h1
    let CR : Matrix (Fin r) (Fin r) ℝ := C_B.map (Int.castRingHom ℝ)
    let y_tail : Fin r → ℝ := fun l => if h : l.val < r' then y ⟨k + l.val, by omega⟩ else 0
    have hCy : CR *ᵥ y_tail = 0 := by
      funext i
      simp only [CR, Matrix.mulVec, dotProduct, Matrix.map_apply, Int.coe_castRingHom, Pi.zero_apply]
      have h1 : ∑ l : Fin r, (C_B i l : ℝ) * y_tail l =
          ∑ b : Fin r', ((BS * W) i b : ℝ) * y ⟨k + b.val, by omega⟩ := by
        have hfilt : ∑ l : Fin r, (C_B i l : ℝ) * y_tail l =
            ∑ l ∈ Finset.univ.filter (fun l : Fin r => l.val < r'), (C_B i l : ℝ) * y_tail l := by
          symm; apply Finset.sum_subset (Finset.filter_subset _ _)
          intro l _ hl
          have hnot : ¬ l.val < r' := fun h => hl (Finset.mem_filter.mpr ⟨Finset.mem_univ l, h⟩)
          simp only [y_tail, dif_neg hnot, mul_zero]
        rw [hfilt]; symm
        refine Finset.sum_nbij (fun b : Fin r' => (⟨b.val, by omega⟩ : Fin r))
          (fun b _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.isLt⟩)
          (fun b₁ _ b₂ _ h => Fin.ext (congrArg (fun z : Fin r => z.val) h))
          (fun l hl => ⟨⟨l.val, (Finset.mem_filter.mp (Finset.mem_coe.mp hl)).2⟩,
            Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩)
          (fun b _ => by simp only [C_B, y_tail, Matrix.of_apply, dif_pos b.isLt])
      rw [h1]
      have h2 : ∑ j : Fin m, (BS i j : ℝ) * x j =
          ∑ l : Fin m, (∑ j : Fin m, (BS i j : ℝ) * (U j l : ℝ)) * y l := by
        simp_rw [hx_eq, Finset.mul_sum]; rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro l _
        rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro j _; ring
      have h0 : ∑ j : Fin m, (BS i j : ℝ) * x j = 0 := hx i
      rw [h2] at h0; rw [← h0]
      have hfilt2 : ∑ l : Fin m, (∑ j : Fin m, (BS i j : ℝ) * (U j l : ℝ)) * y l =
          ∑ l ∈ Finset.univ.filter (fun l : Fin m => ¬ l.val < k),
            (∑ j : Fin m, (BS i j : ℝ) * (U j l : ℝ)) * y l := by
        symm; apply Finset.sum_subset (Finset.filter_subset _ _)
        intro l _ hl
        have hlt : l.val < k := by by_contra hge; exact hl (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hge⟩)
        have hcol0 : ∑ j : Fin m, (BS i j : ℝ) * (U j l : ℝ) = 0 := by exact_mod_cast hU_colK l hlt i
        rw [hcol0, zero_mul]
      rw [hfilt2]
      refine Finset.sum_nbij (fun b : Fin r' => (⟨k + b.val, by omega⟩ : Fin m))
        (fun b _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
        (fun b₁ _ b₂ _ h => Fin.ext (by have := congrArg (fun z : Fin m => z.val) h; dsimp at this; omega))
        (fun l hl => ⟨⟨l.val - k, by have := (Finset.mem_filter.mp (Finset.mem_coe.mp hl)).2; omega⟩,
          Finset.mem_coe.mpr (Finset.mem_univ _),
          Fin.ext (by have := (Finset.mem_filter.mp (Finset.mem_coe.mp hl)).2; dsimp; omega)⟩)
        (fun b _ => by simp [Matrix.mul_apply, W])
    have hyt0 : y_tail = 0 := by
      have hdetR : CR.det ≠ 0 := by
        have : CR.det = (C_B.det : ℝ) := by simpa [CR] using (RingHom.map_det (Int.castRingHom ℝ) C_B).symm
        rw [this]; exact_mod_cast hCB_ne
      by_contra hne; exact hdetR (Matrix.exists_mulVec_eq_zero_iff.mp ⟨y_tail, hne, hCy⟩)
    refine ⟨fun l => y ⟨l.val, by omega⟩, fun j => ?_⟩
    rw [hx_eq j]
    have hfilt : ∑ l : Fin m, (U j l : ℝ) * y l =
        ∑ l ∈ Finset.univ.filter (fun l : Fin m => l.val < k), (U j l : ℝ) * y l := by
      symm; apply Finset.sum_subset (Finset.filter_subset _ _)
      intro l _ hl
      have hge : k ≤ l.val := not_lt.mp fun h => hl (Finset.mem_filter.mpr ⟨Finset.mem_univ l, h⟩)
      have hlt : l.val - k < r' := by omega
      have hy0 : y_tail ⟨l.val - k, by omega⟩ = 0 := congrFun hyt0 ⟨l.val - k, by omega⟩
      have hidx : (⟨k + (l.val - k), by omega⟩ : Fin m) = l := Fin.ext (by dsimp; omega)
      simp only [y_tail, dif_pos hlt, hidx] at hy0
      rw [hy0, mul_zero]
    rw [hfilt]; symm
    refine Finset.sum_nbij (fun l : Fin k => (⟨l.val, by omega⟩ : Fin m))
      (fun l _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.isLt⟩)
      (fun l₁ _ l₂ _ h => Fin.ext (congrArg (fun z : Fin m => z.val) h))
      (fun l hl => ⟨⟨l.val, (Finset.mem_filter.mp (Finset.mem_coe.mp hl)).2⟩,
        Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩)
      (fun l _ => rfl)
  have hk_le_sr : k ≤ s - r := by
    have hE_out_sub : E_out ⊆ Finset.univ \ S :=
      Finset.sdiff_subset_sdiff (Finset.subset_univ _) Finset.Subset.rfl
    have hcard_le : E_out.card ≤ (Finset.univ \ S).card := Finset.card_le_card hE_out_sub
    have hcomp_S : (Finset.univ \ S).card = s - m := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S)]; simp [m]
    have hm_le_s : m ≤ s := by simpa [m] using Finset.card_le_univ S
    omega
  refine ⟨⟨S, m, r', k, hm_pos, hr'_le, hr'_le_m, hk_eq, hk_pos, hk_le_sr, emb, hemb_mem, hemb_inj,
    fun j hj => ⟨ι.symm ⟨j, hj⟩, congrArg Subtype.val (ι.apply_symm_apply ⟨j, hj⟩)⟩,
    haS_pos, ha_zero_out, e_out, U, hU_det, hU_colK, hU_memK, C_B.det, hCB_ne, t_a, hta_ne, ha_eq,
    ?_, ?_, hker_rangeA⟩⟩
  · intro I
    by_cases hinj : Function.Injective I
    · right
      let Comp : Finset (Fin m) := Finset.univ \ Finset.univ.image I
      have hComp_card : Comp.card = r' := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_image_of_injective _ hinj]; simp; omega
      let eqC : Fin r' ≃ Comp := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hComp_card])).symm
      let fS : Fin r' → Fin m := fun b => (eqC b).1
      have hfS_inj : Function.Injective fS := fun b₁ b₂ h => eqC.injective (Subtype.ext h)
      have hdisj : Disjoint (Finset.univ.image I) (Finset.univ.image fS) := by
        rw [Finset.disjoint_left]; intro x hxI hxfS
        obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hxfS
        exact (Finset.mem_sdiff.mp (eqC b).2).2 hxI
      exact ⟨combB fS, gale_pair_B hr'_le hk_eq hr'_le_m B emb e_out U hU_det hU_colK I fS hinj hfS_inj hdisj⟩
    · left
      unfold Function.Injective at hinj; push Not at hinj
      obtain ⟨a₁, a₂, heq, hne⟩ := hinj
      exact Matrix.det_zero_of_row_eq hne (funext fun l => by simp [heq])
  · intro k' hk' J hJ_inj
    subst hk'
    let Comp : Finset (Fin m) := Finset.univ \ Finset.univ.image J
    have hComp_card : Comp.card = r' + 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_image_of_injective _ hJ_inj]; simp; omega
    let eqC : Fin (r' + 1) ≃ Comp := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hComp_card])).symm
    let fS : Fin (r' + 1) → Fin m := fun b => (eqC b).1
    have hfS_inj : Function.Injective fS := fun b₁ b₂ h => eqC.injective (Subtype.ext h)
    have hdisj : Disjoint (Finset.univ.image J) (Finset.univ.image fS) := by
      rw [Finset.disjoint_left]; intro x hxJ hxfS
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hxfS
      exact (Finset.mem_sdiff.mp (eqC b).2).2 hxJ
    exact ⟨fun l => if h : l.val < r' + 1 then emb (fS ⟨l.val, h⟩) else e_out ⟨l.val - (r' + 1), by omega⟩,
      gale_pair_M hr'_le hk_eq hr'_le_m B c emb e_out U hU_det hU_colK J fS hJ_inj hfS_inj hdisj⟩

/-- Low-kernel atom bound: if `ag.k ≤ 2`, then `∃ E, c ⬝ᵥ a ≤ |minor [c; B] E|`. -/
private theorem kernel_dim_le_two {r s : ℕ} (B : Matrix (Fin r) (Fin s) ℤ) (c a : Fin s → ℤ)
    (ha_atom : ∀ y : Fin s → ℤ, ((∀ i, ∑ j, B i j * y j = 0) ∧ ∀ j, 0 ≤ y j ∧ y j ≤ a j) → y = 0 ∨ y = a)
    (hca : 0 < c ⬝ᵥ a) (ag : AtomGale B c a) (hk2 : ag.k ≤ 2) :
    ∃ E, c ⬝ᵥ a ≤ |minor (augment c B) E| := by
  classical
  have hk_le_m : ag.k ≤ ag.m := by have := ag.hk_eq; omega
  have hCB_ge1 : 1 ≤ |ag.C_B_det| := by
    have := abs_pos.mpr ag.hCB_ne; omega
  have hU_unit : IsUnit ag.U.det := Int.isUnit_iff.mpr (abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp ag.hU_det)
  have hU_inv_mul : ag.U⁻¹ * ag.U = 1 := Matrix.nonsing_inv_mul ag.U hU_unit
  let A : Matrix (Fin ag.m) (Fin ag.k) ℤ := Matrix.of fun x l => ag.U x ⟨l.val, by omega⟩
  have hA_inj : ∀ t : Fin ag.k → ℤ, (∀ j : Fin ag.m, ∑ l : Fin ag.k, A j l * t l = 0) → t = 0 := by
    intro t ht
    let t_pad : Fin ag.m → ℤ := fun j => if hj : j.val < ag.k then t ⟨j.val, hj⟩ else 0
    have hUt : ag.U *ᵥ t_pad = 0 := by
      funext j; simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
      rw [← ht j]
      have hfilt : ∑ l : Fin ag.m, ag.U j l * t_pad l =
          ∑ l ∈ Finset.univ.filter (fun l : Fin ag.m => l.val < ag.k), ag.U j l * t_pad l := by
        symm; apply Finset.sum_subset (Finset.filter_subset _ _)
        intro l _ hl
        have hnot : ¬ l.val < ag.k := fun h => hl (Finset.mem_filter.mpr ⟨Finset.mem_univ l, h⟩)
        simp only [t_pad, dif_neg hnot, mul_zero]
      rw [hfilt]; symm
      refine Finset.sum_nbij (fun l : Fin ag.k => (⟨l.val, by omega⟩ : Fin ag.m))
        (fun l _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.isLt⟩)
        (fun l₁ _ l₂ _ h => Fin.ext (congrArg (fun z : Fin ag.m => z.val) h))
        (fun l hl => ⟨⟨l.val, (Finset.mem_filter.mp (Finset.mem_coe.mp hl)).2⟩,
          Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩)
        (fun l _ => by simp only [t_pad, A, Matrix.of_apply, dif_pos l.isLt])
    have ht_pad0 : t_pad = 0 := by
      have := congrArg (ag.U⁻¹ *ᵥ ·) hUt
      rw [Matrix.mulVec_mulVec, hU_inv_mul, Matrix.one_mulVec, Matrix.mulVec_zero] at this
      exact this
    funext l
    have h1 : t_pad ⟨l.val, by omega⟩ = 0 := congrFun ht_pad0 ⟨l.val, by omega⟩
    simpa [t_pad, l.isLt] using h1
  have hAt_ker : ∀ t : Fin ag.k → ℤ, ∀ i : Fin r, ∑ j : Fin s, B i j * extZ ag (fun x => ∑ l, A x l * t l) j = 0 := by
    intro t i; rw [extZ_sum ag (fun j => B i j)]
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    apply Finset.sum_eq_zero; intro l _
    calc ∑ x : Fin ag.m, B i (ag.emb x) * (A x l * t l)
        = (∑ x : Fin ag.m, B i (ag.emb x) * ag.U x ⟨l.val, by omega⟩) * t l := by
          rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro x _; simp [A]; ring
      _ = 0 := by rw [ag.hU_colK ⟨l.val, by omega⟩ l.isLt i, zero_mul]
  -- Primitivity of `ag.t_a`: no integer `d ≥ 2` divides all coordinates of `ag.t_a`
  have hta_prim : ∀ d : ℤ, 2 ≤ d → ¬ (∀ l : Fin ag.k, d ∣ ag.t_a l) := by
    intro d hd hdiv
    choose q hq using hdiv
    let y : Fin s → ℤ := extZ ag (fun x => ∑ l : Fin ag.k, A x l * q l)
    have hdy : ∀ j : Fin s, d * y j = a j := by
      intro j
      by_cases hj : j ∈ ag.S
      · obtain ⟨x, rfl⟩ := ag.hemb_surj j hj
        dsimp only [y]; rw [extZ_emb, ag.ha_eq x, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro l _; rw [hq l]; simp [A]; ring
      · simp only [y, extZ, dif_neg hj, mul_zero, ag.ha_zero_out j hj]
    have hy_box : ∀ j : Fin s, 0 ≤ y j ∧ y j ≤ a j := by
      intro j
      have h1 := hdy j
      have ha_nn_j : 0 ≤ a j := by
        by_cases hj : j ∈ ag.S
        · obtain ⟨x, rfl⟩ := ag.hemb_surj j hj; exact (ag.haS_pos x).le
        · rw [ag.ha_zero_out j hj]
      constructor <;> nlinarith
    rcases ha_atom y ⟨hAt_ker q, hy_box⟩ with hy0 | hya
    · have h1 := hdy (ag.emb ⟨0, ag.hm_pos⟩)
      rw [hy0] at h1; simp only [Pi.zero_apply, mul_zero] at h1
      have := ag.haS_pos ⟨0, ag.hm_pos⟩; omega
    · have h1 := hdy (ag.emb ⟨0, ag.hm_pos⟩)
      rw [hya] at h1
      have := ag.haS_pos ⟨0, ag.hm_pos⟩; nlinarith
  have hca_S : c ⬝ᵥ a = ∑ j : Fin ag.m, c (ag.emb j) * a (ag.emb j) := by
    have h1 : a = extZ ag (fun j => a (ag.emb j)) := by
      funext j
      by_cases hj : j ∈ ag.S
      · obtain ⟨l, rfl⟩ := ag.hemb_surj j hj; exact (extZ_emb ag (fun j => a (ag.emb j)) l).symm
      · simp only [extZ, dif_neg hj, ag.ha_zero_out j hj]
    conv_lhs => rw [h1]
    exact extZ_sum ag c (fun j => a (ag.emb j))
  have hk_cases : ag.k = 1 ∨ ag.k = 2 := by have := ag.hk_pos; omega
  rcases hk_cases with hk1 | hk2_eq
  · -- Case `k = 1`: `|t_a 0| = 1`, direct from `hgale_M`
    let idx0 : Fin ag.k := ⟨0, by omega⟩
    have hta0_abs : |ag.t_a idx0| = 1 := by
      have hne : ag.t_a idx0 ≠ 0 := fun h0 => ag.hta_ne (funext fun l => by
        have : l = idx0 := Fin.ext (by omega)
        change ag.t_a l = 0; rw [this, h0])
      by_contra hne1
      have hge2 : 2 ≤ |ag.t_a idx0| := by have := abs_pos.mpr hne; omega
      apply hta_prim |ag.t_a idx0| hge2
      intro l
      have : l = idx0 := Fin.ext (by omega)
      rw [this]
      exact abs_dvd_self _
    obtain ⟨E, hE⟩ := ag.hgale_M 0 hk1 (Fin.elim0 : Fin 0 → Fin ag.m) (fun x => x.elim0)
    refine ⟨E, ?_⟩
    let γ0 : ℤ := ∑ x : Fin ag.m, c (ag.emb x) * ag.U x ⟨0, by omega⟩
    have hG_det : (Matrix.of (Fin.cons (fun l : Fin 1 => ∑ x : Fin ag.m, c (ag.emb x) * ag.U x ⟨l.val, by omega⟩)
        (fun b (l : Fin 1) => ag.U ((Fin.elim0 : Fin 0 → Fin ag.m) b) ⟨l.val, by omega⟩))).det = γ0 := by
      rw [Matrix.det_fin_one]; rfl
    rw [hG_det] at hE
    have hca_eq : c ⬝ᵥ a = γ0 * ag.t_a idx0 := by
      rw [hca_S]
      have hsum1 : ∀ x : Fin ag.m, a (ag.emb x) = ag.U x ⟨0, by omega⟩ * ag.t_a idx0 := fun x => by
        rw [ag.ha_eq x, Finset.sum_eq_single idx0]
        · intro l _ hne; exact (hne (Fin.ext (by omega))).elim
        · intro h; exact (h (Finset.mem_univ _)).elim
      simp_rw [hsum1, γ0, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro x _; ring
    have hγ0_abs : |γ0| = c ⬝ᵥ a := by
      have := congrArg abs hca_eq
      rw [abs_mul, hta0_abs, mul_one, abs_of_pos hca] at this
      exact this.symm
    rw [hγ0_abs] at hE
    nlinarith only [hE, hCB_ge1, hca]
  · -- Case `k = 2`: Bézout `SL_2(ℤ)` basis change + 5-line elementary integer proof
    let i0 : Fin ag.k := ⟨0, by omega⟩
    let i1 : Fin ag.k := ⟨1, by omega⟩
    have hfin2 : ∀ l : Fin ag.k, l = i0 ∨ l = i1 := fun l => by
      have hl : l.val < 2 := hk2_eq ▸ l.isLt
      by_cases h : l.val = 0
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext (by dsimp [i1]; omega))
    have hu2 : (Finset.univ : Finset (Fin ag.k)) = {i0, i1} := by
      ext l; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      exact hfin2 l
    have hi01 : i0 ≠ i1 := fun h => by have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
    have hgcd1 : Int.gcd (ag.t_a i0) (ag.t_a i1) = 1 := by
      by_contra hne1
      have hpos : 0 < Int.gcd (ag.t_a i0) (ag.t_a i1) := by
        apply Nat.pos_of_ne_zero; intro h0
        have h00 := Int.gcd_eq_zero_iff.mp h0
        apply ag.hta_ne; funext l
        rcases hfin2 l with rfl | rfl
        · exact h00.1
        · exact h00.2
      have hge2 : (2 : ℤ) ≤ (Int.gcd (ag.t_a i0) (ag.t_a i1) : ℤ) := by omega
      apply hta_prim (Int.gcd (ag.t_a i0) (ag.t_a i1) : ℤ) hge2
      intro l
      rcases hfin2 l with rfl | rfl
      · exact Int.gcd_dvd_left _ _
      · exact Int.gcd_dvd_right _ _
    let p : ℤ := Int.gcdA (ag.t_a i0) (ag.t_a i1)
    let q : ℤ := Int.gcdB (ag.t_a i0) (ag.t_a i1)
    have hbez : ag.t_a i0 * p + ag.t_a i1 * q = 1 := by
      have h1 := Int.gcd_eq_gcd_ab (ag.t_a i0) (ag.t_a i1)
      rw [hgcd1, Nat.cast_one] at h1
      exact h1.symm
    let γ : Fin 2 → ℤ := fun l => ∑ x : Fin ag.m, c (ag.emb x) * ag.U x ⟨l.val, by omega⟩
    let γ0' : ℤ := γ 0 * ag.t_a i0 + γ 1 * ag.t_a i1
    let γ1' : ℤ := γ 0 * (-q) + γ 1 * p
    have hsum2 : ∀ x : Fin ag.m, a (ag.emb x) = A x i0 * ag.t_a i0 + A x i1 * ag.t_a i1 := fun x => by
      rw [ag.ha_eq x, hu2, Finset.sum_pair hi01]; rfl
    have hγ0'_eq : γ0' = c ⬝ᵥ a := by
      rw [hca_S]
      simp_rw [hsum2, γ0', γ, mul_add, Finset.sum_add_distrib, Finset.sum_mul]
      congr 1 <;> (apply Finset.sum_congr rfl; intro x _; simp [A, i0, i1]; ring)
    let w_col : Fin ag.m → ℤ := fun x => A x i0 * (-q) + A x i1 * p
    -- Key determinant identity: `γ0' * w_col j - γ1' * a (emb j) = G(j).det`
    have hdet_eq : ∀ j : Fin ag.m,
        (Matrix.of (Fin.cons (fun l : Fin 2 => ∑ x : Fin ag.m, c (ag.emb x) * ag.U x ⟨l.val, by omega⟩)
          (fun (_ : Fin 1) (l : Fin 2) => ag.U j ⟨l.val, by omega⟩))).det =
        γ0' * w_col j - γ1' * a (ag.emb j) := by
      intro j
      rw [Matrix.det_fin_two, hsum2 j]
      simp only [Matrix.of_apply, Fin.cons_zero]
      change γ 0 * A j i1 - γ 1 * A j i0 = γ0' * w_col j - γ1' * (A j i0 * ag.t_a i0 + A j i1 * ag.t_a i1)
      dsimp only [γ0', γ1', w_col]
      linear_combination -(γ 0 * A j i1 - γ 1 * A j i0) * hbez
    -- Elementary 5-line proof: `∃ j₀, γ0' ≤ |γ0' * w_col j₀ - γ1' * a (emb j₀)|`
    have hex_j0 : ∃ j₀ : Fin ag.m, γ0' ≤ |γ0' * w_col j₀ - γ1' * a (ag.emb j₀)| := by
      by_contra hall; push Not at hall
      have hγ0_pos : 0 < γ0' := hγ0'_eq ▸ hca
      let x₀ : ℤ := -(γ1' / γ0')
      let r₀ : ℤ := γ0' * x₀ + γ1'
      have hr₀_eq : r₀ = γ1' % γ0' := by
        have := Int.emod_add_mul_ediv γ1' γ0'
        dsimp [r₀, x₀]; linarith
      have hr₀_nn : 0 ≤ r₀ := hr₀_eq ▸ Int.emod_nonneg γ1' hγ0_pos.ne'
      have hr₀_lt : r₀ < γ0' := hr₀_eq ▸ Int.emod_lt_of_pos γ1' hγ0_pos
      let t_vec : Fin ag.k → ℤ := fun l =>
        if l.val = 0 then x₀ * ag.t_a i0 + (-q) else x₀ * ag.t_a i1 + p
      have hAt_val : ∀ j : Fin ag.m, ∑ l : Fin ag.k, A j l * t_vec l = x₀ * a (ag.emb j) + w_col j := by
        intro j
        rw [hu2, Finset.sum_pair hi01, hsum2 j]
        simp only [t_vec, i0, i1, w_col, ↓reduceIte, one_ne_zero]; ring
      have ht_ne0 : t_vec ≠ 0 := by
        intro h0
        have h00 : t_vec i0 = 0 := congrFun h0 i0
        have h01 : t_vec i1 = 0 := congrFun h0 i1
        simp only [t_vec, i0, i1, ↓reduceIte, one_ne_zero] at h00 h01
        have : ag.t_a i0 * p + ag.t_a i1 * q = 0 := by linear_combination ag.t_a i0 * h01 - ag.t_a i1 * h00
        omega
      have ht_ne_ta : t_vec ≠ ag.t_a := by
        intro heq
        have h00 : t_vec i0 = ag.t_a i0 := congrFun heq i0
        have h01 : t_vec i1 = ag.t_a i1 := congrFun heq i1
        simp only [t_vec, i0, i1, ↓reduceIte, one_ne_zero] at h00 h01
        have : ag.t_a i0 * p + ag.t_a i1 * q = 0 := by linear_combination ag.t_a i0 * h01 - ag.t_a i1 * h00
        omega
      by_cases hr0 : r₀ = 0
      · have hzero : ∀ j : Fin ag.m, ∑ l : Fin ag.k, A j l * t_vec l = 0 := by
          intro j; rw [hAt_val j]
          have hmul : γ0' * (x₀ * a (ag.emb j) + w_col j) = γ0' * w_col j - γ1' * a (ag.emb j) := by
            have : γ0' * x₀ = -γ1' := by dsimp [r₀] at hr0; linarith
            linear_combination a (ag.emb j) * this
          have hlt := hall j
          rw [← hmul, abs_mul, abs_of_pos hγ0_pos] at hlt
          have h1 : |x₀ * a (ag.emb j) + w_col j| < 1 := by nlinarith
          exact abs_eq_zero.mp (by have := abs_nonneg (x₀ * a (ag.emb j) + w_col j); omega)
        exact ht_ne0 (hA_inj t_vec hzero)
      · have hr0_ge1 : 1 ≤ r₀ := by omega
        let y : Fin s → ℤ := extZ ag (fun x => ∑ l : Fin ag.k, A x l * t_vec l)
        have hy_box : ∀ j : Fin s, 0 ≤ y j ∧ y j ≤ a j := by
          intro j
          by_cases hj : j ∈ ag.S
          · obtain ⟨x, rfl⟩ := ag.hemb_surj j hj
            dsimp only [y]; rw [extZ_emb, hAt_val x]
            have hmul : γ0' * (x₀ * a (ag.emb x) + w_col x) =
                r₀ * a (ag.emb x) + (γ0' * w_col x - γ1' * a (ag.emb x)) := by
              dsimp [r₀]; ring
            have hlt := abs_lt.mp (hall x)
            have hax := ag.haS_pos x
            constructor
            · have : -γ0' < γ0' * (x₀ * a (ag.emb x) + w_col x) := by nlinarith
              nlinarith
            · have : γ0' * (x₀ * a (ag.emb x) + w_col x) < γ0' * (a (ag.emb x) + 1) := by nlinarith
              nlinarith
          · simp only [y, extZ, dif_neg hj, ag.ha_zero_out j hj]; exact ⟨le_rfl, le_rfl⟩
        rcases ha_atom y ⟨hAt_ker t_vec, hy_box⟩ with hy0 | hya
        · apply ht_ne0; apply hA_inj
          intro x; have := congrFun hy0 (ag.emb x); simpa [y, extZ_emb] using this
        · apply ht_ne_ta
          have hdiff : ∀ x : Fin ag.m, ∑ l : Fin ag.k, A x l * (t_vec l - ag.t_a l) = 0 := by
            intro x
            have h1 : y (ag.emb x) = a (ag.emb x) := congrFun hya (ag.emb x)
            dsimp only [y] at h1; rw [extZ_emb, ag.ha_eq x] at h1
            simp_rw [mul_sub, Finset.sum_sub_distrib]
            simp only [A, Matrix.of_apply] at h1 ⊢
            linarith
          have h0 := hA_inj (fun l => t_vec l - ag.t_a l) hdiff
          funext l; have := congrFun h0 l; dsimp at this; linarith
    obtain ⟨j₀, hj₀⟩ := hex_j0
    obtain ⟨E, hE⟩ := ag.hgale_M 1 hk2_eq (fun _ => j₀) (fun x y _ => Subsingleton.elim x y)
    refine ⟨E, ?_⟩
    rw [hdet_eq j₀] at hE
    rw [← hγ0'_eq]
    nlinarith only [hE, hCB_ge1, hj₀, hγ0'_eq, hca]


/-! ### Part 1: 2D Basic Operations, Affine Unimodular Maps, and Slab-Freeness -/

private def det2 (u v : ℚ × ℚ) : ℚ := u.1 * v.2 - u.2 * v.1
private def dot2 (u v : ℚ × ℚ) : ℚ := u.1 * v.1 + u.2 * v.2
private def idot (n : ℤ × ℤ) (q : ℚ × ℚ) : ℚ := (n.1 : ℚ) * q.1 + (n.2 : ℚ) * q.2
private def idotZ (n z : ℤ × ℤ) : ℤ := n.1 * z.1 + n.2 * z.2

private def SlabFree {m : ℕ} (q : Fin m → ℚ × ℚ) : Prop :=
  ∀ (y₁ y₂ k : ℤ), (y₁ ≠ 0 ∨ y₂ ≠ 0) →
    ∃ j : Fin m, (y₁ : ℚ) * (q j).1 + (y₂ : ℚ) * (q j).2 < (k : ℚ) ∨
      ((k : ℚ) + 1) < (y₁ : ℚ) * (q j).1 + (y₂ : ℚ) * (q j).2

private def InStrictHull {m : ℕ} (q : Fin m → ℚ × ℚ) (z : ℤ × ℤ) : Prop :=
  ∀ (u v : ℚ), (u ≠ 0 ∨ v ≠ 0) →
    ∃ j : Fin m, u * ((q j).1 - (z.1 : ℚ)) + v * ((q j).2 - (z.2 : ℚ)) > 0

private structure AffMap2 where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  t₁ : ℤ
  t₂ : ℤ
  hdet : |a * d - b * c| = 1

private def AffMap2.apply (T : AffMap2) (p : ℚ × ℚ) : ℚ × ℚ :=
  ((T.a : ℚ) * p.1 + (T.b : ℚ) * p.2 + (T.t₁ : ℚ),
   (T.c : ℚ) * p.1 + (T.d : ℚ) * p.2 + (T.t₂ : ℚ))

private lemma slabFree_of_affMap2 {m : ℕ} (T : AffMap2) (q : Fin m → ℚ × ℚ)
    (hq : SlabFree q) : SlabFree (fun j => T.apply (q j)) := by
  intro y₁ y₂ k hy
  let y₁' : ℤ := y₁ * T.a + y₂ * T.c
  let y₂' : ℤ := y₁ * T.b + y₂ * T.d
  let k' : ℤ := k - (y₁ * T.t₁ + y₂ * T.t₂)
  have hy' : y₁' ≠ 0 ∨ y₂' ≠ 0 := by
    by_contra h
    push Not at h
    rcases h with ⟨h1, h2⟩
    have hdet_ne : T.a * T.d - T.b * T.c ≠ 0 := by
      intro h0; have := T.hdet; rw [h0] at this; norm_num at this
    have e1 : y₁ * (T.a * T.d - T.b * T.c) = y₁' * T.d - y₂' * T.c := by ring
    have e2 : y₂ * (T.a * T.d - T.b * T.c) = y₂' * T.a - y₁' * T.b := by ring
    rw [h1, h2] at e1 e2; simp at e1 e2
    rcases hy with hne | hne
    · exact hne (e1.resolve_right hdet_ne)
    · exact hne (e2.resolve_right hdet_ne)
  obtain ⟨j, hj⟩ := hq y₁' y₂' k' hy'
  refine ⟨j, ?_⟩
  have hval : (y₁ : ℚ) * (T.apply (q j)).1 + (y₂ : ℚ) * (T.apply (q j)).2 - (k : ℚ) =
      (y₁' : ℚ) * (q j).1 + (y₂' : ℚ) * (q j).2 - (k' : ℚ) := by
    simp only [AffMap2.apply, y₁', y₂', k']; push_cast; ring
  rcases hj with hlt | hgt
  · left; linarith
  · right; linarith

private lemma slabFree_affMap2_iff {m : ℕ} (T : AffMap2) (q : Fin m → ℚ × ℚ) :
    SlabFree q ↔ SlabFree (fun j => T.apply (q j)) := by
  constructor
  · exact slabFree_of_affMap2 T q
  · intro hTq
    let s : ℤ := T.a * T.d - T.b * T.c
    have hs_sq : s * s = 1 := by
      have := T.hdet
      rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp this with h | h <;>
        (dsimp [s]; rw [h]; norm_num)
    let Tinv : AffMap2 :=
      { a := s * T.d, b := -s * T.b, c := -s * T.c, d := s * T.a,
        t₁ := -(s * T.d * T.t₁ - s * T.b * T.t₂),
        t₂ := -(-s * T.c * T.t₁ + s * T.a * T.t₂),
        hdet := by
          have : s * T.d * (s * T.a) - -s * T.b * (-s * T.c) = (s * s) * s := by dsimp [s]; ring
          rw [this, hs_sq, one_mul]; exact T.hdet }
    have hcomp : (fun j => Tinv.apply (T.apply (q j))) = q := by
      funext j
      have hsQ : ((T.a : ℚ) * (T.d : ℚ) - (T.b : ℚ) * (T.c : ℚ)) *
          ((T.a : ℚ) * (T.d : ℚ) - (T.b : ℚ) * (T.c : ℚ)) = 1 := by exact_mod_cast hs_sq
      ext <;> simp only [AffMap2.apply, Tinv, s] <;> push_cast
      · linear_combination (q j).1 * hsQ
      · linear_combination (q j).2 * hsQ
    have h := slabFree_of_affMap2 Tinv (fun j => T.apply (q j)) hTq
    simpa [hcomp] using h

private lemma slabFree_affMap2_tri (T : AffMap2) (p₀ p₁ p₂ : ℚ × ℚ)
    (h : SlabFree ![T.apply p₀, T.apply p₁, T.apply p₂]) :
    SlabFree ![p₀, p₁, p₂] := by
  refine (slabFree_affMap2_iff T ![p₀, p₁, p₂]).mpr ?_
  have hfun : (fun t : Fin 3 => T.apply (![p₀, p₁, p₂] t)) = ![T.apply p₀, T.apply p₁, T.apply p₂] := by
    funext t; fin_cases t <;> rfl
  rw [hfun]; exact h

private def AffMap2.comp (S T : AffMap2) : AffMap2 :=
  { a := S.a * T.a + S.b * T.c, b := S.a * T.b + S.b * T.d,
    c := S.c * T.a + S.d * T.c, d := S.c * T.b + S.d * T.d,
    t₁ := S.a * T.t₁ + S.b * T.t₂ + S.t₁,
    t₂ := S.c * T.t₁ + S.d * T.t₂ + S.t₂,
    hdet := by
      have : (S.a * T.a + S.b * T.c) * (S.c * T.b + S.d * T.d) -
             (S.a * T.b + S.b * T.d) * (S.c * T.a + S.d * T.c) =
             (S.a * S.d - S.b * S.c) * (T.a * T.d - T.b * T.c) := by ring
      rw [this, abs_mul, S.hdet, T.hdet, mul_one] }

private lemma AffMap2.comp_apply (S T : AffMap2) (p : ℚ × ℚ) :
    (S.comp T).apply p = S.apply (T.apply p) := by
  ext <;> (dsimp [AffMap2.comp, AffMap2.apply]; push_cast; ring)

/-! ### Part 2: 3×3 Hermite Normal Form & Simplicial 3D Pigeonhole -/

private lemma gcd_col_op_2 (a b : ℤ) (hab : a ≠ 0 ∨ b ≠ 0) :
    ∃ W : Matrix (Fin 2) (Fin 2) ℤ,
      W.det = 1 ∧
      0 < a * W 0 0 + b * W 1 0 ∧
      a * W 0 1 + b * W 1 1 = 0 := by
  let g : ℤ := (Int.gcd a b : ℤ)
  have hg_pos : 0 < g := by
    have : 0 < Int.gcd a b := Int.gcd_pos_iff.mpr hab
    omega
  have ha_dvd : g ∣ a := Int.gcd_dvd_left a b
  have hb_dvd : g ∣ b := Int.gcd_dvd_right a b
  obtain ⟨a', ha'⟩ := ha_dvd
  obtain ⟨b', hb'⟩ := hb_dvd
  let x : ℤ := Int.gcdA a b
  let y : ℤ := Int.gcdB a b
  have hbez : g = a * x + b * y := Int.gcd_eq_gcd_ab a b
  let W : Matrix (Fin 2) (Fin 2) ℤ := !![x, -b'; y, a']
  refine ⟨W, ?_, ?_, ?_⟩
  · have h1 : g * W.det = g * 1 := by
      rw [Matrix.det_fin_two]
      simp only [W, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
      calc g * (x * a' - -b' * y) = (g * a') * x + (g * b') * y := by ring
        _ = a * x + b * y := by rw [← ha', ← hb']
        _ = g := hbez.symm
        _ = g * 1 := by ring
    exact mul_left_cancel₀ (ne_of_gt hg_pos) h1
  · simp only [W, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith
  · simp only [W, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
    calc a * (-b') + b * a' = (g * a') * (-b') + (g * b') * a' := by rw [ha', hb']
      _ = 0 := by ring

private lemma hermite_lower_3 (M : Matrix (Fin 3) (Fin 3) ℤ) (hdet : M.det ≠ 0) :
    ∃ U : Matrix (Fin 3) (Fin 3) ℤ,
      |U.det| = 1 ∧
      let H := M * U
      H 0 1 = 0 ∧ H 0 2 = 0 ∧ H 1 2 = 0 ∧
      0 < H 0 0 ∧ 0 < H 1 1 ∧ 0 < H 2 2 ∧
      H 0 0 * H 1 1 * H 2 2 = |M.det| := by
  -- Step 1: Zero out (0, 2) using columns 1 and 2 (if not both 0)
  have hstep1 : ∃ U₁ : Matrix (Fin 3) (Fin 3) ℤ, |U₁.det| = 1 ∧ (M * U₁) 0 2 = 0 := by
    by_cases h12 : M 0 1 = 0 ∧ M 0 2 = 0
    · exact ⟨1, by simp, by simp [h12.2]⟩
    · have hne : M 0 1 ≠ 0 ∨ M 0 2 ≠ 0 := not_and_or.mp h12
      obtain ⟨W, hWdet, _, hW0⟩ := gcd_col_op_2 (M 0 1) (M 0 2) hne
      let U₁ : Matrix (Fin 3) (Fin 3) ℤ :=
        !![1, 0, 0; 0, W 0 0, W 0 1; 0, W 1 0, W 1 1]
      refine ⟨U₁, ?_, ?_⟩
      · have hd : U₁.det = W.det := by
          rw [Matrix.det_fin_three, Matrix.det_fin_two]
          simp [U₁]
        rw [hd, hWdet]; norm_num
      · simp [Matrix.mul_apply, Fin.sum_univ_three, U₁]
        exact hW0
  obtain ⟨U₁, hU₁_det, hM1_02⟩ := hstep1
  let M₁ := M * U₁
  change M₁ 0 2 = 0 at hM1_02
  -- Step 2: Zero out (0, 1) using columns 0 and 1 (note M₁ 0 0 ≠ 0 ∨ M₁ 0 1 ≠ 0 since M₁.det ≠ 0)
  have hM1_det : M₁.det ≠ 0 := by
    rw [Matrix.det_mul]
    have hU1_ne : U₁.det ≠ 0 := fun h => by rw [h] at hU₁_det; norm_num at hU₁_det
    exact mul_ne_zero hdet hU1_ne
  have hM1_r0 : M₁ 0 0 ≠ 0 ∨ M₁ 0 1 ≠ 0 := by
    by_contra h; push Not at h
    apply hM1_det
    rw [Matrix.det_fin_three, h.1, h.2, hM1_02]; ring
  obtain ⟨W₂, hW₂_det, hW₂_pos, hW₂_zero⟩ := gcd_col_op_2 (M₁ 0 0) (M₁ 0 1) hM1_r0
  let U₂ : Matrix (Fin 3) (Fin 3) ℤ := !![W₂ 0 0, W₂ 0 1, 0; W₂ 1 0, W₂ 1 1, 0; 0, 0, 1]
  have hU₂_det : U₂.det = 1 := by
    have h2 : W₂ 0 0 * W₂ 1 1 - W₂ 0 1 * W₂ 1 0 = 1 := by
      simpa [Matrix.det_fin_two] using hW₂_det
    rw [Matrix.det_fin_three]; simp [U₂]; linarith
  let M₂ := M₁ * U₂
  have hM2_00 : 0 < M₂ 0 0 := by
    simp [M₂, Matrix.mul_apply, Fin.sum_univ_three, U₂]; exact hW₂_pos
  have hM2_01 : M₂ 0 1 = 0 := by
    simp [M₂, Matrix.mul_apply, Fin.sum_univ_three, U₂]; exact hW₂_zero
  have hM2_02 : M₂ 0 2 = 0 := by
    simp [M₂, Matrix.mul_apply, Fin.sum_univ_three, U₂]; exact hM1_02
  -- Step 3: Zero out (1, 2) using columns 1 and 2
  have hM2_det : M₂.det ≠ 0 := by
    rw [Matrix.det_mul, hU₂_det, mul_one]; exact hM1_det
  have hM2_r1 : M₂ 1 1 ≠ 0 ∨ M₂ 1 2 ≠ 0 := by
    by_contra h; push Not at h
    apply hM2_det
    rw [Matrix.det_fin_three, hM2_01, hM2_02, h.1, h.2]; ring
  obtain ⟨W₃, hW₃_det, hW₃_pos, hW₃_zero⟩ := gcd_col_op_2 (M₂ 1 1) (M₂ 1 2) hM2_r1
  let U₃ : Matrix (Fin 3) (Fin 3) ℤ := !![1, 0, 0; 0, W₃ 0 0, W₃ 0 1; 0, W₃ 1 0, W₃ 1 1]
  have hU₃_det : U₃.det = 1 := by
    have h3 : W₃ 0 0 * W₃ 1 1 - W₃ 0 1 * W₃ 1 0 = 1 := by
      simpa [Matrix.det_fin_two] using hW₃_det
    rw [Matrix.det_fin_three]; simp [U₃]; linarith
  let M₃ := M₂ * U₃
  have hM3_00 : 0 < M₃ 0 0 := by
    simp [M₃, Matrix.mul_apply, Fin.sum_univ_three, U₃]; exact hM2_00
  have hM3_01 : M₃ 0 1 = 0 := by
    simp [M₃, Matrix.mul_apply, Fin.sum_univ_three, U₃, hM2_01, hM2_02]
  have hM3_02 : M₃ 0 2 = 0 := by
    simp [M₃, Matrix.mul_apply, Fin.sum_univ_three, U₃, hM2_01, hM2_02]
  have hM3_11 : 0 < M₃ 1 1 := by
    simp [M₃, Matrix.mul_apply, Fin.sum_univ_three, U₃]; exact hW₃_pos
  have hM3_12 : M₃ 1 2 = 0 := by
    simp [M₃, Matrix.mul_apply, Fin.sum_univ_three, U₃]; exact hW₃_zero
  -- Step 4: Make (2, 2) positive by flipping sign of column 2 if needed
  have hM3_det : M₃.det ≠ 0 := by
    rw [Matrix.det_mul, hU₃_det, mul_one]; exact hM2_det
  have hM3_22_ne : M₃ 2 2 ≠ 0 := by
    intro h0; apply hM3_det
    rw [Matrix.det_fin_three, hM3_01, hM3_02, hM3_12, h0]; ring
  let sgn : ℤ := if 0 < M₃ 2 2 then 1 else -1
  let U₄ : Matrix (Fin 3) (Fin 3) ℤ := !![1, 0, 0; 0, 1, 0; 0, 0, sgn]
  have hU₄_det : |U₄.det| = 1 := by
    have : U₄.det = sgn := by rw [Matrix.det_fin_three]; simp [U₄]
    rw [this]; dsimp [sgn]; split_ifs <;> norm_num
  let U := U₁ * U₂ * U₃ * U₄
  have hH : M * U = M₃ * U₄ := by simp only [U, M₃, M₂, M₁, Matrix.mul_assoc]
  have hH01 : (M * U) 0 1 = 0 := by rw [hH]; simp [Matrix.mul_apply, Fin.sum_univ_three, U₄, hM3_01]
  have hH02 : (M * U) 0 2 = 0 := by rw [hH]; simp [Matrix.mul_apply, Fin.sum_univ_three, U₄, hM3_02]
  have hH12 : (M * U) 1 2 = 0 := by rw [hH]; simp [Matrix.mul_apply, Fin.sum_univ_three, U₄, hM3_12]
  have hH00 : 0 < (M * U) 0 0 := by rw [hH]; simp [Matrix.mul_apply, Fin.sum_univ_three, U₄]; exact hM3_00
  have hH11 : 0 < (M * U) 1 1 := by rw [hH]; simp [Matrix.mul_apply, Fin.sum_univ_three, U₄]; exact hM3_11
  have hH22 : 0 < (M * U) 2 2 := by
    rw [hH]; simp [Matrix.mul_apply, Fin.sum_univ_three, U₄]; dsimp [sgn]; split_ifs with hp <;> omega
  have hU_det : |U.det| = 1 := by
    simp only [U, Matrix.det_mul, abs_mul, hU₁_det, hU₂_det, hU₃_det, hU₄_det, mul_one]
  refine ⟨U, hU_det, hH01, hH02, hH12, hH00, hH11, hH22, ?_⟩
  have hdetH : (M * U).det = (M * U) 0 0 * (M * U) 1 1 * (M * U) 2 2 := by
    rw [Matrix.det_fin_three, hH01, hH02, hH12]; ring
  have hpos : 0 < (M * U).det := by rw [hdetH]; positivity
  have habs : |(M * U).det| = |M.det| := by rw [Matrix.det_mul, abs_mul, hU_det, mul_one]
  rw [← habs, abs_of_pos hpos, hdetH]

private lemma simplicial_3d_pigeonhole (M : Matrix (Fin 3) (Fin 3) ℤ)
    (ha : ∀ i, 0 < M i 0) (hdet : M.det ≠ 0)
    (hatom : ∀ t : Fin 3 → ℤ, (∀ i, 0 ≤ (M *ᵥ t) i ∧ (M *ᵥ t) i ≤ M i 0) → t = 0 ∨ t = ![1, 0, 0]) :
    M 0 0 + M 1 0 + M 2 0 ≤ |M.det| := by
  by_contra hlt
  push Not at hlt
  obtain ⟨U, _, hH01, hH02, hH12, hH00, hH11, hH22, hHprod⟩ := hermite_lower_3 M hdet
  let H := M * U
  let a₀ : ℕ := (M 0 0).toNat
  let a₁ : ℕ := (M 1 0).toNat
  let a₂ : ℕ := (M 2 0).toNat
  have ha₀ : (a₀ : ℤ) = M 0 0 := Int.toNat_of_nonneg (le_of_lt (ha 0))
  have ha₁ : (a₁ : ℤ) = M 1 0 := Int.toNat_of_nonneg (le_of_lt (ha 1))
  have ha₂ : (a₂ : ℤ) = M 2 0 := Int.toNat_of_nonneg (le_of_lt (ha 2))
  let N : ℕ := a₀ + a₁ + a₂
  let h0 : ℕ := (H 0 0).toNat
  let h1 : ℕ := (H 1 1).toNat
  let h2 : ℕ := (H 2 2).toNat
  have hh0 : (h0 : ℤ) = H 0 0 := Int.toNat_of_nonneg (le_of_lt hH00)
  have hh1 : (h1 : ℤ) = H 1 1 := Int.toNat_of_nonneg (le_of_lt hH11)
  have hh2 : (h2 : ℤ) = H 2 2 := Int.toNat_of_nonneg (le_of_lt hH22)
  -- Monotone lattice path p : Fin N → Fin 3 → ℤ with sum of coordinates = k
  let p : Fin N → Fin 3 → ℤ := fun k =>
    if k.val ≤ a₀ then ![(k.val : ℤ), 0, 0]
    else if k.val ≤ a₀ + a₁ then ![(a₀ : ℤ), ((k.val - a₀ : ℕ) : ℤ), 0]
    else ![(a₀ : ℤ), (a₁ : ℤ), ((k.val - a₀ - a₁ : ℕ) : ℤ)]
  -- Reduction map into Fin h0 × Fin h1 × Fin h2
  let q0 : (Fin 3 → ℤ) → ℤ := fun x => x 0 / H 0 0
  let r0 : (Fin 3 → ℤ) → ℤ := fun x => x 0 % H 0 0
  let x1 : (Fin 3 → ℤ) → ℤ := fun x => x 1 - H 1 0 * q0 x
  let q1 : (Fin 3 → ℤ) → ℤ := fun x => x1 x / H 1 1
  let r1 : (Fin 3 → ℤ) → ℤ := fun x => x1 x % H 1 1
  let x2 : (Fin 3 → ℤ) → ℤ := fun x => x 2 - H 2 0 * q0 x - H 2 1 * q1 x
  let q2 : (Fin 3 → ℤ) → ℤ := fun x => x2 x / H 2 2
  let r2 : (Fin 3 → ℤ) → ℤ := fun x => x2 x % H 2 2
  let rem : Fin N → Fin h0 × Fin h1 × Fin h2 := fun k =>
    (⟨(r0 (p k)).toNat, by
        have hlt0 := Int.emod_lt_of_pos (p k 0) hH00
        have hnn0 := Int.emod_nonneg (p k 0) (ne_of_gt hH00)
        dsimp [r0, H] at *; omega⟩,
     ⟨(r1 (p k)).toNat, by
        have hlt1 := Int.emod_lt_of_pos (x1 (p k)) hH11
        have hnn1 := Int.emod_nonneg (x1 (p k)) (ne_of_gt hH11)
        dsimp [r1, H] at *; omega⟩,
     ⟨(r2 (p k)).toNat, by
        have hlt2 := Int.emod_lt_of_pos (x2 (p k)) hH22
        have hnn2 := Int.emod_nonneg (x2 (p k)) (ne_of_gt hH22)
        dsimp [r2, H] at *; omega⟩)
  have hcard : Fintype.card (Fin h0 × Fin h1 × Fin h2) < Fintype.card (Fin N) := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    have hprod_eq : (h0 * (h1 * h2) : ℤ) = |M.det| := by
      rw [hh0, hh1, hh2]; dsimp [H]; linarith
    have hN_eq : (N : ℤ) = M 0 0 + M 1 0 + M 2 0 := by
      dsimp [N]; rw [ha₀, ha₁, ha₂]
    have hlt_int : (h0 * (h1 * h2) : ℤ) < (N : ℤ) := by linarith
    exact_mod_cast hlt_int
  obtain ⟨k₁, k₂, hne, hrem_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt rem hcard
  -- WLOG k₁ < k₂
  have hex_lt : ∃ i j : Fin N, i.val < j.val ∧ rem i = rem j := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · exact ⟨k₁, k₂, h, hrem_eq⟩
    · exact ⟨k₂, k₁, h, hrem_eq.symm⟩
  obtain ⟨i, j, hij, hrij⟩ := hex_lt
  -- From rem i = rem j, r0, r1, r2 match!
  have hr0_eq : r0 (p i) = r0 (p j) := by
    have h1 := congrArg (fun z => (z.1.val : ℤ)) hrij
    dsimp [rem] at h1
    have hnn_i := Int.emod_nonneg (p i 0) (ne_of_gt hH00)
    have hnn_j := Int.emod_nonneg (p j 0) (ne_of_gt hH00)
    rw [Int.toNat_of_nonneg hnn_i, Int.toNat_of_nonneg hnn_j] at h1
    exact h1
  have hr1_eq : r1 (p i) = r1 (p j) := by
    have h1 := congrArg (fun z => (z.2.1.val : ℤ)) hrij
    dsimp [rem] at h1
    have hnn_i := Int.emod_nonneg (x1 (p i)) (ne_of_gt hH11)
    have hnn_j := Int.emod_nonneg (x1 (p j)) (ne_of_gt hH11)
    rw [Int.toNat_of_nonneg hnn_i, Int.toNat_of_nonneg hnn_j] at h1
    exact h1
  have hr2_eq : r2 (p i) = r2 (p j) := by
    have h1 := congrArg (fun z => (z.2.2.val : ℤ)) hrij
    dsimp [rem] at h1
    have hnn_i := Int.emod_nonneg (x2 (p i)) (ne_of_gt hH22)
    have hnn_j := Int.emod_nonneg (x2 (p j)) (ne_of_gt hH22)
    rw [Int.toNat_of_nonneg hnn_i, Int.toNat_of_nonneg hnn_j] at h1
    exact h1
  -- Show p j - p i = H *ᵥ dq
  let dq : Fin 3 → ℤ := ![q0 (p j) - q0 (p i), q1 (p j) - q1 (p i), q2 (p j) - q2 (p i)]
  have hdiff : ∀ idx : Fin 3, (H *ᵥ dq) idx = p j idx - p i idx := by
    change H 0 1 = 0 at hH01; change H 0 2 = 0 at hH02; change H 1 2 = 0 at hH12
    intro idx
    fin_cases idx
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, dq, hH01, hH02]
      have hi0 := Int.mul_ediv_add_emod (p i 0) (H 0 0)
      have hj0 := Int.mul_ediv_add_emod (p j 0) (H 0 0)
      dsimp [q0, r0] at hr0_eq ⊢
      linarith
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, dq, hH12]
      have hi1 := Int.mul_ediv_add_emod (x1 (p i)) (H 1 1)
      have hj1 := Int.mul_ediv_add_emod (x1 (p j)) (H 1 1)
      dsimp [x1, q1, r1] at hr1_eq hi1 hj1 ⊢
      linarith
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, dq]
      have hi2 := Int.mul_ediv_add_emod (x2 (p i)) (H 2 2)
      have hj2 := Int.mul_ediv_add_emod (x2 (p j)) (H 2 2)
      dsimp [x2, q2, r2] at hr2_eq hi2 hj2 ⊢
      linarith
  let t : Fin 3 → ℤ := U *ᵥ dq
  have hMt : ∀ idx : Fin 3, (M *ᵥ t) idx = p j idx - p i idx := by
    intro idx
    have : M *ᵥ t = H *ᵥ dq := by simp [t, H, Matrix.mulVec_mulVec]
    rw [this]; exact hdiff idx
  -- Check 0 ≤ p j idx - p i idx ≤ M idx 0 and sum strictly in (0, M 0 0 + M 1 0 + M 2 0)
  have hp_mono : ∀ idx : Fin 3, 0 ≤ p j idx - p i idx ∧ p j idx - p i idx ≤ M idx 0 := by
    intro idx
    fin_cases idx <;> dsimp [p] <;> split_ifs <;> simp <;> omega
  have hp_sum : ∀ k : Fin N, p k 0 + p k 1 + p k 2 = (k.val : ℤ) := by
    intro k; dsimp [p]; split_ifs <;> simp <;> omega
  have hsum_diff : (M *ᵥ t) 0 + (M *ᵥ t) 1 + (M *ᵥ t) 2 = (j.val : ℤ) - (i.val : ℤ) := by
    rw [hMt 0, hMt 1, hMt 2]
    have hi := hp_sum i; have hj := hp_sum j; linarith
  rcases hatom t (fun idx => by rw [hMt idx]; exact hp_mono idx) with ht0 | ht1
  · rw [ht0] at hsum_diff; simp at hsum_diff; omega
  · rw [ht1] at hsum_diff
    have hM1 : ∀ idx : Fin 3, (M *ᵥ ![1, 0, 0]) idx = M idx 0 := by
      intro idx; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rw [hM1 0, hM1 1, hM1 2] at hsum_diff
    have hj_lt : (j.val : ℤ) < M 0 0 + M 1 0 + M 2 0 := by
      have := j.isLt; dsimp [N] at this; omega
    omega

/-! ### Part 3: Weighted-Pick Cycle Bounds (`L = 3` and `L = 4`) -/

private lemma weighted_pick_3 (v₀ v₁ v₂ γ : Fin 3 → ℤ)
    (ha₀ : 0 < v₀ 0) (ha₁ : 0 < v₁ 0) (ha₂ : 0 < v₂ 0) (hγ : 0 < γ 0)
    (_hdet : (Matrix.of ![v₀, v₁, v₂]).det ≠ 0)
    (hle : v₀ 0 + v₁ 0 + v₂ 0 ≤ |(Matrix.of ![v₀, v₁, v₂]).det|) :
    γ 0 ≤ |(Matrix.of ![γ, v₁, v₂]).det| ∨
    γ 0 ≤ |(Matrix.of ![γ, v₀, v₂]).det| ∨
    γ 0 ≤ |(Matrix.of ![γ, v₀, v₁]).det| := by
  let D := (Matrix.of ![v₀, v₁, v₂]).det
  let d₀ := (Matrix.of ![γ, v₁, v₂]).det
  let d₁ := (Matrix.of ![γ, v₀, v₂]).det
  let d₂ := (Matrix.of ![γ, v₀, v₁]).det
  have hid : D * γ 0 = v₀ 0 * d₀ - v₁ 0 * d₁ + v₂ 0 * d₂ := by
    dsimp [D, d₀, d₁, d₂]
    simp [Matrix.det_fin_three]
    ring
  by_contra h
  push Not at h
  rcases h with ⟨h0, h1, h2⟩
  have hbound : |D * γ 0| ≤ v₀ 0 * |d₀| + v₁ 0 * |d₁| + v₂ 0 * |d₂| := by
    rw [hid]
    calc |v₀ 0 * d₀ - v₁ 0 * d₁ + v₂ 0 * d₂|
        ≤ |v₀ 0 * d₀ - v₁ 0 * d₁| + |v₂ 0 * d₂| := abs_add_le _ _
      _ ≤ |v₀ 0 * d₀| + |v₁ 0 * d₁| + |v₂ 0 * d₂| := by linarith [abs_sub (v₀ 0 * d₀) (v₁ 0 * d₁)]
      _ = v₀ 0 * |d₀| + v₁ 0 * |d₁| + v₂ 0 * |d₂| := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_pos ha₀, abs_of_pos ha₁, abs_of_pos ha₂]
  have hstrict : v₀ 0 * |d₀| + v₁ 0 * |d₁| + v₂ 0 * |d₂| < (v₀ 0 + v₁ 0 + v₂ 0) * γ 0 := by
    nlinarith
  have hD : |D * γ 0| = |D| * γ 0 := by rw [abs_mul, abs_of_pos hγ]
  have hle' : (v₀ 0 + v₁ 0 + v₂ 0) * γ 0 ≤ |D| * γ 0 := by nlinarith
  linarith

private lemma weighted_pick_cycle_3 {m : ℕ} (M : Matrix (Fin m) (Fin 3) ℤ) (γ : Fin 3 → ℤ)
    (ha : ∀ j, 0 < M j 0) (hγ : 0 < γ 0) (z : ℤ × ℤ)
    (i₀ i₁ i₂ : Fin m)
    (h01 : 0 < det2 (((M i₀ 1 : ℚ) / (M i₀ 0 : ℚ) - z.1), ((M i₀ 2 : ℚ) / (M i₀ 0 : ℚ) - z.2))
                     (((M i₁ 1 : ℚ) / (M i₁ 0 : ℚ) - z.1), ((M i₁ 2 : ℚ) / (M i₁ 0 : ℚ) - z.2)))
    (h12 : 0 < det2 (((M i₁ 1 : ℚ) / (M i₁ 0 : ℚ) - z.1), ((M i₁ 2 : ℚ) / (M i₁ 0 : ℚ) - z.2))
                     (((M i₂ 1 : ℚ) / (M i₂ 0 : ℚ) - z.1), ((M i₂ 2 : ℚ) / (M i₂ 0 : ℚ) - z.2)))
    (h20 : 0 < det2 (((M i₂ 1 : ℚ) / (M i₂ 0 : ℚ) - z.1), ((M i₂ 2 : ℚ) / (M i₂ 0 : ℚ) - z.2))
                     (((M i₀ 1 : ℚ) / (M i₀ 0 : ℚ) - z.1), ((M i₀ 2 : ℚ) / (M i₀ 0 : ℚ) - z.2))) :
    ∃ p q : Fin m, p ≠ q ∧ γ 0 ≤ |(Matrix.of ![γ, M p, M q]).det| := by
  -- Shift columns 1,2 by -z.1 * col 0, -z.2 * col 0: preserves all det(γ, M p, M q) and γ 0!
  let sh : (Fin 3 → ℤ) → (Fin 3 → ℤ) := fun v => ![v 0, v 1 - z.1 * v 0, v 2 - z.2 * v 0]
  have hsh_det : ∀ u v : Fin 3 → ℤ, (Matrix.of ![sh γ, sh u, sh v]).det = (Matrix.of ![γ, u, v]).det := by
    intro u v
    simp [Matrix.det_fin_three, sh]
    ring
  let u₀ := sh (M i₀); let u₁ := sh (M i₁); let u₂ := sh (M i₂); let g := sh γ
  have hne01 : i₀ ≠ i₁ := fun h => by subst h; dsimp [det2] at h01; linarith
  have hne12 : i₁ ≠ i₂ := fun h => by subst h; dsimp [det2] at h12; linarith
  have hne20 : i₂ ≠ i₀ := fun h => by subst h; dsimp [det2] at h20; linarith
  have ha0 : (0 : ℚ) < (M i₀ 0 : ℚ) := by exact_mod_cast ha i₀
  have ha1 : (0 : ℚ) < (M i₁ 0 : ℚ) := by exact_mod_cast ha i₁
  have ha2 : (0 : ℚ) < (M i₂ 0 : ℚ) := by exact_mod_cast ha i₂
  -- Integer determinants D01, D12, D20 are ≥ 1!
  let D01 : ℤ := u₀ 1 * u₁ 2 - u₀ 2 * u₁ 1
  let D12 : ℤ := u₁ 1 * u₂ 2 - u₁ 2 * u₂ 1
  let D20 : ℤ := u₂ 1 * u₀ 2 - u₂ 2 * u₀ 1
  have hD01_pos : (1 : ℤ) ≤ D01 := by
    have hq : (D01 : ℚ) = (M i₀ 0 : ℚ) * (M i₁ 0 : ℚ) *
        det2 (((M i₀ 1 : ℚ) / (M i₀ 0 : ℚ) - z.1), ((M i₀ 2 : ℚ) / (M i₀ 0 : ℚ) - z.2))
             (((M i₁ 1 : ℚ) / (M i₁ 0 : ℚ) - z.1), ((M i₁ 2 : ℚ) / (M i₁ 0 : ℚ) - z.2)) := by
      dsimp [D01, u₀, u₁, sh, det2]; field_simp; push_cast; ring
    have : (0 : ℚ) < (D01 : ℚ) := by rw [hq]; positivity
    have : (0 : ℤ) < D01 := by exact_mod_cast this
    omega
  have hD12_pos : (1 : ℤ) ≤ D12 := by
    have hq : (D12 : ℚ) = (M i₁ 0 : ℚ) * (M i₂ 0 : ℚ) *
        det2 (((M i₁ 1 : ℚ) / (M i₁ 0 : ℚ) - z.1), ((M i₁ 2 : ℚ) / (M i₁ 0 : ℚ) - z.2))
             (((M i₂ 1 : ℚ) / (M i₂ 0 : ℚ) - z.1), ((M i₂ 2 : ℚ) / (M i₂ 0 : ℚ) - z.2)) := by
      dsimp [D12, u₁, u₂, sh, det2]; field_simp; push_cast; ring
    have : (0 : ℚ) < (D12 : ℚ) := by rw [hq]; positivity
    have : (0 : ℤ) < D12 := by exact_mod_cast this
    omega
  have hD20_pos : (1 : ℤ) ≤ D20 := by
    have hq : (D20 : ℚ) = (M i₂ 0 : ℚ) * (M i₀ 0 : ℚ) *
        det2 (((M i₂ 1 : ℚ) / (M i₂ 0 : ℚ) - z.1), ((M i₂ 2 : ℚ) / (M i₂ 0 : ℚ) - z.2))
             (((M i₀ 1 : ℚ) / (M i₀ 0 : ℚ) - z.1), ((M i₀ 2 : ℚ) / (M i₀ 0 : ℚ) - z.2)) := by
      dsimp [D20, u₂, u₀, sh, det2]; field_simp; push_cast; ring
    have : (0 : ℚ) < (D20 : ℚ) := by rw [hq]; positivity
    have : (0 : ℤ) < D20 := by exact_mod_cast this
    omega
  -- Telescoping weighted cross-product identity!
  let c01 := (Matrix.of ![g, u₀, u₁]).det
  let c12 := (Matrix.of ![g, u₁, u₂]).det
  let c20 := (Matrix.of ![g, u₂, u₀]).det
  have hid : (M i₂ 0 * D01 + M i₀ 0 * D12 + M i₁ 0 * D20) * γ 0 =
      M i₂ 0 * c01 + M i₀ 0 * c12 + M i₁ 0 * c20 := by
    dsimp [D01, D12, D20, c01, c12, c20, u₀, u₁, u₂, g, sh]
    simp [Matrix.det_fin_three]
    ring
  by_contra h
  push Not at h
  have hlt01 : |c01| < γ 0 := by
    rw [show c01 = (Matrix.of ![γ, M i₀, M i₁]).det from hsh_det (M i₀) (M i₁)]
    exact h i₀ i₁ hne01
  have hlt12 : |c12| < γ 0 := by
    rw [show c12 = (Matrix.of ![γ, M i₁, M i₂]).det from hsh_det (M i₁) (M i₂)]
    exact h i₁ i₂ hne12
  have hlt20 : |c20| < γ 0 := by
    rw [show c20 = (Matrix.of ![γ, M i₂, M i₀]).det from hsh_det (M i₂) (M i₀)]
    exact h i₂ i₀ hne20
  have hlhs : (M i₂ 0 + M i₀ 0 + M i₁ 0) * γ 0 ≤ (M i₂ 0 * D01 + M i₀ 0 * D12 + M i₁ 0 * D20) * γ 0 := by
    have h1 : M i₂ 0 ≤ M i₂ 0 * D01 := by nlinarith [ha i₂]
    have h2 : M i₀ 0 ≤ M i₀ 0 * D12 := by nlinarith [ha i₀]
    have h3 : M i₁ 0 ≤ M i₁ 0 * D20 := by nlinarith [ha i₁]
    nlinarith
  have hrhs : M i₂ 0 * c01 + M i₀ 0 * c12 + M i₁ 0 * c20 < (M i₂ 0 + M i₀ 0 + M i₁ 0) * γ 0 := by
    have := ha i₀; have := ha i₁; have := ha i₂
    have h0' : c01 < γ 0 := lt_of_le_of_lt (le_abs_self c01) hlt01
    have h1' : c12 < γ 0 := lt_of_le_of_lt (le_abs_self c12) hlt12
    have h2' : c20 < γ 0 := lt_of_le_of_lt (le_abs_self c20) hlt20
    nlinarith
  linarith

private lemma weighted_pick_4_id (u₀ u₁ u₂ u₃ g : Fin 3 → ℤ) :
    (u₂ 0 * u₃ 0 * (u₀ 1 * u₁ 2 - u₀ 2 * u₁ 1) +
     u₃ 0 * u₀ 0 * (u₁ 1 * u₂ 2 - u₁ 2 * u₂ 1) +
     u₀ 0 * u₁ 0 * (u₂ 1 * u₃ 2 - u₂ 2 * u₃ 1) +
     u₁ 0 * u₂ 0 * (u₃ 1 * u₀ 2 - u₃ 2 * u₀ 1)) * g 0 =
    u₂ 0 * u₃ 0 * (Matrix.of ![g, u₀, u₁]).det +
    u₃ 0 * u₀ 0 * (Matrix.of ![g, u₁, u₂]).det +
    u₀ 0 * u₁ 0 * (Matrix.of ![g, u₂, u₃]).det +
    u₁ 0 * u₂ 0 * (Matrix.of ![g, u₃, u₀]).det := by
  simp [Matrix.det_fin_three]; ring

private lemma weighted_pick_cycle_4 {m : ℕ} (M : Matrix (Fin m) (Fin 3) ℤ) (γ : Fin 3 → ℤ)
    (ha : ∀ j, 0 < M j 0) (hγ : 0 < γ 0) (z : ℤ × ℤ)
    (i₀ i₁ i₂ i₃ : Fin m)
    (h01 : 0 < det2 (((M i₀ 1 : ℚ) / (M i₀ 0 : ℚ) - z.1), ((M i₀ 2 : ℚ) / (M i₀ 0 : ℚ) - z.2))
                     (((M i₁ 1 : ℚ) / (M i₁ 0 : ℚ) - z.1), ((M i₁ 2 : ℚ) / (M i₁ 0 : ℚ) - z.2)))
    (h12 : 0 < det2 (((M i₁ 1 : ℚ) / (M i₁ 0 : ℚ) - z.1), ((M i₁ 2 : ℚ) / (M i₁ 0 : ℚ) - z.2))
                     (((M i₂ 1 : ℚ) / (M i₂ 0 : ℚ) - z.1), ((M i₂ 2 : ℚ) / (M i₂ 0 : ℚ) - z.2)))
    (h23 : 0 < det2 (((M i₂ 1 : ℚ) / (M i₂ 0 : ℚ) - z.1), ((M i₂ 2 : ℚ) / (M i₂ 0 : ℚ) - z.2))
                     (((M i₃ 1 : ℚ) / (M i₃ 0 : ℚ) - z.1), ((M i₃ 2 : ℚ) / (M i₃ 0 : ℚ) - z.2)))
    (h30 : 0 < det2 (((M i₃ 1 : ℚ) / (M i₃ 0 : ℚ) - z.1), ((M i₃ 2 : ℚ) / (M i₃ 0 : ℚ) - z.2))
                     (((M i₀ 1 : ℚ) / (M i₀ 0 : ℚ) - z.1), ((M i₀ 2 : ℚ) / (M i₀ 0 : ℚ) - z.2))) :
    ∃ p q : Fin m, p ≠ q ∧ γ 0 ≤ |(Matrix.of ![γ, M p, M q]).det| := by
  let sh : (Fin 3 → ℤ) → (Fin 3 → ℤ) := fun v => ![v 0, v 1 - z.1 * v 0, v 2 - z.2 * v 0]
  have hsh_det : ∀ u v : Fin 3 → ℤ, (Matrix.of ![sh γ, sh u, sh v]).det = (Matrix.of ![γ, u, v]).det := by
    intro u v
    simp [Matrix.det_fin_three, sh]
    ring
  let u₀ := sh (M i₀); let u₁ := sh (M i₁); let u₂ := sh (M i₂); let u₃ := sh (M i₃); let g := sh γ
  have hne01 : i₀ ≠ i₁ := fun h => by subst h; dsimp [det2] at h01; linarith
  have hne12 : i₁ ≠ i₂ := fun h => by subst h; dsimp [det2] at h12; linarith
  have hne23 : i₂ ≠ i₃ := fun h => by subst h; dsimp [det2] at h23; linarith
  have hne30 : i₃ ≠ i₀ := fun h => by subst h; dsimp [det2] at h30; linarith
  have ha0 : (0 : ℚ) < (M i₀ 0 : ℚ) := by exact_mod_cast ha i₀
  have ha1 : (0 : ℚ) < (M i₁ 0 : ℚ) := by exact_mod_cast ha i₁
  have ha2 : (0 : ℚ) < (M i₂ 0 : ℚ) := by exact_mod_cast ha i₂
  have ha3 : (0 : ℚ) < (M i₃ 0 : ℚ) := by exact_mod_cast ha i₃
  let D01 : ℤ := u₀ 1 * u₁ 2 - u₀ 2 * u₁ 1
  let D12 : ℤ := u₁ 1 * u₂ 2 - u₁ 2 * u₂ 1
  let D23 : ℤ := u₂ 1 * u₃ 2 - u₂ 2 * u₃ 1
  let D30 : ℤ := u₃ 1 * u₀ 2 - u₃ 2 * u₀ 1
  have hD01_pos : (1 : ℤ) ≤ D01 := by
    have hq : (D01 : ℚ) = (M i₀ 0 : ℚ) * (M i₁ 0 : ℚ) *
        det2 (((M i₀ 1 : ℚ) / (M i₀ 0 : ℚ) - z.1), ((M i₀ 2 : ℚ) / (M i₀ 0 : ℚ) - z.2))
             (((M i₁ 1 : ℚ) / (M i₁ 0 : ℚ) - z.1), ((M i₁ 2 : ℚ) / (M i₁ 0 : ℚ) - z.2)) := by
      dsimp [D01, u₀, u₁, sh, det2]; field_simp; push_cast; ring
    have : (0 : ℚ) < (D01 : ℚ) := by rw [hq]; positivity
    have : (0 : ℤ) < D01 := by exact_mod_cast this
    omega
  have hD12_pos : (1 : ℤ) ≤ D12 := by
    have hq : (D12 : ℚ) = (M i₁ 0 : ℚ) * (M i₂ 0 : ℚ) *
        det2 (((M i₁ 1 : ℚ) / (M i₁ 0 : ℚ) - z.1), ((M i₁ 2 : ℚ) / (M i₁ 0 : ℚ) - z.2))
             (((M i₂ 1 : ℚ) / (M i₂ 0 : ℚ) - z.1), ((M i₂ 2 : ℚ) / (M i₂ 0 : ℚ) - z.2)) := by
      dsimp [D12, u₁, u₂, sh, det2]; field_simp; push_cast; ring
    have : (0 : ℚ) < (D12 : ℚ) := by rw [hq]; positivity
    have : (0 : ℤ) < D12 := by exact_mod_cast this
    omega
  have hD23_pos : (1 : ℤ) ≤ D23 := by
    have hq : (D23 : ℚ) = (M i₂ 0 : ℚ) * (M i₃ 0 : ℚ) *
        det2 (((M i₂ 1 : ℚ) / (M i₂ 0 : ℚ) - z.1), ((M i₂ 2 : ℚ) / (M i₂ 0 : ℚ) - z.2))
             (((M i₃ 1 : ℚ) / (M i₃ 0 : ℚ) - z.1), ((M i₃ 2 : ℚ) / (M i₃ 0 : ℚ) - z.2)) := by
      dsimp [D23, u₂, u₃, sh, det2]; field_simp; push_cast; ring
    have : (0 : ℚ) < (D23 : ℚ) := by rw [hq]; positivity
    have : (0 : ℤ) < D23 := by exact_mod_cast this
    omega
  have hD30_pos : (1 : ℤ) ≤ D30 := by
    have hq : (D30 : ℚ) = (M i₃ 0 : ℚ) * (M i₀ 0 : ℚ) *
        det2 (((M i₃ 1 : ℚ) / (M i₃ 0 : ℚ) - z.1), ((M i₃ 2 : ℚ) / (M i₃ 0 : ℚ) - z.2))
             (((M i₀ 1 : ℚ) / (M i₀ 0 : ℚ) - z.1), ((M i₀ 2 : ℚ) / (M i₀ 0 : ℚ) - z.2)) := by
      dsimp [D30, u₃, u₀, sh, det2]; field_simp; push_cast; ring
    have : (0 : ℚ) < (D30 : ℚ) := by rw [hq]; positivity
    have : (0 : ℤ) < D30 := by exact_mod_cast this
    omega
  let c01 := (Matrix.of ![g, u₀, u₁]).det
  let c12 := (Matrix.of ![g, u₁, u₂]).det
  let c23 := (Matrix.of ![g, u₂, u₃]).det
  let c30 := (Matrix.of ![g, u₃, u₀]).det
  let w01 := M i₂ 0 * M i₃ 0
  let w12 := M i₃ 0 * M i₀ 0
  let w23 := M i₀ 0 * M i₁ 0
  let w30 := M i₁ 0 * M i₂ 0
  have hid : (w01 * D01 + w12 * D12 + w23 * D23 + w30 * D30) * γ 0 =
      w01 * c01 + w12 * c12 + w23 * c23 + w30 * c30 := by
    have h := weighted_pick_4_id u₀ u₁ u₂ u₃ g
    simpa only [w01, w12, w23, w30, D01, D12, D23, D30, c01, c12, c23, c30, u₀, u₁, u₂, u₃, g, sh,
      Matrix.cons_val_zero] using h
  by_contra h
  push Not at h
  have hlt01 : |c01| < γ 0 := by
    rw [show c01 = (Matrix.of ![γ, M i₀, M i₁]).det from hsh_det (M i₀) (M i₁)]
    exact h i₀ i₁ hne01
  have hlt12 : |c12| < γ 0 := by
    rw [show c12 = (Matrix.of ![γ, M i₁, M i₂]).det from hsh_det (M i₁) (M i₂)]
    exact h i₁ i₂ hne12
  have hlt23 : |c23| < γ 0 := by
    rw [show c23 = (Matrix.of ![γ, M i₂, M i₃]).det from hsh_det (M i₂) (M i₃)]
    exact h i₂ i₃ hne23
  have hlt30 : |c30| < γ 0 := by
    rw [show c30 = (Matrix.of ![γ, M i₃, M i₀]).det from hsh_det (M i₃) (M i₀)]
    exact h i₃ i₀ hne30
  have hw01 : 0 < w01 := mul_pos (ha i₂) (ha i₃)
  have hw12 : 0 < w12 := mul_pos (ha i₃) (ha i₀)
  have hw23 : 0 < w23 := mul_pos (ha i₀) (ha i₁)
  have hw30 : 0 < w30 := mul_pos (ha i₁) (ha i₂)
  have hlhs : (w01 + w12 + w23 + w30) * γ 0 ≤ (w01 * D01 + w12 * D12 + w23 * D23 + w30 * D30) * γ 0 := by
    have h1 : w01 ≤ w01 * D01 := le_mul_of_one_le_right (le_of_lt hw01) hD01_pos
    have h2 : w12 ≤ w12 * D12 := le_mul_of_one_le_right (le_of_lt hw12) hD12_pos
    have h3 : w23 ≤ w23 * D23 := le_mul_of_one_le_right (le_of_lt hw23) hD23_pos
    have h4 : w30 ≤ w30 * D30 := le_mul_of_one_le_right (le_of_lt hw30) hD30_pos
    exact mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hγ)
  have hrhs : w01 * c01 + w12 * c12 + w23 * c23 + w30 * c30 < (w01 + w12 + w23 + w30) * γ 0 := by
    have m0 := mul_lt_mul_of_pos_left (lt_of_le_of_lt (le_abs_self c01) hlt01) hw01
    have m1 := mul_lt_mul_of_pos_left (lt_of_le_of_lt (le_abs_self c12) hlt12) hw12
    have m2 := mul_lt_mul_of_pos_left (lt_of_le_of_lt (le_abs_self c23) hlt23) hw23
    have m3 := mul_lt_mul_of_pos_left (lt_of_le_of_lt (le_abs_self c30) hlt30) hw30
    linarith
  linarith

/-! ### Part 4: Case 1 — Elementary 2D Steinitz (No Topology) -/

private lemma steinitz_2d {m : ℕ} (p : Fin m → ℚ × ℚ)
    (h0 : ∀ (u v : ℚ), (u ≠ 0 ∨ v ≠ 0) → ∃ j : Fin m, u * (p j).1 + v * (p j).2 > 0) :
    (∃ i₀ i₁ i₂ : Fin m,
      0 < det2 (p i₀) (p i₁) ∧ 0 < det2 (p i₁) (p i₂) ∧ 0 < det2 (p i₂) (p i₀)) ∨
    (∃ i₀ i₁ i₂ i₃ : Fin m,
      0 < det2 (p i₀) (p i₁) ∧ 0 < det2 (p i₁) (p i₂) ∧
      0 < det2 (p i₂) (p i₃) ∧ 0 < det2 (p i₃) (p i₀)) := by
  classical
  -- Pick any nonzero point p i₀
  obtain ⟨i₀, hi₀_pos⟩ := h0 1 0 (Or.inl one_ne_zero)
  have hi₀_ne : (p i₀).1 ≠ 0 ∨ (p i₀).2 ≠ 0 := Or.inl (by linarith)
  have hnorm0 : 0 < dot2 (p i₀) (p i₀) := by
    dsimp [dot2]; rcases hi₀_ne with h | h <;> nlinarith
  -- Find points with det2 (p i₀) (p j) > 0 and < 0
  let S_pos : Finset (Fin m) := Finset.univ.filter fun j => 0 < det2 (p i₀) (p j)
  let S_neg : Finset (Fin m) := Finset.univ.filter fun j => 0 < det2 (p j) (p i₀)
  have hSpos_ne : S_pos.Nonempty := by
    obtain ⟨j, hj⟩ := h0 (-(p i₀).2) (p i₀).1 (by rcases hi₀_ne with h | h; exact Or.inr h; exact Or.inl (neg_ne_zero.mpr h))
    refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩⟩
    dsimp [det2]; linarith
  have hSneg_ne : S_neg.Nonempty := by
    obtain ⟨j, hj⟩ := h0 (p i₀).2 (-(p i₀).1) (by rcases hi₀_ne with h | h; exact Or.inr (neg_ne_zero.mpr h); exact Or.inl h)
    refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩⟩
    dsimp [det2]; linarith
  -- Pick i₁ ∈ S_pos minimizing dot2 (p i₀) (p j) / det2 (p i₀) (p j)
  obtain ⟨i₁, hi₁_mem, hi₁_min⟩ :=
    Finset.exists_min_image S_pos (fun j => dot2 (p i₀) (p j) / det2 (p i₀) (p j)) hSpos_ne
  have hi₁_det : 0 < det2 (p i₀) (p i₁) := (Finset.mem_filter.mp hi₁_mem).2
  -- Pick i₂ ∈ S_neg minimizing dot2 (p i₀) (p j) / det2 (p j) (p i₀)
  obtain ⟨i₂, hi₂_mem, hi₂_min⟩ :=
    Finset.exists_min_image S_neg (fun j => dot2 (p i₀) (p j) / det2 (p j) (p i₀)) hSneg_ne
  have hi₂_det : 0 < det2 (p i₂) (p i₀) := (Finset.mem_filter.mp hi₂_mem).2
  -- Lagrange identity gives: ∀ j ∈ S_pos, det2 (p i₁) (p j) ≤ 0, and ∀ j ∈ S_neg, det2 (p j) (p i₂) ≤ 0
  have hi₁_ext : ∀ j : Fin m, 0 < det2 (p i₀) (p j) → det2 (p i₁) (p j) ≤ 0 := by
    intro j hj
    have hle := hi₁_min j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
    rw [div_le_div_iff₀ hi₁_det hj] at hle
    have hlag : dot2 (p i₀) (p i₁) * det2 (p i₀) (p j) - dot2 (p i₀) (p j) * det2 (p i₀) (p i₁) =
        dot2 (p i₀) (p i₀) * det2 (p i₁) (p j) := by dsimp [dot2, det2]; ring
    nlinarith
  have hi₂_ext : ∀ j : Fin m, 0 < det2 (p j) (p i₀) → det2 (p j) (p i₂) ≤ 0 := by
    intro j hj
    have hle := hi₂_min j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
    rw [div_le_div_iff₀ hi₂_det hj] at hle
    have hlag : dot2 (p i₀) (p i₂) * det2 (p j) (p i₀) - dot2 (p i₀) (p j) * det2 (p i₂) (p i₀) =
        dot2 (p i₀) (p i₀) * det2 (p j) (p i₂) := by dsimp [dot2, det2]; ring
    nlinarith
  -- Case split on det2 (p i₁) (p i₂)
  rcases lt_trichotomy (0 : ℚ) (det2 (p i₁) (p i₂)) with hgt | heq | hlt
  · exact Or.inl ⟨i₀, i₁, i₂, hi₁_det, hgt, hi₂_det⟩
  · -- det2 (p i₁) (p i₂) = 0: pick i₃ with det2 (p i₁) (p i₃) > 0
    have hi₁_ne : (p i₁).1 ≠ 0 ∨ (p i₁).2 ≠ 0 := by
      by_contra h; push Not at h; simp [det2, h.1, h.2] at hi₁_det
    obtain ⟨i₃, hi₃_pos⟩ := h0 (-(p i₁).2) (p i₁).1
      (by rcases hi₁_ne with h | h; exact Or.inr h; exact Or.inl (neg_ne_zero.mpr h))
    have h13 : 0 < det2 (p i₁) (p i₃) := by dsimp [det2]; linarith
    -- Since det2 (p i₁) (p i₂) = 0, det2 (p i₀) (p i₁) > 0, det2 (p i₂) (p i₀) > 0, p i₂ = -c * p i₁ (c > 0)
    have h32 : 0 < det2 (p i₃) (p i₂) := by
      have hid : det2 (p i₀) (p i₁) * det2 (p i₃) (p i₂) =
          det2 (p i₂) (p i₀) * det2 (p i₁) (p i₃) + det2 (p i₀) (p i₃) * det2 (p i₁) (p i₂) := by
        dsimp [det2]; ring
      rw [← heq, mul_zero, add_zero] at hid
      nlinarith
    exact Or.inr ⟨i₀, i₁, i₃, i₂, hi₁_det, h13, h32, hi₂_det⟩
  · -- det2 (p i₁) (p i₂) < 0: use linear functional L(w) = det2 (p i₁) w + det2 w (p i₂)
    let uL : ℚ := -((p i₁).2 + (p i₂).2)
    let vL : ℚ := (p i₁).1 + (p i₂).1
    -- Note L(w) = det2 (p i₁) w + det2 w (p i₂) = (-(p i₁).2 + (p i₂).2) * w.1 + ((p i₁).1 - (p i₂).1) * w.2
    let u' : ℚ := (p i₂).2 - (p i₁).2
    let v' : ℚ := (p i₁).1 - (p i₂).1
    have huv_ne : u' ≠ 0 ∨ v' ≠ 0 := by
      by_contra h; push Not at h
      have h1 : (p i₁).1 = (p i₂).1 := by dsimp [v'] at h; linarith
      have h2 : (p i₁).2 = (p i₂).2 := by dsimp [u'] at h; linarith
      have : det2 (p i₁) (p i₂) = 0 := by dsimp [det2]; rw [h1, h2]; ring
      linarith
    obtain ⟨i₃, hi₃_L⟩ := h0 u' v' huv_ne
    have hL_eq : ∀ w : ℚ × ℚ, u' * w.1 + v' * w.2 = det2 (p i₁) w + det2 w (p i₂) := by
      intro w; dsimp [u', v', det2]; ring
    rw [hL_eq (p i₃)] at hi₃_L
    -- Show det2 (p i₀) (p i₃) = 0 and dot2 (p i₀) (p i₃) < 0!
    have hnot_pos : ¬ 0 < det2 (p i₀) (p i₃) := by
      intro hp
      have h13 : det2 (p i₁) (p i₃) ≤ 0 := hi₁_ext i₃ hp
      have h32 : det2 (p i₃) (p i₂) < 0 := by
        have hid : det2 (p i₀) (p i₁) * det2 (p i₃) (p i₂) =
            det2 (p i₀) (p i₃) * det2 (p i₁) (p i₂) + det2 (p i₁) (p i₃) * det2 (p i₂) (p i₀) := by
          dsimp [det2]; ring
        nlinarith
      linarith
    have hnot_neg : ¬ 0 < det2 (p i₃) (p i₀) := by
      intro hn
      have h32 : det2 (p i₃) (p i₂) ≤ 0 := hi₂_ext i₃ hn
      have h13 : det2 (p i₁) (p i₃) < 0 := by
        have hid : det2 (p i₂) (p i₀) * det2 (p i₁) (p i₃) =
            det2 (p i₃) (p i₀) * det2 (p i₁) (p i₂) + det2 (p i₃) (p i₂) * det2 (p i₀) (p i₁) := by
          dsimp [det2]; ring
        nlinarith
      linarith
    have h03_zero : det2 (p i₀) (p i₃) = 0 := by
      have hswap : det2 (p i₃) (p i₀) = -det2 (p i₀) (p i₃) := by dsimp [det2]; ring
      linarith
    have hdot_neg : dot2 (p i₀) (p i₃) < 0 := by
      have hid1 : dot2 (p i₀) (p i₀) * det2 (p i₁) (p i₃) =
          dot2 (p i₀) (p i₃) * det2 (p i₁) (p i₀) + dot2 (p i₀) (p i₁) * det2 (p i₀) (p i₃) := by
        dsimp [dot2, det2]; ring
      have hid2 : dot2 (p i₀) (p i₀) * det2 (p i₃) (p i₂) =
          dot2 (p i₀) (p i₃) * det2 (p i₀) (p i₂) - dot2 (p i₀) (p i₂) * det2 (p i₀) (p i₃) := by
        dsimp [dot2, det2]; ring
      rw [h03_zero, mul_zero, add_zero] at hid1
      rw [h03_zero, mul_zero, sub_zero] at hid2
      have h10 : det2 (p i₁) (p i₀) = -det2 (p i₀) (p i₁) := by dsimp [det2]; ring
      have h02 : det2 (p i₀) (p i₂) = -det2 (p i₂) (p i₀) := by dsimp [det2]; ring
      rw [h10] at hid1; rw [h02] at hid2
      nlinarith
    have h13 : 0 < det2 (p i₁) (p i₃) := by
      have hid : dot2 (p i₀) (p i₀) * det2 (p i₁) (p i₃) =
          dot2 (p i₀) (p i₃) * (-det2 (p i₀) (p i₁)) + dot2 (p i₀) (p i₁) * det2 (p i₀) (p i₃) := by
        dsimp [dot2, det2]; ring
      rw [h03_zero, mul_zero, add_zero] at hid; nlinarith
    have h32 : 0 < det2 (p i₃) (p i₂) := by
      have hid : dot2 (p i₀) (p i₀) * det2 (p i₃) (p i₂) =
          dot2 (p i₀) (p i₃) * (-det2 (p i₂) (p i₀)) - dot2 (p i₀) (p i₂) * det2 (p i₀) (p i₃) := by
        dsimp [dot2, det2]; ring
      rw [h03_zero, mul_zero, sub_zero] at hid; nlinarith
    exact Or.inr ⟨i₀, i₁, i₃, i₂, hi₁_det, h13, h32, hi₂_det⟩

/-! ### Part 5: Master Euclidean Descent Theorem (`box_descent_has_triangle`) -/

private lemma box_descent_has_triangle {m : ℕ} :
    ∀ (N : ℕ) (u v : ℤ) (q : Fin m → ℚ × ℚ),
      0 < u → 0 < v → (u + v).toNat ≤ N →
      SlabFree q →
      (∀ j, (u : ℚ) * ((q j).1 - 1) + (v : ℚ) * ((q j).2 - 1) ≤ 0) →
      (∀ j, 1 < (q j).1 → 0 ≤ (q j).2 ∧ (q j).2 < 1) →
      (∀ j, 1 < (q j).2 → 0 ≤ (q j).1 ∧ (q j).1 < 1) →
      (∀ j, (q j).1 < 0 → (q j).2 < 1) →
      (∀ j, (q j).2 < 0 → (q j).1 < 1) →
      (∃ j₁, 1 < (q j₁).1) →
      (∃ j₂, 1 < (q j₂).2) →
      ∃ i₀ i₁ i₂ : Fin m, SlabFree ![q i₀, q i₁, q i₂] := by
  intro N
  induction N with
  | zero =>
    intro u v _ hu hv hN; omega
  | succ N ih =>
    intro u v q hu hv hN hsf hH1 hH2a hH2b hH2c hH2d ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩
    have hj₁_y := hH2a j₁ hj₁
    have hj₂_x := hH2b j₂ hj₂
    -- Case 1: ∃ j₃ with (q j₃).1 + (q j₃).2 < 1 → {j₁, j₂, j₃} is slab-free!
    by_cases hex3 : ∃ j₃ : Fin m, (q j₃).1 + (q j₃).2 < 1
    · obtain ⟨j₃, hj₃⟩ := hex3
      refine ⟨j₁, j₂, j₃, ?_⟩
      intro y₁ y₂ k hy
      -- Normalize WLOG y₁ > 0, or y₁ = 0 ∧ y₂ > 0
      suffices hpos : ∀ (a b c : ℤ), (0 < a ∨ (a = 0 ∧ 0 < b)) →
          ∃ t : Fin 3, (a : ℚ) * (![q j₁, q j₂, q j₃] t).1 + (b : ℚ) * (![q j₁, q j₂, q j₃] t).2 < (c : ℚ) ∨
            ((c : ℚ) + 1) < (a : ℚ) * (![q j₁, q j₂, q j₃] t).1 + (b : ℚ) * (![q j₁, q j₂, q j₃] t).2 by
        by_cases h1 : 0 < y₁
        · exact hpos y₁ y₂ k (Or.inl h1)
        · by_cases h10 : y₁ = 0
          · have h2ne : y₂ ≠ 0 := hy.resolve_left (not_not.mpr h10)
            by_cases h2 : 0 < y₂
            · exact hpos y₁ y₂ k (Or.inr ⟨h10, h2⟩)
            · obtain ⟨t, ht⟩ := hpos 0 (-y₂) (-k - 1) (Or.inr ⟨rfl, by omega⟩)
              refine ⟨t, ?_⟩
              subst h10; simp only [Int.cast_zero, zero_mul, zero_add] at ht ⊢
              push_cast at ht
              rcases ht with hlt | hgt
              · right; linarith
              · left; linarith
          · have h1neg : 0 < -y₁ := by omega
            obtain ⟨t, ht⟩ := hpos (-y₁) (-y₂) (-k - 1) (Or.inl h1neg)
            refine ⟨t, ?_⟩
            push_cast at ht
            rcases ht with hlt | hgt
            · right; linarith
            · left; linarith
      intro a b c hab
      rcases hab with ha | ⟨rfl, hb⟩
      · -- a > 0
        rcases lt_trichotomy b 0 with hb_neg | rfl | hb_pos
        · -- a > 0, b < 0: {j₁, j₂} straddles integer a + b!
          have h1 : (a : ℚ) + (b : ℚ) < (a : ℚ) * (q j₁).1 + (b : ℚ) * (q j₁).2 := by
            have haQ : (0 : ℚ) < (a : ℚ) := by exact_mod_cast ha
            have hbQ : (b : ℚ) < 0 := by exact_mod_cast hb_neg
            nlinarith
          have h2 : (a : ℚ) * (q j₂).1 + (b : ℚ) * (q j₂).2 < (a : ℚ) + (b : ℚ) := by
            have haQ : (0 : ℚ) < (a : ℚ) := by exact_mod_cast ha
            have hbQ : (b : ℚ) < 0 := by exact_mod_cast hb_neg
            nlinarith
          by_cases hc : c + 1 ≤ a + b
          · refine ⟨0, Or.inr ?_⟩
            have : (c : ℚ) + 1 ≤ (a : ℚ) + (b : ℚ) := by exact_mod_cast hc
            simp; linarith
          · refine ⟨1, Or.inl ?_⟩
            have : (a : ℚ) + (b : ℚ) ≤ (c : ℚ) := by exact_mod_cast (show a + b ≤ c by omega)
            simp; linarith
        · -- a > 0, b = 0: {j₁, j₂} straddles integer a!
          have haQ : (0 : ℚ) < (a : ℚ) := by exact_mod_cast ha
          have h1 : (a : ℚ) < (a : ℚ) * (q j₁).1 := by nlinarith
          have h2 : (a : ℚ) * (q j₂).1 < (a : ℚ) := by nlinarith
          by_cases hc : c + 1 ≤ a
          · refine ⟨0, Or.inr ?_⟩
            have : (c : ℚ) + 1 ≤ (a : ℚ) := by exact_mod_cast hc
            simp; linarith
          · refine ⟨1, Or.inl ?_⟩
            have : (a : ℚ) ≤ (c : ℚ) := by exact_mod_cast (show a ≤ c by omega)
            simp; linarith
        · -- a > 0, b > 0: j₁ gives > a, j₂ gives > b, j₃ gives < max(a, b)!
          have haQ : (0 : ℚ) < (a : ℚ) := by exact_mod_cast ha
          have hbQ : (0 : ℚ) < (b : ℚ) := by exact_mod_cast hb_pos
          have h1 : (a : ℚ) < (a : ℚ) * (q j₁).1 + (b : ℚ) * (q j₁).2 := by nlinarith
          have h2 : (b : ℚ) < (a : ℚ) * (q j₂).1 + (b : ℚ) * (q j₂).2 := by nlinarith
          have h3 : (a : ℚ) * (q j₃).1 + (b : ℚ) * (q j₃).2 < ((max a b : ℤ) : ℚ) := by
            have h3x : (q j₃).1 < 1 := by
              by_contra hge; push Not at hge
              have hy_neg : (q j₃).2 < 0 := by linarith
              linarith [hH2d j₃ hy_neg]
            have h3y : (q j₃).2 < 1 := by
              by_contra hge; push Not at hge
              have hx_neg : (q j₃).1 < 0 := by linarith
              linarith [hH2c j₃ hx_neg]
            have hma : (a : ℚ) ≤ ((max a b : ℤ) : ℚ) := by exact_mod_cast le_max_left a b
            have hmb : (b : ℚ) ≤ ((max a b : ℤ) : ℚ) := by exact_mod_cast le_max_right a b
            by_cases hx0 : (q j₃).1 ≤ 0
            · nlinarith
            · by_cases hy0 : (q j₃).2 ≤ 0
              · nlinarith
              · push Not at hx0 hy0; nlinarith
          by_cases hc : c + 1 ≤ max a b
          · rcases le_total a b with hab_le | hba_le
            · refine ⟨1, Or.inr ?_⟩
              have : (c : ℚ) + 1 ≤ (b : ℚ) := by exact_mod_cast (by rw [max_eq_right hab_le] at hc; exact hc)
              simp; linarith
            · refine ⟨0, Or.inr ?_⟩
              have : (c : ℚ) + 1 ≤ (a : ℚ) := by exact_mod_cast (by rw [max_eq_left hba_le] at hc; exact hc)
              simp; linarith
          · refine ⟨2, Or.inl ?_⟩
            have : ((max a b : ℤ) : ℚ) ≤ (c : ℚ) := by exact_mod_cast (show max a b ≤ c by omega)
            simp; linarith
      · -- a = 0, b > 0: {j₁, j₂} straddles integer b!
        have hbQ : (0 : ℚ) < (b : ℚ) := by exact_mod_cast hb
        have h1 : (b : ℚ) * (q j₁).2 < (b : ℚ) := by nlinarith
        have h2 : (b : ℚ) < (b : ℚ) * (q j₂).2 := by nlinarith
        by_cases hc : c + 1 ≤ b
        · refine ⟨1, Or.inr ?_⟩
          have : (c : ℚ) + 1 ≤ (b : ℚ) := by exact_mod_cast hc
          simp; linarith
        · refine ⟨0, Or.inl ?_⟩
          have : (b : ℚ) ≤ (c : ℚ) := by exact_mod_cast (show b ≤ c by omega)
          simp; linarith
    · -- Case 2: ∀ j, 1 ≤ (q j).1 + (q j).2!
      push Not at hex3
      -- Since q is SlabFree, not all in [1, 2] for x + y → ∃ j*, (q j*).1 + (q j*).2 > 2
      obtain ⟨j_star, hj_star⟩ := hsf 1 1 1 (Or.inl one_ne_zero)
      have hstar : 2 < (q j_star).1 + (q j_star).2 := by
        have hge := hex3 j_star
        rcases hj_star with hlt | hgt
        · simp at hlt; linarith
        · norm_num at hgt; linarith
      have huv_ne : u ≠ v := by
        intro heq
        have h1 := hH1 j_star; rw [heq] at h1
        have hvQ : (0 : ℚ) < (v : ℚ) := by exact_mod_cast hv
        nlinarith
      rcases lt_or_gt_of_ne huv_ne with huv | hvu
      · -- u < v: apply shear T(x, y) = (x + y - 1, y) and (u, v) ↦ (u, v - u)!
        let T : AffMap2 := { a := 1, b := 1, c := 0, d := 1, t₁ := -1, t₂ := 0, hdet := by norm_num }
        let q' : Fin m → ℚ × ℚ := fun j => T.apply (q j)
        have hq'_eq : ∀ j, q' j = ((q j).1 + (q j).2 - 1, (q j).2) := by
          intro j; simp [q', T, AffMap2.apply]; ring
        have hsf' : SlabFree q' := slabFree_of_affMap2 T q hsf
        have huQ : (0 : ℚ) < (u : ℚ) := by exact_mod_cast hu
        have hvQ : (0 : ℚ) < (v : ℚ) := by exact_mod_cast hv
        have huvQ : (u : ℚ) < (v : ℚ) := by exact_mod_cast huv
        obtain ⟨i₀, i₁, i₂, htri'⟩ := ih u (v - u) q' hu (by omega) (by omega) hsf'
          (fun j => by rw [hq'_eq]; push_cast; linarith [hH1 j])
          (fun j hx => by
            rw [hq'_eq] at hx ⊢
            have hy_lt1 : (q j).2 < 1 := by
              have := hH1 j; nlinarith
            have hx_gt1 : 1 < (q j).1 := by linarith
            exact ⟨(hH2a j hx_gt1).1, hy_lt1⟩)
          (fun j hy => by
            rw [hq'_eq] at hy ⊢
            have hx_lt1 : (q j).1 + (q j).2 - 1 < 1 := by
              have := hH1 j; nlinarith
            have hx_nn : 0 ≤ (q j).1 + (q j).2 - 1 := by linarith [hex3 j]
            exact ⟨hx_nn, hx_lt1⟩)
          (fun j hx => by rw [hq'_eq] at hx; linarith [hex3 j])
          (fun j hy => by
            rw [hq'_eq] at hy ⊢
            have hx1 := hH2d j hy; linarith)
          ⟨j_star, by rw [hq'_eq]; linarith⟩
          ⟨j₂, by rw [hq'_eq]; exact hj₂⟩
        refine ⟨i₀, i₁, i₂, (slabFree_affMap2_iff T ![q i₀, q i₁, q i₂]).mpr ?_⟩
        have hfun : (fun t : Fin 3 => T.apply (![q i₀, q i₁, q i₂] t)) = ![q' i₀, q' i₁, q' i₂] := by
          funext t; fin_cases t <;> rfl
        rw [hfun]; exact htri'
      · -- v < u: apply shear T(x, y) = (x, x + y - 1) and (u, v) ↦ (u - v, v)!
        let T : AffMap2 := { a := 1, b := 0, c := 1, d := 1, t₁ := 0, t₂ := -1, hdet := by norm_num }
        let q' : Fin m → ℚ × ℚ := fun j => T.apply (q j)
        have hq'_eq : ∀ j, q' j = ((q j).1, (q j).1 + (q j).2 - 1) := by
          intro j; simp [q', T, AffMap2.apply]; ring
        have hsf' : SlabFree q' := slabFree_of_affMap2 T q hsf
        have huQ : (0 : ℚ) < (u : ℚ) := by exact_mod_cast hu
        have hvQ : (0 : ℚ) < (v : ℚ) := by exact_mod_cast hv
        have hvuQ : (v : ℚ) < (u : ℚ) := by exact_mod_cast hvu
        obtain ⟨i₀, i₁, i₂, htri'⟩ := ih (u - v) v q' (by omega) hv (by omega) hsf'
          (fun j => by rw [hq'_eq]; push_cast; linarith [hH1 j])
          (fun j hx => by
            rw [hq'_eq] at hx ⊢
            have hy_lt1 : (q j).1 + (q j).2 - 1 < 1 := by
              have := hH1 j; nlinarith
            have hy_nn : 0 ≤ (q j).1 + (q j).2 - 1 := by linarith [hex3 j]
            exact ⟨hy_nn, hy_lt1⟩)
          (fun j hy => by
            rw [hq'_eq] at hy ⊢
            have hx_lt1 : (q j).1 < 1 := by
              have := hH1 j; nlinarith
            have hy_gt1 : 1 < (q j).2 := by linarith
            exact ⟨(hH2b j hy_gt1).1, hx_lt1⟩)
          (fun j hx => by
            rw [hq'_eq] at hx ⊢
            have hy1 := hH2c j hx; linarith)
          (fun j hy => by rw [hq'_eq] at hy; linarith [hex3 j])
          ⟨j₁, by rw [hq'_eq]; exact hj₁⟩
          ⟨j_star, by rw [hq'_eq]; linarith⟩
        refine ⟨i₀, i₁, i₂, (slabFree_affMap2_iff T ![q i₀, q i₁, q i₂]).mpr ?_⟩
        have hfun : (fun t : Fin 3 => T.apply (![q i₀, q i₁, q i₂] t)) = ![q' i₀, q' i₁, q' i₂] := by
          funext t; fin_cases t <;> rfl
        rw [hfun]; exact htri'

/-! ### Part 6: Canonical Quad and Triangle Reductions to `box_descent_has_triangle` -/

private lemma box_descent_via_aff {m : ℕ} (T : AffMap2) (u v : ℤ) (q : Fin m → ℚ × ℚ)
    (hu : 0 < u) (hv : 0 < v) (hsf : SlabFree q)
    (hH1 : ∀ j, (u : ℚ) * ((T.apply (q j)).1 - 1) + (v : ℚ) * ((T.apply (q j)).2 - 1) ≤ 0)
    (hH2a : ∀ j, 1 < (T.apply (q j)).1 → 0 ≤ (T.apply (q j)).2 ∧ (T.apply (q j)).2 < 1)
    (hH2b : ∀ j, 1 < (T.apply (q j)).2 → 0 ≤ (T.apply (q j)).1 ∧ (T.apply (q j)).1 < 1)
    (hH2c : ∀ j, (T.apply (q j)).1 < 0 → (T.apply (q j)).2 < 1)
    (hH2d : ∀ j, (T.apply (q j)).2 < 0 → (T.apply (q j)).1 < 1)
    (hH3a : ∃ j₁, 1 < (T.apply (q j₁)).1)
    (hH3b : ∃ j₂, 1 < (T.apply (q j₂)).2) :
    ∃ i₀ i₁ i₂ : Fin m, SlabFree ![q i₀, q i₁, q i₂] := by
  obtain ⟨i₀, i₁, i₂, htri⟩ := box_descent_has_triangle (u + v).toNat u v (fun j => T.apply (q j))
    hu hv le_rfl (slabFree_of_affMap2 T q hsf) hH1 hH2a hH2b hH2c hH2d hH3a hH3b
  refine ⟨i₀, i₁, i₂, (slabFree_affMap2_iff T ![q i₀, q i₁, q i₂]).mpr ?_⟩
  have hfun : (fun t : Fin 3 => T.apply (![q i₀, q i₁, q i₂] t)) = ![T.apply (q i₀), T.apply (q i₁), T.apply (q i₂)] := by
    funext t; fin_cases t <;> rfl
  rw [hfun]; exact htri

private lemma quad_case_has_triangle {m : ℕ} (q : Fin m → ℚ × ℚ) (hsf : SlabFree q)
    (a₀ b₀ a₁ b₁ u v a₃ b₃ : ℤ)
    (ha₀ : 0 < a₀) (hb₀ : 0 < b₀) (ha₁ : 0 < a₁) (hb₁ : 0 < b₁)
    (hu : 0 < u) (hv : 0 < v) (ha₃ : 0 < a₃) (hb₃ : 0 < b₃)
    (hE0 : ∀ j, 0 ≤ (a₀ : ℚ) * (q j).1 + (b₀ : ℚ) * (q j).2)
    (hE1 : ∀ j, (a₁ : ℚ) * ((q j).1 - 1) - (b₁ : ℚ) * (q j).2 ≤ 0)
    (hE2 : ∀ j, (u : ℚ) * ((q j).1 - 1) + (v : ℚ) * ((q j).2 - 1) ≤ 0)
    (hE3 : ∀ j, -(a₃ : ℚ) * (q j).1 + (b₃ : ℚ) * ((q j).2 - 1) ≤ 0) :
    ∃ i₀ i₁ i₂ : Fin m, SlabFree ![q i₀, q i₁, q i₂] := by
  have ha₀Q : (0 : ℚ) < (a₀ : ℚ) := by exact_mod_cast ha₀
  have hb₀Q : (0 : ℚ) < (b₀ : ℚ) := by exact_mod_cast hb₀
  have ha₁Q : (0 : ℚ) < (a₁ : ℚ) := by exact_mod_cast ha₁
  have hb₁Q : (0 : ℚ) < (b₁ : ℚ) := by exact_mod_cast hb₁
  have huQ : (0 : ℚ) < (u : ℚ) := by exact_mod_cast hu
  have hvQ : (0 : ℚ) < (v : ℚ) := by exact_mod_cast hv
  have ha₃Q : (0 : ℚ) < (a₃ : ℚ) := by exact_mod_cast ha₃
  have hb₃Q : (0 : ℚ) < (b₃ : ℚ) := by exact_mod_cast hb₃
  -- Since SlabFree q, ∃ j with x < 0 ∨ x > 1, and ∃ j with y < 0 ∨ y > 1
  have hex_x : (∃ j, 1 < (q j).1) ∨ (∃ j, (q j).1 < 0) := by
    obtain ⟨j, hj⟩ := hsf 1 0 0 (Or.inl one_ne_zero)
    simp at hj; rcases hj with h | h; exact Or.inr ⟨j, h⟩; exact Or.inl ⟨j, h⟩
  have hex_y : (∃ j, 1 < (q j).2) ∨ (∃ j, (q j).2 < 0) := by
    obtain ⟨j, hj⟩ := hsf 0 1 0 (Or.inr one_ne_zero)
    simp at hj; rcases hj with h | h; exact Or.inr ⟨j, h⟩; exact Or.inl ⟨j, h⟩
  rcases hex_x with hx1 | hx0 <;> rcases hex_y with hy1 | hy0
  · -- x > 1, y > 1: identity
    exact box_descent_has_triangle (u + v).toNat u v q hu hv le_rfl hsf hE2
      (fun j hx => ⟨by nlinarith [hE1 j], by nlinarith [hE2 j]⟩)
      (fun j hy => ⟨by nlinarith [hE3 j], by nlinarith [hE2 j]⟩)
      (fun j hx => by nlinarith [hE3 j])
      (fun j hy => by nlinarith [hE1 j])
      hx1 hy1
  · -- x > 1, y < 0: flip y ↦ 1 - y
    let T : AffMap2 := { a := 1, b := 0, c := 0, d := -1, t₁ := 0, t₂ := 1, hdet := by norm_num }
    refine box_descent_via_aff T a₁ b₁ q ha₁ hb₁ hsf
      (fun j => by simp [T, AffMap2.apply]; linarith [hE1 j])
      (fun j hx => by simp [T, AffMap2.apply] at hx ⊢; exact ⟨by nlinarith [hE2 j], by nlinarith [hE1 j]⟩)
      (fun j hy => by simp [T, AffMap2.apply] at hy ⊢; exact ⟨by nlinarith [hE0 j], by nlinarith [hE1 j]⟩)
      (fun j hx => by simp [T, AffMap2.apply] at hx ⊢; nlinarith [hE0 j])
      (fun j hy => by simp [T, AffMap2.apply] at hy ⊢; nlinarith [hE2 j])
      (by obtain ⟨j, hj⟩ := hx1; exact ⟨j, by simp [T, AffMap2.apply]; exact hj⟩)
      (by obtain ⟨j, hj⟩ := hy0; exact ⟨j, by simp [T, AffMap2.apply]; linarith⟩)
  · -- x < 0, y > 1: flip x ↦ 1 - x
    let T : AffMap2 := { a := -1, b := 0, c := 0, d := 1, t₁ := 1, t₂ := 0, hdet := by norm_num }
    refine box_descent_via_aff T a₃ b₃ q ha₃ hb₃ hsf
      (fun j => by simp [T, AffMap2.apply]; linarith [hE3 j])
      (fun j hx => by simp [T, AffMap2.apply] at hx ⊢; exact ⟨by nlinarith [hE0 j], by nlinarith [hE3 j]⟩)
      (fun j hy => by simp [T, AffMap2.apply] at hy ⊢; exact ⟨by nlinarith [hE2 j], by nlinarith [hE3 j]⟩)
      (fun j hx => by simp [T, AffMap2.apply] at hx ⊢; nlinarith [hE2 j])
      (fun j hy => by simp [T, AffMap2.apply] at hy ⊢; nlinarith [hE0 j])
      (by obtain ⟨j, hj⟩ := hx0; exact ⟨j, by simp [T, AffMap2.apply]; linarith⟩)
      (by obtain ⟨j, hj⟩ := hy1; exact ⟨j, by simp [T, AffMap2.apply]; exact hj⟩)
  · -- x < 0, y < 0: flip (x, y) ↦ (1 - x, 1 - y)
    let T : AffMap2 := { a := -1, b := 0, c := 0, d := -1, t₁ := 1, t₂ := 1, hdet := by norm_num }
    refine box_descent_via_aff T a₀ b₀ q ha₀ hb₀ hsf
      (fun j => by simp [T, AffMap2.apply]; linarith [hE0 j])
      (fun j hx => by simp [T, AffMap2.apply] at hx ⊢; exact ⟨by nlinarith [hE3 j], by nlinarith [hE0 j]⟩)
      (fun j hy => by simp [T, AffMap2.apply] at hy ⊢; exact ⟨by nlinarith [hE1 j], by nlinarith [hE0 j]⟩)
      (fun j hx => by simp [T, AffMap2.apply] at hx ⊢; nlinarith [hE1 j])
      (fun j hy => by simp [T, AffMap2.apply] at hy ⊢; nlinarith [hE3 j])
      (by obtain ⟨j, hj⟩ := hx0; exact ⟨j, by simp [T, AffMap2.apply]; linarith⟩)
      (by obtain ⟨j, hj⟩ := hy0; exact ⟨j, by simp [T, AffMap2.apply]; linarith⟩)

/-- Helper for Type-2 triangle with `y ≤ 1`, `u0*x + v0*y ≥ 0`, `u1*(x-1) + v1*y ≤ 0` (`v1 ≤ 0`). -/
private lemma tri_y_le_1 {m : ℕ} (q : Fin m → ℚ × ℚ) (hsf : SlabFree q)
    (u₀ v₀ u₁ v₁ : ℤ) (hu₀ : 0 < u₀) (hv₀ : 0 < v₀) (hu₁ : 0 < u₁) (hv₁ : v₁ ≤ 0)
    (hE0 : ∀ j, 0 ≤ (u₀ : ℚ) * (q j).1 + (v₀ : ℚ) * (q j).2)
    (hE1 : ∀ j, (u₁ : ℚ) * ((q j).1 - 1) + (v₁ : ℚ) * (q j).2 ≤ 0)
    (hy1 : ∀ j, (q j).2 ≤ 1) :
    ∃ i₀ i₁ i₂ : Fin m, SlabFree ![q i₀, q i₁, q i₂] := by
  have hu₀Q : (0 : ℚ) < (u₀ : ℚ) := by exact_mod_cast hu₀
  have hv₀Q : (0 : ℚ) < (v₀ : ℚ) := by exact_mod_cast hv₀
  have hu₁Q : (0 : ℚ) < (u₁ : ℚ) := by exact_mod_cast hu₁
  have hv₁Q : (v₁ : ℚ) ≤ 0 := by exact_mod_cast hv₁
  -- Since y ≤ 1 and SlabFree, ∃ j₂ with y < 0
  have hex_y0 : ∃ j₂, (q j₂).2 < 0 := by
    obtain ⟨j, hj⟩ := hsf 0 1 0 (Or.inr one_ne_zero)
    simp at hj; rcases hj with h | h; exact ⟨j, h⟩; linarith [hy1 j]
  -- Since SlabFree, ∃ j with x > 1 ∨ x < 0
  by_cases hex_x1 : ∃ j₁, 1 < (q j₁).1
  · -- Must have v₁ < 0 (since if v₁ = 0 then x ≤ 1)!
    have hv₁_neg : v₁ < 0 := by
      obtain ⟨j₁, hj₁⟩ := hex_x1
      have := hE1 j₁
      by_contra hge; push Not at hge
      have hv10 : v₁ = 0 := by omega
      rw [hv10] at this; simp at this; nlinarith
    have hv₁_negQ : (0 : ℚ) < (-v₁ : ℚ) := by exact_mod_cast (show 0 < -v₁ by omega)
    -- Flip y ↦ 1 - y!
    let T : AffMap2 := { a := 1, b := 0, c := 0, d := -1, t₁ := 0, t₂ := 1, hdet := by norm_num }
    refine box_descent_via_aff T u₁ (-v₁) q hu₁ (by omega) hsf
      (fun j => by simp [T, AffMap2.apply]; linarith [hE1 j])
      (fun j hx => by simp [T, AffMap2.apply] at hx ⊢; exact ⟨by linarith [hy1 j], by nlinarith [hE1 j]⟩)
      (fun j hy => by simp [T, AffMap2.apply] at hy ⊢; exact ⟨by nlinarith [hE0 j], by nlinarith [hE1 j]⟩)
      (fun j hx => by simp [T, AffMap2.apply] at hx ⊢; nlinarith [hE0 j])
      (fun j hy => by simp [T, AffMap2.apply] at hy ⊢; linarith [hy1 j])
      (by obtain ⟨j, hj⟩ := hex_x1; exact ⟨j, by simp [T, AffMap2.apply]; exact hj⟩)
      (by obtain ⟨j, hj⟩ := hex_y0; exact ⟨j, by simp [T, AffMap2.apply]; linarith⟩)
  · -- All x ≤ 1! Since SlabFree, ∃ j₁ with x < 0!
    push Not at hex_x1
    have hex_x0 : ∃ j₁, (q j₁).1 < 0 := by
      obtain ⟨j, hj⟩ := hsf 1 0 0 (Or.inl one_ne_zero)
      simp at hj; rcases hj with h | h; exact ⟨j, h⟩; linarith [hex_x1 j]
    -- Flip (x, y) ↦ (1 - x, 1 - y)!
    let T : AffMap2 := { a := -1, b := 0, c := 0, d := -1, t₁ := 1, t₂ := 1, hdet := by norm_num }
    refine box_descent_via_aff T u₀ v₀ q hu₀ hv₀ hsf
      (fun j => by simp [T, AffMap2.apply]; linarith [hE0 j])
      (fun j hx => by simp [T, AffMap2.apply] at hx ⊢; exact ⟨by linarith [hy1 j], by nlinarith [hE0 j]⟩)
      (fun j hy => by simp [T, AffMap2.apply] at hy ⊢; exact ⟨by linarith [hex_x1 j], by nlinarith [hE0 j]⟩)
      (fun j hx => by simp [T, AffMap2.apply] at hx ⊢; linarith [hex_x1 j])
      (fun j hy => by simp [T, AffMap2.apply] at hy ⊢; linarith [hy1 j])
      (by obtain ⟨j, hj⟩ := hex_x0; exact ⟨j, by simp [T, AffMap2.apply]; linarith⟩)
      (by obtain ⟨j, hj⟩ := hex_y0; exact ⟨j, by simp [T, AffMap2.apply]; linarith⟩)

private lemma tri_case_ordered {m : ℕ} (q : Fin m → ℚ × ℚ) (hsf : SlabFree q)
    (u₀ v₀ u₁ v₁ u₂ v₂ : ℤ)
    (hu₀ : 0 < u₀) (hv₀ : 0 < v₀) (huv₀ : v₀ ≤ u₀)
    (hu₁ : 0 < u₁) (hv₁u₁ : v₁ < u₁) (hv₂ : 0 < v₂) (hu₂v₂ : u₂ < v₂)
    (h11 : 0 ≤ v₁ ∨ 0 ≤ u₂)
    (h1m1 : u₀ ≤ v₀ ∨ v₁ ≤ 0)
    (hE0 : ∀ j, 0 ≤ (u₀ : ℚ) * (q j).1 + (v₀ : ℚ) * (q j).2)
    (hE1 : ∀ j, (u₁ : ℚ) * ((q j).1 - 1) + (v₁ : ℚ) * (q j).2 ≤ 0)
    (hE2 : ∀ j, (u₂ : ℚ) * (q j).1 + (v₂ : ℚ) * ((q j).2 - 1) ≤ 0) :
    ∃ i₀ i₁ i₂ : Fin m, SlabFree ![q i₀, q i₁, q i₂] := by
  have hu₀Q : (0 : ℚ) < (u₀ : ℚ) := by exact_mod_cast hu₀
  have hv₀Q : (0 : ℚ) < (v₀ : ℚ) := by exact_mod_cast hv₀
  have hu₁Q : (0 : ℚ) < (u₁ : ℚ) := by exact_mod_cast hu₁
  have hv₂Q : (0 : ℚ) < (v₂ : ℚ) := by exact_mod_cast hv₂
  by_cases hv1_0 : v₁ = 0 ∧ u₂ < 0
  · -- Swap x ↔ y reduces to `tri_y_le_1`!
    let Tsw : AffMap2 := { a := 0, b := 1, c := 1, d := 0, t₁ := 0, t₂ := 0, hdet := by norm_num }
    let q' := fun j => Tsw.apply (q j)
    have hq'_eq : ∀ j, q' j = ((q j).2, (q j).1) := fun j => by simp [q', Tsw, AffMap2.apply]
    obtain ⟨i₀, i₁, i₂, htri⟩ := tri_y_le_1 q' (slabFree_of_affMap2 Tsw q hsf)
      v₀ u₀ v₂ u₂ hv₀ hu₀ hv₂ (le_of_lt hv1_0.2)
      (fun j => by rw [hq'_eq]; linarith [hE0 j])
      (fun j => by rw [hq'_eq]; linarith [hE2 j])
      (fun j => by
        rw [hq'_eq]; have h1 := hE1 j; rw [hv1_0.1] at h1; simp at h1; nlinarith)
    refine ⟨i₀, i₁, i₂, (slabFree_affMap2_iff Tsw ![q i₀, q i₁, q i₂]).mpr ?_⟩
    have hfun : (fun t : Fin 3 => Tsw.apply (![q i₀, q i₁, q i₂] t)) = ![q' i₀, q' i₁, q' i₂] := by
      funext t; fin_cases t <;> rfl
    rw [hfun]; exact htri
  · by_cases hv1_le : v₁ ≤ 0
    · have hu2_ge : 0 ≤ u₂ := by
        rcases h11 with h | h
        · have hv10 : v₁ = 0 := by omega
          by_contra hlt; push Not at hlt; exact hv1_0 ⟨hv10, hlt⟩
        · exact h
      by_cases hu2_pos : 0 < u₂
      · -- Map (x', y') = (x + y, y)
        let T1 : AffMap2 := { a := 1, b := 1, c := 0, d := 1, t₁ := 0, t₂ := 0, hdet := by norm_num }
        let q1 := fun j => T1.apply (q j)
        have hq1_eq : ∀ j, q1 j = ((q j).1 + (q j).2, (q j).2) := fun j => by simp [q1, T1, AffMap2.apply]
        by_cases hboth : (∃ j₁, 1 < (q1 j₁).1) ∧ (∃ j₂, 1 < (q1 j₂).2)
        · have hu2Q : (0 : ℚ) < (u₂ : ℚ) := by exact_mod_cast hu2_pos
          have hv2u2Q : (0 : ℚ) < ((v₂ - u₂ : ℤ) : ℚ) := by exact_mod_cast (show 0 < v₂ - u₂ by omega)
          have hu1v1Q : (0 : ℚ) < ((u₁ - v₁ : ℤ) : ℚ) := by exact_mod_cast (show 0 < u₁ - v₁ by omega)
          have hu0v0Q : (0 : ℚ) ≤ ((u₀ - v₀ : ℤ) : ℚ) := by exact_mod_cast (show 0 ≤ u₀ - v₀ by omega)
          refine box_descent_via_aff T1 u₂ (v₂ - u₂) q hu2_pos (by omega) hsf
            (fun j => by rw [show T1.apply (q j) = q1 j from rfl, hq1_eq]; push_cast; linarith [hE2 j])
            (fun j hx => by
              rw [show T1.apply (q j) = q1 j from rfl, hq1_eq] at hx ⊢
              have hE1' : (u₁ : ℚ) * ((q j).1 + (q j).2 - 1) - ((u₁ - v₁ : ℤ) : ℚ) * (q j).2 ≤ 0 := by
                push_cast; linarith [hE1 j]
              have hE2' : (u₂ : ℚ) * ((q j).1 + (q j).2 - 1) + ((v₂ - u₂ : ℤ) : ℚ) * ((q j).2 - 1) ≤ 0 := by
                push_cast; linarith [hE2 j]
              exact ⟨by nlinarith, by nlinarith⟩)
            (fun j hy => by
              rw [show T1.apply (q j) = q1 j from rfl, hq1_eq] at hy ⊢
              have hE0' : (u₀ : ℚ) * ((q j).1 + (q j).2) - ((u₀ - v₀ : ℤ) : ℚ) * (q j).2 ≥ 0 := by
                push_cast; linarith [hE0 j]
              have hE2' : (u₂ : ℚ) * ((q j).1 + (q j).2 - 1) + ((v₂ - u₂ : ℤ) : ℚ) * ((q j).2 - 1) ≤ 0 := by
                push_cast; linarith [hE2 j]
              exact ⟨by nlinarith, by nlinarith⟩)
            (fun j hx => by
              rw [show T1.apply (q j) = q1 j from rfl, hq1_eq] at hx ⊢
              have hE0' : (u₀ : ℚ) * ((q j).1 + (q j).2) - ((u₀ - v₀ : ℤ) : ℚ) * (q j).2 ≥ 0 := by
                push_cast; linarith [hE0 j]
              nlinarith)
            (fun j hy => by
              rw [show T1.apply (q j) = q1 j from rfl, hq1_eq] at hy ⊢
              have hE1' : (u₁ : ℚ) * ((q j).1 + (q j).2 - 1) - ((u₁ - v₁ : ℤ) : ℚ) * (q j).2 ≤ 0 := by
                push_cast; linarith [hE1 j]
              nlinarith)
            hboth.1 hboth.2
        · by_cases hx1 : ∃ j₁, 1 < (q1 j₁).1
          · -- ¬ ∃ j₂, 1 < (q j₂).2 → y ≤ 1 → `tri_y_le_1`!
            have hy1 : ∀ j, (q j).2 ≤ 1 := by
              intro j; by_contra hgt; push Not at hgt
              exact hboth ⟨hx1, ⟨j, by rw [hq1_eq]; exact hgt⟩⟩
            exact tri_y_le_1 q hsf u₀ v₀ u₁ v₁ hu₀ hv₀ hu₁ hv1_le hE0 hE1 hy1
          · -- All x + y ≤ 1! Map T2(x, y) = (1 - x - y, 1 - x)
            push Not at hx1
            have hxy_le : ∀ j, (q j).1 + (q j).2 ≤ 1 := fun j => by
              have := hx1 j; rw [hq1_eq] at this; exact this
            -- Must have u₀ > v₀ (if u₀ = v₀ then 0 ≤ x + y ≤ 1, contradicting SlabFree!)
            have hu0_gt_v0 : v₀ < u₀ := by
              by_contra hle; push Not at hle
              have heq : u₀ = v₀ := by omega
              obtain ⟨j, hj⟩ := hsf 1 1 0 (Or.inl one_ne_zero)
              simp at hj
              rcases hj with hlt | hgt
              · have := hE0 j; rw [heq] at this; nlinarith
              · linarith [hxy_le j]
            let T2 : AffMap2 := { a := -1, b := -1, c := -1, d := 0, t₁ := 1, t₂ := 1, hdet := by norm_num }
            have hT2_eq : ∀ j, T2.apply (q j) = (1 - (q j).1 - (q j).2, 1 - (q j).1) := fun j => by
              ext <;> (simp [T2, AffMap2.apply]; ring)
            have hT2_x_nn : ∀ j, 0 ≤ (T2.apply (q j)).1 := fun j => by rw [hT2_eq]; linarith [hxy_le j]
            have hsf2 := slabFree_of_affMap2 T2 q hsf
            have hex_X1 : ∃ j₁, 1 < (T2.apply (q j₁)).1 := by
              obtain ⟨j, hj⟩ := hsf2 1 0 0 (Or.inl one_ne_zero)
              simp at hj; rcases hj with h | h; linarith [hT2_x_nn j]; exact ⟨j, h⟩
            have hu0v0Q : (0 : ℚ) < ((u₀ - v₀ : ℤ) : ℚ) := by exact_mod_cast (show 0 < u₀ - v₀ by omega)
            have hv2u2Q : (0 : ℚ) < ((v₂ - u₂ : ℤ) : ℚ) := by exact_mod_cast (show 0 < v₂ - u₂ by omega)
            have hT2_E0 : ∀ j, (v₀ : ℚ) * ((T2.apply (q j)).1 - 1) + ((u₀ - v₀ : ℤ) : ℚ) * ((T2.apply (q j)).2 - 1) ≤ 0 := by
              intro j; rw [hT2_eq]; push_cast; linarith [hE0 j]
            have hT2_E2 : ∀ j, -(v₂ : ℚ) * (T2.apply (q j)).1 + ((v₂ - u₂ : ℤ) : ℚ) * ((T2.apply (q j)).2 - 1) ≤ 0 := by
              intro j; rw [hT2_eq]; push_cast; linarith [hE2 j]
            -- Since X ≥ 0 and E0 gives X > 1 ⇒ Y < 1, check if ∃ Y > 1 or all Y ≤ 1 (i.e. x ≥ 0)
            by_cases hex_Y1 : ∃ j₂, 1 < (T2.apply (q j₂)).2
            · refine box_descent_via_aff T2 v₀ (u₀ - v₀) q hv₀ (by omega) hsf hT2_E0
                (fun j hx => by
                  have hY_lt1 : (T2.apply (q j)).2 < 1 := by nlinarith [hT2_E0 j]
                  -- Wait: can Y < 0 when X > 1? Check: Y = 1 - x < 0 ⇒ x > 1, then E1: u₁(x-1) + v₁ y ≤ 0,
                  -- and X = 1 - x - y > 1 ⇒ x + y < 0 ⇒ y < -x < -1, so v₁ y ≥ 0 (since v₁ ≤ 0, y < 0),
                  -- hence u₁(x-1) + v₁ y > 0, CONTRADICTION!!
                  have hY_nn : 0 ≤ (T2.apply (q j)).2 := by
                    by_contra hneg; push Not at hneg
                    rw [hT2_eq] at hx hneg
                    have hx_gt1 : 1 < (q j).1 := by linarith
                    have hy_neg : (q j).2 < 0 := by linarith
                    have hv1Q : (v₁ : ℚ) ≤ 0 := by exact_mod_cast hv1_le
                    nlinarith [hE1 j]
                  exact ⟨hY_nn, hY_lt1⟩)
                (fun j hy => ⟨by nlinarith [hT2_E2 j], by nlinarith [hT2_E0 j]⟩)
                (fun j hx => by linarith [hT2_x_nn j])
                (fun j hy => by
                  -- Y < 0 ⇒ x > 1 ⇒ X < 1 (same E1 contradiction!)
                  by_contra hge; push Not at hge
                  rw [hT2_eq] at hge hy
                  have hx_gt1 : 1 < (q j).1 := by linarith
                  have hy_neg : (q j).2 < 0 := by linarith
                  have hv1Q : (v₁ : ℚ) ≤ 0 := by exact_mod_cast hv1_le
                  nlinarith [hE1 j])
                hex_X1 hex_Y1
            · -- All Y ≤ 1, i.e. all x ≥ 0! Since SlabFree, ∃ Y < 0 (i.e. x > 1), contradicting X ≥ 0 and E1? Wait:
              -- No! x > 1 with y ≤ 0 is possible if X = 1 - x - y ≤ 1!
              -- Wait: if Y ≤ 1 always, flip Y ↦ 1 - Y in T2, i.e. T3(x, y) = (1 - x - y, x)!
              -- Check T3: X = 1 - x - y ≥ 0, Y' = x ≥ 0!
              -- E1: u₁*(x-1) + v₁*y ≤ 0 with y = 1 - X - Y':
              --   u₁*(Y'-1) + v₁*(1 - X - Y') = (-v₁)*X + (u₁ - v₁)*(Y' - 1) ≤ 0!
              -- Wait: if all Y ≤ 1 (x ≥ 0) AND X = 1 - x - y ≥ 0 (x + y ≤ 1):
              --   Wait: T3(x, y) = (1 - x - y, x) has X ≥ 0, Y' ≥ 0!
              --   And E2: u₂*x + v₂*(y - 1) = u₂*Y' + v₂*(-X - Y') = -v₂*X - (v₂ - u₂)*Y' ≤ 0 (trivial).
              --   And E0: u₀*x + v₀*y = u₀*Y' + v₀*(1 - X - Y') ≥ 0 ⇒ v₀*(X - 1) - (u₀ - v₀)*Y' ≤ 0!
              --   Wait: if v₁ = 0 then x ≤ 1 too, so 0 ≤ x ≤ 1 contradicting SlabFree!
              --   If v₁ < 0, E1 gives (-v₁)*X + (u₁ - v₁)*(Y' - 1) ≤ 0, wait: at X = 1, Y' = 1 that's -v₁ > 0!
              --   Wait: check E1 again! u₁*(Y'-1) + v₁*(1 - X - Y') = (-v₁)*(X - 1) + (u₁ - v₁)*(Y' - 1) - v₁? No:
              --   u₁*(Y'-1) + v₁*(1 - X - Y') = (-v₁)*X + (u₁ - v₁)*Y' + (v₁ - u₁) = (-v₁)*X + (u₁ - v₁)*(Y' - 1) ≤ 0!
              --   Since -v₁ > 0 and X ≥ 0, (u₁ - v₁)*(Y' - 1) ≤ v₁*X ≤ 0 ⇒ Y' ≤ 1 (i.e. x ≤ 1) ALWAYS!!
              --   WHOA!! SO 0 ≤ x ≤ 1 ALWAYS — CONTRADICTS SLABFREE!!
              exfalso
              push Not at hex_Y1
              have hx_nn : ∀ j, 0 ≤ (q j).1 := fun j => by have := hex_Y1 j; rw [hT2_eq] at this; linarith
              have hx_le1 : ∀ j, (q j).1 ≤ 1 := by
                intro j
                have h1 := hE1 j
                have h2 := hxy_le j
                have hv1Q : (v₁ : ℚ) ≤ 0 := by exact_mod_cast hv1_le
                have h3 : (u₁ : ℚ) * ((q j).1 - 1) + (v₁ : ℚ) * (1 - (q j).1) ≤ 0 := by nlinarith
                have hu1v1Q : (0 : ℚ) < ((u₁ - v₁ : ℤ) : ℚ) := by exact_mod_cast (show 0 < u₁ - v₁ by omega)
                nlinarith
              obtain ⟨j, hj⟩ := hsf 1 0 0 (Or.inl one_ne_zero)
              simp at hj; rcases hj with h | h; linarith [hx_nn j]; linarith [hx_le1 j]
      · -- u₂ = 0 ⇒ y ≤ 1 → `tri_y_le_1`!
        have hu20 : u₂ = 0 := by omega
        exact tri_y_le_1 q hsf u₀ v₀ u₁ v₁ hu₀ hv₀ hu₁ hv1_le hE0 hE1 (fun j => by
          have := hE2 j; rw [hu20] at this; simp at this; nlinarith)
    · -- v₁ > 0 ⇒ u₀ = v₀!
      push Not at hv1_le
      have hu0_eq_v0 : u₀ = v₀ := by
        rcases h1m1 with h | h <;> omega
      have hxy_nn : ∀ j, 0 ≤ (q j).1 + (q j).2 := fun j => by
        have := hE0 j; rw [hu0_eq_v0] at this; nlinarith
      by_cases hu2_neg : u₂ < 0
      · -- Swap x ↔ y: now v₁' = u₂ < 0, u₂' = v₁ > 0, u₀' = v₀'!
        -- Note we can just apply the (x+y, y) map directly to (y, x), i.e. T(x, y) = (x + y, x)!
        -- Wait: for (y, x), E0: x+y ≥ 0, E1': v₂*(y-1) + u₂*x ≤ 0 (u₂ < 0), E2': v₁*y + u₁*(x-1) ≤ 0 (v₁ > 0)
        let T1 : AffMap2 := { a := 1, b := 1, c := 1, d := 0, t₁ := 0, t₂ := 0, hdet := by norm_num }
        have hT1_eq : ∀ j, T1.apply (q j) = ((q j).1 + (q j).2, (q j).1) := fun j => by simp [T1, AffMap2.apply]
        have hsf1 := slabFree_of_affMap2 T1 q hsf
        have hex_X1 : ∃ j₁, 1 < (T1.apply (q j₁)).1 := by
          obtain ⟨j, hj⟩ := hsf1 1 0 0 (Or.inl one_ne_zero)
          simp at hj; rcases hj with h | h; rw [hT1_eq] at h; linarith [hxy_nn j]; exact ⟨j, h⟩
        by_cases hex_Y1 : ∃ j₂, 1 < (T1.apply (q j₂)).2
        · have hv1Q : (0 : ℚ) < (v₁ : ℚ) := by exact_mod_cast hv1_le
          have hu1v1Q : (0 : ℚ) < ((u₁ - v₁ : ℤ) : ℚ) := by exact_mod_cast (show 0 < u₁ - v₁ by omega)
          have hv2u2Q : (0 : ℚ) < ((v₂ - u₂ : ℤ) : ℚ) := by exact_mod_cast (show 0 < v₂ - u₂ by omega)
          refine box_descent_via_aff T1 v₁ (u₁ - v₁) q hv1_le (by omega) hsf
            (fun j => by rw [hT1_eq]; push_cast; linarith [hE1 j])
            (fun j hx => by
              rw [hT1_eq] at hx ⊢
              have hE1' : (v₁ : ℚ) * ((q j).1 + (q j).2 - 1) + ((u₁ - v₁ : ℤ) : ℚ) * ((q j).1 - 1) ≤ 0 := by
                push_cast; linarith [hE1 j]
              have hE2' : (v₂ : ℚ) * ((q j).1 + (q j).2 - 1) - ((v₂ - u₂ : ℤ) : ℚ) * (q j).1 ≤ 0 := by
                push_cast; linarith [hE2 j]
              exact ⟨by nlinarith, by nlinarith⟩)
            (fun j hy => by
              rw [hT1_eq] at hy ⊢
              have hE1' : (v₁ : ℚ) * ((q j).1 + (q j).2 - 1) + ((u₁ - v₁ : ℤ) : ℚ) * ((q j).1 - 1) ≤ 0 := by
                push_cast; linarith [hE1 j]
              exact ⟨hxy_nn j, by nlinarith⟩)
            (fun j hx => by rw [hT1_eq] at hx; linarith [hxy_nn j])
            (fun j hy => by
              rw [hT1_eq] at hy ⊢
              have hE2' : (v₂ : ℚ) * ((q j).1 + (q j).2 - 1) - ((v₂ - u₂ : ℤ) : ℚ) * (q j).1 ≤ 0 := by
                push_cast; linarith [hE2 j]
              nlinarith)
            hex_X1 hex_Y1
        · -- All x ≤ 1: use `tri_y_le_1` on swapped (y, x)!
          push Not at hex_Y1
          let Tsw : AffMap2 := { a := 0, b := 1, c := 1, d := 0, t₁ := 0, t₂ := 0, hdet := by norm_num }
          let q' := fun j => Tsw.apply (q j)
          have hq'_eq : ∀ j, q' j = ((q j).2, (q j).1) := fun j => by simp [q', Tsw, AffMap2.apply]
          obtain ⟨i₀, i₁, i₂, htri⟩ := tri_y_le_1 q' (slabFree_of_affMap2 Tsw q hsf)
            v₀ u₀ v₂ u₂ hv₀ hu₀ hv₂ (le_of_lt hu2_neg)
            (fun j => by rw [hq'_eq]; linarith [hE0 j])
            (fun j => by rw [hq'_eq]; linarith [hE2 j])
            (fun j => by rw [hq'_eq]; have := hex_Y1 j; rw [hT1_eq] at this; exact this)
          refine ⟨i₀, i₁, i₂, (slabFree_affMap2_iff Tsw ![q i₀, q i₁, q i₂]).mpr ?_⟩
          have hfun : (fun t : Fin 3 => Tsw.apply (![q i₀, q i₁, q i₂] t)) = ![q' i₀, q' i₁, q' i₂] := by
            funext t; fin_cases t <;> rfl
          rw [hfun]; exact htri
      · -- u₀ = v₀, v₁ > 0, u₂ ≥ 0: map T1(x, y) = (x + y, x)
        push Not at hu2_neg
        let T1 : AffMap2 := { a := 1, b := 1, c := 1, d := 0, t₁ := 0, t₂ := 0, hdet := by norm_num }
        have hT1_eq : ∀ j, T1.apply (q j) = ((q j).1 + (q j).2, (q j).1) := fun j => by simp [T1, AffMap2.apply]
        have hsf1 := slabFree_of_affMap2 T1 q hsf
        have hex_X1 : ∃ j₁, 1 < (T1.apply (q j₁)).1 := by
          obtain ⟨j, hj⟩ := hsf1 1 0 0 (Or.inl one_ne_zero)
          simp at hj; rcases hj with h | h; rw [hT1_eq] at h; linarith [hxy_nn j]; exact ⟨j, h⟩
        have hv1Q : (0 : ℚ) < (v₁ : ℚ) := by exact_mod_cast hv1_le
        have hu1v1Q : (0 : ℚ) < ((u₁ - v₁ : ℤ) : ℚ) := by exact_mod_cast (show 0 < u₁ - v₁ by omega)
        have hv2u2Q : (0 : ℚ) < ((v₂ - u₂ : ℤ) : ℚ) := by exact_mod_cast (show 0 < v₂ - u₂ by omega)
        by_cases hex_Y1 : ∃ j₂, 1 < (T1.apply (q j₂)).2
        · refine box_descent_via_aff T1 v₁ (u₁ - v₁) q hv1_le (by omega) hsf
            (fun j => by rw [hT1_eq]; push_cast; linarith [hE1 j])
            (fun j hx => by
              rw [hT1_eq] at hx ⊢
              have hE1' : (v₁ : ℚ) * ((q j).1 + (q j).2 - 1) + ((u₁ - v₁ : ℤ) : ℚ) * ((q j).1 - 1) ≤ 0 := by
                push_cast; linarith [hE1 j]
              have hE2' : (v₂ : ℚ) * ((q j).1 + (q j).2 - 1) - ((v₂ - u₂ : ℤ) : ℚ) * (q j).1 ≤ 0 := by
                push_cast; linarith [hE2 j]
              exact ⟨by nlinarith, by nlinarith⟩)
            (fun j hy => by
              rw [hT1_eq] at hy ⊢
              have hE1' : (v₁ : ℚ) * ((q j).1 + (q j).2 - 1) + ((u₁ - v₁ : ℤ) : ℚ) * ((q j).1 - 1) ≤ 0 := by
                push_cast; linarith [hE1 j]
              exact ⟨hxy_nn j, by nlinarith⟩)
            (fun j hx => by rw [hT1_eq] at hx; linarith [hxy_nn j])
            (fun j hy => by
              rw [hT1_eq] at hy ⊢
              have hE2' : (v₂ : ℚ) * ((q j).1 + (q j).2 - 1) - ((v₂ - u₂ : ℤ) : ℚ) * (q j).1 ≤ 0 := by
                push_cast; linarith [hE2 j]
              nlinarith)
            hex_X1 hex_Y1
        · -- All x ≤ 1: flip y' ↦ 1 - y' in T1, i.e. T2(x, y) = (x + y, 1 - x)!
          push Not at hex_Y1
          have hx_le1 : ∀ j, (q j).1 ≤ 1 := fun j => by have := hex_Y1 j; rw [hT1_eq] at this; exact this
          have hex_x0 : ∃ j₂, (q j₂).1 < 0 := by
            obtain ⟨j, hj⟩ := hsf 1 0 0 (Or.inl one_ne_zero)
            simp at hj; rcases hj with h | h; exact ⟨j, h⟩; linarith [hx_le1 j]
          let T2 : AffMap2 := { a := 1, b := 1, c := -1, d := 0, t₁ := 0, t₂ := 1, hdet := by norm_num }
          have hT2_eq : ∀ j, T2.apply (q j) = ((q j).1 + (q j).2, 1 - (q j).1) := fun j => by
            simp [T2, AffMap2.apply]; ring
          refine box_descent_via_aff T2 v₂ (v₂ - u₂) q hv₂ (by omega) hsf
            (fun j => by rw [hT2_eq]; push_cast; linarith [hE2 j])
            (fun j hx => by
              rw [hT2_eq] at hx ⊢
              have hE1' : (v₁ : ℚ) * ((q j).1 + (q j).2 - 1) - ((u₁ - v₁ : ℤ) : ℚ) * (1 - (q j).1) ≤ 0 := by
                push_cast; linarith [hE1 j]
              have hE2' : (v₂ : ℚ) * ((q j).1 + (q j).2 - 1) + ((v₂ - u₂ : ℤ) : ℚ) * (1 - (q j).1 - 1) ≤ 0 := by
                push_cast; linarith [hE2 j]
              exact ⟨by nlinarith, by nlinarith⟩)
            (fun j hy => by
              rw [hT2_eq] at hy ⊢
              have hE2' : (v₂ : ℚ) * ((q j).1 + (q j).2 - 1) + ((v₂ - u₂ : ℤ) : ℚ) * (1 - (q j).1 - 1) ≤ 0 := by
                push_cast; linarith [hE2 j]
              exact ⟨hxy_nn j, by nlinarith⟩)
            (fun j hx => by rw [hT2_eq] at hx; linarith [hxy_nn j])
            (fun j hy => by rw [hT2_eq] at hy; linarith [hx_le1 j])
            (by obtain ⟨j, hj⟩ := hex_X1; exact ⟨j, by rw [hT2_eq]; rw [hT1_eq] at hj; exact hj⟩)
            (by obtain ⟨j, hj⟩ := hex_x0; exact ⟨j, by rw [hT2_eq]; linarith⟩)

private lemma tri_case_has_triangle {m : ℕ} (q : Fin m → ℚ × ℚ) (hsf : SlabFree q)
    (u₀ v₀ u₁ v₁ u₂ v₂ : ℤ)
    (hu₀ : 0 < u₀) (hv₀ : 0 < v₀)
    (hu₁ : 0 < u₁) (hv₁u₁ : v₁ < u₁) (hv₂ : 0 < v₂) (hu₂v₂ : u₂ < v₂)
    (h11 : 0 ≤ v₁ ∨ 0 ≤ u₂)
    (h1m1 : u₀ ≤ v₀ ∨ v₁ ≤ 0)
    (hm11 : v₀ ≤ u₀ ∨ u₂ ≤ 0)
    (hE0 : ∀ j, 0 ≤ (u₀ : ℚ) * (q j).1 + (v₀ : ℚ) * (q j).2)
    (hE1 : ∀ j, (u₁ : ℚ) * ((q j).1 - 1) + (v₁ : ℚ) * (q j).2 ≤ 0)
    (hE2 : ∀ j, (u₂ : ℚ) * (q j).1 + (v₂ : ℚ) * ((q j).2 - 1) ≤ 0) :
    ∃ i₀ i₁ i₂ : Fin m, SlabFree ![q i₀, q i₁, q i₂] := by
  by_cases huv : v₀ ≤ u₀
  · exact tri_case_ordered q hsf u₀ v₀ u₁ v₁ u₂ v₂ hu₀ hv₀ huv hu₁ hv₁u₁ hv₂ hu₂v₂ h11 h1m1 hE0 hE1 hE2
  · let Tsw : AffMap2 := { a := 0, b := 1, c := 1, d := 0, t₁ := 0, t₂ := 0, hdet := by norm_num }
    let q' := fun j => Tsw.apply (q j)
    have hq'_eq : ∀ j, q' j = ((q j).2, (q j).1) := fun j => by simp [q', Tsw, AffMap2.apply]
    obtain ⟨i₀, i₁, i₂, htri⟩ := tri_case_ordered q' (slabFree_of_affMap2 Tsw q hsf)
      v₀ u₀ v₂ u₂ v₁ u₁ hv₀ hu₀ (by omega) hv₂ hu₂v₂ hu₁ hv₁u₁ h11.symm hm11
      (fun j => by rw [hq'_eq]; linarith [hE0 j])
      (fun j => by rw [hq'_eq]; linarith [hE2 j])
      (fun j => by rw [hq'_eq]; linarith [hE1 j])
    refine ⟨i₀, i₁, i₂, (slabFree_affMap2_iff Tsw ![q i₀, q i₁, q i₂]).mpr ?_⟩
    have hfun : (fun t : Fin 3 => Tsw.apply (![q i₀, q i₁, q i₂] t)) = ![q' i₀, q' i₁, q' i₂] := by
      funext t; fin_cases t <;> rfl
    rw [hfun]; exact htri

/-! ### Part 7: Elementary 2D Lovász (Facet-Pushing Loop & Unimodular Lattice Vertices) -/

private structure Facet2 where
  n : ℤ × ℤ
  b : ℚ
  hn : n.1 ≠ 0 ∨ n.2 ≠ 0

private lemma unimodular_triangle_2d (z₀ z₁ z₂ : ℤ × ℤ)
    (hfree : ∀ (z : ℤ × ℤ) (α β : ℚ), 0 ≤ α → 0 ≤ β → α + β ≤ 1 →
      (z.1 : ℚ) = (z₀.1 : ℚ) + α * ((z₁.1 - z₀.1 : ℤ) : ℚ) + β * ((z₂.1 - z₀.1 : ℤ) : ℚ) →
      (z.2 : ℚ) = (z₀.2 : ℚ) + α * ((z₁.2 - z₀.2 : ℤ) : ℚ) + β * ((z₂.2 - z₀.2 : ℤ) : ℚ) →
      z = z₀ ∨ z = z₁ ∨ z = z₂)
    (hne : (z₁.1 - z₀.1) * (z₂.2 - z₀.2) - (z₁.2 - z₀.2) * (z₂.1 - z₀.1) ≠ 0) :
    |(z₁.1 - z₀.1) * (z₂.2 - z₀.2) - (z₁.2 - z₀.2) * (z₂.1 - z₀.1)| = 1 := by
  let v₁ : ℤ × ℤ := (z₁.1 - z₀.1, z₁.2 - z₀.2)
  let v₂ : ℤ × ℤ := (z₂.1 - z₀.1, z₂.2 - z₀.2)
  let D : ℤ := v₁.1 * v₂.2 - v₁.2 * v₂.1
  change |D| = 1
  have hD_ne : D ≠ 0 := hne
  have hv₁_ne : v₁.1 ≠ 0 ∨ v₁.2 ≠ 0 := by
    by_contra h; push Not at h; apply hD_ne; dsimp [D]; rw [h.1, h.2]; ring
  -- First show gcd(v₁.1, v₁.2) = 1
  have hgcd1 : Int.gcd v₁.1 v₁.2 = 1 := by
    let g : ℤ := (Int.gcd v₁.1 v₁.2 : ℤ)
    have hg_pos : 0 < g := by have := Int.gcd_pos_iff.mpr hv₁_ne; omega
    by_contra hne1
    have hg_ge2 : 2 ≤ g := by omega
    obtain ⟨a', ha'⟩ := Int.gcd_dvd_left v₁.1 v₁.2
    obtain ⟨b', hb'⟩ := Int.gcd_dvd_right v₁.1 v₁.2
    change v₁.1 = g * a' at ha'
    change v₁.2 = g * b' at hb'
    let z : ℤ × ℤ := (z₀.1 + a', z₀.2 + b')
    have hgQ : (0 : ℚ) < (g : ℚ) := by exact_mod_cast hg_pos
    have hz := hfree z (1 / (g : ℚ)) 0 (by positivity) le_rfl
      (by have : (2 : ℚ) ≤ (g : ℚ) := by exact_mod_cast hg_ge2
          rw [add_zero]; exact (div_le_one hgQ).mpr (by linarith))
      (by dsimp [z]; rw [zero_mul, add_zero]; field_simp [ne_of_gt hgQ]
          have h1 : ((v₁.1 : ℤ) : ℚ) = (g : ℚ) * (a' : ℚ) := by exact_mod_cast ha'
          dsimp [v₁] at h1; push_cast at h1 ⊢; linarith)
      (by dsimp [z]; rw [zero_mul, add_zero]; field_simp [ne_of_gt hgQ]
          have h1 : ((v₁.2 : ℤ) : ℚ) = (g : ℚ) * (b' : ℚ) := by exact_mod_cast hb'
          dsimp [v₁] at h1; push_cast at h1 ⊢; linarith)
    rcases hz with h0 | h1 | h2
    · have h1' : a' = 0 := by have := congrArg Prod.fst h0; dsimp [z] at this; omega
      have h2' : b' = 0 := by have := congrArg Prod.snd h0; dsimp [z] at this; omega
      rw [h1', mul_zero] at ha'; rw [h2', mul_zero] at hb'
      rcases hv₁_ne with h | h <;> exact h (by assumption)
    · have h1' : a' = v₁.1 := by have := congrArg Prod.fst h1; dsimp [z, v₁] at this ⊢; omega
      have h2' : b' = v₁.2 := by have := congrArg Prod.snd h1; dsimp [z, v₁] at this ⊢; omega
      rw [h1'] at ha'; rw [h2'] at hb'
      rcases hv₁_ne with h | h
      · have : (g - 1) * v₁.1 = 0 := by linarith
        rcases mul_eq_zero.mp this with hg1 | hv0; omega; exact h hv0
      · have : (g - 1) * v₁.2 = 0 := by linarith
        rcases mul_eq_zero.mp this with hg1 | hv0; omega; exact h hv0
    · have h1' : a' = v₂.1 := by have := congrArg Prod.fst h2; dsimp [z, v₂] at this ⊢; omega
      have h2' : b' = v₂.2 := by have := congrArg Prod.snd h2; dsimp [z, v₂] at this ⊢; omega
      apply hD_ne; dsimp [D]; rw [ha', hb', h1', h2']; ring
  -- Now Bézout gives u ∈ ℤ² with v₁.1 * u.2 - v₁.2 * u.1 = 1
  have hbez : (1 : ℤ) = v₁.1 * Int.gcdA v₁.1 v₁.2 + v₁.2 * Int.gcdB v₁.1 v₁.2 := by
    have := Int.gcd_eq_gcd_ab v₁.1 v₁.2; rw [hgcd1] at this; exact_mod_cast this
  let u₀ : ℤ × ℤ := (-Int.gcdB v₁.1 v₁.2, Int.gcdA v₁.1 v₁.2)
  have hu₀_det : v₁.1 * u₀.2 - v₁.2 * u₀.1 = 1 := by dsimp [u₀]; linarith
  -- Orient u so that d := D_signed = |D| ≥ 1
  let sgn : ℤ := if 0 < D then 1 else -1
  let u : ℤ × ℤ := (sgn * u₀.1, sgn * u₀.2)
  let d : ℤ := |D|
  have hd_pos : 0 < d := abs_pos.mpr hD_ne
  by_contra hne1
  have hd_ge2 : 2 ≤ d := by omega
  -- Note D = sgn * d, and v₁.1 * u.2 - v₁.2 * u.1 = sgn, so v₂ = c * v₁ + d * u for c = sgn*(v₂.1*u.2 - v₂.2*u.1)
  have hD_sgn : D = sgn * d := by dsimp [sgn, d]; split_ifs with hp; rw [abs_of_pos hp, one_mul]; rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp hp) hD_ne)]; ring
  have hsgn_sq : sgn * sgn = 1 := by dsimp [sgn]; split_ifs <;> norm_num
  let c : ℤ := sgn * (v₂.1 * u.2 - v₂.2 * u.1)
  have hv2_eq1 : v₂.1 = c * v₁.1 + d * u.1 := by
    have h1 : sgn * (v₁.1 * u.2 - v₁.2 * u.1) = 1 := by dsimp [u]; calc sgn * (v₁.1 * (sgn * u₀.2) - v₁.2 * (sgn * u₀.1)) = (sgn * sgn) * (v₁.1 * u₀.2 - v₁.2 * u₀.1) := by ring
      _ = 1 := by rw [hsgn_sq, hu₀_det, mul_one]
    have h2 : (v₁.1 * u.2 - v₁.2 * u.1) * v₂.1 = (v₂.1 * u.2 - v₂.2 * u.1) * v₁.1 + D * u.1 := by
      dsimp [D]; ring
    calc v₂.1 = sgn * (v₁.1 * u.2 - v₁.2 * u.1) * v₂.1 := by rw [h1, one_mul]
      _ = sgn * ((v₂.1 * u.2 - v₂.2 * u.1) * v₁.1 + D * u.1) := by rw [mul_assoc, h2]
      _ = c * v₁.1 + (sgn * sgn) * d * u.1 := by dsimp [c]; rw [hD_sgn]; ring
      _ = c * v₁.1 + d * u.1 := by rw [hsgn_sq, one_mul]
  have hv2_eq2 : v₂.2 = c * v₁.2 + d * u.2 := by
    have h1 : sgn * (v₁.1 * u.2 - v₁.2 * u.1) = 1 := by dsimp [u]; calc sgn * (v₁.1 * (sgn * u₀.2) - v₁.2 * (sgn * u₀.1)) = (sgn * sgn) * (v₁.1 * u₀.2 - v₁.2 * u₀.1) := by ring
      _ = 1 := by rw [hsgn_sq, hu₀_det, mul_one]
    have h2 : (v₁.1 * u.2 - v₁.2 * u.1) * v₂.2 = (v₂.1 * u.2 - v₂.2 * u.1) * v₁.2 + D * u.2 := by
      dsimp [D]; ring
    calc v₂.2 = sgn * (v₁.1 * u.2 - v₁.2 * u.1) * v₂.2 := by rw [h1, one_mul]
      _ = sgn * ((v₂.1 * u.2 - v₂.2 * u.1) * v₁.2 + D * u.2) := by rw [mul_assoc, h2]
      _ = c * v₁.2 + (sgn * sgn) * d * u.2 := by dsimp [c]; rw [hD_sgn]; ring
      _ = c * v₁.2 + d * u.2 := by rw [hsgn_sq, one_mul]
  -- Pick r = (-c) % d ∈ [0, d), q = (r + c) / d, w = u + q * v₁ = (r/d) v₁ + (1/d) v₂
  let r : ℤ := (-c) % d
  have hr_nn : 0 ≤ r := Int.emod_nonneg (-c) (ne_of_gt hd_pos)
  have hr_lt : r < d := Int.emod_lt_of_pos (-c) hd_pos
  have hrc_eq : d * ((-c) / d) + r = -c := Int.mul_ediv_add_emod (-c) d
  let qint : ℤ := -((-c) / d)
  have hq_rel : d * qint - c = r := by dsimp [qint]; linarith
  let w : ℤ × ℤ := (u.1 + qint * v₁.1, u.2 + qint * v₁.2)
  have hw1 : d * w.1 = r * v₁.1 + v₂.1 := by dsimp [w]; linear_combination -hv2_eq1 + v₁.1 * hq_rel
  have hw2 : d * w.2 = r * v₁.2 + v₂.2 := by dsimp [w]; linear_combination -hv2_eq2 + v₁.2 * hq_rel
  have hdQ : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hd_pos
  by_cases hsum : r + 1 ≤ d
  · -- z = z₀ + w has α = r/d, β = 1/d, 0 < β < 1!
    let z : ℤ × ℤ := (z₀.1 + w.1, z₀.2 + w.2)
    have hz := hfree z ((r : ℚ) / (d : ℚ)) (1 / (d : ℚ))
      (div_nonneg (by exact_mod_cast hr_nn) (le_of_lt hdQ))
      (by positivity)
      (by rw [← add_div, div_le_one hdQ]; exact_mod_cast hsum)
      (by dsimp [z]; field_simp [ne_of_gt hdQ]
          have h1 : (d : ℚ) * (w.1 : ℚ) = (r : ℚ) * (v₁.1 : ℚ) + (v₂.1 : ℚ) := by exact_mod_cast hw1
          dsimp [v₁, v₂] at h1; push_cast at h1 ⊢; linarith)
      (by dsimp [z]; field_simp [ne_of_gt hdQ]
          have h1 : (d : ℚ) * (w.2 : ℚ) = (r : ℚ) * (v₁.2 : ℚ) + (v₂.2 : ℚ) := by exact_mod_cast hw2
          dsimp [v₁, v₂] at h1; push_cast at h1 ⊢; linarith)
    -- Contradict z ∈ {z₀, z₁, z₂} by taking det with v₁!
    have hdet_w : v₁.1 * w.2 - v₁.2 * w.1 = sgn := by
      dsimp [w, u]; calc v₁.1 * (sgn * u₀.2 + qint * v₁.2) - v₁.2 * (sgn * u₀.1 + qint * v₁.1)
          = sgn * (v₁.1 * u₀.2 - v₁.2 * u₀.1) := by ring
        _ = sgn := by rw [hu₀_det, mul_one]
    have hsgn_ne : sgn ≠ 0 := by dsimp [sgn]; split_ifs <;> norm_num
    rcases hz with h0 | h1 | h2
    · have h1' : w.1 = 0 := by have := congrArg Prod.fst h0; dsimp [z] at this; omega
      have h2' : w.2 = 0 := by have := congrArg Prod.snd h0; dsimp [z] at this; omega
      rw [h1', h2'] at hdet_w; simp at hdet_w; exact hsgn_ne hdet_w.symm
    · have h1' : w.1 = v₁.1 := by have := congrArg Prod.fst h1; dsimp [z, v₁] at this ⊢; omega
      have h2' : w.2 = v₁.2 := by have := congrArg Prod.snd h1; dsimp [z, v₁] at this ⊢; omega
      rw [h1', h2'] at hdet_w; ring_nf at hdet_w; exact hsgn_ne hdet_w.symm
    · have h1' : w.1 = v₂.1 := by have := congrArg Prod.fst h2; dsimp [z, v₂] at this ⊢; omega
      have h2' : w.2 = v₂.2 := by have := congrArg Prod.snd h2; dsimp [z, v₂] at this ⊢; omega
      rw [h1', h2'] at hdet_w; change D = sgn at hdet_w; rw [hD_sgn] at hdet_w
      have : sgn * d = sgn * 1 := by linarith
      have := mul_left_cancel₀ hsgn_ne this; omega
  · -- r + 1 > d (so r = d - 1? No, r < d ⇒ r + 1 ≤ d! Wait: r < d is an integer, so r + 1 ≤ d ALWAYS HOLDS!!)
    omega

private lemma no_recession_of_slabFree {m : ℕ} (q : Fin m → ℚ × ℚ) (hsf : SlabFree q)
    (F : List Facet2)
    (hQ : ∀ j, ∀ f ∈ F, idot f.n (q j) ≤ f.b)
    (hfree : ∀ z : ℤ × ℤ, ∃ f ∈ F, f.b ≤ idot f.n ((z.1 : ℚ), (z.2 : ℚ)))
    (v : ℤ × ℤ) (hv : v.1 ≠ 0 ∨ v.2 ≠ 0) :
    ∃ f ∈ F, 0 < idotZ f.n v := by
  by_contra h
  push Not at h
  -- Divide v by g = gcd(v.1, v.2) to get primitive v'
  let g : ℤ := (Int.gcd v.1 v.2 : ℤ)
  have hg_pos : 0 < g := by have := Int.gcd_pos_iff.mpr hv; omega
  obtain ⟨v1', hv1'⟩ := Int.gcd_dvd_left v.1 v.2
  obtain ⟨v2', hv2'⟩ := Int.gcd_dvd_right v.1 v.2
  change v.1 = g * v1' at hv1'
  change v.2 = g * v2' at hv2'
  let vp : ℤ × ℤ := (v1', v2')
  have hvp_ne : vp.1 ≠ 0 ∨ vp.2 ≠ 0 := by
    by_contra h0; push Not at h0
    have h1 : v1' = 0 := h0.1; have h2 : v2' = 0 := h0.2
    rw [h1, mul_zero] at hv1'; rw [h2, mul_zero] at hv2'
    rcases hv with h' | h' <;> exact h' (by assumption)
  have hvp_le : ∀ f ∈ F, idotZ f.n vp ≤ 0 := by
    intro f hf
    have hle := h f hf
    have : idotZ f.n v = g * idotZ f.n vp := by dsimp [idotZ, vp]; rw [hv1', hv2']; ring
    nlinarith
  have hgcd_vp : Int.gcd vp.1 vp.2 = 1 := by
    have h1 : g * (Int.gcd vp.1 vp.2 : ℤ) = g := by
      have : Int.gcd (g * vp.1) (g * vp.2) = g.natAbs * Int.gcd vp.1 vp.2 := Int.gcd_mul_left g vp.1 vp.2
      dsimp [vp] at this
      rw [← hv1', ← hv2'] at this
      have hmul := congrArg (fun n : ℕ => (n : ℤ)) this
      push_cast at hmul
      rw [abs_of_pos hg_pos] at hmul; dsimp [g] at hmul ⊢; linarith
    have : (Int.gcd vp.1 vp.2 : ℤ) = 1 := mul_left_cancel₀ (ne_of_gt hg_pos) (by linarith)
    omega
  -- Normal y = (-vp.2, vp.1), Bézout w with y · w = 1
  let y : ℤ × ℤ := (-vp.2, vp.1)
  have hy_ne : y.1 ≠ 0 ∨ y.2 ≠ 0 := by
    rcases hvp_ne with h1 | h2; exact Or.inr h1; exact Or.inl (neg_ne_zero.mpr h2)
  -- Since SlabFree q, there is k ∈ ℤ and j₁, j₂ with y · q j₁ < k < y · q j₂!
  -- Specifically let k := ⌊min_j (y · q j)⌋ + 1!
  have hm_ne : Nonempty (Fin m) := by
    obtain ⟨j, _⟩ := hsf 1 0 0 (Or.inl one_ne_zero); exact ⟨j⟩
  obtain ⟨j₁, _, hj₁_min⟩ := Finset.exists_min_image Finset.univ (fun j => idot y (q j)) Finset.univ_nonempty
  let k : ℤ := ⌊idot y (q j₁)⌋ + 1
  have hj₁_lt : idot y (q j₁) < (k : ℚ) := by
    dsimp [k]; push_cast; exact Int.lt_floor_add_one _
  obtain ⟨j₂, hj₂⟩ := hsf y.1 y.2 (k - 1) hy_ne
  have hj₂_gt : (k : ℚ) < idot y (q j₂) := by
    have hge : ((k - 1 : ℤ) : ℚ) ≤ idot y (q j₂) := by
      have h1 : (⌊idot y (q j₁)⌋ : ℚ) ≤ idot y (q j₁) := Int.floor_le _
      have h2 := hj₁_min j₂ (Finset.mem_univ j₂)
      dsimp [k]; push_cast; linarith
    rcases hj₂ with hlt | hgt
    · change idot y (q j₂) < ((k - 1 : ℤ) : ℚ) at hlt; linarith
    · change ((k - 1 : ℤ) : ℚ) + 1 < idot y (q j₂) at hgt; push_cast at hgt; linarith
  -- Take convex combination x₀ of q j₁ and q j₂ with y · x₀ = k
  let denom : ℚ := idot y (q j₂) - idot y (q j₁)
  have hden_pos : 0 < denom := by dsimp [denom]; linarith
  let t : ℚ := ((k : ℚ) - idot y (q j₁)) / denom
  have ht0 : 0 < t := div_pos (by linarith) hden_pos
  have ht1 : t < 1 := by rw [div_lt_one hden_pos]; dsimp [denom]; linarith
  let x₀ : ℚ × ℚ := ((1 - t) * (q j₁).1 + t * (q j₂).1, (1 - t) * (q j₁).2 + t * (q j₂).2)
  have hx₀_y : idot y x₀ = (k : ℚ) := by
    have hlin : idot y x₀ = (1 - t) * idot y (q j₁) + t * idot y (q j₂) := by dsimp [idot, x₀]; ring
    rw [hlin]; dsimp [t]; field_simp [ne_of_gt hden_pos]; dsimp [denom]; ring
  -- For every f ∈ F: if f.n · vp = 0 then f.n · x₀ < f.b strictly!
  have hf_zero_strict : ∀ f ∈ F, idotZ f.n vp = 0 → idot f.n x₀ < f.b := by
    intro f hf h0
    -- f.n is perpendicular to vp, hence a nonzero multiple of y = (-vp.2, vp.1)!
    have hdet0 : f.n.1 * vp.1 + f.n.2 * vp.2 = 0 := h0
    -- Wait: f.n · x₀ = (1-t)*(f.n · q j₁) + t*(f.n · q j₂) ≤ f.b, equality iff BOTH = f.b!
    have hle1 := hQ j₁ f hf
    have hle2 := hQ j₂ f hf
    have hx₀_le : idot f.n x₀ ≤ f.b := by
      have : idot f.n x₀ = (1 - t) * idot f.n (q j₁) + t * idot f.n (q j₂) := by dsimp [idot, x₀]; ring
      rw [this]; nlinarith
    by_contra hge; push Not at hge
    have heq1 : idot f.n (q j₁) = f.b := by
      have : idot f.n x₀ = (1 - t) * idot f.n (q j₁) + t * idot f.n (q j₂) := by dsimp [idot, x₀]; ring
      nlinarith
    have heq2 : idot f.n (q j₂) = f.b := by
      have : idot f.n x₀ = (1 - t) * idot f.n (q j₁) + t * idot f.n (q j₂) := by dsimp [idot, x₀]; ring
      nlinarith
    -- So f.n · (q j₂ - q j₁) = 0 AND f.n · vp = 0; since f.n ≠ 0, det(q j₂ - q j₁, vp) = 0, i.e. y · (q j₂ - q j₁) = 0!
    have hdiff_f : (f.n.1 : ℚ) * ((q j₂).1 - (q j₁).1) + (f.n.2 : ℚ) * ((q j₂).2 - (q j₁).2) = 0 := by
      dsimp [idot] at heq1 heq2; linarith
    have hvp_q : (f.n.1 : ℚ) * (vp.1 : ℚ) + (f.n.2 : ℚ) * (vp.2 : ℚ) = 0 := by exact_mod_cast hdet0
    have hden_eq : denom = -(vp.2 : ℚ) * ((q j₂).1 - (q j₁).1) + (vp.1 : ℚ) * ((q j₂).2 - (q j₁).2) := by
      dsimp [denom, idot, y]; ring
    have hcr1 : (f.n.1 : ℚ) * denom = 0 := by
      rw [hden_eq]; linear_combination -(vp.2 : ℚ) * hdiff_f + ((q j₂).2 - (q j₁).2) * hvp_q
    have hcr2 : (f.n.2 : ℚ) * denom = 0 := by
      rw [hden_eq]; linear_combination (vp.1 : ℚ) * hdiff_f - ((q j₂).1 - (q j₁).1) * hvp_q
    rcases f.hn with h1 | h2
    · exact (mul_ne_zero (by exact_mod_cast h1) (ne_of_gt hden_pos)) hcr1
    · exact (mul_ne_zero (by exact_mod_cast h2) (ne_of_gt hden_pos)) hcr2
  -- Find an integer point z = k*w + M*vp on {y · z = k} with large enough M so ∀ f ∈ F, f.n · z < f.b!
  have hbez : (1 : ℤ) = vp.1 * Int.gcdA vp.1 vp.2 + vp.2 * Int.gcdB vp.1 vp.2 := by
    have := Int.gcd_eq_gcd_ab vp.1 vp.2; rw [hgcd_vp] at this; exact_mod_cast this
  let w : ℤ × ℤ := (-Int.gcdB vp.1 vp.2, Int.gcdA vp.1 vp.2)
  have hyw : idotZ y w = 1 := by dsimp [idotZ, y, w]; linarith
  -- x₀ - k*w is perpendicular to y, so x₀ - k*w = s * vp for s ∈ ℚ!
  have hx₀_diff : (y.1 : ℚ) * (x₀.1 - (k * w.1 : ℤ)) + (y.2 : ℚ) * (x₀.2 - (k * w.2 : ℤ)) = 0 := by
    have : idot y x₀ = (k : ℚ) * (idotZ y w : ℚ) := by rw [hx₀_y, hyw]; simp
    dsimp [idot, idotZ] at this; push_cast at this ⊢; linarith
  -- Parameter s = (x₀ - k*w) · vp / (vp · vp)
  let vp_sq : ℚ := (vp.1 : ℚ) * (vp.1 : ℚ) + (vp.2 : ℚ) * (vp.2 : ℚ)
  have hvp_sq_pos : 0 < vp_sq := by
    dsimp [vp_sq]; rcases hvp_ne with h1 | h2
    · have : (vp.1 : ℚ) ≠ 0 := by exact_mod_cast h1
      have : 0 < (vp.1 : ℚ) * (vp.1 : ℚ) := mul_self_pos.mpr this
      nlinarith [mul_self_nonneg (vp.2 : ℚ)]
    · have : (vp.2 : ℚ) ≠ 0 := by exact_mod_cast h2
      have : 0 < (vp.2 : ℚ) * (vp.2 : ℚ) := mul_self_pos.mpr this
      nlinarith [mul_self_nonneg (vp.1 : ℚ)]
  let s : ℚ := ((x₀.1 - (k * w.1 : ℤ)) * (vp.1 : ℚ) + (x₀.2 - (k * w.2 : ℤ)) * (vp.2 : ℚ)) / vp_sq
  have hx₀_param1 : x₀.1 - (k * w.1 : ℤ) = s * (vp.1 : ℚ) := by
    dsimp [s]; field_simp [ne_of_gt hvp_sq_pos]; dsimp [vp_sq]
    have hper : -(vp.2 : ℚ) * (x₀.1 - (k * w.1 : ℤ)) + (vp.1 : ℚ) * (x₀.2 - (k * w.2 : ℤ)) = 0 := by
      dsimp [y] at hx₀_diff; push_cast at hx₀_diff ⊢; linarith
    linear_combination -(vp.2 : ℚ) * hper
  have hx₀_param2 : x₀.2 - (k * w.2 : ℤ) = s * (vp.2 : ℚ) := by
    dsimp [s]; field_simp [ne_of_gt hvp_sq_pos]; dsimp [vp_sq]
    have hper : -(vp.2 : ℚ) * (x₀.1 - (k * w.1 : ℤ)) + (vp.1 : ℚ) * (x₀.2 - (k * w.2 : ℤ)) = 0 := by
      dsimp [y] at hx₀_diff; push_cast at hx₀_diff ⊢; linarith
    linear_combination (vp.1 : ℚ) * hper
  -- Choose M : ℤ large enough that for all f ∈ F with idotZ f.n vp < 0, idot f.n x₀ + (M - s)*(f.n · vp) < f.b
  let Tmax : ℤ := F.foldl (fun acc f => max acc (⌈|idot f.n x₀ - f.b| + |s|⌉ + 2)) (⌈|s|⌉ + 2)
  have hTmax_ge : ∀ f ∈ F, (⌈|idot f.n x₀ - f.b| + |s|⌉ + 2 : ℤ) ≤ Tmax := by
    have hgen : ∀ (L : List Facet2) (init : ℤ),
        init ≤ L.foldl (fun acc f => max acc (⌈|idot f.n x₀ - f.b| + |s|⌉ + 2)) init ∧
        ∀ f ∈ L, (⌈|idot f.n x₀ - f.b| + |s|⌉ + 2 : ℤ) ≤ L.foldl (fun acc f => max acc (⌈|idot f.n x₀ - f.b| + |s|⌉ + 2)) init := by
      intro L
      induction L with
      | nil => intro init; exact ⟨le_rfl, fun _ h => by simp at h⟩
      | cons hd tl ih =>
        intro init
        simp only [List.foldl_cons]
        obtain ⟨h1, h2⟩ := ih (max init (⌈|idot hd.n x₀ - hd.b| + |s|⌉ + 2))
        refine ⟨le_trans (le_max_left _ _) h1, fun f hf => ?_⟩
        rcases List.mem_cons.mp hf with rfl | hmem
        · exact le_trans (le_max_right _ _) h1
        · exact h2 f hmem
    exact (hgen F _).2
  let z : ℤ × ℤ := (k * w.1 + Tmax * vp.1, k * w.2 + Tmax * vp.2)
  obtain ⟨f, hf_mem, hf_ge⟩ := hfree z
  have hz_val : idot f.n ((z.1 : ℚ), (z.2 : ℚ)) = idot f.n x₀ + ((Tmax : ℚ) - s) * (idotZ f.n vp : ℚ) := by
    dsimp [idot, idotZ, z]; push_cast
    have h1 : (k : ℚ) * (w.1 : ℚ) + (Tmax : ℚ) * (vp.1 : ℚ) = x₀.1 + ((Tmax : ℚ) - s) * (vp.1 : ℚ) := by
      push_cast at hx₀_param1; linarith
    have h2 : (k : ℚ) * (w.2 : ℚ) + (Tmax : ℚ) * (vp.2 : ℚ) = x₀.2 + ((Tmax : ℚ) - s) * (vp.2 : ℚ) := by
      push_cast at hx₀_param2; linarith
    rw [h1, h2]; ring
  have hle0 := hvp_le f hf_mem
  by_cases h0 : idotZ f.n vp = 0
  · rw [hz_val, h0, Int.cast_zero, mul_zero, add_zero] at hf_ge
    linarith [hf_zero_strict f hf_mem h0]
  · have hneg : idotZ f.n vp ≤ -1 := by omega
    have hnegQ : (idotZ f.n vp : ℚ) ≤ -1 := by exact_mod_cast hneg
    have hTm := hTmax_ge f hf_mem
    have hTmQ : |idot f.n x₀ - f.b| + |s| + 2 ≤ (Tmax : ℚ) := by
      have h1 : (⌈|idot f.n x₀ - f.b| + |s|⌉ : ℚ) + 2 ≤ (Tmax : ℚ) := by exact_mod_cast hTm
      have h2 := Int.le_ceil (|idot f.n x₀ - f.b| + |s|)
      linarith
    have hs_le : s ≤ |s| := le_abs_self s
    have hdiff_le : idot f.n x₀ - f.b ≤ |idot f.n x₀ - f.b| := le_abs_self _
    have hTs_pos : |idot f.n x₀ - f.b| + 1 < (Tmax : ℚ) - s := by linarith
    have habs_nn : 0 ≤ |idot f.n x₀ - f.b| := abs_nonneg _
    have hmul : ((Tmax : ℚ) - s) * (idotZ f.n vp : ℚ) ≤ -((Tmax : ℚ) - s) := by nlinarith
    rw [hz_val] at hf_ge
    linarith

/-- Facet-reduction loop: reduces any compact lattice-free rational H-polyhedron containing `q`
    to a list of `3` or `4` tight facets, each with a strict-interior witness lattice point `z_i`. -/
private lemma facet_reduce_loop {m : ℕ} (q : Fin m → ℚ × ℚ) :
    ∀ (todo : List Facet2) (done : List (Facet2 × (ℤ × ℤ))),
      (∀ j, ∀ d ∈ done, idot d.1.n (q j) ≤ d.1.b) →
      (∀ j, ∀ f ∈ todo, idot f.n (q j) ≤ f.b) →
      (∀ z : ℤ × ℤ, (∃ d ∈ done, d.1.b ≤ idot d.1.n ((z.1 : ℚ), (z.2 : ℚ))) ∨
                    (∃ f ∈ todo, f.b ≤ idot f.n ((z.1 : ℚ), (z.2 : ℚ)))) →
      (∀ i (hi : i < done.length),
        idot (done[i]).1.n (((done[i]).2.1 : ℚ), ((done[i]).2.2 : ℚ)) = (done[i]).1.b ∧
        (∀ j (hj : j < done.length), j ≠ i →
          idot (done[j]).1.n (((done[i]).2.1 : ℚ), ((done[i]).2.2 : ℚ)) < (done[j]).1.b) ∧
        (∀ f ∈ todo, idot f.n (((done[i]).2.1 : ℚ), ((done[i]).2.2 : ℚ)) < f.b)) →
      ∃ res : List (Facet2 × (ℤ × ℤ)),
        (∀ j, ∀ d ∈ res, idot d.1.n (q j) ≤ d.1.b) ∧
        (∀ z : ℤ × ℤ, ∃ d ∈ res, d.1.b ≤ idot d.1.n ((z.1 : ℚ), (z.2 : ℚ))) ∧
        (∀ i (hi : i < res.length),
          idot (res[i]).1.n (((res[i]).2.1 : ℚ), ((res[i]).2.2 : ℚ)) = (res[i]).1.b ∧
          ∀ j (hj : j < res.length), j ≠ i →
            idot (res[j]).1.n (((res[i]).2.1 : ℚ), ((res[i]).2.2 : ℚ)) < (res[j]).1.b) := by
  intro todo
  induction todo with
  | nil =>
    intro done hQd _ hfree hwit
    refine ⟨done, hQd, fun z => ?_, fun i hi => ⟨(hwit i hi).1, (hwit i hi).2.1⟩⟩
    rcases hfree z with h | ⟨f, hf, _⟩
    · exact h
    · simp at hf
  | cons f rest ih =>
    intro done hQd hQt hfree hwit
    -- Check if U = {z ∈ ℤ² : strict < on done and rest} is nonempty
    let P_U : (ℤ × ℤ) → Prop := fun z =>
      (∀ d ∈ done, idot d.1.n ((z.1 : ℚ), (z.2 : ℚ)) < d.1.b) ∧
      (∀ g ∈ rest, idot g.n ((z.1 : ℚ), (z.2 : ℚ)) < g.b)
    by_cases hU : ∃ z : ℤ × ℤ, P_U z
    · -- Nonempty: every z ∈ U has idotZ f.n z ≥ ⌈f.b⌉!
      have hbdd : ∀ z : ℤ × ℤ, P_U z → ⌈f.b⌉ ≤ idotZ f.n z := by
        intro z hz
        rcases hfree z with ⟨d, hd, hge⟩ | ⟨g, hg, hge⟩
        · exfalso; linarith [hz.1 d hd]
        · rcases List.mem_cons.mp hg with hgf | hmem
          · rw [hgf] at hge
            have hge' : f.b ≤ (idotZ f.n z : ℚ) := by
              simpa [idot, idotZ] using hge
            exact Int.ceil_le.mpr hge'
          · exfalso; linarith [hz.2 g hmem]
      -- Find z_min ∈ U minimizing idotZ f.n z
      let S_vals : Set ℤ := {v : ℤ | ∃ z : ℤ × ℤ, P_U z ∧ idotZ f.n z = v}
      have hS_ne : S_vals.Nonempty := by
        obtain ⟨z, hz⟩ := hU; exact ⟨idotZ f.n z, z, hz, rfl⟩
      have hS_bdd : ∃ lb : ℤ, ∀ v ∈ S_vals, lb ≤ v :=
        ⟨⌈f.b⌉, fun v ⟨z, hz, hv⟩ => hv ▸ hbdd z hz⟩
      obtain ⟨b_min, ⟨z_min, hz_min_U, hz_min_eq⟩, hb_least⟩ := Int.exists_least_of_bdd hS_bdd hS_ne
      have hb_ge : f.b ≤ (b_min : ℚ) := by
        have h1 : ⌈f.b⌉ ≤ b_min := hz_min_eq ▸ hbdd z_min hz_min_U
        have h2 : f.b ≤ (⌈f.b⌉ : ℚ) := Int.le_ceil f.b
        have h3 : (⌈f.b⌉ : ℚ) ≤ (b_min : ℚ) := by exact_mod_cast h1
        linarith
      let f' : Facet2 := { n := f.n, b := (b_min : ℚ), hn := f.hn }
      apply ih (done ++ [(f', z_min)])
      · intro j d hd
        rcases List.mem_append.mp hd with hd1 | hd2
        · exact hQd j d hd1
        · simp at hd2; rw [hd2]; exact le_trans (hQt j f (List.mem_cons_self ..)) hb_ge
      · intro j g hg; exact hQt j g (List.mem_cons_of_mem f hg)
      · intro z
        by_cases hzU : P_U z
        · left; refine ⟨(f', z_min), List.mem_append_right _ (List.mem_singleton_self _), ?_⟩
          have hle : b_min ≤ idotZ f.n z := hb_least (idotZ f.n z) ⟨z, hzU, rfl⟩
          have : (b_min : ℚ) ≤ (idotZ f.n z : ℚ) := by exact_mod_cast hle
          simpa [f', idot, idotZ] using this
        · dsimp [P_U] at hzU; push Not at hzU
          by_cases hd : ∀ d ∈ done, idot d.1.n ((z.1 : ℚ), (z.2 : ℚ)) < d.1.b
          · obtain ⟨g, hg, hge⟩ := hzU hd
            exact Or.inr ⟨g, hg, hge⟩
          · push Not at hd; obtain ⟨d, hd_mem, hge⟩ := hd
            exact Or.inl ⟨d, List.mem_append_left _ hd_mem, hge⟩
      · intro i hi
        have hlen : (done ++ [(f', z_min)]).length = done.length + 1 := by simp
        by_cases hlt : i < done.length
        · have hget_i : (done ++ [(f', z_min)])[i] = done[i] := List.getElem_append_left hlt
          obtain ⟨h1, h2, h3⟩ := hwit i hlt
          refine ⟨?_, ?_, ?_⟩
          · rw [hget_i]; exact h1
          · intro j hj hji
            rw [hget_i]
            by_cases hjlt : j < done.length
            · rw [List.getElem_append_left hjlt]; exact h2 j hjlt hji
            · have hjeq : j = done.length := by omega
              subst hjeq
              have hget_last : (done ++ [(f', z_min)])[done.length]'(by omega) = (f', z_min) := by simp
              rw [hget_last]
              exact lt_of_lt_of_le (h3 f (List.mem_cons_self ..)) hb_ge
          · intro g hg; rw [hget_i]; exact h3 g (List.mem_cons_of_mem f hg)
        · have hieq : i = done.length := by omega
          subst hieq
          have hget_last : (done ++ [(f', z_min)])[done.length]'(by omega) = (f', z_min) := by simp
          refine ⟨?_, ?_, ?_⟩
          · rw [hget_last]; simpa [f', idot, idotZ] using congrArg (fun x : ℤ => (x : ℚ)) hz_min_eq
          · intro j hj hji
            rw [hget_last]
            have hjlt : j < done.length := by omega
            rw [List.getElem_append_left hjlt]
            exact hz_min_U.1 (done[j]) (List.getElem_mem hjlt)
          · intro g hg; rw [hget_last]; exact hz_min_U.2 g hg
    · -- Empty: drop f!
      apply ih done hQd (fun j g hg => hQt j g (List.mem_cons_of_mem f hg))
      · intro z
        dsimp [P_U] at hU; push Not at hU
        by_cases hd : ∀ d ∈ done, idot d.1.n ((z.1 : ℚ), (z.2 : ℚ)) < d.1.b
        · obtain ⟨g, hg, hge⟩ := hU z hd; exact Or.inr ⟨g, hg, hge⟩
        · push Not at hd; obtain ⟨d, hd_mem, hge⟩ := hd; exact Or.inl ⟨d, hd_mem, hge⟩
      · intro i hi
        obtain ⟨h1, h2, h3⟩ := hwit i hi
        exact ⟨h1, h2, fun g hg => h3 g (List.mem_cons_of_mem f hg)⟩

/-- Standalone unimodularity of any 3 witness lattice points of tight lattice-free facets. -/
private lemma tight_facets_unimod (res : List (Facet2 × (ℤ × ℤ)))
    (hres_free : ∀ z : ℤ × ℤ, ∃ d ∈ res, d.1.b ≤ idot d.1.n ((z.1 : ℚ), (z.2 : ℚ)))
    (hres_wit : ∀ i (hi : i < res.length),
      idot (res[i]).1.n (((res[i]).2.1 : ℚ), ((res[i]).2.2 : ℚ)) = (res[i]).1.b ∧
      ∀ j (hj : j < res.length), j ≠ i →
        idot (res[j]).1.n (((res[i]).2.1 : ℚ), ((res[i]).2.2 : ℚ)) < (res[j]).1.b)
    (i₀ i₁ i₂ : ℕ) (h0 : i₀ < res.length) (h1 : i₁ < res.length) (h2 : i₂ < res.length)
    (h01 : i₀ ≠ i₁) (h12 : i₁ ≠ i₂) (h02 : i₀ ≠ i₂) :
    let z₀ := (res[i₀]).2; let z₁ := (res[i₁]).2; let z₂ := (res[i₂]).2
    |(z₁.1 - z₀.1) * (z₂.2 - z₀.2) - (z₁.2 - z₀.2) * (z₂.1 - z₀.1)| = 1 := by
  let z₀ := (res[i₀]).2; let z₁ := (res[i₁]).2; let z₂ := (res[i₂]).2
  have hfree_tri : ∀ (z : ℤ × ℤ) (α β : ℚ), 0 ≤ α → 0 ≤ β → α + β ≤ 1 →
      (z.1 : ℚ) = (z₀.1 : ℚ) + α * ((z₁.1 - z₀.1 : ℤ) : ℚ) + β * ((z₂.1 - z₀.1 : ℤ) : ℚ) →
      (z.2 : ℚ) = (z₀.2 : ℚ) + α * ((z₁.2 - z₀.2 : ℤ) : ℚ) + β * ((z₂.2 - z₀.2 : ℤ) : ℚ) →
      z = z₀ ∨ z = z₁ ∨ z = z₂ := by
    intro z α β hα hβ hsum hx hy
    by_contra hnot; push Not at hnot
    have hα1 : α < 1 := by
      by_contra hge; push Not at hge
      have hαeq : α = 1 := by linarith
      have hβeq : β = 0 := by linarith
      rw [hαeq, hβeq] at hx hy; simp at hx hy
      apply hnot.2.1; ext <;> exact_mod_cast (by linarith)
    have hβ1 : β < 1 := by
      by_contra hge; push Not at hge
      have hβeq : β = 1 := by linarith
      have hαeq : α = 0 := by linarith
      rw [hαeq, hβeq] at hx hy; simp at hx hy
      apply hnot.2.2; ext <;> exact_mod_cast (by linarith)
    have hγ1 : 1 - α - β < 1 := by
      by_contra hge; push Not at hge
      have hαeq : α = 0 := by linarith
      have hβeq : β = 0 := by linarith
      rw [hαeq, hβeq] at hx hy; simp at hx hy
      apply hnot.1; ext <;> exact_mod_cast (by linarith)
    obtain ⟨d, hd_mem, hd_ge⟩ := hres_free z
    obtain ⟨k, hk, hdk⟩ := List.getElem_of_mem hd_mem
    have hcomb : idot d.1.n ((z.1 : ℚ), (z.2 : ℚ)) =
        (1 - α - β) * idot d.1.n ((z₀.1 : ℚ), (z₀.2 : ℚ)) +
        α * idot d.1.n ((z₁.1 : ℚ), (z₁.2 : ℚ)) +
        β * idot d.1.n ((z₂.1 : ℚ), (z₂.2 : ℚ)) := by
      dsimp [idot]; rw [hx, hy]; push_cast; ring
    have hv0 : idot d.1.n ((z₀.1 : ℚ), (z₀.2 : ℚ)) ≤ d.1.b := by
      rw [← hdk]; by_cases h : k = i₀
      · have heq : res[k] = res[i₀] := by congr 1
        rw [heq]; exact le_of_eq (hres_wit i₀ h0).1
      · exact le_of_lt ((hres_wit i₀ h0).2 k hk h)
    have hv1 : idot d.1.n ((z₁.1 : ℚ), (z₁.2 : ℚ)) ≤ d.1.b := by
      rw [← hdk]; by_cases h : k = i₁
      · have heq : res[k] = res[i₁] := by congr 1
        rw [heq]; exact le_of_eq (hres_wit i₁ h1).1
      · exact le_of_lt ((hres_wit i₁ h1).2 k hk h)
    have hv2 : idot d.1.n ((z₂.1 : ℚ), (z₂.2 : ℚ)) ≤ d.1.b := by
      rw [← hdk]; by_cases h : k = i₂
      · have heq : res[k] = res[i₂] := by congr 1
        rw [heq]; exact le_of_eq (hres_wit i₂ h2).1
      · exact le_of_lt ((hres_wit i₂ h2).2 k hk h)
    rw [← hdk] at hv0 hv1 hv2 hcomb hd_ge
    have hγ_nn : 0 ≤ 1 - α - β := by linarith
    have ht0 := mul_le_mul_of_nonneg_left hv0 hγ_nn
    have ht1 := mul_le_mul_of_nonneg_left hv1 hα
    have ht2 := mul_le_mul_of_nonneg_left hv2 hβ
    by_cases hk0 : k = i₀
    · have hs1 : idot (res[k]).1.n ((z₁.1 : ℚ), (z₁.2 : ℚ)) < (res[k]).1.b := (hres_wit i₁ h1).2 k hk (by omega)
      have hs2 : idot (res[k]).1.n ((z₂.1 : ℚ), (z₂.2 : ℚ)) < (res[k]).1.b := (hres_wit i₂ h2).2 k hk (by omega)
      by_cases hα0 : α = 0
      · have := mul_lt_mul_of_pos_left hs2 (by linarith : 0 < β); linarith
      · have := mul_lt_mul_of_pos_left hs1 (lt_of_le_of_ne hα (Ne.symm hα0)); linarith
    · by_cases hk1 : k = i₁
      · have hs0 : idot (res[k]).1.n ((z₀.1 : ℚ), (z₀.2 : ℚ)) < (res[k]).1.b := (hres_wit i₀ h0).2 k hk (by omega)
        have hs2 : idot (res[k]).1.n ((z₂.1 : ℚ), (z₂.2 : ℚ)) < (res[k]).1.b := (hres_wit i₂ h2).2 k hk (by omega)
        by_cases hβ0 : β = 0
        · have := mul_lt_mul_of_pos_left hs0 (by linarith : 0 < 1 - α - β); linarith
        · have := mul_lt_mul_of_pos_left hs2 (lt_of_le_of_ne hβ (Ne.symm hβ0)); linarith
      · have hs0 : idot (res[k]).1.n ((z₀.1 : ℚ), (z₀.2 : ℚ)) < (res[k]).1.b := (hres_wit i₀ h0).2 k hk hk0
        have hs1 : idot (res[k]).1.n ((z₁.1 : ℚ), (z₁.2 : ℚ)) < (res[k]).1.b := (hres_wit i₁ h1).2 k hk hk1
        by_cases hα0 : α = 0
        · have := mul_lt_mul_of_pos_left hs0 (by linarith : 0 < 1 - α - β); linarith
        · have := mul_lt_mul_of_pos_left hs1 (lt_of_le_of_ne hα (Ne.symm hα0)); linarith
  have hdet_ne : (z₁.1 - z₀.1) * (z₂.2 - z₀.2) - (z₁.2 - z₀.2) * (z₂.1 - z₀.1) ≠ 0 := by
    intro h0_det
    have hne01 : z₀ ≠ z₁ := fun h => by
      have e0 := (hres_wit i₀ h0).1; have e1 := (hres_wit i₁ h1).2 i₀ h0 h01
      dsimp [z₀, z₁] at h; rw [← h] at e1; linarith
    have hne02 : z₀ ≠ z₂ := fun h => by
      have e0 := (hres_wit i₀ h0).1; have e2 := (hres_wit i₂ h2).2 i₀ h0 h02
      dsimp [z₀, z₂] at h; rw [← h] at e2; linarith
    have hne12 : z₁ ≠ z₂ := fun h => by
      have e1 := (hres_wit i₁ h1).1; have e2 := (hres_wit i₂ h2).2 i₁ h1 h12
      dsimp [z₁, z₂] at h; rw [← h] at e2; linarith
    have hex_lam : ∃ lam : ℚ,
        ((z₂.1 - z₀.1 : ℤ) : ℚ) = lam * ((z₁.1 - z₀.1 : ℤ) : ℚ) ∧
        ((z₂.2 - z₀.2 : ℤ) : ℚ) = lam * ((z₁.2 - z₀.2 : ℤ) : ℚ) := by
      by_cases hx : z₁.1 - z₀.1 ≠ 0
      · refine ⟨((z₂.1 - z₀.1 : ℤ) : ℚ) / ((z₁.1 - z₀.1 : ℤ) : ℚ), by field_simp, ?_⟩
        have hxQ : ((z₁.1 - z₀.1 : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hx
        field_simp; have : ((z₁.1 - z₀.1 : ℤ) : ℚ) * ((z₂.2 - z₀.2 : ℤ) : ℚ) =
            ((z₁.2 - z₀.2 : ℤ) : ℚ) * ((z₂.1 - z₀.1 : ℤ) : ℚ) := by exact_mod_cast (show (z₁.1 - z₀.1) * (z₂.2 - z₀.2) = (z₁.2 - z₀.2) * (z₂.1 - z₀.1) by linarith)
        linarith
      · push Not at hx
        have hy : z₁.2 - z₀.2 ≠ 0 := fun hy0 => hne01 (Prod.ext (by omega) (by omega))
        have hx2 : z₂.1 - z₀.1 = 0 := by
          have : -(z₁.2 - z₀.2) * (z₂.1 - z₀.1) = 0 := by rw [hx] at h0_det; linarith
          exact (mul_eq_zero.mp this).resolve_left (neg_ne_zero.mpr hy)
        refine ⟨((z₂.2 - z₀.2 : ℤ) : ℚ) / ((z₁.2 - z₀.2 : ℤ) : ℚ), ?_, by field_simp⟩
        rw [hx, hx2]; simp
    obtain ⟨lam, hlam1, hlam2⟩ := hex_lam
    have hlam_ne0 : lam ≠ 0 := by
      intro h; rw [h, zero_mul] at hlam1 hlam2
      have h1' : z₂.1 - z₀.1 = 0 := by exact_mod_cast hlam1
      have h2' : z₂.2 - z₀.2 = 0 := by exact_mod_cast hlam2
      exact hne02 (Prod.ext (by omega) (by omega))
    have hlam_ne1 : lam ≠ 1 := by
      intro h; rw [h, one_mul] at hlam1 hlam2
      have h1' : z₂.1 - z₀.1 = z₁.1 - z₀.1 := by exact_mod_cast hlam1
      have h2' : z₂.2 - z₀.2 = z₁.2 - z₀.2 := by exact_mod_cast hlam2
      exact hne12 (Prod.ext (by omega) (by omega))
    have hlam1' : (z₂.1 : ℚ) - (z₀.1 : ℚ) = lam * ((z₁.1 : ℚ) - (z₀.1 : ℚ)) := by push_cast at hlam1; exact hlam1
    have hlam2' : (z₂.2 : ℚ) - (z₀.2 : ℚ) = lam * ((z₁.2 : ℚ) - (z₀.2 : ℚ)) := by push_cast at hlam2; exact hlam2
    rcases lt_or_gt_of_ne hlam_ne0 with hneg | hpos
    · have hd : 1 - lam ≠ 0 := by linarith
      have hcomb0 : idot (res[i₀]).1.n ((z₀.1 : ℚ), (z₀.2 : ℚ)) =
          ((-lam) / (1 - lam)) * idot (res[i₀]).1.n ((z₁.1 : ℚ), (z₁.2 : ℚ)) +
          (1 / (1 - lam)) * idot (res[i₀]).1.n ((z₂.1 : ℚ), (z₂.2 : ℚ)) := by
        dsimp [idot]; field_simp [hd]
        linear_combination -(((res[i₀]).1.n.1 : ℚ) * hlam1' + ((res[i₀]).1.n.2 : ℚ) * hlam2')
      have e0 := (hres_wit i₀ h0).1
      have e1 := (hres_wit i₁ h1).2 i₀ h0 h01
      have e2 := (hres_wit i₂ h2).2 i₀ h0 h02
      have hpos1 : 0 < (-lam) / (1 - lam) := div_pos (by linarith) (by linarith)
      have hpos2 : 0 < 1 / (1 - lam) := div_pos one_pos (by linarith)
      have hsum1 : (-lam) / (1 - lam) + 1 / (1 - lam) = 1 := by field_simp [hd]; ring
      have hlt1 := mul_lt_mul_of_pos_left e1 hpos1
      have hlt2 := mul_lt_mul_of_pos_left e2 hpos2
      have hsum_b : ((-lam) / (1 - lam)) * (res[i₀]).1.b + (1 / (1 - lam)) * (res[i₀]).1.b = (res[i₀]).1.b := by
        rw [← add_mul, hsum1, one_mul]
      dsimp [z₀, z₁, z₂] at hcomb0; linarith
    · rcases lt_or_gt_of_ne hlam_ne1 with hlt1 | hgt1
      · have hcomb2 : idot (res[i₂]).1.n ((z₂.1 : ℚ), (z₂.2 : ℚ)) =
            (1 - lam) * idot (res[i₂]).1.n ((z₀.1 : ℚ), (z₀.2 : ℚ)) +
            lam * idot (res[i₂]).1.n ((z₁.1 : ℚ), (z₁.2 : ℚ)) := by
          dsimp [idot]
          linear_combination ((res[i₂]).1.n.1 : ℚ) * hlam1' + ((res[i₂]).1.n.2 : ℚ) * hlam2'
        have e2 := (hres_wit i₂ h2).1
        have e0 := (hres_wit i₀ h0).2 i₂ h2 (Ne.symm h02)
        have e1 := (hres_wit i₁ h1).2 i₂ h2 (Ne.symm h12)
        have m0 := mul_lt_mul_of_pos_left e0 (by linarith : 0 < 1 - lam)
        have m1 := mul_lt_mul_of_pos_left e1 hpos
        dsimp [z₀, z₁, z₂] at hcomb2; linarith
      · have hd : lam ≠ 0 := by linarith
        have hcomb1 : idot (res[i₁]).1.n ((z₁.1 : ℚ), (z₁.2 : ℚ)) =
            (1 - 1 / lam) * idot (res[i₁]).1.n ((z₀.1 : ℚ), (z₀.2 : ℚ)) +
            (1 / lam) * idot (res[i₁]).1.n ((z₂.1 : ℚ), (z₂.2 : ℚ)) := by
          dsimp [idot]; field_simp [hd]
          linear_combination -(((res[i₁]).1.n.1 : ℚ) * hlam1' + ((res[i₁]).1.n.2 : ℚ) * hlam2')
        have e1 := (hres_wit i₁ h1).1
        have e0 := (hres_wit i₀ h0).2 i₁ h1 (Ne.symm h01)
        have e2 := (hres_wit i₂ h2).2 i₁ h1 h12
        have hpos1 : 0 < 1 / lam := div_pos one_pos hpos
        have hpos2 : 0 < 1 - 1 / lam := by rw [sub_pos, div_lt_one hpos]; exact hgt1
        have m0 := mul_lt_mul_of_pos_left e0 hpos2
        have m2 := mul_lt_mul_of_pos_left e2 hpos1
        dsimp [z₀, z₁, z₂] at hcomb1; linarith
  exact unimodular_triangle_2d z₀ z₁ z₂ hfree_tri hdet_ne

/-- Step 1 of Case 2: reduce a hollow slab-free polygon to 3 or 4 tight facets with unimodular witnesses. -/
private lemma hollow_facet_reduce {m : ℕ} (q : Fin m → ℚ × ℚ)
    (hsf : SlabFree q) (hhol : ∀ z : ℤ × ℤ, ¬ InStrictHull q z) :
    ∃ res : List (Facet2 × (ℤ × ℤ)),
      3 ≤ res.length ∧ res.length ≤ 4 ∧
      (∀ j, ∀ d ∈ res, idot d.1.n (q j) ≤ d.1.b) ∧
      (∀ z : ℤ × ℤ, ∃ d ∈ res, d.1.b ≤ idot d.1.n ((z.1 : ℚ), (z.2 : ℚ))) ∧
      (∀ i (hi : i < res.length),
        idot (res[i]).1.n (((res[i]).2.1 : ℚ), ((res[i]).2.2 : ℚ)) = (res[i]).1.b ∧
        ∀ j (hj : j < res.length), j ≠ i →
          idot (res[j]).1.n (((res[i]).2.1 : ℚ), ((res[i]).2.2 : ℚ)) < (res[j]).1.b) ∧
      (∀ (i₀ i₁ i₂ : ℕ) (h0 : i₀ < res.length) (h1 : i₁ < res.length) (h2 : i₂ < res.length),
        i₀ ≠ i₁ → i₁ ≠ i₂ → i₀ ≠ i₂ →
        let z₀ := (res[i₀]).2; let z₁ := (res[i₁]).2; let z₂ := (res[i₂]).2
        |(z₁.1 - z₀.1) * (z₂.2 - z₀.2) - (z₁.2 - z₀.2) * (z₂.1 - z₀.1)| = 1) := by
  classical
  have hm_ne : Nonempty (Fin m) := by
    obtain ⟨j, _⟩ := hsf 1 0 0 (Or.inl one_ne_zero); exact ⟨j⟩
  obtain ⟨jx0, _, hjx0⟩ := Finset.exists_min_image Finset.univ (fun j => (q j).1) Finset.univ_nonempty
  obtain ⟨jx1, _, hjx1⟩ := Finset.exists_max_image Finset.univ (fun j => (q j).1) Finset.univ_nonempty
  obtain ⟨jy0, _, hjy0⟩ := Finset.exists_min_image Finset.univ (fun j => (q j).2) Finset.univ_nonempty
  obtain ⟨jy1, _, hjy1⟩ := Finset.exists_max_image Finset.univ (fun j => (q j).2) Finset.univ_nonempty
  let xmin : ℚ := (q jx0).1; let xmax : ℚ := (q jx1).1
  let ymin : ℚ := (q jy0).2; let ymax : ℚ := (q jy1).2
  let fBox : List Facet2 :=
    [{ n := (1, 0), b := xmax, hn := Or.inl one_ne_zero },
     { n := (-1, 0), b := -xmin, hn := Or.inl (by norm_num) },
     { n := (0, 1), b := ymax, hn := Or.inr one_ne_zero },
     { n := (0, -1), b := -ymin, hn := Or.inr (by norm_num) }]
  have hsep_int : ∀ z : ℤ × ℤ, ∃ f : Facet2, (∀ j, idot f.n (q j) ≤ f.b) ∧ f.b ≤ idot f.n ((z.1 : ℚ), (z.2 : ℚ)) := by
    intro z
    have hnot := hhol z
    dsimp [InStrictHull] at hnot; push Not at hnot
    obtain ⟨u, v, huv, hle⟩ := hnot
    let D : ℤ := (u.den : ℤ) * (v.den : ℤ)
    have hD_pos : 0 < D := by positivity
    have hD_posQ : (0 : ℚ) < (D : ℚ) := by exact_mod_cast hD_pos
    let n₁ : ℤ := u.num * (v.den : ℤ)
    let n₂ : ℤ := v.num * (u.den : ℤ)
    have hn1Q : (n₁ : ℚ) = (D : ℚ) * u := by
      dsimp [n₁, D]; push_cast
      have : (u.den : ℚ) * u = (u.num : ℚ) := by linarith [Rat.mul_den_eq_num u]
      calc (u.num : ℚ) * (v.den : ℚ) = ((u.den : ℚ) * u) * (v.den : ℚ) := by rw [this]
        _ = (u.den : ℚ) * (v.den : ℚ) * u := by ring
    have hn2Q : (n₂ : ℚ) = (D : ℚ) * v := by
      dsimp [n₂, D]; push_cast
      have : (v.den : ℚ) * v = (v.num : ℚ) := by linarith [Rat.mul_den_eq_num v]
      calc (v.num : ℚ) * (u.den : ℚ) = ((v.den : ℚ) * v) * (u.den : ℚ) := by rw [this]
        _ = (u.den : ℚ) * (v.den : ℚ) * v := by ring
    have hn_ne : n₁ ≠ 0 ∨ n₂ ≠ 0 := by
      rcases huv with hu | hv
      · left; intro h0; have : (n₁ : ℚ) = 0 := by exact_mod_cast h0
        rw [hn1Q] at this; exact (mul_ne_zero (ne_of_gt hD_posQ) hu) this
      · right; intro h0; have : (n₂ : ℚ) = 0 := by exact_mod_cast h0
        rw [hn2Q] at this; exact (mul_ne_zero (ne_of_gt hD_posQ) hv) this
    refine ⟨{ n := (n₁, n₂), b := (idotZ (n₁, n₂) z : ℚ), hn := hn_ne }, ?_, ?_⟩
    · intro j
      have hlj := hle j
      have hmul : (D : ℚ) * (u * ((q j).1 - (z.1 : ℚ)) + v * ((q j).2 - (z.2 : ℚ))) ≤ 0 := by nlinarith
      dsimp [idot, idotZ]; push_cast
      rw [hn1Q, hn2Q]; linarith
    · dsimp [idot, idotZ]; push_cast; linarith
  choose fSep hfSepQ hfSepZ using hsep_int
  let boxPts : Finset (ℤ × ℤ) := (Finset.Icc ⌊xmin⌋ ⌈xmax⌉) ×ˢ (Finset.Icc ⌊ymin⌋ ⌈ymax⌉)
  let F₀ : List Facet2 := fBox ++ boxPts.toList.map fSep
  have hQ₀ : ∀ j, ∀ f ∈ F₀, idot f.n (q j) ≤ f.b := by
    intro j f hf
    rcases List.mem_append.mp hf with hf1 | hf2
    · simp only [fBox, List.mem_cons, List.not_mem_nil, or_false] at hf1
      rcases hf1 with rfl | rfl | rfl | rfl <;> dsimp [idot, xmin, xmax, ymin, ymax]
      · simpa using hjx1 j (Finset.mem_univ j)
      · have := hjx0 j (Finset.mem_univ j); linarith
      · simpa using hjy1 j (Finset.mem_univ j)
      · have := hjy0 j (Finset.mem_univ j); linarith
    · obtain ⟨z, _, rfl⟩ := List.mem_map.mp hf2; exact hfSepQ z j
  have hfree₀ : ∀ z : ℤ × ℤ, ∃ f ∈ F₀, f.b ≤ idot f.n ((z.1 : ℚ), (z.2 : ℚ)) := by
    intro z
    by_cases hz : z ∈ boxPts
    · refine ⟨fSep z, List.mem_append_right _ (List.mem_map.mpr ⟨z, Finset.mem_toList.mpr hz, rfl⟩), hfSepZ z⟩
    · simp only [boxPts, Finset.mem_product, Finset.mem_Icc] at hz
      by_cases hx1 : xmax ≤ (z.1 : ℚ)
      · exact ⟨{ n := (1, 0), b := xmax, hn := Or.inl one_ne_zero }, List.mem_append_left _ (by simp [fBox]), by simp [idot]; exact hx1⟩
      · by_cases hx0 : (z.1 : ℚ) ≤ xmin
        · exact ⟨{ n := (-1, 0), b := -xmin, hn := Or.inl (by norm_num) }, List.mem_append_left _ (by simp [fBox]), by simp [idot]; linarith⟩
        · by_cases hy1 : ymax ≤ (z.2 : ℚ)
          · exact ⟨{ n := (0, 1), b := ymax, hn := Or.inr one_ne_zero }, List.mem_append_left _ (by simp [fBox]), by simp [idot]; exact hy1⟩
          · by_cases hy0 : (z.2 : ℚ) ≤ ymin
            · exact ⟨{ n := (0, -1), b := -ymin, hn := Or.inr (by norm_num) }, List.mem_append_left _ (by simp [fBox]), by simp [idot]; linarith⟩
            · exfalso; push Not at hx1 hx0 hy1 hy0
              apply hz
              exact ⟨⟨Int.floor_le_iff.mpr (by linarith), Int.le_ceil_iff.mpr (by linarith)⟩,
                     ⟨Int.floor_le_iff.mpr (by linarith), Int.le_ceil_iff.mpr (by linarith)⟩⟩
  obtain ⟨res, hresQ, hres_free, hres_wit⟩ := facet_reduce_loop q F₀ []
    (fun _ _ h => by simp at h) hQ₀ (fun z => Or.inr (hfree₀ z)) (fun _ h => by simp at h)
  have hlen_le4 : res.length ≤ 4 := by
    by_contra hgt; push Not at hgt
    let par : Fin 5 → Fin 2 × Fin 2 := fun i =>
      let z := (res[i.val]'(by omega)).2
      (⟨(z.1 % 2).toNat, by have := Int.emod_lt_of_pos z.1 (by norm_num : (0 : ℤ) < 2); have := Int.emod_nonneg z.1 (by norm_num : (2 : ℤ) ≠ 0); omega⟩,
       ⟨(z.2 % 2).toNat, by have := Int.emod_lt_of_pos z.2 (by norm_num : (0 : ℤ) < 2); have := Int.emod_nonneg z.2 (by norm_num : (2 : ℤ) ≠ 0); omega⟩)
    have hcard : Fintype.card (Fin 2 × Fin 2) < Fintype.card (Fin 5) := by decide
    obtain ⟨i₁, i₂, hne, hpeq⟩ := Fintype.exists_ne_map_eq_of_card_lt par hcard
    let z₁ := (res[i₁.val]'(by omega)).2
    let z₂ := (res[i₂.val]'(by omega)).2
    have hmod1 : z₁.1 % 2 = z₂.1 % 2 := by
      have h1 := congrArg (fun p => (p.1.val : ℤ)) hpeq; dsimp [par] at h1
      have hn1 := Int.emod_nonneg z₁.1 (by norm_num : (2 : ℤ) ≠ 0)
      have hn2 := Int.emod_nonneg z₂.1 (by norm_num : (2 : ℤ) ≠ 0)
      rw [Int.toNat_of_nonneg hn1, Int.toNat_of_nonneg hn2] at h1; exact h1
    have hmod2 : z₁.2 % 2 = z₂.2 % 2 := by
      have h1 := congrArg (fun p => (p.2.val : ℤ)) hpeq; dsimp [par] at h1
      have hn1 := Int.emod_nonneg z₁.2 (by norm_num : (2 : ℤ) ≠ 0)
      have hn2 := Int.emod_nonneg z₂.2 (by norm_num : (2 : ℤ) ≠ 0)
      rw [Int.toNat_of_nonneg hn1, Int.toNat_of_nonneg hn2] at h1; exact h1
    let mid : ℤ × ℤ := ((z₁.1 + z₂.1) / 2, (z₁.2 + z₂.2) / 2)
    have hmid1 : (mid.1 : ℚ) = ((z₁.1 : ℚ) + (z₂.1 : ℚ)) / 2 := by
      have : 2 * mid.1 = z₁.1 + z₂.1 := by dsimp [mid]; omega
      have : (2 : ℚ) * (mid.1 : ℚ) = (z₁.1 : ℚ) + (z₂.1 : ℚ) := by exact_mod_cast this
      linarith
    have hmid2 : (mid.2 : ℚ) = ((z₁.2 : ℚ) + (z₂.2 : ℚ)) / 2 := by
      have : 2 * mid.2 = z₁.2 + z₂.2 := by dsimp [mid]; omega
      have : (2 : ℚ) * (mid.2 : ℚ) = (z₁.2 : ℚ) + (z₂.2 : ℚ) := by exact_mod_cast this
      linarith
    obtain ⟨d, hd_mem, hd_ge⟩ := hres_free mid
    obtain ⟨k, hk, hdk⟩ := List.getElem_of_mem hd_mem
    have hv1 : idot d.1.n ((z₁.1 : ℚ), (z₁.2 : ℚ)) ≤ d.1.b := by
      rw [← hdk]
      by_cases hki : k = i₁.val
      · have heq : res[k] = res[i₁.val]'(by omega) := by congr 1
        rw [heq]; exact le_of_eq (hres_wit i₁.val (by omega)).1
      · exact le_of_lt ((hres_wit i₁.val (by omega)).2 k hk hki)
    have hv2 : idot d.1.n ((z₂.1 : ℚ), (z₂.2 : ℚ)) ≤ d.1.b := by
      rw [← hdk]
      by_cases hki : k = i₂.val
      · have heq : res[k] = res[i₂.val]'(by omega) := by congr 1
        rw [heq]; exact le_of_eq (hres_wit i₂.val (by omega)).1
      · exact le_of_lt ((hres_wit i₂.val (by omega)).2 k hk hki)
    have hstrict : idot d.1.n ((z₁.1 : ℚ), (z₁.2 : ℚ)) < d.1.b ∨ idot d.1.n ((z₂.1 : ℚ), (z₂.2 : ℚ)) < d.1.b := by
      rw [← hdk]
      by_cases hki : k = i₁.val
      · right; exact (hres_wit i₂.val (by omega)).2 k hk (by intro h; apply hne; exact Fin.ext (by omega))
      · left; exact (hres_wit i₁.val (by omega)).2 k hk hki
    have hmid_val : idot d.1.n ((mid.1 : ℚ), (mid.2 : ℚ)) =
        (idot d.1.n ((z₁.1 : ℚ), (z₁.2 : ℚ)) + idot d.1.n ((z₂.1 : ℚ), (z₂.2 : ℚ))) / 2 := by
      dsimp [idot]; rw [hmid1, hmid2]; ring
    rcases hstrict with hs | hs <;> linarith
  have hlen_ge3 : 3 ≤ res.length := by
    have hnorec : ∀ v : ℤ × ℤ, (v.1 ≠ 0 ∨ v.2 ≠ 0) → ∃ d ∈ res, 0 < idotZ d.1.n v := by
      intro v hv
      obtain ⟨f, hf, hpos⟩ := no_recession_of_slabFree q hsf (res.map Prod.fst)
        (fun j f hf => by obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hf; exact hresQ j d hd)
        (fun z => by obtain ⟨d, hd, hge⟩ := hres_free z; exact ⟨d.1, List.mem_map.mpr ⟨d, hd, rfl⟩, hge⟩)
        v hv
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hf
      exact ⟨d, hd, hpos⟩
    by_contra hlt; push Not at hlt
    rcases hres_eq : res with _ | ⟨d₀, _ | ⟨d₁, _ | ⟨d₂, tl⟩⟩⟩
    · obtain ⟨d, hd, _⟩ := hnorec (1, 0) (Or.inl one_ne_zero); rw [hres_eq] at hd; simp at hd
    · obtain ⟨d, hd, hpos⟩ := hnorec (-d₀.1.n.1, -d₀.1.n.2)
        (by rcases d₀.1.hn with h | h; exact Or.inl (neg_ne_zero.mpr h); exact Or.inr (neg_ne_zero.mpr h))
      rw [hres_eq] at hd; simp at hd; rw [hd] at hpos; dsimp [idotZ] at hpos
      nlinarith [mul_self_nonneg d₀.1.n.1, mul_self_nonneg d₀.1.n.2]
    · let n₀ := d₀.1.n; let n₁ := d₁.1.n
      let vA : ℤ × ℤ := (-n₀.2, n₀.1)
      have hvA_ne : vA.1 ≠ 0 ∨ vA.2 ≠ 0 := by
        rcases d₀.1.hn with h | h; exact Or.inr h; exact Or.inl (neg_ne_zero.mpr h)
      have h0A : idotZ n₀ vA = 0 := by dsimp [idotZ, vA]; ring
      by_cases h1A : idotZ n₁ vA ≤ 0
      · obtain ⟨d, hd, hpos⟩ := hnorec vA hvA_ne
        rw [hres_eq] at hd; simp at hd
        rcases hd with rfl | rfl
        · change 0 < idotZ n₀ vA at hpos; omega
        · change 0 < idotZ n₁ vA at hpos; omega
      · obtain ⟨d, hd, hpos⟩ := hnorec (-vA.1, -vA.2)
          (by rcases hvA_ne with h | h; exact Or.inl (neg_ne_zero.mpr h); exact Or.inr (neg_ne_zero.mpr h))
        rw [hres_eq] at hd; simp at hd
        rcases hd with rfl | rfl
        · change 0 < idotZ n₀ (-vA.1, -vA.2) at hpos
          have : idotZ n₀ (-vA.1, -vA.2) = -idotZ n₀ vA := by dsimp [idotZ]; ring
          omega
        · change 0 < idotZ n₁ (-vA.1, -vA.2) at hpos
          have : idotZ n₁ (-vA.1, -vA.2) = -idotZ n₁ vA := by dsimp [idotZ]; ring
          omega
    · rw [hres_eq] at hlt; simp at hlt; omega
  exact ⟨res, hlen_ge3, hlen_le4, hresQ, hres_free, hres_wit,
    tight_facets_unimod res hres_free hres_wit⟩

/-- Step 2a of Case 2: 3 tight facets branch. -/
private lemma hollow_tri_branch {m : ℕ} (q : Fin m → ℚ × ℚ) (hsf : SlabFree q)
    (res : List (Facet2 × (ℤ × ℤ))) (hlen3 : res.length = 3)
    (hresQ : ∀ j, ∀ d ∈ res, idot d.1.n (q j) ≤ d.1.b)
    (hres_free : ∀ z : ℤ × ℤ, ∃ d ∈ res, d.1.b ≤ idot d.1.n ((z.1 : ℚ), (z.2 : ℚ)))
    (hres_wit : ∀ i (hi : i < res.length),
      idot (res[i]).1.n (((res[i]).2.1 : ℚ), ((res[i]).2.2 : ℚ)) = (res[i]).1.b ∧
      ∀ j (hj : j < res.length), j ≠ i →
        idot (res[j]).1.n (((res[i]).2.1 : ℚ), ((res[i]).2.2 : ℚ)) < (res[j]).1.b)
    (hdet012 : let z₀ := (res[0]'(by omega)).2; let z₁ := (res[1]'(by omega)).2; let z₂ := (res[2]'(by omega)).2
      |(z₁.1 - z₀.1) * (z₂.2 - z₀.2) - (z₁.2 - z₀.2) * (z₂.1 - z₀.1)| = 1) :
    ∃ i₀ i₁ i₂ : Fin m, SlabFree ![q i₀, q i₁, q i₂] := by
  let z₀ := (res[0]'(by omega)).2
  let z₁ := (res[1]'(by omega)).2
  let z₂ := (res[2]'(by omega)).2
  let v₁ : ℤ × ℤ := (z₁.1 - z₀.1, z₁.2 - z₀.2)
  let v₂ : ℤ × ℤ := (z₂.1 - z₀.1, z₂.2 - z₀.2)
  let s : ℤ := v₁.1 * v₂.2 - v₁.2 * v₂.1
  have hs_abs : |s| = 1 := hdet012
  have hs_sq : s * s = 1 := by
    rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hs_abs with h | h <;> (rw [h]; norm_num)
  let T : AffMap2 :=
    { a := s * v₂.2, b := -s * v₂.1, c := -s * v₁.2, d := s * v₁.1,
      t₁ := -(s * v₂.2 * z₀.1 - s * v₂.1 * z₀.2),
      t₂ := -(-s * v₁.2 * z₀.1 + s * v₁.1 * z₀.2),
      hdet := by
        have : s * v₂.2 * (s * v₁.1) - -s * v₂.1 * (-s * v₁.2) = (s * s) * s := by dsimp [s]; ring
        rw [this, hs_sq, one_mul]; exact hs_abs }
  have hsQ : ((v₁.1 : ℚ) * (v₂.2 : ℚ) - (v₁.2 : ℚ) * (v₂.1 : ℚ)) *
      ((v₁.1 : ℚ) * (v₂.2 : ℚ) - (v₁.2 : ℚ) * (v₂.1 : ℚ)) = 1 := by exact_mod_cast hs_sq
  have hT_dot : ∀ (n : ℤ × ℤ) (p : ℚ × ℚ),
      idot (idotZ n v₁, idotZ n v₂) (T.apply p) = idot n p - (idotZ n z₀ : ℚ) := by
    intro n p
    dsimp [idot, idotZ, T, AffMap2.apply, s]; push_cast
    linear_combination ((n.1 : ℚ) * p.1 + (n.2 : ℚ) * p.2 - ((n.1 : ℚ) * (z₀.1 : ℚ) + (n.2 : ℚ) * (z₀.2 : ℚ))) * hsQ
  let q' : Fin m → ℚ × ℚ := fun j => T.apply (q j)
  have hsf' : SlabFree q' := slabFree_of_affMap2 T q hsf
  let nf : ∀ i (hi : i < res.length), ℤ × ℤ := fun i hi => (idotZ (res[i]).1.n v₁, idotZ (res[i]).1.n v₂)
  have hnf_le : ∀ i (hi : i < res.length) (j : Fin m),
      idot (nf i hi) (q' j) ≤ (res[i]).1.b - (idotZ (res[i]).1.n z₀ : ℚ) := by
    intro i hi j; dsimp [q', nf]; rw [hT_dot]; linarith [hresQ j (res[i]) (List.getElem_mem hi)]
  have hnf_val : ∀ i (hi : i < res.length) (w : ℤ × ℤ),
      idot (nf i hi) ((w.1 : ℚ), (w.2 : ℚ)) =
      idot (res[i]).1.n (((z₀.1 + w.1 * v₁.1 + w.2 * v₂.1 : ℤ) : ℚ), ((z₀.2 + w.1 * v₁.2 + w.2 * v₂.2 : ℤ) : ℚ)) -
      (idotZ (res[i]).1.n z₀ : ℚ) := by
    intro i hi w
    dsimp [nf, idot, idotZ]; push_cast; ring
  let n₀ := nf 0 (by omega); let n₁ := nf 1 (by omega); let n₂ := nf 2 (by omega)
  let u₀ : ℤ := -n₀.1; let v₀ : ℤ := -n₀.2
  let u₁ : ℤ := n₁.1; let v₁' : ℤ := n₁.2
  let u₂ : ℤ := n₂.1; let v₂' : ℤ := n₂.2
  have hz1x : z₀.1 + 1 * v₁.1 + 0 * v₂.1 = z₁.1 := by dsimp [v₁]; ring
  have hz1y : z₀.2 + 1 * v₁.2 + 0 * v₂.2 = z₁.2 := by dsimp [v₁]; ring
  have hz2x : z₀.1 + 0 * v₁.1 + 1 * v₂.1 = z₂.1 := by dsimp [v₂]; ring
  have hz2y : z₀.2 + 0 * v₁.2 + 1 * v₂.2 = z₂.2 := by dsimp [v₂]; ring
  have hb0 : (res[0]'(by omega)).1.b - (idotZ (res[0]'(by omega)).1.n z₀ : ℚ) = 0 := by
    have := (hres_wit 0 (by omega)).1; dsimp [idot, idotZ, z₀] at this ⊢; push_cast; linarith
  have hb1 : (res[1]'(by omega)).1.b - (idotZ (res[1]'(by omega)).1.n z₀ : ℚ) = (u₁ : ℚ) := by
    have h1 := hnf_val 1 (by omega) (1, 0); dsimp at h1; rw [hz1x, hz1y] at h1
    have hw := (hres_wit 1 (by omega)).1
    dsimp [u₁, n₁, idot, z₁] at h1 hw ⊢; push_cast at h1; linarith
  have hb2 : (res[2]'(by omega)).1.b - (idotZ (res[2]'(by omega)).1.n z₀ : ℚ) = (v₂' : ℚ) := by
    have h1 := hnf_val 2 (by omega) (0, 1); dsimp at h1; rw [hz2x, hz2y] at h1
    have hw := (hres_wit 2 (by omega)).1
    dsimp [v₂', n₂, idot, z₂] at h1 hw ⊢; push_cast at h1; linarith
  have hu₀ : 0 < u₀ := by
    have h1 := hnf_val 0 (by omega) (1, 0); dsimp at h1; rw [hz1x, hz1y] at h1
    have hlt := (hres_wit 1 (by omega)).2 0 (by omega) (by omega)
    have : (n₀.1 : ℚ) < 0 := by dsimp [n₀, idot, z₁] at h1 hlt ⊢; linarith
    have : n₀.1 < 0 := by exact_mod_cast this
    omega
  have hv₀ : 0 < v₀ := by
    have h1 := hnf_val 0 (by omega) (0, 1); dsimp at h1; rw [hz2x, hz2y] at h1
    have hlt := (hres_wit 2 (by omega)).2 0 (by omega) (by omega)
    have : (n₀.2 : ℚ) < 0 := by dsimp [n₀, idot, z₂] at h1 hlt ⊢; linarith
    have : n₀.2 < 0 := by exact_mod_cast this
    omega
  have hu₁ : 0 < u₁ := by
    have hlt := (hres_wit 0 (by omega)).2 1 (by omega) (by omega)
    have : (0 : ℚ) < (u₁ : ℚ) := by dsimp [idot, idotZ, z₀] at hlt hb1; push_cast at hb1; linarith
    exact_mod_cast this
  have hv₁u₁ : v₁' < u₁ := by
    have h1 := hnf_val 1 (by omega) (0, 1); dsimp at h1; rw [hz2x, hz2y] at h1
    have hlt := (hres_wit 2 (by omega)).2 1 (by omega) (by omega)
    have : (v₁' : ℚ) < (u₁ : ℚ) := by dsimp [v₁', n₁, idot, z₂] at h1 hlt ⊢; linarith
    exact_mod_cast this
  have hv₂ : 0 < v₂' := by
    have hlt := (hres_wit 0 (by omega)).2 2 (by omega) (by omega)
    have : (0 : ℚ) < (v₂' : ℚ) := by dsimp [idot, idotZ, z₀] at hlt hb2; push_cast at hb2; linarith
    exact_mod_cast this
  have hu₂v₂ : u₂ < v₂' := by
    have h1 := hnf_val 2 (by omega) (1, 0); dsimp at h1; rw [hz1x, hz1y] at h1
    have hlt := (hres_wit 1 (by omega)).2 2 (by omega) (by omega)
    have : (u₂ : ℚ) < (v₂' : ℚ) := by dsimp [u₂, n₂, idot, z₁] at h1 hlt ⊢; linarith
    exact_mod_cast this
  have hlat : ∀ w : ℤ × ℤ,
      0 ≤ (n₀.1 : ℚ) * (w.1 : ℚ) + (n₀.2 : ℚ) * (w.2 : ℚ) ∨
      (u₁ : ℚ) ≤ (u₁ : ℚ) * (w.1 : ℚ) + (v₁' : ℚ) * (w.2 : ℚ) ∨
      (v₂' : ℚ) ≤ (u₂ : ℚ) * (w.1 : ℚ) + (v₂' : ℚ) * (w.2 : ℚ) := by
    intro w
    let z : ℤ × ℤ := (z₀.1 + w.1 * v₁.1 + w.2 * v₂.1, z₀.2 + w.1 * v₁.2 + w.2 * v₂.2)
    obtain ⟨d, hd_mem, hd_ge⟩ := hres_free z
    obtain ⟨k, hk, hdk⟩ := List.getElem_of_mem hd_mem
    have hk3 : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases hk3 with rfl | rfl | rfl
    · left; have := hnf_val 0 (by omega) w; rw [← hdk] at hd_ge; dsimp [n₀, idot, z] at this hd_ge ⊢; linarith
    · right; left; have := hnf_val 1 (by omega) w; rw [← hdk] at hd_ge; dsimp [u₁, v₁', n₁, idot, z] at this hd_ge ⊢; linarith
    · right; right; have := hnf_val 2 (by omega) w; rw [← hdk] at hd_ge; dsimp [u₂, v₂', n₂, idot, z] at this hd_ge ⊢; linarith
  have h11 : 0 ≤ v₁' ∨ 0 ≤ u₂ := by
    rcases hlat (1, 1) with h | h | h
    · exfalso; have h' : (n₀.1 : ℚ) + (n₀.2 : ℚ) ≥ 0 := by simpa using h
      have : n₀.1 + n₀.2 ≥ 0 := by exact_mod_cast h'
      omega
    · left; have h' : (u₁ : ℚ) ≤ (u₁ : ℚ) + (v₁' : ℚ) := by simpa using h
      have : (0 : ℚ) ≤ (v₁' : ℚ) := by linarith
      exact_mod_cast this
    · right; have h' : (v₂' : ℚ) ≤ (u₂ : ℚ) + (v₂' : ℚ) := by simpa using h
      have : (0 : ℚ) ≤ (u₂ : ℚ) := by linarith
      exact_mod_cast this
  have h1m1 : u₀ ≤ v₀ ∨ v₁' ≤ 0 := by
    rcases hlat (1, -1) with h | h | h
    · left; have h' : (0 : ℚ) ≤ (n₀.1 : ℚ) - (n₀.2 : ℚ) := by push_cast at h; linarith
      have : (0 : ℤ) ≤ n₀.1 - n₀.2 := by exact_mod_cast h'
      omega
    · right; have h' : (u₁ : ℚ) ≤ (u₁ : ℚ) - (v₁' : ℚ) := by push_cast at h; linarith
      have : (v₁' : ℚ) ≤ 0 := by linarith
      exact_mod_cast this
    · exfalso; have h' : (v₂' : ℚ) ≤ (u₂ : ℚ) - (v₂' : ℚ) := by push_cast at h; linarith
      have : v₂' ≤ u₂ - v₂' := by exact_mod_cast h'
      omega
  have hm11 : v₀ ≤ u₀ ∨ u₂ ≤ 0 := by
    rcases hlat (-1, 1) with h | h | h
    · left; have h' : (0 : ℚ) ≤ -(n₀.1 : ℚ) + (n₀.2 : ℚ) := by push_cast at h; linarith
      have : (0 : ℤ) ≤ -n₀.1 + n₀.2 := by exact_mod_cast h'
      omega
    · exfalso; have h' : (u₁ : ℚ) ≤ -(u₁ : ℚ) + (v₁' : ℚ) := by push_cast at h; linarith
      have : u₁ ≤ -u₁ + v₁' := by exact_mod_cast h'
      omega
    · right; have h' : (v₂' : ℚ) ≤ -(u₂ : ℚ) + (v₂' : ℚ) := by push_cast at h; linarith
      have : (u₂ : ℚ) ≤ 0 := by linarith
      exact_mod_cast this
  obtain ⟨i₀, i₁, i₂, htri'⟩ := tri_case_has_triangle q' hsf' u₀ v₀ u₁ v₁' u₂ v₂'
    hu₀ hv₀ hu₁ hv₁u₁ hv₂ hu₂v₂ h11 h1m1 hm11
    (fun j => by have := hnf_le 0 (by omega) j; dsimp [u₀, v₀, n₀, idot] at this ⊢; linarith)
    (fun j => by have := hnf_le 1 (by omega) j; dsimp [u₁, v₁', n₁, idot] at this ⊢; linarith)
    (fun j => by have := hnf_le 2 (by omega) j; dsimp [u₂, v₂', n₂, idot] at this ⊢; linarith)
  exact ⟨i₀, i₁, i₂, slabFree_affMap2_tri T (q i₀) (q i₁) (q i₂) htri'⟩

/-- Helper for 4-facet branch: given a full unimodular map sending the 4 witnesses to the unit square corners. -/
private lemma hollow_quad_from_corners {m : ℕ} (q : Fin m → ℚ × ℚ) (hsf : SlabFree q)
    (res : List (Facet2 × (ℤ × ℤ))) (hlen4 : res.length = 4)
    (hresQ : ∀ j, ∀ d ∈ res, idot d.1.n (q j) ≤ d.1.b)
    (hres_wit : ∀ i (hi : i < res.length),
      idot (res[i]).1.n (((res[i]).2.1 : ℚ), ((res[i]).2.2 : ℚ)) = (res[i]).1.b ∧
      ∀ j (hj : j < res.length), j ≠ i →
        idot (res[j]).1.n (((res[i]).2.1 : ℚ), ((res[i]).2.2 : ℚ)) < (res[j]).1.b)
    (Tfull : AffMap2) (p00 p10 p11 p01 : Fin 4)
    (h01 : p00 ≠ p10) (h03 : p00 ≠ p01) (h12 : p10 ≠ p11) (h23 : p11 ≠ p01)
    (hp00 : Tfull.apply (((res[p00.val]'(by omega)).2.1 : ℚ), ((res[p00.val]'(by omega)).2.2 : ℚ)) = (0, 0))
    (hp10 : Tfull.apply (((res[p10.val]'(by omega)).2.1 : ℚ), ((res[p10.val]'(by omega)).2.2 : ℚ)) = (1, 0))
    (hp11 : Tfull.apply (((res[p11.val]'(by omega)).2.1 : ℚ), ((res[p11.val]'(by omega)).2.2 : ℚ)) = (1, 1))
    (hp01 : Tfull.apply (((res[p01.val]'(by omega)).2.1 : ℚ), ((res[p01.val]'(by omega)).2.2 : ℚ)) = (0, 1)) :
    ∃ i₀ i₁ i₂ : Fin m, SlabFree ![q i₀, q i₁, q i₂] := by
  let sF : ℤ := Tfull.a * Tfull.d - Tfull.b * Tfull.c
  have hsF_sq : sF * sF = 1 := by
    rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp Tfull.hdet with h | h <;> (dsimp [sF]; rw [h]; norm_num)
  have hsFQ : ((Tfull.a : ℚ) * (Tfull.d : ℚ) - (Tfull.b : ℚ) * (Tfull.c : ℚ)) *
      ((Tfull.a : ℚ) * (Tfull.d : ℚ) - (Tfull.b : ℚ) * (Tfull.c : ℚ)) = 1 := by exact_mod_cast hsF_sq
  have hF_dot : ∀ (n : ℤ × ℤ) (x : ℚ × ℚ),
      let n' : ℤ × ℤ := (sF * (n.1 * Tfull.d - n.2 * Tfull.c), sF * (-n.1 * Tfull.b + n.2 * Tfull.a))
      idot n' (Tfull.apply x) - idot n' (Tfull.t₁, Tfull.t₂) = idot n x := by
    intro n x
    dsimp [idot, AffMap2.apply, sF]; push_cast
    linear_combination ((n.1 : ℚ) * x.1 + (n.2 : ℚ) * x.2) * hsFQ
  let qSq : Fin m → ℚ × ℚ := fun j => Tfull.apply (q j)
  let pullN : Fin 4 → ℤ × ℤ := fun p =>
    let n := (res[p.val]'(by omega)).1.n
    (sF * (n.1 * Tfull.d - n.2 * Tfull.c), sF * (-n.1 * Tfull.b + n.2 * Tfull.a))
  let pullB : Fin 4 → ℚ := fun p =>
    (res[p.val]'(by omega)).1.b + idot (pullN p) (Tfull.t₁, Tfull.t₂)
  have hpull_le : ∀ (p : Fin 4) (j : Fin m), idot (pullN p) (qSq j) ≤ pullB p := by
    intro p j
    have h1 := hF_dot (res[p.val]'(by omega)).1.n (q j)
    have h2 := hresQ j (res[p.val]'(by omega)) (List.getElem_mem (by omega))
    dsimp [qSq, pullN, pullB] at h1 ⊢; linarith
  have hpull_at : ∀ (p r : Fin 4),
      idot (pullN p) (Tfull.apply (((res[r.val]'(by omega)).2.1 : ℚ), ((res[r.val]'(by omega)).2.2 : ℚ))) - pullB p =
      idot (res[p.val]'(by omega)).1.n (((res[r.val]'(by omega)).2.1 : ℚ), ((res[r.val]'(by omega)).2.2 : ℚ)) -
      (res[p.val]'(by omega)).1.b := by
    intro p r
    have h1 := hF_dot (res[p.val]'(by omega)).1.n (((res[r.val]'(by omega)).2.1 : ℚ), ((res[r.val]'(by omega)).2.2 : ℚ))
    dsimp [pullN, pullB] at h1 ⊢; linarith
  let m0 := pullN p00; let m1 := pullN p10; let m2 := pullN p11; let m3 := pullN p01
  have hm0_00 : pullB p00 = 0 := by
    have h := hpull_at p00 p00; rw [hp00, (hres_wit p00.val (by omega)).1] at h
    simp [idot] at h; linarith
  have hm0_10 : (m0.1 : ℚ) < 0 := by
    have h := hpull_at p00 p10; rw [hp10, hm0_00] at h
    have hlt := (hres_wit p10.val (by omega)).2 p00.val (by omega) (Fin.val_ne_of_ne h01)
    simp only [idot, mul_one, mul_zero, add_zero, sub_zero] at h hlt
    change (m0.1 : ℚ) = _ at h; linarith
  have hm0_01 : (m0.2 : ℚ) < 0 := by
    have h := hpull_at p00 p01; rw [hp01, hm0_00] at h
    have hlt := (hres_wit p01.val (by omega)).2 p00.val (by omega) (Fin.val_ne_of_ne h03)
    simp only [idot, mul_one, mul_zero, zero_add, sub_zero] at h hlt
    change (m0.2 : ℚ) = _ at h; linarith
  have hm1_10 : pullB p10 = (m1.1 : ℚ) := by
    have h := hpull_at p10 p10; rw [hp10, (hres_wit p10.val (by omega)).1] at h
    simp only [idot, mul_one, mul_zero, add_zero, sub_self] at h
    change (m1.1 : ℚ) - pullB p10 = 0 at h; linarith
  have hm1_00 : 0 < (m1.1 : ℚ) := by
    have h := hpull_at p10 p00; rw [hp00, hm1_10] at h
    have hlt := (hres_wit p00.val (by omega)).2 p10.val (by omega) (Fin.val_ne_of_ne h01.symm)
    simp only [idot, mul_zero, add_zero, zero_sub] at h hlt; linarith
  have hm1_11 : (m1.2 : ℚ) < 0 := by
    have h := hpull_at p10 p11; rw [hp11, hm1_10] at h
    have hlt := (hres_wit p11.val (by omega)).2 p10.val (by omega) (Fin.val_ne_of_ne h12)
    simp only [idot, mul_one] at h hlt
    change (m1.1 : ℚ) + (m1.2 : ℚ) - (m1.1 : ℚ) = _ at h; linarith
  have hm2_11 : pullB p11 = (m2.1 : ℚ) + (m2.2 : ℚ) := by
    have h := hpull_at p11 p11; rw [hp11, (hres_wit p11.val (by omega)).1] at h
    simp only [idot, mul_one, sub_self] at h
    change (m2.1 : ℚ) + (m2.2 : ℚ) - pullB p11 = 0 at h; linarith
  have hm2_10 : 0 < (m2.2 : ℚ) := by
    have h := hpull_at p11 p10; rw [hp10, hm2_11] at h
    have hlt := (hres_wit p10.val (by omega)).2 p11.val (by omega) (Fin.val_ne_of_ne h12.symm)
    simp only [idot, mul_one, mul_zero, add_zero] at h hlt
    change (m2.1 : ℚ) - ((m2.1 : ℚ) + (m2.2 : ℚ)) = _ at h; linarith
  have hm2_01 : 0 < (m2.1 : ℚ) := by
    have h := hpull_at p11 p01; rw [hp01, hm2_11] at h
    have hlt := (hres_wit p01.val (by omega)).2 p11.val (by omega) (Fin.val_ne_of_ne h23)
    simp only [idot, mul_one, mul_zero, zero_add] at h hlt
    change (m2.2 : ℚ) - ((m2.1 : ℚ) + (m2.2 : ℚ)) = _ at h; linarith
  have hm3_01 : pullB p01 = (m3.2 : ℚ) := by
    have h := hpull_at p01 p01; rw [hp01, (hres_wit p01.val (by omega)).1] at h
    simp only [idot, mul_one, mul_zero, zero_add, sub_self] at h
    change (m3.2 : ℚ) - pullB p01 = 0 at h; linarith
  have hm3_00 : 0 < (m3.2 : ℚ) := by
    have h := hpull_at p01 p00; rw [hp00, hm3_01] at h
    have hlt := (hres_wit p00.val (by omega)).2 p01.val (by omega) (Fin.val_ne_of_ne h03.symm)
    simp only [idot, mul_zero, add_zero, zero_sub] at h hlt; linarith
  have hm3_11 : (m3.1 : ℚ) < 0 := by
    have h := hpull_at p01 p11; rw [hp11, hm3_01] at h
    have hlt := (hres_wit p11.val (by omega)).2 p01.val (by omega) (Fin.val_ne_of_ne h23.symm)
    simp only [idot, mul_one] at h hlt
    change (m3.1 : ℚ) + (m3.2 : ℚ) - (m3.2 : ℚ) = _ at h; linarith
  obtain ⟨i₀, i₁, i₂, htri⟩ := quad_case_has_triangle qSq (slabFree_of_affMap2 Tfull q hsf)
    (-m0.1) (-m0.2) m1.1 (-m1.2) m2.1 m2.2 (-m3.1) m3.2
    (neg_pos.mpr (by exact_mod_cast hm0_10))
    (neg_pos.mpr (by exact_mod_cast hm0_01))
    (by exact_mod_cast hm1_00)
    (neg_pos.mpr (by exact_mod_cast hm1_11))
    (by exact_mod_cast hm2_01)
    (by exact_mod_cast hm2_10)
    (neg_pos.mpr (by exact_mod_cast hm3_11))
    (by exact_mod_cast hm3_00)
    (fun j => by have := hpull_le p00 j; rw [hm0_00] at this; dsimp [m0, idot] at this ⊢; linarith)
    (fun j => by have := hpull_le p10 j; rw [hm1_10] at this; dsimp [m1, idot] at this ⊢; linarith)
    (fun j => by have := hpull_le p11 j; rw [hm2_11] at this; dsimp [m2, idot] at this ⊢; linarith)
    (fun j => by have := hpull_le p01 j; rw [hm3_01] at this; dsimp [m3, idot] at this ⊢; linarith)
  exact ⟨i₀, i₁, i₂, slabFree_affMap2_tri Tfull (q i₀) (q i₁) (q i₂) htri⟩

/-- Step 2b of Case 2: 4 tight facets branch. -/
private lemma hollow_quad_branch {m : ℕ} (q : Fin m → ℚ × ℚ) (hsf : SlabFree q)
    (res : List (Facet2 × (ℤ × ℤ))) (hlen4 : res.length = 4)
    (hresQ : ∀ j, ∀ d ∈ res, idot d.1.n (q j) ≤ d.1.b)
    (hres_wit : ∀ i (hi : i < res.length),
      idot (res[i]).1.n (((res[i]).2.1 : ℚ), ((res[i]).2.2 : ℚ)) = (res[i]).1.b ∧
      ∀ j (hj : j < res.length), j ≠ i →
        idot (res[j]).1.n (((res[i]).2.1 : ℚ), ((res[i]).2.2 : ℚ)) < (res[j]).1.b)
    (htri_unimod : ∀ (i₀ i₁ i₂ : ℕ) (h0 : i₀ < res.length) (h1 : i₁ < res.length) (h2 : i₂ < res.length),
      i₀ ≠ i₁ → i₁ ≠ i₂ → i₀ ≠ i₂ →
      let z₀ := (res[i₀]).2; let z₁ := (res[i₁]).2; let z₂ := (res[i₂]).2
      |(z₁.1 - z₀.1) * (z₂.2 - z₀.2) - (z₁.2 - z₀.2) * (z₂.1 - z₀.1)| = 1) :
    ∃ i₀ i₁ i₂ : Fin m, SlabFree ![q i₀, q i₁, q i₂] := by
  let z₀ := (res[0]'(by omega)).2
  let z₁ := (res[1]'(by omega)).2
  let z₂ := (res[2]'(by omega)).2
  let z₃ := (res[3]'(by omega)).2
  let v₁ : ℤ × ℤ := (z₁.1 - z₀.1, z₁.2 - z₀.2)
  let v₂ : ℤ × ℤ := (z₂.1 - z₀.1, z₂.2 - z₀.2)
  have hdet012 : |v₁.1 * v₂.2 - v₁.2 * v₂.1| = 1 :=
    htri_unimod 0 1 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  let s : ℤ := v₁.1 * v₂.2 - v₁.2 * v₂.1
  have hs_sq : s * s = 1 := by
    rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hdet012 with h | h <;> (dsimp [s]; rw [h]; norm_num)
  let T : AffMap2 :=
    { a := s * v₂.2, b := -s * v₂.1, c := -s * v₁.2, d := s * v₁.1,
      t₁ := -(s * v₂.2 * z₀.1 - s * v₂.1 * z₀.2),
      t₂ := -(-s * v₁.2 * z₀.1 + s * v₁.1 * z₀.2),
      hdet := by
        have : s * v₂.2 * (s * v₁.1) - -s * v₂.1 * (-s * v₁.2) = (s * s) * s := by dsimp [s]; ring
        rw [this, hs_sq, one_mul]; exact hdet012 }
  let Tz : (ℤ × ℤ) → (ℤ × ℤ) := fun z =>
    (s * v₂.2 * (z.1 - z₀.1) - s * v₂.1 * (z.2 - z₀.2),
     -s * v₁.2 * (z.1 - z₀.1) + s * v₁.1 * (z.2 - z₀.2))
  have hTz_apply : ∀ z : ℤ × ℤ, T.apply ((z.1 : ℚ), (z.2 : ℚ)) = (((Tz z).1 : ℚ), ((Tz z).2 : ℚ)) := by
    intro z; ext <;> (dsimp [T, Tz, AffMap2.apply]; push_cast; ring)
  have hTz_inv : ∀ w : ℤ × ℤ, Tz (z₀.1 + w.1 * v₁.1 + w.2 * v₂.1, z₀.2 + w.1 * v₁.2 + w.2 * v₂.2) = w := by
    intro w; ext <;> dsimp [Tz]
    · calc s * v₂.2 * (z₀.1 + w.1 * v₁.1 + w.2 * v₂.1 - z₀.1) - s * v₂.1 * (z₀.2 + w.1 * v₁.2 + w.2 * v₂.2 - z₀.2)
          = (s * s) * w.1 := by dsimp [s]; ring
        _ = w.1 := by rw [hs_sq, one_mul]
    · calc -s * v₁.2 * (z₀.1 + w.1 * v₁.1 + w.2 * v₂.1 - z₀.1) + s * v₁.1 * (z₀.2 + w.1 * v₁.2 + w.2 * v₂.2 - z₀.2)
          = (s * s) * w.2 := by dsimp [s]; ring
        _ = w.2 := by rw [hs_sq, one_mul]
  let w₃ : ℤ × ℤ := Tz z₃
  have hd013 : |(z₁.1 - z₀.1) * (z₃.2 - z₀.2) - (z₁.2 - z₀.2) * (z₃.1 - z₀.1)| = 1 :=
    htri_unimod 0 1 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hd023 : |(z₂.1 - z₀.1) * (z₃.2 - z₀.2) - (z₂.2 - z₀.2) * (z₃.1 - z₀.1)| = 1 :=
    htri_unimod 0 2 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hd123 : |(z₂.1 - z₁.1) * (z₃.2 - z₁.2) - (z₂.2 - z₁.2) * (z₃.1 - z₁.1)| = 1 :=
    htri_unimod 1 2 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hz3_eq1 : z₃.1 - z₀.1 = w₃.1 * v₁.1 + w₃.2 * v₂.1 := by
    have h1 : w₃.1 * v₁.1 + w₃.2 * v₂.1 = (s * s) * (z₃.1 - z₀.1) := by dsimp [w₃, Tz, s]; ring
    rw [h1, hs_sq, one_mul]
  have hz3_eq2 : z₃.2 - z₀.2 = w₃.1 * v₁.2 + w₃.2 * v₂.2 := by
    have h1 : w₃.1 * v₁.2 + w₃.2 * v₂.2 = (s * s) * (z₃.2 - z₀.2) := by dsimp [w₃, Tz, s]; ring
    rw [h1, hs_sq, one_mul]
  have hw3_y : |w₃.2| = 1 := by
    have h1 : (z₁.1 - z₀.1) * (z₃.2 - z₀.2) - (z₁.2 - z₀.2) * (z₃.1 - z₀.1) = s * w₃.2 := by
      change v₁.1 * (z₃.2 - z₀.2) - v₁.2 * (z₃.1 - z₀.1) = s * w₃.2
      rw [hz3_eq1, hz3_eq2]; dsimp [s]; ring
    rw [h1, abs_mul] at hd013
    have hs1 : |s| = 1 := hdet012
    rw [hs1, one_mul] at hd013; exact hd013
  have hw3_x : |w₃.1| = 1 := by
    have h1 : (z₂.1 - z₀.1) * (z₃.2 - z₀.2) - (z₂.2 - z₀.2) * (z₃.1 - z₀.1) = -s * w₃.1 := by
      change v₂.1 * (z₃.2 - z₀.2) - v₂.2 * (z₃.1 - z₀.1) = -s * w₃.1
      rw [hz3_eq1, hz3_eq2]; dsimp [s]; ring
    rw [h1, abs_mul, abs_neg] at hd023
    have hs1 : |s| = 1 := hdet012
    rw [hs1, one_mul] at hd023; exact hd023
  have hw3_sum : |1 - w₃.1 - w₃.2| = 1 := by
    have h1 : (z₂.1 - z₁.1) * (z₃.2 - z₁.2) - (z₂.2 - z₁.2) * (z₃.1 - z₁.1) = s * (1 - w₃.1 - w₃.2) := by
      have hv21_1 : z₂.1 - z₁.1 = v₂.1 - v₁.1 := by dsimp [v₁, v₂]; ring
      have hv21_2 : z₂.2 - z₁.2 = v₂.2 - v₁.2 := by dsimp [v₁, v₂]; ring
      have hv31_1 : z₃.1 - z₁.1 = (z₃.1 - z₀.1) - v₁.1 := by dsimp [v₁]; ring
      have hv31_2 : z₃.2 - z₁.2 = (z₃.2 - z₀.2) - v₁.2 := by dsimp [v₁]; ring
      rw [hv21_1, hv21_2, hv31_1, hv31_2, hz3_eq1, hz3_eq2]; dsimp [s]; ring
    rw [h1, abs_mul] at hd123
    have hs1 : |s| = 1 := hdet012
    rw [hs1, one_mul] at hd123; exact hd123
  have hcomp_apply : ∀ (Smap : AffMap2) (z : ℤ × ℤ),
      (Smap.comp T).apply ((z.1 : ℚ), (z.2 : ℚ)) = Smap.apply (((Tz z).1 : ℚ), ((Tz z).2 : ℚ)) := by
    intro Smap z; rw [AffMap2.comp_apply, hTz_apply z]
  have hTz0 : Tz z₀ = (0, 0) := by have := hTz_inv (0, 0); simpa using this
  have hTz1 : Tz z₁ = (1, 0) := by
    have h := hTz_inv (1, 0)
    have hz : (z₀.1 + 1 * v₁.1 + 0 * v₂.1, z₀.2 + 1 * v₁.2 + 0 * v₂.2) = z₁ := by ext <;> dsimp [v₁] <;> ring
    rw [hz] at h; exact h
  have hTz2 : Tz z₂ = (0, 1) := by
    have h := hTz_inv (0, 1)
    have hz : (z₀.1 + 0 * v₁.1 + 1 * v₂.1, z₀.2 + 0 * v₁.2 + 1 * v₂.2) = z₂ := by ext <;> dsimp [v₂] <;> ring
    rw [hz] at h; exact h
  rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hw3_x with hx1 | hxm1 <;>
  rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hw3_y with hy1 | hym1
  · let Smap : AffMap2 := { a := 1, b := 0, c := 0, d := 1, t₁ := 0, t₂ := 0, hdet := by norm_num }
    exact hollow_quad_from_corners q hsf res hlen4 hresQ hres_wit (Smap.comp T) 0 1 3 2
      (by decide) (by decide) (by decide) (by decide)
      (by rw [hcomp_apply]; change Smap.apply ((Tz z₀).1, (Tz z₀).2) = (0, 0); rw [hTz0]; simp [Smap, AffMap2.apply])
      (by rw [hcomp_apply]; change Smap.apply ((Tz z₁).1, (Tz z₁).2) = (1, 0); rw [hTz1]; simp [Smap, AffMap2.apply])
      (by rw [hcomp_apply]; change Smap.apply (w₃.1, w₃.2) = (1, 1); rw [hx1, hy1]; simp [Smap, AffMap2.apply])
      (by rw [hcomp_apply]; change Smap.apply ((Tz z₂).1, (Tz z₂).2) = (0, 1); rw [hTz2]; simp [Smap, AffMap2.apply])
  · let Smap : AffMap2 := { a := 1, b := 0, c := 1, d := 1, t₁ := 0, t₂ := 0, hdet := by norm_num }
    exact hollow_quad_from_corners q hsf res hlen4 hresQ hres_wit (Smap.comp T) 0 3 1 2
      (by decide) (by decide) (by decide) (by decide)
      (by rw [hcomp_apply]; change Smap.apply ((Tz z₀).1, (Tz z₀).2) = (0, 0); rw [hTz0]; simp [Smap, AffMap2.apply])
      (by rw [hcomp_apply]; change Smap.apply (w₃.1, w₃.2) = (1, 0); rw [hx1, hym1]; simp [Smap, AffMap2.apply])
      (by rw [hcomp_apply]; change Smap.apply ((Tz z₁).1, (Tz z₁).2) = (1, 1); rw [hTz1]; simp [Smap, AffMap2.apply])
      (by rw [hcomp_apply]; change Smap.apply ((Tz z₂).1, (Tz z₂).2) = (0, 1); rw [hTz2]; simp [Smap, AffMap2.apply])
  · let Smap : AffMap2 := { a := 1, b := 1, c := 0, d := 1, t₁ := 0, t₂ := 0, hdet := by norm_num }
    exact hollow_quad_from_corners q hsf res hlen4 hresQ hres_wit (Smap.comp T) 0 1 2 3
      (by decide) (by decide) (by decide) (by decide)
      (by rw [hcomp_apply]; change Smap.apply ((Tz z₀).1, (Tz z₀).2) = (0, 0); rw [hTz0]; simp [Smap, AffMap2.apply])
      (by rw [hcomp_apply]; change Smap.apply ((Tz z₁).1, (Tz z₁).2) = (1, 0); rw [hTz1]; simp [Smap, AffMap2.apply])
      (by rw [hcomp_apply]; change Smap.apply ((Tz z₂).1, (Tz z₂).2) = (1, 1); rw [hTz2]; simp [Smap, AffMap2.apply])
      (by rw [hcomp_apply]; change Smap.apply (w₃.1, w₃.2) = (0, 1); rw [hxm1, hy1]; simp [Smap, AffMap2.apply])
  · rw [hxm1, hym1] at hw3_sum; norm_num at hw3_sum

/-- Main Case 2 Theorem: every hollow slab-free 2D rational polygon contains a slab-free triangle. -/
private lemma hollow_slab_free_has_triangle {m : ℕ} (q : Fin m → ℚ × ℚ)
    (hsf : SlabFree q) (hhol : ∀ z : ℤ × ℤ, ¬ InStrictHull q z) :
    ∃ i₀ i₁ i₂ : Fin m, SlabFree ![q i₀, q i₁, q i₂] := by
  obtain ⟨res, hge3, hle4, hresQ, hres_free, hres_wit, htri_unimod⟩ := hollow_facet_reduce q hsf hhol
  by_cases hlen3 : res.length = 3
  · exact hollow_tri_branch q hsf res hlen3 hresQ hres_free hres_wit
      (htri_unimod 0 1 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  · exact hollow_quad_branch q hsf res (by omega) hresQ hres_wit htri_unimod

/-! ### Part 8: Main Pure 3D Gale Theorem (`pure_3d_gale_bound`) -/

private theorem pure_3d_gale_bound {m : ℕ} (M : Matrix (Fin m) (Fin 3) ℤ) (γ : Fin 3 → ℤ)
    (ha : ∀ j, 0 < M j 0) (hγ : 0 < γ 0)
    (hatom : ∀ t : Fin 3 → ℤ, (∀ j, 0 ≤ (M *ᵥ t) j ∧ (M *ᵥ t) j ≤ M j 0) → t = 0 ∨ t = ![1, 0, 0]) :
    ∃ j₁ j₂ : Fin m, j₁ ≠ j₂ ∧ γ 0 ≤ |(Matrix.of ![γ, M j₁, M j₂]).det| := by
  let q : Fin m → ℚ × ℚ := fun j => ((M j 1 : ℚ) / (M j 0 : ℚ), (M j 2 : ℚ) / (M j 0 : ℚ))
  have hsf : SlabFree q := by
    intro y₁ y₂ k hy
    by_contra h
    push Not at h
    let t : Fin 3 → ℤ := ![-k, y₁, y₂]
    have hMt : ∀ j : Fin m, 0 ≤ (M *ᵥ t) j ∧ (M *ᵥ t) j ≤ M j 0 := by
      intro j
      have hj := h j
      have haQ : (0 : ℚ) < (M j 0 : ℚ) := by exact_mod_cast ha j
      have hval : ((M *ᵥ t) j : ℚ) = (M j 0 : ℚ) * ((y₁ : ℚ) * (q j).1 + (y₂ : ℚ) * (q j).2 - (k : ℚ)) := by
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, t, q,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        push_cast; field_simp; ring
      have h0Q : (0 : ℚ) ≤ ((M *ᵥ t) j : ℚ) := by rw [hval]; nlinarith
      have h1Q : ((M *ᵥ t) j : ℚ) ≤ (M j 0 : ℚ) := by rw [hval]; nlinarith
      exact ⟨by exact_mod_cast h0Q, by exact_mod_cast h1Q⟩
    rcases hatom t hMt with ht0 | ht1
    · have h1 : y₁ = 0 := by have := congrFun ht0 1; simpa [t] using this
      have h2 : y₂ = 0 := by have := congrFun ht0 2; simpa [t] using this
      rcases hy with h' | h' <;> exact h' (by assumption)
    · have h1 : y₁ = 0 := by have := congrFun ht1 1; simpa [t] using this
      have h2 : y₂ = 0 := by have := congrFun ht1 2; simpa [t] using this
      rcases hy with h' | h' <;> exact h' (by assumption)
  by_cases hint : ∃ z : ℤ × ℤ, InStrictHull q z
  · -- Case 1: Interior lattice point z ∈ int(conv(q)) → 2D Steinitz → weighted-Pick 3- or 4-cycle!
    obtain ⟨z, hz⟩ := hint
    let p : Fin m → ℚ × ℚ := fun j => ((q j).1 - (z.1 : ℚ), (q j).2 - (z.2 : ℚ))
    rcases steinitz_2d p hz with ⟨i₀, i₁, i₂, h01, h12, h20⟩ | ⟨i₀, i₁, i₂, i₃, h01, h12, h23, h30⟩
    · exact weighted_pick_cycle_3 M γ ha hγ z i₀ i₁ i₂ h01 h12 h20
    · exact weighted_pick_cycle_4 M γ ha hγ z i₀ i₁ i₂ i₃ h01 h12 h23 h30
  · -- Case 2: Hollow slab-free polygon → extract 3-vertex slab-free triangle → 3D pigeonhole → weighted_pick_3!
    push Not at hint
    obtain ⟨i₀, i₁, i₂, hsf3⟩ := hollow_slab_free_has_triangle q hsf hint
    let MS : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of ![M i₀, M i₁, M i₂]
    have hMS_ha : ∀ t : Fin 3, 0 < MS t 0 := by
      intro t; fin_cases t <;> simp [MS, ha]
    have hMS_atom : ∀ t : Fin 3 → ℤ, (∀ r : Fin 3, 0 ≤ (MS *ᵥ t) r ∧ (MS *ᵥ t) r ≤ MS r 0) →
        t = 0 ∨ t = ![1, 0, 0] := by
      intro t ht
      by_cases hy : t 1 ≠ 0 ∨ t 2 ≠ 0
      · exfalso
        obtain ⟨r, hr⟩ := hsf3 (t 1) (t 2) (-t 0) hy
        have hrt := ht r
        have hval : ((MS *ᵥ t) r : ℚ) = (MS r 0 : ℚ) * ((t 1 : ℚ) * (![q i₀, q i₁, q i₂] r).1 + (t 2 : ℚ) * (![q i₀, q i₁, q i₂] r).2 - ((-t 0 : ℤ) : ℚ)) := by
          have ha0 : (0 : ℚ) < (M i₀ 0 : ℚ) := by exact_mod_cast ha i₀
          have ha1 : (0 : ℚ) < (M i₁ 0 : ℚ) := by exact_mod_cast ha i₁
          have ha2 : (0 : ℚ) < (M i₂ 0 : ℚ) := by exact_mod_cast ha i₂
          fin_cases r <;> (simp [MS, Matrix.mulVec, dotProduct, Fin.sum_univ_three, q]; field_simp; ring)
        have haQ : (0 : ℚ) < (MS r 0 : ℚ) := by exact_mod_cast hMS_ha r
        have h0Q : (0 : ℚ) ≤ ((MS *ᵥ t) r : ℚ) := by exact_mod_cast hrt.1
        have h1Q : ((MS *ᵥ t) r : ℚ) ≤ (MS r 0 : ℚ) := by exact_mod_cast hrt.2
        rcases hr with hlt | hgt <;> nlinarith
      · push Not at hy
        have h0 := ht 0
        have hMt0 : (MS *ᵥ t) 0 = MS 0 0 * t 0 := by
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hy.1, hy.2]
        rw [hMt0] at h0
        have ha0 := hMS_ha 0
        have ht0_ge : 0 ≤ t 0 := by nlinarith
        have ht0_le : t 0 ≤ 1 := by nlinarith
        have ht0_rng : t 0 = 0 ∨ t 0 = 1 := by omega
        rcases ht0_rng with h | h
        · left; funext idx; fin_cases idx <;> simp [h, hy.1, hy.2]
        · right; funext idx; fin_cases idx <;> simp [h, hy.1, hy.2]
    have hMS_det : MS.det ≠ 0 := by
      intro hdet0
      -- If MS.det = 0, there is a nonzero integer vector in ker(MS), contradicting hMS_atom!
      -- Use cross product of rows 0, 1 (or 0, 2, or 1, 2):
      let c01 : Fin 3 → ℤ := ![MS 0 1 * MS 1 2 - MS 0 2 * MS 1 1,
                               MS 0 2 * MS 1 0 - MS 0 0 * MS 1 2,
                               MS 0 0 * MS 1 1 - MS 0 1 * MS 1 0]
      have hc01_ker : MS *ᵥ c01 = 0 := by
        funext r; fin_cases r
        · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, c01]; ring
        · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, c01]; ring
        · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, c01]
          have hd : MS.det = MS 2 0 * (MS 0 1 * MS 1 2 - MS 0 2 * MS 1 1) +
                             MS 2 1 * (MS 0 2 * MS 1 0 - MS 0 0 * MS 1 2) +
                             MS 2 2 * (MS 0 0 * MS 1 1 - MS 0 1 * MS 1 0) := by
            rw [Matrix.det_fin_three]; ring
          linarith
      by_cases hc01_ne : c01 ≠ 0
      · rcases hMS_atom c01 (fun r => by rw [congrFun hc01_ker r]; exact ⟨le_rfl, le_of_lt (hMS_ha r)⟩) with h0 | h1
        · exact hc01_ne h0
        · have h0 := congrFun hc01_ker 0
          rw [h1] at h0; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0
          linarith [hMS_ha 0]
      · push Not at hc01_ne
        -- Rows 0 and 1 are proportional: t = ![MS 0 1, -MS 0 0, 0] is orthogonal to BOTH row 0 and row 1?
        -- Wait: c01 = 0 means MS 0 0 * MS 1 1 = MS 0 1 * MS 1 0 and MS 0 0 * MS 1 2 = MS 0 2 * MS 1 0!
        -- So q i₀ = q i₁! Then pick t = ![0, ...] perpendicular to row 0 and row 2!
        let c02 : Fin 3 → ℤ := ![MS 0 1 * MS 2 2 - MS 0 2 * MS 2 1,
                                 MS 0 2 * MS 2 0 - MS 0 0 * MS 2 2,
                                 MS 0 0 * MS 2 1 - MS 0 1 * MS 2 0]
        have hc02_ker : MS *ᵥ c02 = 0 := by
          have e1 : MS 0 0 * MS 1 1 = MS 0 1 * MS 1 0 := by
            have := congrFun hc01_ne 2; simp [c01] at this; linarith
          have e2 : MS 0 0 * MS 1 2 = MS 0 2 * MS 1 0 := by
            have := congrFun hc01_ne 1; simp [c01] at this; linarith
          funext r; fin_cases r
          · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, c02]; ring
          · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, c02]
            have hmul : MS 0 0 * (MS 1 0 * (MS 0 1 * MS 2 2 - MS 0 2 * MS 2 1) +
                                  MS 1 1 * (MS 0 2 * MS 2 0 - MS 0 0 * MS 2 2) +
                                  MS 1 2 * (MS 0 0 * MS 2 1 - MS 0 1 * MS 2 0)) = 0 := by
              calc MS 0 0 * (MS 1 0 * (MS 0 1 * MS 2 2 - MS 0 2 * MS 2 1) +
                             MS 1 1 * (MS 0 2 * MS 2 0 - MS 0 0 * MS 2 2) +
                             MS 1 2 * (MS 0 0 * MS 2 1 - MS 0 1 * MS 2 0))
                  = (MS 0 0 * MS 1 1 - MS 0 1 * MS 1 0) * (MS 0 2 * MS 2 0 - MS 0 0 * MS 2 2) +
                    (MS 0 0 * MS 1 2 - MS 0 2 * MS 1 0) * (MS 0 0 * MS 2 1 - MS 0 1 * MS 2 0) := by ring
                _ = 0 := by rw [e1, e2]; ring
            exact (mul_eq_zero.mp hmul).resolve_left (ne_of_gt (hMS_ha 0))
          · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, c02]; ring
        by_cases hc02_ne : c02 ≠ 0
        · rcases hMS_atom c02 (fun r => by rw [congrFun hc02_ker r]; exact ⟨le_rfl, le_of_lt (hMS_ha r)⟩) with h0 | h1
          · exact hc02_ne h0
          · have h0 := congrFun hc02_ker 0
            rw [h1] at h0; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0
            linarith [hMS_ha 0]
        · push Not at hc02_ne
          -- All 3 rows proportional! Pick t = ![-MS 0 1, MS 0 0, 0] ≠ 0 in ker(MS)!
          let t0 : Fin 3 → ℤ := ![-MS 0 1, MS 0 0, 0]
          have ht0_ker : MS *ᵥ t0 = 0 := by
            have e1 : MS 0 0 * MS 1 1 = MS 0 1 * MS 1 0 := by
              have := congrFun hc01_ne 2; simp [c01] at this; linarith
            have e3 : MS 0 0 * MS 2 1 = MS 0 1 * MS 2 0 := by
              have := congrFun hc02_ne 2; simp [c02] at this; linarith
            funext r; fin_cases r
            · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, t0]; ring
            · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, t0]; linarith
            · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, t0]; linarith
          rcases hMS_atom t0 (fun r => by rw [congrFun ht0_ker r]; exact ⟨le_rfl, le_of_lt (hMS_ha r)⟩) with h0 | h1
          · have := congrFun h0 1; simp [t0] at this; linarith [hMS_ha 0]
          · have := congrFun h1 1; simp [t0] at this; linarith [hMS_ha 0]
    have hpig : MS 0 0 + MS 1 0 + MS 2 0 ≤ |MS.det| :=
      simplicial_3d_pigeonhole MS hMS_ha hMS_det hMS_atom
    have hne01 : i₀ ≠ i₁ := fun h => by
      apply hMS_det; subst h
      apply Matrix.det_zero_of_row_eq (by decide : (0 : Fin 3) ≠ 1)
      funext j; simp [MS]
    have hne02 : i₀ ≠ i₂ := fun h => by
      apply hMS_det; subst h
      apply Matrix.det_zero_of_row_eq (by decide : (0 : Fin 3) ≠ 2)
      funext j; simp [MS]
    have hne12 : i₁ ≠ i₂ := fun h => by
      apply hMS_det; subst h
      apply Matrix.det_zero_of_row_eq (by decide : (1 : Fin 3) ≠ 2)
      funext j; simp [MS]
    rcases weighted_pick_3 (M i₀) (M i₁) (M i₂) γ (ha i₀) (ha i₁) (ha i₂) hγ hMS_det hpig with h | h | h
    · exact ⟨i₁, i₂, hne12, h⟩
    · exact ⟨i₀, i₂, hne02, h⟩
    · exact ⟨i₀, i₁, hne01, h⟩



/-! ### Section 4: Unimodular Completion and `k = 3` Gale Glue -/

/-- Complete any primitive nonzero vector `t : Fin 3 → ℤ` to `W ∈ GL_3(ℤ)` with `W *ᵥ ![1, 0, 0] = t`. -/
private lemma unimodular_complete_3 (t : Fin 3 → ℤ) (hne : t ≠ 0)
    (hprim : ∀ d : ℤ, 2 ≤ d → ¬ (∀ l : Fin 3, d ∣ t l)) :
    ∃ W : Matrix (Fin 3) (Fin 3) ℤ, |W.det| = 1 ∧ W *ᵥ ![1, 0, 0] = t := by
  have hstep1 : ∃ U₁ : Matrix (Fin 3) (Fin 3) ℤ, U₁.det = 1 ∧ (t ᵥ* U₁) 2 = 0 := by
    by_cases h12 : t 1 = 0 ∧ t 2 = 0
    · exact ⟨1, Matrix.det_one, by simp [h12.2]⟩
    · have hne12 : t 1 ≠ 0 ∨ t 2 ≠ 0 := by tauto
      obtain ⟨W₁, hW₁_det, _, hW₁_zero⟩ := gcd_col_op_2 (t 1) (t 2) hne12
      let U₁ : Matrix (Fin 3) (Fin 3) ℤ := !![1, 0, 0; 0, W₁ 0 0, W₁ 0 1; 0, W₁ 1 0, W₁ 1 1]
      refine ⟨U₁, ?_, ?_⟩
      · have h2 : W₁ 0 0 * W₁ 1 1 - W₁ 0 1 * W₁ 1 0 = 1 := by
          simpa [Matrix.det_fin_two] using hW₁_det
        rw [Matrix.det_fin_three]; simp [U₁]; linarith
      · simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three, U₁]; exact hW₁_zero
  obtain ⟨U₁, hU₁_det, ht1_2⟩ := hstep1
  let t₁ : Fin 3 → ℤ := t ᵥ* U₁
  have ht1_2' : t₁ 2 = 0 := ht1_2
  have hU₁_unit : IsUnit U₁.det := by rw [hU₁_det]; exact isUnit_one
  have ht1_ne01 : t₁ 0 ≠ 0 ∨ t₁ 1 ≠ 0 := by
    by_contra h; push Not at h
    have ht1_zero : t₁ = 0 := by
      funext l; fin_cases l
      · exact h.1
      · exact h.2
      · exact ht1_2'
    apply hne
    have := congrArg (fun v => v ᵥ* U₁⁻¹) ht1_zero
    rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv U₁ hU₁_unit, Matrix.vecMul_one,
      Matrix.zero_vecMul] at this
    exact this
  obtain ⟨W₂, hW₂_det, hW₂_pos, hW₂_zero⟩ := gcd_col_op_2 (t₁ 0) (t₁ 1) ht1_ne01
  let U₂ : Matrix (Fin 3) (Fin 3) ℤ := !![W₂ 0 0, W₂ 0 1, 0; W₂ 1 0, W₂ 1 1, 0; 0, 0, 1]
  have hU₂_det : U₂.det = 1 := by
    have h2 : W₂ 0 0 * W₂ 1 1 - W₂ 0 1 * W₂ 1 0 = 1 := by
      simpa [Matrix.det_fin_two] using hW₂_det
    rw [Matrix.det_fin_three]; simp [U₂]; linarith
  let V : Matrix (Fin 3) (Fin 3) ℤ := U₁ * U₂
  have hV_det : V.det = 1 := by rw [Matrix.det_mul, hU₁_det, hU₂_det, mul_one]
  have hV_unit : IsUnit V.det := by rw [hV_det]; exact isUnit_one
  let t₂ : Fin 3 → ℤ := t ᵥ* V
  have ht2_eq : t₂ = t₁ ᵥ* U₂ := by simp [t₂, t₁, V, Matrix.vecMul_vecMul]
  have ht2_0 : 0 < t₂ 0 := by
    rw [ht2_eq]; simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three, U₂]; exact hW₂_pos
  have ht2_1 : t₂ 1 = 0 := by
    rw [ht2_eq]; simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three, U₂]; exact hW₂_zero
  have ht2_2 : t₂ 2 = 0 := by
    rw [ht2_eq]; simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three, U₂, ht1_2']
  have ht_recover : t = t₂ ᵥ* V⁻¹ := by
    simp only [t₂, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv V hV_unit, Matrix.vecMul_one]
  have hdiv : ∀ l : Fin 3, t₂ 0 ∣ t l := by
    intro l
    refine ⟨V⁻¹ 0 l, ?_⟩
    have h := congrFun ht_recover l
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_three, ht2_1, ht2_2, zero_mul, add_zero] at h
    exact h
  have ht2_0_eq1 : t₂ 0 = 1 := by
    by_contra hne1
    have hge2 : 2 ≤ t₂ 0 := by omega
    exact hprim (t₂ 0) hge2 hdiv
  have hVt : Vᵀ *ᵥ t = ![1, 0, 0] := by
    funext l
    have h1 : (Vᵀ *ᵥ t) l = t₂ l := by
      simp [t₂, Matrix.mulVec, Matrix.vecMul, dotProduct, mul_comm]
    rw [h1]
    fin_cases l
    · exact ht2_0_eq1
    · exact ht2_1
    · exact ht2_2
  let W : Matrix (Fin 3) (Fin 3) ℤ := Vᵀ⁻¹
  have hVT_det : Vᵀ.det = 1 := by rw [Matrix.det_transpose, hV_det]
  have hVT_unit : IsUnit Vᵀ.det := by rw [hVT_det]; exact isUnit_one
  have hW_mul : W * Vᵀ = 1 := Matrix.nonsing_inv_mul Vᵀ hVT_unit
  have hW_det : |W.det| = 1 := by
    have h1 : W.det * Vᵀ.det = 1 := by rw [← Matrix.det_mul, hW_mul, Matrix.det_one]
    rw [hVT_det, mul_one] at h1
    rw [h1]; norm_num
  refine ⟨W, hW_det, ?_⟩
  rw [← hVt, Matrix.mulVec_mulVec, hW_mul, Matrix.one_mulVec]

/-- Kernel-dimension-3 atom bound via `unimodular_complete_3` and `pure_3d_gale_bound`. -/
private theorem kernel_dim_three {r s : ℕ} (B : Matrix (Fin r) (Fin s) ℤ) (c a : Fin s → ℤ)
    (ha_atom : ∀ y : Fin s → ℤ, ((∀ i, ∑ j, B i j * y j = 0) ∧ ∀ j, 0 ≤ y j ∧ y j ≤ a j) → y = 0 ∨ y = a)
    (hca : 0 < c ⬝ᵥ a) (ag : AtomGale B c a) (hk3 : ag.k = 3) :
    ∃ E, c ⬝ᵥ a ≤ |minor (augment c B) E| := by
  classical
  have hk_le_m : ag.k ≤ ag.m := by have := ag.hk_eq; omega
  have h3_le_m : 3 ≤ ag.m := by omega
  have hCB_ge1 : 1 ≤ |ag.C_B_det| := by
    have := abs_pos.mpr ag.hCB_ne; omega
  have hU_unit : IsUnit ag.U.det := Int.isUnit_iff.mpr (abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp ag.hU_det)
  have hU_inv_mul : ag.U⁻¹ * ag.U = 1 := Matrix.nonsing_inv_mul ag.U hU_unit
  let A_raw : Matrix (Fin ag.m) (Fin 3) ℤ := Matrix.of fun x l => ag.U x ⟨l.val, by omega⟩
  let t₀ : Fin 3 → ℤ := fun l => ag.t_a ⟨l.val, by omega⟩
  have ha_raw : ∀ j : Fin ag.m, a (ag.emb j) = (A_raw *ᵥ t₀) j := by
    intro j
    rw [ag.ha_eq j]
    simp only [Matrix.mulVec, dotProduct, A_raw, t₀, Matrix.of_apply]
    refine Finset.sum_nbij (fun l : Fin ag.k => (⟨l.val, by omega⟩ : Fin 3))
      (fun _ _ => Finset.mem_univ _)
      (fun a₁ _ a₂ _ h => Fin.ext (congrArg (fun z : Fin 3 => z.val) h))
      (fun b _ => ⟨⟨b.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun _ _ => rfl)
  have hA_inj : ∀ t : Fin 3 → ℤ, (A_raw *ᵥ t = 0) → t = 0 := by
    intro t ht
    let t_pad : Fin ag.m → ℤ := fun j => if hj : j.val < 3 then t ⟨j.val, hj⟩ else 0
    have hUt : ag.U *ᵥ t_pad = 0 := by
      funext j
      have htj : (A_raw *ᵥ t) j = 0 := congrFun ht j
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at htj ⊢
      rw [← htj]
      have hfilt : ∑ l : Fin ag.m, ag.U j l * t_pad l =
          ∑ l ∈ Finset.univ.filter (fun l : Fin ag.m => l.val < 3), ag.U j l * t_pad l := by
        symm; apply Finset.sum_subset (Finset.filter_subset _ _)
        intro l _ hl
        have hnot : ¬ l.val < 3 := fun h => hl (Finset.mem_filter.mpr ⟨Finset.mem_univ l, h⟩)
        simp only [t_pad, dif_neg hnot, mul_zero]
      rw [hfilt]; symm
      refine Finset.sum_nbij (fun l : Fin 3 => (⟨l.val, by omega⟩ : Fin ag.m))
        (fun l _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.isLt⟩)
        (fun l₁ _ l₂ _ h => Fin.ext (congrArg (fun z : Fin ag.m => z.val) h))
        (fun l hl => ⟨⟨l.val, (Finset.mem_filter.mp (Finset.mem_coe.mp hl)).2⟩,
          Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩)
        (fun l _ => by simp only [t_pad, A_raw, Matrix.of_apply, dif_pos l.isLt])
    have ht_pad0 : t_pad = 0 := by
      have := congrArg (ag.U⁻¹ *ᵥ ·) hUt
      rw [Matrix.mulVec_mulVec, hU_inv_mul, Matrix.one_mulVec, Matrix.mulVec_zero] at this
      exact this
    funext l
    have h1 : t_pad ⟨l.val, by omega⟩ = 0 := congrFun ht_pad0 ⟨l.val, by omega⟩
    simpa [t_pad, l.isLt] using h1
  have hAt_ker : ∀ t : Fin 3 → ℤ, ∀ i : Fin r, ∑ j : Fin s, B i j * extZ ag (A_raw *ᵥ t) j = 0 := by
    intro t i
    rw [extZ_sum ag (fun j => B i j)]
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero; intro l _
    calc ∑ x : Fin ag.m, B i (ag.emb x) * (A_raw x l * t l)
        = (∑ x : Fin ag.m, B i (ag.emb x) * ag.U x ⟨l.val, by omega⟩) * t l := by
          rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro x _; simp [A_raw]; ring
      _ = 0 := by rw [ag.hU_colK ⟨l.val, by omega⟩ (by dsimp; omega) i, zero_mul]
  have ht0_ne : t₀ ≠ 0 := by
    intro h0
    apply ag.hta_ne; funext l
    have := congrFun h0 ⟨l.val, by omega⟩
    simpa [t₀] using this
  have ht0_prim : ∀ d : ℤ, 2 ≤ d → ¬ (∀ l : Fin 3, d ∣ t₀ l) := by
    intro d hd hdiv
    let t' : Fin 3 → ℤ := fun l => t₀ l / d
    have hdt' : ∀ l, d * t' l = t₀ l := fun l => Int.mul_ediv_cancel' (hdiv l)
    let y : Fin s → ℤ := extZ ag (A_raw *ᵥ t')
    have hdy : ∀ j : Fin ag.m, d * (A_raw *ᵥ t') j = a (ag.emb j) := fun j => by
      rw [ha_raw j]; simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro l _; rw [← hdt' l]; ring
    have hy_box : ∀ j : Fin s, 0 ≤ y j ∧ y j ≤ a j := by
      intro j
      by_cases hj : j ∈ ag.S
      · obtain ⟨x, rfl⟩ := ag.hemb_surj j hj
        dsimp only [y]; rw [extZ_emb]
        have hpos := ag.haS_pos x; have hmul := hdy x
        constructor <;> nlinarith
      · simp only [y, extZ, dif_neg hj, ag.ha_zero_out j hj]; exact ⟨le_rfl, le_rfl⟩
    rcases ha_atom y ⟨hAt_ker t', hy_box⟩ with hy0 | hya
    · have h0 := ag.haS_pos ⟨0, ag.hm_pos⟩
      have h1 : y (ag.emb ⟨0, ag.hm_pos⟩) = 0 := congrFun hy0 _
      dsimp only [y] at h1; rw [extZ_emb] at h1
      have hmul := hdy ⟨0, ag.hm_pos⟩; rw [h1, mul_zero] at hmul; omega
    · have h0 := ag.haS_pos ⟨0, ag.hm_pos⟩
      have h1 : y (ag.emb ⟨0, ag.hm_pos⟩) = a (ag.emb ⟨0, ag.hm_pos⟩) := congrFun hya _
      dsimp only [y] at h1; rw [extZ_emb] at h1
      have hmul := hdy ⟨0, ag.hm_pos⟩; rw [h1] at hmul; nlinarith
  obtain ⟨W, hW_det, hWt⟩ := unimodular_complete_3 t₀ ht0_ne ht0_prim
  have hW_unit : IsUnit W.det := Int.isUnit_iff.mpr (abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hW_det)
  have hW_inv_mul : W⁻¹ * W = 1 := Matrix.nonsing_inv_mul W hW_unit
  let M : Matrix (Fin ag.m) (Fin 3) ℤ := A_raw * W
  let γ : Fin 3 → ℤ := fun l => ∑ x : Fin ag.m, c (ag.emb x) * M x l
  have hM0_eq : ∀ j : Fin ag.m, M j 0 = a (ag.emb j) := by
    intro j
    have h1 : M j 0 = (M *ᵥ ![1, 0, 0]) j := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rw [h1, show M = A_raw * W from rfl, ← Matrix.mulVec_mulVec, hWt, ha_raw j]
  have ha_M : ∀ j : Fin ag.m, 0 < M j 0 := fun j => by rw [hM0_eq j]; exact ag.haS_pos j
  have hγ0_eq : γ 0 = c ⬝ᵥ a := by
    dsimp only [γ]
    simp_rw [hM0_eq]
    have ha_ext : a = extZ ag (fun x => a (ag.emb x)) := by
      funext j
      by_cases hj : j ∈ ag.S
      · obtain ⟨x, rfl⟩ := ag.hemb_surj j hj; rw [extZ_emb]
      · simp only [extZ, dif_neg hj, ag.ha_zero_out j hj]
    calc ∑ x : Fin ag.m, c (ag.emb x) * a (ag.emb x)
        = ∑ j : Fin s, c j * extZ ag (fun x => a (ag.emb x)) j := (extZ_sum ag c _).symm
      _ = c ⬝ᵥ a := by rw [← ha_ext]; rfl
  have hγ_pos : 0 < γ 0 := by rw [hγ0_eq]; exact hca
  have hatom_M : ∀ t : Fin 3 → ℤ,
      (∀ j, 0 ≤ (M *ᵥ t) j ∧ (M *ᵥ t) j ≤ M j 0) → t = 0 ∨ t = ![1, 0, 0] := by
    intro t ht
    have hMt : M *ᵥ t = A_raw *ᵥ (W *ᵥ t) := by
      simp [M, Matrix.mulVec_mulVec]
    let y : Fin s → ℤ := extZ ag (A_raw *ᵥ (W *ᵥ t))
    have hy_box : ∀ j : Fin s, 0 ≤ y j ∧ y j ≤ a j := by
      intro j
      by_cases hj : j ∈ ag.S
      · obtain ⟨x, rfl⟩ := ag.hemb_surj j hj
        dsimp only [y]; rw [extZ_emb, ← hMt, ← hM0_eq x]
        exact ht x
      · simp only [y, extZ, dif_neg hj, ag.ha_zero_out j hj]; exact ⟨le_rfl, le_rfl⟩
    rcases ha_atom y ⟨hAt_ker (W *ᵥ t), hy_box⟩ with hy0 | hya
    · left
      have hA0 : A_raw *ᵥ (W *ᵥ t) = 0 := by
        funext x
        have := congrFun hy0 (ag.emb x)
        simpa [y, extZ_emb] using this
      have hWt0 : W *ᵥ t = 0 := hA_inj (W *ᵥ t) hA0
      have := congrArg (W⁻¹ *ᵥ ·) hWt0
      rw [Matrix.mulVec_mulVec, hW_inv_mul, Matrix.one_mulVec, Matrix.mulVec_zero] at this
      exact this
    · right
      have hAdiff : A_raw *ᵥ (W *ᵥ t - t₀) = 0 := by
        funext x
        have h1 : (A_raw *ᵥ (W *ᵥ t)) x = a (ag.emb x) := by
          have := congrFun hya (ag.emb x)
          simpa [y, extZ_emb] using this
        rw [Matrix.mulVec_sub, Pi.sub_apply, h1, ← ha_raw x, sub_self]; rfl
      have hWteq : W *ᵥ t = W *ᵥ ![1, 0, 0] := by
        have hsub0 := hA_inj (W *ᵥ t - t₀) hAdiff
        rw [sub_eq_zero.mp hsub0, hWt]
      have := congrArg (W⁻¹ *ᵥ ·) hWteq
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hW_inv_mul, Matrix.one_mulVec,
        Matrix.one_mulVec] at this
      exact this
  obtain ⟨j₁, j₂, hne, hbound⟩ := pure_3d_gale_bound M γ ha_M hγ_pos hatom_M
  let J : Fin 2 → Fin ag.m := ![j₁, j₂]
  have hJ_inj : Function.Injective J := by
    intro a₁ a₂ h
    fin_cases a₁ <;> fin_cases a₂
    · rfl
    · exfalso; exact hne (by simpa [J] using h)
    · exfalso; exact hne (by simpa [J] using h.symm)
    · rfl
  obtain ⟨E, hE⟩ := ag.hgale_M 2 hk3 J hJ_inj
  let G_raw : Matrix (Fin 3) (Fin 3) ℤ :=
    Matrix.of (Fin.cons (fun l : Fin 3 => ∑ x : Fin ag.m, c (ag.emb x) * ag.U x ⟨l.val, by omega⟩)
      (fun b (l : Fin 3) => ag.U (J b) ⟨l.val, by omega⟩))
  have hGW : Matrix.of ![γ, M j₁, M j₂] = G_raw * W := by
    ext row col
    fin_cases row
    · change γ col = ∑ u : Fin 3, (∑ x : Fin ag.m, c (ag.emb x) * ag.U x ⟨u.val, by omega⟩) * W u col
      dsimp only [γ, M]
      simp_rw [Matrix.mul_apply, A_raw, Matrix.of_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro u _
      rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro x _; ring
    · change M j₁ col = ∑ u : Fin 3, ag.U j₁ ⟨u.val, by omega⟩ * W u col
      simp [M, A_raw, Matrix.mul_apply]
    · change M j₂ col = ∑ u : Fin 3, ag.U j₂ ⟨u.val, by omega⟩ * W u col
      simp [M, A_raw, Matrix.mul_apply]
  have hdet_eq : |(Matrix.of ![γ, M j₁, M j₂]).det| = |G_raw.det| := by
    rw [hGW, Matrix.det_mul, abs_mul, hW_det, mul_one]
  refine ⟨E, ?_⟩
  rw [← hγ0_eq]
  rw [hdet_eq] at hbound
  have hE' : |ag.C_B_det| * |G_raw.det| = |minor (augment c B) E| := hE
  nlinarith only [hbound, hCB_ge1, hE', hγ_pos]

/-! ### Section 5: Main Theorem -/

private theorem main : OMA.R_g_ip_proximity_delta_minus_1_R2_H2_R1.H2 := by
  intro r s B c _hr2 hsr hrank A a ha hca
  obtain ⟨ag⟩ := build_atom_gale B c a hrank ha.1 ha.2.1 ha.2.2.1
  have hk_le3 : ag.k ≤ 3 := by have := ag.hk_le_sr; omega
  by_cases hk2 : ag.k ≤ 2
  · exact kernel_dim_le_two B c a ha.2.2.2 hca ag hk2
  · exact kernel_dim_three B c a ha.2.2.2 hca ag (by omega)

end OMA.IPProximityR2H2R1H2

theorem OMA.solution : OMA.R_g_ip_proximity_delta_minus_1_R2_H2_R1.H2 :=
  OMA.IPProximityR2H2R1H2.main
