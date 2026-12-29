import OMAReductions.R_minc_marcus_block_permanent_inequality_R2_H2_R1

-- Credit: @GusEllerm

namespace OMA.P_minc_marcus_block_permanent_inequality_R2_H2_R1_H1

open Matrix Finset
open OMA.S_minc_marcus_block_permanent_inequality (IsHermitianPSD IsHermitianPD block)

private lemma single_diag_hermitian {ι : Type*} [DecidableEq ι] (p : ι) (r : ℝ) :
    (Matrix.single p p (r : ℂ)).IsHermitian := by
  ext j k
  simp only [conjTranspose_apply, Matrix.single]
  by_cases hj : p = j <;> by_cases hk : p = k
  · subst hj; subst hk; simp
  · have hjk : j ≠ k := fun h => hk (hj.trans h)
    simp [hj, hjk]
  · have hkj : k ≠ j := fun h => hj (hk.trans h)
    simp [hk, hkj]
  · simp [hj, hk]

private lemma single_diag_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι) (c : ℂ) (x : ι → ℂ) :
    Matrix.single p p c *ᵥ x = Pi.single p (c * x p) := by
  ext j
  simp only [mulVec, dotProduct, Matrix.single, Pi.single_apply]
  by_cases hj : p = j
  · subst hj
    simp
  · have hjp : j ≠ p := Ne.symm hj
    simp [hj, hjp]

private lemma single_diag_quad {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι) (c : ℂ) (x : ι → ℂ) :
    star x ⬝ᵥ (Matrix.single p p c *ᵥ x) = star (x p) * (c * x p) := by
  let v : ι → ℂ := Pi.single p (c * x p)
  have hmv : Matrix.single p p c *ᵥ x = v := single_diag_mulVec p c x
  rw [hmv, dotProduct]
  simp only [Pi.star_apply]
  rw [Finset.sum_eq_single p]
  · simp [v]
  · intro j _ hjp
    simp [v, Pi.single_eq_of_ne hjp]
  · intro hp
    exact absurd (Finset.mem_univ p) hp

private lemma herm_mulVec_zero_of_quad_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℂ} (hB : IsHermitianPSD B) {x : ι → ℂ}
    (hq : (star x ⬝ᵥ (B *ᵥ x)).re = 0) :
    B *ᵥ x = 0 := by
  by_contra hne
  set y : ι → ℂ := B *ᵥ x
  have hynz : ∃ j : ι, y j ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  obtain ⟨j₀, hj₀⟩ := hynz
  set α : ℝ := ∑ j : ι, Complex.normSq (y j)
  have hα_pos : 0 < α := by
    have hle : Complex.normSq (y j₀) ≤ α :=
      Finset.single_le_sum (fun j _ => Complex.normSq_nonneg (y j)) (Finset.mem_univ j₀)
    have hpos : 0 < Complex.normSq (y j₀) := Complex.normSq_pos.mpr hj₀
    linarith
  set β : ℝ := (star y ⬝ᵥ (B *ᵥ y)).re
  have hβ_nonneg : 0 ≤ β := hB.2 y
  set s : ℝ := α / (β + 1)
  have hs_pos : 0 < s := div_pos hα_pos (by linarith)
  set z : ι → ℂ := x - (s : ℂ) • y
  have hz_nonneg : 0 ≤ (star z ⬝ᵥ (B *ᵥ z)).re := hB.2 z
  have hxy : star x ⬝ᵥ (B *ᵥ y) = (α : ℂ) := by
    have hH : ∀ j k, star (B k j) = B j k := fun j k => congrFun (congrFun hB.1 j) k
    have h1 : star x ⬝ᵥ (B *ᵥ y) = star y ⬝ᵥ y := by
      simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [show y k = ∑ j : ι, B k j * x j from rfl, star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [star_mul, hH j k]
      ring
    rw [h1]
    simp only [α, Complex.ofReal_sum, dotProduct, Pi.star_apply,
      Complex.normSq_eq_conj_mul_self, Complex.star_def]
  have hyx : star y ⬝ᵥ (B *ᵥ x) = (α : ℂ) := by
    change star y ⬝ᵥ y = (α : ℂ)
    simp only [α, Complex.ofReal_sum, dotProduct, Pi.star_apply,
      Complex.normSq_eq_conj_mul_self, Complex.star_def]
  have hst : star ((s : ℂ) • y) = (s : ℂ) • star y := by
    rw [star_smul, Complex.star_def, Complex.conj_ofReal]
  have hexpand : star z ⬝ᵥ (B *ᵥ z) =
      star x ⬝ᵥ (B *ᵥ x) - (s : ℂ) * (α : ℂ) - (s : ℂ) * (α : ℂ) +
      ((s : ℂ) * (s : ℂ)) * (star y ⬝ᵥ (B *ᵥ y)) := by
    have hBz : B *ᵥ z = B *ᵥ x - (s : ℂ) • (B *ᵥ y) := by
      rw [show z = x - (s : ℂ) • y from rfl, mulVec_sub, mulVec_smul]
    have hsz : star z = star x - (s : ℂ) • star y := by
      rw [show z = x - (s : ℂ) • y from rfl, star_sub, hst]
    rw [hBz, hsz, sub_dotProduct, dotProduct_sub, dotProduct_sub,
      dotProduct_smul, smul_dotProduct, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hxy, hyx]
    ring
  have hre_expand : (star z ⬝ᵥ (B *ᵥ z)).re = -2 * s * α + s ^ 2 * β := by
    rw [hexpand, ← Complex.ofReal_mul s s]
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, β]
    have hq' : (star x ⬝ᵥ (B *ᵥ x)).re = 0 := hq
    linarith
  rw [hre_expand] at hz_nonneg
  have hneg : -2 * s * α + s ^ 2 * β < 0 := by
    have hmul : s * (β + 1) = α := div_mul_cancel₀ α (by linarith)
    nlinarith
  linarith

private lemma pd_of_psd_unit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : IsHermitianPSD A) (hu : IsUnit A) :
    IsHermitianPD A := by
  refine ⟨hA.1, fun x hx => ?_⟩
  have hge := hA.2 x
  refine lt_of_le_of_ne hge fun h0 => ?_
  have hker : A *ᵥ x = 0 := herm_mulVec_zero_of_quad_eq_zero hA h0.symm
  have hinj := mulVec_injective_iff_isUnit.mpr hu
  exact hx (hinj (by rw [hker, mulVec_zero]))

private lemma block_diag_psd {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : IsHermitianPSD A) (p : ι) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    IsHermitianPSD (Matrix.of fun r s =>
      if r = p then (if s = p then (t₀ : ℂ) else 0) else (if s = p then 0 else A r s)) := by
  constructor
  · ext j k
    simp only [conjTranspose_apply, Matrix.of_apply]
    by_cases hj : j = p <;> by_cases hk : k = p
    · subst hj; subst hk; simp
    · simp [hj, hk]
    · simp [hj, hk]
    · simp only [hj, hk, ↓reduceIte]
      have hH : Aᴴ j k = A j k := congrFun (congrFun hA.1 j) k
      simpa [conjTranspose_apply] using hH
  · intro x
    let C : Matrix ι ι ℂ := Matrix.of fun r s =>
      if r = p then (if s = p then (t₀ : ℂ) else 0) else (if s = p then 0 else A r s)
    let y : ι → ℂ := Function.update x p 0
    have hquad : star x ⬝ᵥ (C *ᵥ x) =
        ((t₀ * Complex.normSq (x p) : ℝ) : ℂ) + star y ⬝ᵥ (A *ᵥ y) := by
      simp only [dotProduct, mulVec, Pi.star_apply]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
      have hrow_p : star (x p) * ∑ k : ι, C p k * x k =
          ((t₀ * Complex.normSq (x p) : ℝ) : ℂ) := by
        have hsum : ∑ k : ι, C p k * x k = (t₀ : ℂ) * x p := by
          rw [Finset.sum_eq_single p]
          · simp [C]
          · intro k _ hkp; simp [C, hkp]
          · intro hp; exact absurd (Finset.mem_univ p) hp
        rw [hsum, Complex.ofReal_mul, Complex.normSq_eq_conj_mul_self, Complex.star_def]
        ring
      have hrest : ∑ j ∈ Finset.univ.erase p, star (x j) * ∑ k : ι, C j k * x k =
          ∑ j : ι, star (y j) * ∑ k : ι, A j k * y k := by
        symm
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
        have hyp : y p = 0 := Function.update_self p 0 x
        rw [hyp, star_zero, zero_mul, zero_add]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjp : j ≠ p := (Finset.mem_erase.mp hj).1
        dsimp only [y]
        rw [Function.update_of_ne hjp]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hkp : k = p
        · subst hkp; simp [C, hjp]
        · simp [C, hjp, hkp]
      rw [hrow_p, hrest]
    change 0 ≤ (star x ⬝ᵥ (C *ᵥ x)).re
    rw [hquad, Complex.add_re, Complex.ofReal_re]
    exact add_nonneg (mul_nonneg ht₀ (Complex.normSq_nonneg _)) (hA.2 y)

private lemma herm_dot_zero_of_mulVec_zero {ι : Type*} [Fintype ι]
    {B : Matrix ι ι ℂ} (hH : B.IsHermitian) {x z : ι → ℂ} (hx : B *ᵥ x = 0) :
    star x ⬝ᵥ (B *ᵥ z) = 0 := by
  have h1 : star x ⬝ᵥ (B *ᵥ z) = star (B *ᵥ x) ⬝ᵥ z := by
    have hE : ∀ j k, star (B k j) = B j k := fun j k => congrFun (congrFun hH j) k
    simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [star_mul, hE j k]
    ring
  rw [h1, hx, star_zero, zero_dotProduct]

theorem h1_proof :
    ∀ (m k : ℕ) (A : Matrix (Fin m × Fin k) (Fin m × Fin k) ℂ),
      IsHermitianPSD A → IsUnit A →
      (∃ i j : Fin m, i ≠ j ∧ block A i j ≠ 0) →
      ∃ (p : Fin m × Fin k) (t : ℂ),
        let B := A - Matrix.single p p t
        let C := Matrix.of fun r s =>
          if r = p then (if s = p then t else 0) else (if s = p then 0 else A r s)
        (∃ q, q ≠ p ∧ A p q ≠ 0) ∧ IsHermitianPSD B ∧
        (∃ x, x ≠ 0 ∧ B *ᵥ x = 0) ∧ (∀ i, IsHermitianPD (block B i i)) ∧ IsHermitianPSD C := by
  intro m k A hA hu hcross
  have hPD : IsHermitianPD A := pd_of_psd_unit hA hu
  have hu' : IsUnit A := hu
  obtain ⟨U, hUA⟩ := hu
  let M : Matrix (Fin m × Fin k) (Fin m × Fin k) ℂ := (U⁻¹ : Units _)
  have hMA : M * A = 1 := by
    rw [← hUA]
    exact U.inv_mul
  have hAM : A * M = 1 := by
    rw [← hUA]
    exact U.mul_inv
  have hM_herm : M.IsHermitian := by
    have h1 : Aᴴ * Mᴴ = 1 := by
      rw [← conjTranspose_mul, hMA, conjTranspose_one]
    rw [hA.1.eq] at h1
    calc
      Mᴴ = 1 * Mᴴ := (Matrix.one_mul _).symm
      _ = (M * A) * Mᴴ := by rw [hMA]
      _ = M * (A * Mᴴ) := Matrix.mul_assoc _ _ _
      _ = M * 1 := by rw [h1]
      _ = M := Matrix.mul_one _
  have hM_off : ∃ p q' : Fin m × Fin k, q'.1 ≠ p.1 ∧ M q' p ≠ 0 := by
    by_contra hall
    push Not at hall
    let A₀ : Matrix (Fin m × Fin k) (Fin m × Fin k) ℂ := Matrix.of fun r s =>
      if r.1 = s.1 then A r s else 0
    have hMA₀ : M * A₀ = 1 := by
      ext r s
      simp only [Matrix.mul_apply, A₀, Matrix.of_apply]
      by_cases hrs : r.1 = s.1
      · have hsum : ∑ u, M r u * (if u.1 = s.1 then A u s else 0) = ∑ u, M r u * A u s := by
          refine Finset.sum_congr rfl fun u _ => ?_
          by_cases hus : u.1 = s.1
          · simp [hus]
          · have hur : u.1 ≠ r.1 := fun h => hus (h.trans hrs)
            have hMru : M r u = 0 := by
              have hMur : M u r = 0 := hall r u hur
              have hEq : star (M u r) = M r u := congrFun (congrFun hM_herm r) u
              rw [← hEq, hMur, star_zero]
            simp [hus, hMru]
        rw [hsum]
        exact congrFun (congrFun hMA r) s
      · have hsum : ∑ u, M r u * (if u.1 = s.1 then A u s else 0) = 0 := by
          refine Finset.sum_eq_zero fun u _ => ?_
          by_cases hus : u.1 = s.1
          · have hur : u.1 ≠ r.1 := fun h => hrs (h.symm.trans hus)
            have hMru : M r u = 0 := by
              have hMur : M u r = 0 := hall r u hur
              have hEq : star (M u r) = M r u := congrFun (congrFun hM_herm r) u
              rw [← hEq, hMur, star_zero]
            simp [hMru]
          · simp [hus]
        rw [hsum]
        have hrns : r ≠ s := fun h => hrs (congrArg Prod.fst h)
        simp [hrns]
    have hAA₀ : A₀ = A := by
      calc
        A₀ = 1 * A₀ := (Matrix.one_mul _).symm
        _ = (A * M) * A₀ := by rw [hAM]
        _ = A * (M * A₀) := Matrix.mul_assoc _ _ _
        _ = A * 1 := by rw [hMA₀]
        _ = A := Matrix.mul_one _
    obtain ⟨i, j, hij, hblk⟩ := hcross
    apply hblk
    ext a b
    have hE := congrFun (congrFun hAA₀ (i, a)) (j, b)
    simpa [block, A₀, hij] using hE.symm
  obtain ⟨p, q', hq'p_blk, hMq'p⟩ := hM_off
  let ep : Fin m × Fin k → ℂ := Pi.single p (1 : ℂ)
  let x : Fin m × Fin k → ℂ := M *ᵥ ep
  have hx_val : ∀ r, x r = M r p := by
    intro r
    simp only [x, mulVec, dotProduct]
    rw [Finset.sum_eq_single p]
    · simp [ep]
    · intro s _ hsp; simp [ep, Pi.single_eq_of_ne hsp]
    · intro hp; exact absurd (Finset.mem_univ p) hp
  have hAx : A *ᵥ x = ep := by
    simp only [x, mulVec_mulVec, hAM, one_mulVec]
  have hx_ne : x ≠ 0 := by
    intro h0
    have := congrFun hAx p
    rw [h0, mulVec_zero] at this
    simp [ep] at this
  have hMpp_pos : 0 < (M p p).re := by
    have hq : 0 < (star x ⬝ᵥ (A *ᵥ x)).re := hPD.2 x hx_ne
    have hdot : star x ⬝ᵥ (A *ᵥ x) = star (M p p) := by
      rw [hAx, dotProduct]
      simp only [Pi.star_apply]
      rw [Finset.sum_eq_single p]
      · simp [ep, hx_val p]
      · intro r _ hrp; simp [ep, Pi.single_eq_of_ne hrp]
      · intro hp; exact absurd (Finset.mem_univ p) hp
    rw [hdot, Complex.star_def, Complex.conj_re] at hq
    exact hq
  have hMpp_real : M p p = ((M p p).re : ℂ) := by
    have hH : star (M p p) = M p p := congrFun (congrFun hM_herm p) p
    rw [Complex.star_def] at hH
    exact Complex.ext rfl (by
      have him := congrArg Complex.im hH
      simp only [Complex.conj_im] at him
      simp only [Complex.ofReal_im]
      linarith)
  set t₀ : ℝ := ((M p p).re)⁻¹
  have ht₀_pos : 0 < t₀ := inv_pos.mpr hMpp_pos
  have ht₀_mul : (t₀ : ℂ) * M p p = 1 := by
    rw [hMpp_real, ← Complex.ofReal_mul, inv_mul_cancel₀ hMpp_pos.ne', Complex.ofReal_one]
  let B : Matrix (Fin m × Fin k) (Fin m × Fin k) ℂ := A - Matrix.single p p (t₀ : ℂ)
  have hB_herm : B.IsHermitian := hA.1.sub (single_diag_hermitian p t₀)
  have hBx : B *ᵥ x = 0 := by
    rw [show B = A - Matrix.single p p (t₀ : ℂ) from rfl, sub_mulVec, hAx, single_diag_mulVec,
      hx_val p, ht₀_mul]
    simp [ep]
  have hquad_eq : ∀ z : Fin m × Fin k → ℂ,
      let w : Fin m × Fin k → ℂ := z - ((t₀ : ℂ) * z p) • x
      star z ⬝ᵥ (B *ᵥ z) = star w ⬝ᵥ (A *ᵥ w) := by
    intro z w
    set c : ℂ := (t₀ : ℂ) * z p
    have hwp : w p = 0 := by
      simp only [w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hx_val p]
      rw [mul_assoc, mul_comm (z p) (M p p), ← mul_assoc, ht₀_mul, one_mul, sub_self]
    have hBw : B *ᵥ w = B *ᵥ z := by
      simp only [w, mulVec_sub, mulVec_smul, hBx, smul_zero, sub_zero]
    have h1 : star w ⬝ᵥ (B *ᵥ w) = star z ⬝ᵥ (B *ᵥ z) := by
      rw [hBw]
      have hsw : star w = star z - star c • star x := by
        rw [show w = z - c • x from rfl, star_sub, star_smul]
      rw [hsw, sub_dotProduct, smul_dotProduct, herm_dot_zero_of_mulVec_zero hB_herm hBx,
        smul_zero, sub_zero]
    have h2 : star w ⬝ᵥ (B *ᵥ w) = star w ⬝ᵥ (A *ᵥ w) := by
      rw [show B = A - Matrix.single p p (t₀ : ℂ) from rfl, sub_mulVec, dotProduct_sub,
        single_diag_quad, hwp, mul_zero, mul_zero, sub_zero]
    exact h1.symm.trans h2
  have hB_psd : IsHermitianPSD B := by
    refine ⟨hB_herm, fun z => ?_⟩
    change 0 ≤ (star z ⬝ᵥ (B *ᵥ z)).re
    rw [hquad_eq z]
    exact hA.2 _
  have hAp_off : ∃ q, q ≠ p ∧ A p q ≠ 0 := by
    by_contra hall
    push Not at hall
    have hAep : A *ᵥ ep = (A p p) • ep := by
      ext r
      simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single p]
      · by_cases hrp : r = p
        · subst hrp; simp [ep]
        · have hApr : A p r = 0 := hall r hrp
          have hArp : A r p = 0 := by
            have hH : star (A p r) = A r p := congrFun (congrFun hA.1 r) p
            rw [← hH, hApr, star_zero]
          simp [ep, Pi.single_eq_of_ne hrp, hArp]
      · intro s _ hsp; simp [ep, Pi.single_eq_of_ne hsp]
      · intro hp; exact absurd (Finset.mem_univ p) hp
    have hx_eq : ep = (A p p) • x := by
      calc
        ep = (1 : Matrix _ _ ℂ) *ᵥ ep := (one_mulVec _).symm
        _ = (M * A) *ᵥ ep := by rw [hMA]
        _ = M *ᵥ (A *ᵥ ep) := (mulVec_mulVec _ _ _).symm
        _ = M *ᵥ ((A p p) • ep) := by rw [hAep]
        _ = (A p p) • x := mulVec_smul _ _ _
    have hq'ne : q' ≠ p := fun h => hq'p_blk (congrArg Prod.fst h)
    have h0 := congrFun hx_eq q'
    simp only [ep, Pi.single_eq_of_ne hq'ne, Pi.smul_apply, smul_eq_mul, hx_val q'] at h0
    have hApp0 : A p p = 0 := by
      rcases mul_eq_zero.mp h0.symm with h1 | h2
      · exact h1
      · exact absurd h2 hMq'p
    rw [hApp0, zero_smul] at hAep
    have hinj := mulVec_injective_iff_isUnit.mpr hu'
    have hep0 : ep = 0 := hinj (by rw [hAep, mulVec_zero])
    have := congrFun hep0 p
    simp [ep] at this
  have hB_blk_pd : ∀ i : Fin m, IsHermitianPD (block B i i) := by
    intro i
    refine ⟨hB_herm.submatrix (fun a => (i, a)), fun u hu_ne => ?_⟩
    let z : Fin m × Fin k → ℂ := fun r => if r.1 = i then u r.2 else 0
    have hz_ne : z ≠ 0 := by
      intro h0
      apply hu_ne
      funext a
      have := congrFun h0 (i, a)
      simpa [z] using this
    have hz_quad : star z ⬝ᵥ (B *ᵥ z) = star u ⬝ᵥ ((block B i i) *ᵥ u) := by
      rw [dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
      · simp [mulVec, z, block, dotProduct, Fintype.sum_prod_type, mul_ite]
      · intro j _ hj; simp [z, hj]
    change 0 < (star u ⬝ᵥ ((block B i i) *ᵥ u)).re
    rw [← hz_quad, hquad_eq z]
    let w : Fin m × Fin k → ℂ := z - ((t₀ : ℂ) * z p) • x
    have hw_ne : w ≠ 0 := by
      intro hw0
      by_cases hip : i = p.1
      · have hz_eq : z = ((t₀ : ℂ) * z p) • x := sub_eq_zero.mp hw0
        have hzp_ne : z p ≠ 0 := by
          intro hzp0
          rw [hzp0, mul_zero, zero_smul] at hz_eq
          exact hz_ne hz_eq
        have hzq' : z q' = 0 := by
          simp [z, hip, hq'p_blk]
        have hval := congrFun hz_eq q'
        rw [hzq'] at hval
        simp only [Pi.smul_apply, smul_eq_mul, hx_val q'] at hval
        have ht₀_ne : (t₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht₀_pos.ne'
        exact hMq'p ((mul_eq_zero.mp hval.symm).resolve_left (mul_ne_zero ht₀_ne hzp_ne))
      · have hzp0 : z p = 0 := by simp [z, Ne.symm hip]
        have hweq : w = z := by simp [w, hzp0]
        rw [hweq] at hw0
        exact hz_ne hw0
    exact hPD.2 w hw_ne
  exact ⟨p, (t₀ : ℂ), hAp_off, hB_psd, ⟨x, hx_ne, hBx⟩, hB_blk_pd, block_diag_psd hA p ht₀_pos.le⟩

end OMA.P_minc_marcus_block_permanent_inequality_R2_H2_R1_H1

theorem OMA.solution : OMA.R_minc_marcus_block_permanent_inequality_R2_H2_R1.H1 :=
  OMA.P_minc_marcus_block_permanent_inequality_R2_H2_R1_H1.h1_proof
