import OMAStatements.S_mo_406506

namespace MO406506

open OMA.S_mo_406506 ValuativeRel

/-! ### Section 1: Valuations, balls, and unramified quadratic extensions -/

section Valuations

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

lemma valInt_one : valInt K 1 = 0 := by
  simp [valInt]; rfl

lemma valInt_mul (x y : Kˣ) : valInt K (x * y) = valInt K x + valInt K y := by
  have hcoe : (WithZero.coe (Multiplicative.ofAdd (-valInt K (x * y))) :
      WithZero (Multiplicative ℤ)) =
      WithZero.coe (Multiplicative.ofAdd (-valInt K x) * Multiplicative.ofAdd (-valInt K y)) := by
    simp only [valInt, neg_neg, ofAdd_toAdd, WithZero.coe_mul, WithZero.coe_unzero,
      Units.val_mul, map_mul]
  have h1 := Multiplicative.toAdd.congr_arg (WithZero.coe_inj.mp hcoe)
  simp only [toAdd_mul, toAdd_ofAdd] at h1
  linarith

lemma valInt_inv (x : Kˣ) : valInt K x⁻¹ = -valInt K x := by
  have h := valInt_mul x x⁻¹
  rw [mul_inv_cancel, valInt_one] at h
  linarith

lemma valInt_div (x y : Kˣ) : valInt K (x / y) = valInt K x - valInt K y := by
  rw [div_eq_mul_inv, valInt_mul, valInt_inv]; ring

lemma valInt_neg (x : Kˣ) : valInt K (-x) = valInt K x := by
  simp [valInt]

lemma valInt_zpow (x : Kˣ) (n : ℤ) : valInt K (x ^ n) = n * valInt K x := by
  induction n using Int.induction_on with
  | zero => simp [valInt_one]
  | succ k ih =>
    rw [zpow_add, zpow_one, valInt_mul, ih]
    ring
  | pred k ih =>
    rw [zpow_sub, zpow_one, valInt_mul, valInt_inv, ih]
    ring

lemma valInt_eq_coe (x : Kˣ) :
    IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K (ValuativeRel.valuation K (x : K)) =
      WithZero.coe (Multiplicative.ofAdd (-valInt K x)) := by
  simp only [valInt, neg_neg, ofAdd_toAdd, WithZero.coe_unzero]

lemma valInt_le_iff (x y : Kˣ) :
    valInt K x ≤ valInt K y ↔
      ValuativeRel.valuation K (y : K) ≤ ValuativeRel.valuation K (x : K) := by
  rw [← (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K).toOrderIso.le_iff_le]
  change (valInt K x ≤ valInt K y) ↔
    IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K (ValuativeRel.valuation K (y : K)) ≤
      IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K (ValuativeRel.valuation K (x : K))
  rw [valInt_eq_coe x, valInt_eq_coe y]
  simp only [WithZero.coe_le_coe, Multiplicative.ofAdd_le]
  omega

lemma valInt_nonneg_iff (x : Kˣ) :
    0 ≤ valInt K x ↔ (x : K) ∈ 𝒪[K] := by
  have h1 : (0 : ℤ) = valInt K 1 := valInt_one.symm
  rw [h1, valInt_le_iff]
  simp only [Units.val_one, map_one]
  exact Iff.rfl

lemma mem_maximalIdeal_iff_valInt_pos (x : 𝒪[K]) :
    x ∈ 𝓂[K] ↔ x.val ∈ memBall K 1 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  by_cases hx : x.val = 0
  · constructor
    · intro _ h0; exact (h0 hx).elim
    · intro _ hu
      rcases hu with ⟨u, hu⟩
      have h1 : (u.val.val : K) * u.inv.val = 1 := congrArg Subtype.val u.val_inv
      rw [hu, hx, zero_mul] at h1
      exact zero_ne_one h1
  · constructor
    · intro hnu h0
      have hnn : 0 ≤ valInt K (Units.mk0 x.val h0) := (valInt_nonneg_iff _).mpr x.prop
      by_contra hlt
      have h0eq : valInt K (Units.mk0 x.val h0) = 0 := by omega
      apply hnu
      have hinv_mem : x.val⁻¹ ∈ 𝒪[K] := by
        have hmk : Units.mk0 x.val⁻¹ (inv_ne_zero h0) = (Units.mk0 x.val h0)⁻¹ := by ext; rfl
        exact (valInt_nonneg_iff (Units.mk0 x.val⁻¹ (inv_ne_zero h0))).mp (by rw [hmk, valInt_inv, h0eq]; simp)
      exact isUnit_iff_exists_inv.mpr ⟨⟨x.val⁻¹, hinv_mem⟩, Subtype.ext (mul_inv_cancel₀ h0)⟩
    · intro hball hu
      obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp hu
      have hy0 : y.val ≠ 0 := by
        intro h0; have := congrArg Subtype.val hy; simp [h0] at this
      have hmul : Units.mk0 x.val hx * Units.mk0 y.val hy0 = 1 :=
        Units.ext (congrArg Subtype.val hy)
      have hsum := valInt_mul (Units.mk0 x.val hx) (Units.mk0 y.val hy0)
      rw [hmul, valInt_one] at hsum
      have hx1 : 1 ≤ valInt K (Units.mk0 x.val hx) := hball hx
      have hy0' : 0 ≤ valInt K (Units.mk0 y.val hy0) := (valInt_nonneg_iff _).mpr y.prop
      omega

lemma exists_uniformizer (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] : ∃ ϖ : Kˣ, valInt K ϖ = 1 := by
  let g := (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K).symm
    (WithZero.coe (Multiplicative.ofAdd (-1 : ℤ)))
  obtain ⟨x, hx⟩ := ValuativeRel.valuation_surjective g
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, map_zero] at hx
    have hg0 : g ≠ 0 := by
      simp [g]
    exact hg0 hx.symm
  refine ⟨Units.mk0 x hx0, ?_⟩
  have hcoe := valInt_eq_coe (Units.mk0 x hx0)
  simp only [Units.val_mk0, hx, g, OrderMonoidIso.apply_symm_apply] at hcoe
  have h1 := Multiplicative.toAdd.congr_arg (WithZero.coe_inj.mp hcoe)
  simp only [toAdd_ofAdd] at h1
  omega

lemma memBall_iff_valuation (n : ℤ) (x : K) :
    x ∈ memBall K n ↔
      IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K (ValuativeRel.valuation K x) ≤
        WithZero.coe (Multiplicative.ofAdd (-n)) := by
  by_cases hx : x = 0
  · subst hx; simp [memBall]
  · constructor
    · intro h
      have h1 := h hx
      have hcoe := valInt_eq_coe (Units.mk0 x hx)
      simp only [Units.val_mk0] at hcoe
      rw [hcoe, WithZero.coe_le_coe, Multiplicative.ofAdd_le]
      omega
    · intro h hx'
      have hcoe := valInt_eq_coe (Units.mk0 x hx')
      simp only [Units.val_mk0] at hcoe
      rw [hcoe, WithZero.coe_le_coe, Multiplicative.ofAdd_le] at h
      omega

lemma memBall_mono {m n : ℤ} (h : m ≤ n) : memBall K n ≤ memBall K m :=
  fun _ hx hx0 => le_trans h (hx hx0)

lemma memBall_zero_iff (x : K) : x ∈ memBall K 0 ↔ x ∈ 𝒪[K] := by
  by_cases hx : x = 0
  · subst hx; simp [memBall]
  · constructor
    · intro h; exact (valInt_nonneg_iff (Units.mk0 x hx)).mp (h hx)
    · intro h hx'; exact (valInt_nonneg_iff (Units.mk0 x hx')).mpr h

lemma memBall_one_iff (x : 𝒪[K]) : x.val ∈ memBall K 1 ↔ x ∈ 𝓂[K] :=
  (mem_maximalIdeal_iff_valInt_pos x).symm

lemma memBall_mul {m n : ℤ} {x y : K} (hx : x ∈ memBall K m) (hy : y ∈ memBall K n) :
    x * y ∈ memBall K (m + n) := by
  intro h0
  have hx0 : x ≠ 0 := left_ne_zero_of_mul h0
  have hy0 : y ≠ 0 := right_ne_zero_of_mul h0
  have hmk : Units.mk0 (x * y) h0 = Units.mk0 x hx0 * Units.mk0 y hy0 := by ext; rfl
  rw [hmk, valInt_mul]
  linarith [hx hx0, hy hy0]

lemma card_residueField_pos (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] : 1 < Nat.card 𝓀[K] := by
  let : Fintype 𝓀[K] := Fintype.ofFinite 𝓀[K]
  rw [Nat.card_eq_fintype_card]
  exact Fintype.one_lt_card

lemma absVal_zero : absVal K 0 = 0 := by simp [absVal]

lemma absVal_of_ne_zero {x : K} (hx : x ≠ 0) :
    absVal K x = (Nat.card 𝓀[K] : ℝ) ^ (-valInt K (Units.mk0 x hx)) := by
  simp [absVal, hx]

lemma absVal_pos {x : K} (hx : x ≠ 0) : 0 < absVal K x := by
  rw [absVal_of_ne_zero hx]
  have hq : (0 : ℝ) < Nat.card 𝓀[K] := by
    exact_mod_cast lt_trans zero_lt_one (card_residueField_pos K)
  exact zpow_pos hq _

lemma absVal_nonneg (x : K) : 0 ≤ absVal K x := by
  by_cases hx : x = 0
  · simp [hx, absVal_zero]
  · exact le_of_lt (absVal_pos hx)

lemma absVal_mul (x y : K) : absVal K (x * y) = absVal K x * absVal K y := by
  by_cases hx : x = 0
  · simp [hx, absVal_zero]
  by_cases hy : y = 0
  · simp [hy, absVal_zero]
  have hxy : x * y ≠ 0 := mul_ne_zero hx hy
  rw [absVal_of_ne_zero hxy, absVal_of_ne_zero hx, absVal_of_ne_zero hy]
  have hmk : Units.mk0 (x * y) hxy = Units.mk0 x hx * Units.mk0 y hy := by ext; rfl
  rw [hmk, valInt_mul, neg_add, zpow_add₀]
  exact_mod_cast (ne_of_gt (lt_trans zero_lt_one (card_residueField_pos K)))

lemma absVal_inv (x : K) : absVal K x⁻¹ = (absVal K x)⁻¹ := by
  by_cases hx : x = 0
  · simp [hx, absVal_zero]
  have hxi : x⁻¹ ≠ 0 := inv_ne_zero hx
  rw [absVal_of_ne_zero hxi, absVal_of_ne_zero hx]
  have hmk : Units.mk0 x⁻¹ hxi = (Units.mk0 x hx)⁻¹ := by ext; rfl
  rw [hmk, valInt_inv, neg_neg, zpow_neg, inv_inv]

lemma absVal_neg (x : K) : absVal K (-x) = absVal K x := by
  by_cases hx : x = 0
  · simp [hx]
  have hnx : -x ≠ 0 := neg_ne_zero.mpr hx
  rw [absVal_of_ne_zero hnx, absVal_of_ne_zero hx]
  have hmk : Units.mk0 (-x) hnx = -(Units.mk0 x hx) := by ext; rfl
  rw [hmk, valInt_neg]

lemma absVal_one : absVal K 1 = 1 := by
  rw [absVal_of_ne_zero one_ne_zero]
  have hmk : Units.mk0 (1 : K) one_ne_zero = 1 := by ext; rfl
  rw [hmk, valInt_one, neg_zero, zpow_zero]

end Valuations

section QuadExt

variable {F E : Type*} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E]

/-- Fixed field of the nontrivial involution `σ` on a quadratic extension `E / F` is `F`. -/
lemma sigma_fixed_iff (σ : E ≃ₐ[F] E) (hfin : Module.finrank F E = 2) (hσ : σ ≠ AlgEquiv.refl)
    (x : E) : σ x = x ↔ ∃ a : F, algebraMap F E a = x := by
  constructor
  · intro hx
    have : FiniteDimensional F E := Module.finite_of_finrank_pos (by omega)
    let fixSub : Submodule F E :=
      { carrier := { y : E | σ y = y }
        add_mem' := fun {a b} ha hb => by
          change σ (a + b) = a + b
          rw [map_add, ha, hb]
        zero_mem' := by simp
        smul_mem' := fun c y hy => by
          change σ (c • y) = c • y
          rw [Algebra.smul_def, map_mul, σ.commutes, hy, ← Algebra.smul_def] }
    let baseSub : Submodule F E := (Algebra.linearMap F E).range
    have hle : baseSub ≤ fixSub := by
      rintro _ ⟨a, rfl⟩
      exact σ.commutes a
    have hne : fixSub ≠ ⊤ := by
      intro htop
      apply hσ
      ext y
      have hy : y ∈ fixSub := htop ▸ Submodule.mem_top
      exact hy
    have hfin_base : Module.finrank F baseSub = 1 := by
      rw [LinearMap.finrank_range_of_inj (algebraMap F E).injective, Module.finrank_self]
    have hfin_fix_lt : Module.finrank F fixSub < Module.finrank F E :=
      Submodule.finrank_lt hne
    have hfin_fix_ge : 1 ≤ Module.finrank F fixSub := by
      rw [← hfin_base]
      exact Submodule.finrank_mono hle
    have hfin_eq : Module.finrank F baseSub = Module.finrank F fixSub := by omega
    have heq : baseSub = fixSub := Submodule.eq_of_le_of_finrank_eq hle hfin_eq
    have hx_mem : x ∈ baseSub := heq ▸ hx
    exact hx_mem
  · rintro ⟨a, rfl⟩
    exact σ.commutes a

lemma algebraMap_trace_eq (σ : E ≃ₐ[F] E) (hfin : Module.finrank F E = 2) (hσ : σ ≠ AlgEquiv.refl)
    (hσ_inv : ∀ x, σ (σ x) = x) (x : E) :
    algebraMap F E (Algebra.trace F E x) = x + σ x := by
  by_cases hx : ∃ a : F, algebraMap F E a = x
  · rcases hx with ⟨a, rfl⟩
    rw [σ.commutes, Algebra.trace_algebraMap, hfin, map_nsmul, two_nsmul]
  · have : FiniteDimensional F E := Module.finite_of_finrank_pos (by omega)
    have hlin : LinearIndependent F ![1, x] := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Algebra.smul_def, mul_one] at hg
      have hg1 : g 1 = 0 := by
        by_contra h1
        apply hx
        refine ⟨-(g 0 / g 1), ?_⟩
        rw [map_neg, map_div₀]
        have h1' : algebraMap F E (g 1) ≠ 0 := (map_ne_zero_iff _ (algebraMap F E).injective).mpr h1
        field_simp [h1']
        linear_combination -hg
      have hg0 : g 0 = 0 := by
        rw [hg1, map_zero, zero_mul, add_zero] at hg
        exact (algebraMap F E).injective (by simpa using hg)
      intro i; fin_cases i <;> assumption
    have hspan : Submodule.span F (Set.range ![1, x]) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [finrank_span_eq_card hlin, Fintype.card_fin, hfin]
    let b : Module.Basis (Fin 2) F E := Module.Basis.mk hlin hspan.ge
    have hT : ∃ t : F, algebraMap F E t = x + σ x :=
      (sigma_fixed_iff σ hfin hσ (x + σ x)).mp (by simp [hσ_inv, add_comm])
    have hN : ∃ n : F, algebraMap F E n = x * σ x :=
      (sigma_fixed_iff σ hfin hσ (x * σ x)).mp (by simp [hσ_inv, mul_comm])
    rcases hT with ⟨t, ht⟩
    rcases hN with ⟨n, hn⟩
    have hquad : x * x = (-n) • (1 : E) + t • x := by
      rw [Algebra.smul_def, Algebra.smul_def, map_neg, ht, hn]
      ring
    rw [Algebra.trace_eq_matrix_trace b, Matrix.trace_fin_two]
    have hb0 : b 0 = 1 := by simp [b]
    have hb1 : b 1 = x := by simp [b]
    have h00 : Algebra.leftMulMatrix b x 0 0 = 0 := by
      rw [Algebra.leftMulMatrix_eq_repr_mul, hb0, mul_one, ← hb1, b.repr_self,
        Finsupp.single_eq_of_ne (by decide)]
    have h11 : Algebra.leftMulMatrix b x 1 1 = t := by
      rw [Algebra.leftMulMatrix_eq_repr_mul, hb1, hquad, ← hb0, ← hb1, map_add, map_smul, map_smul,
        b.repr_self, b.repr_self]
      simp
    rw [h00, h11, zero_add, ht]

lemma algebraMap_norm_eq (σ : E ≃ₐ[F] E) (hfin : Module.finrank F E = 2) (hσ : σ ≠ AlgEquiv.refl)
    (hσ_inv : ∀ x, σ (σ x) = x) (x : E) :
    algebraMap F E (Algebra.norm F x) = x * σ x := by
  by_cases hx : ∃ a : F, algebraMap F E a = x
  · rcases hx with ⟨a, rfl⟩
    rw [σ.commutes, Algebra.norm_algebraMap, hfin, map_pow, sq]
  · have : FiniteDimensional F E := Module.finite_of_finrank_pos (by omega)
    have hlin : LinearIndependent F ![1, x] := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Algebra.smul_def, mul_one] at hg
      have hg1 : g 1 = 0 := by
        by_contra h1
        apply hx
        refine ⟨-(g 0 / g 1), ?_⟩
        rw [map_neg, map_div₀]
        have h1' : algebraMap F E (g 1) ≠ 0 := (map_ne_zero_iff _ (algebraMap F E).injective).mpr h1
        field_simp [h1']
        linear_combination -hg
      have hg0 : g 0 = 0 := by
        rw [hg1, map_zero, zero_mul, add_zero] at hg
        exact (algebraMap F E).injective (by simpa using hg)
      intro i; fin_cases i <;> assumption
    have hspan : Submodule.span F (Set.range ![1, x]) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [finrank_span_eq_card hlin, Fintype.card_fin, hfin]
    let b : Module.Basis (Fin 2) F E := Module.Basis.mk hlin hspan.ge
    have hT : ∃ t : F, algebraMap F E t = x + σ x :=
      (sigma_fixed_iff σ hfin hσ (x + σ x)).mp (by simp [hσ_inv, add_comm])
    have hN : ∃ n : F, algebraMap F E n = x * σ x :=
      (sigma_fixed_iff σ hfin hσ (x * σ x)).mp (by simp [hσ_inv, mul_comm])
    rcases hT with ⟨t, ht⟩
    rcases hN with ⟨n, hn⟩
    have hquad : x * x = (-n) • (1 : E) + t • x := by
      rw [Algebra.smul_def, Algebra.smul_def, map_neg, ht, hn]
      ring
    rw [Algebra.norm_eq_matrix_det b, Matrix.det_fin_two]
    have hb0 : b 0 = 1 := by simp [b]
    have hb1 : b 1 = x := by simp [b]
    have h00 : Algebra.leftMulMatrix b x 0 0 = 0 := by
      rw [Algebra.leftMulMatrix_eq_repr_mul, hb0, mul_one, ← hb1, b.repr_self,
        Finsupp.single_eq_of_ne (by decide)]
    have h10 : Algebra.leftMulMatrix b x 1 0 = 1 := by
      rw [Algebra.leftMulMatrix_eq_repr_mul, hb0, mul_one, ← hb1, b.repr_self,
        Finsupp.single_eq_same]
    have h01 : Algebra.leftMulMatrix b x 0 1 = -n := by
      rw [Algebra.leftMulMatrix_eq_repr_mul, hb1, hquad, ← hb0, ← hb1, map_add, map_smul, map_smul,
        b.repr_self, b.repr_self]
      simp
    rw [h00, h10, h01, zero_mul, mul_one, zero_sub, neg_neg, hn]

/-- Hensel root for `r^2 - r + a = 0` with `a ∈ 𝓂[F]` via Picard iteration `r_{n+1} = r_n^2 + a`. -/
lemma exists_root_quad_hensel (a : 𝒪[F]) (ha : a ∈ 𝓂[F]) :
    ∃ r : 𝒪[F], r ^ 2 - r + a = 0 := by
  let := IsTopologicalAddGroup.rightUniformSpace F
  have := isUniformAddGroup_of_addCommGroup (G := F)
  let seq : ℕ → 𝒪[F] := Nat.rec 0 (fun _ r => r ^ 2 + a)
  have hmem : ∀ n, seq n ∈ 𝓂[F] := by
    intro n
    induction n with
    | zero => exact Ideal.zero_mem _
    | succ k ih =>
      change seq k ^ 2 + a ∈ 𝓂[F]
      rw [sq]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ ih) ha
  have hdiff : ∀ n, seq (n + 1) - seq n ∈ 𝓂[F] ^ (n + 1) := by
    intro n
    induction n with
    | zero =>
      simp only [seq, zero_add, pow_one, sq]
      simpa using ha
    | succ k ih =>
      have heq : seq (k + 2) - seq (k + 1) = (seq (k + 1) - seq k) * (seq (k + 1) + seq k) := by
        change (seq (k + 1) ^ 2 + a) - (seq k ^ 2 + a) = _
        ring
      rw [heq, pow_succ]
      exact Ideal.mul_mem_mul ih (Ideal.add_mem _ (hmem (k + 1)) (hmem k))
  have hcauchy : ∀ {m n : ℕ}, m ≤ n → seq m ≡ seq n [SMOD (𝓂[F] ^ m • (⊤ : Submodule 𝒪[F] 𝒪[F]))] := by
    intro m n hmn
    induction hmn with
    | refl => exact SModEq.refl _
    | @step k hmk ih =>
      refine ih.trans ?_
      rw [SModEq.sub_mem, Ideal.smul_top_eq_map]
      have hsub : seq k - seq (k + 1) = -(seq (k + 1) - seq k) := by ring
      rw [show k.succ = k + 1 from rfl, hsub]
      simpa using Submodule.neg_mem _ (Ideal.pow_le_pow_right (Nat.le_succ_of_le hmk) (hdiff k))
  obtain ⟨r, hr⟩ := (inferInstance : IsPrecomplete 𝓂[F] 𝒪[F]).prec' seq hcauchy
  refine ⟨r, ?_⟩
  have hmod : ∀ n : ℕ, r ^ 2 - r + a ∈ 𝓂[F] ^ n := by
    intro n
    have hrn : r - seq n ∈ 𝓂[F] ^ n := by
      have h := hr n
      rw [SModEq.sub_mem, Ideal.smul_top_eq_map] at h
      rw [show r - seq n = -(seq n - r) by ring]
      exact Submodule.neg_mem _ (by simpa using h)
    have hrn1 : r - seq (n + 1) ∈ 𝓂[F] ^ n := by
      have h := hr (n + 1)
      rw [SModEq.sub_mem, Ideal.smul_top_eq_map] at h
      rw [show r - seq (n + 1) = -(seq (n + 1) - r) by ring]
      exact Ideal.pow_le_pow_right (Nat.le_succ n) (Submodule.neg_mem _ (by simpa using h))
    have hdecomp : r ^ 2 - r + a = (r - seq n) * (r + seq n) - (r - seq (n + 1)) := by
      change r ^ 2 - r + a = (r - seq n) * (r + seq n) - (r - (seq n ^ 2 + a))
      ring
    rw [hdecomp]
    exact Ideal.sub_mem _ (Ideal.mul_mem_right _ _ hrn) hrn1
  by_contra hne
  have hneF : (r ^ 2 - r + a : 𝒪[F]).val ≠ 0 := by
    intro h0; apply hne; exact Subtype.ext h0
  let v := Int.toNat (valInt F (Units.mk0 (r ^ 2 - r + a : 𝒪[F]).val hneF))
  have hm := hmod (v + 1)
  have hpow : ∀ (k : ℕ) (z : 𝒪[F]), z ∈ 𝓂[F] ^ k → z.val ∈ memBall F (k : ℤ) := by
    intro k
    induction k with
    | zero =>
      intro z _
      exact (memBall_zero_iff z.val).mpr z.prop
    | succ k ih =>
      intro z hz
      rw [pow_succ] at hz
      refine Submodule.mul_induction_on hz ?_ ?_
      · intro x hx y hy
        have hx' := ih x hx
        have hy' := (memBall_one_iff y).mpr hy
        simpa [Nat.cast_succ] using memBall_mul hx' hy'
      · intro x y hx hy
        exact (memBall F _).add_mem hx hy
  have hval := hpow (v + 1) _ hm hneF
  have hnn : 0 ≤ valInt F (Units.mk0 (r ^ 2 - r + a : 𝒪[F]).val hneF) :=
    (valInt_nonneg_iff _).mpr (r ^ 2 - r + a : 𝒪[F]).prop
  have hv : (v : ℤ) = valInt F (Units.mk0 (r ^ 2 - r + a : 𝒪[F]).val hneF) :=
    Int.toNat_of_nonneg hnn
  omega

/-- Galois invariance of `valInt E`: `v_E(σ(u)) = v_E(u)`. -/
lemma valInt_sigma (σ : E ≃ₐ[F] E) (hfin : Module.finrank F E = 2) (hσ : σ ≠ AlgEquiv.refl)
    (hσ_inv : ∀ x, σ (σ x) = x)
    (hunram : ∀ x : Fˣ, valInt E (Units.map (algebraMap F E).toMonoidHom x) = valInt F x)
    (u : Eˣ) : valInt E (Units.map σ.toMonoidHom u) = valInt E u := by
  have hnot_lt : ∀ v : Eˣ, ¬ (valInt E v < valInt E (Units.map σ.toMonoidHom v)) := by
    intro v hlt
    obtain ⟨ϖ, hϖ⟩ := exists_uniformizer F
    let w : Eˣ := v * (Units.map (algebraMap F E).toMonoidHom ϖ) ^ (-valInt E v)
    have hvw : valInt E w = 0 := by
      rw [valInt_mul, valInt_zpow, hunram ϖ, hϖ]; ring
    have hsw : Units.map σ.toMonoidHom w =
        Units.map σ.toMonoidHom v * (Units.map (algebraMap F E).toMonoidHom ϖ) ^ (-valInt E v) := by
      ext; simp [w, map_mul, map_zpow, σ.commutes]
    have hvsw : 0 < valInt E (Units.map σ.toMonoidHom w) := by
      rw [hsw, valInt_mul, valInt_zpow, hunram ϖ, hϖ]; omega
    let t : F := Algebra.trace F E (w : E)
    have ht_eq : algebraMap F E t = (w : E) + σ (w : E) :=
      algebraMap_trace_eq σ hfin hσ hσ_inv (w : E)
    have ht0 : t ≠ 0 := by
      intro h0
      rw [h0, map_zero] at ht_eq
      have hneg : σ (w : E) = -(w : E) := by linear_combination -ht_eq
      have hmk : Units.map σ.toMonoidHom w = -w := by ext; exact hneg
      rw [hmk, valInt_neg, hvw] at hvsw
      omega
    let y : E := (algebraMap F E t)⁻¹ * (w : E)
    have ht_ne : algebraMap F E t ≠ 0 := (map_ne_zero_iff _ (algebraMap F E).injective).mpr ht0
    have hy0 : y ≠ 0 := mul_ne_zero (inv_ne_zero ht_ne) w.ne_zero
    have hy_add : y + σ y = 1 := by
      simp only [y, map_mul, map_inv₀, σ.commutes]
      rw [← mul_add, ← ht_eq, inv_mul_cancel₀ ht_ne]
    have hval_t : valInt F (Units.mk0 t ht0) = 0 := by
      rw [← hunram (Units.mk0 t ht0)]
      have hmk : Units.map (algebraMap F E).toMonoidHom (Units.mk0 t ht0) =
          Units.mk0 ((w : E) + σ (w : E)) (by rw [← ht_eq]; exact ht_ne) := by
        ext; exact ht_eq
      rw [hmk]
      have hge0 : 0 ≤ valInt E (Units.mk0 ((w : E) + σ (w : E)) (by rw [← ht_eq]; exact ht_ne)) := by
        have hw0 : (w : E) ∈ memBall E 0 := fun hx => by
          have : Units.mk0 (w : E) hx = w := by ext; rfl
          rw [this, hvw]
        have hsw0 : σ (w : E) ∈ memBall E 0 := fun hx => by
          have : Units.mk0 (σ (w : E)) hx = Units.map σ.toMonoidHom w := by ext; rfl
          rw [this]; omega
        exact (memBall E 0).add_mem hw0 hsw0 _
      have hle0 : valInt E (Units.mk0 ((w : E) + σ (w : E)) (by rw [← ht_eq]; exact ht_ne)) ≤ 0 := by
        by_contra hgt
        push Not at hgt
        have hsum1 : (w : E) + σ (w : E) ∈ memBall E 1 := fun hx => by
          have : Units.mk0 ((w : E) + σ (w : E)) hx =
              Units.mk0 ((w : E) + σ (w : E)) (by rw [← ht_eq]; exact ht_ne) := by ext; rfl
          rw [this]; omega
        have hsw1 : σ (w : E) ∈ memBall E 1 := fun hx => by
          have : Units.mk0 (σ (w : E)) hx = Units.map σ.toMonoidHom w := by ext; rfl
          rw [this]; omega
        have hw1 : (w : E) ∈ memBall E 1 := by
          simpa using (memBall E 1).sub_mem hsum1 hsw1
        have := hw1 w.ne_zero
        have hmkw : Units.mk0 (w : E) w.ne_zero = w := by ext; rfl
        rw [hmkw, hvw] at this
        omega
      omega
    have hvy : valInt E (Units.mk0 y hy0) = 0 := by
      have hmk : Units.mk0 y hy0 =
          (Units.map (algebraMap F E).toMonoidHom (Units.mk0 t ht0))⁻¹ * w := by
        ext; simp [y]
      rw [hmk, valInt_mul, valInt_inv, hunram, hval_t, hvw]; ring
    have hvsy : 0 < valInt E (Units.map σ.toMonoidHom (Units.mk0 y hy0)) := by
      have hmk : Units.map σ.toMonoidHom (Units.mk0 y hy0) =
          (Units.map (algebraMap F E).toMonoidHom (Units.mk0 t ht0))⁻¹ *
            Units.map σ.toMonoidHom w := by
        ext; simp [y, map_mul, map_inv₀, σ.commutes]
      rw [hmk, valInt_mul, valInt_inv, hunram, hval_t]; omega
    let n : F := Algebra.norm F y
    have hn_eq : algebraMap F E n = y * σ y :=
      algebraMap_norm_eq σ hfin hσ hσ_inv y
    have hn_ball : n ∈ memBall F 1 := by
      intro hn0
      have hmk : Units.map (algebraMap F E).toMonoidHom (Units.mk0 n hn0) =
          Units.mk0 y hy0 * Units.map σ.toMonoidHom (Units.mk0 y hy0) := by
        ext; exact hn_eq
      have hpos : 0 < valInt F (Units.mk0 n hn0) := by
        rw [← hunram, hmk, valInt_mul, hvy]; omega
      omega
    have hn_int : n ∈ 𝒪[F] := (memBall_zero_iff n).mp (memBall_mono (by omega : (0 : ℤ) ≤ 1) hn_ball)
    obtain ⟨r, hr⟩ := exists_root_quad_hensel ⟨n, hn_int⟩
      ((memBall_one_iff ⟨n, hn_int⟩).mp hn_ball)
    have hrF : (r.val : F) ^ 2 - r.val + n = 0 := congrArg Subtype.val hr
    have hy_quad : (y - algebraMap F E r.val) * (y - (1 - algebraMap F E r.val)) = 0 := by
      have h1 : y ^ 2 - y + algebraMap F E n = 0 := by
        rw [hn_eq]
        linear_combination y * hy_add
      have h2 : (algebraMap F E r.val) ^ 2 - algebraMap F E r.val + algebraMap F E n = 0 := by
        have := congrArg (algebraMap F E) hrF
        simpa using this
      linear_combination h1 - h2
    rcases mul_eq_zero.mp hy_quad with h1 | h2
    · have hyr : y = algebraMap F E r.val := sub_eq_zero.mp h1
      have hsy : σ y = y := by rw [hyr, σ.commutes]
      have hmk : Units.map σ.toMonoidHom (Units.mk0 y hy0) = Units.mk0 y hy0 := by
        ext; exact hsy
      rw [hmk, hvy] at hvsy; omega
    · have hyr : y = algebraMap F E (1 - r.val) := by
        rw [map_sub, map_one]; exact sub_eq_zero.mp h2
      have hsy : σ y = y := by rw [hyr, σ.commutes]
      have hmk : Units.map σ.toMonoidHom (Units.mk0 y hy0) = Units.mk0 y hy0 := by
        ext; exact hsy
      rw [hmk, hvy] at hvsy; omega
  rcases lt_trichotomy (valInt E (Units.map σ.toMonoidHom u)) (valInt E u) with hlt | heq | hgt
  · exfalso
    apply hnot_lt (Units.map σ.toMonoidHom u)
    have hss : Units.map σ.toMonoidHom (Units.map σ.toMonoidHom u) = u := by
      ext; exact hσ_inv u.val
    rw [hss]; exact hlt
  · exact heq
  · exact (hnot_lt u hgt).elim

lemma sigma_memBall (σ : E ≃ₐ[F] E) (hfin : Module.finrank F E = 2) (hσ : σ ≠ AlgEquiv.refl)
    (hσ_inv : ∀ x, σ (σ x) = x)
    (hunram : ∀ x : Fˣ, valInt E (Units.map (algebraMap F E).toMonoidHom x) = valInt F x)
    (n : ℤ) (x : E) : σ x ∈ memBall E n ↔ x ∈ memBall E n := by
  constructor
  · intro h hx
    have hsx : σ x ≠ 0 := by intro h0; exact hx (σ.injective (by simpa using h0))
    have := h hsx
    have hmk : Units.mk0 (σ x) hsx = Units.map σ.toMonoidHom (Units.mk0 x hx) := by ext; rfl
    rw [hmk, valInt_sigma σ hfin hσ hσ_inv hunram] at this
    exact this
  · intro h hsx
    have hx : x ≠ 0 := by intro h0; apply hsx; simp [h0]
    have hmk : Units.mk0 (σ x) hsx = Units.map σ.toMonoidHom (Units.mk0 x hx) := by ext; rfl
    rw [hmk, valInt_sigma σ hfin hσ hσ_inv hunram]
    exact h hx

lemma absVal_sigma (σ : E ≃ₐ[F] E) (hfin : Module.finrank F E = 2) (hσ : σ ≠ AlgEquiv.refl)
    (hσ_inv : ∀ x, σ (σ x) = x)
    (hunram : ∀ x : Fˣ, valInt E (Units.map (algebraMap F E).toMonoidHom x) = valInt F x)
    (x : E) : absVal E (σ x) = absVal E x := by
  by_cases hx : x = 0
  · simp [hx]
  have hsx : σ x ≠ 0 := by intro h0; exact hx (σ.injective (by simpa using h0))
  rw [absVal_of_ne_zero hsx, absVal_of_ne_zero hx]
  have hmk : Units.mk0 (σ x) hsx = Units.map σ.toMonoidHom (Units.mk0 x hx) := by ext; rfl
  rw [hmk, valInt_sigma σ hfin hσ hσ_inv hunram]

lemma valInt_norm (σ : E ≃ₐ[F] E) (hfin : Module.finrank F E = 2) (hσ : σ ≠ AlgEquiv.refl)
    (hσ_inv : ∀ x, σ (σ x) = x)
    (hunram : ∀ x : Fˣ, valInt E (Units.map (algebraMap F E).toMonoidHom x) = valInt F x)
    (x : Eˣ) :
    valInt F (Units.mk0 (Algebra.norm F (x : E)) (by
      intro h0
      have h1 := algebraMap_norm_eq σ hfin hσ hσ_inv (x : E)
      rw [h0, map_zero] at h1
      rcases mul_eq_zero.mp h1.symm with h2 | h2
      · exact x.ne_zero h2
      · exact x.ne_zero (σ.injective (by simpa using h2)))) = 2 * valInt E x := by
  have hne : Algebra.norm F (x : E) ≠ 0 := by
    intro h0
    have h1 := algebraMap_norm_eq σ hfin hσ hσ_inv (x : E)
    rw [h0, map_zero] at h1
    rcases mul_eq_zero.mp h1.symm with h2 | h2
    · exact x.ne_zero h2
    · exact x.ne_zero (σ.injective (by simpa using h2))
  rw [← hunram (Units.mk0 (Algebra.norm F (x : E)) hne)]
  have hmk : Units.map (algebraMap F E).toMonoidHom (Units.mk0 (Algebra.norm F (x : E)) hne) =
      x * Units.map σ.toMonoidHom x := by
    ext; exact algebraMap_norm_eq σ hfin hσ hσ_inv (x : E)
  rw [hmk, valInt_mul, valInt_sigma σ hfin hσ hσ_inv hunram]
  ring

/-- The unramified character `γ` with `γ|_{Fˣ} = ω` is uniquely given by `γ(u) = (-1)^{v_E(u)}`. -/
lemma gamma_eq_neg_one_pow
    (hunram : ∀ x : Fˣ, valInt E (Units.map (algebraMap F E).toMonoidHom x) = valInt F x)
    (γ : Eˣ →* ℂˣ)
    (hγ_unram : ∀ u : Eˣ, valInt E u = 0 → γ u = 1)
    (hγ_res : ∀ x : Fˣ, γ (Units.map (algebraMap F E).toMonoidHom x) = unramifiedQuadChar F x)
    (u : Eˣ) : γ u = (-1 : ℂˣ) ^ valInt E u := by
  obtain ⟨ϖ, hϖ⟩ := exists_uniformizer F
  let ϖE : Eˣ := Units.map (algebraMap F E).toMonoidHom ϖ
  have hϖE : valInt E ϖE = 1 := by rw [hunram ϖ, hϖ]
  let v : Eˣ := u * ϖE ^ (-valInt E u)
  have hv : valInt E v = 0 := by rw [valInt_mul, valInt_zpow, hϖE]; ring
  have hu : u = v * ϖE ^ valInt E u := by
    simp [v, mul_assoc, ← zpow_add]
  calc γ u = γ (v * ϖE ^ valInt E u) := congrArg γ hu
    _ = γ v * (γ ϖE) ^ valInt E u := by rw [map_mul, map_zpow]
    _ = (-1 : ℂˣ) ^ valInt E u := by
      rw [hγ_unram v hv, one_mul, hγ_res ϖ]
      simp [unramifiedQuadChar, hϖ]

/-- Residue field cardinality for an unramified quadratic extension: `|𝓀[E]| = |𝓀[F]|^2`. -/
lemma card_residueField_ext (σ : E ≃ₐ[F] E) (hfin : Module.finrank F E = 2) (hσ : σ ≠ AlgEquiv.refl)
    (hσ_inv : ∀ x, σ (σ x) = x)
    (hunram : ∀ x : Fˣ, valInt E (Units.map (algebraMap F E).toMonoidHom x) = valInt F x) :
    Nat.card 𝓀[E] = (Nat.card 𝓀[F]) ^ 2 := by
  -- Ring hom `𝒪[F] →+* 𝒪[E]` and induced field hom `𝓀[F] →+* 𝓀[E]`.
  let ιO : 𝒪[F] →+* 𝒪[E] :=
    { toFun := fun a => ⟨algebraMap F E a.val, (memBall_zero_iff _).mp (fun h0 => by
        have ha0 : a.val ≠ 0 := fun h => h0 (by simp [h])
        have hmk : Units.mk0 (algebraMap F E a.val) h0 =
            Units.map (algebraMap F E).toMonoidHom (Units.mk0 a.val ha0) := by ext; rfl
        rw [hmk, hunram]
        exact (memBall_zero_iff a.val).mpr a.prop ha0)⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _) }
  have hιO_max : ∀ a : 𝒪[F], a ∈ 𝓂[F] → ιO a ∈ 𝓂[E] := by
    intro a ha
    rw [mem_maximalIdeal_iff_valInt_pos] at ha ⊢
    intro h0
    have ha0 : a.val ≠ 0 := fun h => h0 (by change algebraMap F E a.val = 0; simp [h])
    have hmk : Units.mk0 (algebraMap F E a.val) h0 =
        Units.map (algebraMap F E).toMonoidHom (Units.mk0 a.val ha0) := by ext; rfl
    change valInt E (Units.mk0 (algebraMap F E a.val) h0) ≥ 1
    rw [hmk, hunram]
    exact ha ha0
  let ιk : 𝓀[F] →+* 𝓀[E] := Ideal.Quotient.lift 𝓂[F]
    ((Ideal.Quotient.mk 𝓂[E]).comp ιO) (fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr (hιO_max a ha))
  letI : Algebra 𝓀[F] 𝓀[E] := ιk.toAlgebra
  have hle2 : Module.finrank 𝓀[F] 𝓀[E] ≤ 2 := by
    -- Any 3 elements of `𝓀[E]` are linearly dependent over `𝓀[F]`.
    haveI : FiniteDimensional 𝓀[F] 𝓀[E] := Module.Finite.of_finite
    by_contra hgt
    push Not at hgt
    have h3 : 3 ≤ Module.finrank 𝓀[F] 𝓀[E] := hgt
    let b := Module.finBasis 𝓀[F] 𝓀[E]
    have hcard : 3 ≤ Fintype.card (Fin (Module.finrank 𝓀[F] 𝓀[E])) := by
      rw [Fintype.card_fin]; exact h3
    let v : Fin 3 → 𝓀[E] := fun i => b ⟨i.val, lt_of_lt_of_le i.isLt h3⟩
    have hv_lin : LinearIndependent 𝓀[F] v :=
      b.linearIndependent.comp (fun i : Fin 3 => ⟨i.val, lt_of_lt_of_le i.isLt h3⟩)
        (fun i j hij => Fin.ext (Fin.mk.inj hij))
    -- Lift `v i` to `w i : 𝒪[E]`.
    let w : Fin 3 → 𝒪[E] := fun i => (Ideal.Quotient.mk_surjective (v i)).choose
    have hw : ∀ i, Ideal.Quotient.mk 𝓂[E] (w i) = v i :=
      fun i => (Ideal.Quotient.mk_surjective (v i)).choose_spec
    -- `(w i).val` are linearly dependent over `F` since `finrank F E = 2 < 3`.
    have hdep : ¬ LinearIndependent F (fun i : Fin 3 => (w i).val) := by
      intro hli
      haveI : FiniteDimensional F E := Module.finite_of_finrank_pos (by omega)
      have hcard' := hli.fintype_card_le_finrank
      rw [Fintype.card_fin, hfin] at hcard'
      omega
    rw [Fintype.not_linearIndependent_iff] at hdep
    rcases hdep with ⟨c, hcsum, ⟨i₀, hi₀⟩⟩
    -- Scale `c` by a power of uniformizer so `min_i v_F(c i) = 0`.
    classical
    obtain ⟨ϖ, hϖ⟩ := exists_uniformizer F
    let S : Finset (Fin 3) := Finset.univ.filter (fun i => c i ≠ 0)
    have hS : S.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩
    let vals : Finset ℤ := S.image (fun i => if h : c i = 0 then 0 else valInt F (Units.mk0 (c i) h))
    have hvals : vals.Nonempty := hS.image _
    let m : ℤ := vals.min' hvals
    obtain ⟨j₀, hj₀S, hj₀m⟩ := Finset.mem_image.mp (Finset.min'_mem vals hvals)
    have hj₀ : c j₀ ≠ 0 := (Finset.mem_filter.mp hj₀S).2
    have hcm : valInt F (Units.mk0 (c j₀) hj₀) = m := by simpa [hj₀] using hj₀m
    let c' : Fin 3 → F := fun i => ((ϖ : F) ^ (-m)) * c i
    have hc'_int : ∀ i, c' i ∈ 𝒪[F] := by
      intro i
      rw [← memBall_zero_iff]
      intro h0
      have hci : c i ≠ 0 := by intro h; apply h0; simp [c', h]
      have hmem : valInt F (Units.mk0 (c i) hci) ∈ vals := by
        refine Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hci⟩, ?_⟩
        simp [hci]
      have hle : m ≤ valInt F (Units.mk0 (c i) hci) := Finset.min'_le vals _ hmem
      have hmk : Units.mk0 (c' i) h0 = ϖ ^ (-m) * Units.mk0 (c i) hci := by ext; simp [c']
      rw [hmk, valInt_mul, valInt_zpow, hϖ]; omega
    have hc'_unit : ¬ (⟨c' j₀, hc'_int j₀⟩ : 𝒪[F]) ∈ 𝓂[F] := by
      rw [mem_maximalIdeal_iff_valInt_pos]
      intro hball
      have h0 : c' j₀ ≠ 0 := mul_ne_zero (zpow_ne_zero _ ϖ.ne_zero) hj₀
      have hmk : Units.mk0 (c' j₀) h0 = ϖ ^ (-m) * Units.mk0 (c j₀) hj₀ := by ext; simp [c']
      have h1 := hball h0
      rw [hmk, valInt_mul, valInt_zpow, hϖ, hcm] at h1
      omega
    have hsum' : ∑ i : Fin 3, ιO ⟨c' i, hc'_int i⟩ * w i = 0 := by
      apply Subtype.ext
      push_cast
      have hfactor : ∀ i : Fin 3,
          (ιO ⟨c' i, hc'_int i⟩ : E) * (w i : E) =
            algebraMap F E ((ϖ : F) ^ (-m)) * (c i • (w i).val) := by
        intro i
        change algebraMap F E (((ϖ : F) ^ (-m)) * c i) * (w i).val = _
        rw [map_mul, Algebra.smul_def, mul_assoc]
      simp_rw [hfactor, ← Finset.mul_sum, hcsum, mul_zero]
    have hsum_k : ∑ i : Fin 3,
        (IsLocalRing.residue 𝒪[F] ⟨c' i, hc'_int i⟩) • v i = 0 := by
      have hmap := congrArg (IsLocalRing.residue 𝒪[E]) hsum'
      rw [map_sum, map_zero] at hmap
      convert hmap using 2 with i _
      rw [map_mul, ← hw i]
      rfl
    have hzero := (Fintype.linearIndependent_iff.mp hv_lin)
      (fun i => IsLocalRing.residue 𝒪[F] ⟨c' i, hc'_int i⟩) hsum_k j₀
    exact hc'_unit (Ideal.Quotient.eq_zero_iff_mem.mp hzero)
  have hge2 : 2 ≤ Module.finrank 𝓀[F] 𝓀[E] := by
    haveI : FiniteDimensional 𝓀[F] 𝓀[E] := Module.Finite.of_finite
    have hpos : 0 < Module.finrank 𝓀[F] 𝓀[E] := Module.finrank_pos
    by_contra hlt
    have h1 : Module.finrank 𝓀[F] 𝓀[E] = 1 := by omega
    -- `ιk : 𝓀[F] →+* 𝓀[E]` is surjective because `finrank 𝓀[F] 𝓀[E] = 1`.
    have hsurj_k : Function.Surjective ιk := by
      have hrange : (Algebra.linearMap 𝓀[F] 𝓀[E]).range = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        rw [LinearMap.finrank_range_of_inj ιk.injective, Module.finrank_self, h1]
      intro y
      have hy : y ∈ (Algebra.linearMap 𝓀[F] 𝓀[E]).range := hrange ▸ Submodule.mem_top
      exact hy
    -- Hence every `x ∈ 𝒪[E]` can be approximated mod `ϖ^n` by elements of `𝒪[F]`.
    obtain ⟨ϖ, hϖ⟩ := exists_uniformizer F
    have hϖ_int : (ϖ : F) ∈ 𝒪[F] := (valInt_nonneg_iff ϖ).mp (by omega)
    have hϖ_max : (⟨(ϖ : F), hϖ_int⟩ : 𝒪[F]) ∈ 𝓂[F] :=
      (mem_maximalIdeal_iff_valInt_pos _).mpr (fun h0 => by
        have hmk : Units.mk0 (ϖ : F) h0 = ϖ := by ext; rfl
        rw [hmk, hϖ])
    have hstep : ∀ x : 𝒪[E], ∃ a : 𝒪[F], ∃ y : 𝒪[E],
        x.val = algebraMap F E a.val + algebraMap F E (ϖ : F) * y.val := by
      intro x
      obtain ⟨q, hq⟩ := hsurj_k (Ideal.Quotient.mk 𝓂[E] x)
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
      have hdiff : x - ιO a ∈ 𝓂[E] := Ideal.Quotient.eq.mp hq.symm
      have hdiff_ball : (x - ιO a).val ∈ memBall E 1 := (mem_maximalIdeal_iff_valInt_pos _).mp hdiff
      have hϖE0 : algebraMap F E (ϖ : F) ≠ 0 :=
        (map_ne_zero_iff _ (algebraMap F E).injective).mpr ϖ.ne_zero
      let yval : E := (algebraMap F E (ϖ : F))⁻¹ * (x.val - algebraMap F E a.val)
      have hy_int : yval ∈ 𝒪[E] := by
        rw [← memBall_zero_iff]
        intro hy0
        have hd0 : x.val - algebraMap F E a.val ≠ 0 := by
          intro h0; apply hy0; simp [yval, h0]
        have hmk : Units.mk0 yval hy0 =
            (Units.map (algebraMap F E).toMonoidHom ϖ)⁻¹ * Units.mk0 (x.val - algebraMap F E a.val) hd0 := by
          ext; simp [yval]
        rw [hmk, valInt_mul, valInt_inv, hunram ϖ, hϖ]
        have := hdiff_ball hd0
        change 1 ≤ valInt E (Units.mk0 (x.val - algebraMap F E a.val) hd0) at this
        omega
      refine ⟨a, ⟨yval, hy_int⟩, ?_⟩
      simp only [yval]
      rw [← mul_assoc, mul_inv_cancel₀ hϖE0, one_mul]
      ring
    -- Every `x ∈ 𝒪[E]` lies in `Set.range (algebraMap F E)` by `IsAdicComplete 𝓂[F] 𝒪[F]`.
    have hO_sub : ∀ x : 𝒪[E], ∃ a : F, algebraMap F E a = x.val := by
      intro x
      let := IsTopologicalAddGroup.rightUniformSpace F
      have := isUniformAddGroup_of_addCommGroup (G := F)
      -- Recursively build `(a_n, y_n)` with `x = a_n + ϖ^n * y_n`.
      let recPair : ℕ → 𝒪[F] × 𝒪[E] :=
        Nat.rec (0, x) (fun n p =>
          let s := hstep p.2
          (p.1 + ⟨(ϖ : F), hϖ_int⟩ ^ n * s.choose, s.choose_spec.choose))
      have hinv : ∀ n, x.val = algebraMap F E (recPair n).1.val +
          algebraMap F E ((ϖ : F) ^ n) * (recPair n).2.val := by
        intro n
        induction n with
        | zero => simp [recPair]
        | succ k ih =>
          have hspec := (hstep (recPair k).2).choose_spec.choose_spec
          change x.val = algebraMap F E ((recPair k).1.val + (ϖ : F) ^ k * (hstep (recPair k).2).choose.val) +
            algebraMap F E ((ϖ : F) ^ (k + 1)) * (hstep (recPair k).2).choose_spec.choose.val
          rw [map_add, map_mul, pow_succ, map_mul, ih]
          linear_combination (algebraMap F E ((ϖ : F) ^ k)) * hspec
      have hdiff : ∀ n, (recPair (n + 1)).1 - (recPair n).1 ∈ 𝓂[F] ^ n := by
        intro n
        have heq : (recPair (n + 1)).1 - (recPair n).1 =
            (⟨(ϖ : F), hϖ_int⟩ : 𝒪[F]) ^ n * (hstep (recPair n).2).choose := by
          change (recPair n).1 + ⟨(ϖ : F), hϖ_int⟩ ^ n * (hstep (recPair n).2).choose - (recPair n).1 = _
          ring
        rw [heq]
        exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hϖ_max n)
      have hcauchy : ∀ {m n : ℕ}, m ≤ n →
          (recPair m).1 ≡ (recPair n).1 [SMOD (𝓂[F] ^ m • (⊤ : Submodule 𝒪[F] 𝒪[F]))] := by
        intro m n hmn
        induction hmn with
        | refl => exact SModEq.refl _
        | @step k hmk ih =>
          refine ih.trans ?_
          rw [SModEq.sub_mem, Ideal.smul_top_eq_map]
          have hsub : (recPair k).1 - (recPair (k + 1)).1 = -((recPair (k + 1)).1 - (recPair k).1) := by ring
          rw [show k.succ = k + 1 from rfl, hsub]
          simpa using Submodule.neg_mem _ (Ideal.pow_le_pow_right hmk (hdiff k))
      obtain ⟨a, ha⟩ := (inferInstance : IsPrecomplete 𝓂[F] 𝒪[F]).prec' (fun n => (recPair n).1) hcauchy
      refine ⟨a.val, ?_⟩
      by_contra hne
      have hd0 : x.val - algebraMap F E a.val ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
      let v := Int.toNat (valInt E (Units.mk0 (x.val - algebraMap F E a.val) hd0))
      have ha' := ha (v + 1)
      rw [SModEq.sub_mem, Ideal.smul_top_eq_map] at ha'
      have ha_mem : (recPair (v + 1)).1 - a ∈ 𝓂[F] ^ (v + 1) := by simpa using ha'
      have hpowF : ∀ (k : ℕ) (z : 𝒪[F]), z ∈ 𝓂[F] ^ k → z.val ∈ memBall F (k : ℤ) := by
        intro k
        induction k with
        | zero => intro z _; exact (memBall_zero_iff z.val).mpr z.prop
        | succ k ih =>
          intro z hz
          rw [pow_succ] at hz
          refine Submodule.mul_induction_on hz ?_ ?_
          · intro u hu w hw
            simpa [Nat.cast_succ] using memBall_mul (ih u hu) ((memBall_one_iff w).mpr hw)
          · intro u w hu hw; exact (memBall F _).add_mem hu hw
      have h1 : algebraMap F E ((recPair (v + 1)).1.val - a.val) ∈ memBall E ((v + 1 : ℕ) : ℤ) := by
        intro h0
        have hz0 : (recPair (v + 1)).1.val - a.val ≠ 0 := fun h => h0 (by simp [h])
        have hmk : Units.mk0 (algebraMap F E ((recPair (v + 1)).1.val - a.val)) h0 =
            Units.map (algebraMap F E).toMonoidHom (Units.mk0 _ hz0) := by ext; rfl
        rw [hmk, hunram]
        exact hpowF (v + 1) _ ha_mem hz0
      have h2 : algebraMap F E ((ϖ : F) ^ (v + 1)) * (recPair (v + 1)).2.val ∈
          memBall E ((v + 1 : ℕ) : ℤ) := by
        have hϖpow : algebraMap F E ((ϖ : F) ^ (v + 1)) ∈ memBall E ((v + 1 : ℕ) : ℤ) := by
          intro h0
          have hmk : Units.mk0 (algebraMap F E ((ϖ : F) ^ (v + 1))) h0 =
              (Units.map (algebraMap F E).toMonoidHom ϖ) ^ ((v + 1 : ℕ) : ℤ) := by
            apply Units.ext
            rw [Units.val_mk0, Units.val_zpow_eq_zpow_val, Units.coe_map, zpow_natCast, map_pow]
            rfl
          rw [hmk, valInt_zpow, hunram ϖ, hϖ, mul_one]
        simpa using memBall_mul hϖpow ((memBall_zero_iff _).mpr (recPair (v + 1)).2.prop)
      have hsum : x.val - algebraMap F E a.val =
          algebraMap F E ((recPair (v + 1)).1.val - a.val) +
            algebraMap F E ((ϖ : F) ^ (v + 1)) * (recPair (v + 1)).2.val := by
        rw [hinv (v + 1), map_sub]; ring
      have hball : x.val - algebraMap F E a.val ∈ memBall E ((v + 1 : ℕ) : ℤ) := by
        rw [hsum]; exact (memBall E _).add_mem h1 h2
      have hnn : 0 ≤ valInt E (Units.mk0 (x.val - algebraMap F E a.val) hd0) := by
        have hx0 : x.val ∈ memBall E 0 := (memBall_zero_iff x.val).mpr x.prop
        have ha0 : algebraMap F E a.val ∈ memBall E 0 := (memBall_zero_iff _).mpr (ιO a).prop
        exact (memBall E 0).sub_mem hx0 ha0 hd0
      have hval := hball hd0
      have hv : (v : ℤ) = valInt E (Units.mk0 (x.val - algebraMap F E a.val) hd0) :=
        Int.toNat_of_nonneg hnn
      omega
    -- Hence `E = range (algebraMap F E)`, so `σ = AlgEquiv.refl`, contradicting `hσ`.
    apply hσ
    ext y
    by_cases hy : y = 0
    · simp [hy]
    let k := valInt E (Units.mk0 y hy)
    let z : E := algebraMap F E ((ϖ : F) ^ (-k)) * y
    have hz_int : z ∈ 𝒪[E] := by
      rw [← memBall_zero_iff]
      intro hz0
      have hmk : Units.mk0 z hz0 =
          (Units.map (algebraMap F E).toMonoidHom ϖ) ^ (-k) * Units.mk0 y hy := by
        ext; simp [z, map_zpow]
      rw [hmk, valInt_mul, valInt_zpow, hunram ϖ, hϖ]; omega
    obtain ⟨a, ha⟩ := hO_sub ⟨z, hz_int⟩
    have hy_eq : y = algebraMap F E ((ϖ : F) ^ k * a) := by
      rw [map_mul, ha]
      simp only [z, ← mul_assoc, ← map_mul]
      have h1 : (ϖ : F) ^ k * (ϖ : F) ^ (-k) = 1 := by
        rw [← zpow_add₀ ϖ.ne_zero]; simp
      rw [h1, map_one, one_mul]
    rw [hy_eq, σ.commutes]; rfl
  have hfin_k : Module.finrank 𝓀[F] 𝓀[E] = 2 := by omega
  haveI : FiniteDimensional 𝓀[F] 𝓀[E] := Module.Finite.of_finite
  let b := Module.finBasis 𝓀[F] 𝓀[E]
  rw [Nat.card_congr b.equivFun.toEquiv, Nat.card_pi, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, hfin_k]

/-- Surjectivity of `Tr_{E/F} : ϖ^n 𝒪[E] → ϖ^n 𝒪[F]` for an unramified quadratic extension. -/
lemma trace_surj_memBall (σ : E ≃ₐ[F] E) (hfin : Module.finrank F E = 2) (hσ : σ ≠ AlgEquiv.refl)
    (hσ_inv : ∀ x, σ (σ x) = x)
    (hunram : ∀ x : Fˣ, valInt E (Units.map (algebraMap F E).toMonoidHom x) = valInt F x) :
    ∃ y : E, y ∈ memBall E 0 ∧ Algebra.trace F E y = 1 := by
  -- First show `∃ z ∈ 𝒪[E], Tr(z) ∈ 𝒪[F]ˣ`, then scale.
  have hex : ∃ z : 𝒪[E], ¬ (⟨Algebra.trace F E z.val, (memBall_zero_iff _).mp (fun h0 => by
      have htr := algebraMap_trace_eq σ hfin hσ hσ_inv z.val
      have hsz : σ z.val ∈ memBall E 0 :=
        (sigma_memBall σ hfin hσ hσ_inv hunram 0 z.val).mpr ((memBall_zero_iff _).mpr z.prop)
      have hsum : z.val + σ z.val ∈ memBall E 0 :=
        (memBall E 0).add_mem ((memBall_zero_iff _).mpr z.prop) hsz
      have htr0 : algebraMap F E (Algebra.trace F E z.val) ≠ 0 :=
        (map_ne_zero_iff _ (algebraMap F E).injective).mpr h0
      have hmk : Units.mk0 (algebraMap F E (Algebra.trace F E z.val)) htr0 =
          Units.map (algebraMap F E).toMonoidHom (Units.mk0 (Algebra.trace F E z.val) h0) := by
        ext; rfl
      rw [← hunram, ← hmk]
      have hsum' := hsum (by rw [← htr]; exact htr0)
      have hmk' : Units.mk0 (z.val + σ z.val) (by rw [← htr]; exact htr0) =
          Units.mk0 (algebraMap F E (Algebra.trace F E z.val)) htr0 := by ext; exact htr.symm
      rw [← hmk']; exact hsum')⟩ : 𝒪[F]) ∈ 𝓂[F] := by
    -- Build the induced residue field automorphism `σ̄ : 𝓀[E] ≃+* 𝓀[E]` and show `σ̄ ≠ id`.
    let ιO : 𝒪[F] →+* 𝒪[E] :=
      { toFun := fun a => ⟨algebraMap F E a.val, (memBall_zero_iff _).mp (fun h0 => by
          have ha0 : a.val ≠ 0 := fun h => h0 (by simp [h])
          have hmk : Units.mk0 (algebraMap F E a.val) h0 =
              Units.map (algebraMap F E).toMonoidHom (Units.mk0 a.val ha0) := by ext; rfl
          rw [hmk, hunram]
          exact (memBall_zero_iff a.val).mpr a.prop ha0)⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _)
        map_zero' := Subtype.ext (map_zero _)
        map_add' := fun _ _ => Subtype.ext (map_add _ _ _) }
    have hιO_max : ∀ a : 𝒪[F], a ∈ 𝓂[F] → ιO a ∈ 𝓂[E] := by
      intro a ha
      rw [mem_maximalIdeal_iff_valInt_pos] at ha ⊢
      intro h0
      have ha0 : a.val ≠ 0 := fun h => h0 (by change algebraMap F E a.val = 0; simp [h])
      have hmk : Units.mk0 (algebraMap F E a.val) h0 =
          Units.map (algebraMap F E).toMonoidHom (Units.mk0 a.val ha0) := by ext; rfl
      change valInt E (Units.mk0 (algebraMap F E a.val) h0) ≥ 1
      rw [hmk, hunram]; exact ha ha0
    let ιk : 𝓀[F] →+* 𝓀[E] := Ideal.Quotient.lift 𝓂[F]
      ((Ideal.Quotient.mk 𝓂[E]).comp ιO) (fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr (hιO_max a ha))
    let σO : 𝒪[E] →+* 𝒪[E] :=
      { toFun := fun z => ⟨σ z.val, (memBall_zero_iff _).mp
          ((sigma_memBall σ hfin hσ hσ_inv hunram 0 z.val).mpr ((memBall_zero_iff _).mpr z.prop))⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _)
        map_zero' := Subtype.ext (map_zero _)
        map_add' := fun _ _ => Subtype.ext (map_add _ _ _) }
    have hσO_max : ∀ z : 𝒪[E], z ∈ 𝓂[E] → σO z ∈ 𝓂[E] := by
      intro z hz
      rw [mem_maximalIdeal_iff_valInt_pos] at hz ⊢
      exact (sigma_memBall σ hfin hσ hσ_inv hunram 1 z.val).mpr hz
    let σk : 𝓀[E] →+* 𝓀[E] := Ideal.Quotient.lift 𝓂[E]
      ((Ideal.Quotient.mk 𝓂[E]).comp σO) (fun z hz => Ideal.Quotient.eq_zero_iff_mem.mpr (hσO_max z hz))
    -- Pick `z ∈ 𝒪[E]` with `mk z ∉ Set.range ιk` (since `|𝓀[E]| = |𝓀[F]|^2 > |𝓀[F]|`).
    have hcard := card_residueField_ext σ hfin hσ hσ_inv hunram
    have hq_gt : 1 < Nat.card 𝓀[F] := card_residueField_pos F
    have hnot_surj : ¬ Function.Surjective ιk := by
      intro hsurj
      have hle := Nat.card_le_card_of_surjective ιk hsurj
      rw [hcard] at hle
      nlinarith
    have ⟨α, hα⟩ : ∃ α, α ∉ Set.range ιk := by
      by_contra hall; push Not at hall; exact hnot_surj hall
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective α
    -- `z` satisfies `X^2 - Tr(z) X + N(z) = 0`, whose reduction mod `𝓂[E]` is irreducible over `𝓀[F]`,
    -- hence separable since `𝓀[F]` is finite, so its roots `mk z` and `σk (mk z)` are distinct!
    have hne : σk (Ideal.Quotient.mk 𝓂[E] z) ≠ Ideal.Quotient.mk 𝓂[E] z := by
      intro heq
      -- Wait: if `σk (mk z) = mk z`, then `(mk z)` is a double root of `X^2 - T̄ X + N̄`.
      -- In char ≠ 2, `2 * mk z = T̄ ∈ range ιk`, so `mk z ∈ range ιk`, contradiction!
      -- In char = 2, `X^2 + N̄ = (X - mk z)^2`, so `(mk z)^2 = N̄ ∈ range ιk`;
      -- since `x ↦ x^2` is bijective on the finite field `𝓀[F]` of char 2, `∃ c ∈ 𝓀[F], c^2 = N̄`,
      -- so `(mk z - ιk c)^2 = 0`, so `mk z = ιk c`, contradiction!
      have hT : IsLocalRing.residue 𝒪[E] z + σk (IsLocalRing.residue 𝒪[E] z) ∈ Set.range ιk := by
        have htr_mem : Algebra.trace F E z.val ∈ 𝒪[F] := by
          rw [← memBall_zero_iff]; intro h0
          have htr := algebraMap_trace_eq σ hfin hσ hσ_inv z.val
          have htr0 : algebraMap F E (Algebra.trace F E z.val) ≠ 0 :=
            (map_ne_zero_iff _ (algebraMap F E).injective).mpr h0
          have hmk : Units.mk0 (algebraMap F E (Algebra.trace F E z.val)) htr0 =
              Units.map (algebraMap F E).toMonoidHom (Units.mk0 (Algebra.trace F E z.val) h0) := by
            ext; rfl
          rw [← hunram, ← hmk]
          have hsum := (memBall E 0).add_mem ((memBall_zero_iff _).mpr z.prop)
            ((sigma_memBall σ hfin hσ hσ_inv hunram 0 z.val).mpr ((memBall_zero_iff _).mpr z.prop))
          have hsum' := hsum (by rw [← htr]; exact htr0)
          have hmk' : Units.mk0 (z.val + σ z.val) (by rw [← htr]; exact htr0) =
              Units.mk0 (algebraMap F E (Algebra.trace F E z.val)) htr0 := by ext; exact htr.symm
          rw [← hmk']; exact hsum'
        refine ⟨IsLocalRing.residue 𝒪[F] ⟨Algebra.trace F E z.val, htr_mem⟩, ?_⟩
        change IsLocalRing.residue 𝒪[E] (ιO ⟨Algebra.trace F E z.val, htr_mem⟩) =
          IsLocalRing.residue 𝒪[E] z + IsLocalRing.residue 𝒪[E] (σO z)
        rw [← map_add]
        congr 1; ext
        exact algebraMap_trace_eq σ hfin hσ hσ_inv z.val
      have hN : IsLocalRing.residue 𝒪[E] z * σk (IsLocalRing.residue 𝒪[E] z) ∈ Set.range ιk := by
        have hnm_mem : Algebra.norm F z.val ∈ 𝒪[F] := by
          rw [← memBall_zero_iff]; intro h0
          have hnm := algebraMap_norm_eq σ hfin hσ hσ_inv z.val
          have hnm0 : algebraMap F E (Algebra.norm F z.val) ≠ 0 :=
            (map_ne_zero_iff _ (algebraMap F E).injective).mpr h0
          have hmk : Units.mk0 (algebraMap F E (Algebra.norm F z.val)) hnm0 =
              Units.map (algebraMap F E).toMonoidHom (Units.mk0 (Algebra.norm F z.val) h0) := by
            ext; rfl
          rw [← hunram, ← hmk]
          have hprod := memBall_mul ((memBall_zero_iff _).mpr z.prop)
            ((sigma_memBall σ hfin hσ hσ_inv hunram 0 z.val).mpr ((memBall_zero_iff _).mpr z.prop))
          have hprod' := hprod (by rw [← hnm]; exact hnm0)
          have hmk' : Units.mk0 (z.val * σ z.val) (by rw [← hnm]; exact hnm0) =
              Units.mk0 (algebraMap F E (Algebra.norm F z.val)) hnm0 := by ext; exact hnm.symm
          rw [← hmk']; simpa using hprod'
        refine ⟨IsLocalRing.residue 𝒪[F] ⟨Algebra.norm F z.val, hnm_mem⟩, ?_⟩
        change IsLocalRing.residue 𝒪[E] (ιO ⟨Algebra.norm F z.val, hnm_mem⟩) =
          IsLocalRing.residue 𝒪[E] z * IsLocalRing.residue 𝒪[E] (σO z)
        rw [← map_mul]
        congr 1; ext
        exact algebraMap_norm_eq σ hfin hσ hσ_inv z.val
      by_cases h2 : (2 : 𝓀[E]) = 0
      · -- Characteristic 2: `(mk z)^2 ∈ range ιk`, and squaring is surjective on finite field `𝓀[F]`.
        rw [show σk (IsLocalRing.residue 𝒪[E] z) = IsLocalRing.residue 𝒪[E] z from heq] at hN
        rcases hN with ⟨c, hc⟩
        have h2F : (2 : 𝓀[F]) = 0 := ιk.injective (by rw [map_ofNat, map_zero, h2])
        have hsq_inj : Function.Injective (fun a : 𝓀[F] => a ^ 2) := by
          intro a b hab
          have hsub : (a - b) ^ 2 = 0 := by
            have hring : (a - b) ^ 2 = a ^ 2 - b ^ 2 - 2 * b * (a - b) := by ring
            rw [hring, show a ^ 2 = b ^ 2 from hab, sub_self, h2F, zero_mul, zero_mul, sub_zero]
          exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsub)
        have hsq_surj : Function.Surjective (fun a : 𝓀[F] => a ^ 2) :=
          Finite.injective_iff_surjective.mp hsq_inj
        obtain ⟨d, hd⟩ := hsq_surj c
        dsimp only at hd
        have hdiff : (IsLocalRing.residue 𝒪[E] z - ιk d) ^ 2 = 0 := by
          have hring : (IsLocalRing.residue 𝒪[E] z - ιk d) ^ 2 =
              (IsLocalRing.residue 𝒪[E] z) ^ 2 - (ιk d) ^ 2 - 2 * ιk d * (IsLocalRing.residue 𝒪[E] z - ιk d) := by
            ring
          rw [hring, h2, zero_mul, zero_mul, sub_zero, ← map_pow ιk, show d ^ 2 = c from hd, hc, sq, sub_self]
        exact hα ⟨d, (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hdiff)).symm⟩
      · -- Characteristic ≠ 2: `2 * mk z ∈ range ιk`.
        rw [show σk (IsLocalRing.residue 𝒪[E] z) = IsLocalRing.residue 𝒪[E] z from heq, ← two_mul] at hT
        rcases hT with ⟨c, hc⟩
        refine hα ⟨c / 2, ?_⟩
        change ιk (c / 2) = IsLocalRing.residue 𝒪[E] z
        rw [map_div₀, map_ofNat, hc, mul_div_cancel_left₀ _ h2]
    -- Now if `Tr(w) ∈ 𝓂[F]` for all `w ∈ 𝒪[E]`, then `w + σk w = 0` for all `w ∈ 𝓀[E]`,
    -- which forces `σk 1 = -1 = 1` (since `σk 1 = 1`), hence `σk w = w`, contradicting `hne`!
    by_contra hall
    push Not at hall
    have htr0 : ∀ w : 𝒪[E], IsLocalRing.residue 𝒪[E] w + σk (IsLocalRing.residue 𝒪[E] w) = 0 := by
      intro w
      have htr_w : Algebra.trace F E w.val ∈ 𝒪[F] := (memBall_zero_iff _).mp (fun h0 => by
        have htr := algebraMap_trace_eq σ hfin hσ hσ_inv w.val
        have htr0 : algebraMap F E (Algebra.trace F E w.val) ≠ 0 :=
          (map_ne_zero_iff _ (algebraMap F E).injective).mpr h0
        have hmk : Units.mk0 (algebraMap F E (Algebra.trace F E w.val)) htr0 =
            Units.map (algebraMap F E).toMonoidHom (Units.mk0 (Algebra.trace F E w.val) h0) := by ext; rfl
        rw [← hunram, ← hmk]
        have hsum := (memBall E 0).add_mem ((memBall_zero_iff _).mpr w.prop)
          ((sigma_memBall σ hfin hσ hσ_inv hunram 0 w.val).mpr ((memBall_zero_iff _).mpr w.prop))
        have hsum' := hsum (by rw [← htr]; exact htr0)
        have hmk' : Units.mk0 (w.val + σ w.val) (by rw [← htr]; exact htr0) =
            Units.mk0 (algebraMap F E (Algebra.trace F E w.val)) htr0 := by ext; exact htr.symm
        rw [← hmk']; exact hsum')
      have hw : (⟨Algebra.trace F E w.val, htr_w⟩ : 𝒪[F]) ∈ 𝓂[F] := hall w
      have h1 : ιO ⟨Algebra.trace F E w.val, htr_w⟩ ∈ 𝓂[E] := hιO_max _ hw
      have h2 : IsLocalRing.residue 𝒪[E] (ιO ⟨Algebra.trace F E w.val, htr_w⟩) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr h1
      have h3 : ιO ⟨Algebra.trace F E w.val, htr_w⟩ = w + σO w := by
        ext; exact algebraMap_trace_eq σ hfin hσ hσ_inv w.val
      rw [h3, map_add] at h2
      exact h2
    have h1 := htr0 1
    rw [map_one, map_one] at h1
    have h2 := htr0 z
    have hneg : σk (IsLocalRing.residue 𝒪[E] z) = -(IsLocalRing.residue 𝒪[E] z) :=
      eq_neg_of_add_eq_zero_right h2
    have hneg1 : (-1 : 𝓀[E]) = 1 := by
      linear_combination -h1
    apply hne
    change σk (IsLocalRing.residue 𝒪[E] z) = IsLocalRing.residue 𝒪[E] z
    rw [hneg, show -(IsLocalRing.residue 𝒪[E] z) = (-1 : 𝓀[E]) * IsLocalRing.residue 𝒪[E] z by ring,
      hneg1, one_mul]
  rcases hex with ⟨z, hz⟩
  have htr_ne : Algebra.trace F E z.val ≠ 0 := by
    intro h0
    apply hz
    exact Eq.subst (motive := fun x : 𝒪[F] => x ∈ 𝓂[F]) (Subtype.ext h0.symm) (Ideal.zero_mem 𝓂[F])
  have htr_val : valInt F (Units.mk0 (Algebra.trace F E z.val) htr_ne) = 0 := by
    have hge : 0 ≤ valInt F (Units.mk0 (Algebra.trace F E z.val) htr_ne) := by
      exact (valInt_nonneg_iff _).mpr (by
        simp only [Units.val_mk0]
        rw [← memBall_zero_iff]
        intro h0
        have htr := algebraMap_trace_eq σ hfin hσ hσ_inv z.val
        have htr0 : algebraMap F E (Algebra.trace F E z.val) ≠ 0 :=
          (map_ne_zero_iff _ (algebraMap F E).injective).mpr h0
        have hmk : Units.mk0 (algebraMap F E (Algebra.trace F E z.val)) htr0 =
            Units.map (algebraMap F E).toMonoidHom (Units.mk0 (Algebra.trace F E z.val) h0) := by
          ext; rfl
        rw [← hunram, ← hmk]
        have hsum := (memBall E 0).add_mem ((memBall_zero_iff _).mpr z.prop)
          ((sigma_memBall σ hfin hσ hσ_inv hunram 0 z.val).mpr ((memBall_zero_iff _).mpr z.prop))
        have hsum' := hsum (by rw [← htr]; exact htr0)
        have hmk' : Units.mk0 (z.val + σ z.val) (by rw [← htr]; exact htr0) =
            Units.mk0 (algebraMap F E (Algebra.trace F E z.val)) htr0 := by ext; exact htr.symm
        rw [← hmk']; exact hsum')
    have hlt : ¬ (1 ≤ valInt F (Units.mk0 (Algebra.trace F E z.val) htr_ne)) := by
      intro h1
      apply hz
      rw [mem_maximalIdeal_iff_valInt_pos]
      intro h0
      have hmk : Units.mk0 (Algebra.trace F E z.val) h0 =
          Units.mk0 (Algebra.trace F E z.val) htr_ne := by ext; rfl
      rw [hmk]; exact h1
    omega
  refine ⟨algebraMap F E (Algebra.trace F E z.val)⁻¹ * z.val, ?_, ?_⟩
  · have hinv_ball : algebraMap F E (Algebra.trace F E z.val)⁻¹ ∈ memBall E 0 := by
      intro h0
      have hi0 : (Algebra.trace F E z.val)⁻¹ ≠ 0 := inv_ne_zero htr_ne
      have hmk : Units.mk0 (algebraMap F E (Algebra.trace F E z.val)⁻¹) h0 =
          Units.map (algebraMap F E).toMonoidHom (Units.mk0 (Algebra.trace F E z.val) htr_ne)⁻¹ := by
        ext; simp
      rw [hmk, hunram, valInt_inv, htr_val]; simp
    simpa using memBall_mul hinv_ball ((memBall_zero_iff _).mpr z.prop)
  · rw [← Algebra.smul_def, map_smul, smul_eq_mul, inv_mul_cancel₀ htr_ne]

/-- Residue-field norm character sum: for a nontrivial additive character `χ` of `𝓀[F]`,
`∑ x : 𝓀[E], χ(N(x)) = -|𝓀[F]|`. -/
lemma sum_norm_residue (σ : E ≃ₐ[F] E) (hfin : Module.finrank F E = 2) (hσ : σ ≠ AlgEquiv.refl)
    (hσ_inv : ∀ x, σ (σ x) = x)
    (hunram : ∀ x : Fˣ, valInt E (Units.map (algebraMap F E).toMonoidHom x) = valInt F x)
    (χ : AddChar 𝓀[F] ℂ) (hχ : ∃ a : 𝓀[F], χ a ≠ 1) :
    letI : Fintype 𝓀[E] := Fintype.ofFinite 𝓀[E]
    let normK : 𝓀[E] → 𝓀[F] := fun x =>
      let z := (Ideal.Quotient.mk_surjective x).choose
      Ideal.Quotient.mk 𝓂[F] ⟨Algebra.norm F z.val, (memBall_zero_iff _).mp (fun h0 => by
        have hnm := algebraMap_norm_eq σ hfin hσ hσ_inv z.val
        have hnm0 : algebraMap F E (Algebra.norm F z.val) ≠ 0 :=
          (map_ne_zero_iff _ (algebraMap F E).injective).mpr h0
        have hmk : Units.mk0 (algebraMap F E (Algebra.norm F z.val)) hnm0 =
            Units.map (algebraMap F E).toMonoidHom (Units.mk0 (Algebra.norm F z.val) h0) := by
          ext; rfl
        rw [← hunram, ← hmk]
        have hprod := memBall_mul ((memBall_zero_iff _).mpr z.prop)
          ((sigma_memBall σ hfin hσ hσ_inv hunram 0 z.val).mpr ((memBall_zero_iff _).mpr z.prop))
        have hprod' := hprod (by rw [← hnm]; exact hnm0)
        have hmk' : Units.mk0 (z.val * σ z.val) (by rw [← hnm]; exact hnm0) =
            Units.mk0 (algebraMap F E (Algebra.norm F z.val)) hnm0 := by ext; exact hnm.symm
        rw [← hmk']; simpa using hprod')⟩
    ∑ x : 𝓀[E], χ (normK x) = -(Nat.card 𝓀[F] : ℂ) := by
  classical
  letI : Fintype 𝓀[E] := Fintype.ofFinite 𝓀[E]
  letI : Fintype 𝓀[F] := Fintype.ofFinite 𝓀[F]
  -- Define `ιk : 𝓀[F] →+* 𝓀[E]` and `σk : 𝓀[E] →+* 𝓀[E]`.
  let ιO : 𝒪[F] →+* 𝒪[E] :=
    { toFun := fun a => ⟨algebraMap F E a.val, (memBall_zero_iff _).mp (fun h0 => by
        have ha0 : a.val ≠ 0 := fun h => h0 (by simp [h])
        have hmk : Units.mk0 (algebraMap F E a.val) h0 =
            Units.map (algebraMap F E).toMonoidHom (Units.mk0 a.val ha0) := by ext; rfl
        rw [hmk, hunram]
        exact (memBall_zero_iff a.val).mpr a.prop ha0)⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _) }
  have hιO_max : ∀ a : 𝒪[F], a ∈ 𝓂[F] → ιO a ∈ 𝓂[E] := by
    intro a ha
    rw [mem_maximalIdeal_iff_valInt_pos] at ha ⊢
    intro h0
    have ha0 : a.val ≠ 0 := fun h => h0 (by change algebraMap F E a.val = 0; simp [h])
    have hmk : Units.mk0 (algebraMap F E a.val) h0 =
        Units.map (algebraMap F E).toMonoidHom (Units.mk0 a.val ha0) := by ext; rfl
    change valInt E (Units.mk0 (algebraMap F E a.val) h0) ≥ 1
    rw [hmk, hunram]; exact ha ha0
  let ιk : 𝓀[F] →+* 𝓀[E] := Ideal.Quotient.lift 𝓂[F]
    ((Ideal.Quotient.mk 𝓂[E]).comp ιO) (fun a ha => Ideal.Quotient.eq_zero_iff_mem.mpr (hιO_max a ha))
  let σO : 𝒪[E] →+* 𝒪[E] :=
    { toFun := fun z => ⟨σ z.val, (memBall_zero_iff _).mp
        ((sigma_memBall σ hfin hσ hσ_inv hunram 0 z.val).mpr ((memBall_zero_iff _).mpr z.prop))⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _) }
  have hσO_max : ∀ z : 𝒪[E], z ∈ 𝓂[E] → σO z ∈ 𝓂[E] := by
    intro z hz
    rw [mem_maximalIdeal_iff_valInt_pos] at hz ⊢
    exact (sigma_memBall σ hfin hσ hσ_inv hunram 1 z.val).mpr hz
  let σk : 𝓀[E] →+* 𝓀[E] := Ideal.Quotient.lift 𝓂[E]
    ((Ideal.Quotient.mk 𝓂[E]).comp σO) (fun z hz => Ideal.Quotient.eq_zero_iff_mem.mpr (hσO_max z hz))
  have hcardE := card_residueField_ext σ hfin hσ hσ_inv hunram
  set q := Nat.card 𝓀[F]
  have hq_pos : 1 < q := card_residueField_pos F
  -- On `𝓀[E]`, `ιk (normK x) = x * σk x`, and `σk x = x ^ q` (unique nontrivial `𝓀[F]`-automorphism).
  -- Actually even simpler: `normK` is a group hom `𝓀[E]ˣ →* 𝓀[F]ˣ`, and `σk x = x^q`!
  -- Let's prove `σk x = x ^ q` for all `x : 𝓀[E]`!
  have hσk_id : ∀ a : 𝓀[F], σk (ιk a) = ιk a := by
    intro a
    obtain ⟨a₀, rfl⟩ := Ideal.Quotient.mk_surjective a
    change Ideal.Quotient.mk 𝓂[E] (σO (ιO a₀)) = Ideal.Quotient.mk 𝓂[E] (ιO a₀)
    congr 1; ext; exact σ.commutes a₀.val
  have hσk_ne : σk ≠ RingHom.id 𝓀[E] := by
    -- Same argument: if `σk = id`, pick `α ∉ range ιk`, then `α^2 - T̄ α + N̄ = 0` has double root `α`.
    intro h_id
    have hnot_surj : ¬ Function.Surjective ιk := by
      intro hsurj
      have hle := Nat.card_le_card_of_surjective ιk hsurj
      rw [hcardE] at hle; nlinarith
    have ⟨α, hα⟩ : ∃ α, α ∉ Set.range ιk := by
      by_contra hall; push Not at hall; exact hnot_surj hall
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective α
    have heq : σk (IsLocalRing.residue 𝒪[E] z) = IsLocalRing.residue 𝒪[E] z := by rw [h_id]; rfl
    have hT : IsLocalRing.residue 𝒪[E] z + σk (IsLocalRing.residue 𝒪[E] z) ∈ Set.range ιk := by
      have htr_mem : Algebra.trace F E z.val ∈ 𝒪[F] := by
        rw [← memBall_zero_iff]; intro h0
        have htr := algebraMap_trace_eq σ hfin hσ hσ_inv z.val
        have htr0 : algebraMap F E (Algebra.trace F E z.val) ≠ 0 :=
          (map_ne_zero_iff _ (algebraMap F E).injective).mpr h0
        have hmk : Units.mk0 (algebraMap F E (Algebra.trace F E z.val)) htr0 =
            Units.map (algebraMap F E).toMonoidHom (Units.mk0 (Algebra.trace F E z.val) h0) := by
          ext; rfl
        rw [← hunram, ← hmk]
        have hsum := (memBall E 0).add_mem ((memBall_zero_iff _).mpr z.prop)
          ((sigma_memBall σ hfin hσ hσ_inv hunram 0 z.val).mpr ((memBall_zero_iff _).mpr z.prop))
        have hsum' := hsum (by rw [← htr]; exact htr0)
        have hmk' : Units.mk0 (z.val + σ z.val) (by rw [← htr]; exact htr0) =
            Units.mk0 (algebraMap F E (Algebra.trace F E z.val)) htr0 := by ext; exact htr.symm
        rw [← hmk']; exact hsum'
      refine ⟨IsLocalRing.residue 𝒪[F] ⟨Algebra.trace F E z.val, htr_mem⟩, ?_⟩
      change IsLocalRing.residue 𝒪[E] (ιO ⟨Algebra.trace F E z.val, htr_mem⟩) =
        IsLocalRing.residue 𝒪[E] z + IsLocalRing.residue 𝒪[E] (σO z)
      rw [← map_add]; congr 1; ext; exact algebraMap_trace_eq σ hfin hσ hσ_inv z.val
    have hN : IsLocalRing.residue 𝒪[E] z * σk (IsLocalRing.residue 𝒪[E] z) ∈ Set.range ιk := by
      have hnm_mem : Algebra.norm F z.val ∈ 𝒪[F] := by
        rw [← memBall_zero_iff]; intro h0
        have hnm := algebraMap_norm_eq σ hfin hσ hσ_inv z.val
        have hnm0 : algebraMap F E (Algebra.norm F z.val) ≠ 0 :=
          (map_ne_zero_iff _ (algebraMap F E).injective).mpr h0
        have hmk : Units.mk0 (algebraMap F E (Algebra.norm F z.val)) hnm0 =
            Units.map (algebraMap F E).toMonoidHom (Units.mk0 (Algebra.norm F z.val) h0) := by
          ext; rfl
        rw [← hunram, ← hmk]
        have hprod := memBall_mul ((memBall_zero_iff _).mpr z.prop)
          ((sigma_memBall σ hfin hσ hσ_inv hunram 0 z.val).mpr ((memBall_zero_iff _).mpr z.prop))
        have hprod' := hprod (by rw [← hnm]; exact hnm0)
        have hmk' : Units.mk0 (z.val * σ z.val) (by rw [← hnm]; exact hnm0) =
            Units.mk0 (algebraMap F E (Algebra.norm F z.val)) hnm0 := by ext; exact hnm.symm
        rw [← hmk']; simpa using hprod'
      refine ⟨IsLocalRing.residue 𝒪[F] ⟨Algebra.norm F z.val, hnm_mem⟩, ?_⟩
      change IsLocalRing.residue 𝒪[E] (ιO ⟨Algebra.norm F z.val, hnm_mem⟩) =
        IsLocalRing.residue 𝒪[E] z * IsLocalRing.residue 𝒪[E] (σO z)
      rw [← map_mul]; congr 1; ext; exact algebraMap_norm_eq σ hfin hσ hσ_inv z.val
    by_cases h2 : (2 : 𝓀[E]) = 0
    · rw [heq] at hN; rcases hN with ⟨c, hc⟩
      have h2F : (2 : 𝓀[F]) = 0 := ιk.injective (by rw [map_ofNat, map_zero, h2])
      have hsq_surj : Function.Surjective (fun a : 𝓀[F] => a ^ 2) :=
        Finite.injective_iff_surjective.mp (fun a b hab => by
          have hring : (a - b) ^ 2 = a ^ 2 - b ^ 2 - 2 * b * (a - b) := by ring
          rw [hab, sub_self, h2F, zero_mul, zero_mul, sub_zero] at hring
          exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hring))
      obtain ⟨d, hd⟩ := hsq_surj c
      have hdiff : (IsLocalRing.residue 𝒪[E] z - ιk d) ^ 2 = 0 := by
        have hring : (IsLocalRing.residue 𝒪[E] z - ιk d) ^ 2 =
            (IsLocalRing.residue 𝒪[E] z) ^ 2 - (ιk d) ^ 2 - 2 * ιk d * (IsLocalRing.residue 𝒪[E] z - ιk d) := by
          ring
        rw [hring, h2, zero_mul, zero_mul, sub_zero, ← map_pow ιk, show d ^ 2 = c from hd, hc, sq, sub_self]
      exact hα ⟨d, (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hdiff)).symm⟩
    · rw [heq, ← two_mul] at hT; rcases hT with ⟨c, hc⟩
      refine hα ⟨c / 2, ?_⟩
      change ιk (c / 2) = IsLocalRing.residue 𝒪[E] z
      rw [map_div₀, map_ofNat, hc, mul_div_cancel_left₀ _ h2]
  -- For every `x : 𝓀[E]`, `x` is a root of `(t - x)(t - σk x) ∈ 𝓀[F][t]`, and `x ^ q` is also a root!
  have hσk_frob : ∀ x : 𝓀[E], σk x = x ^ q := by
    -- First show `x ^ q = x ↔ x ∈ Set.range ιk` (since `|range ιk| = q` and `X^q - X` has ≤ q roots).
    have hpow_range : ∀ a : 𝓀[F], (ιk a) ^ q = ιk a := by
      intro a
      rw [← map_pow]
      congr 1
      have hfq : Fintype.card 𝓀[F] = q := (Nat.card_eq_fintype_card (α := 𝓀[F])).symm
      rw [← hfq]
      exact FiniteField.pow_card a
    -- For `x ∉ range ιk`, `x^2 - T x + N = 0` with `T, N ∈ range ιk`; raising to `q`-th power
    -- (using Frobenius in char `p` of `𝓀[E]`) gives `(x^q)^2 - T (x^q) + N = 0`!
    let p := ringChar 𝓀[E]
    have hp : p.Prime := by
      rcases CharP.char_is_prime_or_zero 𝓀[E] p with hp' | h0
      · exact hp'
      · exfalso
        have : CharP 𝓀[E] 0 := h0 ▸ ringChar.charP 𝓀[E]
        have : CharZero 𝓀[E] := CharP.charP_to_charZero 𝓀[E]
        exact not_finite 𝓀[E]
    have : Fact p.Prime := ⟨hp⟩
    have : CharP 𝓀[E] p := ringChar.charP 𝓀[E]
    have hq_pow : ∃ k : ℕ, q = p ^ k := by
      have : CharP 𝓀[F] p := (RingHom.charP_iff_charP ιk p).mpr (ringChar.charP 𝓀[E])
      obtain ⟨k, _, hk⟩ := FiniteField.card 𝓀[F] p
      exact ⟨k, by rw [show q = Fintype.card 𝓀[F] from Nat.card_eq_fintype_card]; exact_mod_cast hk⟩
    rcases hq_pow with ⟨k, hk⟩
    have hfrob_add : ∀ u v : 𝓀[E], (u + v) ^ q = u ^ q + v ^ q := by
      rw [hk]; intro u v; exact add_pow_char_pow u v p k
    intro x
    by_cases hx : ∃ a : 𝓀[F], ιk a = x
    · rcases hx with ⟨a, rfl⟩
      rw [hσk_id a, hpow_range a]
    · -- `x ∉ range ιk`, so `x ^ q ≠ x` (since `X^q - X` already has all `q` roots in `range ιk`).
      have hxq_ne : x ^ q ≠ x := by
        intro hxq
        -- Count roots of `X^q - X` in `𝓀[E]`: `range ιk` has `q` distinct roots, plus `x ∉ range ιk` gives `q + 1`!
        let P : Polynomial 𝓀[E] := Polynomial.X ^ q - Polynomial.X
        have hP0 : P ≠ 0 := by
          intro h0
          have hcoeff := congrArg (fun f => Polynomial.coeff f q) h0
          have hne1 : 1 ≠ q := ne_of_lt hq_pos
          simp [P, Polynomial.coeff_X, hne1] at hcoeff
        have hdeg : P.natDegree ≤ q := by
          refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
          · exact Polynomial.natDegree_X_pow_le q
          · exact le_trans Polynomial.natDegree_X_le (le_of_lt hq_pos)
        let R : Finset 𝓀[E] := insert x (Finset.univ.image ιk)
        have hR_card : R.card = q + 1 := by
          rw [Finset.card_insert_of_notMem (by simp [hx]),
            Finset.card_image_of_injective _ ιk.injective, Finset.card_univ,
            ← Nat.card_eq_fintype_card]
        have hR_sub : R.val ⊆ P.roots := by
          intro r hr
          rw [Polynomial.mem_roots hP0, Polynomial.IsRoot.def, Polynomial.eval_sub,
            Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero]
          rcases Finset.mem_insert.mp hr with rfl | hr'
          · exact hxq
          · rcases Finset.mem_image.mp hr' with ⟨a, _, rfl⟩
            exact hpow_range a
        have hle := Multiset.card_le_card ((Multiset.le_iff_subset R.nodup).mpr hR_sub)
        have hle' := le_trans hle (Polynomial.card_roots' P)
        have hR_eq : R.val.card = q + 1 := hR_card
        omega
      -- Both `σk x` and `x ^ q` satisfy `(t - x)(t - σk x) = 0`!
      obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
      have hT : ∃ a : 𝓀[F], ιk a = IsLocalRing.residue 𝒪[E] z + σk (IsLocalRing.residue 𝒪[E] z) := by
        have htr_mem : Algebra.trace F E z.val ∈ 𝒪[F] := by
          rw [← memBall_zero_iff]; intro h0
          have htr := algebraMap_trace_eq σ hfin hσ hσ_inv z.val
          have htr0 : algebraMap F E (Algebra.trace F E z.val) ≠ 0 :=
            (map_ne_zero_iff _ (algebraMap F E).injective).mpr h0
          have hmk : Units.mk0 (algebraMap F E (Algebra.trace F E z.val)) htr0 =
              Units.map (algebraMap F E).toMonoidHom (Units.mk0 (Algebra.trace F E z.val) h0) := by
            ext; rfl
          rw [← hunram, ← hmk]
          have hsum := (memBall E 0).add_mem ((memBall_zero_iff _).mpr z.prop)
            ((sigma_memBall σ hfin hσ hσ_inv hunram 0 z.val).mpr ((memBall_zero_iff _).mpr z.prop))
          have hsum' := hsum (by rw [← htr]; exact htr0)
          have hmk' : Units.mk0 (z.val + σ z.val) (by rw [← htr]; exact htr0) =
              Units.mk0 (algebraMap F E (Algebra.trace F E z.val)) htr0 := by ext; exact htr.symm
          rw [← hmk']; exact hsum'
        refine ⟨IsLocalRing.residue 𝒪[F] ⟨Algebra.trace F E z.val, htr_mem⟩, ?_⟩
        change IsLocalRing.residue 𝒪[E] (ιO ⟨Algebra.trace F E z.val, htr_mem⟩) =
          IsLocalRing.residue 𝒪[E] z + IsLocalRing.residue 𝒪[E] (σO z)
        rw [← map_add]; congr 1; ext; exact algebraMap_trace_eq σ hfin hσ hσ_inv z.val
      have hN : ∃ b : 𝓀[F], ιk b = IsLocalRing.residue 𝒪[E] z * σk (IsLocalRing.residue 𝒪[E] z) := by
        have hnm_mem : Algebra.norm F z.val ∈ 𝒪[F] := by
          rw [← memBall_zero_iff]; intro h0
          have hnm := algebraMap_norm_eq σ hfin hσ hσ_inv z.val
          have hnm0 : algebraMap F E (Algebra.norm F z.val) ≠ 0 :=
            (map_ne_zero_iff _ (algebraMap F E).injective).mpr h0
          have hmk : Units.mk0 (algebraMap F E (Algebra.norm F z.val)) hnm0 =
              Units.map (algebraMap F E).toMonoidHom (Units.mk0 (Algebra.norm F z.val) h0) := by
            ext; rfl
          rw [← hunram, ← hmk]
          have hprod := memBall_mul ((memBall_zero_iff _).mpr z.prop)
            ((sigma_memBall σ hfin hσ hσ_inv hunram 0 z.val).mpr ((memBall_zero_iff _).mpr z.prop))
          have hprod' := hprod (by rw [← hnm]; exact hnm0)
          have hmk' : Units.mk0 (z.val * σ z.val) (by rw [← hnm]; exact hnm0) =
              Units.mk0 (algebraMap F E (Algebra.norm F z.val)) hnm0 := by ext; exact hnm.symm
          rw [← hmk']; simpa using hprod'
        refine ⟨IsLocalRing.residue 𝒪[F] ⟨Algebra.norm F z.val, hnm_mem⟩, ?_⟩
        change IsLocalRing.residue 𝒪[E] (ιO ⟨Algebra.norm F z.val, hnm_mem⟩) =
          IsLocalRing.residue 𝒪[E] z * IsLocalRing.residue 𝒪[E] (σO z)
        rw [← map_mul]; congr 1; ext; exact algebraMap_norm_eq σ hfin hσ hσ_inv z.val
      rcases hT with ⟨a, ha⟩
      rcases hN with ⟨b, hb⟩
      set y : 𝓀[E] := IsLocalRing.residue 𝒪[E] z
      have hquad : y ^ 2 + ιk b = ιk a * y := by
        rw [ha, hb]; ring
      have hquad_q : (y ^ q) ^ 2 + ιk b = ιk a * (y ^ q) := by
        have h1 := congrArg (fun t : 𝓀[E] => t ^ q) hquad
        rw [hfrob_add, mul_pow, hpow_range a, hpow_range b, ← pow_mul, mul_comm 2 q, pow_mul] at h1
        exact h1
      have hprod0 : (y ^ q - y) * (y ^ q - σk y) = 0 := by
        have : (y ^ q - y) * (y ^ q - σk y) = (y ^ q) ^ 2 - ιk a * (y ^ q) + ιk b := by
          rw [ha, hb]; ring
        rw [this]; linear_combination hquad_q
      rcases mul_eq_zero.mp hprod0 with h1 | h2
      · exact (hxq_ne (sub_eq_zero.mp h1)).elim
      · exact (sub_eq_zero.mp h2).symm
  -- Now `ιk (normK x) = x ^ (q + 1)` for every `x : 𝓀[E]`!
  intro normK
  have hnorm_eq : ∀ x : 𝓀[E], ιk (normK x) = x ^ (q + 1) := by
    intro x
    set z := (Ideal.Quotient.mk_surjective x).choose
    have hz : IsLocalRing.residue 𝒪[E] z = x := (Ideal.Quotient.mk_surjective x).choose_spec
    have h1 : ιk (normK x) = IsLocalRing.residue 𝒪[E] z * σk (IsLocalRing.residue 𝒪[E] z) := by
      change IsLocalRing.residue 𝒪[E] (ιO ⟨Algebra.norm F z.val, _⟩) =
        IsLocalRing.residue 𝒪[E] z * IsLocalRing.residue 𝒪[E] (σO z)
      rw [← map_mul]; congr 1; ext; exact algebraMap_norm_eq σ hfin hσ hσ_inv z.val
    rw [h1, hz, hσk_frob x, pow_succ', mul_comm]
  -- Count fibers of `normK`: `normK 0 = 0`, and on `𝓀[E]ˣ`, `normK` is a group hom onto `𝓀[F]ˣ` with kernel size `q + 1`.
  have hnorm0 : normK 0 = 0 := ιk.injective (by rw [hnorm_eq, map_zero, zero_pow (Nat.succ_ne_zero q)])
  have hnorm_zero_iff : ∀ x : 𝓀[E], normK x = 0 ↔ x = 0 := by
    intro x
    constructor
    · intro h
      have h1 := hnorm_eq x
      rw [h, map_zero] at h1
      exact eq_zero_of_pow_eq_zero h1.symm
    · rintro rfl; exact hnorm0
  -- Restrict `normK` to a monoid hom `𝓀[E]ˣ →* 𝓀[F]ˣ`.
  let normU : 𝓀[E]ˣ →* 𝓀[F]ˣ :=
    { toFun := fun u => Units.mk0 (normK u.val) (fun h => u.ne_zero ((hnorm_zero_iff u.val).mp h))
      map_one' := by
        apply Units.ext; apply ιk.injective
        simp [hnorm_eq]
      map_mul' := fun u v => by
        apply Units.ext; apply ιk.injective
        simp [hnorm_eq, mul_pow] }
  -- `ker(normU) = { u : 𝓀[E]ˣ | u ^ (q + 1) = 1 }` has cardinality `q + 1` (since `𝓀[E]ˣ` is cyclic of order `q^2 - 1`).
  have hcard_unitsE : Fintype.card 𝓀[E]ˣ = q ^ 2 - 1 := by
    rw [Fintype.card_units, ← Nat.card_eq_fintype_card, hcardE]
  have hcard_unitsF : Fintype.card 𝓀[F]ˣ = q - 1 := by
    rw [Fintype.card_units, ← Nat.card_eq_fintype_card]
  have hker_le : Fintype.card normU.ker ≤ q + 1 := by
    -- Every element of `normU.ker` is a root of `X^(q+1) - 1` in `𝓀[E]`.
    let P : Polynomial 𝓀[E] := Polynomial.X ^ (q + 1) - 1
    have hP0 : P ≠ 0 := by
      intro h0
      have := congrArg (fun f => Polynomial.coeff f (q + 1)) h0
      simp [P, Polynomial.coeff_one, Nat.succ_ne_zero] at this
    have hdeg : P.natDegree ≤ q + 1 := by
      refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le (Polynomial.natDegree_X_pow_le _) ?_)
      simp
    let S : Finset 𝓀[E] := Finset.univ.image (fun u : normU.ker => (u.val : 𝓀[E]))
    have hS_card : S.card = Fintype.card normU.ker := by
      rw [Finset.card_image_of_injective _ (fun a b h => Subtype.ext (Units.ext h)), Finset.card_univ]
    have hS_sub : S.val ⊆ P.roots := by
      intro r hr
      rcases Finset.mem_image.mp hr with ⟨u, _, rfl⟩
      rw [Polynomial.mem_roots hP0, Polynomial.IsRoot.def, Polynomial.eval_sub,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, sub_eq_zero]
      have hu : normU u.val = 1 := u.prop
      have hu' : normK (u.val : 𝓀[E]) = 1 := congrArg Units.val hu
      have := hnorm_eq (u.val : 𝓀[E])
      rw [hu', map_one] at this
      exact this.symm
    have hle := le_trans (Multiset.card_le_card ((Multiset.le_iff_subset S.nodup).mpr hS_sub))
      (Polynomial.card_roots' P)
    have hS_eq : S.val.card = Fintype.card normU.ker := hS_card
    omega
  have hrange_le : Fintype.card normU.range ≤ q - 1 := by
    rw [← hcard_unitsF]
    exact Fintype.card_subtype_le _
  have hlagrange : Fintype.card 𝓀[E]ˣ = Fintype.card normU.range * Fintype.card normU.ker := by
    have h := Subgroup.card_eq_card_quotient_mul_card_subgroup normU.ker
    rw [← Fintype.card_congr (QuotientGroup.quotientKerEquivRange normU).toEquiv]
    simpa [Nat.card_eq_fintype_card] using h
  have hq_sq : q ^ 2 - 1 = (q - 1) * (q + 1) := by
    have h1 : (q - 1) * (q + 1) + 1 = q ^ 2 := by
      zify [show 1 ≤ q by omega]; ring
    omega
  have hker_eq : Fintype.card normU.ker = q + 1 := by
    rw [hcard_unitsE, hq_sq] at hlagrange
    have hmul_le : Fintype.card normU.range * Fintype.card normU.ker ≤ (q - 1) * Fintype.card normU.ker :=
      Nat.mul_le_mul_right _ hrange_le
    have hq1_pos : 0 < q - 1 := by omega
    have hge : q + 1 ≤ Fintype.card normU.ker := Nat.le_of_mul_le_mul_left (hlagrange ▸ hmul_le) hq1_pos
    omega
  have hrange_eq : Fintype.card normU.range = q - 1 := by
    rw [hcard_unitsE, hq_sq, hker_eq] at hlagrange
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < q + 1) hlagrange.symm
  have hsurj_normU : Function.Surjective normU := by
    intro y
    have htop : normU.range = ⊤ := by
      apply Subgroup.eq_top_of_card_eq
      rw [Nat.card_eq_fintype_card, hrange_eq, ← hcard_unitsF, Nat.card_eq_fintype_card]
    have hy : y ∈ normU.range := htop ▸ Subgroup.mem_top y
    exact hy
  -- Every nonzero `a : 𝓀[F]` has exactly `q + 1` preimages under `normK`.
  have hfiber : ∀ a : 𝓀[F], a ≠ 0 →
      (Finset.univ.filter (fun x : 𝓀[E] => normK x = a)).card = q + 1 := by
    intro a ha
    let u₀ : 𝓀[F]ˣ := Units.mk0 a ha
    obtain ⟨x₀, hx₀⟩ := hsurj_normU u₀
    have hbij : (Finset.univ.filter (fun x : 𝓀[E] => normK x = a)).card = Fintype.card normU.ker := by
      refine Finset.card_bij
        (fun x hx =>
          ⟨Units.mk0 x (fun h => ha (by
            have hxa : normK x = a := (Finset.mem_filter.mp hx).2
            rw [h, hnorm0] at hxa; exact hxa.symm)) * x₀⁻¹, by
          have hxa : normK x = a := (Finset.mem_filter.mp hx).2
          have hxne : x ≠ 0 := fun h => ha (by rw [h, hnorm0] at hxa; exact hxa.symm)
          change normU (Units.mk0 x hxne * x₀⁻¹) = 1
          rw [map_mul, map_inv, hx₀]
          have hmk : normU (Units.mk0 x hxne) = u₀ := Units.ext hxa
          rw [hmk, mul_inv_cancel]⟩)
        (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro x₁ _ x₂ _ heq
        have heq' := congrArg (fun k : normU.ker => (k.val * x₀ : 𝓀[E]ˣ).val) heq
        simpa using heq'
      · intro k _
        refine ⟨(k.val * x₀ : 𝓀[E]ˣ).val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · have hk : normU (k.val * x₀) = u₀ := by
            rw [map_mul, k.prop, one_mul, hx₀]
          exact congrArg Units.val hk
        · apply Subtype.ext; apply Units.ext; simp
    rw [hbij, hker_eq]
  -- Sum over `𝓀[E]` by grouping fibers of `normK`!
  have hsum_chi : ∑ a : 𝓀[F], χ a = 0 := by
    rcases hχ with ⟨a₀, ha₀⟩
    have hshift : χ a₀ * ∑ a : 𝓀[F], χ a = ∑ a : 𝓀[F], χ a := by
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.addLeft a₀) _ _ (fun a => ?_)
      simp [AddChar.map_add_eq_mul]
    have hmul0 : (χ a₀ - 1) * ∑ a : 𝓀[F], χ a = 0 := by linear_combination hshift
    exact (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr ha₀)
  have hgroup : ∑ x : 𝓀[E], χ (normK x) =
      ∑ a : 𝓀[F], ((Finset.univ.filter (fun x : 𝓀[E] => normK x = a)).card : ℂ) * χ a := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := normK) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.mp hx).2]),
      Finset.sum_const, nsmul_eq_mul]
  rw [hgroup, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : 𝓀[F]))]
  have hcard0 : (Finset.univ.filter (fun x : 𝓀[E] => normK x = 0)).card = 1 := by
    rw [Finset.card_eq_one]
    exact ⟨0, by ext x; simp [hnorm_zero_iff]⟩
  rw [hcard0, Nat.cast_one, one_mul, AddChar.map_zero_eq_one]
  have herase : ∑ a ∈ Finset.univ.erase (0 : 𝓀[F]),
      ((Finset.univ.filter (fun x : 𝓀[E] => normK x = a)).card : ℂ) * χ a =
      ((q + 1 : ℕ) : ℂ) * ∑ a ∈ Finset.univ.erase (0 : 𝓀[F]), χ a := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [hfiber a (Finset.ne_of_mem_erase ha)]
  rw [herase]
  have hsum_nz : ∑ a ∈ Finset.univ.erase (0 : 𝓀[F]), χ a = -1 := by
    have hsplit := Finset.add_sum_erase Finset.univ (fun a : 𝓀[F] => χ a) (Finset.mem_univ 0)
    rw [AddChar.map_zero_eq_one, hsum_chi] at hsplit
    linear_combination hsplit
  rw [hsum_nz]
  push_cast
  ring

end QuadExt

/-! ### Section 2: Haar integral on `𝒮(E)`, Fourier inversion, and Quadratic Gauss sum -/

section HaarIntegral

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- The image of `memBall K m` in `K ⧸ memBall K n`. -/
noncomputable def ballQuotSet (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (m n : ℤ) : Set (K ⧸ memBall K n) :=
  QuotientAddGroup.mk '' (memBall K m : Set K)

lemma isCompact_memBall (m : ℤ) : IsCompact (memBall K m : Set K) := by
  let γ := (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K).symm
    (WithZero.coe (Multiplicative.ofAdd (-m)))
  have heq : (memBall K m : Set K) = { x : K | ValuativeRel.valuation K x ≤ γ } := by
    ext x
    simp only [SetLike.mem_coe, Set.mem_setOf_eq, memBall_iff_valuation]
    rw [← (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K).toOrderIso.le_iff_le]
    change _ ↔ IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K (ValuativeRel.valuation K x) ≤
      IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K γ
    simp [γ]
  rw [heq]
  exact IsNonarchimedeanLocalField.isCompact_closedBall K γ

lemma isOpen_memBall (n : ℤ) : IsOpen (memBall K n : Set K) := by
  have hnhds : (memBall K n : Set K) ∈ nhds (0 : K) := by
    rw [(IsValuativeTopology.hasBasis_nhds_zero' K).mem_iff]
    let γ := (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K).symm
      (WithZero.coe (Multiplicative.ofAdd (-n)))
    refine ⟨γ, by simp [γ], fun x hx => ?_⟩
    rw [SetLike.mem_coe, memBall_iff_valuation]
    have hle : ValuativeRel.valuation K x ≤ γ := le_of_lt hx
    have h1 := (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K).toOrderIso.monotone hle
    change IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K (ValuativeRel.valuation K x) ≤
      IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt K γ at h1
    simpa [γ] using h1
  exact AddSubgroup.isOpen_of_mem_nhds (memBall K n) hnhds

lemma out_sub_mem {H : AddSubgroup K} {x : K} {q : K ⧸ H}
    (h : QuotientAddGroup.mk x = q) : Quotient.out q - x ∈ H := by
  have h1 : QuotientAddGroup.mk (s := H) (Quotient.out q) = QuotientAddGroup.mk x := by
    rw [QuotientAddGroup.out_eq', h]
  have h2 := H.neg_mem (QuotientAddGroup.eq.mp h1)
  rwa [show -(-Quotient.out q + x) = Quotient.out q - x by ring] at h2

lemma ballQuotSet_finite (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (m n : ℤ) : (ballQuotSet K m n).Finite := by
  have hc := isCompact_memBall (K := K) m
  have ho : ∀ x : K, IsOpen ((fun y : K => y - x) ⁻¹' (memBall K n : Set K)) :=
    fun x => (isOpen_memBall n).preimage (continuous_sub_right x)
  have hcov : (memBall K m : Set K) ⊆ ⋃ x ∈ (memBall K m : Set K),
      (fun y : K => y - x) ⁻¹' (memBall K n : Set K) := by
    intro x hx
    exact Set.mem_biUnion hx (by simp)
  obtain ⟨t, _, ht_fin, ht⟩ := hc.elim_finite_subcover_image (fun x _ => ho x) hcov
  refine (ht_fin.image (QuotientAddGroup.mk (s := memBall K n))).subset ?_
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨x, hxt, hxy⟩ := Set.mem_iUnion₂.mp (ht hy)
  refine ⟨x, hxt, ?_⟩
  rw [QuotientAddGroup.eq]
  have h1 : -x + y = y - x := by ring
  rw [h1]; exact hxy

/-- Exact cardinality of `memBall K n / memBall K (n + 1)` equals `|𝓀[K]|`. -/
lemma card_ballQuotSet_step (n : ℤ) :
    (ballQuotSet_finite K n (n + 1)).toFinset.card = Nat.card 𝓀[K] := by
  classical
  obtain ⟨ϖ, hϖ⟩ := exists_uniformizer K
  -- Multiplication by `ϖ ^ (-n)` gives a bijection `ballQuotSet K n (n + 1) ≃ 𝓀[K]`.
  let : Fintype 𝓀[K] := Fintype.ofFinite 𝓀[K]
  rw [Nat.card_eq_fintype_card]
  have hmul_int : ∀ x : K, x ∈ memBall K n → (ϖ : K) ^ (-n) * x ∈ 𝒪[K] := by
    intro x hx
    rw [← memBall_zero_iff]
    intro h0
    have hx0 : x ≠ 0 := fun h => h0 (by simp [h])
    have hmk : Units.mk0 ((ϖ : K) ^ (-n) * x) h0 = ϖ ^ (-n) * Units.mk0 x hx0 := by ext; simp
    rw [hmk, valInt_mul, valInt_zpow, hϖ]
    have := hx hx0; omega
  have hmul_max : ∀ x : K, x ∈ memBall K (n + 1) ↔
      ∃ h : (ϖ : K) ^ (-n) * x ∈ 𝒪[K], (⟨(ϖ : K) ^ (-n) * x, h⟩ : 𝒪[K]) ∈ 𝓂[K] := by
    intro x
    constructor
    · intro hx
      have hi := hmul_int x (memBall_mono (by omega : n ≤ n + 1) hx)
      refine ⟨hi, (mem_maximalIdeal_iff_valInt_pos _).mpr ?_⟩
      intro h0
      have hx0 : x ≠ 0 := fun h => h0 (by simp [h])
      have hmk : Units.mk0 ((ϖ : K) ^ (-n) * x) h0 = ϖ ^ (-n) * Units.mk0 x hx0 := by ext; simp
      rw [hmk, valInt_mul, valInt_zpow, hϖ]
      have := hx hx0; omega
    · rintro ⟨hi, hm⟩ hx0
      have h0 : (ϖ : K) ^ (-n) * x ≠ 0 := mul_ne_zero (zpow_ne_zero _ ϖ.ne_zero) hx0
      have h1 := (mem_maximalIdeal_iff_valInt_pos _).mp hm h0
      have hmk : Units.mk0 ((ϖ : K) ^ (-n) * x) h0 = ϖ ^ (-n) * Units.mk0 x hx0 := by ext; simp
      rw [hmk, valInt_mul, valInt_zpow, hϖ] at h1
      omega
  have hout_mem : ∀ q ∈ (ballQuotSet_finite K n (n + 1)).toFinset, Quotient.out q ∈ memBall K n := by
    intro q hq
    rcases (Set.Finite.mem_toFinset (ballQuotSet_finite K n (n + 1))).mp hq with ⟨y, hy, hyq⟩
    have hdiff := memBall_mono (by omega : n ≤ n + 1) (out_sub_mem hyq)
    simpa using (memBall K n).add_mem hdiff hy
  refine Finset.card_bij
    (fun q hq => IsLocalRing.residue 𝒪[K] ⟨(ϖ : K) ^ (-n) * Quotient.out q, hmul_int _ (hout_mem q hq)⟩)
    (fun _ _ => Finset.mem_univ _) ?_ ?_
  · intro q₁ hq₁ q₂ hq₂ heq
    have hsub : (⟨(ϖ : K) ^ (-n) * Quotient.out q₁, hmul_int _ (hout_mem q₁ hq₁)⟩ : 𝒪[K]) -
        ⟨(ϖ : K) ^ (-n) * Quotient.out q₂, hmul_int _ (hout_mem q₂ hq₂)⟩ ∈ 𝓂[K] :=
      Ideal.Quotient.eq.mp heq
    have hdiff_mem : Quotient.out q₁ - Quotient.out q₂ ∈ memBall K (n + 1) := by
      rw [hmul_max]
      refine ⟨(memBall_zero_iff _).mp (by
        rw [mul_sub]
        exact (memBall K 0).sub_mem ((memBall_zero_iff _).mpr (hmul_int _ (hout_mem q₁ hq₁)))
          ((memBall_zero_iff _).mpr (hmul_int _ (hout_mem q₂ hq₂)))), ?_⟩
      convert hsub using 1; ext; change (ϖ : K) ^ (-n) * (Quotient.out q₁ - Quotient.out q₂) =
        (ϖ : K) ^ (-n) * Quotient.out q₁ - (ϖ : K) ^ (-n) * Quotient.out q₂; ring
    have hmk : QuotientAddGroup.mk (s := memBall K (n + 1)) (Quotient.out q₁) =
        QuotientAddGroup.mk (Quotient.out q₂) := by
      rw [QuotientAddGroup.eq]
      have hneg : -(Quotient.out q₁) + Quotient.out q₂ = -(Quotient.out q₁ - Quotient.out q₂) := by ring
      rw [hneg]; exact (memBall K (n + 1)).neg_mem hdiff_mem
    simpa [Quotient.out_eq] using hmk
  · intro r _
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
    let y : K := (ϖ : K) ^ n * a.val
    have hy : y ∈ memBall K n := by
      intro hy0
      have ha0 : a.val ≠ 0 := fun h => hy0 (by simp [y, h])
      have hmk : Units.mk0 y hy0 = ϖ ^ n * Units.mk0 a.val ha0 := by ext; simp [y]
      rw [hmk, valInt_mul, valInt_zpow, hϖ]
      have := (valInt_nonneg_iff (Units.mk0 a.val ha0)).mpr a.prop; omega
    refine ⟨QuotientAddGroup.mk y, (Set.Finite.mem_toFinset _).mpr ⟨y, hy, rfl⟩, ?_⟩
    have hdiff : Quotient.out (QuotientAddGroup.mk (s := memBall K (n + 1)) y) - y ∈ memBall K (n + 1) := by
      have h1 : QuotientAddGroup.mk (s := memBall K (n + 1))
          (Quotient.out (QuotientAddGroup.mk (s := memBall K (n + 1)) y)) =
          QuotientAddGroup.mk y := Quotient.out_eq _
      have h2 := (memBall K (n + 1)).neg_mem (QuotientAddGroup.eq.mp h1)
      have h3 : -( -(Quotient.out (QuotientAddGroup.mk (s := memBall K (n + 1)) y)) + y) =
          Quotient.out (QuotientAddGroup.mk (s := memBall K (n + 1)) y) - y := by ring
      rwa [h3] at h2
    have hsub := (hmul_max _).mp hdiff
    rcases hsub with ⟨hi, hm⟩
    have heq_mul : (ϖ : K) ^ (-n) * y = a.val := by
      simp only [y, ← mul_assoc, ← zpow_add₀ ϖ.ne_zero]; simp
    apply Ideal.Quotient.eq.mpr
    convert hm using 1
    ext
    change (ϖ : K) ^ (-n) * Quotient.out _ - a.val =
      (ϖ : K) ^ (-n) * (Quotient.out _ - y)
    rw [mul_sub, heq_mul]

/-- Every coset in `ballQuotSet K m n` splits into `|𝓀[K]|` cosets in `ballQuotSet K m (n + 1)`. -/
lemma sum_ballQuotSet_succ {m n : ℤ} (hmn : m ≤ n) (φ : K → ℂ)
    (hφ : ∀ x y : K, y ∈ memBall K n → φ (x + y) = φ x) :
    ∑ q ∈ (ballQuotSet_finite K m (n + 1)).toFinset, φ (Quotient.out q) =
      (Nat.card 𝓀[K] : ℂ) * ∑ q ∈ (ballQuotSet_finite K m n).toFinset, φ (Quotient.out q) := by
  classical
  let proj : (K ⧸ memBall K (n + 1)) → (K ⧸ memBall K n) :=
    QuotientAddGroup.map (memBall K (n + 1)) (memBall K n) (AddMonoidHom.id K)
      (memBall_mono (by omega : n ≤ n + 1))
  have hmaps : ∀ q ∈ (ballQuotSet_finite K m (n + 1)).toFinset,
      proj q ∈ (ballQuotSet_finite K m n).toFinset := by
    intro q hq
    rcases (Set.Finite.mem_toFinset _).mp hq with ⟨x, hx, rfl⟩
    exact (Set.Finite.mem_toFinset _).mpr ⟨x, hx, rfl⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hconst : ∀ q ∈ (ballQuotSet_finite K m (n + 1)).toFinset.filter (fun q => proj q = r),
      φ (Quotient.out q) = φ (Quotient.out r) := by
    intro q hq
    have hp : proj q = r := (Finset.mem_filter.mp hq).2
    have hdiff : Quotient.out q - Quotient.out r ∈ memBall K n := by
      have h1 : QuotientAddGroup.mk (s := memBall K n) (Quotient.out q) = r := by
        calc QuotientAddGroup.mk (s := memBall K n) (Quotient.out q)
            = proj (QuotientAddGroup.mk (s := memBall K (n + 1)) (Quotient.out q)) := rfl
          _ = proj q := by rw [QuotientAddGroup.out_eq']
          _ = r := hp
      have h2 := out_sub_mem h1
      simpa using (memBall K n).neg_mem h2
    rw [show Quotient.out q = Quotient.out r + (Quotient.out q - Quotient.out r) by ring]
    exact hφ _ _ hdiff
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  congr 1
  -- Show the fiber over `r` has cardinality `Nat.card 𝓀[K]`.
  rw [← card_ballQuotSet_step (K := K) n]
  congr 1
  have hr_mem : Quotient.out r ∈ memBall K m := by
    rcases (Set.Finite.mem_toFinset _).mp hr with ⟨y, hy, hyr⟩
    simpa using (memBall K m).add_mem (memBall_mono hmn (out_sub_mem hyr)) hy
  refine Finset.card_bij
    (fun q _ => QuotientAddGroup.mk (s := memBall K (n + 1)) (Quotient.out q - Quotient.out r))
    ?_ ?_ ?_
  · intro q hq
    have hp : proj q = r := (Finset.mem_filter.mp hq).2
    have hdiff : Quotient.out q - Quotient.out r ∈ memBall K n := by
      have h1 : QuotientAddGroup.mk (s := memBall K n) (Quotient.out q) = r := by
        calc QuotientAddGroup.mk (s := memBall K n) (Quotient.out q)
            = proj (QuotientAddGroup.mk (s := memBall K (n + 1)) (Quotient.out q)) := rfl
          _ = proj q := by rw [QuotientAddGroup.out_eq']
          _ = r := hp
      simpa using (memBall K n).neg_mem (out_sub_mem h1)
    exact (Set.Finite.mem_toFinset _).mpr ⟨_, hdiff, rfl⟩
  · intro q₁ _ q₂ _ heq
    have hsub : Quotient.out q₁ - Quotient.out q₂ ∈ memBall K (n + 1) := by
      have h1 := QuotientAddGroup.eq.mp heq
      have h2 : -(Quotient.out q₁ - Quotient.out r) + (Quotient.out q₂ - Quotient.out r) =
          -(Quotient.out q₁ - Quotient.out q₂) := by ring
      rw [h2] at h1
      simpa using (memBall K (n + 1)).neg_mem h1
    have hmk : QuotientAddGroup.mk (s := memBall K (n + 1)) (Quotient.out q₁) =
        QuotientAddGroup.mk (Quotient.out q₂) := by
      rw [QuotientAddGroup.eq]
      rw [show -Quotient.out q₁ + Quotient.out q₂ = -(Quotient.out q₁ - Quotient.out q₂) by ring]
      exact (memBall K (n + 1)).neg_mem hsub
    simpa [QuotientAddGroup.out_eq'] using hmk
  · intro t ht
    rcases (Set.Finite.mem_toFinset _).mp ht with ⟨d, hd, rfl⟩
    let q := QuotientAddGroup.mk (s := memBall K (n + 1)) (Quotient.out r + d)
    have hq_mem : q ∈ (ballQuotSet_finite K m (n + 1)).toFinset :=
      (Set.Finite.mem_toFinset _).mpr ⟨Quotient.out r + d,
        (memBall K m).add_mem hr_mem (memBall_mono hmn hd), rfl⟩
    have hproj : proj q = r := by
      have h1 : QuotientAddGroup.mk (s := memBall K n) (Quotient.out r + d) =
          QuotientAddGroup.mk (Quotient.out r) := by
        rw [QuotientAddGroup.eq]
        rw [show -(Quotient.out r + d) + Quotient.out r = -d by ring]
        exact (memBall K n).neg_mem hd
      change QuotientAddGroup.mk (s := memBall K n) (Quotient.out r + d) = r
      rwa [QuotientAddGroup.out_eq'] at h1
    refine ⟨q, Finset.mem_filter.mpr ⟨hq_mem, hproj⟩, ?_⟩
    rw [QuotientAddGroup.eq]
    have h1 : Quotient.out q - (Quotient.out r + d) ∈ memBall K (n + 1) := out_sub_mem rfl
    have h2 : -(Quotient.out q - Quotient.out r) + d = -(Quotient.out q - (Quotient.out r + d)) := by ring
    rw [h2]
    exact (memBall K (n + 1)).neg_mem h1

/-- Enlarging the support ball `memBall K m` to `memBall K m'` (`m' ≤ m`) does not change the sum. -/
lemma sum_ballQuotSet_mono_left {m' m n : ℤ} (hm : m' ≤ m) (hmn : m ≤ n) (φ : K → ℂ)
    (hsupp : ∀ x : K, x ∉ memBall K m → φ x = 0) :
    ∑ q ∈ (ballQuotSet_finite K m' n).toFinset, φ (Quotient.out q) =
      ∑ q ∈ (ballQuotSet_finite K m n).toFinset, φ (Quotient.out q) := by
  classical
  have hsub : (ballQuotSet_finite K m n).toFinset ⊆ (ballQuotSet_finite K m' n).toFinset := by
    intro q hq
    rcases (Set.Finite.mem_toFinset _).mp hq with ⟨x, hx, rfl⟩
    exact (Set.Finite.mem_toFinset _).mpr ⟨x, memBall_mono hm hx, rfl⟩
  symm
  refine Finset.sum_subset hsub fun q _ hq_not => ?_
  apply hsupp
  intro hmem
  apply hq_not
  exact (Set.Finite.mem_toFinset _).mpr ⟨Quotient.out q, hmem, Quotient.out_eq q⟩

/-- Main formula for `haarInt`: independent of the choice of support bound `m` and constancy level `n`. -/
lemma haarInt_eq_sum {m n : ℤ} (hmn : m ≤ n) (φ : K → ℂ)
    (hsupp : ∀ x : K, x ∉ memBall K m → φ x = 0)
    (hconst : ∀ x y : K, y ∈ memBall K n → φ (x + y) = φ x) :
    haarInt K φ = ((Nat.card 𝓀[K] : ℂ) ^ (-n)) *
      ∑ q ∈ (ballQuotSet_finite K m n).toFinset, φ (Quotient.out q) := by
  classical
  have hmemS : φ ∈ SchwartzSpace K := by
    refine ⟨⟨Int.toNat (-m), fun x hx => hsupp x (fun h => hx (memBall_mono (by linarith [Int.self_le_toNat (-m)]) h))⟩,
      ⟨Int.toNat n, fun x y hy => hconst x y (memBall_mono (Int.self_le_toNat n) hy)⟩⟩
  have hq0 : (Nat.card 𝓀[K] : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt (lt_trans zero_lt_one (card_residueField_pos K))
  -- General invariance of `(q : ℂ)^(-b) * ∑_{ballQuotSet a b} φ` under enlarging `a` and `b`.
  have hstep_n : ∀ (a b₁ : ℤ) (k : ℕ), a ≤ b₁ →
      (∀ x y : K, y ∈ memBall K b₁ → φ (x + y) = φ x) →
      ((Nat.card 𝓀[K] : ℂ) ^ (-b₁)) * ∑ q ∈ (ballQuotSet_finite K a b₁).toFinset, φ (Quotient.out q) =
      ((Nat.card 𝓀[K] : ℂ) ^ (-(b₁ + k))) * ∑ q ∈ (ballQuotSet_finite K a (b₁ + k)).toFinset, φ (Quotient.out q) := by
    intro a b₁ k hab₁ hcb₁
    induction k with
    | zero =>
      congr 1
      · simp
      · refine Finset.sum_bij (fun q _ => QuotientAddGroup.mk (s := memBall K (b₁ + (0 : ℕ))) (Quotient.out q))
          (fun q hq => by
            rcases (Set.Finite.mem_toFinset _).mp hq with ⟨y, hy, hyq⟩
            exact (Set.Finite.mem_toFinset _).mpr ⟨Quotient.out q,
              by simpa using (memBall K a).add_mem (memBall_mono hab₁ (out_sub_mem hyq)) hy, rfl⟩)
          (fun q₁ _ q₂ _ heq => by
            have h1 := QuotientAddGroup.eq.mp heq
            have hmk : QuotientAddGroup.mk (s := memBall K b₁) (Quotient.out q₁) =
                QuotientAddGroup.mk (Quotient.out q₂) := QuotientAddGroup.eq.mpr (by simpa using h1)
            simpa [QuotientAddGroup.out_eq'] using hmk)
          (fun r hr => by
            rcases (Set.Finite.mem_toFinset _).mp hr with ⟨y, hy, rfl⟩
            refine ⟨QuotientAddGroup.mk y, (Set.Finite.mem_toFinset _).mpr ⟨y, hy, rfl⟩, ?_⟩
            rw [QuotientAddGroup.eq]
            have h1 := out_sub_mem (rfl : QuotientAddGroup.mk (s := memBall K b₁) y = _)
            have h2 := (memBall K b₁).neg_mem h1
            have h3 : -(Quotient.out (QuotientAddGroup.mk (s := memBall K b₁) y)) + y =
                -(Quotient.out (QuotientAddGroup.mk (s := memBall K b₁) y) - y) := by ring
            rw [h3]; simpa using h2)
          (fun q _ => by
            have h1 := out_sub_mem (rfl : QuotientAddGroup.mk (s := memBall K (b₁ + (0 : ℕ))) (Quotient.out q) = _)
            rw [show Quotient.out (QuotientAddGroup.mk (s := memBall K (b₁ + (0 : ℕ))) (Quotient.out q)) =
                Quotient.out q + (Quotient.out (QuotientAddGroup.mk (s := memBall K (b₁ + (0 : ℕ))) (Quotient.out q)) - Quotient.out q) by ring]
            exact (hcb₁ _ _ (by simpa using h1)).symm)
    | succ k ih =>
      rw [ih]
      have hle : a ≤ b₁ + k := by omega
      have hck : ∀ x y : K, y ∈ memBall K (b₁ + k) → φ (x + y) = φ x :=
        fun x y hy => hcb₁ x y (memBall_mono (by omega) hy)
      have hsucc := sum_ballQuotSet_succ hle φ hck
      rw [show b₁ + ↑(k + 1) = (b₁ + k) + 1 by push_cast; ring, hsucc,
        show -((b₁ + k) + 1) = -(b₁ + k) + (-1) by ring, zpow_add₀ hq0, zpow_neg_one]
      field_simp [hq0]
  have hstep_n' : ∀ (a b₁ b₂ : ℤ), a ≤ b₁ → b₁ ≤ b₂ →
      (∀ x y : K, y ∈ memBall K b₁ → φ (x + y) = φ x) →
      ((Nat.card 𝓀[K] : ℂ) ^ (-b₁)) * ∑ q ∈ (ballQuotSet_finite K a b₁).toFinset, φ (Quotient.out q) =
      ((Nat.card 𝓀[K] : ℂ) ^ (-b₂)) * ∑ q ∈ (ballQuotSet_finite K a b₂).toFinset, φ (Quotient.out q) := by
    intro a b₁ b₂ hab₁ hb hcb₁
    have hk : b₂ = b₁ + ((b₂ - b₁).toNat : ℤ) := by omega
    rw [hk]
    exact hstep_n a b₁ (b₂ - b₁).toNat hab₁ hcb₁
  unfold haarInt
  rw [dif_pos hmemS]
  set M : ℕ := hmemS.1.choose
  set N : ℕ := hmemS.2.choose
  have hM : ∀ x : K, x ∉ memBall K (-(M : ℤ)) → φ x = 0 := hmemS.1.choose_spec
  have hN : ∀ x y : K, y ∈ memBall K (N : ℤ) → φ (x + y) = φ x := hmemS.2.choose_spec
  -- Replace `∑'` over the finite set `ballQuotSet K (-M) N` with `Finset.sum`.
  have htsum : (∑' q : (ballQuotSet K (-(M : ℤ)) (N : ℤ)), φ (Quotient.out q.val)) =
      ∑ q ∈ (ballQuotSet_finite K (-(M : ℤ)) (N : ℤ)).toFinset, φ (Quotient.out q) := by
    haveI : Fintype (ballQuotSet K (-(M : ℤ)) (N : ℤ)) :=
      (ballQuotSet_finite K (-(M : ℤ)) (N : ℤ)).fintype
    rw [tsum_fintype]
    refine Finset.sum_bij (fun q _ => q.val)
      (fun q _ => (Set.Finite.mem_toFinset _).mpr q.prop)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun q hq => ⟨⟨q, (Set.Finite.mem_toFinset _).mp hq⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  change ((Nat.card 𝓀[K] : ℂ) ^ (-(N : ℤ))) *
      (∑' q : (ballQuotSet K (-(M : ℤ)) (N : ℤ)), φ (Quotient.out q.val)) = _
  rw [htsum]
  let a := min (-(M : ℤ)) m
  let b := max (N : ℤ) n
  have haM : a ≤ -(M : ℤ) := min_le_left _ _
  have ham : a ≤ m := min_le_right _ _
  have hbN : (N : ℤ) ≤ b := le_max_left _ _
  have hbn : n ≤ b := le_max_right _ _
  have h1 := sum_ballQuotSet_mono_left haM (by omega : -(M : ℤ) ≤ (N : ℤ)) φ hM
  have h2 := sum_ballQuotSet_mono_left ham hmn φ hsupp
  rw [← h1, hstep_n' a (N : ℤ) b (by omega) hbN hN,
    ← hstep_n' a n b (by omega) hbn hconst, h2]

lemma haarInt_add {φ₁ φ₂ : K → ℂ} (h₁ : φ₁ ∈ SchwartzSpace K) (h₂ : φ₂ ∈ SchwartzSpace K) :
    haarInt K (φ₁ + φ₂) = haarInt K φ₁ + haarInt K φ₂ := by
  rcases h₁ with ⟨⟨M₁, hM₁⟩, ⟨N₁, hN₁⟩⟩
  rcases h₂ with ⟨⟨M₂, hM₂⟩, ⟨N₂, hN₂⟩⟩
  let M := max M₁ M₂
  let N := max N₁ N₂
  have hM1 : ∀ x, x ∉ memBall K (-(M : ℤ)) → φ₁ x = 0 :=
    fun x hx => hM₁ x fun h => hx (memBall_mono (by omega) h)
  have hM2 : ∀ x, x ∉ memBall K (-(M : ℤ)) → φ₂ x = 0 :=
    fun x hx => hM₂ x fun h => hx (memBall_mono (by omega) h)
  have hN1 : ∀ x y, y ∈ memBall K (N : ℤ) → φ₁ (x + y) = φ₁ x :=
    fun x y hy => hN₁ x y (memBall_mono (by omega) hy)
  have hN2 : ∀ x y, y ∈ memBall K (N : ℤ) → φ₂ (x + y) = φ₂ x :=
    fun x y hy => hN₂ x y (memBall_mono (by omega) hy)
  rw [haarInt_eq_sum (by omega : -(M : ℤ) ≤ (N : ℤ)) (φ₁ + φ₂)
      (fun x hx => by simp [hM1 x hx, hM2 x hx])
      (fun x y hy => by simp [hN1 x y hy, hN2 x y hy]),
    haarInt_eq_sum (by omega : -(M : ℤ) ≤ (N : ℤ)) φ₁ hM1 hN1,
    haarInt_eq_sum (by omega : -(M : ℤ) ≤ (N : ℤ)) φ₂ hM2 hN2]
  simp [Finset.sum_add_distrib, mul_add]

lemma haarInt_smul (c : ℂ) (φ : K → ℂ) :
    haarInt K (fun x => c * φ x) = c * haarInt K φ := by
  by_cases h : φ ∈ SchwartzSpace K
  · rcases h with ⟨⟨M, hM⟩, ⟨N, hN⟩⟩
    rw [haarInt_eq_sum (by omega : -(M : ℤ) ≤ (N : ℤ)) (fun x => c * φ x)
        (fun x hx => by simp [hM x hx]) (fun x y hy => by simp [hN x y hy]),
      haarInt_eq_sum (by omega : -(M : ℤ) ≤ (N : ℤ)) φ hM hN, ← Finset.mul_sum]
    ring
  · by_cases hc : c = 0
    · subst hc
      have h0 : haarInt K (fun _ : K => (0 : ℂ)) = 0 := by
        rw [haarInt_eq_sum (le_refl (0 : ℤ)) (fun _ => 0) (fun _ _ => rfl) (fun _ _ _ => rfl)]
        simp
      simpa using h0
    · have hnot : (fun x => c * φ x) ∉ SchwartzSpace K := by
        intro hmem
        apply h
        have hsm := (SchwartzSpace K).smul_mem c⁻¹ hmem
        convert hsm using 1
        ext x; simp [hc]
      simp [haarInt, h, hnot]

lemma haarInt_translate (a : K) {φ : K → ℂ} (hφ : φ ∈ SchwartzSpace K) :
    haarInt K (fun x => φ (x + a)) = haarInt K φ := by
  classical
  rcases hφ with ⟨⟨M₀, hM₀⟩, ⟨N, hN⟩⟩
  let Ma : ℕ := if ha : a = 0 then 0 else Int.toNat (-valInt K (Units.mk0 a ha))
  let M := max M₀ Ma
  have ha_ball : a ∈ memBall K (-(M : ℤ)) := by
    intro ha
    have h1 : (Ma : ℤ) = (Int.toNat (-valInt K (Units.mk0 a ha)) : ℤ) := by simp [Ma, ha]
    have h2 := Int.self_le_toNat (-valInt K (Units.mk0 a ha))
    omega
  have hM : ∀ x, x ∉ memBall K (-(M : ℤ)) → φ x = 0 :=
    fun x hx => hM₀ x fun h => hx (memBall_mono (by omega) h)
  have hMs : ∀ x, x ∉ memBall K (-(M : ℤ)) → φ (x + a) = 0 := by
    intro x hx
    apply hM
    intro hxa
    apply hx
    simpa using (memBall K (-(M : ℤ))).sub_mem hxa ha_ball
  rw [haarInt_eq_sum (by omega : -(M : ℤ) ≤ (N : ℤ)) (fun x => φ (x + a)) hMs
      (fun x y hy => by rw [show x + y + a = (x + a) + y by ring]; exact hN (x + a) y hy),
    haarInt_eq_sum (by omega : -(M : ℤ) ≤ (N : ℤ)) φ hM hN]
  congr 1
  refine Finset.sum_bij
    (fun q _ => q + QuotientAddGroup.mk a)
    (fun q hq => by
      rcases (Set.Finite.mem_toFinset _).mp hq with ⟨x, hx, rfl⟩
      exact (Set.Finite.mem_toFinset _).mpr ⟨x + a, (memBall K (-(M : ℤ))).add_mem hx ha_ball, rfl⟩)
    (fun _ _ _ _ h => add_right_cancel h)
    (fun r hr => by
      rcases (Set.Finite.mem_toFinset _).mp hr with ⟨y, hy, rfl⟩
      refine ⟨QuotientAddGroup.mk (y - a),
        (Set.Finite.mem_toFinset _).mpr ⟨y - a, (memBall K (-(M : ℤ))).sub_mem hy ha_ball, rfl⟩, ?_⟩
      change QuotientAddGroup.mk ((y - a) + a) = _
      simp)
    (fun q _ => by
      have hdiff : Quotient.out (q + QuotientAddGroup.mk a) - (Quotient.out q + a) ∈ memBall K (N : ℤ) := by
        apply out_sub_mem
        change QuotientAddGroup.mk (Quotient.out q) + QuotientAddGroup.mk a = q + QuotientAddGroup.mk a
        rw [QuotientAddGroup.out_eq']
      rw [show Quotient.out (q + QuotientAddGroup.mk a) =
          (Quotient.out q + a) + (Quotient.out (q + QuotientAddGroup.mk a) - (Quotient.out q + a)) by ring]
      exact (hN _ _ hdiff).symm)

lemma haarInt_mul_right (a : Kˣ) {φ : K → ℂ} (hφ : φ ∈ SchwartzSpace K) :
    haarInt K (fun x => φ (x * (a : K))) = ((absVal K (a : K) : ℂ)⁻¹) * haarInt K φ := by
  classical
  rcases hφ with ⟨⟨M, hM⟩, ⟨N, hN⟩⟩
  set v := valInt K a
  have hsupp_a : ∀ x : K, x ∉ memBall K (-(M : ℤ) - v) → φ (x * (a : K)) = 0 := by
    intro x hx
    apply hM
    intro hxa
    apply hx
    intro hx0
    have hxa0 : x * (a : K) ≠ 0 := mul_ne_zero hx0 a.ne_zero
    have h1 := hxa hxa0
    have hmk : Units.mk0 (x * (a : K)) hxa0 = Units.mk0 x hx0 * a := by ext; rfl
    rw [hmk, valInt_mul] at h1
    omega
  have hconst_a : ∀ x y : K, y ∈ memBall K ((N : ℤ) - v) → φ ((x + y) * (a : K)) = φ (x * (a : K)) := by
    intro x y hy
    rw [add_mul]
    apply hN
    intro hya
    have hy0 : y ≠ 0 := left_ne_zero_of_mul hya
    have hmk : Units.mk0 (y * (a : K)) hya = Units.mk0 y hy0 * a := by ext; rfl
    rw [hmk, valInt_mul]
    have := hy hy0; omega
  rw [haarInt_eq_sum (by omega : -(M : ℤ) - v ≤ (N : ℤ) - v) (fun x => φ (x * (a : K))) hsupp_a hconst_a,
    haarInt_eq_sum (by omega : -(M : ℤ) ≤ (N : ℤ)) φ hM hN]
  have hq0 : (Nat.card 𝓀[K] : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt (lt_trans zero_lt_one (card_residueField_pos K))
  have habs : ((absVal K (a : K) : ℂ)⁻¹) = (Nat.card 𝓀[K] : ℂ) ^ v := by
    rw [absVal_of_ne_zero a.ne_zero]
    have hmk : Units.mk0 (a : K) a.ne_zero = a := by ext; rfl
    rw [hmk]
    push_cast
    rw [zpow_neg, inv_inv]
  rw [habs, ← mul_assoc, ← zpow_add₀ hq0, show v + -(N : ℤ) = -((N : ℤ) - v) by ring]
  congr 1
  refine Finset.sum_bij
    (fun q _ => QuotientAddGroup.mk (s := memBall K (N : ℤ)) (Quotient.out q * (a : K)))
    (fun q hq => by
      rcases (Set.Finite.mem_toFinset _).mp hq with ⟨x, hx, hxq⟩
      have hq_mem : Quotient.out q ∈ memBall K (-(M : ℤ) - v) := by
        simpa using (memBall K (-(M : ℤ) - v)).add_mem (memBall_mono (by omega) (out_sub_mem hxq)) hx
      refine (Set.Finite.mem_toFinset _).mpr ⟨Quotient.out q * (a : K), ?_, rfl⟩
      intro h0
      have hx0 : Quotient.out q ≠ 0 := left_ne_zero_of_mul h0
      have hmk : Units.mk0 (Quotient.out q * (a : K)) h0 = Units.mk0 (Quotient.out q) hx0 * a := by ext; rfl
      rw [hmk, valInt_mul]
      have := hq_mem hx0; omega)
    (fun q₁ _ q₂ _ heq => by
      have hsub := QuotientAddGroup.eq.mp heq
      have hdiff : Quotient.out q₁ - Quotient.out q₂ ∈ memBall K ((N : ℤ) - v) := by
        intro hd0
        have hmul0 : -(Quotient.out q₁ * (a : K)) + Quotient.out q₂ * (a : K) ≠ 0 := by
          rw [show -(Quotient.out q₁ * (a : K)) + Quotient.out q₂ * (a : K) = -(Quotient.out q₁ - Quotient.out q₂) * (a : K) by ring]
          exact mul_ne_zero (neg_ne_zero.mpr hd0) a.ne_zero
        have h1 := hsub hmul0
        have hmk : Units.mk0 (-(Quotient.out q₁ * (a : K)) + Quotient.out q₂ * (a : K)) hmul0 =
            -(Units.mk0 (Quotient.out q₁ - Quotient.out q₂) hd0) * a := by ext; simp; ring
        rw [hmk, valInt_mul, valInt_neg] at h1
        omega
      have hmk : QuotientAddGroup.mk (s := memBall K ((N : ℤ) - v)) (Quotient.out q₁) =
          QuotientAddGroup.mk (Quotient.out q₂) := by
        rw [QuotientAddGroup.eq]
        rw [show -Quotient.out q₁ + Quotient.out q₂ = -(Quotient.out q₁ - Quotient.out q₂) by ring]
        exact (memBall K ((N : ℤ) - v)).neg_mem hdiff
      simpa [Quotient.out_eq] using hmk)
    (fun r hr => by
      rcases (Set.Finite.mem_toFinset _).mp hr with ⟨y, hy, rfl⟩
      let x := y * (a⁻¹ : K)
      have hx : x ∈ memBall K (-(M : ℤ) - v) := by
        intro hx0
        have hy0 : y ≠ 0 := left_ne_zero_of_mul hx0
        have hmk : Units.mk0 x hx0 = Units.mk0 y hy0 * a⁻¹ := by ext; simp [x]
        rw [hmk, valInt_mul, valInt_inv]
        have := hy hy0; omega
      refine ⟨QuotientAddGroup.mk x, (Set.Finite.mem_toFinset _).mpr ⟨x, hx, rfl⟩, ?_⟩
      rw [QuotientAddGroup.eq]
      have hdiff : Quotient.out (QuotientAddGroup.mk (s := memBall K ((N : ℤ) - v)) x) - x ∈
          memBall K ((N : ℤ) - v) := out_sub_mem rfl
      intro h0
      have hd0 : Quotient.out (QuotientAddGroup.mk (s := memBall K ((N : ℤ) - v)) x) - x ≠ 0 := by
        intro hd
        apply h0
        have hxa : x * (a : K) = y := by simp [x]
        have hq : Quotient.out (QuotientAddGroup.mk (s := memBall K ((N : ℤ) - v)) x) = x := sub_eq_zero.mp hd
        rw [hq, hxa, neg_add_cancel]
      have hmk : Units.mk0 (-(Quotient.out (QuotientAddGroup.mk (s := memBall K ((N : ℤ) - v)) x) * (a : K)) + y) h0 =
          -(Units.mk0 (Quotient.out (QuotientAddGroup.mk (s := memBall K ((N : ℤ) - v)) x) - x) hd0) * a := by
        ext
        have hxa : x * (a : K) = y := by simp [x]
        simp only [Units.val_mk0, Units.val_mul, Units.val_neg]
        linear_combination -hxa
      rw [hmk, valInt_mul, valInt_neg]
      have := hdiff hd0; omega)
    (fun q _ => by
      have hdiff : Quotient.out (QuotientAddGroup.mk (s := memBall K (N : ℤ)) (Quotient.out q * (a : K))) -
          Quotient.out q * (a : K) ∈ memBall K (N : ℤ) := out_sub_mem rfl
      rw [show Quotient.out (QuotientAddGroup.mk (s := memBall K (N : ℤ)) (Quotient.out q * (a : K))) =
          Quotient.out q * (a : K) + (Quotient.out (QuotientAddGroup.mk (s := memBall K (N : ℤ)) (Quotient.out q * (a : K))) -
            Quotient.out q * (a : K)) by ring]
      exact (hN _ _ hdiff).symm)

lemma haarInt_indicator_ball (k : ℤ) :
    open Classical in
    haarInt K (fun x => if x ∈ memBall K k then (1 : ℂ) else 0) = (Nat.card 𝓀[K] : ℂ) ^ (-k) := by
  classical
  rw [haarInt_eq_sum (le_refl k) _
    (fun x hx => by simp [hx])
    (fun x y hy => by
      by_cases hx : x ∈ memBall K k
      · simp [hx, (memBall K k).add_mem hx hy]
      · have hxy : x + y ∉ memBall K k := fun h => hx (by simpa using (memBall K k).sub_mem h hy)
        simp [hx, hxy])]
  have hsing : (ballQuotSet_finite K k k).toFinset = {(0 : K ⧸ memBall K k)} := by
    ext q
    simp only [Set.Finite.mem_toFinset, ballQuotSet, Set.mem_image, Finset.mem_singleton]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (QuotientAddGroup.eq_zero_iff x).mpr hx
    · rintro rfl
      exact ⟨0, (memBall K k).zero_mem, rfl⟩
  rw [hsing, Finset.sum_singleton]
  have h0 : Quotient.out (0 : K ⧸ memBall K k) ∈ memBall K k :=
    (QuotientAddGroup.eq_zero_iff _).mp (Quotient.out_eq (0 : K ⧸ memBall K k))
  simp [h0]

end HaarIntegral

section FourierAndGauss

variable {F E : Type*} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E]

lemma trace_memBall (σ : E ≃ₐ[F] E) (hfin : Module.finrank F E = 2) (hσ : σ ≠ AlgEquiv.refl)
    (hσ_inv : ∀ x, σ (σ x) = x)
    (hunram : ∀ x : Fˣ, valInt E (Units.map (algebraMap F E).toMonoidHom x) = valInt F x)
    {n : ℤ} {x : E} (hx : x ∈ memBall E n) : Algebra.trace F E x ∈ memBall F n := by
  intro h0
  have htr := algebraMap_trace_eq σ hfin hσ hσ_inv x
  have htr0 : algebraMap F E (Algebra.trace F E x) ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap F E).injective).mpr h0
  have hmk : Units.mk0 (algebraMap F E (Algebra.trace F E x)) htr0 =
      Units.map (algebraMap F E).toMonoidHom (Units.mk0 (Algebra.trace F E x) h0) := by ext; rfl
  rw [← hunram, ← hmk]
  have hsum := (memBall E n).add_mem hx ((sigma_memBall σ hfin hσ hσ_inv hunram n x).mpr hx)
  have hsum' := hsum (by rw [← htr]; exact htr0)
  have hmk' : Units.mk0 (x + σ x) (by rw [← htr]; exact htr0) =
      Units.mk0 (algebraMap F E (Algebra.trace F E x)) htr0 := by ext; exact htr.symm
  rw [← hmk']; exact hsum'

lemma norm_memBall (σ : E ≃ₐ[F] E) (hfin : Module.finrank F E = 2) (hσ : σ ≠ AlgEquiv.refl)
    (hσ_inv : ∀ x, σ (σ x) = x)
    (hunram : ∀ x : Fˣ, valInt E (Units.map (algebraMap F E).toMonoidHom x) = valInt F x)
    {n : ℤ} {x : E} (hx : x ∈ memBall E n) : Algebra.norm F x ∈ memBall F (2 * n) := by
  intro h0
  have hnm := algebraMap_norm_eq σ hfin hσ hσ_inv x
  have hnm0 : algebraMap F E (Algebra.norm F x) ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap F E).injective).mpr h0
  have hmk : Units.mk0 (algebraMap F E (Algebra.norm F x)) hnm0 =
      Units.map (algebraMap F E).toMonoidHom (Units.mk0 (Algebra.norm F x) h0) := by ext; rfl
  rw [← hunram, ← hmk]
  have hprod := memBall_mul hx ((sigma_memBall σ hfin hσ hσ_inv hunram n x).mpr hx)
  have hprod' := hprod (by rw [← hnm]; exact hnm0)
  have hmk' : Units.mk0 (x * σ x) (by rw [← hnm]; exact hnm0) =
      Units.mk0 (algebraMap F E (Algebra.norm F x)) hnm0 := by ext; exact hnm.symm
  rw [← hmk']; simpa [two_mul] using hprod'

/-- Existence of `y ∈ memBall E (-k)` with `ψ(Tr(x * σ y)) ≠ 1` whenever `x ∉ memBall E k`. -/
lemma exists_psi_trace_ne_one (σ : E ≃ₐ[F] E) (hfin : Module.finrank F E = 2) (hσ : σ ≠ AlgEquiv.refl)
    (hσ_inv : ∀ x, σ (σ x) = x)
    (hunram : ∀ x : Fˣ, valInt E (Units.map (algebraMap F E).toMonoidHom x) = valInt F x)
    (ψ : AddChar F ℂ) (hψ_nontriv : ∃ x : Fˣ, valInt F x = -1 ∧ ψ (x : F) ≠ 1)
    (k : ℤ) {x : E} (hx : x ∉ memBall E k) :
    ∃ y : E, y ∈ memBall E (-k) ∧ ψ (Algebra.trace F E (x * σ y)) ≠ 1 := by
  have hx0 : x ≠ 0 := fun h => hx (by simp [h])
  have hx_lt : valInt E (Units.mk0 x hx0) < k := by
    by_contra hge; exact hx fun h => by
      have hmk : Units.mk0 x h = Units.mk0 x hx0 := by ext; rfl
      rw [hmk]; omega
  obtain ⟨t₀, ht₀_val, ht₀_ne⟩ := hψ_nontriv
  obtain ⟨y₀, hy₀_ball, hy₀_tr⟩ := trace_surj_memBall σ hfin hσ hσ_inv hunram
  -- Pick `y = σ (x⁻¹ * algebraMap F E t₀ * y₀)` so `x * σ y = algebraMap F E t₀ * y₀` has trace `t₀`!
  -- Wait: check valuation of `y`! `valInt E (x⁻¹ * t₀ * y₀) ≥ -valInt E x - 1 + 0 ≥ -k`!
  let y : E := σ (x⁻¹ * algebraMap F E (t₀ : F) * y₀)
  refine ⟨y, ?_, ?_⟩
  · rw [sigma_memBall σ hfin hσ hσ_inv hunram]
    intro hy0
    have hy₀0 : y₀ ≠ 0 := fun h => hy0 (by simp [h])
    have ht₀E0 : algebraMap F E (t₀ : F) ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap F E).injective).mpr t₀.ne_zero
    have hmk : Units.mk0 (x⁻¹ * algebraMap F E (t₀ : F) * y₀) hy0 =
        (Units.mk0 x hx0)⁻¹ * Units.map (algebraMap F E).toMonoidHom t₀ * Units.mk0 y₀ hy₀0 := by
      ext; simp
    rw [hmk, valInt_mul, valInt_mul, valInt_inv, hunram t₀, ht₀_val]
    have := hy₀_ball hy₀0
    omega
  · have hmul : x * σ y = (t₀ : F) • y₀ := by
      simp only [y, hσ_inv, Algebra.smul_def]
      rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hx0, one_mul]
    rw [hmul, map_smul, smul_eq_mul, hy₀_tr, mul_one]
    exact ht₀_ne

/-- Character orthogonality on balls: `∫_{memBall (-k)} ψ(Tr(x * σ y)) dy = q_E^k` if `x ∈ memBall k`, else `0`. -/
lemma haarInt_char_orthog (σ : E ≃ₐ[F] E) (hfin : Module.finrank F E = 2) (hσ : σ ≠ AlgEquiv.refl)
    (hσ_inv : ∀ x, σ (σ x) = x)
    (hunram : ∀ x : Fˣ, valInt E (Units.map (algebraMap F E).toMonoidHom x) = valInt F x)
    (ψ : AddChar F ℂ)
    (hψ_triv : ∀ x : F, x ∈ memBall F 0 → ψ x = 1)
    (hψ_nontriv : ∃ x : Fˣ, valInt F x = -1 ∧ ψ (x : F) ≠ 1)
    (k : ℤ) (x : E) :
    open Classical in
    haarInt E (fun y => if y ∈ memBall E (-k) then ψ (Algebra.trace F E (x * σ y)) else 0) =
      if x ∈ memBall E k then (Nat.card 𝓀[E] : ℂ) ^ k else 0 := by
  classical
  by_cases hx : x ∈ memBall E k
  · simp only [hx, ↓reduceIte]
    have heq : (fun y => if y ∈ memBall E (-k) then ψ (Algebra.trace F E (x * σ y)) else 0) =
        (fun y => if y ∈ memBall E (-k) then (1 : ℂ) else 0) := by
      ext y
      by_cases hy : y ∈ memBall E (-k)
      · simp only [hy, ↓reduceIte]
        apply hψ_triv
        apply trace_memBall σ hfin hσ hσ_inv hunram
        have hsy := (sigma_memBall σ hfin hσ hσ_inv hunram (-k) y).mpr hy
        simpa using memBall_mul hx hsy
      · simp [hy]
    rw [heq, haarInt_indicator_ball, neg_neg]
  · simp only [hx, ↓reduceIte]
    obtain ⟨y₀, hy₀_ball, hy₀_ne⟩ :=
      exists_psi_trace_ne_one σ hfin hσ hσ_inv hunram ψ hψ_nontriv k hx
    let φ : E → ℂ := fun y => if y ∈ memBall E (-k) then ψ (Algebra.trace F E (x * σ y)) else 0
    -- `φ` is Schwartz!
    have hφS : φ ∈ SchwartzSpace E := by
      let Mx : ℕ := if hx0 : x = 0 then 0 else Int.toNat (-valInt E (Units.mk0 x hx0))
      have hx_ball : x ∈ memBall E (-(Mx : ℤ)) := by
        intro hx0
        have h1 : (Mx : ℤ) = (Int.toNat (-valInt E (Units.mk0 x hx0)) : ℤ) := by simp [Mx, hx0]
        linarith [Int.self_le_toNat (-valInt E (Units.mk0 x hx0))]
      refine ⟨⟨Int.toNat k, fun y hy => by
          have hy' : y ∉ memBall E (-k) := fun h => hy (memBall_mono (by linarith [Int.self_le_toNat k]) h)
          simp [φ, hy']⟩,
        ⟨max (Int.toNat (-k)) Mx, fun y d hd => by
          have h1 : ((-k).toNat : ℤ) ≤ ((max (Int.toNat (-k)) Mx : ℕ) : ℤ) := by
            exact_mod_cast le_max_left (Int.toNat (-k)) Mx
          have hd_k : d ∈ memBall E (-k) := memBall_mono (by linarith [Int.self_le_toNat (-k)]) hd
          have hd_x : d ∈ memBall E (Mx : ℤ) := memBall_mono (by exact_mod_cast le_max_right (Int.toNat (-k)) Mx) hd
          by_cases hy : y ∈ memBall E (-k)
          · have hyd : y + d ∈ memBall E (-k) := (memBall E (-k)).add_mem hy hd_k
            simp only [φ, hy, hyd, ↓reduceIte, map_add, mul_add, AddChar.map_add_eq_mul]
            have htr : Algebra.trace F E (x * σ d) ∈ memBall F 0 := by
              apply trace_memBall σ hfin hσ hσ_inv hunram
              have hsd := (sigma_memBall σ hfin hσ hσ_inv hunram (Mx : ℤ) d).mpr hd_x
              simpa using memBall_mul hx_ball hsd
            rw [hψ_triv _ htr, mul_one]
          · have hyd : y + d ∉ memBall E (-k) := fun h => hy (by simpa using (memBall E (-k)).sub_mem h hd_k)
            simp [φ, hy, hyd]⟩⟩
    have hshift : ψ (Algebra.trace F E (x * σ y₀)) * haarInt E φ = haarInt E φ := by
      rw [← haarInt_smul, ← haarInt_translate y₀ hφS]
      congr 1; ext y
      by_cases hy : y ∈ memBall E (-k)
      · have hyy₀ : y + y₀ ∈ memBall E (-k) := (memBall E (-k)).add_mem hy hy₀_ball
        simp only [φ, hy, hyy₀, ↓reduceIte, map_add, mul_add, AddChar.map_add_eq_mul, mul_comm]
      · have hyy₀ : y + y₀ ∉ memBall E (-k) := fun h => hy (by simpa using (memBall E (-k)).sub_mem h hy₀_ball)
        simp [φ, hy, hyy₀]
    have hmul0 : (ψ (Algebra.trace F E (x * σ y₀)) - 1) * haarInt E φ = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr hy₀_ne)

/-- Fourier transform on `E` with respect to `ψ ∘ Tr(x * σ y)`. -/
noncomputable def fourier (F E : Type*) [Field F] [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [Algebra F E] (σ : E ≃ₐ[F] E) (ψ : AddChar F ℂ)
    (φ : E → ℂ) (x : E) : ℂ :=
  haarInt E (fun y => ψ (Algebra.trace F E (x * σ y)) * φ y)

lemma fourier_mem_schwartz (σ : E ≃ₐ[F] E) (hfin : Module.finrank F E = 2) (hσ : σ ≠ AlgEquiv.refl)
    (hσ_inv : ∀ x, σ (σ x) = x)
    (hunram : ∀ x : Fˣ, valInt E (Units.map (algebraMap F E).toMonoidHom x) = valInt F x)
    (ψ : AddChar F ℂ)
    (hψ_triv : ∀ x : F, x ∈ memBall F 0 → ψ x = 1)
    (hψ_nontriv : ∃ x : Fˣ, valInt F x = -1 ∧ ψ (x : F) ≠ 1)
    {φ : E → ℂ} (hφ : φ ∈ SchwartzSpace E) :
    fourier F E σ ψ φ ∈ SchwartzSpace E := by
  classical
  rcases hφ with ⟨⟨M, hM⟩, ⟨N, hN⟩⟩
  refine ⟨⟨N, fun x hx => ?_⟩, ⟨M, fun x d hd => ?_⟩⟩
  · -- If `x ∉ memBall (-N)`, shift `y` by `y₀ ∈ memBall N` with `ψ(Tr(x * σ y₀)) ≠ 1`.
    obtain ⟨y₀, hy₀_ball, hy₀_ne⟩ :=
      exists_psi_trace_ne_one σ hfin hσ hσ_inv hunram ψ hψ_nontriv (-(N : ℤ)) hx
    have hy₀N : y₀ ∈ memBall E (N : ℤ) := by simpa using hy₀_ball
    let g : E → ℂ := fun y => ψ (Algebra.trace F E (x * σ y)) * φ y
    have hgS : g ∈ SchwartzSpace E := by
      let Mx : ℕ := if hx0 : x = 0 then 0 else Int.toNat (-valInt E (Units.mk0 x hx0))
      have hx_ball : x ∈ memBall E (-(Mx : ℤ)) := by
        intro hx0
        have h1 : (Mx : ℤ) = (Int.toNat (-valInt E (Units.mk0 x hx0)) : ℤ) := by simp [Mx, hx0]
        linarith [Int.self_le_toNat (-valInt E (Units.mk0 x hx0))]
      refine ⟨⟨M, fun y hy => by simp [g, hM y hy]⟩,
        ⟨max N Mx, fun y d hd => by
          have hdN : d ∈ memBall E (N : ℤ) := memBall_mono (by exact_mod_cast le_max_left N Mx) hd
          have hdM : d ∈ memBall E (Mx : ℤ) := memBall_mono (by exact_mod_cast le_max_right N Mx) hd
          simp only [g, map_add, mul_add, AddChar.map_add_eq_mul, hN y d hdN]
          have htr : Algebra.trace F E (x * σ d) ∈ memBall F 0 := by
            apply trace_memBall σ hfin hσ hσ_inv hunram
            have hsd := (sigma_memBall σ hfin hσ hσ_inv hunram (Mx : ℤ) d).mpr hdM
            simpa using memBall_mul hx_ball hsd
          rw [hψ_triv _ htr, mul_one]⟩⟩
    have hshift : ψ (Algebra.trace F E (x * σ y₀)) * haarInt E g = haarInt E g := by
      rw [← haarInt_smul, ← haarInt_translate y₀ hgS]
      congr 1; ext y
      simp only [g, map_add, mul_add, AddChar.map_add_eq_mul, hN y y₀ hy₀N]
      ring
    have hmul0 : (ψ (Algebra.trace F E (x * σ y₀)) - 1) * haarInt E g = 0 := by
      linear_combination hshift
    exact (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr hy₀_ne)
  · -- If `d ∈ memBall M`, then on `supp(φ) ⊆ memBall (-M)`, `d * σ y ∈ memBall 0`, so `ψ(Tr(d * σ y)) = 1`.
    unfold fourier
    congr 1; ext y
    by_cases hy : y ∈ memBall E (-(M : ℤ))
    · simp only [add_mul, map_add, AddChar.map_add_eq_mul]
      have htr : Algebra.trace F E (d * σ y) ∈ memBall F 0 := by
        apply trace_memBall σ hfin hσ hσ_inv hunram
        have hsy := (sigma_memBall σ hfin hσ hσ_inv hunram (-(M : ℤ)) y).mpr hy
        simpa using memBall_mul hd hsy
      rw [hψ_triv _ htr, mul_one]
    · simp [hM y hy]

/-- Fourier inversion on `𝒮(E)`: `fourier (fourier φ) x = φ (-x)`. -/
lemma fourier_inversion (σ : E ≃ₐ[F] E) (hfin : Module.finrank F E = 2) (hσ : σ ≠ AlgEquiv.refl)
    (hσ_inv : ∀ x, σ (σ x) = x)
    (hunram : ∀ x : Fˣ, valInt E (Units.map (algebraMap F E).toMonoidHom x) = valInt F x)
    (ψ : AddChar F ℂ)
    (hψ_triv : ∀ x : F, x ∈ memBall F 0 → ψ x = 1)
    (hψ_nontriv : ∃ x : Fˣ, valInt F x = -1 ∧ ψ (x : F) ≠ 1)
    {φ : E → ℂ} (hφ : φ ∈ SchwartzSpace E) (x : E) :
    fourier F E σ ψ (fourier F E σ ψ φ) x = φ (-x) := by
  classical
  rcases hφ with ⟨⟨M₀, hM₀⟩, ⟨N₀, hN₀⟩⟩
  let Mx : ℕ := if hx0 : x = 0 then 0 else Int.toNat (-valInt E (Units.mk0 x hx0))
  let L : ℕ := max (max M₀ N₀) Mx
  have hL_M : ∀ z, z ∉ memBall E (-(L : ℤ)) → φ z = 0 :=
    fun z hz => hM₀ z fun h => hz (memBall_mono (by omega) h)
  have hL_N : ∀ z d, d ∈ memBall E (L : ℤ) → φ (z + d) = φ z :=
    fun z d hd => hN₀ z d (memBall_mono (by omega) hd)
  have hx_ball : x ∈ memBall E (-(L : ℤ)) := by
    intro hx0
    have h1 : (Mx : ℤ) = (Int.toNat (-valInt E (Units.mk0 x hx0)) : ℤ) := by simp [Mx, hx0]
    have h2 := Int.self_le_toNat (-valInt E (Units.mk0 x hx0))
    omega
  -- Express both outer and inner `haarInt` as finite sums over `ballQuotSet E (-L) L`!
  have hF_supp : ∀ y, y ∉ memBall E (-(L : ℤ)) → fourier F E σ ψ φ y = 0 := by
    intro y hy
    obtain ⟨y₀, hy₀_ball, hy₀_ne⟩ :=
      exists_psi_trace_ne_one σ hfin hσ hσ_inv hunram ψ hψ_nontriv (-(L : ℤ)) hy
    have hy₀L : y₀ ∈ memBall E (L : ℤ) := by simpa using hy₀_ball
    let g : E → ℂ := fun z => ψ (Algebra.trace F E (y * σ z)) * φ z
    have hgS : g ∈ SchwartzSpace E := by
      let My : ℕ := if hy0 : y = 0 then 0 else Int.toNat (-valInt E (Units.mk0 y hy0))
      have hy_b : y ∈ memBall E (-(My : ℤ)) := by
        intro hy0
        have h1 : (My : ℤ) = (Int.toNat (-valInt E (Units.mk0 y hy0)) : ℤ) := by simp [My, hy0]
        linarith [Int.self_le_toNat (-valInt E (Units.mk0 y hy0))]
      refine ⟨⟨L, fun z hz => by simp [g, hL_M z hz]⟩,
        ⟨max L My, fun z d hd => by
          have hdL : d ∈ memBall E (L : ℤ) := memBall_mono (by exact_mod_cast le_max_left L My) hd
          have hdM : d ∈ memBall E (My : ℤ) := memBall_mono (by exact_mod_cast le_max_right L My) hd
          simp only [g, map_add, mul_add, AddChar.map_add_eq_mul, hL_N z d hdL]
          have htr : Algebra.trace F E (y * σ d) ∈ memBall F 0 := by
            apply trace_memBall σ hfin hσ hσ_inv hunram
            have hsd := (sigma_memBall σ hfin hσ hσ_inv hunram (My : ℤ) d).mpr hdM
            simpa using memBall_mul hy_b hsd
          rw [hψ_triv _ htr, mul_one]⟩⟩
    have hshift : ψ (Algebra.trace F E (y * σ y₀)) * haarInt E g = haarInt E g := by
      rw [← haarInt_smul, ← haarInt_translate y₀ hgS]
      congr 1; ext z
      simp only [g, map_add, mul_add, AddChar.map_add_eq_mul, hL_N z y₀ hy₀L]; ring
    exact (mul_eq_zero.mp (by linear_combination hshift : (ψ (Algebra.trace F E (y * σ y₀)) - 1) * haarInt E g = 0)).resolve_left
      (sub_ne_zero.mpr hy₀_ne)
  have hF_const : ∀ y d, d ∈ memBall E (L : ℤ) → fourier F E σ ψ φ (y + d) = fourier F E σ ψ φ y := by
    intro y d hd
    unfold fourier; congr 1; ext z
    by_cases hz : z ∈ memBall E (-(L : ℤ))
    · simp only [add_mul, map_add, AddChar.map_add_eq_mul]
      have htr : Algebra.trace F E (d * σ z) ∈ memBall F 0 := by
        apply trace_memBall σ hfin hσ hσ_inv hunram
        have hsz := (sigma_memBall σ hfin hσ hσ_inv hunram (-(L : ℤ)) z).mpr hz
        simpa using memBall_mul hd hsz
      rw [hψ_triv _ htr, mul_one]
    · simp [hL_M z hz]
  -- Now expand outer `haarInt` at `(-L, L)`.
  change haarInt E (fun y => ψ (Algebra.trace F E (x * σ y)) * fourier F E σ ψ φ y) = φ (-x)
  rw [haarInt_eq_sum (by omega : -(L : ℤ) ≤ (L : ℤ))
    (fun y => ψ (Algebra.trace F E (x * σ y)) * fourier F E σ ψ φ y)
    (fun y hy => by simp [hF_supp y hy])
    (fun y d hd => by
      simp only [map_add, mul_add, AddChar.map_add_eq_mul, hF_const y d hd]
      have htr : Algebra.trace F E (x * σ d) ∈ memBall F 0 := by
        apply trace_memBall σ hfin hσ hσ_inv hunram
        have hsd := (sigma_memBall σ hfin hσ hσ_inv hunram (L : ℤ) d).mpr hd
        simpa using memBall_mul hx_ball hsd
      rw [hψ_triv _ htr, mul_one])]
  -- Expand inner `fourier` at `(-L, L)` for each `q ∈ ballQuotSet (-L) L`!
  have hinner : ∀ q ∈ (ballQuotSet_finite E (-(L : ℤ)) (L : ℤ)).toFinset,
      fourier F E σ ψ φ (Quotient.out q) =
        ((Nat.card 𝓀[E] : ℂ) ^ (-(L : ℤ))) *
          ∑ r ∈ (ballQuotSet_finite E (-(L : ℤ)) (L : ℤ)).toFinset,
            ψ (Algebra.trace F E (Quotient.out q * σ (Quotient.out r))) * φ (Quotient.out r) := by
    intro q hq
    rcases (Set.Finite.mem_toFinset _).mp hq with ⟨y, hy, hyq⟩
    have hq_mem : Quotient.out q ∈ memBall E (-(L : ℤ)) := by
      simpa using (memBall E (-(L : ℤ))).add_mem (memBall_mono (by omega) (out_sub_mem hyq)) hy
    exact haarInt_eq_sum (by omega : -(L : ℤ) ≤ (L : ℤ)) _
      (fun z hz => by simp [hL_M z hz])
      (fun z d hd => by
        simp only [map_add, mul_add, AddChar.map_add_eq_mul, hL_N z d hd]
        have htr : Algebra.trace F E (Quotient.out q * σ d) ∈ memBall F 0 := by
          apply trace_memBall σ hfin hσ hσ_inv hunram
          have hsd := (sigma_memBall σ hfin hσ hσ_inv hunram (L : ℤ) d).mpr hd
          simpa using memBall_mul hq_mem hsd
        rw [hψ_triv _ htr, mul_one])
  rw [Finset.sum_congr rfl (fun q hq => by rw [hinner q hq, Finset.mul_sum])]
  -- Pull out `(Nat.card 𝓀[E] : ℂ) ^ (-(L : ℤ))` and swap the two finite sums!
  simp_rw [← mul_assoc, Finset.mul_sum]
  rw [Finset.sum_comm]
  -- Evaluate the inner sum over `q` using `haarInt_char_orthog`!
  have htrace_sym : ∀ u v : E, Algebra.trace F E (u * σ v) = Algebra.trace F E (v * σ u) := by
    intro u v
    apply (algebraMap F E).injective
    rw [algebraMap_trace_eq σ hfin hσ hσ_inv, algebraMap_trace_eq σ hfin hσ hσ_inv]
    simp only [map_mul, hσ_inv]
    ring
  have hq_sum : ∀ r ∈ (ballQuotSet_finite E (-(L : ℤ)) (L : ℤ)).toFinset,
      ∑ q ∈ (ballQuotSet_finite E (-(L : ℤ)) (L : ℤ)).toFinset,
        ((Nat.card 𝓀[E] : ℂ) ^ (-(L : ℤ))) * (((Nat.card 𝓀[E] : ℂ) ^ (-(L : ℤ))) *
          ψ (Algebra.trace F E (x * σ (Quotient.out q))) *
          (ψ (Algebra.trace F E (Quotient.out q * σ (Quotient.out r))) * φ (Quotient.out r))) =
      if Quotient.out r + x ∈ memBall E (L : ℤ) then φ (Quotient.out r) else 0 := by
    intro r hr
    rcases (Set.Finite.mem_toFinset _).mp hr with ⟨z, hz, hzr⟩
    have hr_mem : Quotient.out r ∈ memBall E (-(L : ℤ)) := by
      simpa using (memBall E (-(L : ℤ))).add_mem (memBall_mono (by omega) (out_sub_mem hzr)) hz
    have hrx_mem : x + Quotient.out r ∈ memBall E (-(L : ℤ)) := (memBall E (-(L : ℤ))).add_mem hx_ball hr_mem
    have hrewrite : ∀ q ∈ (ballQuotSet_finite E (-(L : ℤ)) (L : ℤ)).toFinset,
        ((Nat.card 𝓀[E] : ℂ) ^ (-(L : ℤ))) * (((Nat.card 𝓀[E] : ℂ) ^ (-(L : ℤ))) *
          ψ (Algebra.trace F E (x * σ (Quotient.out q))) *
          (ψ (Algebra.trace F E (Quotient.out q * σ (Quotient.out r))) * φ (Quotient.out r))) =
        (((Nat.card 𝓀[E] : ℂ) ^ (-(L : ℤ))) * φ (Quotient.out r)) *
          (((Nat.card 𝓀[E] : ℂ) ^ (-(L : ℤ))) *
            ψ (Algebra.trace F E ((x + Quotient.out r) * σ (Quotient.out q)))) := by
      intro q _
      rw [add_mul, map_add, AddChar.map_add_eq_mul, htrace_sym (Quotient.out q) (Quotient.out r)]
      ring
    rw [Finset.sum_congr rfl hrewrite, ← Finset.mul_sum, ← Finset.mul_sum]
    have horth := haarInt_char_orthog σ hfin hσ hσ_inv hunram ψ hψ_triv hψ_nontriv (L : ℤ) (x + Quotient.out r)
    have hhaar_eq := haarInt_eq_sum (by omega : -(L : ℤ) ≤ (L : ℤ))
      (fun y => if y ∈ memBall E (-(L : ℤ)) then ψ (Algebra.trace F E ((x + Quotient.out r) * σ y)) else 0)
      (fun y hy => by simp [hy])
      (fun y d hd => by
        have hdL : d ∈ memBall E (-(L : ℤ)) := memBall_mono (by omega) hd
        by_cases hy : y ∈ memBall E (-(L : ℤ))
        · have hyd : y + d ∈ memBall E (-(L : ℤ)) := (memBall E (-(L : ℤ))).add_mem hy hdL
          simp only [hy, hyd, ↓reduceIte, map_add, mul_add, AddChar.map_add_eq_mul]
          have htr : Algebra.trace F E ((x + Quotient.out r) * σ d) ∈ memBall F 0 := by
            apply trace_memBall σ hfin hσ hσ_inv hunram
            have hsd := (sigma_memBall σ hfin hσ hσ_inv hunram (L : ℤ) d).mpr hd
            simpa using memBall_mul hrx_mem hsd
          rw [hψ_triv _ htr, mul_one]
        · have hyd : y + d ∉ memBall E (-(L : ℤ)) := fun h => hy (by simpa using (memBall E (-(L : ℤ))).sub_mem h hdL)
          simp [hy, hyd])
    have hsum_eq : ∑ q ∈ (ballQuotSet_finite E (-(L : ℤ)) (L : ℤ)).toFinset,
          (if Quotient.out q ∈ memBall E (-(L : ℤ)) then ψ (Algebra.trace F E ((x + Quotient.out r) * σ (Quotient.out q))) else 0) =
        ∑ q ∈ (ballQuotSet_finite E (-(L : ℤ)) (L : ℤ)).toFinset,
          ψ (Algebra.trace F E ((x + Quotient.out r) * σ (Quotient.out q))) := by
      refine Finset.sum_congr rfl fun q hq => ?_
      rcases (Set.Finite.mem_toFinset _).mp hq with ⟨y, hy, hyq⟩
      have hqm : Quotient.out q ∈ memBall E (-(L : ℤ)) := by
        simpa using (memBall E (-(L : ℤ))).add_mem (memBall_mono (by omega) (out_sub_mem hyq)) hy
      simp [hqm]
    rw [hsum_eq] at hhaar_eq
    rw [← hhaar_eq, horth, add_comm (Quotient.out r) x]
    have hq0 : (Nat.card 𝓀[E] : ℂ) ≠ 0 := by
      exact_mod_cast ne_of_gt (lt_trans zero_lt_one (card_residueField_pos E))
    by_cases hmem : x + Quotient.out r ∈ memBall E (L : ℤ)
    · simp only [hmem, ↓reduceIte]
      rw [mul_comm (((Nat.card 𝓀[E] : ℂ) ^ (-(L : ℤ)))) (φ (Quotient.out r)), mul_assoc,
        ← zpow_add₀ hq0, neg_add_cancel, zpow_zero, mul_one]
    · simp [hmem]
  -- Now only the unique coset `r₀ = QuotientAddGroup.mk (-x)` survives!
  have hsum_outer : ∑ r ∈ (ballQuotSet_finite E (-(L : ℤ)) (L : ℤ)).toFinset,
      ∑ q ∈ (ballQuotSet_finite E (-(L : ℤ)) (L : ℤ)).toFinset,
        ((Nat.card 𝓀[E] : ℂ) ^ (-(L : ℤ))) * (((Nat.card 𝓀[E] : ℂ) ^ (-(L : ℤ))) *
          ψ (Algebra.trace F E (x * σ (Quotient.out q))) *
          (ψ (Algebra.trace F E (Quotient.out q * σ (Quotient.out r))) * φ (Quotient.out r))) =
      φ (-x) := by
    rw [Finset.sum_congr rfl hq_sum]
    let r₀ : E ⧸ memBall E (L : ℤ) := QuotientAddGroup.mk (-x)
    have hr₀_mem : r₀ ∈ (ballQuotSet_finite E (-(L : ℤ)) (L : ℤ)).toFinset :=
      (Set.Finite.mem_toFinset _).mpr ⟨-x, (memBall E (-(L : ℤ))).neg_mem hx_ball, rfl⟩
    rw [Finset.sum_eq_single r₀]
    · have hdiff : Quotient.out r₀ + x ∈ memBall E (L : ℤ) := by
        have h1 := out_sub_mem (rfl : QuotientAddGroup.mk (s := memBall E (L : ℤ)) (-x) = r₀)
        rwa [sub_neg_eq_add] at h1
      simp only [hdiff, ↓reduceIte]
      rw [show Quotient.out r₀ = -x + (Quotient.out r₀ + x) by ring]
      exact hL_N (-x) (Quotient.out r₀ + x) hdiff
    · intro r _ hne
      have hnot : Quotient.out r + x ∉ memBall E (L : ℤ) := by
        intro hmem
        apply hne
        have h1 : QuotientAddGroup.mk (s := memBall E (L : ℤ)) (Quotient.out r) = r₀ := by
          change QuotientAddGroup.mk (Quotient.out r) = QuotientAddGroup.mk (-x)
          rw [QuotientAddGroup.eq]
          have h2 : -Quotient.out r + -x = -(Quotient.out r + x) := by ring
          rw [h2]; exact (memBall E (L : ℤ)).neg_mem hmem
        rwa [QuotientAddGroup.out_eq'] at h1
      simp [hnot]
    · intro hnot; exact (hnot hr₀_mem).elim
  rw [← hsum_outer]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun q _ => ?_
  ring

/-- Shell vanishing for the quadratic Gauss integral on `E / F` unramified:
for `u' ∈ Fˣ` with `v_F(u') ∈ {0, -1}` and `j ≥ 1`, the integral of `ψ(u' * N(z))` over the shell
`ϖ^{-j} 𝒪[E] \ ϖ^{-j+1} 𝒪[E]` vanishes. -/
lemma haarInt_shell_vanish (σ : E ≃ₐ[F] E) (hfin : Module.finrank F E = 2) (hσ : σ ≠ AlgEquiv.refl)
    (hσ_inv : ∀ x, σ (σ x) = x)
    (hunram : ∀ x : Fˣ, valInt E (Units.map (algebraMap F E).toMonoidHom x) = valInt F x)
    (ψ : AddChar F ℂ)
    (hψ_triv : ∀ x : F, x ∈ memBall F 0 → ψ x = 1)
    (hψ_nontriv : ∃ x : Fˣ, valInt F x = -1 ∧ ψ (x : F) ≠ 1)
    (u' : Fˣ) (hu' : valInt F u' = 0 ∨ valInt F u' = -1) (j : ℤ) (hj : 1 ≤ j) :
    open Classical in
    haarInt E (fun z => if z ∈ memBall E (-j) ∧ z ∉ memBall E (-j + 1) then
      ψ ((u' : F) * Algebra.norm F z) else 0) = 0 := by
  classical
  let s : ℤ := j - 1 - valInt F u'
  have hs_ge : 0 ≤ s := by omega
  have h2s : 0 ≤ valInt F u' + 2 * s := by omega
  let φ : E → ℂ := fun z =>
    if z ∈ memBall E (-j) ∧ z ∉ memBall E (-j + 1) then ψ ((u' : F) * Algebra.norm F z) else 0
  have hnorm_shift : ∀ z w : E,
      Algebra.norm F (z + w) = Algebra.norm F z + Algebra.trace F E (z * σ w) + Algebra.norm F w := by
    intro z w
    apply (algebraMap F E).injective
    simp only [map_add, algebraMap_norm_eq σ hfin hσ hσ_inv, algebraMap_trace_eq σ hfin hσ hσ_inv,
      map_mul, hσ_inv]
    ring
  have hshell_shift : ∀ z w : E, w ∈ memBall E s →
      ((z + w ∈ memBall E (-j) ∧ z + w ∉ memBall E (-j + 1)) ↔
       (z ∈ memBall E (-j) ∧ z ∉ memBall E (-j + 1))) := by
    intro z w hw
    have hw1 : w ∈ memBall E (-j + 1) := memBall_mono (by omega) hw
    have hw0 : w ∈ memBall E (-j) := memBall_mono (by omega) hw
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by simpa using (memBall E (-j)).sub_mem h1 hw0,
        fun hz => h2 ((memBall E (-j + 1)).add_mem hz hw1)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨(memBall E (-j)).add_mem h1 hw0,
        fun hzw => h2 (by simpa using (memBall E (-j + 1)).sub_mem hzw hw1)⟩
  have hφ_const : ∀ z d : E, d ∈ memBall E (s + 1) → φ (z + d) = φ z := by
    intro z d hd
    have hds : d ∈ memBall E s := memBall_mono (by omega) hd
    by_cases hz : z ∈ memBall E (-j) ∧ z ∉ memBall E (-j + 1)
    · have hzd : z + d ∈ memBall E (-j) ∧ z + d ∉ memBall E (-j + 1) := (hshell_shift z d hds).mpr hz
      simp only [φ, hz, hzd, ↓reduceIte, hnorm_shift, mul_add, AddChar.map_add_eq_mul]
      have htr : (u' : F) * Algebra.trace F E (z * σ d) ∈ memBall F 0 := by
        have hsd := (sigma_memBall σ hfin hσ hσ_inv hunram (s + 1) d).mpr hd
        have hzd' := trace_memBall σ hfin hσ hσ_inv hunram (memBall_mul hz.1 hsd)
        have hu'b : (u' : F) ∈ memBall F (valInt F u') := fun h0 => by
          have hmk : Units.mk0 (u' : F) h0 = u' := by ext; rfl
          rw [hmk]
        exact memBall_mono (by omega) (memBall_mul hu'b hzd')
      have hnm : (u' : F) * Algebra.norm F d ∈ memBall F 0 := by
        have hnd := norm_memBall σ hfin hσ hσ_inv hunram hd
        have hu'b : (u' : F) ∈ memBall F (valInt F u') := fun h0 => by
          have hmk : Units.mk0 (u' : F) h0 = u' := by ext; rfl
          rw [hmk]
        exact memBall_mono (by omega) (memBall_mul hu'b hnd)
      rw [hψ_triv _ htr, hψ_triv _ hnm, mul_one, mul_one]
    · have hzd : ¬ (z + d ∈ memBall E (-j) ∧ z + d ∉ memBall E (-j + 1)) :=
        fun h => hz ((hshell_shift z d hds).mp h)
      simp [φ, hz, hzd]
  have hφS : φ ∈ SchwartzSpace E := by
    refine ⟨⟨Int.toNat j, fun z hz => by
        have h1 : z ∉ memBall E (-j) := fun h => hz (memBall_mono (by linarith [Int.self_le_toNat j]) h)
        simp [φ, h1]⟩,
      ⟨Int.toNat (s + 1), fun z d hd => hφ_const z d (memBall_mono (Int.self_le_toNat (s + 1)) hd)⟩⟩
  -- Compute the double sum over `q ∈ ballQuotSet (-j) (s + 1)` and `r ∈ ballQuotSet s (s + 1)`.
  have hq0 : (Nat.card 𝓀[E] : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt (lt_trans zero_lt_one (card_residueField_pos E))
  have hdouble_lhs :
      ∑ r ∈ (ballQuotSet_finite E s (s + 1)).toFinset,
        ∑ q ∈ (ballQuotSet_finite E (-j) (s + 1)).toFinset, φ (Quotient.out q + Quotient.out r) =
      (Nat.card 𝓀[E] : ℂ) * ∑ q ∈ (ballQuotSet_finite E (-j) (s + 1)).toFinset, φ (Quotient.out q) := by
    have hterm : ∀ r ∈ (ballQuotSet_finite E s (s + 1)).toFinset,
        ∑ q ∈ (ballQuotSet_finite E (-j) (s + 1)).toFinset, φ (Quotient.out q + Quotient.out r) =
        ∑ q ∈ (ballQuotSet_finite E (-j) (s + 1)).toFinset, φ (Quotient.out q) := by
      intro r hr
      rcases (Set.Finite.mem_toFinset _).mp hr with ⟨w, hw, hwr⟩
      have hr_mem : Quotient.out r ∈ memBall E s := by
        simpa using (memBall E s).add_mem (memBall_mono (by omega) (out_sub_mem hwr)) hw
      have htr := haarInt_translate (Quotient.out r) hφS
      rw [haarInt_eq_sum (by omega : -j ≤ s + 1) (fun z => φ (z + Quotient.out r))
          (fun z hz => by
            have h1 : z + Quotient.out r ∉ memBall E (-j) := fun h => hz (by
              simpa using (memBall E (-j)).sub_mem h (memBall_mono (by omega) hr_mem))
            simp [φ, h1])
          (fun z d hd => by rw [show z + d + Quotient.out r = (z + Quotient.out r) + d by ring]; exact hφ_const _ _ hd),
        haarInt_eq_sum (by omega : -j ≤ s + 1) φ (fun z hz => by simp [φ, hz]) hφ_const] at htr
      exact mul_left_cancel₀ (zpow_ne_zero _ hq0) htr
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, card_ballQuotSet_step]
  have hdouble_rhs :
      ∑ r ∈ (ballQuotSet_finite E s (s + 1)).toFinset,
        ∑ q ∈ (ballQuotSet_finite E (-j) (s + 1)).toFinset, φ (Quotient.out q + Quotient.out r) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun q _ => ?_
    by_cases hqz : Quotient.out q ∈ memBall E (-j) ∧ Quotient.out q ∉ memBall E (-j + 1)
    · have hinner : ∀ r ∈ (ballQuotSet_finite E s (s + 1)).toFinset,
          φ (Quotient.out q + Quotient.out r) =
            ψ ((u' : F) * Algebra.norm F (Quotient.out q)) *
              ψ (Algebra.trace F E ((algebraMap F E (u' : F) * Quotient.out q) * σ (Quotient.out r))) := by
        intro r hr
        rcases (Set.Finite.mem_toFinset _).mp hr with ⟨w, hw, hwr⟩
        have hr_mem : Quotient.out r ∈ memBall E s := by
          simpa using (memBall E s).add_mem (memBall_mono (by omega) (out_sub_mem hwr)) hw
        have hsh := (hshell_shift (Quotient.out q) (Quotient.out r) hr_mem).mpr hqz
        simp only [φ, hsh.1, hsh.2, not_false_eq_true, and_self, ↓reduceIte, hnorm_shift, mul_add,
          AddChar.map_add_eq_mul]
        have hnm : (u' : F) * Algebra.norm F (Quotient.out r) ∈ memBall F 0 := by
          have hnr := norm_memBall σ hfin hσ hσ_inv hunram hr_mem
          have hu'b : (u' : F) ∈ memBall F (valInt F u') := fun h0 => by
            have hmk : Units.mk0 (u' : F) h0 = u' := by ext; rfl
            rw [hmk]
          exact memBall_mono (by omega) (memBall_mul hu'b hnr)
        rw [hψ_triv _ hnm, mul_one]
        congr 2
        rw [← Algebra.smul_def, smul_mul_assoc, map_smul, smul_eq_mul]
      rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
      -- The inner sum over `r ∈ ballQuotSet s (s + 1)` is `0` by `haarInt_char_orthog` at `k = -s`!
      have hnot_ball : algebraMap F E (u' : F) * Quotient.out q ∉ memBall E (-s) := by
        intro hmem
        have hq0' : Quotient.out q ≠ 0 := fun h => hqz.2 (by simp [h])
        have hmul0 : algebraMap F E (u' : F) * Quotient.out q ≠ 0 :=
          mul_ne_zero ((map_ne_zero_iff _ (algebraMap F E).injective).mpr u'.ne_zero) hq0'
        have h1 := hmem hmul0
        have hmk : Units.mk0 (algebraMap F E (u' : F) * Quotient.out q) hmul0 =
            Units.map (algebraMap F E).toMonoidHom u' * Units.mk0 (Quotient.out q) hq0' := by ext; rfl
        rw [hmk, valInt_mul, hunram u'] at h1
        apply hqz.2
        intro hq0''
        have hmk' : Units.mk0 (Quotient.out q) hq0'' = Units.mk0 (Quotient.out q) hq0' := by ext; rfl
        rw [hmk']; omega
      have horth := haarInt_char_orthog σ hfin hσ hσ_inv hunram ψ hψ_triv hψ_nontriv (-s)
        (algebraMap F E (u' : F) * Quotient.out q)
      simp only [neg_neg, hnot_ball, ↓reduceIte] at horth
      have hhaar := haarInt_eq_sum (by omega : s ≤ s + 1)
        (fun w => if w ∈ memBall E s then
          ψ (Algebra.trace F E ((algebraMap F E (u' : F) * Quotient.out q) * σ w)) else 0)
        (fun w hw => by simp [hw])
        (fun w d hd => by
          have hds : d ∈ memBall E s := memBall_mono (by omega) hd
          by_cases hw : w ∈ memBall E s
          · have hwd : w + d ∈ memBall E s := (memBall E s).add_mem hw hds
            simp only [hw, hwd, ↓reduceIte, map_add, mul_add, AddChar.map_add_eq_mul]
            have htr : Algebra.trace F E ((algebraMap F E (u' : F) * Quotient.out q) * σ d) ∈ memBall F 0 := by
              apply trace_memBall σ hfin hσ hσ_inv hunram
              have hu'E : algebraMap F E (u' : F) ∈ memBall E (valInt F u') := fun h0 => by
                have hmk : Units.mk0 (algebraMap F E (u' : F)) h0 =
                    Units.map (algebraMap F E).toMonoidHom u' := by ext; rfl
                rw [hmk, hunram u']
              have hsd := (sigma_memBall σ hfin hσ hσ_inv hunram (s + 1) d).mpr hd
              exact memBall_mono (by omega) (memBall_mul (memBall_mul hu'E hqz.1) hsd)
            rw [hψ_triv _ htr, mul_one]
          · have hwd : w + d ∉ memBall E s := fun h => hw (by simpa using (memBall E s).sub_mem h hds)
            simp [hw, hwd])
      have hsum_eq : ∑ r ∈ (ballQuotSet_finite E s (s + 1)).toFinset,
            (if Quotient.out r ∈ memBall E s then
              ψ (Algebra.trace F E ((algebraMap F E (u' : F) * Quotient.out q) * σ (Quotient.out r))) else 0) =
          ∑ r ∈ (ballQuotSet_finite E s (s + 1)).toFinset,
            ψ (Algebra.trace F E ((algebraMap F E (u' : F) * Quotient.out q) * σ (Quotient.out r))) := by
        refine Finset.sum_congr rfl fun r hr => ?_
        rcases (Set.Finite.mem_toFinset _).mp hr with ⟨w, hw, hwr⟩
        have hrm : Quotient.out r ∈ memBall E s := by
          simpa using (memBall E s).add_mem (memBall_mono (by omega) (out_sub_mem hwr)) hw
        simp [hrm]
      rw [hsum_eq, horth] at hhaar
      have hsum0 : ∑ r ∈ (ballQuotSet_finite E s (s + 1)).toFinset,
          ψ (Algebra.trace F E ((algebraMap F E (u' : F) * Quotient.out q) * σ (Quotient.out r))) = 0 :=
        (mul_eq_zero.mp hhaar.symm).resolve_left (zpow_ne_zero _ hq0)
      rw [hsum0, mul_zero]
    · refine Finset.sum_eq_zero fun r hr => ?_
      rcases (Set.Finite.mem_toFinset _).mp hr with ⟨w, hw, hwr⟩
      have hr_mem : Quotient.out r ∈ memBall E s := by
        simpa using (memBall E s).add_mem (memBall_mono (by omega) (out_sub_mem hwr)) hw
      have hsh : ¬ (Quotient.out q + Quotient.out r ∈ memBall E (-j) ∧
          Quotient.out q + Quotient.out r ∉ memBall E (-j + 1)) :=
        fun h => hqz ((hshell_shift _ _ hr_mem).mp h)
      simp [φ, hsh]
  have hsum0 : ∑ q ∈ (ballQuotSet_finite E (-j) (s + 1)).toFinset, φ (Quotient.out q) = 0 :=
    (mul_eq_zero.mp (hdouble_lhs.symm.trans hdouble_rhs)).resolve_left hq0
  rw [haarInt_eq_sum (by omega : -j ≤ s + 1) φ (fun z hz => by simp [φ, hz]) hφ_const, hsum0, mul_zero]

/-- Quadratic Gauss sum on `E / F` unramified: for `u ∈ Fˣ`, `v ∈ E`, and `M : ℤ` sufficiently large,
`∫_{memBall (-M)} ψ(u * N(y) + Tr(v * σ y)) dy = ω(u) * |u|_F⁻¹ * ψ(-u⁻¹ * N(v))`. -/
lemma quad_gauss_sum (σ : E ≃ₐ[F] E) (hfin : Module.finrank F E = 2) (hσ : σ ≠ AlgEquiv.refl)
    (hσ_inv : ∀ x, σ (σ x) = x)
    (hunram : ∀ x : Fˣ, valInt E (Units.map (algebraMap F E).toMonoidHom x) = valInt F x)
    (ψ : AddChar F ℂ)
    (hψ_triv : ∀ x : F, x ∈ memBall F 0 → ψ x = 1)
    (hψ_nontriv : ∃ x : Fˣ, valInt F x = -1 ∧ ψ (x : F) ≠ 1)
    (u : Fˣ) (v : E) (M : ℤ)
    (hM_u : (valInt F u + 1) / 2 ≤ M)
    (hM_v : (algebraMap F E (u⁻¹ : F)) * v ∈ memBall E (-M)) :
    open Classical in
    haarInt E (fun y => if y ∈ memBall E (-M) then
      ψ ((u : F) * Algebra.norm F y + Algebra.trace F E (v * σ y)) else 0) =
      (unramifiedQuadChar F u : ℂ) * ((absVal F (u : F) : ℂ)⁻¹) *
        ψ (-(u⁻¹ : F) * Algebra.norm F v) := by
  classical
  -- Step 1: Complete the square `u * N(y) + Tr(v * σ y) = u * N(y + u⁻¹ * v) - u⁻¹ * N(v)`.
  let w₀ : E := algebraMap F E (u⁻¹ : F) * v
  have hsq : ∀ y : E,
      (u : F) * Algebra.norm F y + Algebra.trace F E (v * σ y) =
        (u : F) * Algebra.norm F (y + w₀) + (-(u⁻¹ : F) * Algebra.norm F v) := by
    intro y
    apply (algebraMap F E).injective
    simp only [map_add, map_mul, map_neg, algebraMap_norm_eq σ hfin hσ hσ_inv,
      algebraMap_trace_eq σ hfin hσ hσ_inv, w₀, σ.commutes, hσ_inv]
    have huE : algebraMap F E (u : F) * algebraMap F E (u⁻¹ : F) = 1 := by
      rw [← map_mul]; simp
    linear_combination -((y * σ v + v * σ y) * huE) - (v * σ v * algebraMap F E (u⁻¹ : F)) * huE
  -- Step 2: Translate `y ↦ y + w₀` (preserves `memBall E (-M)` since `w₀ ∈ memBall E (-M)`).
  have hbase_S : (fun y => if y ∈ memBall E (-M) then ψ ((u : F) * Algebra.norm F y) else 0) ∈
      SchwartzSpace E := by
    let s : ℕ := Int.toNat (max (-M) (M - valInt F u + 1))
    have hsM : -M ≤ (s : ℤ) := le_trans (le_max_left _ _) (Int.self_le_toNat _)
    have hs_val : M - valInt F u + 1 ≤ (s : ℤ) := le_trans (le_max_right _ _) (Int.self_le_toNat _)
    refine ⟨⟨Int.toNat M, fun y hy => by
        have h1 : y ∉ memBall E (-M) := fun h => hy (memBall_mono (by linarith [Int.self_le_toNat M]) h)
        simp [h1]⟩,
      ⟨s, fun y d hd => by
        have hdM : d ∈ memBall E (-M) := memBall_mono hsM hd
        by_cases hy : y ∈ memBall E (-M)
        · have hyd : y + d ∈ memBall E (-M) := (memBall E (-M)).add_mem hy hdM
          simp only [hy, hyd, ↓reduceIte]
          have hnorm_add : Algebra.norm F (y + d) =
              Algebra.norm F y + Algebra.trace F E (y * σ d) + Algebra.norm F d := by
            apply (algebraMap F E).injective
            simp only [map_add, algebraMap_norm_eq σ hfin hσ hσ_inv,
              algebraMap_trace_eq σ hfin hσ hσ_inv, map_mul, hσ_inv]; ring
          rw [hnorm_add, mul_add, mul_add, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
          have hu_b : (u : F) ∈ memBall F (valInt F u) := fun h0 => by
            have hmk : Units.mk0 (u : F) h0 = u := by ext; rfl
            rw [hmk]
          have htr : (u : F) * Algebra.trace F E (y * σ d) ∈ memBall F 0 := by
            have hsd := (sigma_memBall σ hfin hσ hσ_inv hunram (s : ℤ) d).mpr hd
            exact memBall_mono (by omega) (memBall_mul hu_b (trace_memBall σ hfin hσ hσ_inv hunram (memBall_mul hy hsd)))
          have hnm : (u : F) * Algebra.norm F d ∈ memBall F 0 := by
            exact memBall_mono (by omega) (memBall_mul hu_b (norm_memBall σ hfin hσ hσ_inv hunram hd))
          rw [hψ_triv _ htr, hψ_triv _ hnm, mul_one, mul_one]
        · have hyd : y + d ∉ memBall E (-M) := fun h => hy (by simpa using (memBall E (-M)).sub_mem h hdM)
          simp [hy, hyd]⟩⟩
  have hstep1 :
      haarInt E (fun y => if y ∈ memBall E (-M) then
        ψ ((u : F) * Algebra.norm F y + Algebra.trace F E (v * σ y)) else 0) =
      ψ (-(u⁻¹ : F) * Algebra.norm F v) *
        haarInt E (fun y => if y ∈ memBall E (-M) then ψ ((u : F) * Algebra.norm F y) else 0) := by
    rw [← haarInt_translate w₀ hbase_S, ← haarInt_smul]
    congr 1; ext y
    by_cases hy : y ∈ memBall E (-M)
    · have hyw : y + w₀ ∈ memBall E (-M) := (memBall E (-M)).add_mem hy hM_v
      simp only [hy, hyw, ↓reduceIte, hsq, AddChar.map_add_eq_mul]
      ring
    · have hyw : y + w₀ ∉ memBall E (-M) := fun h => hy (by
        have := (memBall E (-M)).sub_mem h hM_v
        rwa [add_sub_cancel_right] at this)
      simp [hy, hyw]
  rw [hstep1, mul_comm (ψ (-(u⁻¹ : F) * Algebra.norm F v))]
  congr 1
  -- Step 3: Scale `y = ϖ_F ^ (-k) * z` where `k = (valInt F u + 1) / 2`, so `u' = u * ϖ_F ^ (-2 * k)` has `v_F(u') ∈ {0, -1}`!
  obtain ⟨ϖ, hϖ⟩ := exists_uniformizer F
  set k : ℤ := (valInt F u + 1) / 2
  let u' : Fˣ := u * ϖ ^ (-2 * k)
  have hu'_val : valInt F u' = valInt F u - 2 * k := by
    rw [valInt_mul, valInt_zpow, hϖ]; ring
  have hu'_cases : valInt F u' = 0 ∨ valInt F u' = -1 := by omega
  let a : Eˣ := (Units.map (algebraMap F E).toMonoidHom ϖ) ^ (-k)
  have ha_val : valInt E a = -k := by rw [valInt_zpow, hunram ϖ, hϖ]; ring
  have hmul_eq : ∀ z : E,
      (z * (a : E) ∈ memBall E (-M) ↔ z ∈ memBall E (-(M - k))) ∧
      (u : F) * Algebra.norm F (z * (a : E)) = (u' : F) * Algebra.norm F z := by
    intro z
    constructor
    · constructor
      · intro hza hz0
        have hza0 : z * (a : E) ≠ 0 := mul_ne_zero hz0 a.ne_zero
        have hmk : Units.mk0 (z * (a : E)) hza0 = Units.mk0 z hz0 * a := by ext; rfl
        have h1 := hza hza0
        rw [hmk, valInt_mul, ha_val] at h1; omega
      · intro hz hza0
        have hz0 : z ≠ 0 := left_ne_zero_of_mul hza0
        have hmk : Units.mk0 (z * (a : E)) hza0 = Units.mk0 z hz0 * a := by ext; rfl
        rw [hmk, valInt_mul, ha_val]
        have := hz hz0; omega
    · rw [map_mul]
      have hna : Algebra.norm F (a : E) = (ϖ : F) ^ (-2 * k) := by
        apply (algebraMap F E).injective
        rw [algebraMap_norm_eq σ hfin hσ hσ_inv]
        have haE : (a : E) = algebraMap F E ((ϖ : F) ^ (-k)) := by
          simp [a, map_zpow]
        rw [haE, σ.commutes, ← map_mul, ← zpow_add₀ ϖ.ne_zero]
        congr 1; ring_nf
      rw [hna]; simp [u']; ring
  have hscale := haarInt_mul_right a hbase_S
  have hcardE := card_residueField_ext σ hfin hσ hσ_inv hunram
  have hqF0 : (Nat.card 𝓀[F] : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt (lt_trans zero_lt_one (card_residueField_pos F))
  have habs_a : (absVal E (a : E) : ℂ) = (Nat.card 𝓀[F] : ℂ) ^ (2 * k) := by
    rw [absVal_of_ne_zero a.ne_zero]
    have hmk : Units.mk0 (a : E) a.ne_zero = a := by ext; rfl
    rw [hmk, ha_val, neg_neg, hcardE]
    push_cast
    rw [← zpow_natCast, ← zpow_mul]
    rfl
  have hscale' : haarInt E (fun y => if y ∈ memBall E (-M) then ψ ((u : F) * Algebra.norm F y) else 0) =
      (Nat.card 𝓀[F] : ℂ) ^ (2 * k) *
        haarInt E (fun z => if z ∈ memBall E (-(M - k)) then ψ ((u' : F) * Algebra.norm F z) else 0) := by
    have h1 : haarInt E (fun z => if z ∈ memBall E (-(M - k)) then ψ ((u' : F) * Algebra.norm F z) else 0) =
        ((absVal E (a : E) : ℂ)⁻¹) *
          haarInt E (fun y => if y ∈ memBall E (-M) then ψ ((u : F) * Algebra.norm F y) else 0) := by
      rw [← hscale]; congr 1; ext z
      rw [(hmul_eq z).1, (hmul_eq z).2]
    rw [h1, habs_a, ← mul_assoc, mul_inv_cancel₀ (zpow_ne_zero _ hqF0), one_mul]
  rw [hscale']
  -- Step 4: By induction on `m = (M - k).toNat`, reduce `memBall E (-(M - k))` to `memBall E 0` using `haarInt_shell_vanish`!
  have hreduce : ∀ m : ℕ,
      haarInt E (fun z => if z ∈ memBall E (-(m : ℤ)) then ψ ((u' : F) * Algebra.norm F z) else 0) =
      haarInt E (fun z => if z ∈ memBall E 0 then ψ ((u' : F) * Algebra.norm F z) else 0) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hsplit : (fun z => if z ∈ memBall E (-((m + 1 : ℕ) : ℤ)) then ψ ((u' : F) * Algebra.norm F z) else 0) =
          (fun z => if z ∈ memBall E (-(m : ℤ)) then ψ ((u' : F) * Algebra.norm F z) else 0) +
          (fun z => if z ∈ memBall E (-((m + 1 : ℕ) : ℤ)) ∧ z ∉ memBall E (-((m + 1 : ℕ) : ℤ) + 1) then
            ψ ((u' : F) * Algebra.norm F z) else 0) := by
        ext z
        simp only [Pi.add_apply, show -((m + 1 : ℕ) : ℤ) + 1 = -(m : ℤ) by push_cast; ring]
        by_cases h1 : z ∈ memBall E (-(m : ℤ))
        · have h2 : z ∈ memBall E (-((m + 1 : ℕ) : ℤ)) := memBall_mono (by omega) h1
          simp only [h1, h2, not_true_eq_false, and_false, ↓reduceIte, add_zero]
        · by_cases h2 : z ∈ memBall E (-((m + 1 : ℕ) : ℤ))
          · simp only [h1, h2, not_false_eq_true, and_self, ↓reduceIte, zero_add]
          · simp only [h1, h2, false_and, ↓reduceIte, add_zero]
      have hS1 : (fun z => if z ∈ memBall E (-(m : ℤ)) then ψ ((u' : F) * Algebra.norm F z) else 0) ∈ SchwartzSpace E := by
        let s : ℕ := m + 2
        refine ⟨⟨m, fun z hz => by simp [hz]⟩, ⟨s, fun z d hd => by
          have hdm : d ∈ memBall E (-(m : ℤ)) := memBall_mono (by omega) hd
          by_cases hz : z ∈ memBall E (-(m : ℤ))
          · have hzd : z + d ∈ memBall E (-(m : ℤ)) := (memBall E _).add_mem hz hdm
            simp only [hz, hzd, ↓reduceIte]
            have hnorm_add : Algebra.norm F (z + d) =
                Algebra.norm F z + Algebra.trace F E (z * σ d) + Algebra.norm F d := by
              apply (algebraMap F E).injective
              simp only [map_add, algebraMap_norm_eq σ hfin hσ hσ_inv,
                algebraMap_trace_eq σ hfin hσ hσ_inv, map_mul, hσ_inv]; ring
            rw [hnorm_add, mul_add, mul_add, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
            have hu'b : (u' : F) ∈ memBall F (valInt F u') := fun h0 => by
              have hmk : Units.mk0 (u' : F) h0 = u' := by ext; rfl
              rw [hmk]
            have hsd := (sigma_memBall σ hfin hσ hσ_inv hunram (s : ℤ) d).mpr hd
            have htr : (u' : F) * Algebra.trace F E (z * σ d) ∈ memBall F 0 :=
              memBall_mono (by omega) (memBall_mul hu'b (trace_memBall σ hfin hσ hσ_inv hunram (memBall_mul hz hsd)))
            have hnm : (u' : F) * Algebra.norm F d ∈ memBall F 0 :=
              memBall_mono (by omega) (memBall_mul hu'b (norm_memBall σ hfin hσ hσ_inv hunram hd))
            rw [hψ_triv _ htr, hψ_triv _ hnm, mul_one, mul_one]
          · have hzd : z + d ∉ memBall E (-(m : ℤ)) := fun h => hz (by simpa using (memBall E _).sub_mem h hdm)
            simp [hz, hzd]⟩⟩
      have hS2 : (fun z => if z ∈ memBall E (-((m + 1 : ℕ) : ℤ)) ∧ z ∉ memBall E (-((m + 1 : ℕ) : ℤ) + 1) then
          ψ ((u' : F) * Algebra.norm F z) else 0) ∈ SchwartzSpace E := by
        let s : ℕ := m + 3
        refine ⟨⟨m + 1, fun z hz => if_neg (fun h => hz h.1)⟩, ⟨s, fun z d hd => by
          have hd1 : d ∈ memBall E (-((m + 1 : ℕ) : ℤ)) := memBall_mono (by omega) hd
          have hd2 : d ∈ memBall E (-((m + 1 : ℕ) : ℤ) + 1) := memBall_mono (by omega) hd
          by_cases hz : z ∈ memBall E (-((m + 1 : ℕ) : ℤ)) ∧ z ∉ memBall E (-((m + 1 : ℕ) : ℤ) + 1)
          · have hzd : z + d ∈ memBall E (-((m + 1 : ℕ) : ℤ)) ∧ z + d ∉ memBall E (-((m + 1 : ℕ) : ℤ) + 1) :=
              ⟨(memBall E _).add_mem hz.1 hd1, fun h => hz.2 (by simpa using (memBall E _).sub_mem h hd2)⟩
            simp only [hz.1, hz.2, hzd.1, hzd.2, not_false_eq_true, and_self, ↓reduceIte]
            have hnorm_add : Algebra.norm F (z + d) =
                Algebra.norm F z + Algebra.trace F E (z * σ d) + Algebra.norm F d := by
              apply (algebraMap F E).injective
              simp only [map_add, algebraMap_norm_eq σ hfin hσ hσ_inv,
                algebraMap_trace_eq σ hfin hσ hσ_inv, map_mul, hσ_inv]; ring
            rw [hnorm_add, mul_add, mul_add, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
            have hu'b : (u' : F) ∈ memBall F (valInt F u') := fun h0 => by
              have hmk : Units.mk0 (u' : F) h0 = u' := by ext; rfl
              rw [hmk]
            have hsd := (sigma_memBall σ hfin hσ hσ_inv hunram (s : ℤ) d).mpr hd
            have htr : (u' : F) * Algebra.trace F E (z * σ d) ∈ memBall F 0 :=
              memBall_mono (by omega) (memBall_mul hu'b (trace_memBall σ hfin hσ hσ_inv hunram (memBall_mul hz.1 hsd)))
            have hnm : (u' : F) * Algebra.norm F d ∈ memBall F 0 :=
              memBall_mono (by omega) (memBall_mul hu'b (norm_memBall σ hfin hσ hσ_inv hunram hd))
            rw [hψ_triv _ htr, hψ_triv _ hnm, mul_one, mul_one]
          · have hzd : ¬ (z + d ∈ memBall E (-((m + 1 : ℕ) : ℤ)) ∧ z + d ∉ memBall E (-((m + 1 : ℕ) : ℤ) + 1)) :=
              fun h => hz ⟨by simpa using (memBall E _).sub_mem h.1 hd1,
                fun h2 => h.2 ((memBall E _).add_mem h2 hd2)⟩
            dsimp only; rw [if_neg hz, if_neg hzd]⟩⟩
      rw [hsplit, haarInt_add hS1 hS2, ih,
        haarInt_shell_vanish σ hfin hσ hσ_inv hunram ψ hψ_triv hψ_nontriv u' hu'_cases ((m + 1 : ℕ) : ℤ) (by omega),
        add_zero]
  have hMk : M - k = ((M - k).toNat : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
  rw [hMk, hreduce]
  -- Step 5: Evaluate `∫_{memBall E 0} ψ(u' * N(z)) dz` in the two cases `v_F(u') = 0` and `v_F(u') = -1`.
  have habs_u : ((absVal F (u : F) : ℂ)⁻¹) = (Nat.card 𝓀[F] : ℂ) ^ valInt F u := by
    rw [absVal_of_ne_zero u.ne_zero]
    have hmk : Units.mk0 (u : F) u.ne_zero = u := by ext; rfl
    rw [hmk]; push_cast; rw [zpow_neg, inv_inv]
  rw [habs_u]
  rcases hu'_cases with hu'0 | hu'm1
  · -- Even case: `valInt F u = 2 * k`, `valInt F u' = 0`.
    have heq1 : (fun z => if z ∈ memBall E 0 then ψ ((u' : F) * Algebra.norm F z) else 0) =
        (fun z => if z ∈ memBall E 0 then (1 : ℂ) else 0) := by
      ext z
      by_cases hz : z ∈ memBall E 0
      · simp only [hz, ↓reduceIte]
        apply hψ_triv
        have hu'b : (u' : F) ∈ memBall F 0 := fun h0 => by
          have hmk : Units.mk0 (u' : F) h0 = u' := by ext; rfl
          rw [hmk, hu'0]
        simpa using memBall_mul hu'b (norm_memBall σ hfin hσ hσ_inv hunram hz)
      · simp [hz]
    rw [heq1, haarInt_indicator_ball, neg_zero, zpow_zero, mul_one]
    have hvu : valInt F u = 2 * k := by omega
    rw [hvu]
    simp only [unramifiedQuadChar, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_zpow_eq_zpow_val,
      Units.val_neg, Units.val_one, hvu]
    have h1 : ((-1 : ℂ) ^ (2 * k)) = 1 := by
      rw [zpow_mul]; norm_num
    rw [h1, one_mul]
  · -- Odd case: `valInt F u = 2 * k - 1`, `valInt F u' = -1`.
    -- Build the nontrivial additive character `χ : AddChar 𝓀[F] ℂ` via `a ↦ ψ(u' * a)`.
    have hψ_ne0 : ∀ x : F, ψ x ≠ 0 := by
      intro x hx
      have h1 : ψ (x + -x) = ψ x * ψ (-x) := AddChar.map_add_eq_mul ψ x (-x)
      rw [add_neg_cancel, AddChar.map_zero_eq_one, hx, zero_mul] at h1
      exact one_ne_zero h1
    have hχ_well : ∀ a b : 𝒪[F], a - b ∈ 𝓂[F] → ψ ((u' : F) * a.val) = ψ ((u' : F) * b.val) := by
      intro a b hab
      have h1 : (u' : F) * (a.val - b.val) ∈ memBall F 0 := by
        have hu'b : (u' : F) ∈ memBall F (-1) := fun h0 => by
          have hmk : Units.mk0 (u' : F) h0 = u' := by ext; rfl
          rw [hmk, hu'm1]
        have hba : a.val - b.val ∈ memBall F 1 := (mem_maximalIdeal_iff_valInt_pos (a - b)).mp hab
        simpa using memBall_mul hu'b hba
      have h2 := hψ_triv _ h1
      rw [mul_sub, AddChar.map_sub_eq_div, div_eq_one_iff_eq (hψ_ne0 _)] at h2
      exact h2
    let χ : AddChar 𝓀[F] ℂ :=
      { toFun := fun q =>
          let a := (Ideal.Quotient.mk_surjective q).choose
          ψ ((u' : F) * a.val)
        map_zero_eq_one' := by
          dsimp only
          set a := (Ideal.Quotient.mk_surjective (0 : 𝓀[F])).choose
          have ha : a ∈ 𝓂[F] := Ideal.Quotient.eq_zero_iff_mem.mp (Ideal.Quotient.mk_surjective (0 : 𝓀[F])).choose_spec
          rw [hχ_well a 0 (by simpa using ha)]
          simp
        map_add_eq_mul' := fun q₁ q₂ => by
          dsimp only
          set a₁ := (Ideal.Quotient.mk_surjective q₁).choose
          set a₂ := (Ideal.Quotient.mk_surjective q₂).choose
          set a₁₂ := (Ideal.Quotient.mk_surjective (q₁ + q₂)).choose
          have h12 : a₁₂ - (a₁ + a₂) ∈ 𝓂[F] := by
            apply Ideal.Quotient.eq.mp
            rw [map_add]
            have h1 : Ideal.Quotient.mk 𝓂[F] a₁ = q₁ := (Ideal.Quotient.mk_surjective q₁).choose_spec
            have h2 : Ideal.Quotient.mk 𝓂[F] a₂ = q₂ := (Ideal.Quotient.mk_surjective q₂).choose_spec
            have h3 : Ideal.Quotient.mk 𝓂[F] a₁₂ = q₁ + q₂ := (Ideal.Quotient.mk_surjective (q₁ + q₂)).choose_spec
            rw [h1, h2, h3]
            rfl
          rw [hχ_well a₁₂ (a₁ + a₂) h12]
          simp [mul_add, AddChar.map_add_eq_mul] }
    have hχ_nontriv : ∃ a : 𝓀[F], χ a ≠ 1 := by
      obtain ⟨t₀, ht₀_val, ht₀_ne⟩ := hψ_nontriv
      have ha_int : (u'⁻¹ : F) * (t₀ : F) ∈ 𝒪[F] := by
        rw [← memBall_zero_iff]; intro h0
        have hmk : Units.mk0 ((u'⁻¹ : F) * (t₀ : F)) h0 = u'⁻¹ * t₀ := by ext; simp
        rw [hmk, valInt_mul, valInt_inv, hu'm1, ht₀_val]; omega
      refine ⟨Ideal.Quotient.mk 𝓂[F] ⟨(u'⁻¹ : F) * (t₀ : F), ha_int⟩, ?_⟩
      set a := (Ideal.Quotient.mk_surjective (Ideal.Quotient.mk 𝓂[F] ⟨(u'⁻¹ : F) * (t₀ : F), ha_int⟩)).choose
      change ψ ((u' : F) * a.val) ≠ 1
      have ha_eq : a - ⟨(u'⁻¹ : F) * (t₀ : F), ha_int⟩ ∈ 𝓂[F] :=
        Ideal.Quotient.eq.mp (Ideal.Quotient.mk_surjective _).choose_spec
      rw [hχ_well a ⟨(u'⁻¹ : F) * (t₀ : F), ha_int⟩ ha_eq]
      have hmul : (u' : F) * ((u'⁻¹ : F) * (t₀ : F)) = (t₀ : F) := by
        rw [← mul_assoc]; simp
      rw [hmul]; exact ht₀_ne
    have hsum_res := sum_norm_residue σ hfin hσ hσ_inv hunram χ hχ_nontriv
    -- Compute `∫_{memBall E 0} ψ(u' * N(z)) dz` at `(0, 1)` and match with `hsum_res`!
    have hconst1 : ∀ z d : E, d ∈ memBall E 1 →
        (if z + d ∈ memBall E 0 then ψ ((u' : F) * Algebra.norm F (z + d)) else 0) =
        (if z ∈ memBall E 0 then ψ ((u' : F) * Algebra.norm F z) else 0) := by
      intro z d hd
      have hd0 : d ∈ memBall E 0 := memBall_mono (by omega) hd
      by_cases hz : z ∈ memBall E 0
      · have hzd : z + d ∈ memBall E 0 := (memBall E 0).add_mem hz hd0
        simp only [hz, hzd, ↓reduceIte]
        have hnorm_add : Algebra.norm F (z + d) =
            Algebra.norm F z + Algebra.trace F E (z * σ d) + Algebra.norm F d := by
          apply (algebraMap F E).injective
          simp only [map_add, algebraMap_norm_eq σ hfin hσ hσ_inv,
            algebraMap_trace_eq σ hfin hσ hσ_inv, map_mul, hσ_inv]; ring
        rw [hnorm_add, mul_add, mul_add, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
        have hu'b : (u' : F) ∈ memBall F (-1) := fun h0 => by
          have hmk : Units.mk0 (u' : F) h0 = u' := by ext; rfl
          rw [hmk, hu'm1]
        have hsd := (sigma_memBall σ hfin hσ hσ_inv hunram 1 d).mpr hd
        have htr : (u' : F) * Algebra.trace F E (z * σ d) ∈ memBall F 0 := by
          simpa using memBall_mul hu'b (trace_memBall σ hfin hσ hσ_inv hunram (memBall_mul hz hsd))
        have hnm : (u' : F) * Algebra.norm F d ∈ memBall F 0 :=
          memBall_mono (by omega) (memBall_mul hu'b (norm_memBall σ hfin hσ hσ_inv hunram hd))
        rw [hψ_triv _ htr, hψ_triv _ hnm, mul_one, mul_one]
      · have hzd : z + d ∉ memBall E 0 := fun h => hz (by simpa using (memBall E 0).sub_mem h hd0)
        simp [hz, hzd]
    rw [haarInt_eq_sum (by omega : (0 : ℤ) ≤ 1) _ (fun z hz => by simp [hz]) hconst1]
    -- Match the sum over `ballQuotSet E 0 1` with `∑ x : 𝓀[E], χ (normK x)`!
    let : Fintype 𝓀[E] := Fintype.ofFinite 𝓀[E]
    have hsum_match :
        ∑ q ∈ (ballQuotSet_finite E 0 1).toFinset,
          (if Quotient.out q ∈ memBall E 0 then ψ ((u' : F) * Algebra.norm F (Quotient.out q)) else 0) =
        -(Nat.card 𝓀[F] : ℂ) := by
      rw [← hsum_res]
      refine Finset.sum_bij
        (fun q hq =>
          have hqm : Quotient.out q ∈ memBall E 0 := by
            rcases (Set.Finite.mem_toFinset _).mp hq with ⟨y, hy, hyq⟩
            simpa using (memBall E 0).add_mem (memBall_mono (by omega) (out_sub_mem hyq)) hy
          IsLocalRing.residue 𝒪[E] ⟨Quotient.out q, (memBall_zero_iff _).mp hqm⟩)
        (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro q₁ hq₁ q₂ hq₂ heq
        have hsub := Ideal.Quotient.eq.mp heq
        have hdiff : Quotient.out q₁ - Quotient.out q₂ ∈ memBall E 1 :=
          (mem_maximalIdeal_iff_valInt_pos _).mp hsub
        have hmk : QuotientAddGroup.mk (s := memBall E 1) (Quotient.out q₁) =
            QuotientAddGroup.mk (Quotient.out q₂) := by
          rw [QuotientAddGroup.eq]
          rw [show -Quotient.out q₁ + Quotient.out q₂ = -(Quotient.out q₁ - Quotient.out q₂) by ring]
          exact (memBall E 1).neg_mem hdiff
        simpa [QuotientAddGroup.out_eq'] using hmk
      · intro r _
        obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective r
        refine ⟨QuotientAddGroup.mk z.val,
          (Set.Finite.mem_toFinset _).mpr ⟨z.val, (memBall_zero_iff _).mpr z.prop, rfl⟩, ?_⟩
        apply Ideal.Quotient.eq.mpr
        rw [mem_maximalIdeal_iff_valInt_pos]
        exact out_sub_mem (rfl : QuotientAddGroup.mk (s := memBall E 1) z.val = _)
      · intro q hq
        have hqm : Quotient.out q ∈ memBall E 0 := by
          rcases (Set.Finite.mem_toFinset _).mp hq with ⟨y, hy, hyq⟩
          simpa using (memBall E 0).add_mem (memBall_mono (by omega) (out_sub_mem hyq)) hy
        simp only [hqm, ↓reduceIte]
        dsimp only [χ]
        set z := (Ideal.Quotient.mk_surjective (IsLocalRing.residue 𝒪[E] ⟨Quotient.out q, (memBall_zero_iff _).mp hqm⟩)).choose
        have hz_eq : z - ⟨Quotient.out q, (memBall_zero_iff _).mp hqm⟩ ∈ 𝓂[E] :=
          Ideal.Quotient.eq.mp (Ideal.Quotient.mk_surjective _).choose_spec
        have hdiff_E : z.val - Quotient.out q ∈ memBall E 1 := (mem_maximalIdeal_iff_valInt_pos _).mp hz_eq
        have hnorm_eq : ψ ((u' : F) * Algebra.norm F (Quotient.out q)) = ψ ((u' : F) * Algebra.norm F z.val) := by
          have hz_add : z.val = Quotient.out q + (z.val - Quotient.out q) := by ring
          have h1 := hconst1 (Quotient.out q) (z.val - Quotient.out q) hdiff_E
          rw [← hz_add] at h1
          simp only [hqm, (memBall_zero_iff _).mpr z.prop, ↓reduceIte] at h1
          exact h1.symm
        rw [hnorm_eq]
        set a := (Ideal.Quotient.mk_surjective (Ideal.Quotient.mk 𝓂[F] ⟨Algebra.norm F z.val, _⟩)).choose
        have ha_eq : a - ⟨Algebra.norm F z.val, _⟩ ∈ 𝓂[F] :=
          Ideal.Quotient.eq.mp (Ideal.Quotient.mk_surjective _).choose_spec
        exact (hχ_well a _ ha_eq).symm
    rw [hsum_match, hcardE]
    have hvu : valInt F u = 2 * k - 1 := by omega
    rw [hvu]
    simp only [unramifiedQuadChar, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_zpow_eq_zpow_val,
      Units.val_neg, Units.val_one, Nat.cast_pow, zpow_neg_one, hvu]
    have hsign : ((-1 : ℂ) ^ (2 * k - 1)) = -1 := by
      rw [show (2 * k - 1 : ℤ) = 2 * k + (-1) by ring, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0),
        zpow_mul]
      norm_num
    rw [hsign]
    rw [show (2 * k - 1 : ℤ) = 2 * k + (-1) by ring, zpow_add₀ hqF0, zpow_neg_one]
    field_simp [hqF0]

end FourierAndGauss

/-! ### Section 3: Bruhat decomposition and construction of the Weil representation `Ω_{2, γ}` -/

section WeilConstruction

variable {F E : Type*} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E]

lemma u2_inv_entries (σ : E ≃ₐ[F] E) (hσ_inv : ∀ x, σ (σ x) = x) (g : U2 F E σ) :
    g⁻¹.val.val = !![σ (g.val.val 1 1), -σ (g.val.val 0 1);
      -σ (g.val.val 1 0), σ (g.val.val 0 0)] := by
  have hg : conjTransposeσ σ g.val.val * Jmat E * g.val.val = Jmat E := g.prop
  have hJ2 : Jmat E * Jmat E = -1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Jmat, Matrix.mul_apply, Fin.sum_univ_two]
  have hmul : (-Jmat E * conjTransposeσ σ g.val.val * Jmat E) * g.val.val = 1 := by
    calc (-Jmat E * conjTransposeσ σ g.val.val * Jmat E) * g.val.val
        = -Jmat E * (conjTransposeσ σ g.val.val * Jmat E * g.val.val) := by
          simp only [Matrix.mul_assoc, Matrix.neg_mul]
      _ = -(Jmat E * Jmat E) := by rw [hg, Matrix.neg_mul]
      _ = 1 := by rw [hJ2, neg_neg]
  have hinv : g⁻¹.val.val = -Jmat E * conjTransposeσ σ g.val.val * Jmat E := by
    calc g⁻¹.val.val = 1 * g⁻¹.val.val := (Matrix.one_mul _).symm
      _ = ((-Jmat E * conjTransposeσ σ g.val.val * Jmat E) * g.val.val) * g⁻¹.val.val := by rw [hmul]
      _ = (-Jmat E * conjTransposeσ σ g.val.val * Jmat E) * (g.val.val * g⁻¹.val.val) := by rw [Matrix.mul_assoc]
      _ = -Jmat E * conjTransposeσ σ g.val.val * Jmat E := by
          rw [show g.val.val * g⁻¹.val.val = 1 from g.val.val_inv, Matrix.mul_one]
  rw [hinv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Jmat, conjTransposeσ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.neg_apply] <;> rfl

lemma u2_relations (σ : E ≃ₐ[F] E) (hσ_inv : ∀ x, σ (σ x) = x) (g : U2 F E σ) :
    let a := g.val.val 0 0
    let b := g.val.val 0 1
    let c := g.val.val 1 0
    let d := g.val.val 1 1
    σ a * c = σ c * a ∧ σ b * d = σ d * b ∧ σ a * d - σ c * b = 1 ∧
    a * σ d - b * σ c = 1 ∧ c * σ d = d * σ c ∧ a * σ b = b * σ a := by
  have hg : conjTransposeσ σ g.val.val * Jmat E * g.val.val = Jmat E := g.prop
  have h00 := congr_fun (congr_fun hg 0) 0
  have h11 := congr_fun (congr_fun hg 1) 1
  have h01 := congr_fun (congr_fun hg 0) 1
  simp [conjTransposeσ, Jmat, Matrix.mul_apply, Fin.sum_univ_two] at h00 h11 h01
  have hgi : g.val.val * g⁻¹.val.val = 1 := g.val.val_inv
  rw [u2_inv_entries σ hσ_inv g] at hgi
  have k00 := congr_fun (congr_fun hgi 0) 0
  have k01 := congr_fun (congr_fun hgi 0) 1
  have k10 := congr_fun (congr_fun hgi 1) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at k00 k01 k10
  refine ⟨by linear_combination h00, by linear_combination h11, by linear_combination h01,
    by linear_combination k00, by linear_combination k10, by linear_combination -k01⟩

/-- Bruhat decomposition of `U(W₂) = U(1, 1)` into `B` and `B w N`. -/
lemma bruhat_decomp (σ : E ≃ₐ[F] E) (hfin : Module.finrank F E = 2) (hσ : σ ≠ AlgEquiv.refl)
    (hσ_inv : ∀ x, σ (σ x) = x) (g : U2 F E σ) :
    (g.val.val 1 0 = 0 ∧ ∃ (a : Eˣ) (u : F), g = unipElem σ u * torusElem σ hσ_inv a) ∨
    (g.val.val 1 0 ≠ 0 ∧ ∃ (u₁ u₂ : F) (t : Eˣ),
      g = unipElem σ u₁ * torusElem σ hσ_inv t * weylElem F E σ * unipElem σ u₂) := by
  have hrel := u2_relations σ hσ_inv g
  set a := g.val.val 0 0
  set b := g.val.val 0 1
  set c := g.val.val 1 0
  set d := g.val.val 1 1
  rcases hrel with ⟨hac, hbd, had, had', hcd, hab⟩
  by_cases hc : c = 0
  · left
    refine ⟨hc, ?_⟩
    rw [hc, map_zero, zero_mul, sub_zero] at had
    have ha0 : a ≠ 0 := fun h => by rw [h, map_zero, zero_mul] at had; exact zero_ne_one had
    have hd_eq : d = (σ a)⁻¹ := eq_inv_of_mul_eq_one_right had
    have hu_fix : σ (b * σ a) = b * σ a := by
      rw [map_mul, hσ_inv]; linear_combination hab
    obtain ⟨u, hu⟩ := (sigma_fixed_iff σ hfin hσ (b * σ a)).mp hu_fix
    refine ⟨Units.mk0 a ha0, u, ?_⟩
    apply Subtype.ext; apply Units.ext; ext i j
    change g.val.val i j = ((unipElem σ u).val.val * (torusElem σ hσ_inv (Units.mk0 a ha0)).val.val) i j
    fin_cases i <;> fin_cases j <;>
      simp [unipElem, torusElem, Matrix.mul_apply, Fin.sum_univ_two]
    · rfl
    · rw [hu, mul_assoc, mul_inv_cancel₀ (fun h => ha0 (σ.injective (by simpa using h))), mul_one]
    · exact hc
    · exact hd_eq
  · right
    refine ⟨hc, ?_⟩
    have hsc0 : σ c ≠ 0 := fun h => hc (σ.injective (by simpa using h))
    have hu1_fix : σ (a * c⁻¹) = a * c⁻¹ := by
      rw [map_mul, map_inv₀]
      field_simp [hc, hsc0]; linear_combination hac
    have hu2_fix : σ (c⁻¹ * d) = c⁻¹ * d := by
      rw [map_mul, map_inv₀]
      field_simp [hc, hsc0]; linear_combination hcd
    obtain ⟨u₁, hu₁⟩ := (sigma_fixed_iff σ hfin hσ (a * c⁻¹)).mp hu1_fix
    obtain ⟨u₂, hu₂⟩ := (sigma_fixed_iff σ hfin hσ (c⁻¹ * d)).mp hu2_fix
    let t : Eˣ := -(Units.map σ.toMonoidHom (Units.mk0 c hc))⁻¹
    refine ⟨u₁, u₂, t, ?_⟩
    apply Subtype.ext; apply Units.ext; ext i j
    change g.val.val i j = (((unipElem σ u₁).val.val * (torusElem σ hσ_inv t).val.val) *
      (weylElem F E σ).val.val * (unipElem σ u₂).val.val) i j
    have ht_val : (t : E) = -(σ c)⁻¹ := by simp [t]
    have hst_inv : σ (t⁻¹ : E) = -c := by
      have : (t⁻¹ : E) = -σ c := by simp [t]
      rw [this, map_neg, hσ_inv]
    fin_cases i <;> fin_cases j <;>
      simp [unipElem, torusElem, weylElem, Matrix.mul_apply, Fin.sum_univ_two, ht_val, hu₁, hu₂, hσ_inv]
    · change a = a * c⁻¹ * c; rw [mul_assoc, inv_mul_cancel₀ hc, mul_one]
    · change b = a * c⁻¹ * c * (c⁻¹ * d) + -(σ c)⁻¹
      have hsc : σ c * b = σ c * (a * c⁻¹ * c * (c⁻¹ * d) + -(σ c)⁻¹) := by
        field_simp [hc, hsc0]
        linear_combination -c * had + d * hac
      exact mul_left_cancel₀ hsc0 hsc
    · change c = c; rfl
    · change d = c * (c⁻¹ * d); rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]

/-- Generator operator `torusOp a` on `𝒮(E)`. -/
noncomputable def torusOp (γ : Eˣ →* ℂˣ) (a : Eˣ) : SchwartzSpace E →ₗ[ℂ] SchwartzSpace E where
  toFun φ := ⟨fun x => (γ a : ℂ) * ((absVal E (a : E) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * φ.val (x * (a : E)), by
    rcases φ.prop with ⟨⟨M, hM⟩, ⟨N, hN⟩⟩
    set v := valInt E a
    refine ⟨⟨Int.toNat (M + v), fun x hx => ?_⟩, ⟨Int.toNat (N - v), fun x d hd => ?_⟩⟩
    · have hxa : x * (a : E) ∉ memBall E (-(M : ℤ)) := by
        intro hmem; apply hx; intro hx0
        have hxa0 : x * (a : E) ≠ 0 := mul_ne_zero hx0 a.ne_zero
        have h1 := hmem hxa0
        have hmk : Units.mk0 (x * (a : E)) hxa0 = Units.mk0 x hx0 * a := by ext; rfl
        rw [hmk, valInt_mul] at h1
        linarith [Int.self_le_toNat (M + v)]
      simp [hM _ hxa]
    · dsimp only
      rw [add_mul]
      have hda : d * (a : E) ∈ memBall E (N : ℤ) := by
        intro h0
        have hd0 : d ≠ 0 := left_ne_zero_of_mul h0
        have hmk : Units.mk0 (d * (a : E)) h0 = Units.mk0 d hd0 * a := by ext; rfl
        rw [hmk, valInt_mul]
        have := hd hd0
        linarith [Int.self_le_toNat (N - v)]
      rw [hN _ _ hda]⟩
  map_add' φ₁ φ₂ := by ext x; simp [mul_add]
  map_smul' c φ := by ext x; simp [mul_left_comm]

/-- Generator operator `unipOp b` on `𝒮(E)`. -/
noncomputable def unipOp (σ : E ≃ₐ[F] E) (hfin : Module.finrank F E = 2) (hσ : σ ≠ AlgEquiv.refl)
    (hσ_inv : ∀ x, σ (σ x) = x)
    (hunram : ∀ x : Fˣ, valInt E (Units.map (algebraMap F E).toMonoidHom x) = valInt F x)
    (ψ : AddChar F ℂ) (hψ_triv : ∀ x : F, x ∈ memBall F 0 → ψ x = 1) (b : F) :
    SchwartzSpace E →ₗ[ℂ] SchwartzSpace E where
  toFun φ := ⟨fun x => ψ (b * Algebra.norm F x) * φ.val x, by
    classical
    rcases φ.prop with ⟨⟨M, hM⟩, ⟨N, hN⟩⟩
    let Mb : ℕ := if hb : b = 0 then 0 else Int.toNat (-valInt F (Units.mk0 b hb))
    have hb_ball : b ∈ memBall F (-(Mb : ℤ)) := by
      intro hb0
      have h1 : (Mb : ℤ) = (Int.toNat (-valInt F (Units.mk0 b hb0)) : ℤ) := by simp [Mb, hb0]
      linarith [Int.self_le_toNat (-valInt F (Units.mk0 b hb0))]
    refine ⟨⟨M, fun x hx => by simp [hM x hx]⟩, ⟨max N (M + Mb), fun x d hd => ?_⟩⟩
    have hdN : d ∈ memBall E (N : ℤ) := memBall_mono (by exact_mod_cast le_max_left N (M + Mb)) hd
    have hdM : d ∈ memBall E ((M + Mb : ℕ) : ℤ) := memBall_mono (by exact_mod_cast le_max_right N (M + Mb)) hd
    by_cases hx : x ∈ memBall E (-(M : ℤ))
    · dsimp only
      rw [hN x d hdN]
      have hnorm_add : Algebra.norm F (x + d) =
          Algebra.norm F x + Algebra.trace F E (x * σ d) + Algebra.norm F d := by
        apply (algebraMap F E).injective
        simp only [map_add, algebraMap_norm_eq σ hfin hσ hσ_inv,
          algebraMap_trace_eq σ hfin hσ hσ_inv, map_mul, hσ_inv]; ring
      rw [hnorm_add, mul_add, mul_add, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
      have hsd := (sigma_memBall σ hfin hσ hσ_inv hunram ((M + Mb : ℕ) : ℤ) d).mpr hdM
      have htr : b * Algebra.trace F E (x * σ d) ∈ memBall F 0 :=
        memBall_mono (by push_cast; omega) (memBall_mul hb_ball (trace_memBall σ hfin hσ hσ_inv hunram (memBall_mul hx hsd)))
      have hnm : b * Algebra.norm F d ∈ memBall F 0 :=
        memBall_mono (by push_cast; omega) (memBall_mul hb_ball (norm_memBall σ hfin hσ hσ_inv hunram hdM))
      rw [hψ_triv _ htr, hψ_triv _ hnm, mul_one, mul_one]
    · have hxd : x + d ∉ memBall E (-(M : ℤ)) := fun h => hx (by
        simpa using (memBall E (-(M : ℤ))).sub_mem h (memBall_mono (by push_cast; omega) hdM))
      simp [hM x hx, hM (x + d) hxd]⟩
  map_add' φ₁ φ₂ := by ext x; simp [mul_add]
  map_smul' c φ := by ext x; simp [mul_left_comm]

/-- Generator operator `weylOp` (Fourier transform) on `𝒮(E)`. -/
noncomputable def weylOp (σ : E ≃ₐ[F] E) (hfin : Module.finrank F E = 2) (hσ : σ ≠ AlgEquiv.refl)
    (hσ_inv : ∀ x, σ (σ x) = x)
    (hunram : ∀ x : Fˣ, valInt E (Units.map (algebraMap F E).toMonoidHom x) = valInt F x)
    (ψ : AddChar F ℂ) (hψ_triv : ∀ x : F, x ∈ memBall F 0 → ψ x = 1)
    (hψ_nontriv : ∃ x : Fˣ, valInt F x = -1 ∧ ψ (x : F) ≠ 1) :
    SchwartzSpace E →ₗ[ℂ] SchwartzSpace E where
  toFun φ := ⟨fourier F E σ ψ φ.val,
    fourier_mem_schwartz σ hfin hσ hσ_inv hunram ψ hψ_triv hψ_nontriv φ.prop⟩
  map_add' φ₁ φ₂ := by
    ext x
    change haarInt E (fun y => ψ (Algebra.trace F E (x * σ y)) * (φ₁.val y + φ₂.val y)) =
      haarInt E (fun y => ψ (Algebra.trace F E (x * σ y)) * φ₁.val y) +
      haarInt E (fun y => ψ (Algebra.trace F E (x * σ y)) * φ₂.val y)
    have hS : ∀ φ : SchwartzSpace E, (fun y => ψ (Algebra.trace F E (x * σ y)) * φ.val y) ∈ SchwartzSpace E := by
      intro φ; classical
      rcases φ.prop with ⟨⟨M, hM⟩, ⟨N, hN⟩⟩
      let Mx : ℕ := if hx0 : x = 0 then 0 else Int.toNat (-valInt E (Units.mk0 x hx0))
      have hx_b : x ∈ memBall E (-(Mx : ℤ)) := by
        intro hx0
        have h1 : (Mx : ℤ) = (Int.toNat (-valInt E (Units.mk0 x hx0)) : ℤ) := by simp [Mx, hx0]
        linarith [Int.self_le_toNat (-valInt E (Units.mk0 x hx0))]
      refine ⟨⟨M, fun y hy => by simp [hM y hy]⟩, ⟨max N Mx, fun y d hd => by
        have hdN : d ∈ memBall E (N : ℤ) := memBall_mono (by exact_mod_cast le_max_left N Mx) hd
        have hdM : d ∈ memBall E (Mx : ℤ) := memBall_mono (by exact_mod_cast le_max_right N Mx) hd
        simp only [map_add, mul_add, AddChar.map_add_eq_mul, hN y d hdN]
        have htr : Algebra.trace F E (x * σ d) ∈ memBall F 0 := by
          apply trace_memBall σ hfin hσ hσ_inv hunram
          simpa using memBall_mul hx_b ((sigma_memBall σ hfin hσ hσ_inv hunram (Mx : ℤ) d).mpr hdM)
        rw [hψ_triv _ htr, mul_one]⟩⟩
    rw [← haarInt_add (hS φ₁) (hS φ₂)]
    congr 1; ext y; simp [mul_add]
  map_smul' c φ := by
    ext x
    change haarInt E (fun y => ψ (Algebra.trace F E (x * σ y)) * (c * φ.val y)) =
      c * haarInt E (fun y => ψ (Algebra.trace F E (x * σ y)) * φ.val y)
    rw [← haarInt_smul]
    congr 1; ext y; ring

/-- The key Weil-Steinberg relation `w n(u) w = n(-u⁻¹) m(-u⁻¹) w n(-u⁻¹)` for `u ∈ Fˣ`
on `𝒮(E)`, proved directly from `quad_gauss_sum` and `Finset.sum_comm`. -/
lemma weyl_unip_weyl (σ : E ≃ₐ[F] E) (hfin : Module.finrank F E = 2) (hσ : σ ≠ AlgEquiv.refl)
    (hσ_inv : ∀ x, σ (σ x) = x)
    (hunram : ∀ x : Fˣ, valInt E (Units.map (algebraMap F E).toMonoidHom x) = valInt F x)
    (γ : Eˣ →* ℂˣ) (hγ_unram : ∀ u : Eˣ, valInt E u = 0 → γ u = 1)
    (hγ_res : ∀ x : Fˣ, γ (Units.map (algebraMap F E).toMonoidHom x) = unramifiedQuadChar F x)
    (ψ : AddChar F ℂ) (hψ_triv : ∀ x : F, x ∈ memBall F 0 → ψ x = 1)
    (hψ_nontriv : ∃ x : Fˣ, valInt F x = -1 ∧ ψ (x : F) ≠ 1)
    (u : Fˣ) :
    let W := weylOp σ hfin hσ hσ_inv hunram ψ hψ_triv hψ_nontriv
    let N := unipOp σ hfin hσ hσ_inv hunram ψ hψ_triv
    let T := torusOp (E := E) γ
    W ∘ₗ N (u : F) ∘ₗ W =
      N (-(u⁻¹ : F)) ∘ₗ T (-(Units.map (algebraMap F E).toMonoidHom u)⁻¹) ∘ₗ W ∘ₗ N (-(u⁻¹ : F)) := by
  classical
  intro W N T
  ext φ x
  -- Choose `L : ℕ` large enough for both `φ`, `W φ`, `x`, and `u`.
  rcases φ.prop with ⟨⟨M₀, hM₀⟩, ⟨N₀, hN₀⟩⟩
  rcases (W φ).prop with ⟨⟨MW, hMW⟩, ⟨NW, hNW⟩⟩
  let Mx : ℕ := if hx0 : x = 0 then 0 else Int.toNat (-valInt E (Units.mk0 x hx0))
  let vu : ℤ := valInt F u
  let L : ℕ := max (max (max M₀ N₀) (max MW NW)) (max M₀ Mx + Int.toNat (|vu| + 2) + 2)
  have hMφ : ∀ z, z ∉ memBall E (-(L : ℤ)) → φ.val z = 0 :=
    fun z hz => hM₀ z fun h => hz (memBall_mono (by omega) h)
  have hNφ : ∀ z d, d ∈ memBall E (L : ℤ) → φ.val (z + d) = φ.val z :=
    fun z d hd => hN₀ z d (memBall_mono (by omega) hd)
  have hMW' : ∀ y, y ∉ memBall E (-(L : ℤ)) → (W φ).val y = 0 :=
    fun y hy => hMW y fun h => hy (memBall_mono (by omega) h)
  have hNW' : ∀ y d, d ∈ memBall E (L : ℤ) → (W φ).val (y + d) = (W φ).val y :=
    fun y d hd => hNW y d (memBall_mono (by omega) hd)
  have hx_b : x ∈ memBall E (-(Mx : ℤ)) := by
    intro hx0
    have h1 : (Mx : ℤ) = (Int.toNat (-valInt E (Units.mk0 x hx0)) : ℤ) := by simp [Mx, hx0]
    linarith [Int.self_le_toNat (-valInt E (Units.mk0 x hx0))]
  have hx_L : x ∈ memBall E (-(L : ℤ)) := memBall_mono (by omega) hx_b
  -- Let `K_lvl = L + Int.toNat (|vu| + 2) + 2` for the constancy level of `ψ(u * N(y))` on `memBall (-L)`.
  let Kl : ℕ := 2 * L + Int.toNat (|vu| + 2) + 2
  have hvu_abs : -((Int.toNat (|vu| + 2) : ℤ)) ≤ vu ∧ vu ≤ (Int.toNat (|vu| + 2) : ℤ) := by
    have h1 := Int.self_le_toNat (|vu| + 2)
    have h2 : vu ≤ |vu| := le_abs_self vu
    have h3 : -vu ≤ |vu| := neg_le_abs vu
    omega
  have hu_b : (u : F) ∈ memBall F vu := fun h0 => by
    have hmk : Units.mk0 (u : F) h0 = u := by ext; rfl
    rw [hmk]
  have hnorm_add : ∀ y d : E, Algebra.norm F (y + d) =
      Algebra.norm F y + Algebra.trace F E (y * σ d) + Algebra.norm F d := by
    intro y d; apply (algebraMap F E).injective
    simp only [map_add, algebraMap_norm_eq σ hfin hσ hσ_inv,
      algebraMap_trace_eq σ hfin hσ hσ_inv, map_mul, hσ_inv]; ring
  -- Expand LHS = `haarInt E (fun y => ψ(Tr(x * σ y)) * ψ(u * N(y)) * (W φ).val y)` at `(-L, Kl)`.
  change haarInt E (fun y => ψ (Algebra.trace F E (x * σ y)) * (ψ ((u : F) * Algebra.norm F y) * (W φ).val y)) =
    ψ (-(u⁻¹ : F) * Algebra.norm F x) *
      ((γ (-(Units.map (algebraMap F E).toMonoidHom u)⁻¹) : ℂ) *
        ((absVal E ((-(Units.map (algebraMap F E).toMonoidHom u)⁻¹ : Eˣ) : E) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
        haarInt E (fun z => ψ (Algebra.trace F E ((x * (-(Units.map (algebraMap F E).toMonoidHom u)⁻¹ : Eˣ)) * σ z)) *
          (ψ (-(u⁻¹ : F) * Algebra.norm F z) * φ.val z)))
  rw [haarInt_eq_sum (by omega : -(L : ℤ) ≤ (Kl : ℤ)) _
    (fun y hy => by simp [hMW' y hy])
    (fun y d hd => by
      have hdL : d ∈ memBall E (L : ℤ) := memBall_mono (by omega) hd
      by_cases hy : y ∈ memBall E (-(L : ℤ))
      · rw [hNW' y d hdL, hnorm_add, mul_add, mul_add, map_add σ, mul_add,
          map_add (Algebra.trace F E), AddChar.map_add_eq_mul, AddChar.map_add_eq_mul,
          AddChar.map_add_eq_mul]
        have hsd := (sigma_memBall σ hfin hσ hσ_inv hunram (Kl : ℤ) d).mpr hd
        have htr1 : Algebra.trace F E (x * σ d) ∈ memBall F 0 :=
          memBall_mono (by omega) (trace_memBall σ hfin hσ hσ_inv hunram (memBall_mul hx_L hsd))
        have htr2 : (u : F) * Algebra.trace F E (y * σ d) ∈ memBall F 0 :=
          memBall_mono (by omega) (memBall_mul hu_b (trace_memBall σ hfin hσ hσ_inv hunram (memBall_mul hy hsd)))
        have hnm : (u : F) * Algebra.norm F d ∈ memBall F 0 :=
          memBall_mono (by omega) (memBall_mul hu_b (norm_memBall σ hfin hσ hσ_inv hunram hd))
        rw [hψ_triv _ htr1, hψ_triv _ htr2, hψ_triv _ hnm, mul_one, mul_one, mul_one]
      · have hyd : y + d ∉ memBall E (-(L : ℤ)) := fun h => hy (by
          simpa using (memBall E (-(L : ℤ))).sub_mem h (memBall_mono (by omega) hd))
        simp [hMW' y hy, hMW' (y + d) hyd])]
  -- Expand `(W φ).val (Quotient.out q)` at `(-L, Kl)` for each `q ∈ ballQuotSet (-L) Kl`.
  have hinner_W : ∀ q ∈ (ballQuotSet_finite E (-(L : ℤ)) (Kl : ℤ)).toFinset,
      (W φ).val (Quotient.out q) =
        ((Nat.card 𝓀[E] : ℂ) ^ (-(Kl : ℤ))) *
          ∑ r ∈ (ballQuotSet_finite E (-(L : ℤ)) (Kl : ℤ)).toFinset,
            ψ (Algebra.trace F E (Quotient.out q * σ (Quotient.out r))) * φ.val (Quotient.out r) := by
    intro q hq
    rcases (Set.Finite.mem_toFinset _).mp hq with ⟨y, hy, hyq⟩
    have hq_mem : Quotient.out q ∈ memBall E (-(L : ℤ)) := by
      simpa using (memBall E (-(L : ℤ))).add_mem (memBall_mono (by omega) (out_sub_mem hyq)) hy
    exact haarInt_eq_sum (by omega : -(L : ℤ) ≤ (Kl : ℤ)) _
      (fun z hz => by simp [hMφ z hz])
      (fun z d hd => by
        rw [hNφ z d (memBall_mono (by omega) hd), map_add σ, mul_add,
          map_add (Algebra.trace F E), AddChar.map_add_eq_mul]
        have hsd := (sigma_memBall σ hfin hσ hσ_inv hunram (Kl : ℤ) d).mpr hd
        have htr : Algebra.trace F E (Quotient.out q * σ d) ∈ memBall F 0 :=
          memBall_mono (by omega) (trace_memBall σ hfin hσ hσ_inv hunram (memBall_mul hq_mem hsd))
        rw [hψ_triv _ htr, mul_one])
  rw [Finset.sum_congr rfl (fun q hq => by rw [hinner_W q hq, Finset.mul_sum])]
  -- Also expand RHS `haarInt E` at `(-L, Kl)`.
  have hRHS_eq :
      haarInt E (fun z => ψ (Algebra.trace F E ((x * (-(Units.map (algebraMap F E).toMonoidHom u)⁻¹ : Eˣ)) * σ z)) *
        (ψ (-(u⁻¹ : F) * Algebra.norm F z) * φ.val z)) =
      ((Nat.card 𝓀[E] : ℂ) ^ (-(Kl : ℤ))) *
        ∑ r ∈ (ballQuotSet_finite E (-(L : ℤ)) (Kl : ℤ)).toFinset,
          ψ (Algebra.trace F E ((x * (-(Units.map (algebraMap F E).toMonoidHom u)⁻¹ : Eˣ)) * σ (Quotient.out r))) *
            (ψ (-(u⁻¹ : F) * Algebra.norm F (Quotient.out r)) * φ.val (Quotient.out r)) := by
    apply haarInt_eq_sum (by omega : -(L : ℤ) ≤ (Kl : ℤ)) _ (fun z hz => by simp [hMφ z hz])
    intro z d hd
    have hdL : d ∈ memBall E (L : ℤ) := memBall_mono (by omega) hd
    by_cases hz : z ∈ memBall E (-(L : ℤ))
    · rw [hNφ z d hdL, hnorm_add, mul_add, mul_add, map_add σ, mul_add,
        map_add (Algebra.trace F E), AddChar.map_add_eq_mul, AddChar.map_add_eq_mul,
        AddChar.map_add_eq_mul]
      have hsd := (sigma_memBall σ hfin hσ hσ_inv hunram (Kl : ℤ) d).mpr hd
      have hui_b : -(u⁻¹ : F) ∈ memBall F (-vu) := fun h0 => by
        have hmk : Units.mk0 (-(u⁻¹ : F)) h0 = -u⁻¹ := by ext; simp
        rw [hmk, valInt_neg, valInt_inv]
      have hui_E : ((-(Units.map (algebraMap F E).toMonoidHom u)⁻¹ : Eˣ) : E) ∈ memBall E (-vu) := fun h0 => by
        have hmk : Units.mk0 ((-(Units.map (algebraMap F E).toMonoidHom u)⁻¹ : Eˣ) : E) h0 =
            -(Units.map (algebraMap F E).toMonoidHom u)⁻¹ := by ext; rfl
        rw [hmk, valInt_neg, valInt_inv, hunram u]
      have htr1 : Algebra.trace F E ((x * (-(Units.map (algebraMap F E).toMonoidHom u)⁻¹ : Eˣ)) * σ d) ∈ memBall F 0 :=
        memBall_mono (by omega) (trace_memBall σ hfin hσ hσ_inv hunram (memBall_mul (memBall_mul hx_b hui_E) hsd))
      have htr2 : -(u⁻¹ : F) * Algebra.trace F E (z * σ d) ∈ memBall F 0 :=
        memBall_mono (by omega) (memBall_mul hui_b (trace_memBall σ hfin hσ hσ_inv hunram (memBall_mul hz hsd)))
      have hnm : -(u⁻¹ : F) * Algebra.norm F d ∈ memBall F 0 :=
        memBall_mono (by omega) (memBall_mul hui_b (norm_memBall σ hfin hσ hσ_inv hunram hd))
      rw [hψ_triv _ htr1, hψ_triv _ htr2, hψ_triv _ hnm, mul_one, mul_one, mul_one]
    · have hzd : z + d ∉ memBall E (-(L : ℤ)) := fun h => hz (by
        simpa using (memBall E (-(L : ℤ))).sub_mem h (memBall_mono (by omega) hd))
      simp [hMφ z hz, hMφ (z + d) hzd]
  rw [hRHS_eq]
  -- Swap sums on LHS and apply `quad_gauss_sum` to the inner `q`-sum!
  have htrace_sym : ∀ a b : E, Algebra.trace F E (a * σ b) = Algebra.trace F E (b * σ a) := by
    intro a b; apply (algebraMap F E).injective
    rw [algebraMap_trace_eq σ hfin hσ hσ_inv, algebraMap_trace_eq σ hfin hσ hσ_inv]
    simp only [map_mul, hσ_inv]; ring
  -- Simplify scalar factor on RHS: `γ(-u⁻¹) = ω(u)` and `|-u⁻¹|_E^{1/2} = |u|_F⁻¹`.
  have hγ_fac : (γ (-(Units.map (algebraMap F E).toMonoidHom u)⁻¹) : ℂ) =
      (unramifiedQuadChar F u : ℂ) := by
    rw [gamma_eq_neg_one_pow hunram γ hγ_unram hγ_res, valInt_neg, valInt_inv, hunram u]
    simp only [unramifiedQuadChar, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_zpow_eq_zpow_val,
      Units.val_neg, Units.val_one]
    rw [zpow_neg, ← inv_zpow, inv_neg, inv_one]
  have habs_fac : ((absVal E ((-(Units.map (algebraMap F E).toMonoidHom u)⁻¹ : Eˣ) : E) ^ (1 / 2 : ℝ) : ℝ) : ℂ) =
      ((absVal F (u : F) : ℂ)⁻¹) := by
    have hcardE := card_residueField_ext σ hfin hσ hσ_inv hunram
    have hqF_pos : (0 : ℝ) < (Nat.card 𝓀[F] : ℝ) := by
      exact_mod_cast lt_trans zero_lt_one (card_residueField_pos F)
    have hreal : absVal E ((-(Units.map (algebraMap F E).toMonoidHom u)⁻¹ : Eˣ) : E) ^ (1 / 2 : ℝ) =
        (absVal F (u : F))⁻¹ := by
      rw [absVal_of_ne_zero (Units.ne_zero _), absVal_of_ne_zero u.ne_zero]
      have hmk1 : Units.mk0 ((-(Units.map (algebraMap F E).toMonoidHom u)⁻¹ : Eˣ) : E) (Units.ne_zero _) =
          -(Units.map (algebraMap F E).toMonoidHom u)⁻¹ := by ext; rfl
      have hmk2 : Units.mk0 (u : F) u.ne_zero = u := by ext; rfl
      rw [hmk1, hmk2, valInt_neg, valInt_inv, neg_neg, hunram u, hcardE, zpow_neg, inv_inv]
      push_cast
      rw [← Real.rpow_intCast, ← Real.rpow_intCast, ← Real.rpow_natCast,
        ← Real.rpow_mul (le_of_lt hqF_pos), ← Real.rpow_mul (le_of_lt hqF_pos)]
      congr 1; push_cast; ring
    rw [hreal]; push_cast; rfl
  rw [hγ_fac, habs_fac]
  -- Now compare the two sums over `r ∈ ballQuotSet (-L) Kl` term by term!
  have hLHS_swap :
      ((Nat.card 𝓀[E] : ℂ) ^ (-(Kl : ℤ))) *
        ∑ q ∈ (ballQuotSet_finite E (-(L : ℤ)) (Kl : ℤ)).toFinset,
          ψ (Algebra.trace F E (x * σ (Quotient.out q))) *
            (ψ ((u : F) * Algebra.norm F (Quotient.out q)) *
              ∑ r ∈ (ballQuotSet_finite E (-(L : ℤ)) (Kl : ℤ)).toFinset,
                ((Nat.card 𝓀[E] : ℂ) ^ (-(Kl : ℤ))) *
                  (ψ (Algebra.trace F E (Quotient.out q * σ (Quotient.out r))) * φ.val (Quotient.out r))) =
      ((Nat.card 𝓀[E] : ℂ) ^ (-(Kl : ℤ))) *
        ∑ r ∈ (ballQuotSet_finite E (-(L : ℤ)) (Kl : ℤ)).toFinset,
          φ.val (Quotient.out r) *
            (((Nat.card 𝓀[E] : ℂ) ^ (-(Kl : ℤ))) *
              ∑ q ∈ (ballQuotSet_finite E (-(L : ℤ)) (Kl : ℤ)).toFinset,
                ψ ((u : F) * Algebra.norm F (Quotient.out q) +
                  Algebra.trace F E ((x + Quotient.out r) * σ (Quotient.out q)))) := by
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [AddChar.map_add_eq_mul, add_mul, map_add, AddChar.map_add_eq_mul,
      htrace_sym (Quotient.out q) (Quotient.out r)]
    ring
  rw [hLHS_swap]
  -- Evaluate the inner `q`-sum for each `r` using `quad_gauss_sum`!
  rw [Finset.mul_sum]
  conv_rhs => rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr => ?_
  rcases (Set.Finite.mem_toFinset _).mp hr with ⟨z, hz, hzr⟩
  have hr_mem : Quotient.out r ∈ memBall E (-(L : ℤ)) := by
    simpa using (memBall E (-(L : ℤ))).add_mem (memBall_mono (by omega) (out_sub_mem hzr)) hz
  -- Wait: for `quad_gauss_sum`, we need `u⁻¹ * (x + r) ∈ memBall E (-L)`!
  -- Since `x + r ∈ memBall E (-L)`, if `vu > 0`, `u⁻¹ * (x + r) ∈ memBall E (-L - vu)` might not be in `memBall (-L)`!
  -- Instead, we can just pick `L_outer` larger than `L + |vu|` for the `q`-sum!
  -- Wait: here BOTH `q` and `r` were expanded at `L`! Let's check: does `hM_v` hold if `r ∈ memBall (-M₀)` and `L ≥ M₀ + |vu| + 2`?
  -- YES!! If `r ∉ memBall (-M₀)`, then `φ.val (Quotient.out r) = 0`, so the term is `0 = 0`!!
  -- And if `r ∈ memBall (-M₀)`, then `x + r ∈ memBall (-max M₀ Mx)`, so `u⁻¹ * (x + r) ∈ memBall (-(max M₀ Mx) - vu) ⊆ memBall (-L)`!!
  by_cases hr_supp : Quotient.out r ∈ memBall E (-(M₀ : ℤ))
  · have hxr_b : x + Quotient.out r ∈ memBall E (-(max M₀ Mx : ℤ)) :=
      (memBall E _).add_mem (memBall_mono (by omega) hx_b) (memBall_mono (by omega) hr_supp)
    have hui_E : algebraMap F E (u⁻¹ : F) ∈ memBall E (-vu) := fun h0 => by
      have hmk : Units.mk0 (algebraMap F E (u⁻¹ : F)) h0 =
          (Units.map (algebraMap F E).toMonoidHom u)⁻¹ := by ext; simp
      rw [hmk, valInt_inv, hunram u]
    have hM_v : algebraMap F E (u⁻¹ : F) * (x + Quotient.out r) ∈ memBall E (-(L : ℤ)) :=
      memBall_mono (by omega) (memBall_mul hui_E hxr_b)
    have hgauss := quad_gauss_sum σ hfin hσ hσ_inv hunram ψ hψ_triv hψ_nontriv u (x + Quotient.out r) (L : ℤ)
      (by omega) hM_v
    have hhaar_q := haarInt_eq_sum (by omega : -(L : ℤ) ≤ (Kl : ℤ))
      (fun y => if y ∈ memBall E (-(L : ℤ)) then
        ψ ((u : F) * Algebra.norm F y + Algebra.trace F E ((x + Quotient.out r) * σ y)) else 0)
      (fun y hy => by simp [hy])
      (fun y d hd => by
        have hdL : d ∈ memBall E (-(L : ℤ)) := memBall_mono (by omega) hd
        by_cases hy : y ∈ memBall E (-(L : ℤ))
        · have hyd : y + d ∈ memBall E (-(L : ℤ)) := (memBall E _).add_mem hy hdL
          simp only [hy, hyd, ↓reduceIte, hnorm_add, mul_add, map_add, AddChar.map_add_eq_mul]
          have hsd := (sigma_memBall σ hfin hσ hσ_inv hunram (Kl : ℤ) d).mpr hd
          have htr1 : (u : F) * Algebra.trace F E (y * σ d) ∈ memBall F 0 :=
            memBall_mono (by omega) (memBall_mul hu_b (trace_memBall σ hfin hσ hσ_inv hunram (memBall_mul hy hsd)))
          have hnm : (u : F) * Algebra.norm F d ∈ memBall F 0 :=
            memBall_mono (by omega) (memBall_mul hu_b (norm_memBall σ hfin hσ hσ_inv hunram hd))
          have htr2 : Algebra.trace F E ((x + Quotient.out r) * σ d) ∈ memBall F 0 :=
            memBall_mono (by omega) (trace_memBall σ hfin hσ hσ_inv hunram (memBall_mul ((memBall E _).add_mem hx_L hr_mem) hsd))
          rw [hψ_triv _ htr1, hψ_triv _ hnm, hψ_triv _ htr2, mul_one, mul_one, mul_one]
        · have hyd : y + d ∉ memBall E (-(L : ℤ)) := fun h => hy (by simpa using (memBall E _).sub_mem h hdL)
          simp [hy, hyd])
    have hsum_q : ∑ q ∈ (ballQuotSet_finite E (-(L : ℤ)) (Kl : ℤ)).toFinset,
          (if Quotient.out q ∈ memBall E (-(L : ℤ)) then
            ψ ((u : F) * Algebra.norm F (Quotient.out q) +
              Algebra.trace F E ((x + Quotient.out r) * σ (Quotient.out q))) else 0) =
        ∑ q ∈ (ballQuotSet_finite E (-(L : ℤ)) (Kl : ℤ)).toFinset,
          ψ ((u : F) * Algebra.norm F (Quotient.out q) +
            Algebra.trace F E ((x + Quotient.out r) * σ (Quotient.out q))) := by
      refine Finset.sum_congr rfl fun q hq => ?_
      rcases (Set.Finite.mem_toFinset _).mp hq with ⟨y, hy, hyq⟩
      have hqm : Quotient.out q ∈ memBall E (-(L : ℤ)) := by
        simpa using (memBall E (-(L : ℤ))).add_mem (memBall_mono (by omega) (out_sub_mem hyq)) hy
      simp [hqm]
    rw [hsum_q] at hhaar_q
    rw [← hhaar_q, hgauss]
    -- Expand `ψ(-u⁻¹ * N(x + r))`!
    have hphase : -(u⁻¹ : F) * Algebra.norm F (x + Quotient.out r) =
        -(u⁻¹ : F) * Algebra.norm F x +
        Algebra.trace F E ((x * (-(Units.map (algebraMap F E).toMonoidHom u)⁻¹ : Eˣ)) * σ (Quotient.out r)) +
        -(u⁻¹ : F) * Algebra.norm F (Quotient.out r) := by
      rw [hnorm_add, mul_add, mul_add]
      congr 1; congr 1
      have htr_smul : (-(u⁻¹ : F)) * Algebra.trace F E (x * σ (Quotient.out r)) =
          Algebra.trace F E ((-(u⁻¹ : F)) • (x * σ (Quotient.out r))) := by
        rw [map_smul, smul_eq_mul]
      rw [htr_smul]; congr 1
      rw [Algebra.smul_def]
      have huE : ((-(Units.map (algebraMap F E).toMonoidHom u)⁻¹ : Eˣ) : E) = algebraMap F E (-(u⁻¹ : F)) := by
        simp [map_neg, map_inv₀]
      rw [huE]; ring
    rw [hphase, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
    ring
  · simp [hM₀ _ hr_supp]

lemma unipOp_zero (σ : E ≃ₐ[F] E) (hfin : Module.finrank F E = 2) (hσ : σ ≠ AlgEquiv.refl)
    (hσ_inv : ∀ x, σ (σ x) = x)
    (hunram : ∀ x : Fˣ, valInt E (Units.map (algebraMap F E).toMonoidHom x) = valInt F x)
    (ψ : AddChar F ℂ) (hψ_triv : ∀ x : F, x ∈ memBall F 0 → ψ x = 1) :
    unipOp σ hfin hσ hσ_inv hunram ψ hψ_triv 0 = LinearMap.id := by
  ext φ x; simp [unipOp]

lemma unipOp_add (σ : E ≃ₐ[F] E) (hfin : Module.finrank F E = 2) (hσ : σ ≠ AlgEquiv.refl)
    (hσ_inv : ∀ x, σ (σ x) = x)
    (hunram : ∀ x : Fˣ, valInt E (Units.map (algebraMap F E).toMonoidHom x) = valInt F x)
    (ψ : AddChar F ℂ) (hψ_triv : ∀ x : F, x ∈ memBall F 0 → ψ x = 1) (b₁ b₂ : F) :
    unipOp σ hfin hσ hσ_inv hunram ψ hψ_triv b₁ ∘ₗ unipOp σ hfin hσ hσ_inv hunram ψ hψ_triv b₂ =
      unipOp σ hfin hσ hσ_inv hunram ψ hψ_triv (b₁ + b₂) := by
  ext φ x
  simp only [LinearMap.comp_apply, unipOp, LinearMap.coe_mk, AddHom.coe_mk, add_mul,
    AddChar.map_add_eq_mul, mul_assoc]

lemma torusOp_one (γ : Eˣ →* ℂˣ) : torusOp (E := E) γ 1 = LinearMap.id := by
  ext φ x
  simp [torusOp, absVal_one]

lemma torusOp_mul (γ : Eˣ →* ℂˣ) (a₁ a₂ : Eˣ) :
    torusOp (E := E) γ a₁ ∘ₗ torusOp (E := E) γ a₂ = torusOp (E := E) γ (a₁ * a₂) := by
  ext φ x
  simp only [LinearMap.comp_apply, torusOp, LinearMap.coe_mk, AddHom.coe_mk, map_mul,
    Units.val_mul, absVal_mul]
  rw [Real.mul_rpow (absVal_nonneg _) (absVal_nonneg _)]
  push_cast
  ring_nf

lemma torusOp_unipOp (σ : E ≃ₐ[F] E) (hfin : Module.finrank F E = 2) (hσ : σ ≠ AlgEquiv.refl)
    (hσ_inv : ∀ x, σ (σ x) = x)
    (hunram : ∀ x : Fˣ, valInt E (Units.map (algebraMap F E).toMonoidHom x) = valInt F x)
    (γ : Eˣ →* ℂˣ) (ψ : AddChar F ℂ) (hψ_triv : ∀ x : F, x ∈ memBall F 0 → ψ x = 1)
    (a : Eˣ) (b : F) :
    torusOp (E := E) γ a ∘ₗ unipOp σ hfin hσ hσ_inv hunram ψ hψ_triv b =
      unipOp σ hfin hσ hσ_inv hunram ψ hψ_triv (Algebra.norm F (a : E) * b) ∘ₗ torusOp (E := E) γ a := by
  ext φ x
  simp only [LinearMap.comp_apply, torusOp, unipOp, LinearMap.coe_mk, AddHom.coe_mk, map_mul]
  have hcomm : b * (Algebra.norm F x * Algebra.norm F (a : E)) =
      Algebra.norm F (a : E) * b * Algebra.norm F x := by ring
  rw [hcomm]; ring

lemma weylOp_weylOp (σ : E ≃ₐ[F] E) (hfin : Module.finrank F E = 2) (hσ : σ ≠ AlgEquiv.refl)
    (hσ_inv : ∀ x, σ (σ x) = x)
    (hunram : ∀ x : Fˣ, valInt E (Units.map (algebraMap F E).toMonoidHom x) = valInt F x)
    (γ : Eˣ →* ℂˣ) (hγ_unram : ∀ u : Eˣ, valInt E u = 0 → γ u = 1)
    (ψ : AddChar F ℂ) (hψ_triv : ∀ x : F, x ∈ memBall F 0 → ψ x = 1)
    (hψ_nontriv : ∃ x : Fˣ, valInt F x = -1 ∧ ψ (x : F) ≠ 1) :
    let W := weylOp σ hfin hσ hσ_inv hunram ψ hψ_triv hψ_nontriv
    W ∘ₗ W = torusOp (E := E) γ (-1) := by
  intro W; ext φ x
  change fourier F E σ ψ (fourier F E σ ψ φ.val) x =
    (γ (-1) : ℂ) * ((absVal E ((-1 : Eˣ) : E) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * φ.val (x * (-1 : E))
  rw [fourier_inversion σ hfin hσ hσ_inv hunram ψ hψ_triv hψ_nontriv φ.prop x]
  have hγ1 : γ (-1) = 1 := hγ_unram (-1) (by rw [valInt_neg, valInt_one])
  rw [hγ1, Units.val_one, Units.val_neg, Units.val_one, absVal_neg, absVal_one, Real.one_rpow]
  simp

lemma weylOp_torusOp (σ : E ≃ₐ[F] E) (hfin : Module.finrank F E = 2) (hσ : σ ≠ AlgEquiv.refl)
    (hσ_inv : ∀ x, σ (σ x) = x)
    (hunram : ∀ x : Fˣ, valInt E (Units.map (algebraMap F E).toMonoidHom x) = valInt F x)
    (γ : Eˣ →* ℂˣ) (hγ_unram : ∀ u : Eˣ, valInt E u = 0 → γ u = 1)
    (hγ_res : ∀ x : Fˣ, γ (Units.map (algebraMap F E).toMonoidHom x) = unramifiedQuadChar F x)
    (ψ : AddChar F ℂ) (hψ_triv : ∀ x : F, x ∈ memBall F 0 → ψ x = 1)
    (hψ_nontriv : ∃ x : Fˣ, valInt F x = -1 ∧ ψ (x : F) ≠ 1) (a : Eˣ) :
    let W := weylOp σ hfin hσ hσ_inv hunram ψ hψ_triv hψ_nontriv
    let T := torusOp (E := E) γ
    W ∘ₗ T a = T ((Units.map σ.toMonoidHom a)⁻¹) ∘ₗ W := by
  intro W T; ext φ x
  change haarInt E (fun y => ψ (Algebra.trace F E (x * σ y)) *
      ((γ a : ℂ) * ((absVal E (a : E) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * φ.val (y * (a : E)))) =
    (γ (Units.map σ.toMonoidHom a)⁻¹ : ℂ) *
      ((absVal E (((Units.map σ.toMonoidHom a)⁻¹ : Eˣ) : E) ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
      haarInt E (fun z => ψ (Algebra.trace F E ((x * ((Units.map σ.toMonoidHom a)⁻¹ : Eˣ)) * σ z)) * φ.val z)
  have hpull : (fun y => ψ (Algebra.trace F E (x * σ y)) *
      ((γ a : ℂ) * ((absVal E (a : E) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * φ.val (y * (a : E)))) =
      (fun y => ((γ a : ℂ) * ((absVal E (a : E) ^ (1 / 2 : ℝ) : ℝ) : ℂ)) *
        (ψ (Algebra.trace F E ((x * ((Units.map σ.toMonoidHom a)⁻¹ : Eˣ)) * σ (y * (a : E)))) * φ.val (y * (a : E)))) := by
    ext y
    have hmul : (x * ((Units.map σ.toMonoidHom a)⁻¹ : Eˣ)) * σ (y * (a : E)) = x * σ y := by
      simp only [Units.val_inv_eq_inv_val, Units.coe_map, MonoidHom.coe_coe, map_mul, map_inv₀]
      have hsa0 : σ (a : E) ≠ 0 := fun h => a.ne_zero (σ.injective (by simpa using h))
      change x * (σ (a : E))⁻¹ * (σ y * σ (a : E)) = x * σ y
      field_simp [hsa0]
    rw [hmul]; ring
  rw [hpull, haarInt_smul]
  have hS : (fun z => ψ (Algebra.trace F E ((x * ((Units.map σ.toMonoidHom a)⁻¹ : Eˣ)) * σ z)) * φ.val z) ∈
      SchwartzSpace E := by
    classical
    rcases φ.prop with ⟨⟨M, hM⟩, ⟨N, hN⟩⟩
    set x' := x * ((Units.map σ.toMonoidHom a)⁻¹ : Eˣ)
    let Mx : ℕ := if hx0 : x' = 0 then 0 else Int.toNat (-valInt E (Units.mk0 x' hx0))
    have hx_b : x' ∈ memBall E (-(Mx : ℤ)) := by
      intro hx0
      have h1 : (Mx : ℤ) = (Int.toNat (-valInt E (Units.mk0 x' hx0)) : ℤ) := by simp [Mx, hx0]
      linarith [Int.self_le_toNat (-valInt E (Units.mk0 x' hx0))]
    refine ⟨⟨M, fun z hz => by simp [hM z hz]⟩, ⟨max N Mx, fun z d hd => by
      have hdN : d ∈ memBall E (N : ℤ) := memBall_mono (by exact_mod_cast le_max_left N Mx) hd
      have hdM : d ∈ memBall E (Mx : ℤ) := memBall_mono (by exact_mod_cast le_max_right N Mx) hd
      simp only [map_add, mul_add, AddChar.map_add_eq_mul, hN z d hdN]
      have htr : Algebra.trace F E (x' * σ d) ∈ memBall F 0 := by
        apply trace_memBall σ hfin hσ hσ_inv hunram
        simpa using memBall_mul hx_b ((sigma_memBall σ hfin hσ hσ_inv hunram (Mx : ℤ) d).mpr hdM)
      rw [hψ_triv _ htr, mul_one]⟩⟩
  rw [haarInt_mul_right a hS, ← mul_assoc]
  congr 1
  have hγ_eq : (γ (Units.map σ.toMonoidHom a)⁻¹ : ℂ) = (γ a : ℂ) := by
    rw [gamma_eq_neg_one_pow hunram γ hγ_unram hγ_res, gamma_eq_neg_one_pow hunram γ hγ_unram hγ_res,
      valInt_inv, valInt_sigma σ hfin hσ hσ_inv hunram]
    simp only [Units.val_zpow_eq_zpow_val, Units.val_neg, Units.val_one]
    rw [zpow_neg, ← inv_zpow, inv_neg, inv_one]
  have habs_eq : ((absVal E (a : E) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * ((absVal E (a : E) : ℂ)⁻¹) =
      ((absVal E (((Units.map σ.toMonoidHom a)⁻¹ : Eˣ) : E) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
    have hpos : 0 < absVal E (a : E) := absVal_pos a.ne_zero
    have hreal : absVal E (a : E) ^ (1 / 2 : ℝ) * (absVal E (a : E))⁻¹ =
        absVal E (((Units.map σ.toMonoidHom a)⁻¹ : Eˣ) : E) ^ (1 / 2 : ℝ) := by
      have hval : (((Units.map σ.toMonoidHom a)⁻¹ : Eˣ) : E) = (σ (a : E))⁻¹ := by
        simp [Units.val_inv_eq_inv_val]
      rw [hval, absVal_inv,
        absVal_sigma σ hfin hσ hσ_inv hunram, Real.inv_rpow (le_of_lt hpos),
        ← Real.rpow_neg_one (absVal E (a : E)), ← Real.rpow_add hpos,
        ← Real.rpow_neg (le_of_lt hpos)]
      congr 1; norm_num
    exact_mod_cast hreal
  rw [← hγ_eq, mul_assoc, habs_eq]

/-- Bruhat-cell uniqueness for `B` and `B w N`. -/
lemma bruhat_cell1_inj (σ : E ≃ₐ[F] E) (hσ_inv : ∀ x, σ (σ x) = x) {u u' : F} {a a' : Eˣ}
    (h : unipElem σ u * torusElem σ hσ_inv a = unipElem σ u' * torusElem σ hσ_inv a') :
    u = u' ∧ a = a' := by
  have h00 := congr_fun (congr_fun (congrArg (fun g : U2 F E σ => g.val.val) h) 0) 0
  have h01 := congr_fun (congr_fun (congrArg (fun g : U2 F E σ => g.val.val) h) 0) 1
  simp [unipElem, torusElem, Matrix.mul_apply, Fin.sum_univ_two] at h00 h01
  have ha : a = a' := Units.ext h00
  subst ha
  have hsa : (σ (a : E))⁻¹ ≠ 0 := inv_ne_zero (fun h0 => a.ne_zero (σ.injective (by simpa using h0)))
  exact ⟨(algebraMap F E).injective (mul_right_cancel₀ hsa h01), rfl⟩

lemma bruhat_cell2_inj (σ : E ≃ₐ[F] E) (hσ_inv : ∀ x, σ (σ x) = x) {u₁ u₂ u₁' u₂' : F} {t t' : Eˣ}
    (h : unipElem σ u₁ * torusElem σ hσ_inv t * weylElem F E σ * unipElem σ u₂ =
      unipElem σ u₁' * torusElem σ hσ_inv t' * weylElem F E σ * unipElem σ u₂') :
    u₁ = u₁' ∧ t = t' ∧ u₂ = u₂' := by
  have h10 := congr_fun (congr_fun (congrArg (fun g : U2 F E σ => g.val.val) h) 1) 0
  have h00 := congr_fun (congr_fun (congrArg (fun g : U2 F E σ => g.val.val) h) 0) 0
  have h11 := congr_fun (congr_fun (congrArg (fun g : U2 F E σ => g.val.val) h) 1) 1
  simp [unipElem, torusElem, weylElem, Matrix.mul_apply, Fin.sum_univ_two] at h10 h00 h11
  have ht : t = t' := by
    apply Units.ext
    exact inv_inj.mp (σ.injective (by simpa [map_inv₀] using h10))
  subst ht
  have hst : (σ (t : E))⁻¹ ≠ 0 := inv_ne_zero (fun h0 => t.ne_zero (σ.injective (by simpa using h0)))
  have hu1 : u₁ = u₁' := (algebraMap F E).injective (mul_right_cancel₀ hst (neg_inj.mp (by simpa [neg_mul] using h00)))
  have hu2 : u₂ = u₂' := (algebraMap F E).injective (mul_left_cancel₀ hst (neg_inj.mp (by simpa [neg_mul] using h11)))
  exact ⟨hu1, rfl, hu2⟩

/-- Explicit Bruhat-formula operator `weilOp g : 𝒮(E) →ₗ[ℂ] 𝒮(E)`. -/
noncomputable def weilOp (σ : E ≃ₐ[F] E) (hfin : Module.finrank F E = 2) (hσ : σ ≠ AlgEquiv.refl)
    (hσ_inv : ∀ x, σ (σ x) = x)
    (hunram : ∀ x : Fˣ, valInt E (Units.map (algebraMap F E).toMonoidHom x) = valInt F x)
    (γ : Eˣ →* ℂˣ) (ψ : AddChar F ℂ) (hψ_triv : ∀ x : F, x ∈ memBall F 0 → ψ x = 1)
    (hψ_nontriv : ∃ x : Fˣ, valInt F x = -1 ∧ ψ (x : F) ≠ 1)
    (g : U2 F E σ) : SchwartzSpace E →ₗ[ℂ] SchwartzSpace E :=
  open Classical in
  let W := weylOp σ hfin hσ hσ_inv hunram ψ hψ_triv hψ_nontriv
  let N := unipOp σ hfin hσ hσ_inv hunram ψ hψ_triv
  let T := torusOp (E := E) γ
  if hc : g.val.val 1 0 = 0 then
    let h := (bruhat_decomp σ hfin hσ hσ_inv g).resolve_right (fun h => h.1 hc)
    let a := h.2.choose
    let u := h.2.choose_spec.choose
    N u ∘ₗ T a
  else
    let h := (bruhat_decomp σ hfin hσ hσ_inv g).resolve_left (fun h => hc h.1)
    let u₁ := h.2.choose
    let u₂ := h.2.choose_spec.choose
    let t := h.2.choose_spec.choose_spec.choose
    N u₁ ∘ₗ T t ∘ₗ W ∘ₗ N u₂

lemma weilOp_cell1 (σ : E ≃ₐ[F] E) (hfin : Module.finrank F E = 2) (hσ : σ ≠ AlgEquiv.refl)
    (hσ_inv : ∀ x, σ (σ x) = x)
    (hunram : ∀ x : Fˣ, valInt E (Units.map (algebraMap F E).toMonoidHom x) = valInt F x)
    (γ : Eˣ →* ℂˣ) (ψ : AddChar F ℂ) (hψ_triv : ∀ x : F, x ∈ memBall F 0 → ψ x = 1)
    (hψ_nontriv : ∃ x : Fˣ, valInt F x = -1 ∧ ψ (x : F) ≠ 1) (u : F) (a : Eˣ) :
    weilOp σ hfin hσ hσ_inv hunram γ ψ hψ_triv hψ_nontriv (unipElem σ u * torusElem σ hσ_inv a) =
      unipOp σ hfin hσ hσ_inv hunram ψ hψ_triv u ∘ₗ torusOp (E := E) γ a := by
  classical
  have hc : (unipElem σ u * torusElem σ hσ_inv a).val.val 1 0 = 0 := by
    simp [unipElem, torusElem, Matrix.mul_apply, Fin.sum_univ_two]
  unfold weilOp
  rw [dif_pos hc]
  dsimp only
  set h := (bruhat_decomp σ hfin hσ hσ_inv (unipElem σ u * torusElem σ hσ_inv a)).resolve_right (fun h => h.1 hc)
  have heq : unipElem σ u * torusElem σ hσ_inv a =
      unipElem σ h.2.choose_spec.choose * torusElem σ hσ_inv h.2.choose := h.2.choose_spec.choose_spec
  rcases bruhat_cell1_inj σ hσ_inv heq with ⟨hu, ha⟩
  rw [← hu, ← ha]

lemma weilOp_cell2 (σ : E ≃ₐ[F] E) (hfin : Module.finrank F E = 2) (hσ : σ ≠ AlgEquiv.refl)
    (hσ_inv : ∀ x, σ (σ x) = x)
    (hunram : ∀ x : Fˣ, valInt E (Units.map (algebraMap F E).toMonoidHom x) = valInt F x)
    (γ : Eˣ →* ℂˣ) (ψ : AddChar F ℂ) (hψ_triv : ∀ x : F, x ∈ memBall F 0 → ψ x = 1)
    (hψ_nontriv : ∃ x : Fˣ, valInt F x = -1 ∧ ψ (x : F) ≠ 1) (u₁ u₂ : F) (t : Eˣ) :
    weilOp σ hfin hσ hσ_inv hunram γ ψ hψ_triv hψ_nontriv
      (unipElem σ u₁ * torusElem σ hσ_inv t * weylElem F E σ * unipElem σ u₂) =
      unipOp σ hfin hσ hσ_inv hunram ψ hψ_triv u₁ ∘ₗ torusOp (E := E) γ t ∘ₗ
        weylOp σ hfin hσ hσ_inv hunram ψ hψ_triv hψ_nontriv ∘ₗ
        unipOp σ hfin hσ hσ_inv hunram ψ hψ_triv u₂ := by
  classical
  have hc : (unipElem σ u₁ * torusElem σ hσ_inv t * weylElem F E σ * unipElem σ u₂).val.val 1 0 ≠ 0 := by
    simp [unipElem, torusElem, weylElem, Matrix.mul_apply, Fin.sum_univ_two]
  unfold weilOp
  rw [dif_neg hc]
  dsimp only
  set h := (bruhat_decomp σ hfin hσ hσ_inv _).resolve_left (fun h => hc h.1)
  have heq : unipElem σ u₁ * torusElem σ hσ_inv t * weylElem F E σ * unipElem σ u₂ =
      unipElem σ h.2.choose * torusElem σ hσ_inv h.2.choose_spec.choose_spec.choose *
        weylElem F E σ * unipElem σ h.2.choose_spec.choose := h.2.choose_spec.choose_spec.choose_spec
  rcases bruhat_cell2_inj σ hσ_inv heq with ⟨hu1, ht, hu2⟩
  change unipOp σ hfin hσ hσ_inv hunram ψ hψ_triv h.2.choose ∘ₗ
      torusOp (E := E) γ h.2.choose_spec.choose_spec.choose ∘ₗ
      weylOp σ hfin hσ hσ_inv hunram ψ hψ_triv hψ_nontriv ∘ₗ
      unipOp σ hfin hσ hσ_inv hunram ψ hψ_triv h.2.choose_spec.choose = _
  congr 1
  · exact congrArg _ hu1.symm
  · congr 1
    · exact congrArg _ ht.symm
    · congr 1
      exact congrArg _ hu2.symm

/-- Group-level generator relations in `U(W₂)`. -/
lemma unipElem_zero (σ : E ≃ₐ[F] E) : unipElem σ (0 : F) = 1 := by
  apply Subtype.ext; apply Units.ext; ext i j
  fin_cases i <;> fin_cases j <;> simp [unipElem]

lemma unipElem_add (σ : E ≃ₐ[F] E) (b₁ b₂ : F) :
    unipElem σ b₁ * unipElem σ b₂ = unipElem σ (b₁ + b₂) := by
  apply Subtype.ext; apply Units.ext; ext i j
  fin_cases i <;> fin_cases j <;> simp [unipElem, Matrix.mul_apply, Fin.sum_univ_two, map_add, add_comm]

lemma torusElem_one (σ : E ≃ₐ[F] E) (hσ_inv : ∀ x, σ (σ x) = x) :
    torusElem σ hσ_inv 1 = 1 := by
  apply Subtype.ext; apply Units.ext; ext i j
  fin_cases i <;> fin_cases j <;> simp [torusElem]

lemma torusElem_mul (σ : E ≃ₐ[F] E) (hσ_inv : ∀ x, σ (σ x) = x) (a₁ a₂ : Eˣ) :
    torusElem σ hσ_inv a₁ * torusElem σ hσ_inv a₂ = torusElem σ hσ_inv (a₁ * a₂) := by
  apply Subtype.ext; apply Units.ext; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [torusElem, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

lemma torusElem_unipElem (σ : E ≃ₐ[F] E) (hfin : Module.finrank F E = 2) (hσ : σ ≠ AlgEquiv.refl)
    (hσ_inv : ∀ x, σ (σ x) = x) (a : Eˣ) (b : F) :
    torusElem σ hσ_inv a * unipElem σ b =
      unipElem σ (Algebra.norm F (a : E) * b) * torusElem σ hσ_inv a := by
  apply Subtype.ext; apply Units.ext; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [unipElem, torusElem, Matrix.mul_apply, Fin.sum_univ_two]
  rw [algebraMap_norm_eq σ hfin hσ hσ_inv]
  have hsa : σ (a : E) * (σ (a : E))⁻¹ = 1 := mul_inv_cancel₀ (fun h => a.ne_zero (σ.injective (by simpa using h)))
  linear_combination ((a : E) * algebraMap F E b) * hsa.symm

lemma weylElem_weylElem (σ : E ≃ₐ[F] E) (hσ_inv : ∀ x, σ (σ x) = x) :
    weylElem F E σ * weylElem F E σ = torusElem σ hσ_inv (-1) := by
  apply Subtype.ext; apply Units.ext; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [weylElem, torusElem, Matrix.mul_apply, Fin.sum_univ_two]

lemma weylElem_torusElem (σ : E ≃ₐ[F] E) (hσ_inv : ∀ x, σ (σ x) = x) (a : Eˣ) :
    weylElem F E σ * torusElem σ hσ_inv a =
      torusElem σ hσ_inv ((Units.map σ.toMonoidHom a)⁻¹) * weylElem F E σ := by
  apply Subtype.ext; apply Units.ext; ext i j
  have h1 : (((Units.map σ.toMonoidHom a)⁻¹ : Eˣ) : E) = σ (a⁻¹ : E) := by simp [map_inv₀]
  have h2 : σ ((((Units.map σ.toMonoidHom a)⁻¹ : Eˣ)⁻¹ : E)) = (a : E) := by
    simp [hσ_inv]
  fin_cases i <;> fin_cases j <;>
    simp [weylElem, torusElem, Matrix.mul_apply, Fin.sum_univ_two, h1, h2, hσ_inv]

lemma weylElem_unipElem_weylElem (σ : E ≃ₐ[F] E) (hσ_inv : ∀ x, σ (σ x) = x) (u : Fˣ) :
    weylElem F E σ * unipElem σ (u : F) * weylElem F E σ =
      unipElem σ (-(u⁻¹ : F)) * torusElem σ hσ_inv (-(Units.map (algebraMap F E).toMonoidHom u)⁻¹) *
        weylElem F E σ * unipElem σ (-(u⁻¹ : F)) := by
  apply Subtype.ext; apply Units.ext; ext i j
  have ht : ((-(Units.map (algebraMap F E).toMonoidHom u)⁻¹ : Eˣ) : E) = -algebraMap F E (u⁻¹ : F) := by
    simp
  have hst : (σ (-(Units.map (algebraMap F E).toMonoidHom u)⁻¹ : E))⁻¹ = -algebraMap F E (u : F) := by
    have : (-(Units.map (algebraMap F E).toMonoidHom u)⁻¹ : E) = -algebraMap F E (u⁻¹ : F) := by simp
    rw [this, map_neg, σ.commutes, inv_neg, ← map_inv₀, inv_inv]
  have hu_ne : algebraMap F E (u : F) ≠ 0 := (map_ne_zero_iff _ (algebraMap F E).injective).mpr u.ne_zero
  fin_cases i <;> fin_cases j <;>
    simp [unipElem, torusElem, weylElem, Matrix.mul_apply, Fin.sum_univ_two, hst, σ.commutes, map_inv₀] <;>
    (try simp only [Algebra.smul_def]) <;> (try field_simp [hu_ne]) <;> ring

/-- `weilOp` is a genuine group representation `U(W₂) →* End(𝒮(E))`! -/
noncomputable def weilRep (σ : E ≃ₐ[F] E) (hfin : Module.finrank F E = 2) (hσ : σ ≠ AlgEquiv.refl)
    (hσ_inv : ∀ x, σ (σ x) = x)
    (hunram : ∀ x : Fˣ, valInt E (Units.map (algebraMap F E).toMonoidHom x) = valInt F x)
    (γ : Eˣ →* ℂˣ) (hγ_unram : ∀ u : Eˣ, valInt E u = 0 → γ u = 1)
    (hγ_res : ∀ x : Fˣ, γ (Units.map (algebraMap F E).toMonoidHom x) = unramifiedQuadChar F x)
    (ψ : AddChar F ℂ) (hψ_triv : ∀ x : F, x ∈ memBall F 0 → ψ x = 1)
    (hψ_nontriv : ∃ x : Fˣ, valInt F x = -1 ∧ ψ (x : F) ≠ 1) :
    Representation ℂ (U2 F E σ) (SchwartzSpace E) where
  toFun := weilOp σ hfin hσ hσ_inv hunram γ ψ hψ_triv hψ_nontriv
  map_one' := by
    have h1 : (1 : U2 F E σ) = unipElem σ 0 * torusElem σ hσ_inv 1 := by
      rw [unipElem_zero, torusElem_one, mul_one]
    rw [h1, weilOp_cell1, unipOp_zero, torusOp_one, LinearMap.id_comp]; rfl
  map_mul' g₁ g₂ := by
    let op := weilOp σ hfin hσ hσ_inv hunram γ ψ hψ_triv hψ_nontriv
    let N := unipOp σ hfin hσ hσ_inv hunram ψ hψ_triv
    let T := torusOp (E := E) γ
    let W := weylOp σ hfin hσ hσ_inv hunram ψ hψ_triv hψ_nontriv
    have hcell1 : ∀ (u : F) (a : Eˣ), op (unipElem σ u * torusElem σ hσ_inv a) = N u ∘ₗ T a :=
      weilOp_cell1 σ hfin hσ hσ_inv hunram γ ψ hψ_triv hψ_nontriv
    have hcell2 : ∀ (u₁ u₂ : F) (t : Eˣ),
        op (unipElem σ u₁ * torusElem σ hσ_inv t * weylElem F E σ * unipElem σ u₂) =
          N u₁ ∘ₗ T t ∘ₗ W ∘ₗ N u₂ :=
      weilOp_cell2 σ hfin hσ hσ_inv hunram γ ψ hψ_triv hψ_nontriv
    have hN0 : N 0 = LinearMap.id := unipOp_zero σ hfin hσ hσ_inv hunram ψ hψ_triv
    have hN_add : ∀ b₁ b₂, N b₁ ∘ₗ N b₂ = N (b₁ + b₂) :=
      unipOp_add σ hfin hσ hσ_inv hunram ψ hψ_triv
    have hT_mul : ∀ a₁ a₂, T a₁ ∘ₗ T a₂ = T (a₁ * a₂) := torusOp_mul γ
    have hT_N : ∀ a b, T a ∘ₗ N b = N (Algebra.norm F (a : E) * b) ∘ₗ T a :=
      torusOp_unipOp σ hfin hσ hσ_inv hunram γ ψ hψ_triv
    have hW_T : ∀ a, W ∘ₗ T a = T (Units.map σ.toMonoidHom a)⁻¹ ∘ₗ W :=
      weylOp_torusOp σ hfin hσ hσ_inv hunram γ hγ_unram hγ_res ψ hψ_triv hψ_nontriv
    have hW_W : W ∘ₗ W = T (-1) :=
      weylOp_weylOp σ hfin hσ hσ_inv hunram γ hγ_unram ψ hψ_triv hψ_nontriv
    -- Left multiplication by `unipElem b`, `torusElem r`, and `weylElem`:
    have hleft_N : ∀ (b : F) (g : U2 F E σ), op (unipElem σ b * g) = N b ∘ₗ op g := by
      intro b g
      rcases bruhat_decomp σ hfin hσ hσ_inv g with ⟨_, a, u, rfl⟩ | ⟨_, u₁, u₂, t, rfl⟩
      · rw [← mul_assoc, unipElem_add, hcell1, hcell1, ← LinearMap.comp_assoc, hN_add]
      · rw [show unipElem σ b * (unipElem σ u₁ * torusElem σ hσ_inv t * weylElem F E σ * unipElem σ u₂) =
            unipElem σ (b + u₁) * torusElem σ hσ_inv t * weylElem F E σ * unipElem σ u₂ by
              rw [← unipElem_add]; group,
          hcell2, hcell2, ← hN_add, LinearMap.comp_assoc]
    have hleft_T : ∀ (r : Eˣ) (g : U2 F E σ), op (torusElem σ hσ_inv r * g) = T r ∘ₗ op g := by
      intro r g
      rcases bruhat_decomp σ hfin hσ hσ_inv g with ⟨_, a, u, rfl⟩ | ⟨_, u₁, u₂, t, rfl⟩
      · rw [← mul_assoc, torusElem_unipElem σ hfin hσ hσ_inv, mul_assoc, torusElem_mul,
          hcell1, hcell1, ← LinearMap.comp_assoc, hT_N, LinearMap.comp_assoc, hT_mul]
      · rw [show torusElem σ hσ_inv r * (unipElem σ u₁ * torusElem σ hσ_inv t * weylElem F E σ * unipElem σ u₂) =
            unipElem σ (Algebra.norm F (r : E) * u₁) * torusElem σ hσ_inv (r * t) * weylElem F E σ * unipElem σ u₂ by
              rw [← torusElem_mul, ← mul_assoc (unipElem σ _), ← torusElem_unipElem σ hfin hσ hσ_inv]; group,
          hcell2, hcell2, ← hT_mul]
        have h1 : N (Algebra.norm F (r : E) * u₁) ∘ₗ T r = T r ∘ₗ N u₁ := (hT_N r u₁).symm
        simp only [← LinearMap.comp_assoc, h1]
    have hleft_W : ∀ (g : U2 F E σ), op (weylElem F E σ * g) = W ∘ₗ op g := by
      intro g
      rcases bruhat_decomp σ hfin hσ hσ_inv g with ⟨_, a, u, rfl⟩ | ⟨_, u₁, u₂, t, rfl⟩
      · -- `w * (n(u) * m(a)) = m(σ(a)⁻¹) * w * n(N(a)⁻¹ * u)`!
        have hna0 : Algebra.norm F (a : E) ≠ 0 := by
          intro h0; have h1 := algebraMap_norm_eq σ hfin hσ hσ_inv (a : E)
          rw [h0, map_zero] at h1
          rcases mul_eq_zero.mp h1.symm with h2 | h2
          · exact a.ne_zero h2
          · exact a.ne_zero (σ.injective (by simp [h2]))
        have hmove : unipElem σ u * torusElem σ hσ_inv a =
            torusElem σ hσ_inv a * unipElem σ ((Algebra.norm F (a : E))⁻¹ * u) := by
          rw [torusElem_unipElem σ hfin hσ hσ_inv, ← mul_assoc, mul_inv_cancel₀ hna0, one_mul]
        have hmove_op : N u ∘ₗ T a = T a ∘ₗ N ((Algebra.norm F (a : E))⁻¹ * u) := by
          rw [hT_N, ← mul_assoc, mul_inv_cancel₀ hna0, one_mul]
        rw [hcell1, hmove, ← mul_assoc, weylElem_torusElem,
          show torusElem σ hσ_inv (Units.map σ.toMonoidHom a)⁻¹ * weylElem F E σ *
              unipElem σ ((Algebra.norm F (a : E))⁻¹ * u) =
            unipElem σ 0 * torusElem σ hσ_inv (Units.map σ.toMonoidHom a)⁻¹ * weylElem F E σ *
              unipElem σ ((Algebra.norm F (a : E))⁻¹ * u) by rw [unipElem_zero, one_mul],
          hcell2, hN0, LinearMap.id_comp, hmove_op, ← LinearMap.comp_assoc, ← hW_T,
          LinearMap.comp_assoc]
      · by_cases hu1 : u₁ = 0
        · subst hu1
          rw [hcell2, unipElem_zero, one_mul, hN0, LinearMap.id_comp]
          rw [show weylElem F E σ * (torusElem σ hσ_inv t * weylElem F E σ * unipElem σ u₂) =
              unipElem σ (Algebra.norm F ((-(Units.map σ.toMonoidHom t)⁻¹ : Eˣ) : E) * u₂) *
                torusElem σ hσ_inv (-(Units.map σ.toMonoidHom t)⁻¹) by
                rw [← torusElem_unipElem σ hfin hσ hσ_inv, ← mul_assoc (weylElem F E σ),
                  ← mul_assoc (weylElem F E σ), weylElem_torusElem, mul_assoc (torusElem σ hσ_inv _),
                  weylElem_weylElem σ hσ_inv, torusElem_mul]
                congr 2; ext; simp,
            hcell1]
          calc N (Algebra.norm F ((-(Units.map σ.toMonoidHom t)⁻¹ : Eˣ) : E) * u₂) ∘ₗ
                T (-(Units.map σ.toMonoidHom t)⁻¹)
              = T (-(Units.map σ.toMonoidHom t)⁻¹) ∘ₗ N u₂ := (hT_N _ _).symm
            _ = (T (Units.map σ.toMonoidHom t)⁻¹ ∘ₗ T (-1)) ∘ₗ N u₂ := by
                rw [hT_mul, show (Units.map σ.toMonoidHom t)⁻¹ * (-1) = -(Units.map σ.toMonoidHom t)⁻¹ by ext; simp]
            _ = (T (Units.map σ.toMonoidHom t)⁻¹ ∘ₗ (W ∘ₗ W)) ∘ₗ N u₂ := by rw [hW_W]
            _ = ((T (Units.map σ.toMonoidHom t)⁻¹ ∘ₗ W) ∘ₗ W) ∘ₗ N u₂ := by simp only [LinearMap.comp_assoc]
            _ = W ∘ₗ T t ∘ₗ W ∘ₗ N u₂ := by rw [← hW_T]; simp only [LinearMap.comp_assoc]
        · let u₁U : Fˣ := Units.mk0 u₁ hu1
          have hnt0 : Algebra.norm F (t : E) ≠ 0 := by
            intro h0; have h1 := algebraMap_norm_eq σ hfin hσ hσ_inv (t : E)
            rw [h0, map_zero] at h1
            rcases mul_eq_zero.mp h1.symm with h2 | h2
            · exact t.ne_zero h2
            · exact t.ne_zero (σ.injective (by simp [h2]))
          have hst_inv : (Units.map σ.toMonoidHom (Units.map σ.toMonoidHom t)⁻¹)⁻¹ = t := by
            ext; simp [hσ_inv]
          have hnorm_st : Algebra.norm F (((Units.map σ.toMonoidHom t)⁻¹ : Eˣ) : E) = (Algebra.norm F (t : E))⁻¹ := by
            apply (algebraMap F E).injective
            rw [algebraMap_norm_eq σ hfin hσ hσ_inv, map_inv₀, algebraMap_norm_eq σ hfin hσ hσ_inv]
            simp [hσ_inv, mul_comm]
          have htm_w : torusElem σ hσ_inv t * weylElem F E σ =
              weylElem F E σ * torusElem σ hσ_inv (Units.map σ.toMonoidHom t)⁻¹ := by
            rw [weylElem_torusElem, hst_inv]
          have htm_w_op : T t ∘ₗ W = W ∘ₗ T (Units.map σ.toMonoidHom t)⁻¹ := by
            rw [weylOp_torusOp σ hfin hσ hσ_inv hunram γ hγ_unram hγ_res ψ hψ_triv hψ_nontriv, hst_inv]
          have hmove_grp :
              weylElem F E σ * (unipElem σ u₁ * torusElem σ hσ_inv t * weylElem F E σ * unipElem σ u₂) =
              unipElem σ (-(u₁U⁻¹ : F)) *
                torusElem σ hσ_inv (-(Units.map (algebraMap F E).toMonoidHom u₁U)⁻¹ * t) *
                weylElem F E σ *
                unipElem σ (Algebra.norm F (t : E) * (-(u₁U⁻¹ : F)) + u₂) := by
            calc weylElem F E σ * (unipElem σ u₁ * torusElem σ hσ_inv t * weylElem F E σ * unipElem σ u₂)
                = (weylElem F E σ * unipElem σ (u₁U : F) * weylElem F E σ) *
                    torusElem σ hσ_inv (Units.map σ.toMonoidHom t)⁻¹ * unipElem σ u₂ := by
                  have h1 : unipElem σ u₁ * torusElem σ hσ_inv t * weylElem F E σ =
                      unipElem σ u₁ * (weylElem F E σ * torusElem σ hσ_inv (Units.map σ.toMonoidHom t)⁻¹) := by
                    rw [mul_assoc, htm_w]
                  rw [h1]; simp only [u₁U, Units.val_mk0]; group
              _ = unipElem σ (-(u₁U⁻¹ : F)) *
                    torusElem σ hσ_inv (-(Units.map (algebraMap F E).toMonoidHom u₁U)⁻¹) *
                    weylElem F E σ * (unipElem σ (-(u₁U⁻¹ : F)) *
                    torusElem σ hσ_inv (Units.map σ.toMonoidHom t)⁻¹) * unipElem σ u₂ := by
                  rw [weylElem_unipElem_weylElem σ hσ_inv u₁U]; group
              _ = unipElem σ (-(u₁U⁻¹ : F)) *
                    torusElem σ hσ_inv (-(Units.map (algebraMap F E).toMonoidHom u₁U)⁻¹) *
                    (weylElem F E σ * torusElem σ hσ_inv (Units.map σ.toMonoidHom t)⁻¹) *
                    (unipElem σ (Algebra.norm F (t : E) * (-(u₁U⁻¹ : F))) * unipElem σ u₂) := by
                  have hm : unipElem σ (-(u₁U⁻¹ : F)) * torusElem σ hσ_inv (Units.map σ.toMonoidHom t)⁻¹ =
                      torusElem σ hσ_inv (Units.map σ.toMonoidHom t)⁻¹ *
                        unipElem σ (Algebra.norm F (t : E) * (-(u₁U⁻¹ : F))) := by
                    rw [torusElem_unipElem σ hfin hσ hσ_inv, hnorm_st, ← mul_assoc, inv_mul_cancel₀ hnt0, one_mul]
                  rw [hm]; group
              _ = _ := by
                  rw [weylElem_torusElem, hst_inv, unipElem_add, ← torusElem_mul]; group
          rw [hmove_grp, hcell2, hcell2]
          have hm_op : N (-(u₁U⁻¹ : F)) ∘ₗ T (Units.map σ.toMonoidHom t)⁻¹ =
              T (Units.map σ.toMonoidHom t)⁻¹ ∘ₗ N (Algebra.norm F (t : E) * (-(u₁U⁻¹ : F))) := by
            rw [hT_N, hnorm_st, ← mul_assoc, inv_mul_cancel₀ hnt0, one_mul]
          calc N (-(u₁U⁻¹ : F)) ∘ₗ T (-(Units.map (algebraMap F E).toMonoidHom u₁U)⁻¹ * t) ∘ₗ
                W ∘ₗ N (Algebra.norm F (t : E) * -(u₁U⁻¹ : F) + u₂)
              = N (-(u₁U⁻¹ : F)) ∘ₗ T (-(Units.map (algebraMap F E).toMonoidHom u₁U)⁻¹) ∘ₗ
                (T t ∘ₗ W) ∘ₗ N (Algebra.norm F (t : E) * -(u₁U⁻¹ : F)) ∘ₗ N u₂ := by
                rw [← hT_mul, ← hN_add]; simp only [LinearMap.comp_assoc]
            _ = N (-(u₁U⁻¹ : F)) ∘ₗ T (-(Units.map (algebraMap F E).toMonoidHom u₁U)⁻¹) ∘ₗ
                W ∘ₗ (T (Units.map σ.toMonoidHom t)⁻¹ ∘ₗ N (Algebra.norm F (t : E) * -(u₁U⁻¹ : F))) ∘ₗ N u₂ := by
                rw [htm_w_op]; simp only [LinearMap.comp_assoc]
            _ = (N (-(u₁U⁻¹ : F)) ∘ₗ T (-(Units.map (algebraMap F E).toMonoidHom u₁U)⁻¹) ∘ₗ
                W ∘ₗ N (-(u₁U⁻¹ : F))) ∘ₗ T (Units.map σ.toMonoidHom t)⁻¹ ∘ₗ N u₂ := by
                rw [← hm_op]; simp only [LinearMap.comp_assoc]
            _ = (W ∘ₗ N (u₁U : F) ∘ₗ W) ∘ₗ T (Units.map σ.toMonoidHom t)⁻¹ ∘ₗ N u₂ := by
                rw [← weyl_unip_weyl σ hfin hσ hσ_inv hunram γ hγ_unram hγ_res ψ hψ_triv hψ_nontriv u₁U]
            _ = W ∘ₗ N u₁ ∘ₗ T t ∘ₗ W ∘ₗ N u₂ := by
                simp only [u₁U, Units.val_mk0, LinearMap.comp_assoc]
                congr 1; congr 1
                rw [← LinearMap.comp_assoc, ← htm_w_op, LinearMap.comp_assoc]
    -- Now combine `hleft_N`, `hleft_T`, `hleft_W` via `bruhat_decomp` of `g₁`!
    rcases bruhat_decomp σ hfin hσ hσ_inv g₁ with ⟨_, a, u, rfl⟩ | ⟨_, u₁, u₂, t, rfl⟩
    · change op (unipElem σ u * torusElem σ hσ_inv a * g₂) =
        op (unipElem σ u * torusElem σ hσ_inv a) ∘ₗ op g₂
      rw [mul_assoc, hleft_N, hleft_T, hcell1, LinearMap.comp_assoc]
    · change op (unipElem σ u₁ * torusElem σ hσ_inv t * weylElem F E σ * unipElem σ u₂ * g₂) =
        op (unipElem σ u₁ * torusElem σ hσ_inv t * weylElem F E σ * unipElem σ u₂) ∘ₗ op g₂
      rw [show unipElem σ u₁ * torusElem σ hσ_inv t * weylElem F E σ * unipElem σ u₂ * g₂ =
          unipElem σ u₁ * (torusElem σ hσ_inv t * (weylElem F E σ * (unipElem σ u₂ * g₂))) by group,
        hleft_N, hleft_T, hleft_W, hleft_N, hcell2]
      simp only [LinearMap.comp_assoc]

lemma weilRep_isWeilRep (σ : E ≃ₐ[F] E) (hfin : Module.finrank F E = 2) (hσ : σ ≠ AlgEquiv.refl)
    (hσ_inv : ∀ x, σ (σ x) = x)
    (hunram : ∀ x : Fˣ, valInt E (Units.map (algebraMap F E).toMonoidHom x) = valInt F x)
    (γ : Eˣ →* ℂˣ) (hγ_unram : ∀ u : Eˣ, valInt E u = 0 → γ u = 1)
    (hγ_res : ∀ x : Fˣ, γ (Units.map (algebraMap F E).toMonoidHom x) = unramifiedQuadChar F x)
    (ψ : AddChar F ℂ) (hψ_triv : ∀ x : F, x ∈ memBall F 0 → ψ x = 1)
    (hψ_nontriv : ∃ x : Fˣ, valInt F x = -1 ∧ ψ (x : F) ≠ 1) :
    IsWeilRep F E σ hσ_inv γ ψ
      (weilRep σ hfin hσ hσ_inv hunram γ hγ_unram hγ_res ψ hψ_triv hψ_nontriv) := by
  refine ⟨fun a φ x => ?_, fun b φ x => ?_, fun φ x => ?_⟩
  · have h1 : torusElem σ hσ_inv a = unipElem σ 0 * torusElem σ hσ_inv a := by
      rw [unipElem_zero, one_mul]
    change (weilOp σ hfin hσ hσ_inv hunram γ ψ hψ_triv hψ_nontriv (torusElem σ hσ_inv a) φ).val x = _
    rw [h1, weilOp_cell1, unipOp_zero, LinearMap.id_comp]; rfl
  · have h1 : unipElem σ b = unipElem σ b * torusElem σ hσ_inv 1 := by
      rw [torusElem_one, mul_one]
    change (weilOp σ hfin hσ hσ_inv hunram γ ψ hψ_triv hψ_nontriv (unipElem σ b) φ).val x = _
    rw [h1, weilOp_cell1, torusOp_one, LinearMap.comp_id]; rfl
  · have h1 : weylElem F E σ = unipElem σ 0 * torusElem σ hσ_inv 1 * weylElem F E σ * unipElem σ 0 := by
      rw [unipElem_zero, torusElem_one, one_mul, one_mul, mul_one]
    change (weilOp σ hfin hσ hσ_inv hunram γ ψ hψ_triv hψ_nontriv (weylElem F E σ) φ).val x = _
    rw [h1, weilOp_cell2, unipOp_zero, torusOp_one, LinearMap.id_comp, LinearMap.id_comp, LinearMap.comp_id]
    rfl

end WeilConstruction

/-! ### Section 5: Unramified constituents, `K`-averaging, and the intertwiner `Ω → Ind` -/

section UnramifiedConstituent

variable {F E : Type*} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E]

lemma algebraMap_memBall_iff
    (hunram : ∀ x : Fˣ, valInt E (Units.map (algebraMap F E).toMonoidHom x) = valInt F x)
    (n : ℤ) (b : F) :
    algebraMap F E b ∈ memBall E n ↔ b ∈ memBall F n := by
  constructor
  · intro h hb0
    have hbE : algebraMap F E b ≠ 0 := (map_ne_zero_iff _ (algebraMap F E).injective).mpr hb0
    have hmk : Units.mk0 (algebraMap F E b) hbE =
        Units.map (algebraMap F E).toMonoidHom (Units.mk0 b hb0) := by ext; rfl
    have := h hbE
    rwa [hmk, hunram] at this
  · intro h hbE
    have hb0 : b ≠ 0 := fun h0 => hbE (by simp [h0])
    have hmk : Units.mk0 (algebraMap F E b) hbE =
        Units.map (algebraMap F E).toMonoidHom (Units.mk0 b hb0) := by ext; rfl
    rw [hmk, hunram]
    exact h hb0

lemma weylElem_mem_maxCompact (σ : E ≃ₐ[F] E) : weylElem F E σ ∈ maxCompact F E σ := by
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [weylElem, memBall, valInt] <;> exact le_refl _
  · fin_cases i <;> fin_cases j <;> simp [weylElem, memBall, valInt] <;> exact le_refl _

lemma unipElem_mem_maxCompact (σ : E ≃ₐ[F] E)
    (hunram : ∀ x : Fˣ, valInt E (Units.map (algebraMap F E).toMonoidHom x) = valInt F x)
    {b : F} (hb : b ∈ memBall F 0) : unipElem σ b ∈ maxCompact F E σ := by
  have hbE : algebraMap F E b ∈ memBall E 0 := (algebraMap_memBall_iff hunram 0 b).mpr hb
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · fin_cases i <;> fin_cases j
    · simp [unipElem, memBall, valInt]; exact le_refl _
    · simpa [unipElem] using hbE
    · simp [unipElem]
    · simp [unipElem, memBall, valInt]; exact le_refl _
  · fin_cases i <;> fin_cases j
    · simp [unipElem, memBall, valInt]; exact le_refl _
    · simpa [unipElem] using (memBall E 0).neg_mem hbE
    · simp [unipElem]
    · simp [unipElem, memBall, valInt]; exact le_refl _

lemma torusElem_mem_maxCompact (σ : E ≃ₐ[F] E) (hfin : Module.finrank F E = 2)
    (hσ : σ ≠ AlgEquiv.refl) (hσ_inv : ∀ x, σ (σ x) = x)
    (hunram : ∀ x : Fˣ, valInt E (Units.map (algebraMap F E).toMonoidHom x) = valInt F x)
    {a : Eˣ} (ha : valInt E a = 0) : torusElem σ hσ_inv a ∈ maxCompact F E σ := by
  have ha0 : (a : E) ∈ memBall E 0 := fun h0 => by
    have : Units.mk0 (a : E) h0 = a := by ext; rfl
    rw [this, ha]
  have hai0 : (a⁻¹ : E) ∈ memBall E 0 := fun h0 => by
    have : Units.mk0 (a⁻¹ : E) h0 = a⁻¹ := by ext; simp
    rw [this, valInt_inv, ha]; norm_num
  have hsa0 : σ (a : E) ∈ memBall E 0 := (sigma_memBall σ hfin hσ hσ_inv hunram 0 _).mpr ha0
  have hsai0 : σ (a⁻¹ : E) ∈ memBall E 0 := (sigma_memBall σ hfin hσ hσ_inv hunram 0 _).mpr hai0
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · fin_cases i <;> fin_cases j
    · simpa [torusElem] using ha0
    · simp [torusElem]
    · simp [torusElem]
    · simpa [torusElem] using hsai0
  · fin_cases i <;> fin_cases j
    · simpa [torusElem] using hai0
    · simp [torusElem]
    · simp [torusElem]
    · simpa [torusElem] using hsa0

lemma lower_unip_matrix (σ : E ≃ₐ[F] E) (c : F) :
    (weylElem F E σ * unipElem σ c * (weylElem F E σ)⁻¹).val.val =
      !![1, 0; -algebraMap F E c, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [weylElem, unipElem, Matrix.mul_apply, Fin.sum_univ_two]

/-- Factorization of `k ∈ U2` with `k₀₀ ≠ 0` into `w n(c) w⁻¹ m(a) n(u)`. -/
lemma lower_upper_factor (σ : E ≃ₐ[F] E) (hfin : Module.finrank F E = 2) (hσ : σ ≠ AlgEquiv.refl)
    (hσ_inv : ∀ x, σ (σ x) = x) (k : U2 F E σ) (hk00 : k.val.val 0 0 ≠ 0) :
    ∃ (c u : F),
      algebraMap F E c = -(k.val.val 1 0 * (k.val.val 0 0)⁻¹) ∧
      algebraMap F E u = (k.val.val 0 0)⁻¹ * k.val.val 0 1 ∧
      k = weylElem F E σ * unipElem σ c * (weylElem F E σ)⁻¹ *
        torusElem σ hσ_inv (Units.mk0 (k.val.val 0 0) hk00) * unipElem σ u := by
  have hrel := u2_relations σ hσ_inv k
  set a := k.val.val 0 0
  set b := k.val.val 0 1
  set c₀ := k.val.val 1 0
  set d := k.val.val 1 1
  rcases hrel with ⟨hac, _, had, _, _, hab⟩
  have hsa0 : σ a ≠ 0 := fun h => hk00 (σ.injective (by simpa using h))
  have hc_fix : σ (-(c₀ * a⁻¹)) = -(c₀ * a⁻¹) := by
    rw [map_neg, map_mul, map_inv₀]
    congr 1; field_simp [hk00, hsa0]; linear_combination hac.symm
  have hu_fix : σ (a⁻¹ * b) = a⁻¹ * b := by
    rw [map_mul, map_inv₀]
    field_simp [hk00, hsa0]; linear_combination hab
  obtain ⟨c, hc⟩ := (sigma_fixed_iff σ hfin hσ (-(c₀ * a⁻¹))).mp hc_fix
  obtain ⟨u, hu⟩ := (sigma_fixed_iff σ hfin hσ (a⁻¹ * b)).mp hu_fix
  refine ⟨c, u, hc, hu, ?_⟩
  apply Subtype.ext; apply Units.ext; ext i j
  change k.val.val i j =
    (((weylElem F E σ * unipElem σ c * (weylElem F E σ)⁻¹).val.val *
      (torusElem σ hσ_inv (Units.mk0 a hk00)).val.val) * (unipElem σ u).val.val) i j
  rw [lower_unip_matrix]
  fin_cases i <;> fin_cases j <;>
    simp [torusElem, unipElem, Matrix.mul_apply, Fin.sum_univ_two, hc, hu]
  · change a = a; rfl
  · change b = a * (a⁻¹ * b); rw [← mul_assoc, mul_inv_cancel₀ hk00, one_mul]
  · change c₀ = c₀ * a⁻¹ * a; rw [mul_assoc, inv_mul_cancel₀ hk00, mul_one]
  · change d = c₀ * a⁻¹ * a * (a⁻¹ * b) + (σ a)⁻¹
    have h1 : σ a * d = σ a * (c₀ * a⁻¹ * a * (a⁻¹ * b) + (σ a)⁻¹) := by
      field_simp [hk00, hsa0]
      linear_combination a * had + b * hac.symm
    exact mul_left_cancel₀ hsa0 h1

/-- Iwasawa decomposition `U(W₂) = B · K`. -/
lemma iwasawa_decomp (σ : E ≃ₐ[F] E) (hfin : Module.finrank F E = 2) (hσ : σ ≠ AlgEquiv.refl)
    (hσ_inv : ∀ x, σ (σ x) = x)
    (hunram : ∀ x : Fˣ, valInt E (Units.map (algebraMap F E).toMonoidHom x) = valInt F x)
    (g : U2 F E σ) :
    ∃ (b : borelSubgroup F E σ) (k : maxCompact F E σ), g = b.val * k.val := by
  have hcase : ∀ (x : U2 F E σ),
      (hx11 : x.val.val 1 1 ≠ 0) →
      (∀ hx10 : x.val.val 1 0 ≠ 0,
        valInt E (Units.mk0 (x.val.val 1 1) hx11) ≤ valInt E (Units.mk0 (x.val.val 1 0) hx10)) →
      ∃ (b : borelSubgroup F E σ) (k : maxCompact F E σ), x = b.val * k.val := by
    intro x hx11 hle
    have hrel := u2_relations σ hσ_inv x
    set c := x.val.val 1 0
    set d := x.val.val 1 1
    have hcd : c * σ d = d * σ c := hrel.2.2.2.2.1
    have hsd0 : σ d ≠ 0 := fun h => hx11 (σ.injective (by simpa using h))
    have hu_fix : σ (c * d⁻¹) = c * d⁻¹ := by
      rw [map_mul, map_inv₀]
      field_simp [hx11, hsd0]; linear_combination hcd.symm
    obtain ⟨u, hu⟩ := (sigma_fixed_iff σ hfin hσ (c * d⁻¹)).mp hu_fix
    have hu_mem : u ∈ memBall F 0 := by
      rw [← algebraMap_memBall_iff hunram 0 u, hu]
      intro h0
      have hc0 : c ≠ 0 := fun hc => h0 (by simp [hc])
      have hmk : Units.mk0 (c * d⁻¹) h0 = Units.mk0 c hc0 * (Units.mk0 d hx11)⁻¹ := by ext; simp
      rw [hmk, valInt_mul, valInt_inv]
      linarith [hle hc0]
    let k : U2 F E σ := weylElem F E σ * unipElem σ (-u) * (weylElem F E σ)⁻¹
    have hk_mem : k ∈ maxCompact F E σ :=
      (maxCompact F E σ).mul_mem
        ((maxCompact F E σ).mul_mem (weylElem_mem_maxCompact σ)
          (unipElem_mem_maxCompact σ hunram ((memBall F 0).neg_mem hu_mem)))
        ((maxCompact F E σ).inv_mem (weylElem_mem_maxCompact σ))
    have hki : k⁻¹ = weylElem F E σ * unipElem σ u * (weylElem F E σ)⁻¹ := by
      simp only [k, mul_inv_rev, inv_inv]
      have hnu : (unipElem σ (-u))⁻¹ = unipElem σ u := by
        apply inv_eq_of_mul_eq_one_right
        rw [unipElem_add, neg_add_cancel, unipElem_zero]
      rw [hnu, mul_assoc]
    have hb_mem : x * k⁻¹ ∈ borelSubgroup F E σ := by
      change (x.val.val * k⁻¹.val.val) 1 0 = 0
      rw [hki, lower_unip_matrix]
      simp [Matrix.mul_apply, Fin.sum_univ_two, hu]
      field_simp [hx11]; ring
    exact ⟨⟨x * k⁻¹, hb_mem⟩, ⟨k, hk_mem⟩, by group⟩
  by_cases hc : g.val.val 1 0 = 0
  · exact ⟨⟨g, hc⟩, 1, (mul_one g).symm⟩
  · by_cases hd : g.val.val 1 1 = 0
    · have hgw : g * weylElem F E σ ∈ borelSubgroup F E σ := by
        change (g.val.val * (weylElem F E σ).val.val) 1 0 = 0
        simp [weylElem, Matrix.mul_apply, Fin.sum_univ_two, hd]
      exact ⟨⟨g * weylElem F E σ, hgw⟩,
        ⟨(weylElem F E σ)⁻¹, (maxCompact F E σ).inv_mem (weylElem_mem_maxCompact σ)⟩, by group⟩
    · by_cases hle : valInt E (Units.mk0 (g.val.val 1 1) hd) ≤ valInt E (Units.mk0 (g.val.val 1 0) hc)
      · exact hcase g hd (fun _ => hle)
      · have hgw11 : (g * weylElem F E σ).val.val 1 1 ≠ 0 := by
          have : (g * weylElem F E σ).val.val 1 1 = g.val.val 1 0 := by
            simp [weylElem, Matrix.mul_apply, Fin.sum_univ_two]
          rw [this]; exact hc
        obtain ⟨b, k, hbk⟩ := hcase (g * weylElem F E σ) hgw11 (fun h10 => by
          have h1 : (g * weylElem F E σ).val.val 1 1 = g.val.val 1 0 := by
            simp [weylElem, Matrix.mul_apply, Fin.sum_univ_two]
          have h2 : (g * weylElem F E σ).val.val 1 0 = -g.val.val 1 1 := by
            simp [weylElem, Matrix.mul_apply, Fin.sum_univ_two]
          have hmk1 : Units.mk0 ((g * weylElem F E σ).val.val 1 1) hgw11 = Units.mk0 (g.val.val 1 0) hc := by
            ext; exact h1
          have hmk2 : Units.mk0 ((g * weylElem F E σ).val.val 1 0) h10 = -Units.mk0 (g.val.val 1 1) hd := by
            ext; exact h2
          rw [hmk1, hmk2, valInt_neg]
          omega)
        refine ⟨b, ⟨k.val * (weylElem F E σ)⁻¹,
          (maxCompact F E σ).mul_mem k.prop ((maxCompact F E σ).inv_mem (weylElem_mem_maxCompact σ))⟩, ?_⟩
        calc g = (g * weylElem F E σ) * (weylElem F E σ)⁻¹ := by group
          _ = b.val * (k.val * (weylElem F E σ)⁻¹) := by rw [hbk, mul_assoc]

/-- The spherical Schwartz function `φ₀ = 1_{𝒪[E]} ∈ 𝒮(E)`. -/
noncomputable def phi0 (E : Type*) [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] : SchwartzSpace E :=
  ⟨fun x => open Classical in if x ∈ memBall E 0 then 1 else 0,
    ⟨⟨0, fun x hx => by classical simp [show x ∉ memBall E 0 by simpa using hx]⟩,
     ⟨0, fun x y hy => by
        classical
        have hy0 : y ∈ memBall E 0 := by simpa using hy
        by_cases hx : x ∈ memBall E 0
        · simp [hx, (memBall E 0).add_mem hx hy0]
        · have hxy : x + y ∉ memBall E 0 := fun h => hx (by simpa using (memBall E 0).sub_mem h hy0)
          simp [hx, hxy]⟩⟩⟩

lemma weil_weyl_phi0 (σ : E ≃ₐ[F] E) (hfin : Module.finrank F E = 2) (hσ : σ ≠ AlgEquiv.refl)
    (hσ_inv : ∀ x, σ (σ x) = x)
    (hunram : ∀ x : Fˣ, valInt E (Units.map (algebraMap F E).toMonoidHom x) = valInt F x)
    (γ : Eˣ →* ℂˣ) (ψ : AddChar F ℂ) (hψ_triv : ∀ x : F, x ∈ memBall F 0 → ψ x = 1)
    (hψ_nontriv : ∃ x : Fˣ, valInt F x = -1 ∧ ψ (x : F) ≠ 1)
    (Ω : Representation ℂ (U2 F E σ) (SchwartzSpace E)) (hΩ : IsWeilRep F E σ hσ_inv γ ψ Ω) :
    Ω (weylElem F E σ) (phi0 E) = phi0 E := by
  classical
  apply Subtype.ext; ext x
  rw [hΩ.2.2]
  have heq : (fun y => ψ (Algebra.trace F E (x * σ y)) * (phi0 E).val y) =
      (fun y => if y ∈ memBall E (-0) then ψ (Algebra.trace F E (x * σ y)) else 0) := by
    ext y; simp [phi0]
  rw [heq, haarInt_char_orthog σ hfin hσ hσ_inv hunram ψ hψ_triv hψ_nontriv 0 x]
  simp [phi0]

lemma weil_maxCompact_phi0 (σ : E ≃ₐ[F] E) (hfin : Module.finrank F E = 2) (hσ : σ ≠ AlgEquiv.refl)
    (hσ_inv : ∀ x, σ (σ x) = x)
    (hunram : ∀ x : Fˣ, valInt E (Units.map (algebraMap F E).toMonoidHom x) = valInt F x)
    (γ : Eˣ →* ℂˣ) (hγ_unram : ∀ u : Eˣ, valInt E u = 0 → γ u = 1)
    (ψ : AddChar F ℂ) (hψ_triv : ∀ x : F, x ∈ memBall F 0 → ψ x = 1)
    (hψ_nontriv : ∃ x : Fˣ, valInt F x = -1 ∧ ψ (x : F) ≠ 1)
    (Ω : Representation ℂ (U2 F E σ) (SchwartzSpace E)) (hΩ : IsWeilRep F E σ hσ_inv γ ψ Ω) :
    ∀ k ∈ maxCompact F E σ, Ω k (phi0 E) = phi0 E := by
  have hw : Ω (weylElem F E σ) (phi0 E) = phi0 E :=
    weil_weyl_phi0 σ hfin hσ hσ_inv hunram γ ψ hψ_triv hψ_nontriv Ω hΩ
  have hwi : Ω (weylElem F E σ)⁻¹ (phi0 E) = phi0 E := by
    have := congrArg (Ω (weylElem F E σ)⁻¹) hw
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] at this
    exact this.symm
  have hn : ∀ u ∈ memBall F 0, Ω (unipElem σ u) (phi0 E) = phi0 E := by
    intro u hu; classical
    apply Subtype.ext; ext x; rw [hΩ.2.1]
    by_cases hx : x ∈ memBall E 0
    · have hnm : Algebra.norm F x ∈ memBall F 0 := by
        simpa using norm_memBall σ hfin hσ hσ_inv hunram hx
      have hun : u * Algebra.norm F x ∈ memBall F 0 := by simpa using memBall_mul hu hnm
      simp [phi0, hx, hψ_triv _ hun]
    · simp [phi0, hx]
  have hm : ∀ a : Eˣ, valInt E a = 0 → Ω (torusElem σ hσ_inv a) (phi0 E) = phi0 E := by
    intro a ha; classical
    apply Subtype.ext; ext x; rw [hΩ.1]
    have habs : absVal E (a : E) = 1 := by
      rw [absVal_of_ne_zero a.ne_zero]
      have hmk : Units.mk0 (a : E) a.ne_zero = a := by ext; rfl
      rw [hmk, ha]; simp
    rw [hγ_unram a ha, habs]; simp only [Units.val_one, Real.one_rpow, Complex.ofReal_one, one_mul]
    have hiff : x * (a : E) ∈ memBall E 0 ↔ x ∈ memBall E 0 := by
      constructor
      · intro h hx0
        have hxa : x * (a : E) ≠ 0 := mul_ne_zero hx0 a.ne_zero
        have hmk : Units.mk0 (x * (a : E)) hxa = Units.mk0 x hx0 * a := by ext; rfl
        have := h hxa; rwa [hmk, valInt_mul, ha, add_zero] at this
      · intro h hxa
        have hx0 : x ≠ 0 := left_ne_zero_of_mul hxa
        have hmk : Units.mk0 (x * (a : E)) hxa = Units.mk0 x hx0 * a := by ext; rfl
        rw [hmk, valInt_mul, ha, add_zero]; exact h hx0
    simp [phi0, hiff]
  have hunit00 : ∀ k ∈ maxCompact F E σ, (hk00 : k.val.val 0 0 ≠ 0) →
      valInt E (Units.mk0 (k.val.val 0 0) hk00) = 0 → Ω k (phi0 E) = phi0 E := by
    intro k hk hk00 hv00
    obtain ⟨c, u, hc, hu, hfac⟩ := lower_upper_factor σ hfin hσ hσ_inv k hk00
    have ha_inv : (k.val.val 0 0)⁻¹ ∈ memBall E 0 := fun h0 => by
      have hmk : Units.mk0 (k.val.val 0 0)⁻¹ h0 = (Units.mk0 (k.val.val 0 0) hk00)⁻¹ := by ext; simp
      rw [hmk, valInt_inv, hv00]; norm_num
    have hc_mem : c ∈ memBall F 0 := by
      rw [← algebraMap_memBall_iff hunram 0 c, hc]
      exact (memBall E 0).neg_mem (by simpa using memBall_mul (hk.1 1 0) ha_inv)
    have hu_mem : u ∈ memBall F 0 := by
      rw [← algebraMap_memBall_iff hunram 0 u, hu]
      simpa using memBall_mul ha_inv (hk.1 0 1)
    rw [hfac, map_mul, map_mul, map_mul, map_mul]
    simp only [Module.End.mul_apply, hn u hu_mem, hm _ hv00, hwi, hn c hc_mem, hw]
  intro k hk
  by_cases h00 : ∃ hk00 : k.val.val 0 0 ≠ 0, valInt E (Units.mk0 (k.val.val 0 0) hk00) = 0
  · exact hunit00 k hk h00.1 h00.2
  · -- Then `k₀₀ ∈ memBall E 1`, so from `σ k₀₀ * k₁₁ - σ k₁₀ * k₀₁ = 1`, `valInt E k₁₀ = 0`!
    have hk00_1 : k.val.val 0 0 ∈ memBall E 1 := fun hne => by
      have hge := hk.1 0 0 hne
      have hne0 : valInt E (Units.mk0 (k.val.val 0 0) hne) ≠ 0 := fun h0 => h00 ⟨hne, h0⟩
      omega
    have hk10_not1 : k.val.val 1 0 ∉ memBall E 1 := by
      intro hk10_1
      have had := (u2_relations σ hσ_inv k).2.2.1
      have hs00 : σ (k.val.val 0 0) ∈ memBall E 1 :=
        (sigma_memBall σ hfin hσ hσ_inv hunram 1 _).mpr hk00_1
      have hs10 : σ (k.val.val 1 0) ∈ memBall E 1 :=
        (sigma_memBall σ hfin hσ hσ_inv hunram 1 _).mpr hk10_1
      have h1 : (1 : E) ∈ memBall E 1 := by
        rw [← had]
        exact (memBall E 1).sub_mem (by simpa using memBall_mul hs00 (hk.1 1 1))
          (by simpa using memBall_mul hs10 (hk.1 0 1))
      have h1' := h1 one_ne_zero
      have hmk : Units.mk0 (1 : E) one_ne_zero = 1 := by ext; rfl
      rw [hmk, valInt_one] at h1'; omega
    have hk10_ne : k.val.val 1 0 ≠ 0 := fun h => hk10_not1 (by simp [h])
    have hk10_v0 : valInt E (Units.mk0 (k.val.val 1 0) hk10_ne) = 0 := by
      have hge := hk.1 1 0 hk10_ne
      have hlt : ¬ (1 ≤ valInt E (Units.mk0 (k.val.val 1 0) hk10_ne)) := fun h1 =>
        hk10_not1 fun h => by
          have : Units.mk0 (k.val.val 1 0) h = Units.mk0 (k.val.val 1 0) hk10_ne := by ext; rfl
          rw [this]; exact h1
      omega
    have hwk_mem : weylElem F E σ * k ∈ maxCompact F E σ :=
      (maxCompact F E σ).mul_mem (weylElem_mem_maxCompact σ) hk
    have hwk00 : (weylElem F E σ * k).val.val 0 0 = k.val.val 1 0 := by
      simp [weylElem, Matrix.mul_apply, Fin.sum_univ_two]
    have hwk_ne : (weylElem F E σ * k).val.val 0 0 ≠ 0 := by rw [hwk00]; exact hk10_ne
    have hwk_v0 : valInt E (Units.mk0 ((weylElem F E σ * k).val.val 0 0) hwk_ne) = 0 := by
      have : Units.mk0 ((weylElem F E σ * k).val.val 0 0) hwk_ne = Units.mk0 (k.val.val 1 0) hk10_ne := by
        ext; exact hwk00
      rw [this]; exact hk10_v0
    have hwk_fix := hunit00 (weylElem F E σ * k) hwk_mem hwk_ne hwk_v0
    have := congrArg (Ω (weylElem F E σ)⁻¹) hwk_fix
    rw [← Module.End.mul_apply, ← map_mul, ← mul_assoc, inv_mul_cancel, one_mul, hwi] at this
    exact this

/-- Every `φ ∈ 𝒮(E)` is fixed by some congruence subgroup `K_n` under `Ω`. -/
lemma weil_smooth (σ : E ≃ₐ[F] E) (hfin : Module.finrank F E = 2) (hσ : σ ≠ AlgEquiv.refl)
    (hσ_inv : ∀ x, σ (σ x) = x)
    (hunram : ∀ x : Fˣ, valInt E (Units.map (algebraMap F E).toMonoidHom x) = valInt F x)
    (γ : Eˣ →* ℂˣ) (hγ_unram : ∀ u : Eˣ, valInt E u = 0 → γ u = 1)
    (ψ : AddChar F ℂ) (hψ_triv : ∀ x : F, x ∈ memBall F 0 → ψ x = 1)
    (Ω : Representation ℂ (U2 F E σ) (SchwartzSpace E)) (hΩ : IsWeilRep F E σ hσ_inv γ ψ Ω)
    (φ : SchwartzSpace E) :
    ∃ n : ℕ, ∀ k ∈ congruenceSet F E σ n, Ω k φ = φ := by
  rcases φ.prop with ⟨⟨M, hM⟩, ⟨N, hN⟩⟩
  rcases (Ω (weylElem F E σ)⁻¹ φ).prop with ⟨⟨M', hM'⟩, _⟩
  refine ⟨max 1 (max (2 * M) (max (M + N) (2 * M'))), fun k hk => ?_⟩
  set n := max 1 (max (2 * M) (max (M + N) (2 * M')))
  have hn1 : 1 ≤ n := le_max_left _ _
  have h2M : 2 * M ≤ n := le_trans (le_max_left _ _) (le_max_right _ _)
  have hMN : M + N ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
  have h2M' : 2 * M' ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
  have hd00 : k.val.val 0 0 - 1 ∈ memBall E (n : ℤ) := by
    simpa using hk.2.1 0 0
  have hk00_ne : k.val.val 0 0 ≠ 0 := by
    intro h0
    have h1 : (-1 : E) ∈ memBall E (n : ℤ) := by simpa [h0] using hd00
    have h1' := h1 (neg_ne_zero.mpr one_ne_zero)
    have hmk : Units.mk0 (-1 : E) (neg_ne_zero.mpr one_ne_zero) = -1 := by ext; simp
    rw [hmk, valInt_neg, valInt_one] at h1'; omega
  have hk00_v0 : valInt E (Units.mk0 (k.val.val 0 0) hk00_ne) = 0 := by
    have hge := hk.1.1 0 0 hk00_ne
    by_contra hne0
    have hk00_1 : k.val.val 0 0 ∈ memBall E 1 := fun h => by
      have : Units.mk0 (k.val.val 0 0) h = Units.mk0 (k.val.val 0 0) hk00_ne := by ext; rfl
      rw [this]; omega
    have h1 : (1 : E) ∈ memBall E 1 := by
      have := (memBall E 1).sub_mem hk00_1 (memBall_mono (by exact_mod_cast hn1) hd00)
      simpa using this
    have h1' := h1 one_ne_zero
    have hmk : Units.mk0 (1 : E) one_ne_zero = 1 := by ext; rfl
    rw [hmk, valInt_one] at h1'; omega
  obtain ⟨c, u, hc, hu, hfac⟩ := lower_upper_factor σ hfin hσ hσ_inv k hk00_ne
  have ha_inv : (k.val.val 0 0)⁻¹ ∈ memBall E 0 := fun h0 => by
    have hmk : Units.mk0 (k.val.val 0 0)⁻¹ h0 = (Units.mk0 (k.val.val 0 0) hk00_ne)⁻¹ := by ext; simp
    rw [hmk, valInt_inv, hk00_v0]; norm_num
  have hc_mem : c ∈ memBall F (n : ℤ) := by
    rw [← algebraMap_memBall_iff hunram (n : ℤ) c, hc]
    have hk10 : k.val.val 1 0 ∈ memBall E (n : ℤ) := by simpa using hk.2.1 1 0
    exact (memBall E (n : ℤ)).neg_mem (by simpa using memBall_mul hk10 ha_inv)
  have hu_mem : u ∈ memBall F (n : ℤ) := by
    rw [← algebraMap_memBall_iff hunram (n : ℤ) u, hu]
    have hk01 : k.val.val 0 1 ∈ memBall E (n : ℤ) := by simpa using hk.2.1 0 1
    simpa using memBall_mul ha_inv hk01
  have hnu : Ω (unipElem σ u) φ = φ := by
    apply Subtype.ext; ext x; rw [hΩ.2.1]
    by_cases hx : x ∈ memBall E (-(M : ℤ))
    · have hnm := norm_memBall σ hfin hσ hσ_inv hunram hx
      have hun : u * Algebra.norm F x ∈ memBall F 0 :=
        memBall_mono (by omega) (memBall_mul hu_mem hnm)
      rw [hψ_triv _ hun, one_mul]
    · simp [hM x hx]
  have hma : Ω (torusElem σ hσ_inv (Units.mk0 (k.val.val 0 0) hk00_ne)) φ = φ := by
    apply Subtype.ext; ext x; rw [hΩ.1]
    have habs : absVal E (k.val.val 0 0) = 1 := by
      rw [absVal_of_ne_zero hk00_ne, hk00_v0]; simp
    rw [hγ_unram _ hk00_v0]; simp only [Units.val_mk0, Units.val_one, habs, Real.one_rpow,
      Complex.ofReal_one, one_mul]
    by_cases hx : x ∈ memBall E (-(M : ℤ))
    · have hdiff : x * k.val.val 0 0 - x ∈ memBall E (N : ℤ) := by
        rw [show x * k.val.val 0 0 - x = x * (k.val.val 0 0 - 1) by ring]
        exact memBall_mono (by omega) (memBall_mul hx hd00)
      have := hN x (x * k.val.val 0 0 - x) hdiff
      simpa using this
    · have hxa : x * k.val.val 0 0 ∉ memBall E (-(M : ℤ)) := fun h => hx fun hx0 => by
        have hne := mul_ne_zero hx0 hk00_ne
        have hmk : Units.mk0 (x * k.val.val 0 0) hne = Units.mk0 x hx0 * Units.mk0 (k.val.val 0 0) hk00_ne := by
          ext; rfl
        have := h hne; rwa [hmk, valInt_mul, hk00_v0, add_zero] at this
      rw [hM _ hxa, hM x hx]
  have hnc : Ω (unipElem σ c) (Ω (weylElem F E σ)⁻¹ φ) = Ω (weylElem F E σ)⁻¹ φ := by
    apply Subtype.ext; ext x; rw [hΩ.2.1]
    by_cases hx : x ∈ memBall E (-(M' : ℤ))
    · have hnm := norm_memBall σ hfin hσ hσ_inv hunram hx
      have hcn : c * Algebra.norm F x ∈ memBall F 0 :=
        memBall_mono (by omega) (memBall_mul hc_mem hnm)
      rw [hψ_triv _ hcn, one_mul]
    · simp [hM' x hx]
  have hlow : Ω (weylElem F E σ * unipElem σ c * (weylElem F E σ)⁻¹) φ = φ := by
    rw [map_mul, map_mul]
    simp only [Module.End.mul_apply, hnc]
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  rw [hfac, map_mul, map_mul]
  simp only [Module.End.mul_apply, hnu, hma, hlow]

/-- `dim_ℂ (𝒮(E))^K = 1`, spanned by `phi0`. -/
lemma weil_K_inv_eq (σ : E ≃ₐ[F] E) (hfin : Module.finrank F E = 2) (hσ : σ ≠ AlgEquiv.refl)
    (hσ_inv : ∀ x, σ (σ x) = x)
    (hunram : ∀ x : Fˣ, valInt E (Units.map (algebraMap F E).toMonoidHom x) = valInt F x)
    (γ : Eˣ →* ℂˣ) (ψ : AddChar F ℂ) (hψ_triv : ∀ x : F, x ∈ memBall F 0 → ψ x = 1)
    (hψ_nontriv : ∃ x : Fˣ, valInt F x = -1 ∧ ψ (x : F) ≠ 1)
    (Ω : Representation ℂ (U2 F E σ) (SchwartzSpace E)) (hΩ : IsWeilRep F E σ hσ_inv γ ψ Ω)
    (φ : SchwartzSpace E) (hφ : ∀ k ∈ maxCompact F E σ, Ω k φ = φ) :
    φ = (φ.val 0) • phi0 E := by
  classical
  have hsupp : ∀ x : E, x ∉ memBall E 0 → φ.val x = 0 := by
    intro x hx
    have hx0 : x ≠ 0 := fun h => hx (by simp [h])
    have hvx : valInt E (Units.mk0 x hx0) ≤ -1 := by
      by_contra hge; exact hx fun h => by
        have : Units.mk0 x h = Units.mk0 x hx0 := by ext; rfl
        rw [this]; omega
    have hnx0 : Algebra.norm F x ≠ 0 := by
      intro h0; have h1 := algebraMap_norm_eq σ hfin hσ hσ_inv x
      rw [h0, map_zero] at h1
      rcases mul_eq_zero.mp h1.symm with h2 | h2
      · exact hx0 h2
      · exact hx0 (σ.injective (by simp [h2]))
    have hvnx : valInt F (Units.mk0 (Algebra.norm F x) hnx0) = 2 * valInt E (Units.mk0 x hx0) := by
      have := valInt_norm σ hfin hσ hσ_inv hunram (Units.mk0 x hx0)
      simpa using this
    obtain ⟨y, hy_val, hy_ne⟩ := hψ_nontriv
    let u : F := (y : F) * (Algebra.norm F x)⁻¹
    have hu_mem : u ∈ memBall F 0 := fun hu0 => by
      have hmk : Units.mk0 u hu0 = y * (Units.mk0 (Algebra.norm F x) hnx0)⁻¹ := by ext; simp [u]
      rw [hmk, valInt_mul, valInt_inv, hy_val, hvnx]; omega
    have hfix := congrArg (fun f : SchwartzSpace E => f.val x)
      (hφ (unipElem σ u) (unipElem_mem_maxCompact σ hunram hu_mem))
    rw [hΩ.2.1, show u * Algebra.norm F x = (y : F) by simp [u, mul_assoc, inv_mul_cancel₀ hnx0]] at hfix
    have hmul0 : (ψ (y : F) - 1) * φ.val x = 0 := by linear_combination hfix
    exact (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr hy_ne)
  have hw := hφ (weylElem F E σ) (weylElem_mem_maxCompact σ)
  apply Subtype.ext; ext x
  by_cases hx : x ∈ memBall E 0
  · simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, phi0, hx, ↓reduceIte, mul_one]
    have hx_eq := congrArg (fun f : SchwartzSpace E => f.val x) hw
    have h0_eq := congrArg (fun f : SchwartzSpace E => f.val 0) hw
    rw [hΩ.2.2] at hx_eq h0_eq
    rw [← hx_eq, ← h0_eq]
    congr 1; ext y
    by_cases hy : y ∈ memBall E 0
    · have hsy := (sigma_memBall σ hfin hσ hσ_inv hunram 0 y).mpr hy
      have htr : Algebra.trace F E (x * σ y) ∈ memBall F 0 :=
        trace_memBall σ hfin hσ hσ_inv hunram (by simpa using memBall_mul hx hsy)
      rw [hψ_triv _ htr, zero_mul, map_zero, AddChar.map_zero_eq_one]
    · simp [hsupp y hy]
  · simp [phi0, hx, hsupp x hx]

/-- The `U(W₂)`-intertwiner `Φ : Ω → Ind_B^{U(W₂)}(γ)` given by `φ ↦ (g ↦ (Ω g φ)(0))`. -/
noncomputable def weilToInd (σ : E ≃ₐ[F] E) (hfin : Module.finrank F E = 2) (hσ : σ ≠ AlgEquiv.refl)
    (hσ_inv : ∀ x, σ (σ x) = x)
    (hunram : ∀ x : Fˣ, valInt E (Units.map (algebraMap F E).toMonoidHom x) = valInt F x)
    (γ : Eˣ →* ℂˣ) (hγ_unram : ∀ u : Eˣ, valInt E u = 0 → γ u = 1)
    (ψ : AddChar F ℂ) (hψ_triv : ∀ x : F, x ∈ memBall F 0 → ψ x = 1)
    (Ω : Representation ℂ (U2 F E σ) (SchwartzSpace E)) (hΩ : IsWeilRep F E σ hσ_inv γ ψ Ω) :
    Representation.IntertwiningMap Ω (parabolicInd F E σ γ) where
  toFun φ := ⟨fun g => (Ω g φ).val 0, by
    refine ⟨fun b g => ?_, ?_⟩
    · rcases bruhat_decomp σ hfin hσ hσ_inv b.val with ⟨_, a, u, hbau⟩ | ⟨h10, _⟩
      · have ha_eq : (a : E) = b.val.val.val 0 0 := by
          have := congr_fun (congr_fun (congrArg (fun x : U2 F E σ => x.val.val) hbau) 0) 0
          simpa [unipElem, torusElem, Matrix.mul_apply, Fin.sum_univ_two] using this.symm
        have hnorm0 : Algebra.norm F (0 : E) = 0 := by
          apply (algebraMap F E).injective
          rw [algebraMap_norm_eq σ hfin hσ hσ_inv]; simp
        dsimp only
        rw [hbau, mul_assoc, map_mul, map_mul]
        simp only [Module.End.mul_apply, hΩ.2.1, hΩ.1, hnorm0, mul_zero, zero_mul,
          AddChar.map_zero_eq_one, one_mul]
        unfold borelChar
        have hmk : Units.mk0 (b.val.val.val 0 0) (by rw [← ha_eq]; exact a.ne_zero) = a := by
          ext; exact ha_eq.symm
        simp only [ha_eq]
        congr 1
        congr 1
        exact congrArg (fun x : Eˣ => (γ x : ℂ)) hmk.symm
      · exact (h10 b.prop).elim
    · obtain ⟨n, hn⟩ := weil_smooth σ hfin hσ hσ_inv hunram γ hγ_unram ψ hψ_triv Ω hΩ φ
      refine ⟨n, fun k hk g => ?_⟩
      dsimp only
      rw [map_mul, Module.End.mul_apply, hn k hk]⟩
  map_add' φ₁ φ₂ := by ext g; simp
  map_smul' c φ := by ext g; simp
  isIntertwining' g := by
    ext φ x
    change (Ω x (Ω g φ)).val 0 = (Ω (x * g) φ).val 0
    rw [map_mul, Module.End.mul_apply]

/-- `dim_ℂ (Ind_B^{U(W₂)}(γ))^K = 1`, spanned by `f₀ = Φ(φ₀)`. -/
lemma ind_K_inv_eq (σ : E ≃ₐ[F] E) (hfin : Module.finrank F E = 2) (hσ : σ ≠ AlgEquiv.refl)
    (hσ_inv : ∀ x, σ (σ x) = x)
    (hunram : ∀ x : Fˣ, valInt E (Units.map (algebraMap F E).toMonoidHom x) = valInt F x)
    (γ : Eˣ →* ℂˣ) (hγ_unram : ∀ u : Eˣ, valInt E u = 0 → γ u = 1)
    (ψ : AddChar F ℂ) (hψ_triv : ∀ x : F, x ∈ memBall F 0 → ψ x = 1)
    (hψ_nontriv : ∃ x : Fˣ, valInt F x = -1 ∧ ψ (x : F) ≠ 1)
    (Ω : Representation ℂ (U2 F E σ) (SchwartzSpace E)) (hΩ : IsWeilRep F E σ hσ_inv γ ψ Ω)
    (f : parabolicIndSpace F E σ γ)
    (hf : ∀ k ∈ maxCompact F E σ, parabolicInd F E σ γ k f = f) :
    f = (f.val 1) • (weilToInd σ hfin hσ hσ_inv hunram γ hγ_unram ψ hψ_triv Ω hΩ (phi0 E)) := by
  let f₀ := weilToInd σ hfin hσ hσ_inv hunram γ hγ_unram ψ hψ_triv Ω hΩ (phi0 E)
  have hf₀_1 : f₀.val 1 = 1 := by
    classical
    change (Ω 1 (phi0 E)).val 0 = 1
    simp [phi0]
  have hf₀_K : ∀ k ∈ maxCompact F E σ, parabolicInd F E σ γ k f₀ = f₀ := by
    intro k hk
    have h1 := congrFun (congrArg DFunLike.coe
      ((weilToInd σ hfin hσ hσ_inv hunram γ hγ_unram ψ hψ_triv Ω hΩ).isIntertwining' k)) (phi0 E)
    dsimp only [LinearMap.comp_apply] at h1
    change parabolicInd F E σ γ k
      ((weilToInd σ hfin hσ hσ_inv hunram γ hγ_unram ψ hψ_triv Ω hΩ).toLinearMap (phi0 E)) = _
    rw [← h1, weil_maxCompact_phi0 σ hfin hσ hσ_inv hunram γ hγ_unram ψ hψ_triv hψ_nontriv Ω hΩ k hk]; rfl
  apply Subtype.ext; ext g
  obtain ⟨b, k, rfl⟩ := iwasawa_decomp σ hfin hσ hσ_inv hunram g
  have hfk := congrArg (fun h : parabolicIndSpace F E σ γ => h.val b.val) (hf k.val k.prop)
  have hf₀k := congrArg (fun h : parabolicIndSpace F E σ γ => h.val b.val) (hf₀_K k.val k.prop)
  change f.val (b.val * k.val) = f.val b.val at hfk
  change f₀.val (b.val * k.val) = f₀.val b.val at hf₀k
  simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul]
  rw [hfk, hf₀k, show b.val = b.val * 1 from (mul_one _).symm, f.prop.1 b 1, f₀.prop.1 b 1, hf₀_1]
  ring

/-! #### Finite-index congruence subgroups `KSub n ≤ K` and exact `K`-averaging -/

/-- The `n`-th principal congruence subgroup `KSub n ≤ maxCompact F E σ`. -/
noncomputable def KSub (F E : Type*) [Field F] [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [Algebra F E] (σ : E ≃ₐ[F] E) (n : ℕ) :
    Subgroup (maxCompact F E σ) where
  carrier := { k : maxCompact F E σ | k.val ∈ congruenceSet F E σ n }
  one_mem' := ⟨(maxCompact F E σ).one_mem,
    fun i j => by simp [memBall], fun i j => by simp [memBall]⟩
  mul_mem' {k₁ k₂} h₁ h₂ := by
    have hmul : ∀ (A B : Matrix (Fin 2) (Fin 2) E),
        (∀ i j, A i j ∈ memBall E 0) → (∀ i j, B i j ∈ memBall E (n : ℤ)) →
        ∀ i j, (A * B) i j ∈ memBall E (n : ℤ) := by
      intro A B hA hB i j
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      exact (memBall E (n : ℤ)).add_mem (by simpa using memBall_mul (hA i 0) (hB 0 j))
        (by simpa using memBall_mul (hA i 1) (hB 1 j))
    have hstep : ∀ (u v : U2 F E σ),
        (∀ i j, u.val.val i j ∈ memBall E 0) →
        (∀ i j, u.val.val i j - (1 : Matrix (Fin 2) (Fin 2) E) i j ∈ memBall E (n : ℤ)) →
        (∀ i j, v.val.val i j - (1 : Matrix (Fin 2) (Fin 2) E) i j ∈ memBall E (n : ℤ)) →
        ∀ i j, (u * v).val.val i j - (1 : Matrix (Fin 2) (Fin 2) E) i j ∈ memBall E (n : ℤ) := by
      intro u v hu0 hu hv i j
      have heq : (u * v).val.val - 1 = u.val.val * (v.val.val - 1) + (u.val.val - 1) := by
        change u.val.val * v.val.val - 1 = _; rw [Matrix.mul_sub, Matrix.mul_one]; abel
      have h1 : (u * v).val.val i j - (1 : Matrix (Fin 2) (Fin 2) E) i j =
          (u.val.val * (v.val.val - 1)) i j + (u.val.val i j - (1 : Matrix (Fin 2) (Fin 2) E) i j) :=
        congr_fun (congr_fun heq i) j
      rw [h1]
      exact (memBall E (n : ℤ)).add_mem (hmul u.val.val (v.val.val - 1) hu0 hv i j) (hu i j)
    refine ⟨(maxCompact F E σ).mul_mem h₁.1 h₂.1,
      hstep k₁.val k₂.val h₁.1.1 h₁.2.1 h₂.2.1, ?_⟩
    have hinv : (k₁.val * k₂.val)⁻¹ = k₂.val⁻¹ * k₁.val⁻¹ := mul_inv_rev _ _
    intro i j
    change (k₁.val * k₂.val)⁻¹.val.val i j - (1 : Matrix (Fin 2) (Fin 2) E) i j ∈ memBall E (n : ℤ)
    rw [hinv]
    exact hstep k₂.val⁻¹ k₁.val⁻¹ h₂.1.2 h₂.2.2 h₁.2.2 i j
  inv_mem' {k} hk := ⟨(maxCompact F E σ).inv_mem hk.1, hk.2.2, by simpa using hk.2.1⟩

lemma KSub_finite_quot (σ : E ≃ₐ[F] E) (n : ℕ) :
    Finite (maxCompact F E σ ⧸ KSub F E σ n) := by
  let Q := ballQuotSet E 0 (n : ℤ)
  haveI : Finite Q := (ballQuotSet_finite E 0 (n : ℤ)).to_subtype
  let φ : maxCompact F E σ ⧸ KSub F E σ n → (Fin 2 × Fin 2 → Q) :=
    Quotient.lift
      (fun k p => ⟨QuotientAddGroup.mk (k.val.val.val p.1 p.2),
        ⟨k.val.val.val p.1 p.2, k.prop.1 p.1 p.2, rfl⟩⟩)
      (fun k₁ k₂ hrel => by
        funext ⟨i, j⟩
        apply Subtype.ext
        rw [QuotientAddGroup.eq]
        have hmem : (k₁⁻¹ * k₂).val ∈ congruenceSet F E σ n :=
          QuotientGroup.leftRel_apply.mp hrel
        have hdiff : k₂.val.val.val - k₁.val.val.val =
            k₁.val.val.val * ((k₁⁻¹ * k₂).val.val.val - 1) := by
          have : (k₁⁻¹ * k₂).val.val.val = k₁.val⁻¹.val.val * k₂.val.val.val := rfl
          rw [this, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
            show k₁.val.val.val * k₁.val⁻¹.val.val = 1 from k₁.val.val.val_inv, Matrix.one_mul]
        have h1 : -k₁.val.val.val i j + k₂.val.val.val i j =
            (k₁.val.val.val * ((k₁⁻¹ * k₂).val.val.val - 1)) i j := by
          have := congr_fun (congr_fun hdiff i) j
          change k₂.val.val.val i j - k₁.val.val.val i j = _ at this
          rw [← this]; abel
        rw [h1, Matrix.mul_apply, Fin.sum_univ_two]
        exact (memBall E (n : ℤ)).add_mem
          (by simpa using memBall_mul (k₁.prop.1 i 0) (hmem.2.1 0 j))
          (by simpa using memBall_mul (k₁.prop.1 i 1) (hmem.2.1 1 j)))
  have hinj : Function.Injective φ := by
    intro q₁ q₂ hq
    refine Quotient.inductionOn₂ q₁ q₂ (fun k₁ k₂ h => ?_) hq
    apply Quotient.sound
    exact QuotientGroup.leftRel_apply.mpr (by
      change (k₁⁻¹ * k₂).val ∈ congruenceSet F E σ n
      have hdiff : ∀ i j, k₂.val.val.val i j - k₁.val.val.val i j ∈ memBall E (n : ℤ) := by
        intro i j
        have hij := congrArg Subtype.val (congrFun h (i, j))
        have := QuotientAddGroup.eq.mp hij
        simpa [sub_eq_neg_add] using this
      have hmul : ∀ (A B : Matrix (Fin 2) (Fin 2) E),
          (∀ i j, A i j ∈ memBall E 0) → (∀ i j, B i j ∈ memBall E (n : ℤ)) →
          ∀ i j, (A * B) i j ∈ memBall E (n : ℤ) := by
        intro A B hA hB i j
        rw [Matrix.mul_apply, Fin.sum_univ_two]
        exact (memBall E (n : ℤ)).add_mem (by simpa using memBall_mul (hA i 0) (hB 0 j))
          (by simpa using memBall_mul (hA i 1) (hB 1 j))
      refine ⟨(maxCompact F E σ).mul_mem ((maxCompact F E σ).inv_mem k₁.prop) k₂.prop, ?_, ?_⟩
      · intro i j
        have heq : (k₁⁻¹ * k₂).val.val.val - 1 = k₁.val⁻¹.val.val * (k₂.val.val.val - k₁.val.val.val) := by
          change k₁.val⁻¹.val.val * k₂.val.val.val - 1 = _
          rw [Matrix.mul_sub, show k₁.val⁻¹.val.val * k₁.val.val.val = 1 from k₁.val.val.inv_val]
        have h1 : (k₁⁻¹ * k₂).val.val.val i j - (1 : Matrix (Fin 2) (Fin 2) E) i j =
            (k₁.val⁻¹.val.val * (k₂.val.val.val - k₁.val.val.val)) i j :=
          congr_fun (congr_fun heq i) j
        rw [h1]; exact hmul _ _ k₁.prop.2 hdiff i j
      · intro i j
        have heq : ((k₁⁻¹ * k₂).val)⁻¹.val.val - 1 = k₂.val⁻¹.val.val * (k₁.val.val.val - k₂.val.val.val) := by
          have hi : ((k₁⁻¹ * k₂).val)⁻¹ = k₂.val⁻¹ * k₁.val := by
            simp [Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_rev]
          rw [hi]; change k₂.val⁻¹.val.val * k₁.val.val.val - 1 = _
          rw [Matrix.mul_sub, show k₂.val⁻¹.val.val * k₂.val.val.val = 1 from k₂.val.val.inv_val]
        have h1 : ((k₁⁻¹ * k₂).val)⁻¹.val.val i j - (1 : Matrix (Fin 2) (Fin 2) E) i j =
            (k₂.val⁻¹.val.val * (k₁.val.val.val - k₂.val.val.val)) i j :=
          congr_fun (congr_fun heq i) j
        rw [h1]
        exact hmul _ _ k₂.prop.2 (fun a b => by
          simpa [neg_sub] using (memBall E (n : ℤ)).neg_mem (hdiff a b)) i j)
  exact Finite.of_injective φ hinj

lemma KSub_mono (σ : E ≃ₐ[F] E) {m n : ℕ} (hmn : m ≤ n) :
    KSub F E σ n ≤ KSub F E σ m := by
  intro k hk
  exact ⟨hk.1, fun i j => memBall_mono (by exact_mod_cast hmn) (hk.2.1 i j),
    fun i j => memBall_mono (by exact_mod_cast hmn) (hk.2.2 i j)⟩

/-- Averaging `v` over `K / KSub n` for a smooth representation `ρ` when `KSub n` fixes `v`. -/
noncomputable def kAvgAt {V : Type*} [AddCommGroup V] [Module ℂ V] {σ : E ≃ₐ[F] E}
    (ρ : Representation ℂ (U2 F E σ) V) (n : ℕ) (v : V) : V :=
  letI : Fintype (maxCompact F E σ ⧸ KSub F E σ n) :=
    @Fintype.ofFinite _ (KSub_finite_quot σ n)
  ((Fintype.card (maxCompact F E σ ⧸ KSub F E σ n) : ℂ)⁻¹) •
    ∑ q : maxCompact F E σ ⧸ KSub F E σ n, ρ (Quotient.out q).val v

lemma kAvgAt_eq_of_le {V : Type*} [AddCommGroup V] [Module ℂ V] {σ : E ≃ₐ[F] E}
    (ρ : Representation ℂ (U2 F E σ) V) {m n : ℕ} (hmn : m ≤ n) (v : V)
    (hm : ∀ k ∈ congruenceSet F E σ m, ρ k v = v) :
    kAvgAt ρ n v = kAvgAt ρ m v := by
  classical
  letI : Fintype (maxCompact F E σ ⧸ KSub F E σ m) := @Fintype.ofFinite _ (KSub_finite_quot σ m)
  letI : Fintype (maxCompact F E σ ⧸ KSub F E σ n) := @Fintype.ofFinite _ (KSub_finite_quot σ n)
  let π : (maxCompact F E σ ⧸ KSub F E σ n) → (maxCompact F E σ ⧸ KSub F E σ m) :=
    Quotient.lift (fun k : maxCompact F E σ => QuotientGroup.mk (s := KSub F E σ m) k)
      (fun k₁ k₂ h => Quotient.sound (QuotientGroup.leftRel_apply.mpr
        (KSub_mono σ hmn (QuotientGroup.leftRel_apply.mp h))))
  have hπ_val : ∀ q : maxCompact F E σ ⧸ KSub F E σ n,
      ρ (Quotient.out q).val v = ρ (Quotient.out (π q)).val v := by
    intro q
    have hrel : (Quotient.out (π q))⁻¹ * Quotient.out q ∈ KSub F E σ m := by
      rw [← QuotientGroup.eq]
      have h1 : QuotientGroup.mk (s := KSub F E σ n) (Quotient.out q) = q := QuotientGroup.out_eq' q
      have h2 : QuotientGroup.mk (s := KSub F E σ m) (Quotient.out (π q)) = π q := QuotientGroup.out_eq' (π q)
      rw [h2]; exact (congrArg π h1).symm
    have hmul : (Quotient.out q).val = (Quotient.out (π q)).val * ((Quotient.out (π q))⁻¹ * Quotient.out q).val := by
      simp [Subgroup.coe_mul, Subgroup.coe_inv]
    rw [hmul, map_mul, Module.End.mul_apply, hm _ hrel]
  -- Every fiber of `π` has the same cardinality `d = #{q | π q = mk 1}`!
  have hfiber_card : ∀ r : maxCompact F E σ ⧸ KSub F E σ m,
      (Finset.univ.filter fun q => π q = r).card =
      (Finset.univ.filter fun q => π q = QuotientGroup.mk 1).card := by
    intro r
    let k₀ := Quotient.out r
    refine Finset.card_bij (fun q _ => k₀⁻¹ • q) ?_ ?_ ?_
    · intro q hq
      rw [Finset.mem_filter] at hq ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      refine Quotient.inductionOn q (fun k hk => ?_) hq.2
      change QuotientGroup.mk (s := KSub F E σ m) (k₀⁻¹ * k) = QuotientGroup.mk 1
      rw [QuotientGroup.eq]
      have hk_eq : QuotientGroup.mk (s := KSub F E σ m) k = QuotientGroup.mk k₀ := by
        rw [QuotientGroup.out_eq' r]; exact hk
      have hrel := QuotientGroup.eq.mp hk_eq
      simpa using hrel
    · intro q₁ _ q₂ _ heq
      have := congrArg (fun x => k₀ • x) heq
      simpa using this
    · intro q hq
      rw [Finset.mem_filter] at hq
      refine ⟨k₀ • q, ?_, by simp⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      refine Quotient.inductionOn q (fun k hk => ?_) hq.2
      change QuotientGroup.mk (s := KSub F E σ m) (k₀ * k) = r
      have hk1 : k ∈ KSub F E σ m := by
        have := QuotientGroup.eq.mp hk
        simpa using (KSub F E σ m).inv_mem this
      have heq : QuotientGroup.mk (s := KSub F E σ m) (k₀ * k) = QuotientGroup.mk k₀ := by
        rw [QuotientGroup.eq]; simpa [mul_assoc] using (KSub F E σ m).inv_mem hk1
      rw [heq]; exact QuotientGroup.out_eq' r
  set d := (Finset.univ.filter fun q : maxCompact F E σ ⧸ KSub F E σ n =>
      π q = QuotientGroup.mk 1).card
  have hd_pos : 0 < d := by
    apply Finset.card_pos.mpr
    exact ⟨QuotientGroup.mk 1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have hcard_mul : Fintype.card (maxCompact F E σ ⧸ KSub F E σ n) =
      Fintype.card (maxCompact F E σ ⧸ KSub F E σ m) * d := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := π) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    simp_rw [hfiber_card, Finset.sum_const, smul_eq_mul, Finset.card_univ]
  have hsum_mul : (∑ q : maxCompact F E σ ⧸ KSub F E σ n, ρ (Quotient.out q).val v) =
      (d : ℂ) • ∑ r : maxCompact F E σ ⧸ KSub F E σ m, ρ (Quotient.out r).val v := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := π) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hcongr : ∀ q ∈ Finset.univ.filter (fun q => π q = r),
        ρ (Quotient.out q).val v = ρ (Quotient.out r).val v := by
      intro q hq
      rw [hπ_val q, (Finset.mem_filter.mp hq).2]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, hfiber_card r, ← Nat.cast_smul_eq_nsmul ℂ]
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd_pos)
  unfold kAvgAt
  rw [hcard_mul, hsum_mul, smul_smul, Nat.cast_mul, mul_inv, mul_assoc, inv_mul_cancel₀ hd_ne, mul_one]

lemma kAvgAt_K_inv {V : Type*} [AddCommGroup V] [Module ℂ V] {σ : E ≃ₐ[F] E}
    (ρ : Representation ℂ (U2 F E σ) V) (n : ℕ) (v : V)
    (hn : ∀ k ∈ congruenceSet F E σ n, ρ k v = v)
    (k : maxCompact F E σ) :
    ρ k.val (kAvgAt ρ n v) = kAvgAt ρ n v := by
  letI : Fintype (maxCompact F E σ ⧸ KSub F E σ n) := @Fintype.ofFinite _ (KSub_finite_quot σ n)
  unfold kAvgAt
  rw [map_smul, map_sum]
  congr 1
  refine Fintype.sum_equiv (MulAction.toPerm k) _ _ fun q => ?_
  have hrel : (Quotient.out (k • q))⁻¹ * (k * Quotient.out q) ∈ KSub F E σ n := by
    rw [← QuotientGroup.eq]
    have h1 : QuotientGroup.mk (s := KSub F E σ n) (Quotient.out (k • q)) = k • q := QuotientGroup.out_eq' (k • q)
    have h2 : QuotientGroup.mk (s := KSub F E σ n) (k * Quotient.out q) =
        k • QuotientGroup.mk (s := KSub F E σ n) (Quotient.out q) := rfl
    rw [h1, h2, QuotientGroup.out_eq' q]
  have hmul : k.val * (Quotient.out q).val =
      (Quotient.out (k • q)).val * ((Quotient.out (k • q))⁻¹ * (k * Quotient.out q)).val := by
    simp [Subgroup.coe_mul, Subgroup.coe_inv]
  rw [← Module.End.mul_apply, ← map_mul, hmul, map_mul, Module.End.mul_apply, hn _ hrel]
  rfl

lemma kAvgAt_of_K_inv {V : Type*} [AddCommGroup V] [Module ℂ V] {σ : E ≃ₐ[F] E}
    (ρ : Representation ℂ (U2 F E σ) V) (n : ℕ) (v : V)
    (hv : ∀ k : maxCompact F E σ, ρ k.val v = v) :
    kAvgAt ρ n v = v := by
  letI : Fintype (maxCompact F E σ ⧸ KSub F E σ n) := @Fintype.ofFinite _ (KSub_finite_quot σ n)
  unfold kAvgAt
  simp_rw [hv, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  have hne : (Fintype.card (maxCompact F E σ ⧸ KSub F E σ n) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [inv_mul_cancel₀ hne, one_smul]

/-- Cyclic subrepresentation `W₀ = G · v₀` generated by `v₀`. -/
def cyclicSubrep {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (v₀ : V) : Subrepresentation ρ where
  toSubmodule := Submodule.span ℂ (Set.range fun g : G => ρ g v₀)
  apply_mem_toSubmodule g v hv := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨h, rfl⟩
      rw [← Module.End.mul_apply, ← map_mul]
      exact Submodule.subset_span ⟨g * h, rfl⟩
    · simp
    · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
    · intro c x _ hx; rw [map_smul]; exact Submodule.smul_mem _ c hx

/-- Sum of all subrepresentations `M ≤ cyclicSubrep ρ v₀` not containing `v₀`. -/
def maxProperSubrep {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (v₀ : V) : Subrepresentation ρ where
  toSubmodule := ⨆ (M : { M : Subrepresentation ρ // M ≤ cyclicSubrep ρ v₀ ∧ v₀ ∉ M }),
    M.val.toSubmodule
  apply_mem_toSubmodule g v hv := by
    refine Submodule.iSup_induction
      (motive := fun w => ρ g w ∈ ⨆ (M : { M : Subrepresentation ρ // M ≤ cyclicSubrep ρ v₀ ∧ v₀ ∉ M }), M.val.toSubmodule)
      _ hv ?_ ?_ ?_
    · intro M x hx
      exact Submodule.mem_iSup_of_mem M (M.val.apply_mem_toSubmodule g hx)
    · simp
    · intro x y hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy

lemma mem_cyclicSubrep_self {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (v₀ : V) : v₀ ∈ cyclicSubrep ρ v₀ :=
  Submodule.subset_span ⟨1, by simp⟩

lemma maxProperSubrep_le {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (v₀ : V) :
    maxProperSubrep ρ v₀ ≤ cyclicSubrep ρ v₀ := by
  change (maxProperSubrep ρ v₀).toSubmodule ≤ (cyclicSubrep ρ v₀).toSubmodule
  exact iSup_le fun M => M.prop.1

lemma kAvgAt_eq_zero_of_mem_maxProperSubrep {V : Type*} [AddCommGroup V] [Module ℂ V]
    {σ : E ≃ₐ[F] E} (ρ : Representation ℂ (U2 F E σ) V)
    (hsmooth : ∀ v : V, ∃ n : ℕ, ∀ k ∈ congruenceSet F E σ n, ρ k v = v)
    (v₀ : V) (hdim1 : ∀ v : V, (∀ k ∈ maxCompact F E σ, ρ k v = v) → ∃ c : ℂ, v = c • v₀)
    {v : V} (hv : v ∈ maxProperSubrep ρ v₀) (n : ℕ)
    (hn : ∀ k ∈ congruenceSet F E σ n, ρ k v = v) :
    kAvgAt ρ n v = 0 := by
  revert n hn
  refine Submodule.iSup_induction
    (motive := fun w => ∀ n : ℕ, (∀ k ∈ congruenceSet F E σ n, ρ k w = w) → kAvgAt ρ n w = 0)
    _ hv ?_ ?_ ?_
  · intro M x hx n hn
    have hx_avg_mem : kAvgAt ρ n x ∈ M.val := by
      letI : Fintype (maxCompact F E σ ⧸ KSub F E σ n) := @Fintype.ofFinite _ (KSub_finite_quot σ n)
      unfold kAvgAt
      exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun q _ => M.val.apply_mem_toSubmodule _ hx)
    have hx_avg_K : ∀ k ∈ maxCompact F E σ, ρ k (kAvgAt ρ n x) = kAvgAt ρ n x :=
      fun k hk => kAvgAt_K_inv ρ n x hn ⟨k, hk⟩
    obtain ⟨c, hc⟩ := hdim1 _ hx_avg_K
    by_cases hc0 : c = 0
    · rw [hc, hc0, zero_smul]
    · exfalso; apply M.prop.2
      have := Submodule.smul_mem M.val.toSubmodule c⁻¹ hx_avg_mem
      rwa [hc, smul_smul, inv_mul_cancel₀ hc0, one_smul] at this
  · intro n _; unfold kAvgAt; simp
  · intro x y hx hy n hn
    obtain ⟨nx, hnx⟩ := hsmooth x
    obtain ⟨ny, hny⟩ := hsmooth y
    let N := max n (max nx ny)
    have hNx : ∀ k ∈ congruenceSet F E σ N, ρ k x = x := fun k hk =>
      hnx k (KSub_mono σ (le_trans (le_max_left _ _) (le_max_right _ _)) (show (⟨k, hk.1⟩ : maxCompact F E σ) ∈ KSub F E σ N from hk))
    have hNy : ∀ k ∈ congruenceSet F E σ N, ρ k y = y := fun k hk =>
      hny k (KSub_mono σ (le_trans (le_max_right _ _) (le_max_right _ _)) (show (⟨k, hk.1⟩ : maxCompact F E σ) ∈ KSub F E σ N from hk))
    rw [← kAvgAt_eq_of_le ρ (le_max_left n (max nx ny)) (x + y) hn]
    have hadd : kAvgAt ρ N (x + y) = kAvgAt ρ N x + kAvgAt ρ N y := by
      unfold kAvgAt; simp [map_add, Finset.sum_add_distrib, smul_add]
    rw [hadd, hx N hNx, hy N hNy, add_zero]

/-- If `ρ` is smooth with 1-dimensional `K`-invariants spanned by `v₀ ≠ 0`, then
`(cyclicSubrep ρ v₀, maxProperSubrep ρ v₀)` is an irreducible unramified constituent,
and EVERY irreducible unramified constituent of `ρ` is isomorphic to it! -/
lemma unique_unramified_constituent {V : Type*} [AddCommGroup V] [Module ℂ V] {σ : E ≃ₐ[F] E}
    (ρ : Representation ℂ (U2 F E σ) V)
    (hsmooth : ∀ v : V, ∃ n : ℕ, ∀ k ∈ congruenceSet F E σ n, ρ k v = v)
    (v₀ : V) (hv₀_ne : v₀ ≠ 0)
    (hv₀_K : ∀ k ∈ maxCompact F E σ, ρ k v₀ = v₀)
    (hdim1 : ∀ v : V, (∀ k ∈ maxCompact F E σ, ρ k v = v) → ∃ c : ℂ, v = c • v₀) :
    IsUnramifiedConstituent ρ (maxCompact F E σ) (cyclicSubrep ρ v₀) (maxProperSubrep ρ v₀) ∧
    ∀ W M (hWM : IsUnramifiedConstituent ρ (maxCompact F E σ) W M),
      Nonempty (Representation.Equiv
        (subquotientRep ρ W M hWM.choose)
        (subquotientRep ρ (cyclicSubrep ρ v₀) (maxProperSubrep ρ v₀) (maxProperSubrep_le ρ v₀))) := by
  let W₀ := cyclicSubrep ρ v₀
  let M₀ := maxProperSubrep ρ v₀
  have hM₀W₀ : M₀ ≤ W₀ := maxProperSubrep_le ρ v₀
  -- Step 1: `v₀ ∉ M₀` via `kAvgAt`!
  have hv₀_not_M₀ : v₀ ∉ M₀ := by
    intro hmem
    have h0 := kAvgAt_eq_zero_of_mem_maxProperSubrep ρ hsmooth v₀ hdim1 hmem 0 (fun k hk => hv₀_K k hk.1)
    rw [kAvgAt_of_K_inv ρ 0 v₀ (fun k => hv₀_K k.val k.prop)] at h0
    exact hv₀_ne h0
  -- Step 2: `W₀ / M₀` is irreducible and `mk v₀` is a nonzero `K`-invariant vector!
  let π₀ : W₀.toSubmodule →ₗ[ℂ] (W₀.toSubmodule ⧸ M₀.toSubmodule.comap W₀.toSubmodule.subtype) :=
    Submodule.mkQ _
  have hmk_ne : π₀ ⟨v₀, mem_cyclicSubrep_self ρ v₀⟩ ≠ 0 := by
    intro h0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0
    exact hv₀_not_M₀ h0
  have hmk_K : ∀ k : maxCompact F E σ,
      subquotientRep ρ W₀ M₀ hM₀W₀ k.val (π₀ ⟨v₀, mem_cyclicSubrep_self ρ v₀⟩) =
      π₀ ⟨v₀, mem_cyclicSubrep_self ρ v₀⟩ := by
    intro k
    exact congrArg π₀ (Subtype.ext (hv₀_K k.val k.prop))
  have hirr : (subquotientRep ρ W₀ M₀ hM₀W₀).IsIrreducible := by
    have : Nontrivial (Subrepresentation (subquotientRep ρ W₀ M₀ hM₀W₀)) :=
      ⟨⟨⊥, ⊤, fun h => by
        have hmem : π₀ ⟨v₀, mem_cyclicSubrep_self ρ v₀⟩ ∈
            (⊥ : Subrepresentation (subquotientRep ρ W₀ M₀ hM₀W₀)) := by
          rw [h]; trivial
        exact hmk_ne hmem⟩⟩
    refine ⟨fun S => ?_⟩
    by_cases hv : π₀ ⟨v₀, mem_cyclicSubrep_self ρ v₀⟩ ∈ S
    · right; apply le_antisymm le_top
      intro q _
      obtain ⟨⟨w, hw⟩, rfl⟩ := Submodule.mkQ_surjective _ q
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨g, rfl⟩
        exact S.apply_mem_toSubmodule g hv
      · exact Submodule.zero_mem _
      · intro x y hx hy hSx hSy
        have : π₀ ⟨x + y, Submodule.add_mem _ hx hy⟩ = π₀ ⟨x, hx⟩ + π₀ ⟨y, hy⟩ := by
          rw [← map_add]; rfl
        rw [this]; exact Submodule.add_mem _ hSx hSy
      · intro c x hx hSx
        have : π₀ ⟨c • x, Submodule.smul_mem _ c hx⟩ = c • π₀ ⟨x, hx⟩ := by
          rw [← map_smul]; rfl
        rw [this]; exact Submodule.smul_mem _ c hSx
    · left; apply le_antisymm _ bot_le
      let N : Subrepresentation ρ :=
        { toSubmodule := Submodule.map W₀.toSubmodule.subtype (S.toSubmodule.comap π₀)
          apply_mem_toSubmodule := fun g x hx => by
            rcases hx with ⟨⟨w, hw⟩, hwS, rfl⟩
            exact ⟨⟨ρ g w, W₀.apply_mem_toSubmodule g hw⟩, S.apply_mem_toSubmodule g hwS, rfl⟩ }
      have hNW₀ : N ≤ W₀ := by rintro _ ⟨⟨w, hw⟩, _, rfl⟩; exact hw
      have hv₀N : v₀ ∉ N := by
        rintro ⟨⟨w, hw⟩, hwS, hweq⟩
        have : (⟨w, hw⟩ : W₀.toSubmodule) = ⟨v₀, mem_cyclicSubrep_self ρ v₀⟩ := Subtype.ext hweq
        rw [this] at hwS; exact hv hwS
      have hNM₀ : N ≤ M₀ := fun z hz => Submodule.mem_iSup_of_mem ⟨N, hNW₀, hv₀N⟩ hz
      intro q hq
      obtain ⟨⟨w, hw⟩, rfl⟩ := Submodule.mkQ_surjective _ q
      have hwM₀ : w ∈ M₀ := hNM₀ ⟨⟨w, hw⟩, hq, rfl⟩
      exact (Submodule.Quotient.mk_eq_zero _).mpr hwM₀
  refine ⟨⟨hM₀W₀, hirr, π₀ ⟨v₀, mem_cyclicSubrep_self ρ v₀⟩, hmk_ne, hmk_K⟩, ?_⟩
  -- Step 3: Uniqueness! Given any irreducible unramified constituent `(W, M)`, construct `W / M ≃ W₀ / M₀`!
  intro W M hWM
  rcases hWM with ⟨hMW, hWM_irr, vq, hvq_ne, hvq_K⟩
  let πW : W.toSubmodule →ₗ[ℂ] (W.toSubmodule ⧸ M.toSubmodule.comap W.toSubmodule.subtype) :=
    Submodule.mkQ _
  obtain ⟨⟨w, hwW⟩, hwq⟩ := Submodule.mkQ_surjective _ vq
  obtain ⟨n, hn⟩ := hsmooth w
  have hw_avg_W : kAvgAt ρ n w ∈ W := by
    letI : Fintype (maxCompact F E σ ⧸ KSub F E σ n) := @Fintype.ofFinite _ (KSub_finite_quot σ n)
    unfold kAvgAt
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun q _ => W.apply_mem_toSubmodule _ hwW)
  have hw_avg_K : ∀ k ∈ maxCompact F E σ, ρ k (kAvgAt ρ n w) = kAvgAt ρ n w :=
    fun k hk => kAvgAt_K_inv ρ n w hn ⟨k, hk⟩
  have hw_avg_proj : πW ⟨kAvgAt ρ n w, hw_avg_W⟩ = vq := by
    letI : Fintype (maxCompact F E σ ⧸ KSub F E σ n) := @Fintype.ofFinite _ (KSub_finite_quot σ n)
    have h1 : πW ⟨kAvgAt ρ n w, hw_avg_W⟩ =
        ((Fintype.card (maxCompact F E σ ⧸ KSub F E σ n) : ℂ)⁻¹) •
          ∑ q : maxCompact F E σ ⧸ KSub F E σ n,
            subquotientRep ρ W M hMW (Quotient.out q).val (πW ⟨w, hwW⟩) := by
      unfold kAvgAt
      have hsm : (⟨((Fintype.card (maxCompact F E σ ⧸ KSub F E σ n) : ℂ)⁻¹) •
            ∑ q : maxCompact F E σ ⧸ KSub F E σ n, ρ (Quotient.out q).val w, hw_avg_W⟩ : W.toSubmodule) =
          ((Fintype.card (maxCompact F E σ ⧸ KSub F E σ n) : ℂ)⁻¹) •
            ∑ q : maxCompact F E σ ⧸ KSub F E σ n,
              (⟨ρ (Quotient.out q).val w, W.apply_mem_toSubmodule _ hwW⟩ : W.toSubmodule) := by
        apply Subtype.ext; simp
      rw [hsm, map_smul, map_sum]; rfl
    rw [h1, hwq]
    simp_rw [hvq_K, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    have hne : (Fintype.card (maxCompact F E σ ⧸ KSub F E σ n) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [inv_mul_cancel₀ hne, one_smul]
  obtain ⟨c, hc⟩ := hdim1 _ hw_avg_K
  have hc0 : c ≠ 0 := by
    intro h0; rw [h0, zero_smul] at hc
    have : (⟨kAvgAt ρ n w, hw_avg_W⟩ : W.toSubmodule) = 0 := Subtype.ext hc
    rw [this, map_zero] at hw_avg_proj
    exact hvq_ne hw_avg_proj.symm
  have hv₀_W : v₀ ∈ W := by
    have := Submodule.smul_mem W.toSubmodule c⁻¹ hw_avg_W
    rwa [hc, smul_smul, inv_mul_cancel₀ hc0, one_smul] at this
  have hv₀_not_M : v₀ ∉ M := by
    intro hv₀M
    have hmem : kAvgAt ρ n w ∈ M := by rw [hc]; exact Submodule.smul_mem _ c hv₀M
    have h0 : πW ⟨kAvgAt ρ n w, hw_avg_W⟩ = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hmem
    rw [hw_avg_proj] at h0; exact hvq_ne h0
  have hW₀W : W₀ ≤ W := by
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨g, rfl⟩; exact W.apply_mem_toSubmodule g hv₀_W
    · exact Submodule.zero_mem _
    · intro x y _ _ hx hy; exact Submodule.add_mem _ hx hy
    · intro a x _ hx; exact Submodule.smul_mem _ a hx
  let incl : W₀.toSubmodule →ₗ[ℂ] W.toSubmodule := Submodule.inclusion hW₀W
  have hker_le : M₀.toSubmodule.comap W₀.toSubmodule.subtype ≤
      LinearMap.ker (πW.comp incl) := by
    intro ⟨x, hxW₀⟩ hxM₀
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    change x ∈ M
    by_contra hxM
    let S : Subrepresentation (subquotientRep ρ W M hMW) :=
      { toSubmodule := Submodule.map (πW.comp incl) (M₀.toSubmodule.comap W₀.toSubmodule.subtype)
        apply_mem_toSubmodule := fun g q hq => by
          rcases hq with ⟨⟨y, hyW₀⟩, hyM₀, rfl⟩
          exact ⟨⟨ρ g y, W₀.apply_mem_toSubmodule g hyW₀⟩, M₀.apply_mem_toSubmodule g hyM₀, rfl⟩ }
    have hS_ne_bot : S ≠ ⊥ := by
      intro hbot
      have hmem : πW ⟨x, hW₀W hxW₀⟩ ∈ S := ⟨⟨x, hxW₀⟩, hxM₀, rfl⟩
      rw [hbot] at hmem
      have h0 : Submodule.Quotient.mk (p := M.toSubmodule.comap W.toSubmodule.subtype) ⟨x, hW₀W hxW₀⟩ = 0 := hmem
      exact hxM ((Submodule.Quotient.mk_eq_zero (M.toSubmodule.comap W.toSubmodule.subtype)).mp h0)
    have hS_top : S = ⊤ := (hWM_irr.eq_bot_or_eq_top S).resolve_left hS_ne_bot
    have hv₀_in_S : πW ⟨v₀, hv₀_W⟩ ∈ S := by rw [hS_top]; trivial
    rcases hv₀_in_S with ⟨⟨y, hyW₀⟩, hyM₀, hy_eq⟩
    have hsub : v₀ - y ∈ M := (Submodule.Quotient.mk_eq_zero (M.toSubmodule.comap W.toSubmodule.subtype)).mp (by
      have : πW ⟨v₀ - y, Submodule.sub_mem _ hv₀_W (hW₀W hyW₀)⟩ = πW ⟨v₀, hv₀_W⟩ - πW ⟨y, hW₀W hyW₀⟩ := by
        rw [← map_sub]; rfl
      change πW ⟨v₀ - y, Submodule.sub_mem _ hv₀_W (hW₀W hyW₀)⟩ = 0
      rw [this, show πW ⟨y, hW₀W hyW₀⟩ = (πW ∘ₗ incl) ⟨y, hyW₀⟩ from rfl, hy_eq, sub_self])
    obtain ⟨ny, hny⟩ := hsmooth y
    have hy_avg : kAvgAt ρ ny y = 0 :=
      kAvgAt_eq_zero_of_mem_maxProperSubrep ρ hsmooth v₀ hdim1 hyM₀ ny hny
    have havg_sub : kAvgAt ρ ny (v₀ - y) ∈ M := by
      letI : Fintype (maxCompact F E σ ⧸ KSub F E σ ny) := @Fintype.ofFinite _ (KSub_finite_quot σ ny)
      unfold kAvgAt
      exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun q _ => M.apply_mem_toSubmodule _ hsub)
    have havg_eq : kAvgAt ρ ny (v₀ - y) = v₀ := by
      have : kAvgAt ρ ny (v₀ - y) = kAvgAt ρ ny v₀ - kAvgAt ρ ny y := by
        unfold kAvgAt; simp [map_sub, Finset.sum_sub_distrib, smul_sub]
      rw [this, kAvgAt_of_K_inv ρ ny v₀ (fun k => hv₀_K k.val k.prop), hy_avg, sub_zero]
    rw [havg_eq] at havg_sub
    exact hv₀_not_M havg_sub
  let φ_lin : (W₀.toSubmodule ⧸ M₀.toSubmodule.comap W₀.toSubmodule.subtype) →ₗ[ℂ]
      (W.toSubmodule ⧸ M.toSubmodule.comap W.toSubmodule.subtype) :=
    Submodule.liftQ _ (πW.comp incl) hker_le
  let φ : Representation.IntertwiningMap
      (subquotientRep ρ W₀ M₀ hM₀W₀) (subquotientRep ρ W M hMW) :=
    { toLinearMap := φ_lin
      isIntertwining' := fun g => by
        ext ⟨w, hw⟩; rfl }
  have hφ_ne : φ ≠ 0 := by
    intro h0
    have h1 := congrFun (congrArg DFunLike.coe h0) (π₀ ⟨v₀, mem_cyclicSubrep_self ρ v₀⟩)
    change Submodule.Quotient.mk (p := M.toSubmodule.comap W.toSubmodule.subtype) ⟨v₀, hv₀_W⟩ = 0 at h1
    exact hv₀_not_M ((Submodule.Quotient.mk_eq_zero (M.toSubmodule.comap W.toSubmodule.subtype)).mp h1)
  have : (subquotientRep ρ W₀ M₀ hM₀W₀).IsIrreducible := hirr
  have : (subquotientRep ρ W M hMW).IsIrreducible := hWM_irr
  have hinj : Function.Injective φ :=
    (Representation.IsIrreducible.injective_or_eq_zero φ).resolve_right hφ_ne
  have hsurj : Function.Surjective φ :=
    (Representation.IsIrreducible.surjective_or_eq_zero φ).resolve_right hφ_ne
  let e : (W₀.toSubmodule ⧸ M₀.toSubmodule.comap W₀.toSubmodule.subtype) ≃ₗ[ℂ]
      (W.toSubmodule ⧸ M.toSubmodule.comap W.toSubmodule.subtype) :=
    LinearEquiv.ofBijective φ.toLinearMap ⟨hinj, hsurj⟩
  let eqv : Representation.Equiv (subquotientRep ρ W₀ M₀ hM₀W₀) (subquotientRep ρ W M hMW) :=
    Representation.Equiv.mk e φ.isIntertwining'
  exact ⟨eqv.symm⟩

/-- An intertwiner `Φ : ρ₁ → ρ₂` mapping the spherical vector `v₁` to `v₂ ≠ 0` induces an
isomorphism between their canonical irreducible unramified constituents `W₀(ρ₁)/M₀(ρ₁) ≃ W₀(ρ₂)/M₀(ρ₂)`. -/
lemma intertwiner_constituent_equiv {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℂ V₁]
    [AddCommGroup V₂] [Module ℂ V₂] {σ : E ≃ₐ[F] E}
    (ρ₁ : Representation ℂ (U2 F E σ) V₁) (ρ₂ : Representation ℂ (U2 F E σ) V₂)
    (Φ : Representation.IntertwiningMap ρ₁ ρ₂)
    (hsmooth₁ : ∀ v : V₁, ∃ n : ℕ, ∀ k ∈ congruenceSet F E σ n, ρ₁ k v = v)
    (v₁ : V₁) (hv₁_K : ∀ k ∈ maxCompact F E σ, ρ₁ k v₁ = v₁)
    (hdim₁ : ∀ v : V₁, (∀ k ∈ maxCompact F E σ, ρ₁ k v = v) → ∃ c : ℂ, v = c • v₁)
    (hv₂_ne : Φ v₁ ≠ 0)
    (hirr₁ : (subquotientRep ρ₁ (cyclicSubrep ρ₁ v₁) (maxProperSubrep ρ₁ v₁) (maxProperSubrep_le ρ₁ v₁)).IsIrreducible)
    (hirr₂ : (subquotientRep ρ₂ (cyclicSubrep ρ₂ (Φ v₁)) (maxProperSubrep ρ₂ (Φ v₁)) (maxProperSubrep_le ρ₂ (Φ v₁))).IsIrreducible)
    (hv₂_not_M₂ : Φ v₁ ∉ maxProperSubrep ρ₂ (Φ v₁)) :
    Nonempty (Representation.Equiv
      (subquotientRep ρ₁ (cyclicSubrep ρ₁ v₁) (maxProperSubrep ρ₁ v₁) (maxProperSubrep_le ρ₁ v₁))
      (subquotientRep ρ₂ (cyclicSubrep ρ₂ (Φ v₁)) (maxProperSubrep ρ₂ (Φ v₁)) (maxProperSubrep_le ρ₂ (Φ v₁)))) := by
  let v₂ := Φ v₁
  let W₁ := cyclicSubrep ρ₁ v₁
  let M₁ := maxProperSubrep ρ₁ v₁
  let W₂ := cyclicSubrep ρ₂ v₂
  let M₂ := maxProperSubrep ρ₂ v₂
  have hΦ_eq : ∀ (g : U2 F E σ) (x : V₁), Φ (ρ₁ g x) = ρ₂ g (Φ x) := fun g x => by
    have h1 := congrFun (congrArg DFunLike.coe (Φ.isIntertwining' g)) x
    simpa [LinearMap.comp_apply] using h1
  have hv₂_K : ∀ k ∈ maxCompact F E σ, ρ₂ k v₂ = v₂ := fun k hk => by
    change ρ₂ k (Φ v₁) = Φ v₁
    rw [← hΦ_eq k v₁, hv₁_K k hk]
  have hW_map : ∀ x ∈ W₁, Φ x ∈ W₂ := by
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨g, rfl⟩
      rw [hΦ_eq g v₁]
      exact Submodule.subset_span ⟨g, rfl⟩
    · rw [map_zero]; exact Submodule.zero_mem W₂.toSubmodule
    · intro a b _ _ ha hb; rw [map_add]; exact Submodule.add_mem _ ha hb
    · intro c a _ ha; rw [map_smul]; exact Submodule.smul_mem _ c ha
  let Φ_W : W₁.toSubmodule →ₗ[ℂ] W₂.toSubmodule :=
    { toFun := fun ⟨x, hx⟩ => ⟨Φ x, hW_map x hx⟩
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
  let π₂ : W₂.toSubmodule →ₗ[ℂ] (W₂.toSubmodule ⧸ M₂.toSubmodule.comap W₂.toSubmodule.subtype) :=
    Submodule.mkQ _
  have hker_M₁ : M₁.toSubmodule.comap W₁.toSubmodule.subtype ≤ LinearMap.ker (π₂.comp Φ_W) := by
    intro ⟨x, hxW⟩ hxM
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    change Φ x ∈ M₂
    let N : Subrepresentation ρ₂ :=
      { toSubmodule := Submodule.map Φ.toLinearMap M₁.toSubmodule
        apply_mem_toSubmodule := fun g y hy => by
          rcases hy with ⟨z, hz, rfl⟩
          exact ⟨ρ₁ g z, M₁.apply_mem_toSubmodule g hz, hΦ_eq g z⟩ }
    have hNW : N ≤ W₂ := by
      rintro _ ⟨z, hz, rfl⟩; exact hW_map z (maxProperSubrep_le ρ₁ v₁ hz)
    have hv₂N : v₂ ∉ N := by
      rintro ⟨z, hzM₁, hzv₂⟩
      obtain ⟨n, hn⟩ := hsmooth₁ z
      have hz_avg : kAvgAt ρ₁ n z = 0 :=
        kAvgAt_eq_zero_of_mem_maxProperSubrep ρ₁ hsmooth₁ v₁ hdim₁ hzM₁ n hn
      have hΦ_avg : Φ (kAvgAt ρ₁ n z) = kAvgAt ρ₂ n (Φ z) := by
        letI : Fintype (maxCompact F E σ ⧸ KSub F E σ n) := @Fintype.ofFinite _ (KSub_finite_quot σ n)
        unfold kAvgAt
        rw [map_smul, map_sum]
        congr 1; refine Finset.sum_congr rfl fun q _ => hΦ_eq _ z
      rw [hz_avg, map_zero, show Φ z = v₂ from hzv₂,
        kAvgAt_of_K_inv ρ₂ n v₂ (fun k => hv₂_K k.val k.prop)] at hΦ_avg
      exact hv₂_ne hΦ_avg.symm
    exact Submodule.mem_iSup_of_mem ⟨N, hNW, hv₂N⟩ ⟨x, hxM, rfl⟩
  let ψ_lin := Submodule.liftQ _ (π₂.comp Φ_W) hker_M₁
  let ψ_int : Representation.IntertwiningMap
      (subquotientRep ρ₁ W₁ M₁ (maxProperSubrep_le ρ₁ v₁))
      (subquotientRep ρ₂ W₂ M₂ (maxProperSubrep_le ρ₂ v₂)) :=
    { toLinearMap := ψ_lin
      isIntertwining' := fun g => by
        ext ⟨x, hx⟩
        exact congrArg π₂ (Subtype.ext (hΦ_eq g x)) }
  have hψ_ne : ψ_int ≠ 0 := by
    intro h0
    have h1 := congrFun (congrArg DFunLike.coe h0)
      (Submodule.mkQ _ ⟨v₁, mem_cyclicSubrep_self ρ₁ v₁⟩)
    change Submodule.Quotient.mk (p := M₂.toSubmodule.comap W₂.toSubmodule.subtype)
      ⟨v₂, mem_cyclicSubrep_self ρ₂ v₂⟩ = 0 at h1
    exact hv₂_not_M₂ ((Submodule.Quotient.mk_eq_zero (M₂.toSubmodule.comap W₂.toSubmodule.subtype)).mp h1)
  have : (subquotientRep ρ₁ W₁ M₁ (maxProperSubrep_le ρ₁ v₁)).IsIrreducible := hirr₁
  have : (subquotientRep ρ₂ W₂ M₂ (maxProperSubrep_le ρ₂ v₂)).IsIrreducible := hirr₂
  have hinj : Function.Injective ψ_int :=
    (Representation.IsIrreducible.injective_or_eq_zero ψ_int).resolve_right hψ_ne
  have hsurj : Function.Surjective ψ_int :=
    (Representation.IsIrreducible.surjective_or_eq_zero ψ_int).resolve_right hψ_ne
  exact ⟨Representation.Equiv.mk (LinearEquiv.ofBijective ψ_int.toLinearMap ⟨hinj, hsurj⟩)
    ψ_int.isIntertwining'⟩

/-- General packaging: given smooth representations `ρ₁, ρ₂` with 1-dimensional `K`-invariants
and an intertwiner `Φ : ρ₁ → ρ₂` sending `v₁ ↦ v₂ ≠ 0`, both admit irreducible unramified
constituents and any two such constituents are isomorphic. -/
lemma constituents_equiv_of_intertwiner {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℂ V₁]
    [AddCommGroup V₂] [Module ℂ V₂] {σ : E ≃ₐ[F] E}
    (ρ₁ : Representation ℂ (U2 F E σ) V₁) (ρ₂ : Representation ℂ (U2 F E σ) V₂)
    (Φ : Representation.IntertwiningMap ρ₁ ρ₂)
    (hsmooth₁ : ∀ v : V₁, ∃ n : ℕ, ∀ k ∈ congruenceSet F E σ n, ρ₁ k v = v)
    (hsmooth₂ : ∀ v : V₂, ∃ n : ℕ, ∀ k ∈ congruenceSet F E σ n, ρ₂ k v = v)
    (v₁ : V₁) (hv₁_ne : v₁ ≠ 0)
    (hv₁_K : ∀ k ∈ maxCompact F E σ, ρ₁ k v₁ = v₁)
    (hdim₁ : ∀ v : V₁, (∀ k ∈ maxCompact F E σ, ρ₁ k v = v) → ∃ c : ℂ, v = c • v₁)
    (hv₂_ne : Φ v₁ ≠ 0)
    (hdim₂ : ∀ v : V₂, (∀ k ∈ maxCompact F E σ, ρ₂ k v = v) → ∃ c : ℂ, v = c • Φ v₁) :
    (∃ W₁ M₁, IsUnramifiedConstituent ρ₁ (maxCompact F E σ) W₁ M₁) ∧
    (∃ W₂ M₂, IsUnramifiedConstituent ρ₂ (maxCompact F E σ) W₂ M₂) ∧
    (∀ W₁ M₁ W₂ M₂
      (h₁ : IsUnramifiedConstituent ρ₁ (maxCompact F E σ) W₁ M₁)
      (h₂ : IsUnramifiedConstituent ρ₂ (maxCompact F E σ) W₂ M₂),
      Nonempty (Representation.Equiv
        (subquotientRep ρ₁ W₁ M₁ h₁.choose)
        (subquotientRep ρ₂ W₂ M₂ h₂.choose))) := by
  have hv₂_K : ∀ k ∈ maxCompact F E σ, ρ₂ k (Φ v₁) = Φ v₁ := fun k hk => by
    have h1 := congrFun (congrArg DFunLike.coe (Φ.isIntertwining' k)) v₁
    dsimp only [LinearMap.comp_apply] at h1
    change ρ₂ k (Φ.toLinearMap v₁) = Φ.toLinearMap v₁
    rw [← h1, hv₁_K k hk]
  have h1_uniq := unique_unramified_constituent ρ₁ hsmooth₁ v₁ hv₁_ne hv₁_K hdim₁
  have h2_uniq := unique_unramified_constituent ρ₂ hsmooth₂ (Φ v₁) hv₂_ne hv₂_K hdim₂
  have hv₂_not_M : Φ v₁ ∉ maxProperSubrep ρ₂ (Φ v₁) := by
    intro hmem
    have h0 := kAvgAt_eq_zero_of_mem_maxProperSubrep ρ₂ hsmooth₂ (Φ v₁) hdim₂ hmem 0
      (fun k hk => hv₂_K k hk.1)
    rw [kAvgAt_of_K_inv ρ₂ 0 (Φ v₁) (fun k => hv₂_K k.val k.prop)] at h0
    exact hv₂_ne h0
  obtain ⟨e_mid⟩ := intertwiner_constituent_equiv ρ₁ ρ₂ Φ hsmooth₁ v₁ hv₁_K hdim₁ hv₂_ne
    h1_uniq.1.2.1 h2_uniq.1.2.1 hv₂_not_M
  refine ⟨⟨_, _, h1_uniq.1⟩, ⟨_, _, h2_uniq.1⟩, fun W₁ M₁ W₂ M₂ h₁ h₂ => ?_⟩
  obtain ⟨e₁⟩ := h1_uniq.2 W₁ M₁ h₁
  obtain ⟨e₂⟩ := h2_uniq.2 W₂ M₂ h₂
  exact ⟨e₁.trans (e_mid.trans e₂.symm)⟩

lemma main_proof_part2 (σ : E ≃ₐ[F] E) (hfin : Module.finrank F E = 2) (hσ : σ ≠ AlgEquiv.refl)
    (hσ_inv : ∀ x : E, σ (σ x) = x)
    (hunram : ∀ x : Fˣ, valInt E (Units.map (algebraMap F E).toMonoidHom x) = valInt F x)
    (γ : Eˣ →* ℂˣ) (hγ_unram : ∀ u : Eˣ, valInt E u = 0 → γ u = 1)
    (ψ : AddChar F ℂ) (hψ_triv : ∀ x : F, x ∈ memBall F 0 → ψ x = 1)
    (hψ_nontriv : ∃ x : Fˣ, valInt F x = -1 ∧ ψ (x : F) ≠ 1)
    (Ω : Representation ℂ (U2 F E σ) (SchwartzSpace E)) (hΩ : IsWeilRep F E σ hσ_inv γ ψ Ω) :
    (∃ W₁ M₁, IsUnramifiedConstituent Ω (maxCompact F E σ) W₁ M₁) ∧
    (∃ W₂ M₂, IsUnramifiedConstituent (parabolicInd F E σ γ) (maxCompact F E σ) W₂ M₂) ∧
    (∀ W₁ M₁ W₂ M₂
      (h₁ : IsUnramifiedConstituent Ω (maxCompact F E σ) W₁ M₁)
      (h₂ : IsUnramifiedConstituent (parabolicInd F E σ γ) (maxCompact F E σ) W₂ M₂),
      Nonempty (Representation.Equiv
        (subquotientRep Ω W₁ M₁ h₁.choose)
        (subquotientRep (parabolicInd F E σ γ) W₂ M₂ h₂.choose))) := by
  refine constituents_equiv_of_intertwiner Ω (parabolicInd F E σ γ)
    (weilToInd σ hfin hσ hσ_inv hunram γ hγ_unram ψ hψ_triv Ω hΩ)
    (weil_smooth σ hfin hσ hσ_inv hunram γ hγ_unram ψ hψ_triv Ω hΩ)
    (fun f => by
      obtain ⟨n, hn⟩ := f.prop.2
      exact ⟨n, fun k hk => Subtype.ext (funext fun g => hn k hk g)⟩)
    (phi0 E)
    (fun h0 => by
      have h1 := congrArg (fun f : SchwartzSpace E => f.val 0) h0
      classical simp [phi0] at h1)
    (weil_maxCompact_phi0 σ hfin hσ hσ_inv hunram γ hγ_unram ψ hψ_triv hψ_nontriv Ω hΩ)
    (fun φ hφ => ⟨φ.val 0, weil_K_inv_eq σ hfin hσ hσ_inv hunram γ ψ hψ_triv hψ_nontriv Ω hΩ φ hφ⟩)
    (fun h0 => by
      have h1 := congrArg (fun f : parabolicIndSpace F E σ γ => f.val 1) h0
      classical
      change (Ω 1 (phi0 E)).val 0 = 0 at h1
      simp [phi0] at h1)
    (fun f hf => ⟨f.val 1, ind_K_inv_eq σ hfin hσ hσ_inv hunram γ hγ_unram ψ hψ_triv hψ_nontriv Ω hΩ f hf⟩)

end UnramifiedConstituent

end MO406506

theorem OMA.solution : type_of% @OMA.S_mo_406506.main :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ σ hfin hσ hσ_inv hunram γ _ hγ_unram hγ_res ψ _ hψ_triv hψ_nontriv =>
    ⟨⟨MO406506.weilRep σ hfin hσ hσ_inv hunram γ hγ_unram hγ_res ψ hψ_triv hψ_nontriv,
      MO406506.weilRep_isWeilRep σ hfin hσ hσ_inv hunram γ hγ_unram hγ_res ψ hψ_triv hψ_nontriv⟩,
     fun Ω hΩ => MO406506.main_proof_part2 σ hfin hσ hσ_inv hunram γ hγ_unram ψ hψ_triv hψ_nontriv Ω hΩ⟩



