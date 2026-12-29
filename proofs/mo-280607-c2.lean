import OMAStatements.S_mo_280607_c2
import Mathlib
namespace OMA.P_mo_280607_c2
open MvPolynomial

variable {m : ℕ}

abbrev V (m k : ℕ) := homogeneousSubmodule (Fin m) ℂ k
noncomputable abbrev q (J : Ideal (MvPolynomial (Fin m) ℂ)) := (Ideal.Quotient.mkₐ ℂ J).toLinearMap
noncomputable def h (J : Ideal (MvPolynomial (Fin m) ℂ)) (k : ℕ) : ℕ :=
  Module.finrank ℂ ((V m k).map (q J))
noncomputable def g (J : Ideal (MvPolynomial (Fin m) ℂ)) (k : ℕ) : ℕ :=
  Module.finrank ℂ (V m k ⊓ LinearMap.ker (q J) : Submodule ℂ (MvPolynomial (Fin m) ℂ))
noncomputable def c (J : Ideal (MvPolynomial (Fin m) ℂ)) (f : MvPolynomial (Fin m) ℂ) (k : ℕ) : ℕ :=
  Module.finrank ℂ (V m k ⊓ LinearMap.ker (q J ∘ₗ LinearMap.mulRight ℂ f) :
    Submodule ℂ (MvPolynomial (Fin m) ℂ))

def Hom (J : Ideal (MvPolynomial (Fin m) ℂ)) : Prop :=
  ∀ p ∈ J, ∀ k, homogeneousComponent k p ∈ J

instance (k : ℕ) : FiniteDimensional ℂ (V m k) :=
  Module.Finite.iff_fg.2 (homogeneousSubmodule_fg _ _ k)

instance (k : ℕ) (T : Submodule ℂ (MvPolynomial (Fin m) ℂ)) :
    FiniteDimensional ℂ (V m k ⊓ T : Submodule ℂ (MvPolynomial (Fin m) ℂ)) :=
  Submodule.finiteDimensional_of_le inf_le_left

lemma rn {A B : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    (φ : A →ₗ[ℂ] B) (S : Submodule ℂ A) [FiniteDimensional ℂ S] :
    Module.finrank ℂ (S.map φ) + Module.finrank ℂ (S ⊓ LinearMap.ker φ : Submodule ℂ A)
      = Module.finrank ℂ S := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (φ.domRestrict S)
  rw [LinearMap.range_domRestrict] at h1
  rw [← h1]
  congr 1
  have e : LinearMap.ker (φ.domRestrict S) = (S ⊓ LinearMap.ker φ).comap S.subtype := by
    ext x; simp
  rw [e]
  exact (LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe inf_le_left)).symm

lemma mem_ker_q (J : Ideal (MvPolynomial (Fin m) ℂ)) (x : MvPolynomial (Fin m) ℂ) :
    x ∈ LinearMap.ker (q J) ↔ x ∈ J := by
  simp [q, LinearMap.mem_ker, Ideal.Quotient.eq_zero_iff_mem]

lemma comp_mul {f : MvPolynomial (Fin m) ℂ} {d : ℕ} (hf : f.IsHomogeneous d)
    (r : MvPolynomial (Fin m) ℂ) (k : ℕ) :
    homogeneousComponent (k + d) (r * f) = homogeneousComponent k r * f := by
  let _ := MvPolynomial.gradedAlgebra (σ := Fin m) (R := ℂ)
  have e : ∀ (p : MvPolynomial (Fin m) ℂ) (i : ℕ),
      (DirectSum.decompose (homogeneousSubmodule (Fin m) ℂ) p i : MvPolynomial (Fin m) ℂ)
        = homogeneousComponent i p := fun p i => decomposition.decompose'_apply p i
  simp only [← e]
  exact DirectSum.coe_decompose_mul_add_of_right_mem (homogeneousSubmodule (Fin m) ℂ)
    (a := r) (i := k) (b := f) (j := d) hf

lemma comp_mul_lt {f : MvPolynomial (Fin m) ℂ} {d : ℕ} (hf : f.IsHomogeneous d)
    (r : MvPolynomial (Fin m) ℂ) (k : ℕ) (hk : k < d) :
    homogeneousComponent k (r * f) = 0 := by
  let _ := MvPolynomial.gradedAlgebra (σ := Fin m) (R := ℂ)
  have e : ∀ (p : MvPolynomial (Fin m) ℂ) (i : ℕ),
      (DirectSum.decompose (homogeneousSubmodule (Fin m) ℂ) p i : MvPolynomial (Fin m) ℂ)
        = homogeneousComponent i p := fun p i => decomposition.decompose'_apply p i
  simp only [← e]
  exact DirectSum.coe_decompose_mul_of_right_mem_of_not_le (homogeneousSubmodule (Fin m) ℂ)
    (a := r) (b := f) (n := k) (i := d) hf (by omega)

lemma mem_sup {J : Ideal (MvPolynomial (Fin m) ℂ)} {f x : MvPolynomial (Fin m) ℂ} :
    x ∈ J ⊔ Ideal.span {f} ↔ ∃ j ∈ J, ∃ r, j + r * f = x := by
  simp only [Submodule.mem_sup, Ideal.mem_span_singleton']
  constructor
  · rintro ⟨j, hj, _, ⟨r, rfl⟩, h⟩; exact ⟨j, hj, r, h⟩
  · rintro ⟨j, hj, r, h⟩; exact ⟨j, hj, _, ⟨r, rfl⟩, h⟩

lemma Hom.sup {J : Ideal (MvPolynomial (Fin m) ℂ)} (hJ : Hom J) {f : MvPolynomial (Fin m) ℂ}
    {d : ℕ} (hf : f.IsHomogeneous d) : Hom (J ⊔ Ideal.span {f}) := by
  intro p hp k
  obtain ⟨j, hj, r, rfl⟩ := mem_sup.1 hp
  rw [map_add]
  rcases lt_or_ge k d with hk | hk
  · rw [comp_mul_lt hf r k hk, add_zero]
    exact Ideal.mem_sup_left (hJ j hj k)
  · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [comp_mul hf]
    exact mem_sup.2 ⟨_, hJ j hj _, _, rfl⟩

lemma hg (J : Ideal (MvPolynomial (Fin m) ℂ)) (k : ℕ) :
    h J k + g J k = Module.finrank ℂ (V m k) := rn (q J) (V m k)

lemma g_le_c (J : Ideal (MvPolynomial (Fin m) ℂ)) (f : MvPolynomial (Fin m) ℂ) (k : ℕ) :
    g J k ≤ c J f k := by
  apply Submodule.finrank_mono
  rintro x ⟨hx, hx2⟩
  refine ⟨hx, ?_⟩
  have := (mem_ker_q J x).1 hx2
  exact (mem_ker_q J (x * f)).2 (J.mul_mem_right _ this)

lemma step_lt {J : Ideal (MvPolynomial (Fin m) ℂ)} (hJ : Hom J) {f : MvPolynomial (Fin m) ℂ}
    {d : ℕ} (hf : f.IsHomogeneous d) {k : ℕ} (hk : k < d) :
    h (J ⊔ Ideal.span {f}) k = h J k := by
  have h1 := hg J k
  have h2 := hg (J ⊔ Ideal.span {f}) k
  have : g (J ⊔ Ideal.span {f}) k = g J k := by
    suffices this : V m k ⊓ LinearMap.ker (q (J ⊔ Ideal.span {f})) = V m k ⊓ LinearMap.ker (q J) by
      unfold g; rw [this]
    ext x
    simp only [Submodule.mem_inf, mem_ker_q]
    refine and_congr_right fun hx => ⟨fun h => ?_, fun h => Ideal.mem_sup_left h⟩
    obtain ⟨j, hj, r, rfl⟩ := mem_sup.1 h
    have := homogeneousComponent_of_mem (m := k) hx
    rw [if_pos rfl, map_add, comp_mul_lt hf r k hk, add_zero] at this
    rw [← this]
    exact hJ j hj k
  omega

lemma step_ge {J : Ideal (MvPolynomial (Fin m) ℂ)} (hJ : Hom J) {f : MvPolynomial (Fin m) ℂ}
    {d : ℕ} (hf : f.IsHomogeneous d) (k : ℕ) :
    h (J ⊔ Ideal.span {f}) (k + d) + h J k = h J (k + d) + (c J f k - g J k) := by
  have h1 := hg J k
  have h2 := hg J (k + d)
  have h3 := hg (J ⊔ Ideal.span {f}) (k + d)
  have h4 := g_le_c J f k
  have h5 := rn (q J ∘ₗ LinearMap.mulRight ℂ f) (V m k)
  have h6 := rn (q J) (V m (k + d) ⊓ LinearMap.ker (q (J ⊔ Ideal.span {f})))
  have e1 : (V m (k + d) ⊓ LinearMap.ker (q (J ⊔ Ideal.span {f}))) ⊓ LinearMap.ker (q J)
      = V m (k + d) ⊓ LinearMap.ker (q J) := by
    ext x
    simp only [Submodule.mem_inf, mem_ker_q]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, Ideal.mem_sup_left h.2⟩, h.2⟩⟩
  have e2 : (V m (k + d) ⊓ LinearMap.ker (q (J ⊔ Ideal.span {f}))).map (q J)
      = (V m k).map (q J ∘ₗ LinearMap.mulRight ℂ f) := by
    ext y
    simp only [Submodule.mem_map, Submodule.mem_inf, mem_ker_q]
    constructor
    · rintro ⟨x, ⟨hx, hx2⟩, rfl⟩
      obtain ⟨j, hj, r, rfl⟩ := mem_sup.1 hx2
      have := homogeneousComponent_of_mem (m := k + d) hx
      rw [if_pos rfl, map_add, comp_mul hf r k] at this
      refine ⟨homogeneousComponent k r, homogeneousComponent_mem k r, ?_⟩
      rw [← this]
      have h0 : q J (homogeneousComponent (k + d) j) = 0 := (mem_ker_q J _).2 (hJ j hj _)
      rw [map_add, h0, zero_add]
      rfl
    · rintro ⟨x, hx, rfl⟩
      refine ⟨x * f, ⟨IsHomogeneous.mul hx hf, ?_⟩, rfl⟩
      exact mem_sup.2 ⟨0, J.zero_mem, x, by simp⟩
  rw [e1, e2] at h6
  change _ + g J (k + d) = g (J ⊔ Ideal.span {f}) (k + d) at h6
  change _ + c J f k = _ at h5
  omega

lemma c_eq_iff {J : Ideal (MvPolynomial (Fin m) ℂ)} (hJ : Hom J) {f : MvPolynomial (Fin m) ℂ}
    {d : ℕ} (hf : f.IsHomogeneous d) :
    (∀ k, c J f k - g J k = 0) ↔ ∀ x, x * f ∈ J → x ∈ J := by
  constructor
  · intro H x hx
    have key : ∀ k, homogeneousComponent k x ∈ J := by
      intro k
      have hle : V m k ⊓ LinearMap.ker (q J) ≤
          V m k ⊓ LinearMap.ker (q J ∘ₗ LinearMap.mulRight ℂ f) := by
        rintro x ⟨hx, hx2⟩
        exact ⟨hx, (mem_ker_q J (x * f)).2 (J.mul_mem_right _ ((mem_ker_q J x).1 hx2))⟩
      have := Submodule.eq_of_le_of_finrank_le hle (Nat.sub_eq_zero_iff_le.1 (H k))
      have hm : homogeneousComponent k x ∈
          V m k ⊓ LinearMap.ker (q J ∘ₗ LinearMap.mulRight ℂ f) := by
        refine ⟨homogeneousComponent_mem k x, (mem_ker_q J _).2 ?_⟩
        change homogeneousComponent k x * f ∈ J
        rw [← comp_mul hf]
        exact hJ _ hx _
      rw [← this] at hm
      exact (mem_ker_q J _).1 hm.2
    rw [← sum_homogeneousComponent x]
    exact J.sum_mem fun k _ => key k
  · intro H k
    apply Nat.sub_eq_zero_of_le
    apply Submodule.finrank_mono
    rintro x ⟨hx, hx2⟩
    exact ⟨hx, (mem_ker_q J x).2 (H x ((mem_ker_q J (x * f)).1 hx2))⟩

lemma finrank_V (hm : 0 < m) (k : ℕ) :
    Module.finrank ℂ (V m k) = Nat.choose (m - 1 + k) (m - 1) := by
  classical
  have e : V m k = restrictSupport ℂ {d : Fin m →₀ ℕ | d.degree = k} :=
    homogeneousSubmodule_eq_finsupp_supported _ _ _
  have hs : {d : Fin m →₀ ℕ | d.degree = k} =
      (((Finset.univ : Finset (Fin m)).finsuppAntidiag k : Finset _) : Set (Fin m →₀ ℕ)) := by
    ext d; simp [Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum]
  rw [e, hs, Module.finrank_eq_card_basis (basisRestrictSupport ℂ _)]
  simp only [Finset.coe_sort_coe, Fintype.card_coe, Finset.card_finsuppAntidiag_nat_eq_choose,
    Finset.card_univ, Fintype.card_fin]
  rw [show m + k - 1 = m - 1 + k by omega, Nat.choose_symm_add]

/-! power series -/
open PowerSeries in
noncomputable def HS (J : Ideal (MvPolynomial (Fin m) ℂ)) : PowerSeries ℚ :=
  PowerSeries.mk fun k => (h J k : ℚ)

noncomputable def AS (J : Ideal (MvPolynomial (Fin m) ℂ)) (f : MvPolynomial (Fin m) ℂ) :
    PowerSeries ℚ := PowerSeries.mk fun k => ((c J f k - g J k : ℕ) : ℚ)

lemma HS_step {J : Ideal (MvPolynomial (Fin m) ℂ)} (hJ : Hom J) {f : MvPolynomial (Fin m) ℂ}
    {d : ℕ} (hf : f.IsHomogeneous d) :
    HS (J ⊔ Ideal.span {f}) = (1 - PowerSeries.X ^ d) * HS J + PowerSeries.X ^ d * AS J f := by
  ext k
  rw [sub_mul, one_mul, map_add, map_sub, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul']
  simp only [HS, AS, PowerSeries.coeff_mk]
  split_ifs with hk
  · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le' hk
    have := step_ge hJ hf e
    rw [Nat.add_sub_cancel]
    have h2 : ((h (J ⊔ Ideal.span {f}) (e + d) + h J e : ℕ) : ℚ)
      = ((h J (e + d) + (c J f e - g J e) : ℕ) : ℚ) := by rw [this]
    push_cast at h2 ⊢
    linarith
  · rw [step_lt hJ hf (by omega)]; simp

lemma h_bot (k : ℕ) : h (⊥ : Ideal (MvPolynomial (Fin m) ℂ)) k = Module.finrank ℂ (V m k) := by
  rw [← hg ⊥ k]
  have : V m k ⊓ LinearMap.ker (q (⊥ : Ideal (MvPolynomial (Fin m) ℂ))) = ⊥ := by
    ext x
    simp only [Submodule.mem_inf, mem_ker_q, Submodule.mem_bot]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ Submodule.zero_mem _, h⟩⟩
  simp [g, this]

lemma HS_bot (hm : 0 < m) :
    HS (⊥ : Ideal (MvPolynomial (Fin m) ℂ)) * (1 - PowerSeries.X) ^ m = 1 := by
  have : HS (⊥ : Ideal (MvPolynomial (Fin m) ℂ)) = (PowerSeries.invOneSubPow ℚ m).val := by
    rw [PowerSeries.invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos _ _ hm]
    ext k
    simp [HS, h_bot, finrank_V hm]
  rw [this, ← PowerSeries.invOneSubPow_inv_eq_one_sub_pow]
  exact (PowerSeries.invOneSubPow ℚ m).val_inv

/-- zero, or first nonzero coefficient positive -/
def Pos (D : PowerSeries ℚ) : Prop :=
  D = 0 ∨ ∃ e, (∀ i < e, PowerSeries.coeff i D = 0) ∧ 0 < PowerSeries.coeff e D

lemma pos_step {D A : PowerSeries ℚ} {d : ℕ} (hd : 0 < d) (hD : Pos D)
    (hA : ∀ k, 0 ≤ PowerSeries.coeff k A) :
    Pos ((1 - PowerSeries.X ^ d) * D + PowerSeries.X ^ d * A) ∧
    ((1 - PowerSeries.X ^ d) * D + PowerSeries.X ^ d * A = 0 → D = 0 ∧ A = 0) := by
  have pA : ∀ B : PowerSeries ℚ, (∀ k, 0 ≤ PowerSeries.coeff k B) → B ≠ 0 →
      ∃ e, (∀ i < e, PowerSeries.coeff i B = 0) ∧ 0 < PowerSeries.coeff e B := by
    intro B hB h0
    have hex : ∃ e, PowerSeries.coeff e B ≠ 0 := by
      by_contra hc
      push Not at hc
      exact h0 (by ext k; simpa using hc k)
    classical
    refine ⟨Nat.find hex, fun i hi => not_not.1 (Nat.find_min hex hi), ?_⟩
    exact lt_of_le_of_ne (hB _) (Nat.find_spec hex).symm
  rcases hD with rfl | ⟨e, h1, h2⟩
  · rw [mul_zero, zero_add]
    constructor
    · by_cases h0 : A = 0
      · left; simp [h0]
      · right
        apply pA
        · intro k; rw [PowerSeries.coeff_X_pow_mul']; split_ifs <;> simp [hA]
        · exact mul_ne_zero (pow_ne_zero _ PowerSeries.X_ne_zero) h0
    · intro h
      exact ⟨rfl, (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ PowerSeries.X_ne_zero)⟩
  · have co : ∀ k ≤ e, PowerSeries.coeff k ((1 - PowerSeries.X ^ d) * D + PowerSeries.X ^ d * A)
        = PowerSeries.coeff k D + if d ≤ k then PowerSeries.coeff (k - d) A else 0 := by
      intro k hk
      rw [sub_mul, one_mul, map_add, map_sub, PowerSeries.coeff_X_pow_mul',
        PowerSeries.coeff_X_pow_mul']
      split_ifs with h
      · rw [h1 (k - d) (by omega), sub_zero]
      · simp
    have hpos : 0 < PowerSeries.coeff e ((1 - PowerSeries.X ^ d) * D + PowerSeries.X ^ d * A) := by
      rw [co e le_rfl]
      have : (0 : ℚ) ≤ if d ≤ e then PowerSeries.coeff (e - d) A else 0 := by
        split_ifs <;> simp [hA]
      linarith
    constructor
    · right
      classical
      have hex : ∃ i, PowerSeries.coeff i
          ((1 - PowerSeries.X ^ d) * D + PowerSeries.X ^ d * A) ≠ 0 := ⟨e, hpos.ne'⟩
      refine ⟨Nat.find hex, fun i hi => not_not.1 (Nat.find_min hex hi), ?_⟩
      have hle : Nat.find hex ≤ e := Nat.find_le hpos.ne'
      refine lt_of_le_of_ne ?_ (Nat.find_spec hex).symm
      rw [co _ hle]
      have : (0 : ℚ) ≤ if d ≤ Nat.find hex then PowerSeries.coeff (Nat.find hex - d) A else 0 := by
        split_ifs <;> simp [hA]
      have h3 : 0 ≤ PowerSeries.coeff (Nat.find hex) D := by
        rcases hle.lt_or_eq with h | h
        · rw [h1 _ h]
        · rw [h]; exact h2.le
      linarith
    · intro h
      rw [h] at hpos
      simp at hpos

lemma AS_nonneg (J : Ideal (MvPolynomial (Fin m) ℂ)) (f : MvPolynomial (Fin m) ℂ) (k : ℕ) :
    0 ≤ PowerSeries.coeff k (AS J f) := by simp [AS]

lemma AS_eq_zero {J : Ideal (MvPolynomial (Fin m) ℂ)} (hJ : Hom J) {f : MvPolynomial (Fin m) ℂ}
    {d : ℕ} (hf : f.IsHomogeneous d) : AS J f = 0 ↔ ∀ x, x * f ∈ J → x ∈ J := by
  rw [← c_eq_iff hJ hf, PowerSeries.ext_iff]
  refine forall_congr' fun k => ?_
  simp only [AS, PowerSeries.coeff_mk, map_zero, Nat.cast_eq_zero]

lemma smulReg_iff (J : Ideal (MvPolynomial (Fin m) ℂ)) (f : MvPolynomial (Fin m) ℂ) :
    IsSMulRegular (MvPolynomial (Fin m) ℂ ⧸ (J • ⊤ : Submodule (MvPolynomial (Fin m) ℂ)
      (MvPolynomial (Fin m) ℂ))) f ↔ ∀ x, x * f ∈ J → x ∈ J := by
  rw [isSMulRegular_iff_right_eq_zero_of_smul]
  constructor
  · intro H x hx
    have := H (Submodule.Quotient.mk x) (by
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      simpa [mul_comm] using hx)
    rw [Submodule.Quotient.mk_eq_zero] at this
    simpa using this
  · intro H y
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
      Submodule.Quotient.mk_eq_zero]
    intro hx
    simpa using H x (by simpa [mul_comm] using hx)

lemma weak_append (rs : List (MvPolynomial (Fin m) ℂ)) (f : MvPolynomial (Fin m) ℂ) :
    RingTheory.Sequence.IsWeaklyRegular (MvPolynomial (Fin m) ℂ) (rs ++ [f]) ↔
      RingTheory.Sequence.IsWeaklyRegular (MvPolynomial (Fin m) ℂ) rs ∧
        ∀ x, x * f ∈ Ideal.ofList rs → x ∈ Ideal.ofList rs := by
  rw [← smulReg_iff]
  constructor
  · intro H
    constructor
    · constructor
      intro i hi
      have := H.regular_mod_prev i (by simp; omega)
      rwa [List.take_append_of_le_length hi.le, List.getElem_append_left hi] at this
    · have := H.regular_mod_prev rs.length (by simp)
      have t : (rs ++ [f]).take rs.length = rs := by simp
      rw [t] at this
      simpa using this
  · rintro ⟨H1, H2⟩
    constructor
    intro i hi
    rcases Nat.lt_or_ge i rs.length with h | h
    · have := H1.regular_mod_prev i h
      rwa [List.take_append_of_le_length h.le, List.getElem_append_left h]
    · obtain rfl : i = rs.length := by simp at hi; omega
      have t : (rs ++ [f]).take rs.length = rs := by simp
      rw [t]
      simpa using H2

lemma key {d : ℕ} (hd : 0 < d) (rs : List (MvPolynomial (Fin m) ℂ)) :
    (∀ f ∈ rs, f.IsHomogeneous d) →
    Hom (Ideal.ofList rs) ∧
    Pos (HS (Ideal.ofList rs) - (1 - PowerSeries.X ^ d) ^ rs.length * HS (⊥ : Ideal (MvPolynomial (Fin m) ℂ))) ∧
    (HS (Ideal.ofList rs) - (1 - PowerSeries.X ^ d) ^ rs.length * HS (⊥ : Ideal (MvPolynomial (Fin m) ℂ)) = 0 ↔
      RingTheory.Sequence.IsWeaklyRegular (MvPolynomial (Fin m) ℂ) rs) := by
  induction rs using List.reverseRecOn with
  | nil =>
    intro _
    refine ⟨?_, ?_, ?_⟩
    · intro p hp k
      simp only [Ideal.ofList_nil, Ideal.mem_bot] at hp ⊢
      simp [hp]
    · left; simp
    · simp only [Ideal.ofList_nil, List.length_nil, pow_zero, one_mul, sub_self, true_iff]
      exact ⟨fun i hi => absurd hi (by simp)⟩
  | append_singleton rs f ih =>
    intro H
    obtain ⟨i1, i2, i3⟩ := ih fun g hg => H g (by simp [hg])
    have hf : f.IsHomogeneous d := H f (by simp)
    have e : Ideal.ofList (rs ++ [f]) = Ideal.ofList rs ⊔ Ideal.span {f} := by
      rw [Ideal.ofList_append, Ideal.ofList_singleton]
    have e2 : HS (Ideal.ofList (rs ++ [f])) -
        (1 - PowerSeries.X ^ d) ^ (rs ++ [f]).length * HS (⊥ : Ideal (MvPolynomial (Fin m) ℂ)) =
        (1 - PowerSeries.X ^ d) * (HS (Ideal.ofList rs) -
          (1 - PowerSeries.X ^ d) ^ rs.length * HS (⊥ : Ideal (MvPolynomial (Fin m) ℂ)))
          + PowerSeries.X ^ d * AS (Ideal.ofList rs) f := by
      rw [e, HS_step i1 hf, List.length_append, List.length_singleton, pow_succ]
      ring
    have := pos_step hd i2 (AS_nonneg (Ideal.ofList rs) f)
    refine ⟨e ▸ i1.sup hf, e2 ▸ this.1, ?_⟩
    rw [e2, weak_append, ← i3, ← AS_eq_zero i1 hf]
    exact ⟨this.2, fun h => by rw [h.1, h.2]; simp⟩

lemma coeff_pow_mul {d : ℕ} (hd : 0 < d) (p : ℕ) (B : PowerSeries ℚ) :
    PowerSeries.coeff 0 ((1 - PowerSeries.X ^ d) ^ p * B) = PowerSeries.coeff 0 B ∧
    PowerSeries.coeff d ((1 - PowerSeries.X ^ d) ^ p * B) =
      PowerSeries.coeff d B - p * PowerSeries.coeff 0 B := by
  induction p with
  | zero => simp
  | succ p ih =>
    have e : (1 - PowerSeries.X ^ d) ^ (p + 1) * B = (1 - PowerSeries.X ^ d) ^ p * B -
      PowerSeries.X ^ d * ((1 - PowerSeries.X ^ d) ^ p * B) := by ring
    rw [e, map_sub, map_sub, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul',
      if_neg (by omega), if_pos le_rfl, Nat.sub_self, ih.1, ih.2]
    push_cast
    exact ⟨by ring, by ring⟩

lemma exists_list {d : ℕ} (F : Finset (MvPolynomial (Fin m) ℂ))
    (hF : ∀ f ∈ F, f.IsHomogeneous d) :
    ∃ rs : List (MvPolynomial (Fin m) ℂ), (∀ f ∈ rs, f.IsHomogeneous d) ∧
      rs.length = g (Ideal.span (F : Set (MvPolynomial (Fin m) ℂ))) d ∧
      Ideal.ofList rs = Ideal.span (F : Set (MvPolynomial (Fin m) ℂ)) := by
  set I := Ideal.span (F : Set (MvPolynomial (Fin m) ℂ)) with hI
  let b := Module.finBasis ℂ (V m d ⊓ LinearMap.ker (q I) : Submodule ℂ (MvPolynomial (Fin m) ℂ))
  refine ⟨List.ofFn fun i => (b i : MvPolynomial (Fin m) ℂ), ?_, ?_, ?_⟩
  · intro f hf
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hf
    exact (b i).2.1
  · simp [g]
  · apply le_antisymm
    · refine Ideal.span_le.2 ?_
      intro f hf
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hf
      exact (mem_ker_q I _).1 (b i).2.2
    · refine Ideal.span_le.2 ?_
      intro f hf
      have hfW : f ∈ V m d ⊓ LinearMap.ker (q I) :=
        ⟨hF f hf, (mem_ker_q I f).2 (Ideal.subset_span hf)⟩
      have := b.sum_repr ⟨f, hfW⟩
      have h2 := congrArg Subtype.val this
      simp only [Submodule.coe_sum, Submodule.coe_smul] at h2
      rw [← h2]
      refine Ideal.sum_mem _ fun i _ => ?_
      rw [MvPolynomial.smul_eq_C_mul]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (List.mem_ofFn.2 ⟨i, rfl⟩))

lemma ne_top {d : ℕ} (hd : 0 < d) (F : Finset (MvPolynomial (Fin m) ℂ))
    (hF : ∀ f ∈ F, f.IsHomogeneous d) : Ideal.span (F : Set (MvPolynomial (Fin m) ℂ)) ≠ ⊤ := by
  intro h
  have hle : Ideal.span (F : Set (MvPolynomial (Fin m) ℂ)) ≤
      RingHom.ker (constantCoeff : MvPolynomial (Fin m) ℂ →+* ℂ) := by
    refine Ideal.span_le.2 fun f hf => ?_
    change constantCoeff f = 0
    rw [constantCoeff_eq]
    exact (hF f hf).coeff_eq_zero (by simp; omega)
  rw [h] at hle
  have : (1 : MvPolynomial (Fin m) ℂ) ∈ RingHom.ker (constantCoeff : MvPolynomial (Fin m) ℂ →+* ℂ) :=
    hle trivial
  simp [RingHom.mem_ker] at this

lemma toPS (hm : 0 < m) {d : ℕ} (hd : 0 < d) (H : PowerSeries ℚ) (n : ℤ) :
    (H : LaurentSeries ℚ) =
    (1 - ((PowerSeries.X : PowerSeries ℚ) : LaurentSeries ℚ) ^ d) ^ n /
      (1 - ((PowerSeries.X : PowerSeries ℚ) : LaurentSeries ℚ)) ^ m ↔
    (∃ N : ℕ, n = N ∧ H = (1 - PowerSeries.X ^ d) ^ N * HS (⊥ : Ideal (MvPolynomial (Fin m) ℂ))) ∨
    (∃ N : ℕ, n = -(N + 1 : ℕ) ∧
      (1 - PowerSeries.X ^ d) ^ (N + 1) * H = HS (⊥ : Ideal (MvPolynomial (Fin m) ℂ))) := by
  have hinj : Function.Injective (HahnSeries.ofPowerSeries ℤ ℚ) := HahnSeries.ofPowerSeries_injective
  have hP := HS_bot hm
  set P := HS (⊥ : Ideal (MvPolynomial (Fin m) ℂ))
  have hP' : HahnSeries.ofPowerSeries ℤ ℚ P *
      (1 - HahnSeries.ofPowerSeries ℤ ℚ PowerSeries.X) ^ m = 1 := by
    rw [← map_one (HahnSeries.ofPowerSeries ℤ ℚ), ← map_sub, ← map_pow, ← map_mul, hP]
  have h1 : (1 - HahnSeries.ofPowerSeries ℤ ℚ PowerSeries.X) ^ m ≠ 0 := right_ne_zero_of_mul_eq_one hP'
  have hPi : ((1 - HahnSeries.ofPowerSeries ℤ ℚ PowerSeries.X) ^ m)⁻¹ =
    HahnSeries.ofPowerSeries ℤ ℚ P := inv_eq_of_mul_eq_one_left hP'
  have h2 : (1 - HahnSeries.ofPowerSeries ℤ ℚ PowerSeries.X ^ d) ≠ 0 := by
    rw [← map_one (HahnSeries.ofPowerSeries ℤ ℚ), ← map_pow, ← map_sub]
    intro h
    have := hinj (h.trans (map_zero _).symm)
    have := congrArg (PowerSeries.coeff 0) this
    simp [zero_pow hd.ne'] at this
  change HahnSeries.ofPowerSeries ℤ ℚ H = (1 - HahnSeries.ofPowerSeries ℤ ℚ PowerSeries.X ^ d) ^ n /
      (1 - HahnSeries.ofPowerSeries ℤ ℚ PowerSeries.X) ^ m ↔ _
  rw [div_eq_mul_inv, hPi]
  rcases n with N | N
  · have : (∃ M : ℕ, Int.ofNat N = -(M + 1 : ℕ) ∧ (1 - PowerSeries.X ^ d) ^ (M + 1) * H = P) ↔ False := by
      constructor
      · rintro ⟨M, h, -⟩
        simp only [Int.ofNat_eq_natCast] at h; omega
      · exact False.elim
    rw [this, or_false]
    constructor
    · intro h
      refine ⟨N, rfl, hinj ?_⟩
      rw [h]; simp
    · rintro ⟨M, h, rfl⟩
      simp only [Int.ofNat_eq_natCast, Nat.cast_inj] at h
      subst h; simp
  · have : (∃ M : ℕ, Int.negSucc N = (M : ℤ) ∧ H = (1 - PowerSeries.X ^ d) ^ M * P) ↔ False := by
      constructor
      · rintro ⟨M, h, -⟩; omega
      · exact False.elim
    rw [this, false_or, zpow_negSucc]
    have e : (∃ M : ℕ, Int.negSucc N = -(M + 1 : ℕ) ∧ (1 - PowerSeries.X ^ d) ^ (M + 1) * H = P) ↔
        (1 - PowerSeries.X ^ d) ^ (N + 1) * H = P := by
      constructor
      · rintro ⟨M, h, h'⟩
        obtain rfl : N = M := by omega
        exact h'
      · intro h; exact ⟨N, by omega, h⟩
    rw [e, ← hinj.eq_iff, map_mul, map_pow, map_sub, map_one, map_pow,
      eq_inv_mul_iff_mul_eq₀ (pow_ne_zero _ h2)]

end OMA.P_mo_280607_c2

open MvPolynomial OMA.S_mo_280607_c2 OMA.P_mo_280607_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_280607_c2.main := by
  intro m d hm hd F hF
  obtain ⟨rs0, r1, r2, r3⟩ := exists_list F hF
  have hne := ne_top hd F hF
  set I := Ideal.span (F : Set (MvPolynomial (Fin m) ℂ))
  have hv0 : Module.finrank ℂ (V m 0) = 1 := by rw [finrank_V hm]; simp
  have hvd := hg I d
  have cb : ∀ k, PowerSeries.coeff k (HS (⊥ : Ideal (MvPolynomial (Fin m) ℂ))) =
      (Module.finrank ℂ (V m k) : ℚ) := fun k => by simp [HS, h_bot]
  have ci : ∀ k, PowerSeries.coeff k (HS I) = (h I k : ℚ) := fun k => by simp [HS]
  constructor
  · rintro ⟨n, hn⟩
    change (HS I : LaurentSeries ℚ) = _ at hn
    rcases (toPS hm hd _ _).1 hn with ⟨N, -, hN⟩ | ⟨N, -, hN⟩
    · have e := (coeff_pow_mul hd N (HS (⊥ : Ideal (MvPolynomial (Fin m) ℂ)))).2
      rw [← hN, ci, cb, cb, hv0, ← hvd] at e
      push_cast at e
      have hgN : g I d = N := by
        have : (g I d : ℚ) = N := by linarith
        exact_mod_cast this
      refine ⟨rs0, r1, ⟨(key hd rs0 r1).2.2.1 ?_, ?_⟩, r3⟩
      · rw [r3, r2, hgN, hN, sub_self]
      · rw [r3]; simpa using hne.symm
    · exfalso
      have e := coeff_pow_mul hd (N + 1) (HS I)
      rw [hN, ci, ci, cb, cb, hv0, ← hvd] at e
      obtain ⟨e1, e2⟩ := e
      rw [← e1] at e2
      push_cast at e2
      have : (0 : ℚ) ≤ g I d := by positivity
      have : (0 : ℚ) ≤ N := by positivity
      linarith
  · rintro ⟨rs, h1, h2, h3⟩
    refine ⟨rs.length, ?_⟩
    change (HS I : LaurentSeries ℚ) = _
    refine (toPS hm hd _ _).2 (Or.inl ⟨rs.length, rfl, ?_⟩)
    have := (key hd rs h1).2.2.2 h2.toIsWeaklyRegular
    rw [h3] at this
    exact sub_eq_zero.1 this
