import OMAStatements.S_mo_351533

open MvPolynomial OMA.S_mo_351533

namespace OMA.S_mo_351533
noncomputable section
variable {n : ℕ}

private lemma sgn_sq (σ : Equiv.Perm (Fin n)) : sgn σ * sgn σ = 1 := by
  unfold sgn
  rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
  simp

private lemma act_mul (σ τ : Equiv.Perm (Fin n)) (p : P n) :
    act σ (act τ p) = act (σ * τ) p := by
  unfold act
  rw [rename_rename]
  rfl

private def altSum (p : P n) : P n :=
  ∑ σ : Equiv.Perm (Fin n), sgn σ • act σ p

private lemma altSum_mem (p : P n) : altSum p ∈ alternants n := by
  intro τ
  unfold altSum
  rw [map_sum, Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ ?_
  intro σ
  change act τ (sgn σ • act σ p) = sgn τ • sgn (τ * σ) • act (τ * σ) p
  have h : sgn (τ * σ) = sgn τ * sgn σ := by simp [sgn]
  rw [map_smul, act_mul, smul_smul, h, ← mul_assoc, sgn_sq, one_mul]

private lemma altSum_add (p q : P n) : altSum (p + q) = altSum p + altSum q := by
  simp only [altSum, map_add, smul_add, Finset.sum_add_distrib]

private def groupSize (n : ℕ) : ℂ := Fintype.card (Equiv.Perm (Fin n))

private lemma groupSize_ne (n : ℕ) : groupSize n ≠ 0 := by
  unfold groupSize
  exact_mod_cast Fintype.card_ne_zero

private lemma altSum_fixed {a : P n} (ha : a ∈ alternants n) :
    altSum a = groupSize n • a := by
  unfold altSum groupSize
  have he (σ : Equiv.Perm (Fin n)) : act σ a = sgn σ • a := ha σ
  simp only [he, smul_smul, sgn_sq, one_smul, Finset.sum_const, Finset.card_univ,
    Nat.cast_smul_eq_nsmul]

/-- 在理想的生成元的任意倍数上验证加法封闭的条件。 -/
private lemma on_span {s : Set (P n)} {x : P n} (hx : x ∈ Ideal.span s)
    (D : P n → Prop) (hz : D 0) (ha : ∀ a b, D a → D b → D (a + b))
    (hm : ∀ a ∈ s, ∀ r, D (r * a)) : D x := by
  suffices ∀ r : P n, D (r * x) by simpa only [one_mul] using this 1
  change x ∈ Submodule.span (P n) s at hx
  induction hx using Submodule.span_induction with
  | mem a h => exact hm a h
  | zero => simpa using hz
  | add a b _ _ ih jh =>
    intro r
    rw [mul_add]
    exact ha _ _ (ih r) (jh r)
  | smul c a _ ih =>
    intro r
    rw [smul_eq_mul, ← mul_assoc]
    exact ih (r * c)

private lemma act_stable {p : P n} (hp : p ∈ invariantsPlus n) (σ : Equiv.Perm (Fin n)) :
    act σ p ∈ invariantsPlus n := by
  unfold invariantsPlus at hp
  refine on_span hp (fun x => act σ x ∈ invariantsPlus n) ?_ ?_ ?_
  · simp
  · intro x y hx hy
    rw [map_add]
    exact Ideal.add_mem _ hx hy
  · intro a ha r
    rw [map_mul, ha.2 σ]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ha)

private lemma sign_iff (p : P n) :
    Ideal.Quotient.mk (invariantsPlus n) p ∈ signPart n ↔
      ∀ σ, Ideal.Quotient.mk (invariantsPlus n) (act σ p) =
        sgn σ • Ideal.Quotient.mk (invariantsPlus n) p := by
  let q := Ideal.Quotient.mkₐ ℂ (invariantsPlus n)
  constructor
  · rintro ⟨a, ha, he⟩ σ
    change Ideal.Quotient.mk (invariantsPlus n) a = Ideal.Quotient.mk (invariantsPlus n) p at he
    have h := act_stable (Ideal.Quotient.eq.mp he) σ
    rw [map_sub] at h
    have he' := Ideal.Quotient.eq.mpr h
    rw [← he', ← he]
    change q (act σ a) = sgn σ • q a
    rw [ha σ, map_smul]
  · intro hp
    have h : q (altSum p) = groupSize n • q p := by
      unfold altSum groupSize
      rw [map_sum]
      have ht (σ : Equiv.Perm (Fin n)) : q (sgn σ • act σ p) = q p := by
        have hσ : q (act σ p) = sgn σ • q p := hp σ
        rw [map_smul, hσ, smul_smul, sgn_sq, one_smul]
      simp only [ht, Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]
    refine ⟨(groupSize n)⁻¹ • altSum p, (alternants n).smul_mem _ (altSum_mem p), ?_⟩
    change q ((groupSize n)⁻¹ • altSum p) = q p
    rw [map_smul, h, inv_smul_smul₀ (groupSize_ne n)]

private abbrev m (n : ℕ) : Ideal (P n) := RingHom.ker constantCoeff

private lemma proj_invariants {p : P n} (hp : p ∈ invariantsPlus n) :
    altSum p ∈ m n * J n := by
  unfold invariantsPlus at hp
  refine on_span hp (fun x => altSum x ∈ m n * J n) ?_ ?_ ?_
  · simp [altSum]
  · intro x y hx hy
    rw [altSum_add]
    exact Ideal.add_mem _ hx hy
  · intro a ha r
    have he : altSum (r * a) = a * altSum r := by
      unfold altSum
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [map_mul, ha.2 σ, mul_comm _ a, mul_smul_comm]
    rw [he]
    exact Ideal.mul_mem_mul (RingHom.mem_ker.mpr ha.1) (Ideal.subset_span (altSum_mem r))

private lemma proj_product {c a : P n} (hc : c ∈ m n) (ha : a ∈ alternants n) :
    altSum (c * a) ∈ invariantsPlus n := by
  let b : P n := ∑ σ : Equiv.Perm (Fin n), act σ c
  have hb : b ∈ invariantsPlus n := by
    apply Ideal.subset_span
    constructor
    · have hc' : constantCoeff c = 0 := hc
      simp [b, act, constantCoeff_rename, hc']
    · intro τ
      unfold b
      rw [map_sum]
      exact Fintype.sum_equiv (Equiv.mulLeft τ) _ _ (fun σ => act_mul τ σ c)
  have he : altSum (c * a) = b * a := by
    unfold altSum b
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [map_mul, ha σ, mul_smul_comm, smul_smul, sgn_sq, one_smul]
  rw [he]
  exact Ideal.mul_mem_right _ _ hb

private lemma proj_relations {p : P n} (hp : p ∈ m n * J n) :
    altSum p ∈ invariantsPlus n := by
  refine Submodule.mul_induction_on hp ?_ ?_
  · intro c hc x hx
    unfold J at hx
    refine on_span hx (fun y => altSum (c * y) ∈ invariantsPlus n) ?_ ?_ ?_
    · simp [altSum]
    · intro y z hy hz
      rw [mul_add, altSum_add]
      exact Ideal.add_mem _ hy hz
    · intro a ha r
      rw [← mul_assoc]
      exact proj_product (Ideal.mul_mem_right _ _ hc) ha
  · intro x y hx hy
    rw [altSum_add]
    exact Ideal.add_mem _ hx hy

private lemma alt_kernel {a : P n} (ha : a ∈ alternants n) :
    a ∈ invariantsPlus n ↔ a ∈ m n * J n := by
  have cancel (I : Ideal (P n)) (h : altSum a ∈ I) : a ∈ I := by
    have ht := I.smul_of_tower_mem (groupSize n)⁻¹ h
    rwa [altSum_fixed ha, inv_smul_smul₀ (groupSize_ne n)] at ht
  exact ⟨fun h => cancel _ (proj_invariants h), fun h => cancel _ (proj_relations h)⟩

/-- 模原点处的极大理想乘 J，所有系数都可取为常数。 -/
private lemma representative {x : P n} (hx : x ∈ J n) :
    ∃ a ∈ alternants n, x - a ∈ m n * J n := by
  unfold J at hx
  refine on_span hx (fun y => ∃ a ∈ alternants n, y - a ∈ m n * J n) ?_ ?_ ?_
  · exact ⟨0, (alternants n).zero_mem, by simp⟩
  · rintro y z ⟨a, ha, hya⟩ ⟨b, hb, hzb⟩
    refine ⟨a + b, (alternants n).add_mem ha hb, ?_⟩
    rw [add_sub_add_comm]
    exact Ideal.add_mem _ hya hzb
  · intro a ha r
    refine ⟨constantCoeff r • a, (alternants n).smul_mem _ ha, ?_⟩
    rw [smul_eq_C_mul, ← sub_mul]
    refine Ideal.mul_mem_mul ?_ (Ideal.subset_span ha)
    rw [RingHom.mem_ker, map_sub, constantCoeff_C, sub_self]

private lemma denom_sub_one {d : P n} (hd : d ∈ Submonoid.powers (torusDenom n)) :
    d - 1 ∈ m n := by
  obtain ⟨k, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp hd
  rw [RingHom.mem_ker]
  simp [torusDenom]

private lemma localization_kernel {a : P n} (ha : a ∈ J n) :
    algebraMap (P n) (Laurent n) a ∈ relations n ↔ a ∈ m n * J n := by
  constructor
  · intro h
    obtain ⟨d, hd, hd'⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff
      (Submonoid.powers (torusDenom n)) (Laurent n) (m n * J n) a).mp h
    have hsub := Ideal.mul_mem_mul (denom_sub_one hd) ha
    rw [sub_mul, one_mul] at hsub
    simpa only [sub_sub_cancel] using (m n * J n).sub_mem hd' hsub
  · exact fun h => Ideal.mem_map_of_mem _ h

private lemma localized_representative {z : Laurent n}
    (hz : z ∈ (J n).map (algebraMap (P n) (Laurent n))) :
    ∃ a ∈ alternants n, Ideal.Quotient.mk (relations n) (algebraMap (P n) (Laurent n) a) =
      Ideal.Quotient.mk (relations n) z := by
  let ι := algebraMap (P n) (Laurent n)
  obtain ⟨⟨⟨x, hx⟩, ⟨d, hd⟩⟩, he⟩ := (IsLocalization.mem_map_algebraMap_iff
    (Submonoid.powers (torusDenom n)) (Laurent n)).mp hz
  change z * ι d = ι x at he
  obtain ⟨a, ha, hxa⟩ := representative hx
  have hzx : ι x - z ∈ relations n := by
    have ht : ι (d - 1) * z ∈ relations n := by
      unfold relations
      rw [Ideal.map_mul]
      exact Ideal.mul_mem_mul (Ideal.mem_map_of_mem ι (denom_sub_one hd)) hz
    rwa [map_sub, map_one, sub_mul, one_mul, mul_comm, he] at ht
  have hax : ι x - ι a ∈ relations n := by
    rw [← map_sub]
    exact Ideal.mem_map_of_mem ι hxa
  exact ⟨a, ha, (Ideal.Quotient.eq.mpr hax).symm.trans (Ideal.Quotient.eq.mpr hzx)⟩

private def toSign (n : ℕ) : alternants n →ₗ[ℂ] signPart n :=
  LinearMap.codRestrict (signPart n)
    ((Ideal.Quotient.mkₐ ℂ (invariantsPlus n)).toLinearMap.comp (alternants n).subtype)
    (fun a => ⟨a.val, a.property, rfl⟩)

private def toFiber (n : ℕ) : alternants n →ₗ[ℂ] fiber n :=
  LinearMap.codRestrict (fiber n)
    (((Ideal.Quotient.mkₐ ℂ (relations n)).comp
      (IsScalarTower.toAlgHom ℂ (P n) (Laurent n))).toLinearMap.comp (alternants n).subtype)
    (fun a => ⟨algebraMap (P n) (Laurent n) a.val,
      Ideal.mem_map_of_mem _ (show a.val ∈ J n from Ideal.subset_span a.property), rfl⟩)

private lemma sign_surj (n : ℕ) : Function.Surjective (toSign n) := by
  rintro ⟨x, a, ha, rfl⟩
  exact ⟨⟨a, ha⟩, rfl⟩

private lemma fiber_surj (n : ℕ) : Function.Surjective (toFiber n) := by
  rintro ⟨x, z, hz, rfl⟩
  obtain ⟨a, ha, he⟩ := localized_representative (n := n) hz
  exact ⟨⟨a, ha⟩, Subtype.ext he⟩

private lemma same_kernel (n : ℕ) : LinearMap.ker (toSign n) = LinearMap.ker (toFiber n) := by
  ext a
  rw [LinearMap.mem_ker, LinearMap.mem_ker, ← Subtype.val_inj, ← Subtype.val_inj]
  change Ideal.Quotient.mk (invariantsPlus n) a.val = 0 ↔
    Ideal.Quotient.mk (relations n) (algebraMap (P n) (Laurent n) a.val) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.Quotient.eq_zero_iff_mem,
    localization_kernel (show a.val ∈ J n from Ideal.subset_span a.property)]
  exact alt_kernel a.property

end
end OMA.S_mo_351533

theorem OMA.solution : type_of% @OMA.S_mo_351533.main := by
  intro n
  refine ⟨sign_iff, ?_⟩
  let e := ((toSign n).quotKerEquivOfSurjective (sign_surj n)).symm.trans
    ((Submodule.quotEquivOfEq _ _ (same_kernel n)).trans
      ((toFiber n).quotKerEquivOfSurjective (fiber_surj n)))
  refine ⟨e, fun a => ?_⟩
  change (e (toSign n a)).val = (toFiber n a).val
  unfold e
  rw [LinearEquiv.trans_apply, LinearMap.quotKerEquivOfSurjective_symm_apply,
    LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]
