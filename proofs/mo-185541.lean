import OMAStatements.S_mo_185541

namespace MO185541Proof

open OMA.S_mo_185541

abbrev C1 := CliffordAlgebra negSq

def e1 : C1 := CliffordAlgebra.ι negSq 1

lemma top_eq : Algebra.adjoin ℚ {e1} = ⊤ := by
  rw [eq_top_iff, ← CliffordAlgebra.adjoin_range_ι, Algebra.adjoin_le_iff]
  rintro _ ⟨q, rfl⟩
  have := Subalgebra.smul_mem _ (Algebra.self_mem_adjoin_singleton ℚ e1) q
  rwa [e1, ← map_smul, smul_eq_mul, mul_one] at this

instance : CommRing C1 :=
  { (inferInstance : Ring C1) with
    mul_comm := fun a b =>
      have h : ∀ x, x ∈ Algebra.adjoin ℚ {e1} := fun _ => top_eq ▸ Algebra.mem_top
      Algebra.commute_of_mem_adjoin_singleton_of_commute (h b)
        (Algebra.commute_of_mem_adjoin_self (h a)).symm }

def φ : ℤ√(-1) →+* C1 := Zsqrtd.lift ⟨e1, by
  rw [e1, CliffordAlgebra.ι_sq_scalar, show negSq 1 = -1 by simp [negSq, QuadraticMap.sq]]
  simp⟩

def f0 : ℤ√(-4) →+* ℤ√(-1) := Zsqrtd.lift ⟨⟨0, 2⟩, rfl⟩

lemma f0_inj : Function.Injective f0 := Zsqrtd.lift_injective _ fun n h => by nlinarith

lemma φ_inj : Function.Injective φ := by
  have := algebraRat.charZero C1
  exact Zsqrtd.lift_injective _ fun n h => by nlinarith

def O2 : Subring C1 := (φ.comp f0).range

noncomputable def e : ℤ√(-4) ≃+* O2 :=
  .ofBijective (φ.comp f0).rangeRestrict
    ⟨fun _ _ h => φ_inj.comp f0_inj (congr_arg Subtype.val h), (φ.comp f0).rangeRestrict_surjective⟩

instance (d : ℤ) : Module.Finite ℤ (ℤ√d) :=
  ⟨⟨{1, Zsqrtd.sqrtd}, eq_top_iff.2 fun z _ => by
    rw [Finset.coe_pair, Submodule.mem_span_pair]
    exact ⟨z.re, z.im, by ext <;> simp⟩⟩⟩

lemma isZ {d : ℤ} (g : ℤ√d →+* C1) (k : ℚ) (hk : k ≠ 0) (h : g Zsqrtd.sqrtd = k • e1) :
    IsZOrder g.range := by
  refine ⟨.of_surjective g.rangeRestrict.toIntAlgHom.toLinearMap g.rangeRestrict_surjective, ?_⟩
  have he : e1 ∈ Algebra.adjoin ℚ (g.range.toSubmonoid : Set C1) := by
    rw [← inv_smul_smul₀ hk e1, ← h]
    exact Subalgebra.smul_mem _ (Algebra.subset_adjoin (g.mem_range_self _)) _
  change Submodule.span ℚ (g.range.toSubmonoid : Set C1) = ⊤
  rw [← Algebra.adjoin_eq_span_of_subset, Algebra.toSubmodule_eq_top, eq_top_iff, ← top_eq]
  · exact Algebra.adjoin_le (Set.singleton_subset_iff.2 he)
  · rw [Submonoid.closure_eq]
    exact Submodule.subset_span

lemma key {R : Type*} [CommRing R] (f : R →+* ℤ√(-1)) (hf : Function.Injective f)
    (hS : ∀ c, ∃ r, f r = 2 * c) (I : Ideal R)
    (h : ∃ (J : Ideal R) (d : R), d ≠ 0 ∧ I * J = Ideal.span {d}) : ∃ a, I = Ideal.span {a} := by
  obtain ⟨J, d, hd, hIJ⟩ := h
  obtain ⟨α, hα⟩ := IsPrincipalIdealRing.principal (I.map f)
  obtain ⟨β, hβ⟩ := IsPrincipalIdealRing.principal (J.map f)
  change I.map f = Ideal.span {α} at hα
  change J.map f = Ideal.span {β} at hβ
  obtain ⟨u, hu⟩ : Associated (α * β) (f d) := by
    rw [← Ideal.span_singleton_eq_span_singleton, ← Ideal.span_singleton_mul_span_singleton,
      ← hα, ← hβ, ← Ideal.map_mul, hIJ, Ideal.map_span, Set.image_singleton]
  have step (K : Ideal R) (γ : ℤ√(-1)) (hγ : γ ≠ 0) (hK : K.map f = Ideal.span {γ}) :
      ∃ x ∈ K, f x ^ 4 = γ ^ 4 := by
    have h2 (c) : ∃ x ∈ K, f x = 2 * c * γ := by
      obtain ⟨n, s, g, h⟩ := Submodule.mem_span_set'.1
        (hK ▸ Ideal.mem_span_singleton_self γ : γ ∈ K.map f)
      choose k hk hk' using fun i => (g i).2
      choose r hr using fun i => hS (c * s i)
      exact ⟨∑ i, r i * k i, K.sum_mem fun i _ => K.mul_mem_left _ (hk i), by
        simp [hr, hk', ← h, Finset.mul_sum, mul_assoc]⟩
    obtain ⟨x, hx, h⟩ : ∃ x ∈ K, ¬ (⟨1, 1⟩ : ℤ√(-1)) * γ ∣ f x := by
      by_contra! H
      have : K.map f ≤ Ideal.span {(⟨1, 1⟩ : ℤ√(-1)) * γ} :=
        Ideal.map_le_iff_le_comap.2 fun x hx => Ideal.mem_span_singleton.2 (H x hx)
      rw [hK, Ideal.span_singleton_le_span_singleton] at this
      obtain ⟨t, ht⟩ := (mul_dvd_mul_iff_right hγ).1 (this.trans (dvd_of_eq (one_mul γ).symm))
      simp [Zsqrtd.ext_iff] at ht
      omega
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.1 (hK ▸ Ideal.mem_map_of_mem f hx)
    have odd : w.re % 2 ≠ w.im % 2 := fun E => h (hw ▸ mul_comm w γ ▸ mul_dvd_mul_right
      ⟨⟨(w.re + w.im) / 2, (w.im - w.re) / 2⟩, by ext <;> simp <;> omega⟩ γ)
    obtain ⟨u, t, hu4, rfl⟩ : ∃ u t : ℤ√(-1), u ^ 4 = 1 ∧ w = u + 2 * t := by
      refine ⟨⟨w.re % 2, w.im % 2⟩, ⟨w.re / 2, w.im / 2⟩, ?_, by ext <;> simp [Int.emod_add_mul_ediv]⟩
      rcases Int.emod_two_eq w.re with h1 | h1 <;> rcases Int.emod_two_eq w.im with h2 | h2 <;>
        first | exact absurd (h1.trans h2.symm) odd | (rw [h1, h2]; rfl)
    obtain ⟨y, hy, hy'⟩ := h2 t
    exact ⟨x - y, K.sub_mem hx hy, by
      rw [map_sub, hw, hy', show γ * (u + 2 * t) - 2 * t * γ = γ * u by ring, mul_pow, hu4, mul_one]⟩
  have hd' : f d ≠ 0 := (map_ne_zero_iff f hf).2 hd
  have h0 := hu ▸ hd'
  obtain ⟨a, ha, ha4⟩ := step I (α * u)
    (mul_ne_zero (left_ne_zero_of_mul (left_ne_zero_of_mul h0)) u.ne_zero)
    (by rw [hα, Ideal.span_singleton_mul_right_unit u.isUnit])
  obtain ⟨b, hb, hb4⟩ := step J β (right_ne_zero_of_mul (left_ne_zero_of_mul h0)) hβ
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.1 (hIJ ▸ Ideal.mul_mem_mul ha hb)
  have hr4 : r ^ 4 = 1 := by
    apply hf
    have := congr_arg (f · ^ 4) hr
    rw [map_mul, map_mul, mul_pow, ha4, hb4, ← mul_pow, mul_right_comm, hu, mul_pow] at this
    rw [map_pow, map_one]
    exact (mul_eq_left₀ (pow_ne_zero 4 hd')).1 this.symm
  refine ⟨a, le_antisymm (fun z hz => ?_) ((Ideal.span_singleton_le_iff_mem I).2 ha)⟩
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton.1 (hIJ ▸ Ideal.mul_mem_mul hz hb)
  have := hf.isDomain f
  exact Ideal.mem_span_singleton.2 ((IsUnit.of_pow_eq_one hr4 four_ne_zero).dvd_mul_right.1
    ⟨s, mul_left_cancel₀ hd (by linear_combination a * hs - z * hr)⟩)

lemma O2_lt : O2 < φ.range := by
  refine SetLike.lt_iff_le_and_exists.2
    ⟨fun x ⟨r, h⟩ => ⟨f0 r, h⟩, φ Zsqrtd.sqrtd, ⟨_, rfl⟩, fun ⟨r, h⟩ => ?_⟩
  have := φ_inj h
  simp [f0, Zsqrtd.ext_iff] at this
  omega

end MO185541Proof

open MO185541Proof in
theorem OMA.solution : type_of% @OMA.S_mo_185541.main := by
  exact ⟨O2, isZ (φ.comp f0) 2 two_ne_zero (by simp [φ, f0, Algebra.smul_def, map_ofNat]),
    fun I h => key (f0.comp e.symm.toRingHom) (f0_inj.comp e.symm.injective)
      (fun c => ⟨e ⟨2 * c.re, c.im⟩, by
        change f0 (e.symm (e _)) = _
        rw [e.symm_apply_apply]
        ext <;> simp [f0, mul_comm]⟩) I h,
    φ.range, isZ φ 1 one_ne_zero (by simp [φ]), O2_lt⟩
