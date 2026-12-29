import OMAStatements.S_mo_396048_c2

namespace OMA.P_mo_396048_c2
open Polynomial IntermediateField

lemma comp_id {R : Type*} [CommRing R] (p q : R[X]) :
    (p ^ 2 - X * q ^ 2).comp (X ^ 2) =
      (p.comp (X ^ 2) + X * q.comp (X ^ 2)) * (p.comp (X ^ 2) + X * q.comp (X ^ 2)).comp (-X) := by
  have e : ∀ r : R[X], (r.comp (X ^ 2)).comp (-X) = r.comp (X ^ 2) := by
    intro r; rw [comp_assoc]; congr 1; simp
  simp only [sub_comp, mul_comp, pow_comp, X_comp, add_comp, e]
  ring

lemma split (h : ℤ[X]) : ∃ p q : ℤ[X], 2 * p.natDegree ≤ h.natDegree ∧
    (q ≠ 0 → 2 * q.natDegree + 1 ≤ h.natDegree) ∧
    h = p.comp (X ^ 2) + X * q.comp (X ^ 2) := by
  refine ⟨contract 2 h, contract 2 h.divX, ?_, ?_, ?_⟩
  · have : (contract 2 h).natDegree ≤ h.natDegree / 2 := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro N hN
      rw [coeff_contract two_ne_zero]
      exact coeff_eq_zero_of_natDegree_lt (by omega)
    omega
  · intro hq
    by_contra hc
    apply hq
    have h2 : (contract 2 h.divX).coeff (contract 2 h.divX).natDegree = 0 := by
      rw [coeff_contract two_ne_zero, coeff_divX]
      exact coeff_eq_zero_of_natDegree_lt (by omega)
    exact leadingCoeff_eq_zero.mp h2
  · rw [← expand_eq_comp_X_pow, ← expand_eq_comp_X_pow]
    ext n
    rw [coeff_add]
    rcases n with _ | n
    · simp [coeff_expand, coeff_contract]
    · rw [coeff_X_mul, coeff_expand two_pos, coeff_expand two_pos]
      rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
      · rw [if_neg (by omega), if_pos (by omega), coeff_contract two_ne_zero, coeff_divX]
        simp [mul_comm]
      · rw [if_pos (by omega), if_neg (by omega), coeff_contract two_ne_zero]
        rw [Nat.div_mul_cancel (by omega)]; simp

lemma lead_neg {R : Type*} [CommRing R] [IsDomain R] (h : R[X]) :
    (h * h.comp (-X)).natDegree = 2 * h.natDegree ∧
    (h * h.comp (-X)).leadingCoeff = (-1) ^ h.natDegree * h.leadingCoeff ^ 2 := by
  have h1 : (h.comp (-X)).natDegree = h.natDegree := by rw [natDegree_comp]; simp
  have h2 : (h.comp (-X)).leadingCoeff = h.leadingCoeff * (-1) ^ h.natDegree := by
    rw [leadingCoeff_comp (by simp)]; simp
  constructor
  · by_cases h0 : h = 0
    · simp [h0]
    · rw [natDegree_mul h0 (by intro hc; apply h0; rw [← leadingCoeff_eq_zero] at hc ⊢; rw [h2] at hc; simpa using hc), h1]; ring
  · rw [leadingCoeff_mul, h2]; ring

lemma comp_inj {R : Type*} [CommRing R] [IsDomain R] {a b : R[X]}
    (h : a.comp (X ^ 2) = b.comp (X ^ 2)) : a = b := by
  rw [← expand_eq_comp_X_pow, ← expand_eq_comp_X_pow] at h
  exact expand_injective two_pos h

/-- a square root in the field gives the factorisation -/
lemma six_two (f : ℤ[X]) (hf : f.Monic) (hi : Irreducible f) (α : ℂ) (ha : aeval α f = 0)
    (β : ℂ) (hb : β ∈ ℚ⟮α⟯) (hab : β ^ 2 = α) :
    ∃ h : ℤ[X], h.Monic ∧ f.comp (X ^ 2) = (-1) ^ f.natDegree * (h * h.comp (-X)) := by
  have hαi : IsIntegral ℤ α := ⟨f, hf, by simpa [aeval_def] using ha⟩
  have hβi : IsIntegral ℤ β := by
    apply IsIntegral.of_pow two_pos; rwa [hab]
  have hfm : f = minpoly ℤ α := by
    obtain ⟨c, hc⟩ := minpoly.isIntegrallyClosed_dvd hαi ha
    have := hi.isUnit_or_isUnit hc
    rcases this with h | h
    · exact absurd h (minpoly.not_isUnit ℤ α)
    · exact eq_of_monic_of_associated hf (minpoly.monic hαi)
        (by rw [hc]; exact associated_mul_unit_left _ _ h)
  have hfield : ℚ⟮β⟯ = ℚ⟮α⟯ := by
    apply le_antisymm
    · rwa [adjoin_simple_le_iff]
    · rw [adjoin_simple_le_iff, ← hab]
      exact pow_mem (mem_adjoin_simple_self ℚ β) 2
  have deg : (minpoly ℤ β).natDegree = f.natDegree := by
    have e1 := IntermediateField.adjoin.finrank (K := ℚ) (x := β) hβi.tower_top
    have e2 := IntermediateField.adjoin.finrank (K := ℚ) (x := α) hαi.tower_top
    rw [hfield, e2, minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hαi,
      minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hβi,
      (minpoly.monic hαi).natDegree_map, (minpoly.monic hβi).natDegree_map] at e1
    rw [hfm]; exact e1.symm
  set h := minpoly ℤ β with hh
  have hm : h.Monic := minpoly.monic hβi
  refine ⟨h, hm, ?_⟩
  obtain ⟨p, q, -, -, hpq⟩ := split h
  have key := comp_id p q
  rw [← hpq] at key
  set F := p ^ 2 - X * q ^ 2
  have hF : aeval α F = 0 := by
    have : aeval β (F.comp (X ^ 2)) = 0 := by
      rw [key, map_mul, hh, minpoly.aeval, zero_mul]
    rwa [aeval_comp, map_pow, aeval_X, hab] at this
  obtain ⟨c, hc⟩ := minpoly.isIntegrallyClosed_dvd hαi hF
  rw [← hfm] at hc
  obtain ⟨l1, l2⟩ := lead_neg h
  rw [← key] at l1 l2
  have hF0 : F ≠ 0 := by
    intro h0; rw [h0, hm.leadingCoeff] at l2; simp at l2
    exact pow_ne_zero _ (by norm_num) l2.symm
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc; exact hF0 hc
  have dF : F.natDegree = f.natDegree := by
    rw [natDegree_comp, natDegree_X_pow, deg] at l1; omega
  have dc : c.natDegree = 0 := by
    have := congrArg natDegree hc
    rw [natDegree_mul hf.ne_zero hc0, dF] at this; omega
  obtain ⟨z, rfl⟩ := natDegree_eq_zero.mp dc
  have hz : z = (-1) ^ f.natDegree := by
    rw [leadingCoeff_comp (by simp), hc, leadingCoeff_mul, hf.leadingCoeff, hm.leadingCoeff,
      deg, leadingCoeff_C] at l2
    simpa using l2
  have hs : ((-1 : ℤ[X]) ^ f.natDegree) * C z = 1 := by
    rw [hz, map_pow, map_neg, map_one, ← mul_pow]; simp
  rw [← key, hc, mul_comp, C_comp, mul_left_comm, hs, mul_one]

lemma one_five (f : ℤ[X]) (hf : f.Monic) (hi : Irreducible f)
    (hr : ¬ Irreducible ((f.comp (X ^ 2)).map (Int.castRingHom ℚ))) (α : ℂ)
    (ha : aeval α f = 0) : ∃ β ∈ ℚ⟮α⟯, β ^ 2 = α := by
  set g := f.map (Int.castRingHom ℚ) with hg
  have gm : g.Monic := hf.map _
  have gi : Irreducible g := (hf.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).mp hi
  have hga : aeval α g = 0 := by
    rw [hg, show Int.castRingHom ℚ = algebraMap ℤ ℚ from rfl, aeval_map_algebraMap]; exact ha
  by_contra hno
  apply hr
  rw [Polynomial.map_comp, Polynomial.map_pow, map_X, ← hg]
  apply irreducible_comp gm (monic_X_pow 2) gi
  intro E _ _ x hx
  rw [Polynomial.map_pow, map_X]
  apply X_pow_sub_C_irreducible_of_prime Nat.prime_two
  intro b hb
  apply hno
  have hxi : IsIntegral ℚ x := by
    by_contra hn
    rw [minpoly.eq_zero hn] at hx
    exact gm.ne_zero hx.symm
  have hbm : (b : E) ∈ (ℚ⟮x⟯).toSubalgebra := b.2
  rw [adjoin_simple_toSubalgebra_of_isAlgebraic hxi.isAlgebraic,
    Algebra.adjoin_singleton_eq_range_aeval] at hbm
  obtain ⟨r, hr⟩ := hbm
  have hr' : aeval x r = (b : E) := hr
  have hb' : (b : E) ^ 2 = x := by
    have := congrArg (algebraMap ℚ⟮x⟯ E) hb
    simpa using this
  have hd : g ∣ r ^ 2 - X := by
    rw [← hx]; apply minpoly.dvd; simp [hr', hb']
  refine ⟨aeval α r, ?_, ?_⟩
  · exact aeval_mem_adjoin_singleton ℚ α |> fun h => algebra_adjoin_le_adjoin ℚ _ h
  · obtain ⟨s, hs⟩ := hd
    have := congrArg (aeval α) hs
    rw [map_mul, hga, zero_mul, map_sub, map_pow, aeval_X] at this
    exact sub_eq_zero.mp this

lemma four_one (f : ℤ[X]) (hf : f.Monic) (hi : Irreducible f) (p q : ℚ[X])
    (h : f.map (Int.castRingHom ℚ) = (-1) ^ f.natDegree * (p ^ 2 - X * q ^ 2)) :
    ¬ Irreducible ((f.comp (X ^ 2)).map (Int.castRingHom ℚ)) := by
  have key := comp_id p q
  set u := p.comp (X ^ 2) + X * q.comp (X ^ 2)
  have hn : 0 < f.natDegree := by
    rcases Nat.eq_zero_or_pos f.natDegree with h0 | h0
    · exact absurd (by rw [hf.natDegree_eq_zero.mp h0]; exact isUnit_one) hi.not_isUnit
    · exact h0
  have e : (f.comp (X ^ 2)).map (Int.castRingHom ℚ) =
      ((-1) ^ f.natDegree * u) * u.comp (-X) := by
    rw [Polynomial.map_comp, Polynomial.map_pow, map_X, h, mul_comp, key]
    simp [mul_assoc]
  have hd : (u * u.comp (-X)).natDegree = 2 * f.natDegree := by
    have : (f.comp (X ^ 2)).map (Int.castRingHom ℚ) = C ((-1) ^ f.natDegree) * (u * u.comp (-X)) := by
      rw [e]; simp [mul_assoc]
    have h2 := congrArg natDegree this
    rw [natDegree_C_mul (by simp), natDegree_map_eq_of_injective (RingHom.injective_int _),
      natDegree_comp, natDegree_X_pow] at h2
    omega
  have hu : u.natDegree = f.natDegree := by have := (lead_neg u).1; omega
  intro hirr
  rcases hirr.isUnit_or_isUnit e with h1 | h1
  · have := natDegree_eq_zero_of_isUnit (isUnit_of_mul_isUnit_right h1); omega
  · have := natDegree_eq_zero_of_isUnit h1
    rw [natDegree_comp] at this; simp at this; omega

end OMA.P_mo_396048_c2

open Polynomial IntermediateField OMA.P_mo_396048_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_396048_c2.main := by
  intro f hf hi
  tfae_have 1 → 5 := fun h α ha => one_five f hf hi h α ha
  tfae_have 5 → 6 := by
    intro h
    have hd : 0 < f.degree := by
      rw [← natDegree_pos_iff_degree_pos]
      rcases Nat.eq_zero_or_pos f.natDegree with h0 | h0
      · exact absurd (by rw [hf.natDegree_eq_zero.mp h0]; exact isUnit_one) hi.not_isUnit
      · exact h0
    obtain ⟨α, ha⟩ := IsAlgClosed.exists_aeval_eq_zero_of_injective ℂ
      (RingHom.injective_int (algebraMap ℤ ℂ)) f hd.ne'
    exact ⟨α, ha, h α ha⟩
  tfae_have 6 → 2 := by
    rintro ⟨α, ha, β, hb, hab⟩
    exact six_two f hf hi α ha β hb hab
  tfae_have 2 → 3 := by
    rintro ⟨h, hm, he⟩
    obtain ⟨p, q, h1, h2, hpq⟩ := split h
    have key := comp_id p q
    rw [← hpq] at key
    have hd : h.natDegree = f.natDegree := by
      have e2 : f.comp (X ^ 2) = C ((-1) ^ f.natDegree) * (h * h.comp (-X)) := by
        rw [he]; simp
      have h3 := congrArg natDegree e2
      rw [natDegree_C_mul (by simp), (lead_neg h).1, natDegree_comp, natDegree_X_pow] at h3
      omega
    refine ⟨p, q, hd ▸ h1, hd ▸ h2, ?_⟩
    apply comp_inj
    rw [he, mul_comp, key]
    simp
  tfae_have 3 → 4 := by
    rintro ⟨p, q, -, -, h⟩
    refine ⟨p.map (Int.castRingHom ℚ), q.map (Int.castRingHom ℚ), ?_⟩
    have := congrArg (Polynomial.map (Int.castRingHom ℚ)) h
    simpa using this
  tfae_have 4 → 1 := by
    rintro ⟨p, q, h⟩
    exact four_one f hf hi p q h
  tfae_finish
