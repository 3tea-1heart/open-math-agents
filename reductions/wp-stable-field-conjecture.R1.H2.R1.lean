import OMAReductions.R_wp_stable_field_conjecture_R1

/-!
In positive characteristic it suffices to transfer stability to finite
separable extensions and solve two families of equations in stable fields.
The multiplicative test only uses primes for which a primitive root of
unity is already present. Induction on the prime supplies these roots:
the automorphism group of the cyclotomic field has order at most q - 1.
-/

namespace OMA.R_wp_stable_field_conjecture_R1_H2_R1

open OMA.S_wp_stable_field_conjecture Polynomial IntermediateField Module

def H1 : Prop :=
  ∀ (p : ℕ) (K : Type) [Field K] [CharP K p], p.Prime → Infinite K →
    IsStableField K → ∀ (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L]
      [Algebra.IsSeparable K L], IsStableField L

def H2 : Prop :=
  ∀ (p : ℕ) (K : Type) [Field K] [CharP K p], p.Prime → Infinite K →
    IsStableField K → Function.Surjective (fun x : K => x ^ p - x)

def H3 : Prop :=
  ∀ (p : ℕ) (K : Type) [Field K] [CharP K p], p.Prime → Infinite K →
    IsStableField K → ∀ q : ℕ, q.Prime → q ≠ p →
      (∃ ζ : K, IsPrimitiveRoot ζ q) → Function.Surjective (fun x : K => x ^ q)

section Cyclic

variable {F E : Type} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
  [IsGalois F E] {g : Gal(E/F)}

private theorem descend (hg : ∀ σ, σ ∈ Submonoid.powers g) {x : E} (hx : g x = x) :
    ∃ a : F, algebraMap F E a = x := by
  apply IntermediateField.mem_bot.mp
  apply (IsGalois.mem_bot_iff_fixed x).mpr
  intro σ
  obtain ⟨n, rfl⟩ := (Submonoid.mem_powers_iff σ g).mp (hg σ)
  rw [AlgEquiv.coe_pow]
  exact Function.iterate_fixed hx n

private theorem no_radical {q : ℕ} [Fact q.Prime] (hq : finrank F E = q)
    {ζ : F} (hz : IsPrimitiveRoot ζ q) (hs : Function.Surjective (fun x : F => x ^ q)) :
    False := by
  have hp := (Fact.out : q.Prime)
  let : NeZero q := ⟨hp.ne_zero⟩
  let : IsCyclic Gal(E/F) := isCyclic_of_prime_card ((IsGalois.card_aut_eq_finrank F E).trans hq)
  obtain ⟨σ, hσ⟩ := IsCyclic.exists_monoid_generator (α := Gal(E/F))
  have hgen : ∀ τ, τ ∈ Subgroup.zpowers σ := by
    intro τ
    obtain ⟨i, rfl⟩ := (Submonoid.mem_powers_iff τ σ).mp (hσ τ)
    exact Subgroup.mem_zpowers_iff.mpr ⟨i, zpow_natCast σ i⟩
  let ι := algebraMap F E
  have hn : Algebra.norm F (ι ζ) = 1 := by
    rw [show ι = algebraMap F E from rfl, Algebra.norm_algebraMap, hq, hz.pow_eq_one]
  obtain ⟨y, hy⟩ := groupCohomology.exists_div_of_norm_eq_one hgen hn
  have hny : σ (y : E) ≠ 0 := (_root_.map_ne_zero σ).mpr y.ne_zero
  have hfix : σ ((y : E) ^ q) = (y : E) ^ q := by
    rw [map_pow]
    have he := (div_eq_iff hny).mp hy
    calc
      _ = (ι ζ * σ (y : E)) ^ q := by rw [mul_pow, (hz.map_of_injective ι.injective).pow_eq_one, one_mul]
      _ = _ := congrArg (· ^ q) he.symm
  obtain ⟨a, ha⟩ := descend hσ hfix
  obtain ⟨b, hb⟩ := hs a
  change b ^ q = a at hb
  have hpow : (ι b / σ (y : E)) ^ q = 1 := by
    rw [div_pow, ← map_pow, hb, ha, ← map_pow, hfix, div_self (pow_ne_zero _ y.ne_zero)]
  obtain ⟨i, _, hi⟩ := (hz.map_of_injective ι.injective).eq_pow_of_pow_eq_one hpow
  have he := (div_eq_iff hny).mp hi.symm
  have hσy : σ (y : E) = (y : E) := by
    have he' := congrArg σ he
    rw [map_mul, map_pow, σ.commutes, σ.commutes, he] at he'
    exact σ.injective (mul_left_cancel₀ (pow_ne_zero i (hz.map_of_injective ι.injective |>.isUnit hp.ne_zero).ne_zero) he'.symm)
  rw [hσy, div_self y.ne_zero] at hy
  exact hz.ne_one hp.one_lt (ι.injective (hy.symm.trans (map_one ι).symm))

omit [FiniteDimensional F E] [IsGalois F E] in
private theorem frobenius_fixed {p : ℕ} [Fact p.Prime] [CharP E p]
    (σ : Gal(E/F)) {x : E} (hx : x ^ p = x) : σ x = x := by
  classical
  let f : (ZMod p)[X] := X ^ p - X
  have hp := (Fact.out : p.Prime)
  have hd : f.natDegree = p := by
    rw [show f = X ^ p - X from rfl, natDegree_sub_eq_left_of_natDegree_lt]
    · simp
    · simpa using hp.one_lt
  have hn : f ≠ 0 := fun h => hp.ne_zero (hd.symm.trans (by rw [h, natDegree_zero]))
  have hs : f.Splits := by
    apply splits_iff_card_roots.mpr
    refine le_antisymm f.card_roots' ?_
    have he : f.roots.toFinset = Finset.univ := by
      ext a
      simp [mem_roots hn, IsRoot.def, f, ZMod.pow_card]
    have hl := f.roots.toFinset_card_le
    rw [he, Finset.card_univ, ZMod.card] at hl
    exact hd.le.trans hl
  let ι := ZMod.castHom (dvd_refl p) E
  have hr : (f.map ι).IsRoot x := by simp [f, IsRoot.def, hx]
  obtain ⟨a, rfl⟩ := hs.mem_range_of_isRoot hn hr
  rw [← ZMod.natCast_zmod_val a, map_natCast, map_natCast]

/-- A generator of order p acts unipotently. A nonzero last difference
would produce an element translated by one, which the additive equation excludes. -/
private theorem no_translation {p : ℕ} [Fact p.Prime] [CharP F p]
    (hp : finrank F E = p) (hs : Function.Surjective (fun x : F => x ^ p - x)) :
    False := by
  let : CharP E p := ((algebraMap F E).charP_iff_charP p).mp inferInstance
  have hc := (IsGalois.card_aut_eq_finrank F E).trans hp
  let : IsCyclic Gal(E/F) := isCyclic_of_prime_card hc
  obtain ⟨σ, hσ⟩ := IsCyclic.exists_monoid_generator (α := Gal(E/F))
  have no_shift (x : E) (hx : σ x = x + 1) : False := by
    have hf : σ (x ^ p - x) = x ^ p - x := by
      rw [map_sub, map_pow, hx, add_pow_char, one_pow]
      ring
    obtain ⟨a, ha⟩ := descend hσ hf
    obtain ⟨b, hb⟩ := hs a
    change b ^ p - b = a at hb
    have he : (x - algebraMap F E b) ^ p = x - algebraMap F E b := by
      rw [sub_pow_char]
      rw [← hb, map_sub, map_pow] at ha
      linear_combination -ha
    have ht := frobenius_fixed (p := p) σ he
    rw [map_sub, σ.commutes, hx] at ht
    exact one_ne_zero (add_left_cancel (show x + 1 = x + 0 by rw [add_zero]; exact sub_left_inj.mp ht))
  let T : Module.End F E := σ.toLinearMap
  let D := T - 1
  have nil : D ^ p = 0 := by
    let : CharP (Module.End F E) p :=
      ((algebraMap F (Module.End F E)).charP_iff_charP p).mp inferInstance
    have ht : T ^ p = 1 := by
      have h : σ ^ Nat.card Gal(E/F) = 1 := pow_card_eq_one'
      rw [hc] at h
      ext x
      rw [Module.End.pow_apply]
      change (⇑σ)^[p] x = x
      rw [← AlgEquiv.coe_pow, h]
      rfl
    rw [show D = T - 1 from rfl, sub_pow_char_of_commute p (Commute.one_right T),
      ht, one_pow, sub_self]
  have step (n : ℕ) (x : E) (h : (D ^ n) x = 0) : D x = 0 := by
    induction n generalizing x with
    | zero =>
      have hx : x = 0 := by simpa using h
      rw [hx, map_zero]
    | succ n ih =>
      rw [pow_succ, Module.End.mul_apply] at h
      have h' := ih (D x) h
      change σ (D x) - D x = 0 at h'
      by_contra hn
      apply no_shift (x / D x)
      rw [map_div₀, sub_eq_zero.mp h', ← div_self hn, ← add_div]
      exact congrArg (· / D x) (show σ x = x + (σ x - x) by ring)
  have hid : σ = 1 := by
    ext x
    exact sub_eq_zero.mp (step p x (by rw [nil]; rfl))
  have hsub : Subsingleton Gal(E/F) := by
    have all_one (τ : Gal(E/F)) : τ = 1 := by
      obtain ⟨n, rfl⟩ := (Submonoid.mem_powers_iff τ σ).mp (hσ τ)
      rw [hid, one_pow]
    exact ⟨fun a b => (all_one a).trans (all_one b).symm⟩
  exact (Fact.out : p.Prime).ne_one (hc.symm.trans (Nat.card_eq_one_iff_unique.mpr ⟨hsub, inferInstance⟩))

end Cyclic

section Descent

variable {K : Type} [Field K] {p : ℕ} [CharP K p] [Infinite K]

/-- Exclude a prime divisor of a Galois group by passing to the fixed field
of a subgroup of that prime order. -/
private theorem exclude_prime (ht : H1) (ha : H2) (hm : H3)
    (hp : p.Prime) (hs : IsStableField K)
    (q : ℕ) (hq : q.Prime) (E : Type) [Field E] [Algebra K E]
    [FiniteDimensional K E] [IsGalois K E] : ¬ q ∣ Nat.card Gal(E/K) := by
  induction q using Nat.strong_induction_on generalizing E with
  | h q ih =>
    intro hd
    let : Fact q.Prime := ⟨hq⟩
    obtain ⟨σ, hσ⟩ := exists_prime_orderOf_dvd_card' q hd
    let L := fixedField (Subgroup.zpowers σ)
    have hr : finrank L E = q :=
      (finrank_fixedField_eq_card _).trans ((Nat.card_zpowers σ).trans hσ)
    let : CharP L p := ((algebraMap K L).charP_iff_charP p).mp inferInstance
    let : Infinite L := Infinite.of_injective (algebraMap K L) (algebraMap K L).injective
    have hL : IsStableField L := ht p K hp inferInstance hs L
    by_cases he : q = p
    · let : Fact p.Prime := ⟨hp⟩
      exact no_translation (hr.trans he) (ha p L hp inferInstance hL)
    have hn : (q : K) ≠ 0 := by
      intro h
      have hdvd := (CharP.cast_eq_zero_iff K p q).mp h
      exact he ((Nat.prime_dvd_prime_iff_eq hp hq).mp hdvd).symm
    let : NeZero (q : K) := ⟨hn⟩
    let : NeZero q := ⟨hq.ne_zero⟩
    let C := CyclotomicField q K
    let : IsCyclotomicExtension {q} K C := CyclotomicField.isCyclotomicExtension q K
    let : FiniteDimensional K C := IsCyclotomicExtension.finiteDimensional {q} K C
    let : IsGalois K C := IsCyclotomicExtension.isGalois {q} K C
    obtain ⟨ζ, hz⟩ := IsCyclotomicExtension.exists_isPrimitiveRoot K C
      (Set.mem_singleton q) hq.ne_zero
    have hbound : Nat.card Gal(C/K) < q := by
      have hle := Nat.card_le_card_of_injective _ (hz.autToPow_injective K)
      rw [Nat.card_eq_fintype_card (α := (ZMod q)ˣ), ZMod.card_units_eq_totient] at hle
      exact hle.trans_lt (Nat.totient_lt q hq.one_lt)
    have hc : Nat.card Gal(C/K) = 1 := by
      by_contra hne
      obtain ⟨r, hprime, hdiv⟩ := Nat.exists_prime_and_dvd hne
      exact ih r ((Nat.le_of_dvd Nat.card_pos hdiv).trans_lt hbound) hprime C hdiv
    have hsub := (Nat.card_eq_one_iff_unique.mp hc).1
    have hmem : ζ ∈ (⊥ : IntermediateField K C) := by
      apply (IsGalois.mem_bot_iff_fixed ζ).mpr
      intro τ
      rw [Subsingleton.elim τ 1]
      rfl
    obtain ⟨z, rfl⟩ := IntermediateField.mem_bot.mp hmem
    have hzK : IsPrimitiveRoot z q := hz.of_map_of_injective (algebraMap K C).injective
    have hzL := hzK.map_of_injective (algebraMap K L).injective
    exact no_radical hr hzL (hm p L hp inferInstance hL q hq he ⟨_, hzL⟩)

end Descent

theorem main : H1 → H2 → H3 → OMA.R_wp_stable_field_conjecture_R1.H2 := by
  intro ht ha hm p K _ _ hp hinf hs
  apply IsSepClosed.of_exists_root
  intro f _ hirr hsep
  let E := f.SplittingField
  let : IsGalois K E := IsGalois.of_separable_splitting_field hsep
  have hc : Nat.card Gal(E/K) = 1 := by
    by_contra hne
    obtain ⟨q, hq, hd⟩ := Nat.exists_prime_and_dvd hne
    exact exclude_prime ht ha hm hp hs q hq E hd
  have hsub := (Nat.card_eq_one_iff_unique.mp hc).1
  obtain ⟨x, hx⟩ := (Polynomial.SplittingField.splits f).exists_eval_eq_zero
    (by rw [degree_map]; exact hirr.degree_pos.ne')
  have hmem : x ∈ (⊥ : IntermediateField K E) := by
    apply (IsGalois.mem_bot_iff_fixed x).mpr
    intro τ
    rw [Subsingleton.elim τ 1]
    rfl
  obtain ⟨y, rfl⟩ := IntermediateField.mem_bot.mp hmem
  refine ⟨y, (algebraMap K E).injective ?_⟩
  rw [← eval_map_apply, map_zero]
  exact hx

end OMA.R_wp_stable_field_conjecture_R1_H2_R1
