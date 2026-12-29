import OMAStatements.S_mo_127777

-- Credit: @bigdegenenergy
namespace OMA.R_mo_127777_R1

open OMA.S_mo_127777 (MSharp K jGenerators)
open UpperHalfPlane

/-- In characteristic five at level one, the reduced expansion of Δ freely
    generates the ring, and the integral expansion of E₄ reduces to one.

    Proof route for this step: write the Eisenstein expansions as `1 + 240 U`
    and `1 - 504 V`, with coefficients of `U,V` the divisor sums of cubes and
    fifth powers. In the difference of the cube and square, the nonlinear
    coefficients are multiples of 1728 and the linear part is `144 (5U + 7V)`.
    Since `d^5 - d^3` is divisible by 12, `U ≡ V` coefficientwise modulo 12.
    Thus the discriminant identity gives an integral expansion `D = q + …`.
    At weight `4m`, subtract the constant coefficient times `E₄^m` and use
    `ModularForm.qExpansion_eq_qExpansion_discriminant_mul`. After removing
    `q`, the divisor `D/q` is an integral unit, so the quotient still has an
    integral expansion. It has weight `4(m-3)`; negative weights vanish.
    Induction gives the polynomial description after reduction, and the
    powers of Δ give the reverse inclusion. Distinct powers have distinct
    orders, so the least-degree nonzero term of a polynomial cannot cancel. -/
def H1 : Prop :=
  ∃ A D : PowerSeries ℤ,
    PowerSeries.map (Int.castRingHom ℂ) A = qExpansion 1 ModularForm.E₄ ∧
    PowerSeries.map (Int.castRingHom ℂ) D = qExpansion 1 ModularForm.discriminant ∧
    PowerSeries.map (Int.castRingHom (ZMod 5)) A = 1 ∧
    let t := HahnSeries.ofPowerSeries ℤ (ZMod 5)
      (PowerSeries.map (Int.castRingHom (ZMod 5)) D)
    Transcendental (ZMod 5) t ∧
    (MSharp 5 1).map (HahnSeries.ofPowerSeries ℤ (ZMod 5)) =
      (Algebra.adjoin (ZMod 5) {t}).toSubring

/-- At the remaining admissible pairs, level one embeds into the level-N ring,
    the latter ring is normal and generates the designated fraction field,
    and the extension of rings is integral. -/
def H2 : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (N : ℕ), 0 < N → N.Coprime ℓ →
    (ℓ ≠ 5 ∨ N ≠ 1) →
    let e := HahnSeries.ofPowerSeries ℤ (ZMod ℓ)
    let S := (MSharp ℓ N).map e
    MSharp ℓ 1 ≤ MSharp ℓ N ∧ IsIntegrallyClosed S ∧
    Subfield.closure (S : Set (LaurentSeries (ZMod ℓ))) = K ℓ N ∧
    ∀ x ∈ S, (e.comp (MSharp ℓ 1).subtype).IsIntegralElem x

lemma normal_ring_criterion {R F : Type*} [CommRing R] [Field F]
    (b : R →+* F) (S : Subring F) (L : Subfield F)
    (hb : ∀ x, b x ∈ S) (hn : IsIntegrallyClosed S)
    (hL : Subfield.closure (S : Set F) = L)
    (hi : ∀ x ∈ S, b.IsIntegralElem x) (x : F) :
    x ∈ S ↔ x ∈ L ∧ b.IsIntegralElem x := by
  constructor
  · intro hx
    exact ⟨hL ▸ Subfield.subset_closure hx, hi x hx⟩
  · rintro ⟨hx, hix⟩
    let j : FractionRing S →+* F := IsFractionRing.lift
      (g := S.subtype) Subtype.val_injective
    have hj : j.fieldRange = L := by
      rw [show j.fieldRange = Subfield.closure (S.subtype.range : Set F) from
        IsFractionRing.lift_fieldRange Subtype.val_injective]
      convert hL using 2
      ext y
      exact ⟨fun ⟨a, ha⟩ => ha ▸ a.property, fun hy => ⟨⟨y, hy⟩, rfl⟩⟩
    obtain ⟨y, rfl⟩ := (show x ∈ j.fieldRange from hj.symm ▸ hx)
    have hcomp : j.comp (algebraMap S (FractionRing S)) = S.subtype := by
      ext a
      exact IsFractionRing.lift_algebraMap Subtype.val_injective a
    have hix' : (S.subtype.comp (b.codRestrict S hb)).IsIntegralElem (j y) := hix
    have hy : IsIntegral S y := by
      apply RingHom.IsIntegralElem.of_map (f := algebraMap S (FractionRing S)) j.injective
      rw [hcomp]
      exact hix'.of_comp
    obtain ⟨a, ha⟩ := (isIntegrallyClosed_iff (K := FractionRing S)).mp hn hy
    have hja := congrArg j ha
    change (j.comp (algebraMap S (FractionRing S))) a = j y at hja
    rw [hcomp] at hja
    exact hja ▸ a.property

private theorem charFive_ring_facts [Fact (Nat.Prime 5)] (h : H1) :
    let S := (MSharp 5 1).map (HahnSeries.ofPowerSeries ℤ (ZMod 5))
    IsIntegrallyClosed S ∧
      Subfield.closure (S : Set (LaurentSeries (ZMod 5))) = K 5 1 := by
  obtain ⟨A, D, hA, hD, hA5, ht, hS⟩ := h
  let F := LaurentSeries (ZMod 5)
  let t : F := HahnSeries.ofPowerSeries ℤ (ZMod 5)
    (PowerSeries.map (Int.castRingHom (ZMod 5)) D)
  change Transcendental (ZMod 5) t at ht
  change _ = (Algebra.adjoin (ZMod 5) ({t} : Set F)).toSubring at hS
  dsimp only
  rw [hS]
  constructor
  · rw [Algebra.adjoin_singleton_eq_range_aeval]
    exact IsIntegrallyClosed.of_equiv
      (AlgEquiv.ofInjective (Polynomial.aeval t) (transcendental_iff_injective.mp ht)).toRingEquiv
  · have hj : jGenerators 5 1 = ({t⁻¹} : Set F) := by
      have hinj := PowerSeries.map_injective (f := Int.castRingHom ℂ)
        (Int.cast_injective (α := ℂ))
      have evalOne (hd : 1 ∈ (1 : ℕ).divisors) :
          HahnSeries.ofPowerSeries ℤ (ZMod 5)
              (PowerSeries.expand 1 (Nat.pos_of_mem_divisors hd).ne'
                (PowerSeries.map (Int.castRingHom (ZMod 5)) A)) ^ 3 /
            HahnSeries.ofPowerSeries ℤ (ZMod 5)
              (PowerSeries.expand 1 (Nat.pos_of_mem_divisors hd).ne'
                (PowerSeries.map (Int.castRingHom (ZMod 5)) D)) = t⁻¹ := by
        simp [hA5, t]
      ext x
      constructor
      · rintro ⟨d, hd, A', D', hA', hD', rfl⟩
        have he : d = 1 := Nat.dvd_one.mp (Nat.dvd_of_mem_divisors hd)
        subst d
        have ha : A' = A := hinj (hA'.trans hA.symm)
        have hd' : D' = D := hinj (hD'.trans hD.symm)
        subst A'
        subst D'
        exact Set.mem_singleton_iff.mpr (evalOne hd)
      · intro hx
        have hx' : x = t⁻¹ := Set.mem_singleton_iff.mp hx
        have hd : 1 ∈ (1 : ℕ).divisors := by simp
        exact ⟨1, hd, A, D, hA, hD, hx'.trans (evalOne hd).symm⟩
    unfold K
    rw [hj]
    have htmem : t ∈ Algebra.adjoin (ZMod 5) ({t} : Set F) :=
      Algebra.subset_adjoin (Set.mem_singleton t)
    apply le_antisymm
    · apply Subfield.closure_le.mpr
      intro x hx
      rw [Algebra.adjoin_eq_ring_closure] at hx
      have hle : Subring.closure (Set.range (algebraMap (ZMod 5) F) ∪ {t}) ≤
          (Subfield.closure ({t⁻¹} : Set F)).toSubring := by
        apply Subring.closure_le.mpr
        rintro y (⟨a, rfl⟩ | hy)
        · obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective a
          rw [map_natCast]
          exact natCast_mem _ _
        · rw [Set.mem_singleton_iff.mp hy]
          change t ∈ Subfield.closure ({t⁻¹} : Set F)
          have hinv : t⁻¹ ∈ Subfield.closure ({t⁻¹} : Set F) :=
            Subfield.subset_closure (Set.mem_singleton _)
          have hback : (t⁻¹)⁻¹ ∈ Subfield.closure ({t⁻¹} : Set F) :=
            Subfield.inv_mem _ hinv
          rw [inv_inv] at hback
          exact hback
      exact hle hx
    · apply Subfield.closure_le.mpr
      intro x hx
      rw [Set.mem_singleton_iff.mp hx]
      exact Subfield.inv_mem _ (Subfield.subset_closure htmem)

theorem main : H1 → H2 → type_of% @OMA.S_mo_127777.main := by
  intro h1 h2 ℓ hp N hN hc x
  change x ∈ (MSharp ℓ N).map (HahnSeries.ofPowerSeries ℤ (ZMod ℓ)) ↔ _
  by_cases he : ℓ = 5 ∧ N = 1
  · obtain ⟨rfl, rfl⟩ := he
    have hs := charFive_ring_facts h1
    apply normal_ring_criterion _ _ _ _ hs.1 hs.2 _ x
    · intro a
      exact ⟨a, a.property, rfl⟩
    · rintro _ ⟨a, ha, rfl⟩
      exact RingHom.isIntegralElem_map
        ((HahnSeries.ofPowerSeries ℤ (ZMod 5)).comp (MSharp 5 1).subtype) (x := ⟨a, ha⟩)
  · have hr : ℓ ≠ 5 ∨ N ≠ 1 := not_and_or.mp he
    obtain ⟨hb, hn, hL, hi⟩ := h2 ℓ N hN hc hr
    apply normal_ring_criterion _ _ _ _ hn hL hi x
    intro a
    exact ⟨a, hb a.property, rfl⟩

end OMA.R_mo_127777_R1
