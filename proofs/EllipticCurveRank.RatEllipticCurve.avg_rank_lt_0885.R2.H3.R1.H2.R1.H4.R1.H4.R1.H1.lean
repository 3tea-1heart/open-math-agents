import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H2_R1_H4_R1_H4_R1
import Mathlib.FieldTheory.Galois.NormalBasis
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.Tactic.Choose

/-! Kummer characters and their cube classes under two involutions. -/

-- Credit: @bigdegenenergy

variable {K L : Type} [Field K] [Field L] [Algebra K L]

private abbrev inc : Kˣ →* Lˣ := Units.map (algebraMap K L)

private lemma inc_inj : Function.Injective (inc (K := K) (L := L)) :=
  Units.map_injective (algebraMap K L).injective

private lemma smul_inc (g : L ≃ₐ[K] L) (a : Kˣ) : g • (inc a : Lˣ) = inc a :=
  Units.ext (g.commutes a)

private lemma ratio {ζ : K} (hζ : IsPrimitiveRoot ζ 3) (a b : Lˣ) (h : a ^ 3 = b ^ 3) :
    ∃ t : Kˣ, a = inc t * b := by
  obtain ⟨j, -, hj⟩ := (hζ.map_of_injective (algebraMap K L).injective).eq_pow_of_pow_eq_one
    (congrArg Units.val (show (a / b) ^ 3 = 1 by rw [div_pow, h, div_self']))
  exact ⟨(hζ.isUnit three_ne_zero).unit ^ j, div_eq_iff_eq_mul.mp (Units.ext (by simpa using hj.symm))⟩

variable [FiniteDimensional K L] [IsGalois K L]

private lemma descend (y : Lˣ) (hy : ∀ g : L ≃ₐ[K] L, g • y = y) : ∃ x : Kˣ, inc x = y := by
  obtain ⟨x, hx⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (y : L)).mpr fun g => congrArg Units.val (hy g)
  exact ⟨Units.mk0 x ((map_ne_zero (algebraMap K L)).mp (hx ▸ y.ne_zero)), Units.ext hx⟩

private lemma same_class {x z : Kˣ} {y w : Lˣ} {χ : (L ≃ₐ[K] L) → Kˣ}
    (hx : y ^ 3 = inc x) (hz : w ^ 3 = inc z) (hy : ∀ g : L ≃ₐ[K] L, g • y = inc (χ g) * y)
    (hw : ∀ g : L ≃ₐ[K] L, g • w = inc (χ g) * w) :
    (x : Kˣ ⧸ (powMonoidHom 3 : Kˣ →* Kˣ).range) = z := by
  obtain ⟨t, ht⟩ := descend (y / w) fun g => by rw [smul_div', hy, hw, mul_div_mul_left_eq_div]
  refine QuotientGroup.eq_iff_div_mem.mpr ⟨t, inc_inj (L := L) ?_⟩
  simp [ht, div_pow, hx, hz]

theorem OMA.solution : OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H2_R1_H4_R1_H4_R1.H1 :=
  by
  intro K _ ζ hζ σ τ _ _ _ hσζ hτζ L _ _ _ _ hcomm hpow σL τL hσL hτL hτ flip hσ C
  have witnesses (χ : (L ≃ₐ[K] L) →* Kˣ) : ∃ (x : Kˣ) (y : Lˣ), y ^ 3 = inc x ∧
      ∀ g : L ≃ₐ[K] L, g • y = inc (χ g) * y := by
    obtain ⟨y, hy⟩ := groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units
      (fun g : L ≃ₐ[K] L => (inc (χ g) : Lˣ)) fun g h => by simp only [smul_inc, map_mul, mul_comm]
    simp only [div_eq_iff_eq_mul] at hy
    obtain ⟨x, hx⟩ := descend (y ^ 3) fun g => by
      rw [smul_pow', hy, mul_pow, ← map_pow, ← map_pow, hpow, map_one, map_one, one_mul]
    exact ⟨x, y, hx.symm, hy⟩
  choose x y hx hy using witnesses
  have key (χ : (L ≃ₐ[K] L) →* Kˣ) (ρ : K →+* K) (ρL : L →+* L)
      (hρL : ∀ a : K, ρL (algebraMap K L a) = algebraMap K L (ρ a))
      (a b : ℤ) (ha : ρ ζ = ζ ^ a) (hb : ∀ (g : L ≃ₐ[K] L) z, ρL ((g ^ b) z) = g (ρL z)) :
      (Units.map (ρ : K →* K) (x χ) : Kˣ ⧸ C) = (x χ ^ (a * b) : Kˣ) := by
    refine same_class (χ := fun g => χ g ^ (a * b)) (y := Units.map ρL (y χ)) (w := y χ ^ (a * b))
      ?_ ?_ (fun g => ?_) fun g => by rw [smul_zpow', hy, mul_zpow, map_zpow]
    · rw [← map_pow, hx]; exact Units.ext (hρL _)
    · rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hx, map_zpow]
    obtain ⟨j, -, hj⟩ := hζ.eq_pow_of_pow_eq_one
      (congrArg Units.val (show χ g ^ 3 = 1 by rw [← map_pow, hpow, map_one]))
    have h : Units.map ρ (χ g) = χ g ^ a :=
      Units.ext (by simp [← hj, ha, ← zpow_natCast, ← zpow_mul, mul_comm])
    refine Units.ext ((hb g _).symm.trans ((congrArg (ρL ∘ Units.val) (hy χ (g ^ b))).trans ?_))
    rw [zpow_mul, ← h, ← map_zpow, ← map_zpow χ]
    exact (map_mul ρL _ _).trans (congrArg (· * _) (hρL _))
  let : CommGroup (L ≃ₐ[K] L) := { AlgEquiv.aut with mul_comm := hcomm }
  have : HasEnoughRootsOfUnity K 3 := ⟨⟨ζ, hζ⟩, inferInstance⟩
  have := HasEnoughRootsOfUnity.of_dvd K (Monoid.exponent_dvd_of_forall_pow_eq_one hpow)
  rw [← CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity (L ≃ₐ[K] L) K]
  refine le_of_eq (Nat.card_eq_of_bijective (fun χ => ⟨x χ, x χ, rfl, ⟨y χ, hx χ⟩, ?_, ?_⟩)
    ⟨fun χ ψ h => ?_, ?_⟩)
  · cases flip
    · simpa using key χ σ σL hσL (-1) 1 (by simpa using hσζ) (by simpa using hσ)
    · simpa using key χ σ σL hσL (-1) (-1) (by simpa using hσζ) fun g z => by simpa using hσ g⁻¹ z
  · simpa using key χ τ τL hτL 1 (-1) (by simpa using hτζ) fun g z => by simpa using hτ g⁻¹ z
  · obtain ⟨t, ht⟩ := QuotientGroup.eq_iff_div_mem.mp (congrArg Subtype.val h)
    change t ^ 3 = _ at ht
    obtain ⟨s, hs⟩ := ratio hζ (y χ) (inc t * y ψ)
      (by rw [mul_pow, ← map_pow, ht, hx, hx, ← map_mul, div_mul_cancel])
    refine MonoidHom.ext fun g => inc_inj (L := L) (mul_right_cancel (b := y χ) ?_)
    rw [← hy, hs]
    simp only [smul_mul', smul_inc, hy]
    ac_rfl
  · rintro ⟨u, a, rfl, ⟨b, hb⟩, -⟩
    choose t ht using fun g : L ≃ₐ[K] L => ratio hζ (g • b) b (by rw [← smul_pow', hb]; exact smul_inc g a)
    exact ⟨MonoidHom.mk' t fun g h => inc_inj (L := L) (mul_right_cancel (b := b) (by
      rw [← ht, mul_smul, ht h, smul_mul', smul_inc, ht g, map_mul, mul_left_comm, mul_assoc])),
      Subtype.ext (same_class (hx _) hb (hy _) ht)⟩
