import OMAReductions.R_mo_49937_R3_H2_R1

-- Proof of mo-49937.R3.H2.R1.H3
-- Uniform proof for all continuous ρ : Gal(ℚ̄/ℚ) →* M₂(ℤ_[2]) via minimal 2-adic trace
-- valuation on the non-fixing coset of ℚ(i), its canonical open normal trace-stabilizer
-- subgroup N ≤ Gal(ℚ̄/ℚ(i)), rank-4 ℤ_[2]-linear dependence bounding [K₀ : N] ≤ 15,
-- and 2×2 Cayley-Hamilton + Cauchy's theorem yielding [K₀ : N] ≤ 12 and [L : ℚ] ≤ 24.

namespace OMA.P_mo_49937_R3_H2_R1_H3
open scoped Classical NumberField Pointwise
open AlgEquiv Matrix IntermediateField

private abbrev Ω := AlgebraicClosure ℚ
private abbrev G := Ω ≃ₐ[ℚ] Ω

private lemma two_ne_zero_padic : (2 : ℤ_[2]) ≠ 0 := by
  exact_mod_cast (by norm_num : (2 : ℕ) ≠ 0)

private lemma zmod2_eq_one_of_mul_eq_one {a b : ZMod 2} (h : a * b = 1) : a = 1 := by
  fin_cases a
  · change (0 : ZMod 2) * b = 1 at h
    rw [zero_mul] at h
    exact absurd h zero_ne_one
  · rfl

private lemma zmod2_eq_one_of_ne_zero {a : ZMod 2} (h : a ≠ 0) : a = 1 := by
  fin_cases a
  · exact absurd rfl h
  · rfl

private lemma dvd_two_iff_toZMod_eq_zero (x : ℤ_[2]) :
    (2 : ℤ_[2]) ∣ x ↔ PadicInt.toZMod x = 0 := by
  rw [← ZMod.val_eq_zero, PadicInt.val_toZMod_eq_zmodRepr, PadicInt.zmodRepr_eq_zero_iff_dvd]
  norm_num

private lemma pow_dvd_of_norm_lt {m : ℕ} {x : ℤ_[2]}
    (hx : ‖x‖ < (2 : ℝ) ^ (-(m : ℤ))) : (2 : ℤ_[2]) ^ (m + 1) ∣ x := by
  by_cases h0 : x = 0
  · simp [h0]
  · rw [PadicInt.norm_eq_zpow_neg_valuation h0] at hx
    have hlt : (-(x.valuation : ℤ)) < -(m : ℤ) := by
      have h2gt : (1 : ℝ) < (2 : ℝ) := by norm_num
      exact (zpow_lt_zpow_iff_right₀ h2gt).mp hx
    have hle : m + 1 ≤ x.valuation := by omega
    have hmem : x ∈ Ideal.span {(2 : ℤ_[2]) ^ (m + 1)} :=
      (PadicInt.mem_span_pow_iff_le_valuation x h0 (m + 1)).mpr hle
    exact Ideal.mem_span_singleton.mp hmem

private lemma exists_not_pow_dvd {x : ℤ_[2]} (hx : x ≠ 0) :
    ∃ k : ℕ, ¬ ((2 : ℤ_[2]) ^ (k + 1) ∣ x) := by
  refine ⟨x.valuation, fun h => ?_⟩
  have hmem : x ∈ Ideal.span {(2 : ℤ_[2]) ^ (x.valuation + 1)} :=
    Ideal.mem_span_singleton.mpr h
  have hle := (PadicInt.mem_span_pow_iff_le_valuation x hx (x.valuation + 1)).mp hmem
  omega

private noncomputable def bit (m : ℕ) (x : ℤ_[2]) : ZMod 2 :=
  if (2 : ℤ_[2]) ^ (m + 1) ∣ x then 0 else 1

private lemma bit_pow_mul (m : ℕ) (u : ℤ_[2]) :
    bit m ((2 : ℤ_[2]) ^ m * u) = PadicInt.toZMod u := by
  unfold bit
  have hpow : (2 : ℤ_[2]) ^ m ≠ 0 := pow_ne_zero m two_ne_zero_padic
  have hdvd : (2 : ℤ_[2]) ^ (m + 1) ∣ (2 : ℤ_[2]) ^ m * u ↔ (2 : ℤ_[2]) ∣ u := by
    rw [pow_succ]
    exact mul_dvd_mul_iff_left hpow
  rw [hdvd, dvd_two_iff_toZMod_eq_zero]
  by_cases hz : PadicInt.toZMod u = 0
  · rw [if_pos hz, hz]
  · rw [if_neg hz, zmod2_eq_one_of_ne_zero hz]

private lemma bit_eq_iff {m : ℕ} {x y : ℤ_[2]}
    (hx : (2 : ℤ_[2]) ^ m ∣ x) (hy : (2 : ℤ_[2]) ^ m ∣ y) :
    bit m x = bit m y ↔ (2 : ℤ_[2]) ^ (m + 1) ∣ x - y := by
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨v, rfl⟩ := hy
  rw [bit_pow_mul, bit_pow_mul, ← sub_eq_zero, ← map_sub, ← dvd_two_iff_toZMod_eq_zero,
    ← mul_sub, pow_succ]
  exact (mul_dvd_mul_iff_left (pow_ne_zero m two_ne_zero_padic)).symm

private lemma bit_sum_eq_zero {m n : ℕ} {c x : Fin n → ℤ_[2]}
    (hx : ∀ k, (2 : ℤ_[2]) ^ m ∣ x k) (hsum : ∑ k, c k * x k = 0) :
    ∑ k, PadicInt.toZMod (c k) * bit m (x k) = 0 := by
  choose y hy using hx
  have hmul : (2 : ℤ_[2]) ^ m * ∑ k, c k * y k = 0 := by
    rw [Finset.mul_sum]
    convert hsum using 2 with k
    rw [hy k]
    ring
  have hsumy : ∑ k, c k * y k = 0 :=
    (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero m two_ne_zero_padic)
  have hz := congrArg (PadicInt.toZMod (p := 2)) hsumy
  simp only [map_sum, map_mul, map_zero] at hz
  convert hz using 2 with k
  rw [hy k, bit_pow_mul]

private lemma exists_dep_five (M : Fin 5 → Matrix (Fin 2) (Fin 2) ℤ_[2]) :
    ∃ c : Fin 5 → ℤ_[2], (∑ k, c k • M k = 0) ∧ ∃ k₀, PadicInt.toZMod (c k₀) ≠ 0 := by
  let M' : Fin 5 → Matrix (Fin 2) (Fin 2) ℚ_[2] := fun k => (M k).map ((↑) : ℤ_[2] → ℚ_[2])
  have hnotli : ¬ LinearIndependent ℚ_[2] M' := by
    intro hli
    have hle := hli.fintype_card_le_finrank
    have hfin : Module.finrank ℚ_[2] (Matrix (Fin 2) (Fin 2) ℚ_[2]) = 4 := by
      rw [Module.finrank_matrix]
      norm_num
    rw [Fintype.card_fin, hfin] at hle
    omega
  rw [Fintype.not_linearIndependent_iff] at hnotli
  obtain ⟨q, hqsum, k₁, hk₁⟩ := hnotli
  let S : Finset (Fin 5) := Finset.univ.filter (fun k => q k ≠ 0)
  have hSne : S.Nonempty := ⟨k₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk₁⟩⟩
  obtain ⟨k₀, hk₀S, hk₀max⟩ := S.exists_max_image (fun k => ‖q k‖) hSne
  have hk₀ne : q k₀ ≠ 0 := (Finset.mem_filter.mp hk₀S).2
  have hnorm_le : ∀ k : Fin 5, ‖q k / q k₀‖ ≤ 1 := by
    intro k
    rw [norm_div]
    by_cases hqk : q k = 0
    · simp [hqk]
    · have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqk⟩
      exact (div_le_one (norm_pos_iff.mpr hk₀ne)).mpr (hk₀max k hkS)
  let c : Fin 5 → ℤ_[2] := fun k => ⟨q k / q k₀, hnorm_le k⟩
  refine ⟨c, ?_, k₀, ?_⟩
  · ext a b
    apply Subtype.ext
    have h0 : ∑ k : Fin 5, q k * (M k a b : ℚ_[2]) = 0 := by
      have h := congrFun (congrFun hqsum a) b
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, M', Matrix.zero_apply] at h
      exact h
    change ((∑ k : Fin 5, c k • M k) a b : ℚ_[2]) = ((0 : Matrix (Fin 2) (Fin 2) ℤ_[2]) a b : ℚ_[2])
    rw [Matrix.sum_apply, Matrix.zero_apply, PadicInt.coe_zero, PadicInt.coe_sum]
    calc ∑ k : Fin 5, ((c k • M k) a b : ℚ_[2])
        = ∑ k : Fin 5, (q k / q k₀) * (M k a b : ℚ_[2]) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Matrix.smul_apply, smul_eq_mul, PadicInt.coe_mul]
      _ = (q k₀)⁻¹ * ∑ k : Fin 5, q k * (M k a b : ℚ_[2]) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          ring
      _ = (q k₀)⁻¹ * 0 := by rw [h0]
      _ = 0 := mul_zero _
  · have hc0 : c k₀ = 1 := by
      apply Subtype.ext
      change q k₀ / q k₀ = 1
      exact div_self hk₀ne
    rw [hc0, map_one]
    decide

private lemma mat_sq (B : Matrix (Fin 2) (Fin 2) ℤ_[2]) :
    B * B = B.trace • B - B.det • (1 : Matrix (Fin 2) (Fin 2) ℤ_[2]) := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, Matrix.trace_fin_two, Matrix.det_fin_two] <;> ring

private lemma mat_cube (B : Matrix (Fin 2) (Fin 2) ℤ_[2]) :
    B * B * B = (B.trace ^ 2 - B.det) • B - (B.trace * B.det) • (1 : Matrix (Fin 2) (Fin 2) ℤ_[2]) := by
  rw [mat_sq B, sub_mul, smul_mul_assoc, smul_mul_assoc, one_mul, mat_sq B]
  ext a b
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private lemma apply_i_eq_or_neg {i : Ω} (hi : i ^ 2 = -1) (g : G) : g i = i ∨ g i = -i := by
  have hsq : (g i) ^ 2 = i ^ 2 := by
    rw [← map_pow, hi, map_neg, map_one]
  exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq

private lemma i_ne_neg_i {i : Ω} (hi : i ^ 2 = -1) : i ≠ -i := by
  intro h
  have h2 : (2 : Ω) * i = 0 := by linear_combination h
  have hi0 : i = 0 := (mul_eq_zero.mp h2).resolve_left two_ne_zero
  rw [hi0] at hi
  norm_num at hi

-- Part A: Index-2 open normal subgroup K₀ = {g : G | g i = i}
private def fixSubgroup (i : Ω) : Subgroup G where
  carrier := { g : G | g i = i }
  one_mem' := rfl
  mul_mem' {a b} ha hb := by
    change (a * b) i = i
    rw [AlgEquiv.mul_apply, hb, ha]
  inv_mem' {a} ha := by
    change a⁻¹ i = i
    exact a.injective (by rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]; exact ha.symm)

private lemma mem_fixSubgroup {i : Ω} {g : G} : g ∈ fixSubgroup i ↔ g i = i := Iff.rfl

private lemma fixSubgroup_normal {i : Ω} (hi : i ^ 2 = -1) : (fixSubgroup i).Normal := by
  constructor
  intro n hn g
  change (g * n * g⁻¹) i = i
  have hg := apply_i_eq_or_neg hi g
  have hginv : g⁻¹ i = g i := by
    rcases hg with h | h
    · exact g.injective (by rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply, h, h])
    · exact g.injective (by rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply, h, map_neg, h, neg_neg])
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hginv]
  rcases hg with h | h
  · rw [h, hn, h]
  · rw [h, map_neg, hn, map_neg, h, neg_neg]

private lemma fixSubgroup_index {i : Ω} {c : G} (hi : i ^ 2 = -1) (hci : c i ≠ i) :
    (fixSubgroup i).index = 2 := by
  have hne := i_ne_neg_i hi
  let ε : G →* ℤˣ :=
    { toFun := fun g => if g i = i then 1 else -1
      map_one' := by simp
      map_mul' := by
        intro g₁ g₂
        rcases apply_i_eq_or_neg hi g₁ with h1 | h1 <;> rcases apply_i_eq_or_neg hi g₂ with h2 | h2
        · simp [AlgEquiv.mul_apply, h1, h2]
        · simp [AlgEquiv.mul_apply, h1, h2, hne.symm]
        · simp [AlgEquiv.mul_apply, h1, h2, hne.symm]
        · simp [AlgEquiv.mul_apply, h1, h2, map_neg, hne.symm] }
  have hker : ε.ker = fixSubgroup i := by
    ext g
    change (if g i = i then (1 : ℤˣ) else -1) = 1 ↔ g i = i
    split_ifs with h
    · exact ⟨fun _ => h, fun _ => rfl⟩
    · exact ⟨fun h1 => absurd h1 (by decide), fun hg => absurd hg h⟩
  have hsurj : Function.Surjective ε := by
    intro u
    rcases Int.units_eq_one_or u with rfl | rfl
    · exact ⟨1, by simp [ε]⟩
    · exact ⟨c, by simp [ε, hci]⟩
  rw [← hker, Subgroup.index]
  have e := QuotientGroup.quotientKerEquivOfSurjective ε hsurj
  rw [Nat.card_congr e.toEquiv]
  change Nat.card ℤˣ = 2
  rw [Nat.card_eq_fintype_card]
  decide

private lemma fixSubgroup_isOpen [IsGalois ℚ Ω] (i : Ω) : IsOpen (fixSubgroup i : Set G) := by
  have heq : fixSubgroup i = (IntermediateField.adjoin ℚ ({i} : Set Ω)).fixingSubgroup := by
    ext g
    rw [mem_fixSubgroup, IntermediateField.mem_fixingSubgroup_iff]
    constructor
    · intro hg x hx
      have hle : IntermediateField.adjoin ℚ ({i} : Set Ω) ≤
          IntermediateField.fixedField (Subgroup.zpowers g) := by
        rw [IntermediateField.adjoin_le_iff]
        intro y hy
        rcases Set.mem_singleton_iff.mp hy with rfl
        intro ⟨k, hk⟩
        exact (Subgroup.zpowers_le (H := fixSubgroup y)).mpr hg hk
      exact hle hx ⟨g, Subgroup.mem_zpowers g⟩
    · intro h
      exact h i (IntermediateField.subset_adjoin ℚ {i} (Set.mem_singleton i))
  rw [heq]
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ ({i} : Set Ω)) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsAlgebraic.isAlgebraic i).isIntegral
  exact (InfiniteGalois.isOpen_iff_finite _).mpr inferInstance

-- Part C: Canonical open normal subgroup N ≤ fixSubgroup i
private def traceStab (ρ : G →* Matrix (Fin 2) (Fin 2) ℤ_[2]) (i : Ω) (m : ℕ) : Subgroup G where
  carrier := { n : G | n ∈ fixSubgroup i ∧
    ∀ g : G, g i ≠ i → (2 : ℤ_[2]) ^ (m + 1) ∣ (ρ (g * n)).trace - (ρ g).trace }
  one_mem' := ⟨(fixSubgroup i).one_mem, fun _ _ => by simp⟩
  mul_mem' {a b} ha hb := by
    refine ⟨(fixSubgroup i).mul_mem ha.1 hb.1, fun g hgi => ?_⟩
    have hga : (g * a) i ≠ i := by
      rw [AlgEquiv.mul_apply, ha.1]
      exact hgi
    have hsub : (ρ (g * (a * b))).trace - (ρ g).trace =
        ((ρ ((g * a) * b)).trace - (ρ (g * a)).trace) +
          ((ρ (g * a)).trace - (ρ g).trace) := by
      rw [mul_assoc]
      ring
    rw [hsub]
    exact dvd_add (hb.2 (g * a) hga) (ha.2 g hgi)
  inv_mem' {a} ha := by
    refine ⟨(fixSubgroup i).inv_mem ha.1, fun g hgi => ?_⟩
    have hga : (g * a⁻¹) i ≠ i := by
      rw [AlgEquiv.mul_apply, (fixSubgroup i).inv_mem ha.1]
      exact hgi
    have h1 := ha.2 (g * a⁻¹) hga
    rw [mul_assoc, inv_mul_cancel, mul_one] at h1
    have hneg : (ρ (g * a⁻¹)).trace - (ρ g).trace = -((ρ g).trace - (ρ (g * a⁻¹)).trace) := by
      ring
    rw [hneg]
    exact dvd_neg.mpr h1

private lemma traceStab_le (ρ : G →* Matrix (Fin 2) (Fin 2) ℤ_[2]) (i : Ω) (m : ℕ) :
    traceStab ρ i m ≤ fixSubgroup i :=
  fun _ hn => hn.1

private lemma traceStab_normal (ρ : G →* Matrix (Fin 2) (Fin 2) ℤ_[2]) {i : Ω} (hi : i ^ 2 = -1)
    (m : ℕ) : (traceStab ρ i m).Normal := by
  have hK0 : (fixSubgroup i).Normal := fixSubgroup_normal hi
  constructor
  intro n hn x
  refine ⟨hK0.conj_mem n hn.1 x, fun g hgi => ?_⟩
  have hgx : (x⁻¹ * g * x) i ≠ i := by
    intro heq
    have hmem : x⁻¹ * g * x ∈ fixSubgroup i := heq
    have hgmem : g ∈ fixSubgroup i := by
      have := hK0.conj_mem _ hmem x
      simpa [mul_assoc] using this
    exact hgi hgmem
  have h1 := hn.2 (x⁻¹ * g * x) hgx
  have htr1 : (ρ (g * (x * n * x⁻¹))).trace = (ρ (x⁻¹ * g * x * n)).trace := by
    have hmul : ρ (g * (x * n * x⁻¹)) = (ρ g * ρ x * ρ n) * ρ x⁻¹ := by
      simp [map_mul, mul_assoc]
    rw [hmul, Matrix.trace_mul_comm]
    congr 1
    simp [map_mul, mul_assoc]
  have htr2 : (ρ (x⁻¹ * g * x)).trace = (ρ g).trace := by
    have hmul : ρ (x⁻¹ * g * x) = ρ x⁻¹ * (ρ g * ρ x) := by
      simp [map_mul, mul_assoc]
    rw [hmul, Matrix.trace_mul_comm]
    have hxx : ρ x * ρ x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    rw [Matrix.mul_assoc, hxx, Matrix.mul_one]
  rw [htr1, ← htr2]
  exact h1

private lemma traceStab_isOpen [IsGalois ℚ Ω] (ρ : G →* Matrix (Fin 2) (Fin 2) ℤ_[2])
    (hcont : Continuous ρ) (i : Ω) (m : ℕ) : IsOpen (traceStab ρ i m : Set G) := by
  let B : Set (Matrix (Fin 2) (Fin 2) ℤ_[2]) :=
    ⋂ (a : Fin 2) (b : Fin 2),
      { M : Matrix (Fin 2) (Fin 2) ℤ_[2] |
        ‖M a b - (1 : Matrix (Fin 2) (Fin 2) ℤ_[2]) a b‖ < (2 : ℝ) ^ (-(m : ℤ)) }
  have hB_open : IsOpen B := by
    refine isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b => ?_
    have hcont_ab : Continuous (fun M : Matrix (Fin 2) (Fin 2) ℤ_[2] =>
        M a b - (1 : Matrix (Fin 2) (Fin 2) ℤ_[2]) a b) := by
      fun_prop
    exact isOpen_lt hcont_ab.norm continuous_const
  let U : Set G := (fixSubgroup i : Set G) ∩ ρ ⁻¹' B
  have hU_open : IsOpen U := (fixSubgroup_isOpen i).inter (hB_open.preimage hcont)
  have h1U : (1 : G) ∈ U := by
    refine ⟨(fixSubgroup i).one_mem, ?_⟩
    simp only [Set.mem_preimage, map_one, B, Set.mem_iInter, Set.mem_ofPred_eq, sub_self, norm_zero]
    intro a b
    exact zpow_pos (by norm_num) _
  have hUN : U ⊆ (traceStab ρ i m : Set G) := by
    intro n hn
    refine ⟨hn.1, fun g _ => ?_⟩
    have hentry : ∀ a b : Fin 2, (2 : ℤ_[2]) ^ (m + 1) ∣ (ρ n - 1) a b := fun a b =>
      pow_dvd_of_norm_lt (Set.mem_iInter.mp (Set.mem_iInter.mp hn.2 a) b)
    have hdiff : (ρ (g * n)).trace - (ρ g).trace = (ρ g * (ρ n - 1)).trace := by
      rw [map_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub]
    rw [hdiff, Matrix.trace_fin_two]
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    exact dvd_add
      (dvd_add (dvd_mul_of_dvd_right (hentry 0 0) _) (dvd_mul_of_dvd_right (hentry 1 0) _))
      (dvd_add (dvd_mul_of_dvd_right (hentry 0 1) _) (dvd_mul_of_dvd_right (hentry 1 1) _))
  exact Subgroup.isOpen_of_mem_nhds (traceStab ρ i m)
    (Filter.mem_of_superset (hU_open.mem_nhds h1U) hUN)

-- Part D: Rank-4 ℤ_[2]-linear dependence → Finite (K₀ ⧸ N') ∧ Nat.card (K₀ ⧸ N') ≤ 15
private lemma card_quot_le15 (ρ : G →* Matrix (Fin 2) (Fin 2) ℤ_[2]) {i : Ω} {c₀ : G} {m : ℕ}
    (hc₀i : c₀ i ≠ i) (hc₀tr : ¬ ((2 : ℤ_[2]) ^ (m + 1) ∣ (ρ c₀).trace))
    (hm_dvd : ∀ g : G, g i ≠ i → (2 : ℤ_[2]) ^ m ∣ (ρ g).trace) :
    let K₀ := fixSubgroup i
    let N' := (traceStab ρ i m).subgroupOf K₀
    Finite (K₀ ⧸ N') ∧ Nat.card (K₀ ⧸ N') ≤ 15 := by
  intro K₀ N'
  let T := { g : G // g i ≠ i }
  let F : K₀ → (T → ZMod 2) := fun b g => bit m ((ρ (g.1 * b.1)).trace)
  have hF_no5 : ∀ b : Fin 5 → K₀, ¬ LinearIndependent (ZMod 2) (fun k => F (b k)) := by
    intro b hli
    obtain ⟨d, hdsum, k₀, hk₀⟩ := exists_dep_five (fun k => ρ (b k).1)
    have hzero : ∑ k : Fin 5, PadicInt.toZMod (d k) • F (b k) = 0 := by
      ext g
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      apply bit_sum_eq_zero
      · intro k
        apply hm_dvd
        rw [AlgEquiv.mul_apply, (b k).2]
        exact g.2
      · have hmat : ∑ k : Fin 5, d k * (ρ (g.1 * (b k).1)).trace =
            (ρ g.1 * ∑ k : Fin 5, d k • ρ (b k).1).trace := by
          rw [Matrix.mul_sum, Matrix.trace_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, map_mul]
        rw [hmat, hdsum, Matrix.mul_zero, Matrix.trace_zero]
    rw [Fintype.linearIndependent_iff] at hli
    exact hk₀ (hli (fun k => PadicInt.toZMod (d k)) hzero k₀)

  obtain ⟨s, hs_sub, hs_span, hs_ind⟩ := exists_linearIndependent (ZMod 2) (Set.range F)
  have hs_fin : s.Finite := by
    by_contra hinf
    obtain ⟨t, ht_sub, ht_card⟩ := Set.Infinite.exists_subset_card_eq hinf 5
    have e : Fin 5 ≃ t := (Fintype.equivFinOfCardEq (by simp [ht_card])).symm
    have hmem_range : ∀ k : Fin 5, (e k : T → ZMod 2) ∈ Set.range F :=
      fun k => hs_sub (ht_sub (e k).2)
    choose b hb using hmem_range
    have hcomp : LinearIndependent (ZMod 2) (fun k : Fin 5 => F (b k)) := by
      have h1 : (fun k : Fin 5 => F (b k)) = ((↑) : s → (T → ZMod 2)) ∘
          (fun k : Fin 5 => ⟨(e k).1, ht_sub (e k).2⟩) := by
        ext k g
        exact congrFun (hb k) g
      rw [h1]
      refine hs_ind.comp _ fun k₁ k₂ h => e.injective (Subtype.ext (congrArg (Subtype.val : s → _) h))
    exact hF_no5 b hcomp
  let s_fin : Finset (T → ZMod 2) := hs_fin.toFinset
  have hs_card : s_fin.card ≤ 4 := by
    by_contra hgt
    have h5 : 5 ≤ s_fin.card := by omega
    obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq h5
    have e : Fin 5 ≃ t := (Fintype.equivFinOfCardEq (by simp [ht_card])).symm
    have hmem_range : ∀ k : Fin 5, (e k : T → ZMod 2) ∈ Set.range F :=
      fun k => hs_sub ((hs_fin.mem_toFinset).mp (ht_sub (e k).2))
    choose b hb using hmem_range
    have hcomp : LinearIndependent (ZMod 2) (fun k : Fin 5 => F (b k)) := by
      have h1 : (fun k : Fin 5 => F (b k)) = ((↑) : s → (T → ZMod 2)) ∘
          (fun k : Fin 5 => ⟨(e k).1, (hs_fin.mem_toFinset).mp (ht_sub (e k).2)⟩) := by
        ext k g
        exact congrFun (hb k) g
      rw [h1]
      refine hs_ind.comp _ fun k₁ k₂ h => e.injective (Subtype.ext (congrArg (Subtype.val : s → _) h))
    exact hF_no5 b hcomp

  let W : Submodule (ZMod 2) (T → ZMod 2) := Submodule.span (ZMod 2) (s_fin : Set (T → ZMod 2))
  have hF_mem_W : ∀ b : K₀, F b ∈ W := by
    intro b
    have : (s_fin : Set (T → ZMod 2)) = s := hs_fin.coe_toFinset
    rw [show W = Submodule.span (ZMod 2) s by simp [W, this], hs_span]
    exact Submodule.subset_span ⟨b, rfl⟩
  have hW_surj : Function.Surjective (fun coeff : s_fin → ZMod 2 =>
      (⟨∑ x : s_fin, coeff x • (x : T → ZMod 2),
        Submodule.sum_mem W fun x _ => Submodule.smul_mem W _ (Submodule.subset_span x.2)⟩ : W)) := by
    intro ⟨w, hw⟩
    rw [Submodule.mem_span_finset] at hw
    obtain ⟨coeff, _, hsum⟩ := hw
    refine ⟨fun x => coeff x.1, Subtype.ext ?_⟩
    change ∑ x : s_fin, coeff x.1 • x.1 = w
    rw [← hsum]
    simpa using Finset.sum_attach s_fin (fun x => coeff x • x)
  have hW_fin : Finite W := Finite.of_surjective _ hW_surj
  have hW_card : Nat.card W ≤ 16 := by
    calc Nat.card W ≤ Nat.card (s_fin → ZMod 2) := Nat.card_le_card_of_surjective _ hW_surj
      _ = 2 ^ s_fin.card := by
          rw [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_coe]
      _ ≤ 2 ^ 4 := Nat.pow_le_pow_right (by norm_num) hs_card
      _ = 16 := by norm_num

  have hF_ne_zero : ∀ b : K₀, F b ≠ 0 := by
    intro b h0
    have hg : (c₀ * b.1⁻¹) i ≠ i := by
      rw [AlgEquiv.mul_apply, K₀.inv_mem b.2]
      exact hc₀i
    have hval := congrFun h0 ⟨c₀ * b.1⁻¹, hg⟩
    simp only [F, Pi.zero_apply, mul_assoc, inv_mul_cancel, mul_one, bit] at hval
    rw [if_neg hc₀tr] at hval
    exact one_ne_zero hval

  have hF_eq_iff : ∀ b₁ b₂ : K₀, F b₁ = F b₂ ↔ b₂⁻¹ * b₁ ∈ N' := by
    intro b₁ b₂
    constructor
    · intro h
      refine ⟨K₀.mul_mem (K₀.inv_mem b₂.2) b₁.2, fun g hgi => ?_⟩
      have hgb2 : (g * b₂.1⁻¹) i ≠ i := by
        rw [AlgEquiv.mul_apply, K₀.inv_mem b₂.2]
        exact hgi
      have hval := congrFun h ⟨g * b₂.1⁻¹, hgb2⟩
      simp only [F, mul_assoc] at hval
      have hinv : g * (b₂.1⁻¹ * b₂.1) = g := by rw [inv_mul_cancel, mul_one]
      rw [hinv] at hval
      have h1 : (2 : ℤ_[2]) ^ m ∣ (ρ (g * (b₂.1⁻¹ * b₁.1))).trace := by
        apply hm_dvd
        rw [AlgEquiv.mul_apply, K₀.mul_mem (K₀.inv_mem b₂.2) b₁.2]
        exact hgi
      exact (bit_eq_iff h1 (hm_dvd g hgi)).mp hval
    · intro h
      ext ⟨g, hgi⟩
      have hgb2 : (g * b₂.1) i ≠ i := by
        rw [AlgEquiv.mul_apply, b₂.2]
        exact hgi
      have h1 : (2 : ℤ_[2]) ^ m ∣ (ρ (g * b₁.1)).trace := by
        apply hm_dvd
        rw [AlgEquiv.mul_apply, b₁.2]
        exact hgi
      rw [bit_eq_iff h1 (hm_dvd (g * b₂.1) hgb2)]
      have hdvd := h.2 (g * b₂.1) hgb2
      simp only [Subgroup.coe_subtype] at hdvd
      have hsimp : g * b₂.1 * (b₂⁻¹ * b₁).1 = g * b₁.1 := by
        change g * b₂.1 * (b₂.1⁻¹ * b₁.1) = g * b₁.1
        rw [mul_assoc, ← mul_assoc b₂.1, mul_inv_cancel, one_mul]
      rw [hsimp] at hdvd
      exact hdvd

  let ψ : K₀ ⧸ N' → { w : W // w ≠ 0 } :=
    Quotient.lift
      (fun b : K₀ => ⟨⟨F b, hF_mem_W b⟩, fun h => hF_ne_zero b (congrArg Subtype.val h)⟩)
      (fun b₁ b₂ hrel => by
        have hmem : b₁⁻¹ * b₂ ∈ N' := (QuotientGroup.leftRel_apply).mp hrel
        have hmem' : b₂⁻¹ * b₁ ∈ N' := by
          have := N'.inv_mem hmem
          simpa [_root_.mul_inv_rev] using this
        apply Subtype.ext
        apply Subtype.ext
        exact (hF_eq_iff b₁ b₂).mpr hmem')
  have hψ_inj : Function.Injective ψ := by
    intro x y hxy
    refine Quotient.inductionOn₂ x y (fun b₁ b₂ h => ?_) hxy
    have hFeq : F b₁ = F b₂ := congrArg (fun z => (z.1 : T → ZMod 2)) h
    have hmem : b₂⁻¹ * b₁ ∈ N' := (hF_eq_iff b₁ b₂).mp hFeq
    have hmem' : b₁⁻¹ * b₂ ∈ N' := by
      have := N'.inv_mem hmem
      simpa [_root_.mul_inv_rev] using this
    exact Quotient.sound ((QuotientGroup.leftRel_apply).mpr hmem')

  have hKN'_fin : Finite (K₀ ⧸ N') := Finite.of_injective ψ hψ_inj
  refine ⟨hKN'_fin, ?_⟩
  have h1 : Nat.card (K₀ ⧸ N') ≤ Nat.card { w : W // w ≠ 0 } :=
    Nat.card_le_card_of_injective ψ hψ_inj
  have h2 : Nat.card { w : W // w ≠ 0 } + 1 = Nat.card W := by
    let _ := Fintype.ofFinite W
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    have hcompl : Fintype.card { w : W // w ≠ 0 } = Fintype.card W - Fintype.card { w : W // w = 0 } :=
      Fintype.card_subtype_compl (fun w : W => w = 0)
    have h0 : Fintype.card { w : W // w = 0 } = 1 := Fintype.card_unique
    have hpos : 0 < Fintype.card W := Fintype.card_pos
    omega
  omega

-- Part E: 2×2 Cayley-Hamilton + Cauchy's theorem → (traceStab ρ i m).index ≤ 24
private lemma traceStab_index_le24 (ρ : G →* Matrix (Fin 2) (Fin 2) ℤ_[2]) {i : Ω} {c₀ : G} {m : ℕ}
    (hi : i ^ 2 = -1) (hc₀i : c₀ i ≠ i) (hc₀tr : ¬ ((2 : ℤ_[2]) ^ (m + 1) ∣ (ρ c₀).trace))
    (hm_dvd : ∀ g : G, g i ≠ i → (2 : ℤ_[2]) ^ m ∣ (ρ g).trace) :
    (traceStab ρ i m).index ≤ 24 := by
  let K₀ := fixSubgroup i
  let N := traceStab ρ i m
  let N' := N.subgroupOf K₀
  have : N.Normal := traceStab_normal ρ hi m
  have : N'.Normal := Subgroup.normal_subgroupOf
  obtain ⟨hKN'_fin, hKN'_le15⟩ := card_quot_le15 ρ hc₀i hc₀tr hm_dvd
  have : Finite (K₀ ⧸ N') := hKN'_fin
  have hpow6 : ∀ x : K₀ ⧸ N', x ^ 6 = 1 := by
    intro x
    refine Quotient.inductionOn x fun b => ?_
    let B : Matrix (Fin 2) (Fin 2) ℤ_[2] := ρ b.1
    have hdet_unit : PadicInt.toZMod B.det = 1 := by
      have h1 : B.det * (ρ b.1⁻¹).det = 1 := by
        rw [← Matrix.det_mul, ← map_mul, mul_inv_cancel, map_one, Matrix.det_one]
      have h2 := congrArg (PadicInt.toZMod (p := 2)) h1
      rw [map_mul, map_one] at h2
      exact zmod2_eq_one_of_mul_eq_one h2
    have hdet_p1 : (2 : ℤ_[2]) ∣ B.det + 1 := by
      rw [dvd_two_iff_toZMod_eq_zero, map_add, hdet_unit, map_one]
      rfl
    have hsq_or_cube : b.1 ^ 2 ∈ N ∨ b.1 ^ 3 ∈ N := by
      by_cases htr : PadicInt.toZMod B.trace = 0
      · left
        refine ⟨(fixSubgroup i).pow_mem b.2 2, fun g hgi => ?_⟩
        have htr_dvd : (2 : ℤ_[2]) ∣ B.trace := (dvd_two_iff_toZMod_eq_zero _).mpr htr
        have hdiff : (ρ (g * b.1 ^ 2)).trace - (ρ g).trace =
            B.trace * (ρ (g * b.1)).trace - (B.det + 1) * (ρ g).trace := by
          have hbb : ρ (g * b.1 ^ 2) = ρ g * (B * B) := by
            rw [sq, map_mul, map_mul]
          rw [hbb, mat_sq B, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one,
            Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
            ← map_mul]
          ring
        rw [hdiff, pow_succ']
        have hgb : (g * b.1) i ≠ i := by
          rw [AlgEquiv.mul_apply, b.2]
          exact hgi
        exact dvd_sub (mul_dvd_mul htr_dvd (hm_dvd _ hgb)) (mul_dvd_mul hdet_p1 (hm_dvd _ hgi))
      · right
        have htr1 : PadicInt.toZMod B.trace = 1 := zmod2_eq_one_of_ne_zero htr
        refine ⟨(fixSubgroup i).pow_mem b.2 3, fun g hgi => ?_⟩
        have h1 : (2 : ℤ_[2]) ∣ B.trace ^ 2 - B.det := by
          rw [dvd_two_iff_toZMod_eq_zero, map_sub, map_pow, htr1, hdet_unit]
          rfl
        have h2 : (2 : ℤ_[2]) ∣ B.trace * B.det + 1 := by
          rw [dvd_two_iff_toZMod_eq_zero, map_add, map_mul, htr1, hdet_unit, map_one]
          rfl
        have hdiff : (ρ (g * b.1 ^ 3)).trace - (ρ g).trace =
            (B.trace ^ 2 - B.det) * (ρ (g * b.1)).trace - (B.trace * B.det + 1) * (ρ g).trace := by
          have hbbb : ρ (g * b.1 ^ 3) = ρ g * (B * B * B) := by
            rw [pow_succ, sq, map_mul, map_mul, map_mul]
          rw [hbbb, mat_cube B, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one,
            Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
            ← map_mul]
          ring
        rw [hdiff, pow_succ']
        have hgb : (g * b.1) i ≠ i := by
          rw [AlgEquiv.mul_apply, b.2]
          exact hgi
        exact dvd_sub (mul_dvd_mul h1 (hm_dvd _ hgb)) (mul_dvd_mul h2 (hm_dvd _ hgi))
    rcases hsq_or_cube with h2 | h3
    · have hx2 : (QuotientGroup.mk b : K₀ ⧸ N') ^ 2 = 1 := by
        rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
        show K₀.subtype (b ^ 2) ∈ N
        rw [Subgroup.coe_subtype, Subgroup.coe_pow]
        exact h2
      change (QuotientGroup.mk b : K₀ ⧸ N') ^ 6 = 1
      rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, hx2, one_pow]
    · have hx3 : (QuotientGroup.mk b : K₀ ⧸ N') ^ 3 = 1 := by
        rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
        show K₀.subtype (b ^ 3) ∈ N
        rw [Subgroup.coe_subtype, Subgroup.coe_pow]
        exact h3
      change (QuotientGroup.mk b : K₀ ⧸ N') ^ 6 = 1
      rw [show (6 : ℕ) = 3 * 2 by norm_num, pow_mul, hx3, one_pow]

  have hprime_dvd6 : ∀ p : ℕ, p.Prime → p ∣ Nat.card (K₀ ⧸ N') → p ∣ 6 := by
    intro p hp hpq
    have : Fact p.Prime := ⟨hp⟩
    let _ := Fintype.ofFinite (K₀ ⧸ N')
    have hpcard : p ∣ Fintype.card (K₀ ⧸ N') := by rwa [← Nat.card_eq_fintype_card]
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card p hpcard
    rw [← hx]
    exact orderOf_dvd_of_pow_eq_one (hpow6 x)

  have hKN'_le12 : Nat.card (K₀ ⧸ N') ≤ 12 := by
    change Nat.card (K₀ ⧸ N') ≤ 15 at hKN'_le15
    have h13 : Nat.card (K₀ ⧸ N') ≠ 13 := fun h => by
      have := hprime_dvd6 13 (by norm_num) (by rw [h])
      omega
    have h14 : Nat.card (K₀ ⧸ N') ≠ 14 := fun h => by
      have := hprime_dvd6 7 (by norm_num) (by rw [h]; norm_num)
      omega
    have h15 : Nat.card (K₀ ⧸ N') ≠ 15 := fun h => by
      have := hprime_dvd6 5 (by norm_num) (by rw [h]; norm_num)
      omega
    omega

  have hmul : N.relIndex K₀ * K₀.index = N.index := Subgroup.relIndex_mul_index (traceStab_le ρ i m)
  have hrel : N.relIndex K₀ = Nat.card (K₀ ⧸ N') := rfl
  have hK₀_idx : K₀.index = 2 := fixSubgroup_index hi hc₀i
  rw [← hmul, hrel, hK₀_idx]
  omega

-- Part F: Build L := fixedField N and close H3
private lemma build_field [IsGalois ℚ Ω] (ρ : G →* Matrix (Fin 2) (Fin 2) ℤ_[2])
    (hcont : Continuous ρ) {i : Ω} {c₀ : G} {m : ℕ}
    (hi : i ^ 2 = -1) (hc₀i : c₀ i ≠ i) (hc₀tr : ¬ ((2 : ℤ_[2]) ^ (m + 1) ∣ (ρ c₀).trace))
    (hN_index : (traceStab ρ i m).index ≤ 24) :
    ∃ (L : IntermediateField ℚ Ω) (_ : NumberField L) (_ : IsGalois ℚ L),
      Module.finrank ℚ L ≤ 24 ∧
      (∀ g : G, g i = i → ρ g = 1 → restrictNormalHom L g = 1) ∧
      ∃ (j : 𝓞 L) (σ : L ≃ₐ[ℚ] L), j ^ 2 = -1 ∧ σ • j = -j ∧
        ∀ g : G, restrictNormalHom L g = σ → (ρ g).trace ≠ 0 := by
  let N := traceStab ρ i m
  have hN_open : IsOpen (N : Set G) := traceStab_isOpen ρ hcont i m
  have hN_closed : IsClosed (N : Set G) := Subgroup.isClosed_of_isOpen N hN_open
  have hN_normal : N.Normal := traceStab_normal ρ hi m
  let Ncl : ClosedSubgroup G := ⟨N, hN_closed⟩
  let L : IntermediateField ℚ Ω := IntermediateField.fixedField N
  have hfix : L.fixingSubgroup = N := InfiniteGalois.fixingSubgroup_fixedField Ncl
  have hL_open_norm : IsOpen (L.fixingSubgroup : Set G) ∧ L.fixingSubgroup.Normal := by
    rw [hfix]
    exact ⟨hN_open, hN_normal⟩
  have hL_fin_gal : FiniteDimensional ℚ L ∧ IsGalois ℚ L :=
    (InfiniteGalois.isOpen_and_normal_iff_finite_and_isGalois L).mp hL_open_norm
  have hL_fd : FiniteDimensional ℚ L := hL_fin_gal.1
  have hL_gal : IsGalois ℚ L := hL_fin_gal.2
  let hL_nf : NumberField L :=
    { to_charZero := inferInstance
      to_finiteDimensional := hL_fd }

  have hker_restrict : (restrictNormalHom L).ker = N := by
    rw [← hfix]
    ext g
    rw [MonoidHom.mem_ker, IntermediateField.mem_fixingSubgroup_iff]
    constructor
    · intro h x hx
      have hcomm : ((restrictNormalHom L g) ⟨x, hx⟩ : Ω) = g x :=
        AlgEquiv.restrictNormal_commutes g L ⟨x, hx⟩
      rw [← hcomm, h]
      rfl
    · intro h
      ext ⟨x, hx⟩
      exact (AlgEquiv.restrictNormal_commutes g L ⟨x, hx⟩).trans (h x hx)

  have hfinrank : Module.finrank ℚ L ≤ 24 := by
    have hcard : Nat.card (L ≃ₐ[ℚ] L) = Module.finrank ℚ L :=
      IsGalois.card_aut_eq_finrank ℚ L
    have heq : G ⧸ N ≃* (L ≃ₐ[ℚ] L) :=
      (QuotientGroup.quotientMulEquivOfEq hker_restrict.symm).trans
        (QuotientGroup.quotientKerEquivOfSurjective (restrictNormalHom L)
          (AlgEquiv.restrictNormalHom_surjective Ω))
    rw [← hcard, ← Nat.card_congr heq.toEquiv]
    exact hN_index

  have hker_cond : ∀ g : G, g i = i → ρ g = 1 → restrictNormalHom L g = 1 := by
    intro g hgi hρg
    rw [← MonoidHom.mem_ker, hker_restrict]
    refine ⟨hgi, fun h _ => ?_⟩
    rw [map_mul, hρg, Matrix.mul_one, sub_self]
    exact dvd_zero _

  have hiL : i ∈ L := fun ⟨_, hn⟩ => hn.1
  let iL : L := ⟨i, hiL⟩
  have hiL_sq : iL ^ 2 = -1 := Subtype.ext hi
  have hiL_int : IsIntegral ℤ iL :=
    ⟨Polynomial.X ^ 2 + 1, Polynomial.monic_X_pow_add_C 1 (by norm_num), by simp [hiL_sq]⟩
  let j : 𝓞 L := ⟨iL, hiL_int⟩
  have hj_sq : j ^ 2 = -1 := Subtype.ext hiL_sq
  let σ : L ≃ₐ[ℚ] L := restrictNormalHom L c₀
  have hσ_j : σ • j = -j := by
    apply Subtype.ext
    apply Subtype.ext
    have hcomm : ((restrictNormalHom L c₀) iL : Ω) = c₀ i :=
      AlgEquiv.restrictNormal_commutes c₀ L iL
    change ((restrictNormalHom L c₀) iL : Ω) = -i
    rw [hcomm]
    exact (apply_i_eq_or_neg hi c₀).resolve_left hc₀i

  refine ⟨L, hL_nf, hL_gal, hfinrank, hker_cond, j, σ, hj_sq, hσ_j, ?_⟩
  intro g hg
  have hmemN : c₀⁻¹ * g ∈ N := by
    rw [← hker_restrict, MonoidHom.mem_ker, map_mul, map_inv, hg]
    exact inv_mul_cancel _
  have hdvd := hmemN.2 c₀ hc₀i
  rw [← mul_assoc, mul_inv_cancel, one_mul] at hdvd
  intro htr0
  rw [htr0, zero_sub, dvd_neg] at hdvd
  exact hc₀tr hdvd

theorem solution : OMA.R_mo_49937_R3_H2_R1.H3 := by
  intro ρ i c hcont hi hci htrc
  have : IsAlgClosure ℚ Ω := by
    convert! AlgebraicClosure.instIsAlgClosure ℚ using 1
  have : IsGalois ℚ Ω := IsAlgClosure.isGalois ℚ Ω
  have hex : ∃ k : ℕ, ∃ g : G, g i ≠ i ∧ ¬ ((2 : ℤ_[2]) ^ (k + 1) ∣ (ρ g).trace) := by
    obtain ⟨k, hk⟩ := exists_not_pow_dvd htrc
    exact ⟨k, c, hci, hk⟩
  let m : ℕ := Nat.find hex
  obtain ⟨c₀, hc₀i, hc₀tr⟩ := Nat.find_spec hex
  have hm_dvd : ∀ g : G, g i ≠ i → (2 : ℤ_[2]) ^ m ∣ (ρ g).trace := by
    intro g hgi
    cases hm : m with
    | zero => exact one_dvd _
    | succ k =>
      have hmin := Nat.find_min hex (show k < m by omega)
      push Not at hmin
      exact hmin g hgi
  have hN_index : (traceStab ρ i m).index ≤ 24 :=
    traceStab_index_le24 ρ hi hc₀i hc₀tr hm_dvd
  exact build_field ρ hcont hi hc₀i hc₀tr hN_index

end OMA.P_mo_49937_R3_H2_R1_H3

theorem OMA.solution : OMA.R_mo_49937_R3_H2_R1.H3 :=
  OMA.P_mo_49937_R3_H2_R1_H3.solution
