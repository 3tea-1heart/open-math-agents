import OMAReductions.R_oeis_a234937_R1_H2_R1
import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing

/-!
# Proof of `oeis-a234937.R1.H2.R1.H1`

Proves Ramanujan's congruence `(691 : ℤ) ∣ tau p - (1 + (p : ℤ) ^ 11)` for every prime `p`.

1. Using `ModularForm.LevelOne.DimensionFormula`, the weight-12 modular form `E₁₂ - E₄³` has
   vanishing constant term, hence is a cusp form and a scalar multiple of `CuspForm.discriminant`.
   Matching the `q¹` coefficient gives `E₁₂ - E₄³ = (-432000 / 691) • Δ`.
2. Splitting the infinite product `cuspFunction 1 Δ q = q * ∏' i, (1 - q^(i+1))^24` at `m` and
   bounding the tail `∏' j, (1 - q^(m+1+j))^24 - 1 = O(‖q‖^(m+1))` shows that the `m`-th
   `q`-expansion coefficient of `Δ` equals `OMA.S_oeis_a234937.tau m`.
3. Comparing coefficients at `m = p`, using integrality of the `q`-expansion of `E₄³` and
   `gcd(65520, 691) = 1`, yields `(691 : ℤ) ∣ tau p - (1 + p^11)`.
-/

namespace OMA.P_oeis_a234937_R1_H2_R1_H1

open UpperHalfPlane ModularForm ModularFormClass MatrixGroups EisensteinSeries
open PowerSeries Polynomial Filter Topology ArithmeticFunction
open OMA.S_oeis_a234937

private noncomputable abbrev Delta := ModularForm.discriminant

private noncomputable def E12 : ModularForm 𝒮ℒ 12 :=
  ModularForm.E (by decide : 3 ≤ 12)

private noncomputable def E12SubE4Cube : ModularForm 𝒮ℒ 12 :=
  E12 - ModularForm.mcast (by decide) (E₄.pow 3)

private lemma E12SubE4Cube_qExpansion :
    qExpansion 1 E12SubE4Cube = qExpansion 1 E12 - (qExpansion 1 E₄) ^ 3 := by
  simp only [E12SubE4Cube, FunLike.coe_sub, coe_mcast,
    ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]

private lemma bernoulli_four : _root_.bernoulli 4 = -1 / 30 := by
  decide +kernel

private lemma bernoulli_twelve : _root_.bernoulli 12 = -691 / 2730 := by
  decide +kernel

private lemma E12_qExpansion_coeff (m : ℕ) (hm : 1 ≤ m) :
    (qExpansion 1 E12).coeff m = (65520 / 691 : ℂ) * (ArithmeticFunction.sigma 11 m : ℂ) := by
  have h := EisensteinSeries.E_qExpansion_coeff (by decide : 3 ≤ 12) ⟨6, rfl⟩ m
  have hm0 : m ≠ 0 := by omega
  change (qExpansion 1 E12).coeff m = _ at h
  rw [h, if_neg hm0, bernoulli_twelve]
  norm_num

private lemma E4_qExpansion_coeff (m : ℕ) :
    (qExpansion 1 E₄).coeff m =
      ((if m = 0 then (1 : ℤ) else 240 * (ArithmeticFunction.sigma 3 m : ℤ)) : ℂ) := by
  have h := EisensteinSeries.E_qExpansion_coeff (by decide : 3 ≤ 4) ⟨2, rfl⟩ m
  change (qExpansion 1 E₄).coeff m = _ at h
  rw [h, bernoulli_four]
  split_ifs
  · norm_num
  · norm_num

private lemma E4_cube_coeff_int (m : ℕ) :
    ∃ z : ℤ, ((qExpansion 1 E₄) ^ 3).coeff m = (z : ℂ) := by
  let E4Z : PowerSeries ℤ :=
    PowerSeries.mk fun k => if k = 0 then (1 : ℤ) else 240 * (ArithmeticFunction.sigma 3 k : ℤ)
  have hmap : qExpansion 1 E₄ = PowerSeries.map (Int.castRingHom ℂ) E4Z := by
    ext k
    rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, E4_qExpansion_coeff]
    split_ifs <;> simp
  refine ⟨(E4Z ^ 3).coeff m, ?_⟩
  rw [hmap, ← map_pow, PowerSeries.coeff_map]
  rfl

private lemma E12SubE4Cube_isCuspForm : IsCuspForm E12SubE4Cube := by
  rw [isCuspForm_iff_coeffZero_eq_zero, E12SubE4Cube_qExpansion, map_sub,
    show (qExpansion 1 E₄) ^ 3 = qExpansion 1 E₄ * qExpansion 1 E₄ * qExpansion 1 E₄ by ring]
  simp [PowerSeries.coeff_mul, -PowerSeries.coeff_zero_eq_constantCoeff,
    E_qExpansion_coeff_zero (by decide : 3 ≤ 12) ⟨6, rfl⟩,
    E_qExpansion_coeff_zero (by decide : 3 ≤ 4) ⟨2, rfl⟩, E12]

private lemma E12SubE4Cube_qExpansion_coeff_one :
    (qExpansion 1 E12SubE4Cube).coeff 1 = -432000 / 691 := by
  rw [E12SubE4Cube_qExpansion, map_sub, E12_qExpansion_coeff 1 le_rfl,
    show (qExpansion 1 E₄) ^ 3 = qExpansion 1 E₄ * qExpansion 1 E₄ * qExpansion 1 E₄ by ring]
  norm_num [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, E₄_qExpansion_coeff_one,
    E_qExpansion_coeff_zero (by decide : 3 ≤ 4) ⟨2, rfl⟩]

private lemma E12_sub_E4Cube_eq_smul_discriminant (m : ℕ) (hm : 1 ≤ m) :
    (65520 / 691 : ℂ) * (ArithmeticFunction.sigma 11 m : ℂ) - ((qExpansion 1 E₄) ^ 3).coeff m =
      (-432000 / 691 : ℂ) * (qExpansion 1 Delta).coeff m := by
  obtain ⟨g, hg⟩ := E12SubE4Cube_isCuspForm
  obtain ⟨c, hc⟩ := CuspForm.exists_smul_discriminant_of_weight_eq_twelve g
  have hgE : (g : ℍ → ℂ) = E12SubE4Cube := congrArg DFunLike.coe hg
  have hcΔ : (c • CuspForm.discriminant : ℍ → ℂ) = g := congrArg DFunLike.coe hc
  have hq : qExpansion 1 E12SubE4Cube = c • qExpansion 1 Delta := by
    have hsmul := ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL c
      CuspForm.discriminant
    rw [hcΔ, hgE] at hsmul
    exact hsmul
  have hc_eq : c = -432000 / 691 := by
    have h1 := congrArg (fun f => f.coeff 1) hq
    rw [E12SubE4Cube_qExpansion_coeff_one, PowerSeries.coeff_smul, smul_eq_mul,
      discriminant_qExpansion_coeff_one, mul_one] at h1
    exact h1.symm
  have hm_eq := congrArg (fun f => f.coeff m) hq
  rw [E12SubE4Cube_qExpansion, map_sub, E12_qExpansion_coeff m hm,
    PowerSeries.coeff_smul, smul_eq_mul, hc_eq] at hm_eq
  exact hm_eq

-- ### Part 2: Identification of `(qExpansion 1 Δ).coeff m` with `tau m`

private lemma norm_finset_prod_one_add_sub_one_le (s : Finset ℕ) (a : ℕ → ℂ) :
    ‖(∏ j ∈ s, (1 + a j)) - 1‖ ≤ (∏ j ∈ s, (1 + ‖a j‖)) - 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    set P : ℂ := ∏ j ∈ s, (1 + a j)
    set Q : ℝ := ∏ j ∈ s, (1 + ‖a j‖)
    have hrewrite : (1 + a i) * P - 1 = (P - 1) + a i * (P - 1) + a i := by ring
    rw [hrewrite]
    have htri : ‖(P - 1) + a i * (P - 1) + a i‖ ≤
        ‖P - 1‖ + ‖a i‖ * ‖P - 1‖ + ‖a i‖ := by
      calc ‖(P - 1) + a i * (P - 1) + a i‖
          ≤ ‖(P - 1) + a i * (P - 1)‖ + ‖a i‖ := norm_add_le _ _
        _ ≤ ‖P - 1‖ + ‖a i * (P - 1)‖ + ‖a i‖ := by gcongr; exact norm_add_le _ _
        _ = ‖P - 1‖ + ‖a i‖ * ‖P - 1‖ + ‖a i‖ := by rw [norm_mul]
    have hnn : 0 ≤ ‖a i‖ := norm_nonneg _
    nlinarith

private lemma norm_one_sub_pow_twentyfour_sub_one {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖(1 - z) ^ 24 - 1‖ ≤ (201326592 : ℝ) * ‖z‖ := by
  have hfac : (1 - z) ^ 24 - 1 = (-z) * ∑ r ∈ Finset.range 24, (1 - z) ^ r := by
    have h := geom_sum_mul (1 - z) 24
    have h1 : (1 - z) - 1 = -z := by ring
    rw [h1] at h
    linear_combination -h
  rw [hfac, norm_mul, norm_neg]
  have h1z : ‖1 - z‖ ≤ 2 := by
    calc ‖1 - z‖ ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_sub_le 1 z
      _ = 1 + ‖z‖ := by simp
      _ ≤ 2 := by linarith
  have hsum : ‖∑ r ∈ Finset.range 24, (1 - z) ^ r‖ ≤ (201326592 : ℝ) := by
    calc ‖∑ r ∈ Finset.range 24, (1 - z) ^ r‖
        ≤ ∑ r ∈ Finset.range 24, ‖(1 - z) ^ r‖ := norm_sum_le _ _
      _ ≤ ∑ _r ∈ Finset.range 24, (2 : ℝ) ^ 23 := by
          apply Finset.sum_le_sum
          intro r hr
          rw [norm_pow]
          have hr' : r ≤ 23 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          calc ‖1 - z‖ ^ r ≤ (2 : ℝ) ^ r := pow_le_pow_left₀ (norm_nonneg _) h1z r
            _ ≤ (2 : ℝ) ^ 23 := pow_le_pow_right₀ (by norm_num) hr'
      _ = 201326592 := by norm_num
  nlinarith [norm_nonneg z]

private lemma multipliable_tail_one_sub_pow (m : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    Multipliable (fun j : ℕ => (1 - q ^ (m + 1 + j)) ^ 24) := by
  have h1 : Multipliable (fun j : ℕ => 1 - q ^ (m + 1 + j)) := by
    have hsum : Summable (fun j : ℕ => ‖-q ^ (m + 1 + j)‖) := by
      have hs := (summable_nat_add_iff (m + 1)).mpr
        (summable_geometric_of_lt_one (norm_nonneg q) hq)
      refine hs.congr fun j => ?_
      rw [norm_neg, norm_pow, Nat.add_comm]
    simpa [sub_eq_add_neg] using
      multipliable_one_add_of_summable (f := fun j : ℕ => -q ^ (m + 1 + j)) hsum
  exact h1.pow 24

private lemma tprod_split_at (m : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    (∏' i : ℕ, (1 - q ^ (i + 1)) ^ 24) =
      (∏ k ∈ Finset.Icc 1 m, (1 - q ^ k) ^ 24) *
        (∏' j : ℕ, (1 - q ^ (m + 1 + j)) ^ 24) := by
  have hall : Multipliable (fun i : ℕ => (1 - q ^ (i + 1)) ^ 24) :=
    (ModularForm.multipliable_one_sub_pow hq).pow 24
  have htail : Multipliable (fun j : ℕ => (1 - q ^ (m + 1 + j)) ^ 24) :=
    multipliable_tail_one_sub_pow m hq
  have ht1 : Tendsto (fun n : ℕ => ∏ i ∈ Finset.range (n + m), (1 - q ^ (i + 1)) ^ 24)
      atTop (𝓝 (∏' i : ℕ, (1 - q ^ (i + 1)) ^ 24)) :=
    hall.hasProd.tendsto_prod_nat.comp (tendsto_add_atTop_nat m)
  have ht2 : Tendsto
      (fun n : ℕ => (∏ i ∈ Finset.range m, (1 - q ^ (i + 1)) ^ 24) *
        (∏ j ∈ Finset.range n, (1 - q ^ (m + 1 + j)) ^ 24))
      atTop (𝓝 ((∏ i ∈ Finset.range m, (1 - q ^ (i + 1)) ^ 24) *
        (∏' j : ℕ, (1 - q ^ (m + 1 + j)) ^ 24))) :=
    tendsto_const_nhds.mul htail.hasProd.tendsto_prod_nat
  have hfn : ∀ n : ℕ,
      (∏ i ∈ Finset.range (n + m), (1 - q ^ (i + 1)) ^ 24) =
      (∏ i ∈ Finset.range m, (1 - q ^ (i + 1)) ^ 24) *
        (∏ j ∈ Finset.range n, (1 - q ^ (m + 1 + j)) ^ 24) := by
    intro n
    rw [Nat.add_comm n m, Finset.prod_range_add]
    apply congrArg ((∏ i ∈ Finset.range m, (1 - q ^ (i + 1)) ^ 24) * ·)
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [show m + j + 1 = m + 1 + j by omega]
  have hsplit : (∏' i : ℕ, (1 - q ^ (i + 1)) ^ 24) =
      (∏ i ∈ Finset.range m, (1 - q ^ (i + 1)) ^ 24) *
        (∏' j : ℕ, (1 - q ^ (m + 1 + j)) ^ 24) :=
    tendsto_nhds_unique ht1 (ht2.congr fun n => (hfn n).symm)
  rw [hsplit]
  apply congrArg (· * ∏' j : ℕ, (1 - q ^ (m + 1 + j)) ^ 24)
  symm
  refine Finset.prod_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    simp only [Finset.mem_range]
    omega
  · intro k₁ hk₁ k₂ hk₂ heq
    simp only [Finset.mem_Icc] at hk₁ hk₂
    omega
  · intro i hi
    simp only [Finset.mem_range] at hi
    exact ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    rw [Nat.sub_add_cancel hk.1]

private lemma norm_tail_tprod_sub_one_le (m : ℕ) {q : ℂ} (hq : ‖q‖ ≤ (1 : ℝ) / 2) :
    ‖(∏' j : ℕ, (1 - q ^ (m + 1 + j)) ^ 24) - 1‖ ≤
      Real.exp (402653184 * ‖q‖ ^ (m + 1)) - 1 := by
  have hq1 : ‖q‖ < 1 := by linarith
  have hmult : Multipliable (fun j : ℕ => (1 - q ^ (m + 1 + j)) ^ 24) :=
    multipliable_tail_one_sub_pow m hq1
  have htend : Tendsto (fun n : ℕ => ‖(∏ j ∈ Finset.range n, (1 - q ^ (m + 1 + j)) ^ 24) - 1‖)
      atTop (𝓝 ‖(∏' j : ℕ, (1 - q ^ (m + 1 + j)) ^ 24) - 1‖) :=
    (hmult.hasProd.tendsto_prod_nat.sub tendsto_const_nhds).norm
  apply le_of_tendsto htend
  refine Eventually.of_forall fun n => ?_
  set s : Finset ℕ := Finset.range n
  set a : ℕ → ℂ := fun j => (1 - q ^ (m + 1 + j)) ^ 24 - 1
  have hrew : (∏ j ∈ s, (1 - q ^ (m + 1 + j)) ^ 24) = ∏ j ∈ s, (1 + a j) := by
    refine Finset.prod_congr rfl fun j _ => ?_
    simp [a]
  rw [hrew]
  calc ‖(∏ j ∈ s, (1 + a j)) - 1‖
      ≤ (∏ j ∈ s, (1 + ‖a j‖)) - 1 := norm_finset_prod_one_add_sub_one_le s a
    _ ≤ (∏ j ∈ s, Real.exp ‖a j‖) - 1 := by
        gcongr with j _
        linarith [Real.add_one_le_exp ‖a j‖]
    _ = Real.exp (∑ j ∈ s, ‖a j‖) - 1 := by rw [Real.exp_sum]
    _ ≤ Real.exp (402653184 * ‖q‖ ^ (m + 1)) - 1 := by
        gcongr
        have ha_le : ∀ j, ‖a j‖ ≤ (201326592 : ℝ) * ‖q‖ ^ (m + 1) * ((1 : ℝ) / 2) ^ j := by
          intro j
          have hpow1 : ‖q ^ (m + 1 + j)‖ ≤ 1 := by
            rw [norm_pow]
            exact pow_le_one₀ (norm_nonneg q) (by linarith)
          have h1 : ‖a j‖ ≤ (201326592 : ℝ) * ‖q ^ (m + 1 + j)‖ :=
            norm_one_sub_pow_twentyfour_sub_one hpow1
          rw [norm_pow, pow_add] at h1
          have hj : ‖q‖ ^ j ≤ ((1 : ℝ) / 2) ^ j := pow_le_pow_left₀ (norm_nonneg q) hq j
          have hnn : 0 ≤ (201326592 : ℝ) * ‖q‖ ^ (m + 1) := by positivity
          calc ‖a j‖ ≤ (201326592 : ℝ) * (‖q‖ ^ (m + 1) * ‖q‖ ^ j) := h1
            _ = ((201326592 : ℝ) * ‖q‖ ^ (m + 1)) * ‖q‖ ^ j := by ring
            _ ≤ ((201326592 : ℝ) * ‖q‖ ^ (m + 1)) * ((1 : ℝ) / 2) ^ j :=
                mul_le_mul_of_nonneg_left hj hnn
        have hgeom : ∑ j ∈ s, ((1 : ℝ) / 2) ^ j ≤ 2 := by
          have hge := geom_sum_eq (by norm_num : (1 : ℝ) / 2 ≠ 1) n
          have hpos : (0 : ℝ) ≤ ((1 : ℝ) / 2) ^ n := by positivity
          have heq : ∑ j ∈ s, ((1 : ℝ) / 2) ^ j = 2 - 2 * ((1 : ℝ) / 2) ^ n := by
            change ∑ j ∈ Finset.range n, ((1 : ℝ) / 2) ^ j = _
            rw [hge]
            ring
          linarith
        calc ∑ j ∈ s, ‖a j‖
            ≤ ∑ j ∈ s, ((201326592 : ℝ) * ‖q‖ ^ (m + 1) * ((1 : ℝ) / 2) ^ j) :=
              Finset.sum_le_sum fun j _ => ha_le j
          _ = (201326592 : ℝ) * ‖q‖ ^ (m + 1) * ∑ j ∈ s, ((1 : ℝ) / 2) ^ j := by
              rw [← Finset.mul_sum]
          _ ≤ (201326592 : ℝ) * ‖q‖ ^ (m + 1) * 2 := by gcongr
          _ = 402653184 * ‖q‖ ^ (m + 1) := by ring

private lemma coeff_eq_zero_of_tendsto_div_pow
    {c : ℕ → ℂ} {h : ℂ → ℂ} {m : ℕ}
    (hsum : ∀ q : ℂ, ‖q‖ < 1 → HasSum (fun n => c n * q ^ n) (h q))
    (htend : Tendsto (fun q : ℂ => h q / q ^ m) (𝓝[≠] 0) (𝓝 0)) :
    ∀ k ≤ m, c k = 0 := by
  have h34 : Summable (fun n : ℕ => c n * ((3 : ℂ) / 4) ^ n) :=
    (hsum ((3 : ℂ) / 4) (by norm_num)).summable
  have hbdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, ‖c n‖ * ((3 : ℝ) / 4) ^ n ≤ B := by
    have ht0 : Tendsto (fun n : ℕ => ‖c n * ((3 : ℂ) / 4) ^ n‖) atTop (𝓝 0) := by
      simpa using h34.tendsto_atTop_zero.norm
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp ht0) 1 one_pos
    let M' : ℝ := 1 + ∑ j ∈ Finset.range N, ‖c j‖ * ((3 : ℝ) / 4) ^ j
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range N, ‖c j‖ * ((3 : ℝ) / 4) ^ j :=
      Finset.sum_nonneg fun j _ => by positivity
    refine ⟨M', by linarith, fun n => ?_⟩
    by_cases hn : n < N
    · have hle : ‖c n‖ * ((3 : ℝ) / 4) ^ n ≤ ∑ j ∈ Finset.range N, ‖c j‖ * ((3 : ℝ) / 4) ^ j :=
        Finset.single_le_sum (f := fun j => ‖c j‖ * ((3 : ℝ) / 4) ^ j)
          (fun j _ => by positivity) (Finset.mem_range.mpr hn)
      linarith
    · have h1 := hN n (by omega)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), norm_mul, norm_pow] at h1
      have h34n : ‖((3 : ℂ) / 4)‖ = (3 : ℝ) / 4 := by norm_num
      rw [h34n] at h1
      linarith
  obtain ⟨B, hB0, hB⟩ := hbdd
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hkm
    have ht_k : Tendsto (fun q : ℂ => h q / q ^ k) (𝓝[≠] 0) (𝓝 0) := by
      have hpow : Tendsto (fun q : ℂ => (q : ℂ) ^ (m - k)) (𝓝[≠] 0) (𝓝 ((0 : ℂ) ^ (m - k))) :=
        (continuous_pow (m - k)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hmul := htend.mul hpow
      rw [zero_mul] at hmul
      refine hmul.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with q hq
      have hq0 : q ≠ 0 := hq
      have hqm : q ^ m = q ^ k * q ^ (m - k) := by rw [← pow_add, Nat.add_sub_of_le hkm]
      rw [hqm]
      field_simp [hq0]
    have ht_ck : Tendsto (fun q : ℂ => h q / q ^ k) (𝓝[≠] 0) (𝓝 (c k)) := by
      have htail_bound : ∀ q : ℂ, q ≠ 0 → ‖q‖ ≤ (1 : ℝ) / 2 →
          ‖h q / q ^ k - c k‖ ≤ 3 * B * ((4 : ℝ) / 3) ^ (k + 1) * ‖q‖ := by
        intro q hq0 hq12
        have hq1 : ‖q‖ < 1 := by linarith
        have hs := hsum q hq1
        have hshift := (hasSum_nat_add_iff' (k + 1)).mpr hs
        have hprefix : ∑ j ∈ Finset.range (k + 1), c j * q ^ j = c k * q ^ k := by
          rw [Finset.sum_range_succ]
          have hzero : ∑ j ∈ Finset.range k, c j * q ^ j = 0 := by
            apply Finset.sum_eq_zero
            intro j hj
            have hjk : j < k := Finset.mem_range.mp hj
            rw [ih j hjk (by omega), zero_mul]
          rw [hzero, zero_add]
        rw [hprefix] at hshift
        have hdiv : HasSum (fun n : ℕ => c (n + (k + 1)) * q ^ (n + 1)) (h q / q ^ k - c k) := by
          have h1 := hshift.div_const (q ^ k)
          have heq1 : (h q - c k * q ^ k) / q ^ k = h q / q ^ k - c k := by
            field_simp [hq0]
          rw [heq1] at h1
          refine h1.congr_fun fun n => ?_
          have hpow : q ^ (n + (k + 1)) = q ^ (n + 1) * q ^ k := by
            rw [← pow_add]; congr 1; omega
          rw [hpow]
          field_simp [hq0]
        have hmaj : ∀ n : ℕ, ‖c (n + (k + 1)) * q ^ (n + 1)‖ ≤
            (B * ((4 : ℝ) / 3) ^ (k + 1) * ‖q‖) * ((2 : ℝ) / 3) ^ n := by
          intro n
          rw [norm_mul, norm_pow, pow_succ']
          have hc := hB (n + (k + 1))
          have h1 : ‖c (n + (k + 1))‖ ≤ B * ((4 : ℝ) / 3) ^ (n + (k + 1)) := by
            have hpos : (0 : ℝ) < ((3 : ℝ) / 4) ^ (n + (k + 1)) := by positivity
            rw [show ((4 : ℝ) / 3) ^ (n + (k + 1)) = (((3 : ℝ) / 4) ^ (n + (k + 1)))⁻¹ by
              rw [← inv_pow]; norm_num]
            exact (le_mul_inv_iff₀ hpos).mpr hc
          have hqn : ‖q‖ ^ n ≤ ((1 : ℝ) / 2) ^ n := pow_le_pow_left₀ (norm_nonneg q) hq12 n
          calc ‖c (n + (k + 1))‖ * (‖q‖ * ‖q‖ ^ n)
              ≤ (B * ((4 : ℝ) / 3) ^ (n + (k + 1))) * (‖q‖ * ((1 : ℝ) / 2) ^ n) := by gcongr
            _ = (B * ((4 : ℝ) / 3) ^ (k + 1) * ‖q‖) * (((4 : ℝ) / 3) * ((1 : ℝ) / 2)) ^ n := by
                rw [pow_add, mul_pow]; ring
            _ = (B * ((4 : ℝ) / 3) ^ (k + 1) * ‖q‖) * ((2 : ℝ) / 3) ^ n := by norm_num
        have hgeom : HasSum (fun n : ℕ => ((2 : ℝ) / 3) ^ n) 3 := by
          simpa [show (1 - (2 : ℝ) / 3)⁻¹ = 3 by norm_num] using
            hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num : (2 : ℝ) / 3 < 1)
        have hmaj_sum : HasSum (fun n : ℕ => (B * ((4 : ℝ) / 3) ^ (k + 1) * ‖q‖) * ((2 : ℝ) / 3) ^ n)
            ((B * ((4 : ℝ) / 3) ^ (k + 1) * ‖q‖) * 3) := hgeom.mul_left _
        have hnorm_sum : Summable (fun n : ℕ => ‖c (n + (k + 1)) * q ^ (n + 1)‖) :=
          Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hmaj hmaj_sum.summable
        calc ‖h q / q ^ k - c k‖
            = ‖∑' n, c (n + (k + 1)) * q ^ (n + 1)‖ := by rw [hdiv.tsum_eq]
          _ ≤ ∑' n, ‖c (n + (k + 1)) * q ^ (n + 1)‖ := norm_tsum_le_tsum_norm hnorm_sum
          _ ≤ ∑' n, (B * ((4 : ℝ) / 3) ^ (k + 1) * ‖q‖) * ((2 : ℝ) / 3) ^ n :=
              hnorm_sum.tsum_le_tsum hmaj hmaj_sum.summable
          _ = 3 * B * ((4 : ℝ) / 3) ^ (k + 1) * ‖q‖ := by rw [hmaj_sum.tsum_eq]; ring
      rw [Metric.tendsto_nhds]
      intro ε hε
      set K : ℝ := 3 * B * ((4 : ℝ) / 3) ^ (k + 1) + 1
      have hK : 0 < K := by positivity
      have hball : Metric.ball (0 : ℂ) (min ((1 : ℝ) / 2) (ε / K)) ∈ 𝓝 (0 : ℂ) :=
        Metric.ball_mem_nhds 0 (lt_min (by norm_num) (div_pos hε hK))
      filter_upwards [nhdsWithin_le_nhds hball, self_mem_nhdsWithin] with q hq hq0
      rw [Metric.mem_ball, dist_zero_right] at hq
      have hq12 : ‖q‖ ≤ 1 / 2 := (lt_of_lt_of_le hq (min_le_left _ _)).le
      have hqε : ‖q‖ < ε / K := lt_of_lt_of_le hq (min_le_right _ _)
      rw [dist_eq_norm]
      calc ‖h q / q ^ k - c k‖
          ≤ 3 * B * ((4 : ℝ) / 3) ^ (k + 1) * ‖q‖ := htail_bound q hq0 hq12
        _ ≤ K * ‖q‖ := by nlinarith [norm_nonneg q]
        _ < K * (ε / K) := mul_lt_mul_of_pos_left hqε hK
        _ = ε := mul_div_cancel₀ ε hK.ne'
    exact tendsto_nhds_unique ht_ck ht_k

private lemma discriminant_qExpansion_coeff_eq_tau (m : ℕ) (hm : 1 ≤ m) :
    (qExpansion 1 Delta).coeff m = (tau m : ℂ) := by
  let Pint : ℤ[X] := Polynomial.X * ∏ k ∈ Finset.Icc 1 m, (1 - Polynomial.X ^ k : ℤ[X]) ^ 24
  let P : ℂ[X] := Pint.map (Int.castRingHom ℂ)
  have hP_coeff_m : P.coeff m = (tau m : ℂ) := by
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    rw [Polynomial.coeff_map]
    simp only [Pint, Polynomial.coeff_X_mul, tau]
    rfl
  have hP_eval (q : ℂ) : P.eval q = q * ∏ k ∈ Finset.Icc 1 m, (1 - q ^ k) ^ 24 := by
    simp [P, Pint, Polynomial.eval_map, Polynomial.eval₂_finsetProd,
      Polynomial.eval₂_pow, Polynomial.eval₂_sub, Polynomial.eval₂_one]
  have hP_hasSum (q : ℂ) : HasSum (fun n : ℕ => P.coeff n * q ^ n) (P.eval q) := by
    rw [Polynomial.eval_eq_sum_range]
    exact hasSum_sum_of_ne_finset_zero fun n hn => by
      have hgt : P.natDegree < n := by
        have := Finset.mem_range.not.mp hn
        omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, zero_mul]
  have hΔ_hasSum (q : ℂ) (hq : ‖q‖ < 1) :
      HasSum (fun n : ℕ => (qExpansion 1 Delta).coeff n * q ^ n) (cuspFunction 1 Delta q) := by
    have h := UpperHalfPlane.hasSum_qExpansion_of_norm_lt
      (f := (CuspForm.discriminant : ℍ → ℂ)) one_pos
      (SlashInvariantFormClass.periodic_comp_ofComplex CuspForm.discriminant one_mem_strictPeriods_SL)
      (ModularFormClass.holo CuspForm.discriminant)
      (ModularFormClass.bdd_at_infty CuspForm.discriminant) hq
    simpa [CuspForm.coe_discriminant, smul_eq_mul] using h
  have hdiff_hasSum (q : ℂ) (hq : ‖q‖ < 1) :
      HasSum (fun n : ℕ => ((qExpansion 1 Delta).coeff n - P.coeff n) * q ^ n)
        (cuspFunction 1 Delta q - P.eval q) := by
    have hsub := (hΔ_hasSum q hq).sub (hP_hasSum q)
    refine hsub.congr_fun fun n => by ring
  have hdiff_tendsto :
      Tendsto (fun q : ℂ => (cuspFunction 1 Delta q - P.eval q) / q ^ m) (𝓝[≠] 0) (𝓝 0) := by
    set C : ℝ := 402653184
    have hCpos : 0 < C := by positivity
    have hP_cont : Continuous (fun q : ℂ => P.eval q) := P.continuous
    have hP_tend : Tendsto (fun q : ℂ => ‖P.eval q‖) (𝓝[≠] 0) (𝓝 ‖P.eval 0‖) :=
      (hP_cont.continuousAt.norm).tendsto.mono_left nhdsWithin_le_nhds
    have hexp_deriv : Tendsto (fun u : ℝ => (Real.exp u - 1) / u) (𝓝[≠] 0) (𝓝 1) := by
      have hd := (Real.hasDerivAt_exp 0).tendsto_slope_zero
      simpa [Real.exp_zero, smul_eq_mul, inv_mul_eq_div] using hd
    have harg : Tendsto (fun q : ℂ => C * ‖q‖ ^ (m + 1)) (𝓝[≠] 0) (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have h0 : Tendsto (fun q : ℂ => C * ‖q‖ ^ (m + 1)) (𝓝 0) (𝓝 (C * ‖(0 : ℂ)‖ ^ (m + 1))) :=
          tendsto_const_nhds.mul ((continuous_norm.pow (m + 1)).continuousAt.tendsto)
        simpa [zero_pow (Nat.succ_ne_zero m)] using h0.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with q hq
        have hqn : 0 < ‖q‖ := norm_pos_iff.mpr hq
        exact (mul_pos hCpos (pow_pos hqn (m + 1))).ne'
    have hquot1 : Tendsto (fun q : ℂ => (Real.exp (C * ‖q‖ ^ (m + 1)) - 1) / (C * ‖q‖ ^ (m + 1)))
        (𝓝[≠] 0) (𝓝 1) := hexp_deriv.comp harg
    have hlin : Tendsto (fun q : ℂ => C * ‖q‖) (𝓝[≠] 0) (𝓝 0) := by
      have h0 : Tendsto (fun q : ℂ => C * ‖q‖) (𝓝 0) (𝓝 (C * ‖(0 : ℂ)‖)) :=
        tendsto_const_nhds.mul continuous_norm.continuousAt.tendsto
      simpa using h0.mono_left nhdsWithin_le_nhds
    have hbound_tend : Tendsto
        (fun q : ℂ => ‖P.eval q‖ *
          (((Real.exp (C * ‖q‖ ^ (m + 1)) - 1) / (C * ‖q‖ ^ (m + 1))) * (C * ‖q‖)))
        (𝓝[≠] 0) (𝓝 0) := by
      simpa using hP_tend.mul (hquot1.mul hlin)
    refine squeeze_zero_norm' ?_ hbound_tend
    have hball : Metric.ball (0 : ℂ) ((1 : ℝ) / 2) ∈ 𝓝 (0 : ℂ) :=
      Metric.ball_mem_nhds 0 (by norm_num)
    filter_upwards [nhdsWithin_le_nhds hball, self_mem_nhdsWithin] with q hq hq0
    rw [Metric.mem_ball, dist_zero_right] at hq
    have hq12 : ‖q‖ ≤ 1 / 2 := hq.le
    have hq1 : ‖q‖ < 1 := by linarith
    have hball1 : q ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right]; exact hq1
    have hcf : cuspFunction 1 Delta q = q * ∏' i : ℕ, (1 - q ^ (i + 1)) ^ 24 :=
      discriminant_cuspFunction_eqOn hball1
    rw [hcf, tprod_split_at m hq1, ← mul_assoc, ← hP_eval q]
    have hsub_eq : P.eval q * (∏' j : ℕ, (1 - q ^ (m + 1 + j)) ^ 24) - P.eval q =
        P.eval q * ((∏' j : ℕ, (1 - q ^ (m + 1 + j)) ^ 24) - 1) := by ring
    rw [hsub_eq, norm_div, norm_mul, norm_pow]
    have htail := norm_tail_tprod_sub_one_le m hq12
    have hqn : 0 < ‖q‖ := norm_pos_iff.mpr hq0
    have hCqn : C * ‖q‖ ^ (m + 1) ≠ 0 := (mul_pos hCpos (pow_pos hqn (m + 1))).ne'
    have hsimp : ((Real.exp (C * ‖q‖ ^ (m + 1)) - 1) / (C * ‖q‖ ^ (m + 1))) * (C * ‖q‖) =
        (Real.exp (C * ‖q‖ ^ (m + 1)) - 1) / ‖q‖ ^ m := by
      rw [pow_succ]
      field_simp [hCpos.ne', hqn.ne']
    rw [hsimp, mul_div_assoc]
    have hdiv_le : ‖(∏' j : ℕ, (1 - q ^ (m + 1 + j)) ^ 24) - 1‖ / ‖q‖ ^ m ≤
        (Real.exp (C * ‖q‖ ^ (m + 1)) - 1) / ‖q‖ ^ m :=
      div_le_div_of_nonneg_right htail (by positivity)
    exact mul_le_mul_of_nonneg_left hdiv_le (norm_nonneg _)
  have hzero := coeff_eq_zero_of_tendsto_div_pow hdiff_hasSum hdiff_tendsto m le_rfl
  rw [sub_eq_zero.mp hzero, hP_coeff_m]

-- ### Part 3: Ramanujan's congruence modulo 691

theorem ramanujan_congruence_691 (p : ℕ) (hp : p.Prime) :
    (691 : ℤ) ∣ tau p - (1 + (p : ℤ) ^ 11) := by
  have hp1 : 1 ≤ p := hp.one_le
  have hrel := E12_sub_E4Cube_eq_smul_discriminant p hp1
  obtain ⟨z, hz⟩ := E4_cube_coeff_int p
  rw [hz, discriminant_qExpansion_coeff_eq_tau p hp1] at hrel
  have hsig : ArithmeticFunction.sigma 11 p = 1 + p ^ 11 := by
    rw [ArithmeticFunction.sigma_apply, Nat.Prime.divisors hp,
      Finset.sum_pair hp.ne_one.symm, one_pow]
  rw [hsig] at hrel
  have hclear : (65520 : ℂ) * (1 + (p : ℂ) ^ 11) - 691 * (z : ℂ) =
      (-432000 : ℂ) * (tau p : ℂ) := by
    have h691 : (691 : ℂ) ≠ 0 := by norm_num
    have hmul := congrArg (fun x => (691 : ℂ) * x) hrel
    push_cast at hmul
    field_simp [h691] at hmul
    linear_combination hmul
  have hint_c : (((65520 : ℤ) * (1 + (p : ℤ) ^ 11) - 691 * z : ℤ) : ℂ) =
      (((-432000 : ℤ) * tau p : ℤ) : ℂ) := by
    push_cast
    exact hclear
  have hint : (65520 : ℤ) * (1 + (p : ℤ) ^ 11) - 691 * z = -432000 * tau p :=
    Int.cast_injective hint_c
  have h691_mul : (691 : ℤ) ∣ 65520 * (tau p - (1 + (p : ℤ) ^ 11)) := by
    refine ⟨720 * tau p - z, ?_⟩
    linarith
  have hcop : IsCoprime (691 : ℤ) 65520 := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    decide
  exact hcop.dvd_of_dvd_mul_left h691_mul

end OMA.P_oeis_a234937_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a234937_R1_H2_R1.H1 :=
  OMA.P_oeis_a234937_R1_H2_R1_H1.ramanujan_congruence_691
