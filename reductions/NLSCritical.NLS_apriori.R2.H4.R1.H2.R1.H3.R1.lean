import OMAReductions.R_NLSCritical_NLS_apriori_R2_H4_R1_H2_R1
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2ba958218c85945e8a19307aa663f5479b57b7b2/reductions/NLSCritical.NLS_apriori.R1.H2.R1.H2.R1.H3.R1.H3.R1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2ba958218c85945e8a19307aa663f5479b57b7b2/reductions/NLSCritical.NLS_apriori.R1.H2.R1.H2.R1.H3.R1.H3.R1.H1.R1.lean

/-! 将上下界的矛盾与 @ssydyc2 的局部估计合并，显式接收两个公共引理。 -/
namespace OMA.R_NLSCritical_NLS_apriori_R2_H4_R1_H2_R1_H3_R1

open MeasureTheory Set FourierTransform NLSCritical

def H1 : Prop :=
  let R3 := EuclideanSpace ℝ (Fin 3)
  let Phi : ℝ → (R3 → ℂ) → R3 → ℂ := fun M g => FourierTransform.fourierInv (fun ξ =>
    ((1 - Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) : ℝ) : ℂ) * FourierTransform.fourier g ξ)
  ∀ E : ℝ, 0 < E → ∀ R : ℝ → ℝ, (∀ η > (0 : ℝ), 1 ≤ R η) →
    ∃ η₁ > (0 : ℝ), ∃ c_0 > (0 : ℝ), ∃ c_lb > (0 : ℝ),
      ∀ c_f : ℝ, 0 < c_f → c_f ≤ c_0 →
      ∀ l > (0 : ℝ), ∀ s : NLSCritical.LocalSchwartzSolution l,
        ∀ a b : ℝ, -l ≤ a → a < b → b ≤ l →
        ∀ N : ℝ → ℝ, ContinuousOn N (Set.Icc a b) → ∀ N₀ > (0 : ℝ), (∀ t ∈ Set.Icc a b, N₀ ≤ N t) →
          (4 / 5) * E ≤ NLSCritical.energy (s.u 0) → NLSCritical.energy (s.u 0) ≤ (6 / 5) * E →
          (∀ η ≥ η₁, ∀ t ∈ Set.Icc a b, ∃ x : R3,
            (∫ y in {y | R η / N t ≤ ‖y - x‖},
              ((1 / 2) * (∑ j : Fin 3, ‖fderiv ℝ (s.u t) y (EuclideanSpace.single j 1)‖ ^ 2) +
                (1 / 6) * ‖s.u t y‖ ^ 6) ≤ η) ∧
            (∫ ξ in {ξ | ‖ξ‖ ≤ N t / R η ∨ R η * N t ≤ ‖ξ‖},
              ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (s.u t) ξ‖ ^ 2 ≤ η)) →
          c_lb * (∫ t in Set.Icc a b, (N t)⁻¹) ≤ ∫ t in Set.Icc a b, ∫ x : R3, ‖Phi (c_f * N₀) (s.u t) x‖ ^ 4

def H2 : Prop :=
  let R3 := EuclideanSpace ℝ (Fin 3)
  let e : Fin 3 → R3 := fun j => EuclideanSpace.single j 1
  let φ : R3 → ℝ := fun ξ => Real.smoothTransition ((4 - ‖ξ‖ ^ 2) / 3)
  let Pdy : ℤ → (R3 → ℂ) → R3 → ℂ := fun k g => fourierInv (fun ξ =>
    ((φ (((2 : ℝ) ^ k)⁻¹ • ξ) - φ (((2 : ℝ) ^ (k - 1))⁻¹ • ξ) : ℝ) : ℂ) * fourier g ξ)
  let Pgt : ℤ → (R3 → ℂ) → R3 → ℂ := fun n g => fourierInv (fun ξ =>
    ((1 - φ (((2 : ℝ) ^ n)⁻¹ • ξ) : ℝ) : ℂ) * fourier g ξ)
  ∀ E > (0 : ℝ), ∀ C_L > (0 : ℝ), ∃ C_DD > (0 : ℝ),
    ∀ l > (0 : ℝ), ∀ s : LocalSchwartzSolution l, ∀ a b : ℝ, -l ≤ a → a < b → b ≤ l →
    ∀ K ≥ (0 : ℝ), energy (s.u 0) ≤ (6 / 5) * E →
    (∀ t ∈ Icc (-l) l, energy (s.u t) = energy (s.u 0)) →
    ∀ n : ℤ,
      (∀ S : Finset ℤ, (∀ k ∈ S, k ≤ n) →
        ∑ k ∈ S, ∑ j : Fin 3, ∫ t in Icc a b,
          (∫ y : R3, ‖fderiv ℝ (Pdy k (s.u t)) y (e j)‖ ^ 6) ^ (1 / 3 : ℝ) ≤
          C_L * (1 + ((2 : ℝ) ^ n) ^ 3 * K)) →
      (∀ S : Finset ℤ, ∀ hS : S.Nonempty, (∀ k ∈ S, n + 1 ≤ k) →
        ((2 : ℝ) ^ (n + 1)) ^ 3 * ∫ t in Icc a b,
          S.sup' hS (fun k => ((2 : ℝ) ^ k) ^ (-5 / 4 : ℝ) *
            (∫ y : R3, ‖Pdy k (s.u t) y‖ ^ 8) ^ (1 / 4 : ℝ)) ≤
          C_L * (1 + ((2 : ℝ) ^ (n + 1)) ^ 3 * K)) →
      ∀ ρ > (0 : ℝ), ρ ≤ ((2 : ℝ) ^ n)⁻¹ →
        ∫ t in Icc a b, (⨆ x : R3, ∫ y in {y : R3 | ‖y - x‖ ≤ ρ}, ‖Pgt n (s.u t) y‖ ^ 2) ≤
          C_DD * ρ * (((2 : ℝ) ^ n) ^ (-3 : ℤ) + K)

def H3 : Prop :=
  let R3 := EuclideanSpace ℝ (Fin 3)
  let e : Fin 3 → R3 := fun j => EuclideanSpace.single j 1
  let Phi : ℝ → (R3 → ℂ) → R3 → ℂ := fun M g => fourierInv (fun ξ =>
    ((1 - Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) : ℝ) : ℂ) * fourier g ξ)
  let φ : R3 → ℝ := fun ξ => Real.smoothTransition ((4 - ‖ξ‖ ^ 2) / 3)
  let Pdy : ℤ → (R3 → ℂ) → R3 → ℂ := fun k g => fourierInv (fun ξ =>
    ((φ (((2 : ℝ) ^ k)⁻¹ • ξ) - φ (((2 : ℝ) ^ (k - 1))⁻¹ • ξ) : ℝ) : ℂ) * fourier g ξ)
  let Pgt : ℤ → (R3 → ℂ) → R3 → ℂ := fun n g => fourierInv (fun ξ =>
    ((1 - φ (((2 : ℝ) ^ n)⁻¹ • ξ) : ℝ) : ℂ) * fourier g ξ)
  ∀ E > (0 : ℝ), ∀ R : ℝ → ℝ, (∀ η > (0 : ℝ), 1 ≤ R η) →
    ∀ δ > (0 : ℝ), ∀ c_max > (0 : ℝ), ∀ C_L > (0 : ℝ), ∀ C_DD > (0 : ℝ),
      ∃ η_IM > (0 : ℝ), ∃ c_f > (0 : ℝ), c_f ≤ c_max ∧ ∃ C_IM > (0 : ℝ),
        ∀ l > (0 : ℝ), ∀ s : LocalSchwartzSolution l, ∀ a b : ℝ, -l ≤ a → a < b → b ≤ l →
        ∀ N : ℝ → ℝ, ContinuousOn N (Icc a b) → ∀ N₀ > (0 : ℝ), (∀ t ∈ Icc a b, N₀ ≤ N t) →
          let K := ∫ t in Icc a b, (N t)⁻¹
          (4 / 5) * E ≤ energy (s.u 0) → energy (s.u 0) ≤ (6 / 5) * E →
          (∀ t ∈ Icc (-l) l, energy (s.u t) = energy (s.u 0)) →
          (∀ η ≥ η_IM, ∀ t ∈ Icc a b, ∃ x : R3,
            (∫ y in {y | R η / N t ≤ ‖y - x‖},
              ((1 / 2) * (∑ j : Fin 3, ‖fderiv ℝ (s.u t) y (e j)‖ ^ 2) + (1 / 6) * ‖s.u t y‖ ^ 6) ≤ η) ∧
            (∫ ξ in {ξ | ‖ξ‖ ≤ N t / R η ∨ R η * N t ≤ ‖ξ‖}, ‖ξ‖ ^ 2 * ‖fourier (s.u t) ξ‖ ^ 2 ≤ η)) →
          (∀ n : ℤ, ∀ S : Finset ℤ, (∀ k ∈ S, k ≤ n) →
            ∑ k ∈ S, ∑ j : Fin 3, ∫ t in Icc a b,
              (∫ y : R3, ‖fderiv ℝ (Pdy k (s.u t)) y (e j)‖ ^ 6) ^ (1 / 3 : ℝ) ≤
              C_L * (1 + ((2 : ℝ) ^ n) ^ 3 * K)) →
          (∀ n : ℤ, ∀ ρ > (0 : ℝ), ρ ≤ ((2 : ℝ) ^ n)⁻¹ →
            ∫ t in Icc a b, (⨆ x : R3, ∫ y in {y : R3 | ‖y - x‖ ≤ ρ}, ‖Pgt n (s.u t) y‖ ^ 2) ≤
              C_DD * ρ * (((2 : ℝ) ^ n) ^ (-3 : ℤ) + K)) →
          N₀ ^ 3 * ∫ t in Icc a b, ∫ x : R3, ‖Phi (c_f * N₀) (s.u t) x‖ ^ 4 ≤ C_IM + δ * (N₀ ^ 3 * K)

theorem main : H1 → H2 → H3 → OMA.R_NLSCritical_NLS_apriori_R2_H4_R1_H2_R1.H3 := by
  intro low h2 h3 h1 h4
  have upper :
    let R3 := EuclideanSpace ℝ (Fin 3)
    let Phi : ℝ → (R3 → ℂ) → R3 → ℂ := fun M g => FourierTransform.fourierInv (fun ξ =>
      ((1 - Real.exp (-(‖ξ‖ ^ 2 / M ^ 2)) : ℝ) : ℂ) * FourierTransform.fourier g ξ)
    ∀ E : ℝ, 0 < E → ∀ R : ℝ → ℝ, (∀ η > (0 : ℝ), 1 ≤ R η) →
      ∀ δ > (0 : ℝ), ∀ c_max > (0 : ℝ), ∃ η₀ > (0 : ℝ), ∃ c_f > (0 : ℝ), c_f ≤ c_max ∧ ∃ C_IM > (0 : ℝ),
        ∀ l > (0 : ℝ), ∀ s : NLSCritical.LocalSchwartzSolution l,
          ∀ a b : ℝ, -l ≤ a → a < b → b ≤ l →
          ∀ N : ℝ → ℝ, ContinuousOn N (Set.Icc a b) → ∀ N₀ > (0 : ℝ), (∀ t ∈ Set.Icc a b, N₀ ≤ N t) →
            (4 / 5) * E ≤ NLSCritical.energy (s.u 0) → NLSCritical.energy (s.u 0) ≤ (6 / 5) * E →
            (∀ η ≥ η₀, ∀ t ∈ Set.Icc a b, ∃ x : R3,
              (∫ y in {y | R η / N t ≤ ‖y - x‖},
                ((1 / 2) * (∑ j : Fin 3, ‖fderiv ℝ (s.u t) y (EuclideanSpace.single j 1)‖ ^ 2) +
                  (1 / 6) * ‖s.u t y‖ ^ 6) ≤ η) ∧
              (∫ ξ in {ξ | ‖ξ‖ ≤ N t / R η ∨ R η * N t ≤ ‖ξ‖},
                ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (s.u t) ξ‖ ^ 2 ≤ η)) →
            N₀ ^ 3 * ∫ t in Set.Icc a b, ∫ x : R3, ‖Phi (c_f * N₀) (s.u t) x‖ ^ 4 ≤
              C_IM + δ * (N₀ ^ 3 * ∫ t in Set.Icc a b, (N t)⁻¹) := by
    intro R3 Phi E hE R hR δ hδ c_max hc_max
    obtain ⟨η_L, hη_L, C_L, hC_L, hlts⟩ := h1 E hE R hR
    obtain ⟨C_DD, hC_DD, hdd⟩ := h2 E hE C_L hC_L
    obtain ⟨η_IM, hη_IM, c_f, hcf_pos, hcf_le, C_IM, hC_IM, him⟩ :=
      h3 E hE R hR δ hδ c_max hc_max C_L hC_L C_DD hC_DD
    refine ⟨min η_L η_IM, lt_min hη_L hη_IM, c_f, hcf_pos, hcf_le, C_IM, hC_IM, ?_⟩
    intro l hl s a b ha hab hb N hN_cont N₀ hN₀ hN_ge hE_lo hE_hi htight
    have hEcon : ∀ t ∈ Icc (-l) l, energy (s.u t) = energy (s.u 0) := fun t ht => h4 l hl s t ht
    have htight_L : ∀ η ≥ η_L, ∀ t ∈ Icc a b, ∃ x : EuclideanSpace ℝ (Fin 3),
        (∫ y in {y | R η / N t ≤ ‖y - x‖},
          ((1 / 2) * (∑ j : Fin 3, ‖fderiv ℝ (s.u t) y (EuclideanSpace.single j 1)‖ ^ 2) +
            (1 / 6) * ‖s.u t y‖ ^ 6) ≤ η) ∧
        (∫ ξ in {ξ | ‖ξ‖ ≤ N t / R η ∨ R η * N t ≤ ‖ξ‖},
          ‖ξ‖ ^ 2 * ‖fourier (s.u t) ξ‖ ^ 2 ≤ η) :=
      fun η hη t ht => htight η (le_trans (min_le_left _ _) hη) t ht
    have htight_IM : ∀ η ≥ η_IM, ∀ t ∈ Icc a b, ∃ x : EuclideanSpace ℝ (Fin 3),
        (∫ y in {y | R η / N t ≤ ‖y - x‖},
          ((1 / 2) * (∑ j : Fin 3, ‖fderiv ℝ (s.u t) y (EuclideanSpace.single j 1)‖ ^ 2) +
            (1 / 6) * ‖s.u t y‖ ^ 6) ≤ η) ∧
        (∫ ξ in {ξ | ‖ξ‖ ≤ N t / R η ∨ R η * N t ≤ ‖ξ‖},
          ‖ξ‖ ^ 2 * ‖fourier (s.u t) ξ‖ ^ 2 ≤ η) :=
      fun η hη t ht => htight η (le_trans (min_le_right _ _) hη) t ht
    have hK_nonneg : 0 ≤ ∫ t in Icc a b, (N t)⁻¹ :=
      setIntegral_nonneg measurableSet_Icc (fun t ht => inv_nonneg.mpr (hN₀.le.trans (hN_ge t ht)))
    have hlts_all := hlts l hl s a b ha hab hb N hN_cont N₀ hN₀ hN_ge hE_lo hE_hi hEcon htight_L
    have hdd_all : ∀ n : ℤ, ∀ ρ > (0 : ℝ), ρ ≤ ((2 : ℝ) ^ n)⁻¹ →
        ∫ t in Icc a b, (⨆ x : EuclideanSpace ℝ (Fin 3), ∫ y in {y : EuclideanSpace ℝ (Fin 3) | ‖y - x‖ ≤ ρ},
          ‖fourierInv (fun ξ =>
            ((1 - Real.smoothTransition ((4 - ‖((2 : ℝ) ^ n)⁻¹ • ξ‖ ^ 2) / 3) : ℝ) : ℂ) *
              fourier (s.u t) ξ) y‖ ^ 2) ≤
        C_DD * ρ * (((2 : ℝ) ^ n) ^ (-3 : ℤ) + ∫ t in Icc a b, (N t)⁻¹) := fun n ρ hρ hρ_le =>
      hdd l hl s a b ha hab hb (∫ t in Icc a b, (N t)⁻¹) hK_nonneg hE_hi hEcon n
        (hlts_all n).1 (hlts_all (n + 1)).2 ρ hρ hρ_le
    exact him l hl s a b ha hab hb N hN_cont N₀ hN₀ hN_ge hE_lo hE_hi hEcon htight_IM
      (fun n => (hlts_all n).1) hdd_all
  change ∀ E : ℝ, 0 < E → ∀ R : ℝ → ℝ, (∀ η > 0, 1 ≤ R η) →
      ¬ (∀ η₀ > 0, ∀ K : ℝ, ∃ l > 0, ∃ s : NLSCritical.LocalSchwartzSolution l,
        ∃ a b : ℝ, -l ≤ a ∧ a < b ∧ b ≤ l ∧
        ∃ N : ℝ → ℝ, ContinuousOn N (Set.Icc a b) ∧ ∃ N₀ > 0, (∀ t ∈ Set.Icc a b, N₀ ≤ N t) ∧
          (4 / 5) * E ≤ NLSCritical.energy (s.u 0) ∧ NLSCritical.energy (s.u 0) ≤ (6 / 5) * E ∧
          K ≤ N₀ ^ 3 * ∫ t in Set.Icc a b, (N t)⁻¹ ∧
          ∀ η ≥ η₀, ∀ t ∈ Set.Icc a b, ∃ x : EuclideanSpace ℝ (Fin 3),
            (∫ y in {y | R η / N t ≤ ‖y - x‖},
              ((1 / 2) * (∑ j : Fin 3, ‖fderiv ℝ (s.u t) y (EuclideanSpace.single j 1)‖ ^ 2) +
                (1 / 6) * ‖s.u t y‖ ^ 6) ≤ η) ∧
            (∫ ξ in {ξ | ‖ξ‖ ≤ N t / R η ∨ R η * N t ≤ ‖ξ‖},
              ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (s.u t) ξ‖ ^ 2 ≤ η))
  intro E hE R hR hfam
  obtain ⟨η₁, hη₁, c_0, hc_0, c_lb, hc_lb, hlb⟩ := low E hE R hR
  obtain ⟨η₀, hη₀, c_f, hc_f_pos, hc_f_le, C_IM, hC_IM, him⟩ := upper E hE R hR (c_lb / 2) (by positivity) c_0 hc_0
  set η_min : ℝ := min η₀ η₁
  have hη_min : 0 < η_min := lt_min hη₀ hη₁
  set K : ℝ := (2 * C_IM + 1) / c_lb
  obtain ⟨l, hl, s, a, b, ha, hab, hb, N, hN_cont, N₀, hN₀, hN_ge, hE_lo, hE_hi, hK, htight⟩ := hfam η_min hη_min K
  have htight0 : ∀ η ≥ η₀, ∀ t ∈ Set.Icc a b, ∃ x : EuclideanSpace ℝ (Fin 3),
      (∫ y in {y | R η / N t ≤ ‖y - x‖},
        ((1 / 2) * (∑ j : Fin 3, ‖fderiv ℝ (s.u t) y (EuclideanSpace.single j 1)‖ ^ 2) +
          (1 / 6) * ‖s.u t y‖ ^ 6) ≤ η) ∧
      (∫ ξ in {ξ | ‖ξ‖ ≤ N t / R η ∨ R η * N t ≤ ‖ξ‖},
        ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (s.u t) ξ‖ ^ 2 ≤ η) :=
    fun η hη t ht => htight η (le_trans (min_le_left _ _) hη) t ht
  have htight1 : ∀ η ≥ η₁, ∀ t ∈ Set.Icc a b, ∃ x : EuclideanSpace ℝ (Fin 3),
      (∫ y in {y | R η / N t ≤ ‖y - x‖},
        ((1 / 2) * (∑ j : Fin 3, ‖fderiv ℝ (s.u t) y (EuclideanSpace.single j 1)‖ ^ 2) +
          (1 / 6) * ‖s.u t y‖ ^ 6) ≤ η) ∧
      (∫ ξ in {ξ | ‖ξ‖ ≤ N t / R η ∨ R η * N t ≤ ‖ξ‖},
        ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (s.u t) ξ‖ ^ 2 ≤ η) :=
    fun η hη t ht => htight η (le_trans (min_le_right _ _) hη) t ht
  have hup := him l hl s a b ha hab hb N hN_cont N₀ hN₀ hN_ge hE_lo hE_hi htight0
  have hlo := hlb c_f hc_f_pos hc_f_le l hl s a b ha hab hb N hN_cont N₀ hN₀ hN_ge hE_lo hE_hi htight1
  have hlo' : c_lb * (N₀ ^ 3 * ∫ t in Set.Icc a b, (N t)⁻¹) ≤
      N₀ ^ 3 * ∫ t in Set.Icc a b, ∫ x : EuclideanSpace ℝ (Fin 3),
        ‖FourierTransform.fourierInv (fun ξ =>
          ((1 - Real.exp (-(‖ξ‖ ^ 2 / (c_f * N₀) ^ 2)) : ℝ) : ℂ) * FourierTransform.fourier (s.u t) ξ) x‖ ^ 4 := by
    have hmul := mul_le_mul_of_nonneg_left hlo (by positivity : 0 ≤ N₀ ^ 3)
    linarith
  dsimp only at hup
  have hK_mul : (c_lb / 2) * K = C_IM + 1 / 2 := by dsimp only [K]; field_simp [hc_lb.ne']
  have hK_le : (c_lb / 2) * K ≤ (c_lb / 2) * (N₀ ^ 3 * ∫ t in Set.Icc a b, (N t)⁻¹) :=
    mul_le_mul_of_nonneg_left hK (by positivity)
  linarith

end OMA.R_NLSCritical_NLS_apriori_R2_H4_R1_H2_R1_H3_R1
