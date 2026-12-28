import OMAReductions.R_NLSCritical_NLS_apriori_R2_H4_R1_H2_R1
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2ba958218c85945e8a19307aa663f5479b57b7b2/reductions/NLSCritical.NLS_apriori.R1.H2.R1.H2.R1.H3.R1.H4.R1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2ba958218c85945e8a19307aa663f5479b57b7b2/reductions/NLSCritical.NLS_apriori.R1.H2.R1.H2.R1.H3.R1.H4.R1.H1.R1.lean

/-! 将上下界的矛盾与 @ssydyc2 的局部估计合并，显式接收两个公共引理。 -/
namespace OMA.R_NLSCritical_NLS_apriori_R2_H4_R1_H2_R1_H4_R1

open MeasureTheory Set FourierTransform NLSCritical

def H1 : Prop :=
  let R3 := EuclideanSpace ℝ (Fin 3)
  ∀ E : ℝ, 0 < E → ∀ R : ℝ → ℝ, (∀ η > (0 : ℝ), 1 ≤ R η) →
    ∃ η₁ > (0 : ℝ), ∃ c_cut > (0 : ℝ), ∃ c_lb > (0 : ℝ),
      ∀ l > (0 : ℝ), ∀ s : NLSCritical.LocalSchwartzSolution l,
        ∀ t₀ ∈ Set.Icc (-l) l, ∀ N₀ Nt₀ : ℝ, 0 < N₀ → N₀ ≤ Nt₀ → Nt₀ ≤ Real.exp 1 * N₀ →
          (4 / 5) * E ≤ NLSCritical.energy (s.u 0) →
          (∫ ξ in {ξ : R3 | ‖ξ‖ ≤ Nt₀ / R η₁ ∨ R η₁ * Nt₀ ≤ ‖ξ‖},
            ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (s.u t₀) ξ‖ ^ 2 ≤ η₁) →
          c_lb ≤ N₀ ^ 2 * ∫ ξ in {ξ : R3 | c_cut * N₀ ≤ ‖ξ‖}, ‖FourierTransform.fourier (s.u t₀) ξ‖ ^ 2

def H2 : Prop :=
  let R3 := EuclideanSpace ℝ (Fin 3)
  let e : Fin 3 → R3 := fun j => EuclideanSpace.single j 1
  ∀ E > (0 : ℝ), ∀ R : ℝ → ℝ, (∀ η > (0 : ℝ), 1 ≤ R η) → ∀ K₁ > (0 : ℝ),
    ∀ c_cut > (0 : ℝ), ∀ δ > (0 : ℝ),
      let Tight : (R3 → ℂ) → ℝ → ℝ → Prop := fun g Nt η => ∃ x : R3,
        (∫ y in {y | R η / Nt ≤ ‖y - x‖},
          ((1 / 2) * (∑ j : Fin 3, ‖fderiv ℝ g y (e j)‖ ^ 2) + (1 / 6) * ‖g y‖ ^ 6) ≤ η) ∧
        (∫ ξ in {ξ | ‖ξ‖ ≤ Nt / R η ∨ R η * Nt ≤ ‖ξ‖}, ‖ξ‖ ^ 2 * ‖fourier g ξ‖ ^ 2 ≤ η)
      (∀ η₀ > (0 : ℝ), ∀ L₀ > (0 : ℝ),
        ∃ l > (0 : ℝ), ∃ s : LocalSchwartzSolution l, ∃ t₀ b : ℝ, -l ≤ t₀ ∧ t₀ < b ∧ b ≤ l ∧
        ∃ N : ℝ → ℝ, ContinuousOn N (Icc t₀ b) ∧ ∃ N₀ > (0 : ℝ), (∀ t ∈ Icc t₀ b, N₀ ≤ N t) ∧
          (4 / 5) * E ≤ energy (s.u 0) ∧ energy (s.u 0) ≤ (6 / 5) * E ∧
          N t₀ ≤ Real.exp 1 * N₀ ∧ L₀ ≤ ∫ t in Icc t₀ b, N t ^ 2 ∧
          N₀ ^ 3 * ∫ t in Icc t₀ b, (N t)⁻¹ ≤ K₁ ∧
          (∀ η ≥ η₀, ∀ t ∈ Icc t₀ b, Tight (s.u t) (N t) η) ∧
          δ < N₀ ^ 2 * ∫ ξ in {ξ : R3 | c_cut * N₀ ≤ ‖ξ‖}, ‖fourier (s.u t₀) ξ‖ ^ 2) →
      ∃ T : ℕ → ℝ, T 0 = 0 ∧ StrictMono T ∧
      ∃ uhat : ℝ → R3 → ℂ, ∃ l τ : ℕ → ℝ, ∃ s : ∀ k, LocalSchwartzSolution (l k), ∃ N : ℕ → ℝ → ℝ,
        (∀ t, AEStronglyMeasurable (uhat t) volume ∧ Integrable (fun ξ : R3 => ‖ξ‖ ^ 2 * ‖uhat t ξ‖ ^ 2)) ∧
        (∀ k, 0 < l k ∧ -(l k) ≤ τ k ∧ (4 / 5) * E ≤ energy ((s k).u 0) ∧ energy ((s k).u 0) ≤ (6 / 5) * E) ∧
        (∀ m k : ℕ, m ≤ k → τ k + T m ≤ l k ∧ ContinuousOn (N k) (Icc 0 (T m)) ∧
          (∀ t ∈ Icc 0 (T m), 1 ≤ N k t) ∧ (m + 1 : ℝ) ≤ N k (T m) ∧
          ∫ t in Icc 0 (T m), (N k t)⁻¹ ≤ K₁ ∧
          (∀ η ≥ ((k + 1 : ℝ))⁻¹, ∀ t ∈ Icc 0 (T m), Tight ((s k).u (τ k + t)) (N k t) η)) ∧
        (∀ m : ℕ, ∀ ε > (0 : ℝ), ∃ K₀ : ℕ, ∀ k ≥ K₀, ∀ t ∈ Icc 0 (T m),
          ∫ ξ : R3, ‖ξ‖ ^ 2 * ‖fourier ((s k).u (τ k + t)) ξ - uhat t ξ‖ ^ 2 ≤ ε) ∧
        δ ≤ ∫ ξ in {ξ : R3 | c_cut ≤ ‖ξ‖}, ‖uhat 0 ξ‖ ^ 2

def H3 : Prop :=
  let R3 := EuclideanSpace ℝ (Fin 3); let e := fun j : Fin 3 => EuclideanSpace.single j (1 : ℝ)
  let φ (ξ : R3) := Real.smoothTransition ((4 - ‖ξ‖ ^ 2) / 3)
  let Pdy (k : ℤ) (g : R3 → ℂ) := fourierInv (fun ξ =>
    ((φ (((2 : ℝ) ^ k)⁻¹ • ξ) - φ (((2 : ℝ) ^ (k - 1))⁻¹ • ξ) : ℝ) : ℂ) * fourier g ξ)
  ∀ E K₁ c_cut δ C_L : ℝ, 0 < E → 0 < K₁ → 0 < c_cut → 0 < δ → 0 < C_L →
    ∀ R : ℝ → ℝ, (∀ η > (0 : ℝ), 1 ≤ R η) → ∀ k₀ : ℕ, ∀ T : ℕ → ℝ, T 0 = 0 → StrictMono T →
    ∀ uhat : ℝ → R3 → ℂ, ∀ l τ : ℕ → ℝ, ∀ s : ∀ k, LocalSchwartzSolution (l k), ∀ N : ℕ → ℝ → ℝ,
      (∀ t, AEStronglyMeasurable (uhat t) volume ∧ Integrable (fun ξ : R3 => ‖ξ‖ ^ 2 * ‖uhat t ξ‖ ^ 2)) →
      (∀ k, 0 < l k ∧ -(l k) ≤ τ k ∧ energy ((s k).u 0) ≤ (6 / 5) * E) →
      (∀ k, ∀ t ∈ Icc (-(l k)) (l k), energy ((s k).u t) = energy ((s k).u 0)) →
      (∀ m k : ℕ, m ≤ k → τ k + T m ≤ l k ∧ ContinuousOn (N k) (Icc 0 (T m)) ∧
        (∀ t ∈ Icc 0 (T m), 1 ≤ N k t) ∧ (m + 1 : ℝ) ≤ N k (T m) ∧ ∫ t in Icc 0 (T m), (N k t)⁻¹ ≤ K₁ ∧
        (∀ η ≥ ((k + 1 : ℝ))⁻¹, ∀ t ∈ Icc 0 (T m),
          ∫ ξ in {ξ | ‖ξ‖ ≤ N k t / R η ∨ R η * N k t ≤ ‖ξ‖}, ‖ξ‖ ^ 2 * ‖fourier ((s k).u (τ k + t)) ξ‖ ^ 2 ≤ η)) →
      (∀ m k : ℕ, 1 ≤ m → max m k₀ ≤ k → ∀ n : ℤ,
        (∀ S : Finset ℤ, (∀ j ∈ S, j ≤ n) →
          ∑ j ∈ S, ∑ r, ∫ t in Icc (τ k) (τ k + T m), (∫ y, ‖fderiv ℝ (Pdy j ((s k).u t)) y (e r)‖ ^ 6) ^ (1 / 3 : ℝ) ≤ C_L * (1 + ((2 : ℝ) ^ n) ^ 3 * K₁)) ∧
        (∀ S : Finset ℤ, ∀ hS : S.Nonempty, (∀ j ∈ S, n ≤ j) →
          ((2 : ℝ) ^ n) ^ 3 * ∫ t in Icc (τ k) (τ k + T m), S.sup' hS (fun j => ((2 : ℝ) ^ j) ^ (-5 / 4 : ℝ) * (∫ y, ‖Pdy j ((s k).u t) y‖ ^ 8) ^ (1 / 4 : ℝ)) ≤ C_L * (1 + ((2 : ℝ) ^ n) ^ 3 * K₁))) →
      (∀ m : ℕ, ∀ ε > (0 : ℝ), ∃ K₀ : ℕ, ∀ k ≥ K₀, ∀ t ∈ Icc 0 (T m), ∫ ξ, ‖ξ‖ ^ 2 * ‖fourier ((s k).u (τ k + t)) ξ - uhat t ξ‖ ^ 2 ≤ ε) →
      δ ≤ ∫ ξ in {ξ : R3 | c_cut ≤ ‖ξ‖}, ‖uhat 0 ξ‖ ^ 2 → False

theorem main : H1 → H2 → H3 → OMA.R_NLSCritical_NLS_apriori_R2_H4_R1_H2_R1.H4 := by
  intro low h2 h3 h1 h4
  have upper :
    let R3 := EuclideanSpace ℝ (Fin 3)
    ∀ E : ℝ, 0 < E → ∀ R : ℝ → ℝ, (∀ η > (0 : ℝ), 1 ≤ R η) → ∀ K₁ > (0 : ℝ),
      ∀ c_cut > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ η₀ > (0 : ℝ), ∃ L₀ > (0 : ℝ),
        ∀ l > (0 : ℝ), ∀ s : NLSCritical.LocalSchwartzSolution l,
          ∀ a t₀ b : ℝ, -l ≤ a → a < t₀ → t₀ < b → b ≤ l →
          ∀ N : ℝ → ℝ, ContinuousOn N (Set.Icc a b) → ∀ N₀ > (0 : ℝ), (∀ t ∈ Set.Icc a b, N₀ ≤ N t) →
            (4 / 5) * E ≤ NLSCritical.energy (s.u 0) → NLSCritical.energy (s.u 0) ≤ (6 / 5) * E →
            N t₀ ≤ Real.exp 1 * N₀ →
            L₀ ≤ ∫ t in Set.Icc a t₀, N t ^ 2 → L₀ ≤ ∫ t in Set.Icc t₀ b, N t ^ 2 →
            N₀ ^ 3 * ∫ t in Set.Icc a b, (N t)⁻¹ ≤ K₁ →
            (∀ η ≥ η₀, ∀ t ∈ Set.Icc a b, ∃ x : R3,
              (∫ y in {y | R η / N t ≤ ‖y - x‖},
                ((1 / 2) * (∑ j : Fin 3, ‖fderiv ℝ (s.u t) y (EuclideanSpace.single j 1)‖ ^ 2) +
                  (1 / 6) * ‖s.u t y‖ ^ 6) ≤ η) ∧
              (∫ ξ in {ξ | ‖ξ‖ ≤ N t / R η ∨ R η * N t ≤ ‖ξ‖},
                ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (s.u t) ξ‖ ^ 2 ≤ η)) →
            N₀ ^ 2 * ∫ ξ in {ξ : R3 | c_cut * N₀ ≤ ‖ξ‖}, ‖FourierTransform.fourier (s.u t₀) ξ‖ ^ 2 ≤ δ := by
    intro R3 E hE R hR K₁ hK₁ c_cut hc_cut δ hδ
    by_contra hneg
    push_neg at hneg
    obtain ⟨η_L, hη_L, C_L, hC_L, hlts⟩ := h1 E hE R hR
    have hneg_fwd : ∀ η₀ > (0 : ℝ), ∀ L₀ > (0 : ℝ),
        ∃ l > (0 : ℝ), ∃ s : LocalSchwartzSolution l, ∃ t₀ b : ℝ, -l ≤ t₀ ∧ t₀ < b ∧ b ≤ l ∧
        ∃ N : ℝ → ℝ, ContinuousOn N (Icc t₀ b) ∧ ∃ N₀ > (0 : ℝ), (∀ t ∈ Icc t₀ b, N₀ ≤ N t) ∧
          (4 / 5) * E ≤ energy (s.u 0) ∧ energy (s.u 0) ≤ (6 / 5) * E ∧
          N t₀ ≤ Real.exp 1 * N₀ ∧ L₀ ≤ ∫ t in Icc t₀ b, N t ^ 2 ∧
          N₀ ^ 3 * ∫ t in Icc t₀ b, (N t)⁻¹ ≤ K₁ ∧
          (∀ η ≥ η₀, ∀ t ∈ Icc t₀ b, ∃ x : EuclideanSpace ℝ (Fin 3),
            (∫ y in {y | R η / N t ≤ ‖y - x‖},
              ((1 / 2) * (∑ j : Fin 3, ‖fderiv ℝ (s.u t) y (EuclideanSpace.single j 1)‖ ^ 2) +
                (1 / 6) * ‖s.u t y‖ ^ 6) ≤ η) ∧
            (∫ ξ in {ξ | ‖ξ‖ ≤ N t / R η ∨ R η * N t ≤ ‖ξ‖},
              ‖ξ‖ ^ 2 * ‖fourier (s.u t) ξ‖ ^ 2 ≤ η)) ∧
          δ < N₀ ^ 2 * ∫ ξ in {ξ : EuclideanSpace ℝ (Fin 3) | c_cut * N₀ ≤ ‖ξ‖}, ‖fourier (s.u t₀) ξ‖ ^ 2 := by
      intro η₀ hη₀ L₀ hL₀
      obtain ⟨l, hl, s, a, t₀, b, ha, hat₀, ht₀b, hb, N, hN_cont, N₀, hN₀, hN_ge, hE_lo, hE_hi,
        hNt₀, _, hL_r, hK_le, htight, hgt⟩ := hneg η₀ hη₀ L₀ hL₀
      have hsub : Icc t₀ b ⊆ Icc a b := Icc_subset_Icc_left hat₀.le
      have hinv_cont : ContinuousOn (fun t => (N t)⁻¹) (Icc a b) :=
        hN_cont.inv₀ (fun t ht => (lt_of_lt_of_le hN₀ (hN_ge t ht)).ne')
      have hinv_int : IntegrableOn (fun t => (N t)⁻¹) (Icc a b) :=
        hinv_cont.integrableOn_Icc
      have hK_sub : ∫ t in Icc t₀ b, (N t)⁻¹ ≤ ∫ t in Icc a b, (N t)⁻¹ :=
        setIntegral_mono_set hinv_int
          ((ae_restrict_iff' measurableSet_Icc).mpr (ae_of_all _ (fun t ht => inv_nonneg.mpr (hN₀.le.trans (hN_ge t ht)))))
          hsub.eventuallyLE
      exact ⟨l, hl, s, t₀, b, ha.trans hat₀.le, ht₀b, hb, N, hN_cont.mono hsub, N₀, hN₀,
        fun t ht => hN_ge t (hsub ht), hE_lo, hE_hi, hNt₀, hL_r,
        (mul_le_mul_of_nonneg_left hK_sub (by positivity)).trans hK_le,
        fun η hη t ht => htight η hη t (hsub ht), hgt⟩
    obtain ⟨T, hT0, hTmono, uhat, l, τ, s, N, huhat, hE_k, hmk, hconv, hmass⟩ :=
      h2 E hE R hR K₁ hK₁ c_cut hc_cut δ hδ hneg_fwd
    obtain ⟨k₀, hk₀⟩ := exists_nat_gt η_L⁻¹
    have hk₀_le : ∀ k ≥ k₀, ((k + 1 : ℝ))⁻¹ ≤ η_L := by
      intro k hk
      have h1' : η_L⁻¹ < (k + 1 : ℝ) := by
        have : (k₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith
      have hpos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
      rw [inv_le_comm₀ hpos hη_L]
      exact h1'.le
    have hlts_mk : ∀ m k : ℕ, 1 ≤ m → max m k₀ ≤ k → ∀ n : ℤ,
        (∀ S : Finset ℤ, (∀ j ∈ S, j ≤ n) →
          ∑ j ∈ S, ∑ r : Fin 3, ∫ t in Icc (τ k) (τ k + T m),
            (∫ y : EuclideanSpace ℝ (Fin 3), ‖fderiv ℝ (fourierInv (fun ξ =>
              ((Real.smoothTransition ((4 - ‖((2 : ℝ) ^ j)⁻¹ • ξ‖ ^ 2) / 3) -
                Real.smoothTransition ((4 - ‖((2 : ℝ) ^ (j - 1))⁻¹ • ξ‖ ^ 2) / 3) : ℝ) : ℂ) *
                fourier ((s k).u t) ξ)) y (EuclideanSpace.single r 1)‖ ^ 6) ^ (1 / 3 : ℝ) ≤
            C_L * (1 + ((2 : ℝ) ^ n) ^ 3 * K₁)) ∧
        (∀ S : Finset ℤ, ∀ hS : S.Nonempty, (∀ j ∈ S, n ≤ j) →
          ((2 : ℝ) ^ n) ^ 3 * ∫ t in Icc (τ k) (τ k + T m),
            S.sup' hS (fun j => ((2 : ℝ) ^ j) ^ (-5 / 4 : ℝ) *
              (∫ y : EuclideanSpace ℝ (Fin 3), ‖fourierInv (fun ξ =>
                ((Real.smoothTransition ((4 - ‖((2 : ℝ) ^ j)⁻¹ • ξ‖ ^ 2) / 3) -
                  Real.smoothTransition ((4 - ‖((2 : ℝ) ^ (j - 1))⁻¹ • ξ‖ ^ 2) / 3) : ℝ) : ℂ) *
                  fourier ((s k).u t) ξ) y‖ ^ 8) ^ (1 / 4 : ℝ)) ≤
            C_L * (1 + ((2 : ℝ) ^ n) ^ 3 * K₁)) := by
      intro m k hm hk n
      have hmk' := hmk m k ((le_max_left m k₀).trans hk)
      have h0Tm : (0 : ℝ) < T m := by rw [← hT0]; exact hTmono (by omega)
      have hl_pos := (hE_k k).1
      have hτ_lo := (hE_k k).2.1
      let Nk' : ℝ → ℝ := fun t => N k (t - τ k)
      have hNk'_cont : ContinuousOn Nk' (Icc (τ k) (τ k + T m)) :=
        hmk'.2.1.comp (continuous_id.sub continuous_const).continuousOn (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      have hNk'_ge : ∀ t ∈ Icc (τ k) (τ k + T m), 1 ≤ Nk' t := fun t ht =>
        hmk'.2.2.1 (t - τ k) ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have htight_shift : ∀ η ≥ η_L, ∀ t ∈ Icc (τ k) (τ k + T m), ∃ x : EuclideanSpace ℝ (Fin 3),
          (∫ y in {y | R η / Nk' t ≤ ‖y - x‖},
            ((1 / 2) * (∑ j : Fin 3, ‖fderiv ℝ ((s k).u t) y (EuclideanSpace.single j 1)‖ ^ 2) +
              (1 / 6) * ‖(s k).u t y‖ ^ 6) ≤ η) ∧
          (∫ ξ in {ξ | ‖ξ‖ ≤ Nk' t / R η ∨ R η * Nk' t ≤ ‖ξ‖},
            ‖ξ‖ ^ 2 * ‖fourier ((s k).u t) ξ‖ ^ 2 ≤ η) := by
        intro η hη t ht
        have h1' := hmk'.2.2.2.2.2 η ((hk₀_le k ((le_max_right m k₀).trans hk)).trans hη) (t - τ k)
          ⟨by linarith [ht.1], by linarith [ht.2]⟩
        rwa [add_sub_cancel] at h1'
      have hres := hlts (l k) hl_pos (s k) (τ k) (τ k + T m) hτ_lo (by linarith) hmk'.1 Nk' hNk'_cont 1 one_pos
        hNk'_ge (hE_k k).2.2.1 (hE_k k).2.2.2 (fun t ht => h4 (l k) hl_pos (s k) t ht) htight_shift n
      have hK_shift : ∫ t in Icc (τ k) (τ k + T m), (Nk' t)⁻¹ = ∫ t in Icc 0 (T m), (N k t)⁻¹ := by
        rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le (by linarith : τ k ≤ τ k + T m),
          ← intervalIntegral.integral_of_le h0Tm.le]
        dsimp only [Nk']
        rw [intervalIntegral.integral_comp_sub_right (fun u => (N k u)⁻¹) (τ k)]
        simp only [sub_self, add_sub_cancel_left]
      have hK_mono : C_L * (1 + ((2 : ℝ) ^ n) ^ 3 * ∫ t in Icc (τ k) (τ k + T m), (Nk' t)⁻¹) ≤
          C_L * (1 + ((2 : ℝ) ^ n) ^ 3 * K₁) := by
        rw [hK_shift]
        apply mul_le_mul_of_nonneg_left _ hC_L.le
        have h2pos : (0 : ℝ) ≤ ((2 : ℝ) ^ n) ^ 3 := by positivity
        linarith [mul_le_mul_of_nonneg_left hmk'.2.2.2.2.1 h2pos]
      exact ⟨fun S hS => (hres.1 S hS).trans hK_mono, fun S hS hSn => (hres.2 S hS hSn).trans hK_mono⟩
    exact h3 E K₁ c_cut δ C_L hE hK₁ hc_cut hδ hC_L R hR k₀ T hT0 hTmono uhat l τ s N huhat
      (fun k => ⟨(hE_k k).1, (hE_k k).2.1, (hE_k k).2.2.2⟩)
      (fun k t ht => h4 (l k) (hE_k k).1 (s k) t ht)
      (fun m k hle => by
        have h := hmk m k hle
        exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, fun η hη t ht => (h.2.2.2.2.2 η hη t ht).choose_spec.2⟩)
      hlts_mk hconv hmass
  change ∀ E : ℝ, 0 < E → ∀ R : ℝ → ℝ, (∀ η > 0, 1 ≤ R η) → ∀ K₁ > 0,
      ¬ (∀ η₀ > 0, ∀ L : ℝ, ∃ l > 0, ∃ s : NLSCritical.LocalSchwartzSolution l,
        ∃ a t₀ b : ℝ, -l ≤ a ∧ a < t₀ ∧ t₀ < b ∧ b ≤ l ∧
        ∃ N : ℝ → ℝ, ContinuousOn N (Set.Icc a b) ∧ ∃ N₀ > 0, (∀ t ∈ Set.Icc a b, N₀ ≤ N t) ∧
          (4 / 5) * E ≤ NLSCritical.energy (s.u 0) ∧ NLSCritical.energy (s.u 0) ≤ (6 / 5) * E ∧
          N t₀ ≤ Real.exp 1 * N₀ ∧
          L ≤ ∫ t in Set.Icc a t₀, N t ^ 2 ∧ L ≤ ∫ t in Set.Icc t₀ b, N t ^ 2 ∧
          N₀ ^ 3 * ∫ t in Set.Icc a b, (N t)⁻¹ ≤ K₁ ∧
          ∀ η ≥ η₀, ∀ t ∈ Set.Icc a b, ∃ x : EuclideanSpace ℝ (Fin 3),
            (∫ y in {y | R η / N t ≤ ‖y - x‖},
              ((1 / 2) * (∑ j : Fin 3, ‖fderiv ℝ (s.u t) y (EuclideanSpace.single j 1)‖ ^ 2) +
                (1 / 6) * ‖s.u t y‖ ^ 6) ≤ η) ∧
            (∫ ξ in {ξ | ‖ξ‖ ≤ N t / R η ∨ R η * N t ≤ ‖ξ‖},
              ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (s.u t) ξ‖ ^ 2 ≤ η))
  intro E hE R hR K₁ hK₁ hfam
  obtain ⟨η₁, hη₁, c_cut, hc_cut, c_lb, hc_lb, hlb⟩ := low E hE R hR
  obtain ⟨η₀, hη₀, L₀, hL₀, hvan⟩ := upper E hE R hR K₁ hK₁ c_cut hc_cut (c_lb / 2) (by positivity)
  set η_min : ℝ := min η₀ η₁
  have hη_min : 0 < η_min := lt_min hη₀ hη₁
  obtain ⟨l, hl, s, a, t₀, b, ha, hat₀, ht₀b, hb, N, hN_cont, N₀, hN₀, hN_ge, hE_lo, hE_hi,
    hNt₀, hL_left, hL_right, hK_le, htight⟩ := hfam η_min hη_min L₀
  have ht₀_ab : t₀ ∈ Set.Icc a b := ⟨hat₀.le, ht₀b.le⟩
  have ht₀_l : t₀ ∈ Set.Icc (-l) l := ⟨ha.trans hat₀.le, ht₀b.le.trans hb⟩
  have htight0 : ∀ η ≥ η₀, ∀ t ∈ Set.Icc a b, ∃ x : EuclideanSpace ℝ (Fin 3),
      (∫ y in {y | R η / N t ≤ ‖y - x‖},
        ((1 / 2) * (∑ j : Fin 3, ‖fderiv ℝ (s.u t) y (EuclideanSpace.single j 1)‖ ^ 2) +
          (1 / 6) * ‖s.u t y‖ ^ 6) ≤ η) ∧
      (∫ ξ in {ξ | ‖ξ‖ ≤ N t / R η ∨ R η * N t ≤ ‖ξ‖},
        ‖ξ‖ ^ 2 * ‖FourierTransform.fourier (s.u t) ξ‖ ^ 2 ≤ η) :=
    fun η hη t ht => htight η (le_trans (min_le_left _ _) hη) t ht
  obtain ⟨_, _, hfreq1⟩ := htight η₁ (min_le_right _ _) t₀ ht₀_ab
  have hup := hvan l hl s a t₀ b ha hat₀ ht₀b hb N hN_cont N₀ hN₀ hN_ge hE_lo hE_hi hNt₀ hL_left hL_right hK_le htight0
  have hlo := hlb l hl s t₀ ht₀_l N₀ (N t₀) hN₀ (hN_ge t₀ ht₀_ab) hNt₀ hE_lo hfreq1
  linarith

end OMA.R_NLSCritical_NLS_apriori_R2_H4_R1_H2_R1_H4_R1
