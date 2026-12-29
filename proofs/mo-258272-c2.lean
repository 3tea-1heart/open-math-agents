import OMAStatements.S_mo_258272_c2

namespace OMA.P_mo_258272_c2

open MeasureTheory OMA.S_mo_258272_c2

/-- weight of each of the two atoms over `n` -/
noncomputable def w (n : ℕ) : ℝ := (1 / 2) ^ n * (1 / 4)

lemma w_pos (n : ℕ) : 0 < w n := by unfold w; positivity

noncomputable def nu (n : ℕ) : Measure (ℕ × Bool) :=
  ENNReal.ofReal (w n) • (Measure.dirac (n, true) + Measure.dirac (n, false))

noncomputable def P : Measure (ℕ × Bool) := Measure.sum nu

lemma hasSum_w : HasSum (fun n => w n * 2) 1 := by
  have h := (hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_right
    (1 / 2 : ℝ)
  have e1 : (fun n : ℕ => (1 / 2 : ℝ) ^ n * (1 / 2)) = fun n => w n * 2 := by
    funext n; unfold w; ring
  have e2 : (1 - 1 / 2 : ℝ)⁻¹ * (1 / 2) = 1 := by norm_num
  rw [e1, e2] at h
  exact h

instance : IsProbabilityMeasure P := by
  constructor
  have h : ∀ n, nu n Set.univ = ENNReal.ofReal (w n * 2) := by
    intro n
    rw [ENNReal.ofReal_mul (w_pos n).le]
    simp [nu, mul_two]
  rw [P, Measure.sum_apply _ MeasurableSet.univ]
  simp_rw [h]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by have := w_pos n; positivity)
    hasSum_w.summable, hasSum_w.tsum_eq, ENNReal.ofReal_one]

lemma P_atom (p : ℕ × Bool) : P {p} ≠ 0 := by
  have h : nu p.1 {p} ≤ P {p} := Measure.le_sum nu p.1 _
  have h2 : nu p.1 {p} ≠ 0 := by
    have := w_pos p.1
    obtain ⟨n, s⟩ := p
    cases s <;> simp_all [nu]
  exact fun h0 => h2 (le_antisymm (h0 ▸ h) bot_le)

lemma integrable_P (f : ℕ × Bool → ℝ) (K : ℕ)
    (hf : ∀ n s, |f (n, s)| ≤ ((n : ℝ) + 3) ^ K) : Integrable f P := by
  refine ⟨Measurable.of_discrete.aestronglyMeasurable, ?_⟩
  have hs : Summable (fun n : ℕ => w n * (2 * ((n : ℝ) + 3) ^ K)) := by
    have h := summable_pow_mul_geometric_of_norm_lt_one K (r := (1 / 2 : ℝ)) (by norm_num)
    have h2 := ((summable_nat_add_iff 3).2 h).mul_left (4 : ℝ)
    refine h2.congr fun n => ?_
    unfold w
    push_cast
    ring
  rw [HasFiniteIntegral, P, lintegral_sum_measure]
  refine lt_of_le_of_lt (ENNReal.tsum_le_tsum (g := fun n =>
    ENNReal.ofReal (w n * (2 * ((n : ℝ) + 3) ^ K))) fun n => ?_) ?_
  · have e : ∀ s, ‖f (n, s)‖ₑ ≤ ENNReal.ofReal (((n : ℝ) + 3) ^ K) := fun s => by
      rw [Real.enorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (hf n s)
    rw [ENNReal.ofReal_mul (w_pos n).le, two_mul,
      ENNReal.ofReal_add (by positivity) (by positivity), nu, lintegral_smul_measure,
      lintegral_add_measure, lintegral_dirac, lintegral_dirac, smul_eq_mul]
    gcongr <;> exact e _
  · exact lt_top_iff_ne_top.2 hs.tsum_ofReal_ne_top

lemma integral_nu (f : ℕ × Bool → ℝ) (n : ℕ) :
    ∫ p, f p ∂(nu n) = w n * (f (n, true) + f (n, false)) := by
  have hi : ∀ p : ℕ × Bool, Integrable f (Measure.dirac p) := fun p =>
    integrable_dirac (by simp)
  rw [nu, integral_smul_measure, integral_add_measure (hi _) (hi _), integral_dirac,
    integral_dirac, ENNReal.toReal_ofReal (w_pos n).le, smul_eq_mul]

lemma integral_mono_fibre {f g : ℕ × Bool → ℝ} (hf : Integrable f P) (hg : Integrable g P)
    (h : ∀ n, f (n, true) + f (n, false) ≤ g (n, true) + g (n, false)) :
    ∫ p, f p ∂P ≤ ∫ p, g p ∂P := by
  refine hasSum_le (fun n => ?_) (hasSum_integral_measure hf) (hasSum_integral_measure hg)
  rw [integral_nu, integral_nu]
  exact mul_le_mul_of_nonneg_left (h n) (w_pos n).le

noncomputable def XX (b d : ℕ → ℝ) (p : ℕ × Bool) : ℝ := if p.2 then b p.1 + d p.1 else b p.1 - d p.1
noncomputable def YY (b : ℕ → ℝ) (p : ℕ × Bool) : ℝ := b p.1

lemma conv (b d k : ℝ) (h : 0 < b - d) (hd : 0 < d) (hk : 1 ≤ k) :
    b ^ k + b ^ k ≤ (b + d) ^ k + (b - d) ^ k := by
  have hx : b + d ∈ Set.Ici (0 : ℝ) := by rw [Set.mem_Ici]; linarith
  have hy : b - d ∈ Set.Ici (0 : ℝ) := h.le
  have h0 := (convexOn_rpow hk).2
  have h1 := h0 hx hy (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have e : (1 / 2 : ℝ) • (b + d) + (1 / 2 : ℝ) • (b - d) = b := by simp only [smul_eq_mul]; ring
  simp only [e] at h1
  simp only [smul_eq_mul] at h1
  linarith

theorem key (b d : ℕ → ℝ) (hd : ∀ n, 0 < d n) (hpos : ∀ n, 0 < b n - d n)
    (hup : ∀ n, b n + d n ≤ n + 3) (hord : ∀ n, b n + d n < b (n + 1) - d (n + 1)) :
    Hyp P (XX b d) (YY b) ∧
      ∀ n, P {p | YY b p ≤ b n - d n} < P {p | XX b d p ≤ b n - d n} := by
  have hX0 : ∀ p, 0 < XX b d p := by
    intro p; have := hd p.1; have := hpos p.1; unfold XX; split_ifs <;> linarith
  have hY0 : ∀ p, 0 < YY b p := by
    intro p; have := hd p.1; have := hpos p.1; unfold YY; linarith
  have hX1 : ∀ p, XX b d p ≤ p.1 + 3 := by
    intro p; have := hd p.1; have := hup p.1; unfold XX; split_ifs <;> linarith
  have hY1 : ∀ p, YY b p ≤ p.1 + 3 := by
    intro p; have := hd p.1; have := hup p.1; unfold YY; linarith
  have hint : ∀ Z : ℕ × Bool → ℝ, (∀ p, 0 < Z p) → (∀ p, Z p ≤ p.1 + 3) → ∀ k : ℝ, 1 ≤ k →
      Integrable (fun p => Z p ^ k) P := by
    intro Z h0 h1 k hk
    refine integrable_P _ ⌈k⌉₊ fun n s => ?_
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    rw [abs_of_pos (Real.rpow_pos_of_pos (h0 _) _), ← Real.rpow_natCast]
    exact (Real.rpow_le_rpow (h0 _).le (h1 (n, s)) (by linarith)).trans
      (Real.rpow_le_rpow_of_exponent_le (by simp only; linarith) (Nat.le_ceil k))
  have hint1 : ∀ Z : ℕ × Bool → ℝ, (∀ p, 0 < Z p) → (∀ p, Z p ≤ p.1 + 3) → Integrable Z P := by
    intro Z h0 h1
    simpa using hint Z h0 h1 1 le_rfl
  have hlt : ∀ m n, m < n → b m + d m < b n - d n := by
    intro m n h
    induction n, h using Nat.le_induction with
    | base => exact hord m
    | succ n _ ih => have := hord n; have := hd n; linarith
  refine ⟨⟨.of_discrete, .of_discrete, hX0, hY0,
    fun k hk => ⟨hint _ hX0 hX1 k hk, hint _ hY0 hY1 k hk⟩, ?_, ?_⟩, ?_⟩
  · apply le_antisymm
    · refine integral_mono_fibre (hint1 _ hX0 hX1) (hint1 _ hY0 hY1) fun n => ?_
      simp [XX, YY]
    · refine integral_mono_fibre (hint1 _ hY0 hY1) (hint1 _ hX0 hX1) fun n => ?_
      simp [XX, YY]
  · intro k hk
    refine integral_mono_fibre (hint _ hY0 hY1 k hk.le) (hint _ hX0 hX1 k hk.le) fun n => ?_
    simpa [XX, YY] using conv (b n) (d n) k (hpos n) (hd n) hk.le
  · intro n
    have hdisj : Disjoint {p | YY b p ≤ b n - d n} {((n, false) : ℕ × Bool)} := by
      rw [Set.disjoint_singleton_right]
      have := hd n
      simp only [Set.mem_ofPred_eq, YY, not_le]
      linarith
    calc P {p | YY b p ≤ b n - d n}
        < P {p | YY b p ≤ b n - d n} + P {((n, false) : ℕ × Bool)} :=
          ENNReal.lt_add_right (measure_ne_top _ _) (P_atom _)
      _ = P ({p | YY b p ≤ b n - d n} ∪ {((n, false) : ℕ × Bool)}) :=
          (measure_union hdisj (MeasurableSet.singleton _)).symm
      _ ≤ _ := by
          refine measure_mono ?_
          rintro p (hp | hp)
          · simp only [Set.mem_ofPred_eq, YY] at hp
            have hm : p.1 < n := by
              by_contra hc
              rcases (not_lt.1 hc).eq_or_lt with h | h
              · have := hd n; rw [← h] at hp; linarith
              · have := hlt _ _ h; have := hd n; have := hd p.1; linarith
            have h1 := hlt _ _ hm
            have := hd p.1
            simp only [Set.mem_ofPred_eq, XX]
            split_ifs <;> linarith
          · rw [Set.mem_singleton_iff] at hp
            subst hp
            simp [XX]

end OMA.P_mo_258272_c2

open OMA.P_mo_258272_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_258272_c2.main := by
  constructor
  · obtain ⟨h1, h2⟩ := key (fun n => n + 2) (fun _ => 1 / 4) (fun _ => by norm_num)
      (fun n => by have : (0 : ℝ) ≤ n := n.cast_nonneg
                   linarith)
      (fun n => by linarith) (fun n => by push_cast; linarith)
    refine ⟨ℕ × Bool, inferInstance, P, inferInstance, _, _, h1, fun a₀ => ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_gt a₀
    exact ⟨_, by linarith, h2 n⟩
  · have hq : ∀ n : ℕ, (0 : ℝ) < (1 / 4) ^ n ∧ ((1 : ℝ) / 4) ^ n ≤ 1 := fun n =>
      ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
    obtain ⟨h1, h2⟩ := key (fun n => 1 - (1 / 4) ^ n / 4) (fun n => (1 / 4) ^ n / 8)
      (fun n => by positivity)
      (fun n => by have := hq n; linarith)
      (fun n => by have := hq n; have : (0 : ℝ) ≤ n := n.cast_nonneg
                   linarith)
      (fun n => by have := hq n; simp only [pow_succ]; linarith)
    refine ⟨ℕ × Bool, inferInstance, P, inferInstance, _, _, h1, fun p => ?_, fun p => ?_,
      fun a₀ ha => ?_⟩
    · have := hq p.1
      unfold XX
      split_ifs <;> linarith
    · have := hq p.1
      unfold YY
      linarith
    · obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (sub_pos.2 ha) (by norm_num : (1 / 4 : ℝ) < 1)
      have := hq n
      exact ⟨_, by linarith, by linarith, h2 n⟩
