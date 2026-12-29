-- Credit: @dynamicwebpaige
import OMAReductions.R_arxiv_2610_21462_R1

namespace OMA.P_arxiv_2610_21462_R1_H1

open OMA.S_arxiv_2610_21462 OMA.R_arxiv_2610_21462_R1

private lemma summable_re_conj_mul_shift (e : Lattice → Lattice) (he : e.Injective)
    {u : Lattice → ℂ} (hu : Summable (fun j => ‖u j‖ ^ 2)) :
    Summable (fun j => (starRingEnd ℂ (u j) * u (e j)).re) := by
  refine .of_norm_bounded (hu.add (hu.comp_injective he)) fun j => ?_
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, Complex.norm_conj]
  change _ ≤ ‖u j‖ ^ 2 + ‖u (e j)‖ ^ 2
  nlinarith [sq_nonneg (‖u j‖ - ‖u (e j)‖), sq_nonneg ‖u j‖, sq_nonneg ‖u (e j)‖]

private lemma eval_origin_ne_zero_of_B_zero (h k₁ k₂ E : ℝ) (hh : 0 < h)
    (u : Lattice → ℂ) (hu : IsEigenvector 0 h k₁ k₂ E u)
    (hmin : ∀ E' v, IsEigenvector 0 h k₁ k₂ E' v → E ≤ E')
    (w : Lattice → ℂ) (hw : IsEigenvector 0 h k₁ k₂ E w) :
    w (0, 0) ≠ 0 := by
  let s : Lattice → ℂ := fun j => (-1) ^ (j.1 + j.2)
  let a : Lattice → ℂ := fun j => s j * ‖w j‖
  have ha : ∀ j, ‖a j‖ = ‖w j‖ := by simp [a, s]
  have ha2 : Summable (fun j => ‖a j‖ ^ 2) := by simpa only [ha] using hw.2.1
  obtain ⟨haV, hwQ⟩ := eigenvector_energy_eq 0 h k₁ k₂ E w hw
  simp only [← ha] at haV
  have hle : ∀ d : Lattice, (∀ j, s (j + d) = -s j) →
      ∑' j, (starRingEnd ℂ (a j) * a (j + d)).re ≤
        ∑' j, (starRingEnd ℂ (w j) * w (j + d)).re := fun d hd => by
    refine (summable_re_conj_mul_shift _ (add_left_injective d) ha2).tsum_le_tsum (fun j => ?_)
      (summable_re_conj_mul_shift _ (add_left_injective d) hw.2.1)
    have hs : starRingEnd ℂ (s j) * s j = 1 := by simp [s, ← mul_zpow]
    have : starRingEnd ℂ (a j) * a (j + d) =
        -((‖w j‖ * ‖w (j + d)‖ : ℝ) : ℂ) := by
      simp only [a, hd, map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
      linear_combination (-(‖w j‖ : ℂ) * ‖w (j + d)‖) * hs
    rw [this]
    simpa using
      (abs_le.mp (Complex.abs_re_le_norm (starRingEnd ℂ (w j) * w (j + d)))).1
  have haeig : IsEigenvector 0 h k₁ k₂ E a := by
    refine minimizer_is_eigenvector 0 h k₁ k₂ E hh u hu hmin a
      (fun h0 => hw.1 (funext fun j => by simpa [h0, eq_comm] using ha j))
      ha2 haV ?_
    have hlow := ground_energy_le 0 h k₁ k₂ E hh u hu hmin a ha2 haV
    have hUp := hle (0, 1) (by simp [s, zpow_add₀])
    have hRt := hle (1, 0) (by simp [s, zpow_add₀])
    simp only [Prod.add_def, add_zero] at hUp hRt
    simp only [zero_mul, Complex.ofReal_zero, Complex.exp_zero, map_one, one_mul, ha]
      at hlow hwQ ⊢
    linarith
  have hs : ∀ m n : ℤ, s (m, n - 1) = -s (m, n) ∧ s (m, n + 1) = -s (m, n) ∧
      s (m - 1, n) = -s (m, n) ∧ s (m + 1, n) = -s (m, n) := by
    simp [s, zpow_add₀, zpow_sub₀, div_neg]
  have hnbr : ∀ m n : ℤ, ‖w (m, n)‖ = 0 →
      ‖w (m, n - 1)‖ = 0 ∧ ‖w (m, n + 1)‖ = 0 ∧ ‖w (m - 1, n)‖ = 0 ∧ ‖w (m + 1, n)‖ = 0 := by
    intro m n hmn
    have heq := haeig.2.2 (m, n)
    simp only [fiber, a, hs, hmn, zero_mul, mul_zero, zero_add, Complex.ofReal_zero,
      Complex.exp_zero, map_one, one_mul] at heq
    have h0 : s (m, n) ≠ 0 := by simp [s, zpow_ne_zero]
    have : s (m, n) * ((‖w (m, n - 1)‖ + ‖w (m, n + 1)‖ + ‖w (m - 1, n)‖ + ‖w (m + 1, n)‖ : ℝ)
        : ℂ) = 0 := by
      push_cast
      linear_combination (-2 : ℂ) * heq
    have hsum : ‖w (m, n - 1)‖ + ‖w (m, n + 1)‖ + ‖w (m - 1, n)‖ + ‖w (m + 1, n)‖ = 0 := by
      exact_mod_cast (mul_eq_zero.mp this).resolve_left h0
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      linarith [norm_nonneg (w (m, n - 1)), norm_nonneg (w (m, n + 1)),
        norm_nonneg (w (m - 1, n)), norm_nonneg (w (m + 1, n))]
  intro hw0
  have hcol : ∀ n : ℤ, ‖w (0, n)‖ = 0 := fun n =>
    Int.induction_on n (by rw [hw0, norm_zero]) (fun k hk => (hnbr 0 k hk).2.1)
      (fun k hk => (hnbr 0 _ hk).1)
  have hall : ∀ m n : ℤ, ‖w (m, n)‖ = 0 := fun m n =>
    Int.induction_on m (hcol n) (fun k hk => (hnbr k n hk).2.2.2)
      (fun k hk => (hnbr _ n hk).2.2.1)
  exact hw.1 (funext fun j => norm_eq_zero.mp (hall j.1 j.2))

private lemma eval_min_ne_zero_of_gap (B h k₁ k₂ E : ℝ) (hh : 0 < h)
    (u : Lattice → ℂ) (hu : IsEigenvector B h k₁ k₂ E u)
    (hmin : ∀ E' v, IsEigenvector B h k₁ k₂ E' v → E ≤ E')
    (m₀ n₀ : ℤ)
    (hgap : ∀ m n : ℤ, (m, n) ≠ (m₀, n₀) →
      2 ≤ h ^ 2 * ((((m : ℝ) - k₁) ^ 2 + ((n : ℝ) - k₂) ^ 2) -
        (((m₀ : ℝ) - k₁) ^ 2 + ((n₀ : ℝ) - k₂) ^ 2)))
    (w : Lattice → ℂ) (hw : IsEigenvector B h k₁ k₂ E w) :
    w (m₀, n₀) ≠ 0 := by
  let V : Lattice → ℝ := fun j => h ^ 2 * (((j.1 : ℝ) - k₁) ^ 2 + ((j.2 : ℝ) - k₂) ^ 2)
  intro hw0
  obtain ⟨hwV, hwQ⟩ := eigenvector_energy_eq B h k₁ k₂ E w hw
  have hV_sum : (V (m₀, n₀) + 2) * ∑' j, ‖w j‖ ^ 2 ≤ ∑' j, V j * ‖w j‖ ^ 2 := by
    rw [← tsum_mul_left]
    refine (hw.2.1.mul_left _).tsum_le_tsum (fun ⟨m, n⟩ => ?_) hwV
    by_cases hEq : (m, n) = (m₀, n₀)
    · simp [hEq, hw0]
    · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      dsimp only [V]
      linarith [hgap m n hEq]
  have hhop := hopping_re_ge B w hw.2.1
  obtain ⟨j, hj⟩ : ∃ j, w j ≠ 0 := Function.ne_iff.mp hw.1
  have hle_E : V (m₀, n₀) ≤ E := by
    refine le_of_mul_le_mul_right ?_
      (hw.2.1.tsum_pos (fun _ => sq_nonneg _) j (sq_pos_of_pos (norm_pos_iff.mpr hj)))
    rw [add_mul] at hV_sum
    dsimp only [V] at hV_sum ⊢
    linarith
  let ψ : Lattice → ℂ := Pi.single (m₀, n₀) 1
  have hψ2 : Summable (fun j => ‖ψ j‖ ^ 2) :=
    (hasSum_single (m₀, n₀) fun j hj => by simp [ψ, hj]).summable
  have hψV : Summable (fun j => V j * ‖ψ j‖ ^ 2) :=
    (hasSum_single (m₀, n₀) fun j hj => by simp [ψ, hj]).summable
  have hlow := ground_energy_le B h k₁ k₂ E hh u hu hmin ψ hψ2 hψV
  have heig := minimizer_is_eigenvector B h k₁ k₂ E hh u hu hmin ψ (by simp [ψ]) hψ2 hψV
  simp (disch := intro j hj; simp [ψ, hj]) only [tsum_eq_single (m₀, n₀)] at hlow heig
  simp [ψ, Prod.ext_iff] at hlow heig
  have := (heig (le_antisymm hle_E hlow)).2.2 (m₀, n₀ + 1)
  simp [fiber, Prod.ext_iff, add_assoc] at this

end OMA.P_arxiv_2610_21462_R1_H1

theorem OMA.solution : OMA.R_arxiv_2610_21462_R1.H1 := by
  intro B h _ _ hh k₁ k₂ hcase E u hu hmin v hv
  obtain ⟨j₀, hne⟩ : ∃ j₀, ∀ w,
      OMA.S_arxiv_2610_21462.IsEigenvector B h k₁ k₂ E w → w j₀ ≠ 0 := by
    rcases hcase with rfl | ⟨m₀, n₀, hgap⟩
    · exact ⟨_, OMA.P_arxiv_2610_21462_R1_H1.eval_origin_ne_zero_of_B_zero
        h k₁ k₂ E hh u hu hmin⟩
    · exact ⟨_, OMA.P_arxiv_2610_21462_R1_H1.eval_min_ne_zero_of_gap
        B h k₁ k₂ E hh u hu hmin m₀ n₀ hgap⟩
  refine ⟨v j₀ / u j₀, fun j => sub_eq_zero.mp ?_⟩
  by_contra hj
  refine hne (fun i => v i - v j₀ / u j₀ * u i)
    ⟨fun h0 => hj (congrFun h0 j), ?_, fun ⟨m, n⟩ => ?_⟩ (by simp [hne u hu])
  · refine .of_nonneg_of_le (fun _ => sq_nonneg _)
      (fun i => (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans add_sq_le)
      ((hv.2.1.add ?_).mul_left 2)
    simpa only [norm_mul, mul_pow] using hu.2.1.mul_left _
  · have hv' := hv.2.2 (m, n)
    have hu' := hu.2.2 (m, n)
    simp only [OMA.S_arxiv_2610_21462.fiber] at hv' hu' ⊢
    linear_combination hv' - (v j₀ / u j₀) * hu'
