import OMAStatements.S_mo_369864_c2

namespace OMA.P_mo_369864_c2

open Set OMA.S_mo_369864_c2

theorem simp_char (D : Set ℝ) : SimplifiedAlongCharacteristics D := by
  intro L lam F h H f hL hs V Φ E a b hab hV hΦ hE hsin η hη
  obtain ⟨hd, -, heq, -, -⟩ := hs
  have hnhds : Ioo a b ∈ nhds η := isOpen_Ioo.mem_nhds hη
  have hI : Icc 0 L ∈ nhds η := Filter.mem_of_superset hnhds hab
  have hfd : DifferentiableAt ℝ (fun p : ℝ × ℝ => f p.1 p.2) (η, Φ η) :=
    (hd (η, Φ η) ⟨hab hη, mem_univ _⟩).differentiableAt (prod_mem_nhds hI Filter.univ_mem)
  have hΦd : HasDerivAt Φ (deriv Φ η) η := (hΦ.differentiableAt hnhds).hasDerivAt
  have hF := hfd.hasFDerivAt
  set G := fderiv ℝ (fun p : ℝ × ℝ => f p.1 p.2) (η, Φ η) with hG
  have h1 : HasDerivAt (fun t => f t (Φ η)) (G (1, 0)) η :=
    HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (t, Φ η)) η hF
      ((hasDerivAt_id η).prodMk (hasDerivAt_const η (Φ η)))
  have h2 : HasDerivAt (fun t => f η t) (G (0, 1)) (Φ η) :=
    HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (η, t)) (Φ η) hF
      ((hasDerivAt_const (Φ η) η).prodMk (hasDerivAt_id (Φ η)))
  have h3 : HasDerivAt (fun t => f t (Φ t)) (G (1, deriv Φ η)) η :=
    HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (t, Φ t)) η hF
      ((hasDerivAt_id η).prodMk hΦd)
  have hsplit : G (1, deriv Φ η) = G (1, 0) + deriv Φ η * G (0, 1) := by
    have : ((1 : ℝ), deriv Φ η) = (1, 0) + deriv Φ η • ((0 : ℝ), (1 : ℝ)) := by simp
    rw [this, map_add, map_smul, smul_eq_mul]
  have h4 : HasDerivAt (fun t => Real.cos (Φ t) * Real.exp (-V t))
      (-Real.sin (Φ η) * deriv Φ η * Real.exp (-V η)
        + Real.cos (Φ η) * (Real.exp (-V η) * -(-F η))) η :=
    hΦd.cos.mul (hV η hη).neg.exp
  have h5 : HasDerivAt (fun t => Real.cos (Φ t) * Real.exp (-V t)) 0 η :=
    (hasDerivAt_const η E).congr_of_eventuallyEq
      (Filter.mem_of_superset hnhds fun t ht => hE t ht)
  have h6 := h4.unique h5
  have h7 : Real.sin (Φ η) * deriv Φ η = F η * Real.cos (Φ η) := by
    have : Real.exp (-V η) * (F η * Real.cos (Φ η) - Real.sin (Φ η) * deriv Φ η) = 0 := by
      linarith
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (Real.exp_pos _).ne'
    · linarith
  refine ⟨_, h3, ?_⟩
  have e := heq η (hab hη) (Φ η)
  rw [(h1.hasDerivWithinAt).derivWithin (uniqueDiffOn_Icc hL η (hab hη)), h2.deriv] at e
  rw [hsplit, ← e, ← h7]
  ring

theorem upper {L lam A B : ℝ} {F h : ℝ → ℝ} {H f : ℝ → ℝ → ℝ} (hL : 0 < L) (hlam : 0 ≤ lam)
    (hs : IsSolution L lam F h H f {φ | 0 < Real.sin φ})
    (hA : ∀ η ∈ Icc 0 L, ∀ φ, |H η φ| ≤ A) (hB : ∀ φ, 0 < Real.sin φ → |h φ| ≤ B) :
    ∀ η ∈ Icc 0 L, ∀ φ, f η φ ≤ A + B := by
  obtain ⟨hd, hper, heq, hbd, hrefl⟩ := hs
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA 0 ⟨le_rfl, hL.le⟩ 0)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB (Real.pi / 2) (by simp))
  have hK : IsCompact (Icc (0 : ℝ) L ×ˢ Icc (0 : ℝ) (2 * Real.pi)) :=
    isCompact_Icc.prod isCompact_Icc
  have hne : (Icc (0 : ℝ) L ×ˢ Icc (0 : ℝ) (2 * Real.pi)).Nonempty :=
    ⟨(0, 0), ⟨le_rfl, hL.le⟩, ⟨le_rfl, by positivity⟩⟩
  obtain ⟨⟨η0, φ0⟩, ⟨hη0, -⟩, hmax⟩ := hK.exists_isMaxOn hne
    (hd.continuousOn.mono (prod_mono subset_rfl (subset_univ _)))
  have hM : ∀ η ∈ Icc 0 L, ∀ φ, f η φ ≤ f η0 φ0 := by
    intro η hη φ
    have hp : Function.Periodic (f η) (2 * Real.pi) := fun x => hper η hη x
    obtain ⟨y, hy, e⟩ := hp.exists_mem_Ico₀ (by positivity) φ
    rw [e]
    exact hmax (show (η, y) ∈ _ from ⟨hη, hy.1, hy.2.le⟩)
  by_contra hcon
  push Not at hcon
  obtain ⟨η1, hη1, φ1, h1⟩ := hcon
  have hbig : A + B < f η0 φ0 := h1.trans_le (hM _ hη1 _)
  -- the derivative in the first variable at a maximum point
  have hdη : ∀ φ, f η0 φ = f η0 φ0 → ∀ y ∈ Icc 0 L,
      derivWithin (fun t => f t φ) (Icc 0 L) η0 * (y - η0) ≤ 0 := by
    intro φ hφ y hy
    have hloc : IsLocalMaxOn (fun t => f t φ) (Icc 0 L) η0 :=
      IsMaxOn.localize (fun t ht => by simpa [hφ] using hM t ht φ)
    have := hloc.fderivWithin_nonpos
      (sub_mem_posTangentConeAt_of_segment_subset ((convex_Icc 0 L).segment_subset hη0 hy))
    have hlin : fderivWithin ℝ (fun t => f t φ) (Icc 0 L) η0 (y - η0)
        = (y - η0) * derivWithin (fun t => f t φ) (Icc 0 L) η0 := by
      rw [← fderivWithin_derivWithin, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
    rw [hlin] at this
    linarith
  have hdφ : ∀ φ, f η0 φ = f η0 φ0 → deriv (fun t => f η0 t) φ = 0 := by
    intro φ hφ
    exact IsLocalMax.deriv_eq_zero (Filter.Eventually.of_forall fun t => by
      simpa [hφ] using hM η0 hη0 t)
  have key : ∀ φ, f η0 φ = f η0 φ0 →
      0 ≤ Real.sin φ * derivWithin (fun t => f t φ) (Icc 0 L) η0 → False := by
    intro φ hφ hs
    have e := heq η0 hη0 φ
    rw [hdφ φ hφ, hφ] at e
    have := (abs_le.1 (hA η0 hη0 φ)).2
    have : 0 ≤ lam * f η0 φ0 := mul_nonneg hlam (by linarith)
    linarith
  have pos : ∀ φ, f η0 φ = f η0 φ0 → 0 ≤ Real.sin φ → False := by
    intro φ hφ hs
    rcases hs.eq_or_lt with h0 | h0
    · exact key φ hφ (by rw [← h0]; simp)
    rcases hη0.1.eq_or_lt with h2 | h2
    · have e := hbd φ h0
      rw [h2, hφ] at e
      have := (abs_le.1 (hB φ h0)).2
      linarith
    · refine key φ hφ (mul_nonneg hs ?_)
      have := hdη φ hφ 0 ⟨le_rfl, hL.le⟩
      by_contra hc
      push Not at hc
      nlinarith
  rcases le_or_gt 0 (Real.sin φ0) with h0 | h0
  · exact pos φ0 rfl h0
  rcases hη0.2.eq_or_lt with h2 | h2
  · refine pos (-φ0) ?_ (by rw [Real.sin_neg]; linarith)
    have h3 : η0 = L := h2
    rw [h3]; exact (hrefl φ0).symm
  · refine key φ0 rfl (mul_nonneg_of_nonpos_of_nonpos h0.le ?_)
    have := hdη φ0 rfl L ⟨hL.le, le_rfl⟩
    by_contra hc
    push Not at hc
    nlinarith

theorem bound : SupBound {φ | 0 < Real.sin φ} := by
  intro L lam A B F h H f hL hlam hs hA hB η hη φ
  rw [abs_le]
  refine ⟨?_, upper hL hlam hs hA hB η hη φ⟩
  have hs' : IsSolution L lam F (fun φ => -h φ) (fun η φ => -H η φ) (fun η φ => -f η φ)
      {φ | 0 < Real.sin φ} := by
    obtain ⟨hd, hper, heq, hbd, hrefl⟩ := hs
    refine ⟨hd.neg, fun η hη φ => congrArg Neg.neg (hper η hη φ), fun η hη φ => ?_,
      fun φ hφ => congrArg Neg.neg (hbd φ hφ), fun φ => congrArg Neg.neg (hrefl φ)⟩
    have e := heq η hη φ
    rw [derivWithin.fun_neg, deriv.fun_neg]
    show lam * (-f η φ) + Real.sin φ * -derivWithin (fun t => f t φ) (Icc 0 L) η
      + F η * Real.cos φ * -deriv (fun t => f η t) φ + -f η φ = -H η φ
    linarith
  have := upper hL hlam hs' (fun η hη φ => by simpa using hA η hη φ)
    (fun φ hφ => by simpa using hB φ hφ) η hη φ
  linarith

theorem sign_false : ¬ SupBound {φ | Real.sin φ < 0} := by
  intro hbd
  have e4 : Real.exp (-4) < 1 / 10 := by
    have h1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h2 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    have h3 : (2 : ℝ) ^ 4 < Real.exp 1 ^ 4 := by gcongr
    rw [Real.exp_neg, h2, inv_lt_comm₀ (by positivity) (by norm_num)]
    norm_num at h3 ⊢
    linarith
  have e4p := Real.exp_pos (-4)
  let f : ℝ → ℝ → ℝ := fun η φ =>
    (Real.exp (-2 * η) - Real.exp (-4)) * ((1 + Real.sin φ) / 2) ^ 2
  let H : ℝ → ℝ → ℝ := fun η φ =>
    2 * f η φ + Real.sin φ * (-2 * Real.exp (-2 * η) * ((1 + Real.sin φ) / 2) ^ 2)
  have hη : ∀ η φ, HasDerivAt (fun t => f t φ)
      (-2 * Real.exp (-2 * η) * ((1 + Real.sin φ) / 2) ^ 2) η := by
    intro η φ
    have h1 : HasDerivAt (fun t : ℝ => -2 * t) (-2) η := by
      simpa using (hasDerivAt_id η).const_mul (-2 : ℝ)
    have h2 := (h1.exp.sub_const (Real.exp (-4))).mul_const (((1 + Real.sin φ) / 2) ^ 2)
    exact h2.congr_deriv (by ring)
  have hsol : IsSolution 2 1 (fun _ => 0) (f 0) H f {φ | Real.sin φ < 0} := by
    refine ⟨?_, fun η _ φ => by simp only [f, Real.sin_add_two_pi], fun η hη' φ => ?_,
      fun φ _ => rfl, fun φ => ?_⟩
    · apply Differentiable.differentiableOn
      simp only [f]
      fun_prop
    · rw [(hη η φ).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc (by norm_num) η hη')]
      simp only [H]
      ring
    · simp only [f]
      norm_num
  have := hbd 2 1 (3 / 5) (1 / 4) (fun _ => 0) (f 0) H f (by norm_num) (by norm_num) hsol
    (fun η hη φ => ?_) (fun φ hφ => ?_) 0 (by constructor <;> norm_num) (Real.pi / 2)
  · have h2 := (abs_le.1 this).2
    simp only [f, Real.sin_pi_div_two] at h2
    norm_num at h2
    linarith
  · have hu1 := Real.neg_one_le_sin φ
    have hu2 := Real.sin_le_one φ
    have hx0 := Real.exp_pos (-2 * η)
    have hx1 : Real.exp (-2 * η) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [hη.1])
    have hH : H η φ = 2 * Real.exp (-2 * η) * (((1 + Real.sin φ) / 2) ^ 2 * (1 - Real.sin φ))
        - 2 * Real.exp (-4) * ((1 + Real.sin φ) / 2) ^ 2 := by
      simp only [H, f]; ring
    rw [hH]
    generalize Real.sin φ = u at *
    generalize Real.exp (-2 * η) = x at *
    generalize Real.exp (-4) = y at *
    have p0 : 0 ≤ ((1 + u) / 2) ^ 2 * (1 - u) := mul_nonneg (sq_nonneg _) (by linarith)
    have p1 : ((1 + u) / 2) ^ 2 * (1 - u) ≤ 8 / 27 := by
      nlinarith [mul_nonneg (sq_nonneg (u - 1 / 3)) (by linarith : (0 : ℝ) ≤ u + 5 / 3)]
    have p2 : ((1 + u) / 2) ^ 2 ≤ 1 := by nlinarith
    have p3 : 0 ≤ ((1 + u) / 2) ^ 2 := sq_nonneg _
    generalize ((1 + u) / 2) ^ 2 * (1 - u) = q at *
    generalize ((1 + u) / 2) ^ 2 = s at *
    have a1 : x * q ≤ 1 * (8 / 27) := mul_le_mul hx1 p1 p0 (by norm_num)
    have a2 : 0 ≤ x * q := by positivity
    have a3 : y * s ≤ 1 / 10 * 1 := mul_le_mul e4.le p2 p3 (by norm_num)
    have a4 : 0 ≤ y * s := by positivity
    rw [abs_le]
    constructor <;> linarith
  · have hu1 := Real.neg_one_le_sin φ
    have hu2 : Real.sin φ < 0 := hφ
    simp only [f, mul_zero, Real.exp_zero]
    generalize Real.sin φ = u at *
    generalize Real.exp (-4) = y at *
    have p2 : ((1 + u) / 2) ^ 2 ≤ 1 / 4 := by nlinarith
    have p3 : 0 ≤ ((1 + u) / 2) ^ 2 := sq_nonneg _
    generalize ((1 + u) / 2) ^ 2 = s at *
    have a1 : 0 ≤ (1 - y) * s := mul_nonneg (by linarith) p3
    rw [abs_of_nonneg a1]
    nlinarith

end OMA.P_mo_369864_c2

theorem OMA.solution : type_of% @OMA.S_mo_369864_c2.main :=
  ⟨OMA.P_mo_369864_c2.simp_char, OMA.P_mo_369864_c2.bound, OMA.P_mo_369864_c2.sign_false⟩
