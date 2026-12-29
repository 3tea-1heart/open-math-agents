import OMAStatements.S_mo_251794

namespace OMA.P_mo_251794

noncomputable section

open OMA.S_mo_251794 ContinuousLinearMap Function

abbrev I : Submodule ℂ (Fin 3 → ℂ) := LinearMap.ker (∑ i, LinearMap.proj i)

abbrev F := I × (Fin 3 → ℂ)

def a : F →L[ℂ] F := (inr ℂ I _).comp (I.subtypeL.comp (fst ℂ _ _))

def χ : F →L[ℂ] ℂ := (proj 0).comp (snd ℂ I _)

def v (k : Fin 2) : I := ⟨Pi.single k.castSucc 1 - Pi.single k.succ 1, by simp⟩

def f (k : Fin 3) : I →L[ℂ] I := ((proj k).comp I.subtypeL).smulRight (v 0)

def u (k : Fin 3) : F →L[ℂ] F := χ.smulRight (0, Pi.single k 1 - 2⁻¹)

def t (k : Fin 2) : F →L[ℂ] F := χ.smulRight (v k, 0)

def x : ℕ → F →L[ℂ] F := extend Fin.val t 0

def y : ℕ → I →L[ℂ] I := extend Fin.val ![f 0, f 0 + f 1] 0

lemma key {α β γ : Type*} [Zero α] [Zero β] [AddCommMonoid γ] [TopologicalSpace γ] {n : ℕ}
    (g : Fin n → α) (h : Fin n → β) (φ : α → β → γ) (h0 : φ 0 0 = 0) :
    HasSum (fun m => φ (extend Fin.val g 0 m) (extend Fin.val h 0 m)) (∑ k, φ (g k) (h k)) := by
  have : (fun m => φ (extend Fin.val g 0 m) (extend Fin.val h 0 m)) =
      extend Fin.val (fun k => φ (g k) (h k)) 0 := by
    funext m
    simp only [extend_def]
    split <;> simp [h0]
  rw [this, hasSum_extend_zero Fin.val_injective]
  exact hasSum_fintype _

theorem disproof : ¬ (type_of% @OMA.S_mo_251794.main) := by
  intro H
  have hx : IsRep x y := (key _ _ (‖·‖ * ‖·‖) (mul_eq_zero_of_left opNorm_zero _)).summable
  have heq := @H (F →L[ℂ] F) (I →L[ℂ] I) _ _ ⟨smul_comp⟩ ⟨fun c f g => (comp_smul f c g).symm⟩
    _ _ _ ⟨smul_comp⟩ ⟨fun c f g => (comp_smul f c g).symm⟩ _ a x y hx
  have h1 : projNorm (fun n => a * x n) y ≤ 3 / 2 := by
    have hr := key u f (‖·‖ * ‖·‖) (mul_eq_zero_of_left opNorm_zero _)
    refine le_trans (csInf_le ⟨0, ?_⟩ ⟨_, _, hr.summable, fun β => ?_, rfl⟩) ?_
    · rintro _ ⟨c, d, -, -, rfl⟩
      exact tsum_nonneg fun n => by positivity
    · have hf : f 2 = -(f 0 + f 1) := by
        ext z i
        have hz := LinearMap.mem_ker.1 z.2
        simp [Fin.sum_univ_three] at hz
        simp [f]
        linear_combination (v 0 : Fin 3 → ℂ) i * hz
      have ha (k) : a.comp (t k) = u k.castSucc - u k.succ := by
        exact ContinuousLinearMap.ext fun z => by simp [a, t, u, v, ← smul_sub]
      refine (key u f (β · ·) (β _).map_zero).tsum_eq.trans
        (.trans ?_ (key t ![f 0, f 0 + f 1] (β <| a.comp ·) (β _).map_zero).tsum_eq.symm)
      simp [Fin.sum_univ_three, ha, hf, β.map_sub, (β (u 2)).map_neg]
      ring
    · rw [hr.tsum_eq]
      refine (Finset.sum_le_card_nsmul _ _ (2⁻¹ : ℝ) fun k _ => ?_).trans (by norm_num)
      refine (mul_le_of_le_one_right (opNorm_nonneg _) ?_).trans ?_
      · rw [f, norm_smulRight_apply]
        exact mul_le_one₀ (opNorm_le_bound _ zero_le_one fun z => by
          simpa using norm_le_pi_norm (z : Fin 3 → ℂ) k) (norm_nonneg _)
          ((pi_norm_le_iff_of_nonneg (x := (v 0).1) zero_le_one).2 fun i => by
            fin_cases i <;> simp [v])
      · rw [u, norm_smulRight_apply]
        refine (mul_le_of_le_one_left (norm_nonneg _) (opNorm_le_bound _ zero_le_one fun z => by
          simpa [χ] using (norm_le_pi_norm z.2 0).trans (norm_snd_le z))).trans
          (norm_prod_le_iff.2 ⟨by simp, (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => ?_⟩)
        simp [Pi.single_apply]
        split <;> norm_num
  have h2 : 2 ≤ twisted a x y := by
    refine le_csInf ⟨_, x, y, hx, fun _ => rfl, rfl⟩ ?_
    rintro _ ⟨c, d, hr, hs, rfl⟩
    let β := ((compL ℂ (I →L[ℂ] I) I ℂ ((proj 0).comp I.subtypeL)).comp (apply ℂ I)).comp
      ((fst ℂ I _).comp (apply ℂ F ((0, 1) : F)))
    have h2 : ∑' n, β (c n) (d n) = 2 := by
      rw [hs β]
      refine (key t ![f 0, f 0 + f 1] (β · ·) (by simp)).tsum_eq.trans ?_
      simp [β, t, χ, f, v]
      norm_num
    have hsum : Summable fun n => ‖a * c n‖ * ‖d n‖ :=
      .of_nonneg_of_le (fun n => by positivity)
        (fun n => (mul_le_mul_of_nonneg_right (opNorm_comp_le _ _) (opNorm_nonneg _)).trans_eq
          (mul_assoc _ _ _)) (Summable.mul_left ‖a‖ hr)
    have := tsum_of_norm_bounded (f := fun n => β (c n) (d n)) hsum.hasSum fun n => by
      have : ‖(c n (0, 1)).1‖ ≤ ‖a * c n‖ :=
        ((a * c n).unit_le_opNorm (0, 1) (by simp [Prod.norm_def])).trans' (by simp [a, Prod.norm_def])
      exact (norm_le_pi_norm (d n (c n (0, 1)).1).1 0).trans (((d n).le_opNorm_of_le this).trans_eq (mul_comm _ _))
    simpa [h2] using this
  linarith

end

end OMA.P_mo_251794

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_251794.main) :=
  OMA.P_mo_251794.disproof
